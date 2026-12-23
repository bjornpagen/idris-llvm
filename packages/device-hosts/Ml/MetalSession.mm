// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Resident Apple Metal host runtime implementation.
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>

#include "MetalSession.h"

#include <CommonCrypto/CommonDigest.h>
#include <fcntl.h>
#include <mach/mach.h>
#include <mach/task_info.h>
#include <sys/stat.h>
#include <unistd.h>

#include <algorithm>
#include <cassert>
#include <cerrno>
#include <chrono>
#include <cstring>
#include <fstream>
#include <limits>
#include <sstream>
#include <unordered_map>

namespace idris::ml {

namespace {

using Clock = std::chrono::steady_clock;

template <class... Ts>
struct Overloaded : Ts... {
  using Ts::operator()...;
};
template <class... Ts>
Overloaded(Ts...) -> Overloaded<Ts...>;

struct ProgramCacheKeyHash {
  size_t operator()(const ProgramCacheKey& k) const noexcept {
    auto mix = [](size_t h, size_t v) noexcept -> size_t {
      return h ^ (v + 0x9e3779b97f4a7c15ULL + (h << 6u) + (h >> 2u));
    };
    size_t h = std::hash<std::string>{}(k.msl_sha256);
    h = mix(h, std::hash<std::string>{}(k.entry_name));
    h = mix(h, std::hash<std::string>{}(k.schedule_id));
    h = mix(h, std::hash<uint8_t>{}(static_cast<uint8_t>(k.arith_contract)));
    h = mix(h, std::hash<std::string>{}(k.device_name));
    h = mix(h, std::hash<std::string>{}(k.shape_class));
    h = mix(h, std::hash<std::string>{}(k.view_layout_sig));
    h = mix(h, std::hash<std::string>{}(k.scalar_spec_sig));
    return h;
  }
};

std::string sha256Hex(std::string_view data) {
  unsigned char digest[CC_SHA256_DIGEST_LENGTH]{};
  CC_SHA256_CTX ctx{};
  CC_SHA256_Init(&ctx);
  size_t pos = 0;
  constexpr size_t kChunk = 1u << 24u;
  while (pos < data.size()) {
    const size_t n = std::min(kChunk, data.size() - pos);
    CC_SHA256_Update(&ctx, data.data() + pos, static_cast<CC_LONG>(n));
    pos += n;
  }
  CC_SHA256_Final(digest, &ctx);

  static constexpr char kHex[] = "0123456789abcdef";
  std::string out;
  out.resize(CC_SHA256_DIGEST_LENGTH * 2u);
  for (size_t i = 0; i < CC_SHA256_DIGEST_LENGTH; ++i) {
    out[i * 2u] = kHex[(digest[i] >> 4u) & 0x0Fu];
    out[i * 2u + 1u] = kHex[digest[i] & 0x0Fu];
  }
  return out;
}

std::string nsStringToStd(NSString* s) {
  if (!s) return {};
  const char* p = [s UTF8String];
  return p ? std::string(p) : std::string{};
}

std::string sanitizeMessage(std::string s, size_t max_len = 512u) {
  for (char& c : s) {
    if (c == '\r' || c == '\t') c = ' ';
  }
  if (s.size() > max_len) {
    s.resize(max_len - 3u);
    s += "...";
  }
  return s;
}

bool preadExact(int fd, void* dst, uint64_t nbytes, uint64_t offset,
                int& err_out) {
  auto* out = static_cast<uint8_t*>(dst);
  uint64_t done = 0;
  while (done < nbytes) {
    const uint64_t remain = nbytes - done;
    const size_t chunk =
        static_cast<size_t>(std::min<uint64_t>(remain, uint64_t{1} << 29u));
    const ssize_t got =
        ::pread(fd, out + done, chunk, static_cast<off_t>(offset + done));
    if (got < 0) {
      if (errno == EINTR) continue;
      err_out = errno;
      return false;
    }
    if (got == 0) {
      err_out = EIO;
      return false;
    }
    done += static_cast<uint64_t>(got);
  }
  return true;
}

std::expected<void, PlanError> loadSafetensorsSlice(
    const SafetensorsSlice& slice, void* dst, uint64_t dst_capacity,
    const std::string& where) {
  if (slice.bytes > dst_capacity) {
    return std::unexpected(PlanError{
        "safetensors slice bytes=" + std::to_string(slice.bytes) +
            " exceeds destination buffer capacity=" +
            std::to_string(dst_capacity),
        where,
        ErrorRule::SafetensorsIo,
        "size the allocation to at least slice.bytes",
    });
  }

  if (!slice.verify_tensor.empty()) {
    const auto info =
        inspectSafetensorsTensor(slice.file, slice.verify_tensor);
    if (!info) return std::unexpected(info.error());
    const uint64_t tensor_end = info->file_offset + info->byte_length;
    if (slice.offset < info->file_offset ||
        slice.bytes > tensor_end - slice.offset) {
      return std::unexpected(PlanError{
          "safetensors slice [" + std::to_string(slice.offset) + ", +" +
              std::to_string(slice.bytes) + ") outside header-verified tensor '" +
              slice.verify_tensor + "' [" + std::to_string(info->file_offset) +
              ", +" + std::to_string(info->byte_length) + ")",
          where,
          ErrorRule::SafetensorsIo,
          "recompute slice offset and length from safetensors header",
      });
    }
  }

  const int fd = ::open(slice.file.c_str(), O_RDONLY);
  if (fd < 0) {
    return std::unexpected(PlanError{
        "failed to open safetensors shard '" + slice.file +
            "': " + std::string(std::strerror(errno)),
        where,
        ErrorRule::SafetensorsIo,
        "ensure the shard path exists and is readable",
    });
  }

  struct FdGuard {
    int fd;
    ~FdGuard() {
      if (fd >= 0) ::close(fd);
    }
  } guard{fd};

  struct stat st{};
  if (::fstat(fd, &st) != 0 || st.st_size < 0) {
    return std::unexpected(PlanError{
        "fstat failed on safetensors shard '" + slice.file + "'",
        where,
        ErrorRule::SafetensorsIo,
        "check filesystem permissions and shard health",
    });
  }
  const uint64_t file_size = static_cast<uint64_t>(st.st_size);
  if (slice.offset > file_size || slice.bytes > file_size - slice.offset) {
    return std::unexpected(PlanError{
        "safetensors slice [" + std::to_string(slice.offset) + ", +" +
            std::to_string(slice.bytes) + ") exceeds shard size=" +
            std::to_string(file_size),
        where,
        ErrorRule::SafetensorsIo,
        "verify shard is complete and slice bounds fit in file",
    });
  }

  if (slice.bytes > 0u) {
    int io_err = 0;
    if (!preadExact(fd, dst, slice.bytes, slice.offset, io_err)) {
      return std::unexpected(PlanError{
          "pread failed on safetensors shard '" + slice.file +
              "': " + std::string(std::strerror(io_err)),
          where,
          ErrorRule::SafetensorsIo,
          "verify shard integrity and available I/O bandwidth",
      });
    }
  }
  return {};
}

DeviceInfo queryDeviceInfo(id<MTLDevice> dev) {
  DeviceInfo info;
  info.name = nsStringToStd(dev.name);
  info.registry_id = static_cast<uint64_t>(dev.registryID);
  info.recommended_max_working_set_bytes =
      static_cast<uint64_t>(dev.recommendedMaxWorkingSetSize);
  info.max_buffer_length = static_cast<uint64_t>(dev.maxBufferLength);
  info.max_threadgroup_memory_length =
      static_cast<uint64_t>(dev.maxThreadgroupMemoryLength);
  info.has_unified_memory = static_cast<bool>(dev.hasUnifiedMemory);
  info.supports_apple7 =
      static_cast<bool>([dev supportsFamily:MTLGPUFamilyApple7]);
  info.supports_apple8 =
      static_cast<bool>([dev supportsFamily:MTLGPUFamilyApple8]);
  info.supports_apple9 =
      static_cast<bool>([dev supportsFamily:MTLGPUFamilyApple9]);
  info.supports_metal3 =
      static_cast<bool>([dev supportsFamily:MTLGPUFamilyMetal3]);
  return info;
}

MTLCompileOptions* makeCompileOptions(ArithContract contract) {
  MTLCompileOptions* opts = [[MTLCompileOptions alloc] init];
  if (@available(macOS 15.0, *)) {
    opts.languageVersion = MTLLanguageVersion3_2;
    opts.mathFloatingPointFunctions = MTLMathFloatingPointFunctionsPrecise;
    switch (contract) {
      case ArithContract::StrictOrder:
      case ArithContract::ContractOnly:
      case ArithContract::RelaxedMma:
        opts.mathMode = MTLMathModeSafe;
        break;
      case ArithContract::ReassocOnly:
        opts.mathMode = MTLMathModeRelaxed;
        break;
    }
  } else {
    opts.languageVersion = MTLLanguageVersion3_1;
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wdeprecated-declarations"
    opts.fastMathEnabled = (contract == ArithContract::ReassocOnly) ? YES : NO;
#pragma clang diagnostic pop
  }
  return opts;
}

struct LibraryCacheKey {
  std::string msl_sha256;
  ArithContract arith_contract = ArithContract::StrictOrder;

  bool operator==(const LibraryCacheKey&) const = default;
};

struct LibraryCacheKeyHash {
  size_t operator()(const LibraryCacheKey& k) const noexcept {
    size_t h = std::hash<std::string>{}(k.msl_sha256);
    const size_t c = std::hash<uint8_t>{}(static_cast<uint8_t>(k.arith_contract));
    return h ^ (c + 0x9e3779b97f4a7c15ULL + (h << 6u) + (h >> 2u));
  }
};

struct CachedLibrary {
  id<MTLLibrary> library = nil;
  std::string warnings;
};

struct CachedPipeline {
  ProgramCacheKey key;
  id<MTLLibrary> library = nil;
  id<MTLComputePipelineState> pso = nil;
  uint32_t max_total_threads_per_threadgroup = 0;
  uint32_t thread_execution_width = 0;
  uint64_t static_threadgroup_memory_length = 0;
  std::string compiler_warnings;
};

}  // namespace

PhysFootprintSample sampleProcessPhysFootprint() {
  task_vm_info_data_t vm{};
  mach_msg_type_number_t count = TASK_VM_INFO_COUNT;
  if (task_info(mach_task_self(), TASK_VM_INFO,
                reinterpret_cast<task_info_t>(&vm), &count) == KERN_SUCCESS) {
    const uint64_t cur = static_cast<uint64_t>(vm.phys_footprint);
    uint64_t peak = cur;
#ifdef TASK_VM_INFO_REV2_COUNT
    if (count >= TASK_VM_INFO_REV2_COUNT) {
      peak = std::max(cur, static_cast<uint64_t>(vm.ledger_phys_footprint_peak));
    }
#endif
    return PhysFootprintSample{cur, peak};
  }
  return {};
}

struct MetalSession::Impl {
  Impl(ValidatedPlan p, id<MTLDevice> d, id<MTLCommandQueue> q, DeviceInfo info)
      : plan(std::move(p)),
        device(d),
        queue(q),
        device_info(std::move(info)),
        kernel_pipeline_idx(plan.kernels().size(), std::nullopt) {}

  ValidatedPlan plan;
  id<MTLDevice> device = nil;
  id<MTLCommandQueue> queue = nil;
  DeviceInfo device_info;

  bool resident_buffers_allocated = false;
  std::vector<id<MTLBuffer>> phys_buffers;
  std::vector<uint64_t> phys_alloc_bytes;
  std::array<uint64_t, 5> bytes_by_role{};
  uint64_t total_allocated_bytes = 0;
  std::vector<bool> weight_initialized;

  std::unordered_map<LibraryCacheKey, CachedLibrary, LibraryCacheKeyHash>
      library_map;
  std::vector<CachedPipeline> pipeline_storage;
  std::unordered_map<ProgramCacheKey, size_t, ProgramCacheKeyHash> pipeline_map;
  std::vector<std::optional<size_t>> kernel_pipeline_idx;

  std::expected<void, PlanError> ensureResidentBuffers(CallMetrics& metrics) {
    if (resident_buffers_allocated) return {};

    const auto& phys_specs = plan.physicalBuffers();
    const size_t n_phys = phys_specs.size();
    std::vector<id<MTLBuffer>> new_bufs;
    std::vector<uint64_t> new_sizes;
    new_bufs.reserve(n_phys);
    new_sizes.reserve(n_phys);
    std::array<uint64_t, 5> role_bytes{};
    uint64_t total_bytes = 0;
    std::vector<bool> new_weight_init(plan.allocations().size(), false);

    uint64_t made = 0;
    uint64_t h2d = 0;
    uint64_t weight_xfer = 0;

    for (size_t i = 0; i < n_phys; ++i) {
      const PhysicalBufferSpec& pb = phys_specs[i];
      assert(!std::holds_alternative<AliasOf>(pb.backing));
      const uint64_t alloc_len = std::max<uint64_t>(pb.byte_size, 16u);
      const std::string where =
          "phys_buf[" + std::to_string(i) + "](" +
          plan.allocations()[pb.member_allocs.front()].id + ")";

      if (alloc_len > device_info.max_buffer_length) {
        return std::unexpected(PlanError{
            "buffer size " + std::to_string(alloc_len) +
                " exceeds device maxBufferLength=" +
                std::to_string(device_info.max_buffer_length),
            where,
            ErrorRule::AllocationFailed,
            "shard or partition allocations within device maxBufferLength",
        });
      }

      id<MTLBuffer> buf =
          [device newBufferWithLength:static_cast<NSUInteger>(alloc_len)
                              options:MTLResourceStorageModeShared];
      if (!buf) {
        return std::unexpected(PlanError{
            "Metal newBufferWithLength failed (OOM) for " +
                std::to_string(alloc_len) + " bytes",
            where,
            ErrorRule::AllocationFailed,
            "reduce working set below recommendedMaxWorkingSetSize",
        });
      }

      if (!buf.gpuAddress || buf.gpuAddress % pb.alignment != 0u) {
        return std::unexpected(PlanError{
            "Metal buffer does not satisfy the declared alignment", where,
            ErrorRule::InvalidAlignment, "Use a supported backing alignment",
        });
      }
      ++made;
      total_bytes += alloc_len;
      role_bytes[static_cast<size_t>(pb.role)] += alloc_len;

      void* ptr = [buf contents];
      assert(ptr != nullptr);

      if (std::holds_alternative<ZeroInit>(pb.backing) ||
          std::holds_alternative<CallerSupplied>(pb.backing)) {
        std::memset(ptr, 0, static_cast<size_t>(alloc_len));
      } else if (const auto* st = std::get_if<SafetensorsSlice>(&pb.backing)) {
        if (st->bytes < alloc_len) {
          std::memset(static_cast<uint8_t*>(ptr) + st->bytes, 0,
                      static_cast<size_t>(alloc_len - st->bytes));
        }
        const auto loaded = loadSafetensorsSlice(*st, ptr, alloc_len, where);
        if (!loaded) return std::unexpected(loaded.error());
        h2d += st->bytes;
        if (pb.role == BufferRole::ReadOnlyWeight) {
          weight_xfer += st->bytes;
          for (AllocIdx aidx : pb.member_allocs) {
            new_weight_init[aidx] = true;
          }
        }
      }

      new_bufs.push_back(buf);
      new_sizes.push_back(alloc_len);
    }

    phys_buffers = std::move(new_bufs);
    phys_alloc_bytes = std::move(new_sizes);
    bytes_by_role = role_bytes;
    total_allocated_bytes = total_bytes;
    weight_initialized = std::move(new_weight_init);
    resident_buffers_allocated = true;

    metrics.allocations_made += made;
    metrics.bytes_allocated += total_bytes;
    metrics.host_to_device_bytes += h2d;
    metrics.weight_bytes_transferred += weight_xfer;
    return {};
  }

  std::expected<size_t, PlanError> ensureKernelPipeline(KernelIdx kidx,
                                                        CallMetrics& metrics) {
    if (kernel_pipeline_idx[kidx].has_value()) {
      return *kernel_pipeline_idx[kidx];
    }

    const KernelSpec& k = plan.kernels()[kidx];
    std::ifstream ifs(k.msl_source_path, std::ios::binary);
    if (!ifs) {
      return std::unexpected(PlanError{
          "cannot open Metal shader source '" + k.msl_source_path + "'",
          "kernel." + k.id,
          ErrorRule::ShaderCompileFailed,
          "ensure msl_source_path points to an emitted .metal file",
      });
    }
    std::ostringstream ss;
    ss << ifs.rdbuf();
    const std::string src = ss.str();

    ProgramCacheKey key{
        .msl_sha256 = sha256Hex(src),
        .entry_name = k.entry_name,
        .schedule_id = k.schedule_id,
        .arith_contract = k.arith_contract,
        .device_name = device_info.name,
        .shape_class = k.shape_class,
        .view_layout_sig = plan.kernelViewLayoutSig(kidx),
        .scalar_spec_sig = plan.kernelScalarSpecSig(kidx),
    };

    if (const auto it = pipeline_map.find(key); it != pipeline_map.end()) {
      kernel_pipeline_idx[kidx] = it->second;
      return it->second;
    }

    const auto t0 = Clock::now();
    @autoreleasepool {
      // Compiled arrays already encode permitted contractions and reduction
      // trees in MSL. Reassociation alone never licenses relaxed Metal math.
      const ArithContract effective_contract =
          std::holds_alternative<ArrayLaunch>(k.launch_abi)
              ? ArithContract::StrictOrder
              : k.arith_contract;
      const LibraryCacheKey lib_key{key.msl_sha256, effective_contract};

      id<MTLLibrary> lib = nil;
      std::string warnings;
      if (const auto lit = library_map.find(lib_key);
          lit != library_map.end()) {
        lib = lit->second.library;
        warnings = lit->second.warnings;
      } else {
        MTLCompileOptions* opts = makeCompileOptions(effective_contract);
        NSString* ns_src =
            [[NSString alloc] initWithBytes:src.data()
                                     length:src.size()
                                   encoding:NSUTF8StringEncoding];
        if (!ns_src) {
          return std::unexpected(PlanError{
              "Metal source is not valid UTF-8",
              "kernel." + k.id,
              ErrorRule::ShaderCompileFailed,
              "emit valid UTF-8 Metal Shading Language source",
          });
        }

        NSError* comp_err = nil;
        lib = [device newLibraryWithSource:ns_src options:opts error:&comp_err];
        if (!lib) {
          const double ms =
              std::chrono::duration<double, std::milli>(Clock::now() - t0)
                  .count();
          metrics.compile_ms += ms;
          const std::string msg =
              comp_err ? sanitizeMessage(
                             nsStringToStd([comp_err localizedDescription]))
                       : "unknown Metal compiler failure";
          return std::unexpected(PlanError{
              "Metal library compilation failed: " + msg,
              "kernel." + k.id + " (" + k.msl_source_path + ")",
              ErrorRule::ShaderCompileFailed,
              "inspect emitted MSL syntax and Metal 3.2 diagnostics",
          });
        }

        if (comp_err) {
          warnings =
              sanitizeMessage(nsStringToStd([comp_err localizedDescription]));
        }
        library_map.emplace(lib_key, CachedLibrary{lib, warnings});
      }

      NSString* ns_entry =
          [NSString stringWithUTF8String:k.entry_name.c_str()];
      id<MTLFunction> fn = [lib newFunctionWithName:ns_entry];
      if (!fn || fn.functionType != MTLFunctionTypeKernel) {
        const double ms =
            std::chrono::duration<double, std::milli>(Clock::now() - t0)
                .count();
        metrics.compile_ms += ms;
        return std::unexpected(PlanError{
            "kernel entry '" + k.entry_name + "' not found in compiled library",
            "kernel." + k.id + " (" + k.msl_source_path + ")",
            ErrorRule::PipelineFailed,
            "match ExecutionPlan entry_name exactly to kernel void <entry>(...)",
        });
      }

      NSError* pso_err = nil;
      MTLAutoreleasedComputePipelineReflection refl = nil;
      id<MTLComputePipelineState> pso =
          [device newComputePipelineStateWithFunction:fn
                                              options:MTLPipelineOptionBindingInfo
                                           reflection:&refl
                                                error:&pso_err];
      const double compile_ms =
          std::chrono::duration<double, std::milli>(Clock::now() - t0).count();
      metrics.compile_ms += compile_ms;

      if (!pso) {
        const std::string msg =
            pso_err ? sanitizeMessage(
                          nsStringToStd([pso_err localizedDescription]))
                    : "unknown pipeline state failure";
        return std::unexpected(PlanError{
            "Metal pipeline creation failed: " + msg,
            "kernel." + k.id + ":" + k.entry_name,
            ErrorRule::PipelineFailed,
            "check register pressure, threadgroup memory, and Metal 3.2 features",
        });
      }

      // Verify reflection bindings: every buffer slot actively read/written by
      // the shader must be explicitly bound in the ExecutionPlan.
      if (refl) {
        for (id<MTLBinding> binding in refl.bindings) {
          if (binding.type != MTLBindingTypeBuffer || !binding.used) continue;
          const uint32_t slot = static_cast<uint32_t>(binding.index);
          const bool found = std::any_of(
              k.bindings.begin(), k.bindings.end(),
              [slot](const KernelBinding& b) { return b.slot == slot; });
          if (!found) {
            return std::unexpected(PlanError{
                "compiled shader requires unbound Metal buffer slot " +
                    std::to_string(slot),
                "kernel." + k.id + ":" + k.entry_name,
                ErrorRule::BindingConflict,
                "declare every shader [[buffer(slot)]] in ExecutionPlan bindings",
            });
          }
        }
      }

      CachedPipeline entry;
      entry.key = key;
      entry.library = lib;
      entry.pso = pso;
      entry.max_total_threads_per_threadgroup =
          static_cast<uint32_t>(pso.maxTotalThreadsPerThreadgroup);
      entry.thread_execution_width =
          static_cast<uint32_t>(pso.threadExecutionWidth);
      entry.static_threadgroup_memory_length =
          static_cast<uint64_t>(pso.staticThreadgroupMemoryLength);
      entry.compiler_warnings = std::move(warnings);

      const size_t storage_idx = pipeline_storage.size();
      pipeline_storage.push_back(std::move(entry));
      pipeline_map.emplace(std::move(key), storage_idx);
      kernel_pipeline_idx[kidx] = storage_idx;
      ++metrics.compilations_made;
      return storage_idx;
    }
  }
};

MetalSession::MetalSession(std::unique_ptr<Impl> impl)
    : impl_(std::move(impl)) {}

MetalSession::~MetalSession() = default;
MetalSession::MetalSession(MetalSession&&) noexcept = default;
MetalSession& MetalSession::operator=(MetalSession&&) noexcept = default;

std::expected<MetalSession, PlanError> MetalSession::create(
    ValidatedPlan plan) {
  id<MTLDevice> dev = MTLCreateSystemDefaultDevice();
  if (!dev) {
    return std::unexpected(PlanError{
        "no Apple Metal GPU device available",
        "MetalSession::create",
        ErrorRule::DeviceUnsupported,
        "run on macOS with an active Metal-capable GPU",
    });
  }
  id<MTLCommandQueue> q = [dev newCommandQueue];
  if (!q) {
    return std::unexpected(PlanError{
        "failed to create MTLCommandQueue",
        "MetalSession::create",
        ErrorRule::DeviceUnsupported,
        "verify Metal GPU process limits and driver health",
    });
  }

  auto impl = std::make_unique<Impl>(std::move(plan), dev, q, queryDeviceInfo(dev));
  return MetalSession(std::move(impl));
}

const ValidatedPlan& MetalSession::plan() const { return impl_->plan; }

const DeviceInfo& MetalSession::deviceInfo() const {
  return impl_->device_info;
}

std::expected<CallMetrics, PlanError> MetalSession::prepare() {
  const auto wall0 = Clock::now();
  CallMetrics metrics;
  const auto alloc_res = impl_->ensureResidentBuffers(metrics);
  if (!alloc_res) return std::unexpected(alloc_res.error());

  for (KernelIdx kidx : impl_->plan.topoOrder()) {
    const auto p_res = impl_->ensureKernelPipeline(kidx, metrics);
    if (!p_res) return std::unexpected(p_res.error());
  }

  const PhysFootprintSample fp = sampleProcessPhysFootprint();
  metrics.phys_footprint_bytes = fp.current_bytes;
  metrics.phys_footprint_peak_bytes = fp.lifetime_peak_bytes;
  metrics.host_wall_ms =
      std::chrono::duration<double, std::milli>(Clock::now() - wall0).count();
  return metrics;
}

std::expected<CallMetrics, PlanError> MetalSession::execute(
    const CallInputs& inputs) {
  const auto wall0 = Clock::now();
  CallMetrics metrics;

  // 1. Resolve all dynamic extents & launch geometries ONCE before GPU work.
  const auto resolved = resolvePlanDispatches(impl_->plan, inputs.extents);
  if (!resolved) return std::unexpected(resolved.error());

  // 2. Allocate resident buffers ONCE (zero-copy AliasOf & pooled scratch).
  const auto alloc_res = impl_->ensureResidentBuffers(metrics);
  if (!alloc_res) return std::unexpected(alloc_res.error());

  // 3. Apply one-time caller-supplied weight uploads if provided on Call 1.
  for (const BufferUpload& w_up : inputs.initial_weights) {
    if (w_up.alloc_idx >= impl_->plan.allocations().size()) {
      return std::unexpected(PlanError{
          "initial_weights references out-of-range alloc_idx",
          "MetalSession::execute",
          ErrorRule::UnknownReference,
          "use a ValidatedPlan AllocIdx",
      });
    }
    const AllocSpec& a = impl_->plan.allocations()[w_up.alloc_idx];
    const ResolvedAlloc& ra = impl_->plan.resolvedAllocs()[w_up.alloc_idx];
    if (a.role != BufferRole::ReadOnlyWeight ||
        !std::holds_alternative<CallerSupplied>(a.backing)) {
      return std::unexpected(PlanError{
          "initial_weights can only initialize CallerSupplied ReadOnlyWeight '" +
              a.id + "'",
          "alloc." + a.id,
          ErrorRule::CallerBufferMismatch,
          "pass per-call inputs via caller_inputs, not initial_weights",
      });
    }
    if (impl_->weight_initialized[ra.root_alloc_idx]) {
      return std::unexpected(PlanError{
          "ReadOnlyWeight '" + a.id + "' was already uploaded and is immutable",
          "alloc." + a.id,
          ErrorRule::ReadOnlyWriteViolation,
          "upload resident weights once on Call 1 and omit on Call 2+",
      });
    }
    if (w_up.data.size() != a.byte_size) {
      return std::unexpected(PlanError{
          "initial weight size mismatch: got " +
              std::to_string(w_up.data.size()) + "B, expected " +
              std::to_string(a.byte_size) + "B",
          "alloc." + a.id,
          ErrorRule::CallerBufferMismatch,
          "provide exact allocation byte_size for initial_weights",
      });
    }
    uint8_t* dst =
        static_cast<uint8_t*>([impl_->phys_buffers[ra.phys_buf_idx] contents]) +
        ra.phys_byte_offset;
    if (!w_up.data.empty()) {
      std::memcpy(dst, w_up.data.data(), w_up.data.size());
    }
    impl_->weight_initialized[ra.root_alloc_idx] = true;
    metrics.weight_bytes_transferred += w_up.data.size();
    metrics.host_to_device_bytes += w_up.data.size();
  }

  // 4. Copy caller inputs into existing resident MTLBuffers (zero allocation).
  for (const BufferUpload& in_up : inputs.caller_inputs) {
    if (in_up.alloc_idx >= impl_->plan.allocations().size()) {
      return std::unexpected(PlanError{
          "caller_inputs references out-of-range alloc_idx",
          "MetalSession::execute",
          ErrorRule::UnknownReference,
          "use a ValidatedPlan AllocIdx",
      });
    }
    const AllocSpec& a = impl_->plan.allocations()[in_up.alloc_idx];
    const ResolvedAlloc& ra = impl_->plan.resolvedAllocs()[in_up.alloc_idx];
    if (a.role == BufferRole::ReadOnlyWeight) {
      return std::unexpected(PlanError{
          "cannot overwrite ReadOnlyWeight '" + a.id + "' via caller_inputs",
          "alloc." + a.id,
          ErrorRule::ReadOnlyWriteViolation,
          "bind mutable inputs as caller_input or mutable_state",
      });
    }
    if (in_up.data.size() > a.byte_size) {
      return std::unexpected(PlanError{
          "caller input size " + std::to_string(in_up.data.size()) +
              "B exceeds allocation byte_size=" + std::to_string(a.byte_size) +
              "B",
          "alloc." + a.id,
          ErrorRule::CallerBufferMismatch,
          "ensure caller input payload fits inside the declared allocation",
      });
    }
    uint8_t* dst =
        static_cast<uint8_t*>([impl_->phys_buffers[ra.phys_buf_idx] contents]) +
        ra.phys_byte_offset;
    if (!in_up.data.empty()) {
      std::memcpy(dst, in_up.data.data(), in_up.data.size());
    }
    metrics.host_to_device_bytes += in_up.data.size();
  }

  // 5. Compile any needed pipelines ONCE & verify threadgroup limits BEFORE
  //    touching a command buffer.
  const auto& topo = impl_->plan.topoOrder();
  std::vector<std::optional<size_t>> active_pipelines(topo.size(), std::nullopt);
  size_t active_launches = 0;

  for (size_t t = 0; t < topo.size(); ++t) {
    const auto* launch =
        std::get_if<LaunchDispatch>(&resolved->per_topo_kernel[t]);
    if (!launch) continue;

    const KernelIdx kidx = topo[t];
    const auto p_res = impl_->ensureKernelPipeline(kidx, metrics);
    if (!p_res) return std::unexpected(p_res.error());

    const CachedPipeline& cp = impl_->pipeline_storage[*p_res];
    const KernelSpec& k = impl_->plan.kernels()[kidx];
    const auto limit = impl_->device.maxThreadsPerThreadgroup;
    const uint64_t xy = static_cast<uint64_t>(launch->tg_x) * launch->tg_y;
    if (launch->tg_x > limit.width || launch->tg_y > limit.height ||
        launch->tg_z > limit.depth ||
        xy > cp.max_total_threads_per_threadgroup / launch->tg_z) {
      return std::unexpected(PlanError{
          "threadgroup exceeds the device axes or pipeline thread limit",
          "kernel." + k.id,
          ErrorRule::ThreadgroupExceeded,
          "reduce tg_x * tg_y * tg_z to <= maxTotalThreadsPerThreadgroup",
      });
    }
    constexpr uint32_t kMaxMetalBufferSlots = 31u;
    for (const KernelBinding& b : k.bindings) {
      if (b.slot >= kMaxMetalBufferSlots) {
        return std::unexpected(PlanError{
            "Metal buffer argument slot " + std::to_string(b.slot) +
                " exceeds Metal compute limit (0..30)",
            "kernel." + k.id,
            ErrorRule::BindingConflict,
            "keep all buffer and scalar binding slots in range 0..30",
        });
      }
    }
    const uint64_t available = impl_->device_info.max_threadgroup_memory_length;
    const auto* array = std::get_if<ArrayLaunch>(&k.launch_abi);
    if (array && array->simd_width != cp.thread_execution_width) {
      return std::unexpected(PlanError{
          "Metal SIMD width differs from the compiled schedule", "kernel." + k.id,
          ErrorRule::DeviceUnsupported, "Compile for this Metal device",
      });
    }
    if (const auto* session = std::get_if<SessionLaunch>(&k.launch_abi);
        session && (session->dynamic_scratch % 16u) != 0u) {
      return std::unexpected(PlanError{
          "dynamic threadgroup memory length " +
              std::to_string(session->dynamic_scratch) +
              " is not a multiple of 16 bytes",
          "kernel." + k.id,
          ErrorRule::InvalidAlignment,
          "round dynamic threadgroup memory allocation to a multiple of 16 bytes",
      });
    }
    if (cp.static_threadgroup_memory_length > available ||
        (array ? array->static_scratch > available
               : std::get<SessionLaunch>(k.launch_abi).dynamic_scratch >
                     available - cp.static_threadgroup_memory_length)) {
      return std::unexpected(PlanError{
          "threadgroup memory exceeds the device limit",
          "kernel." + k.id,
          ErrorRule::ThreadgroupExceeded,
          "reduce dynamic or static threadgroup memory allocation",
      });
    }

    active_pipelines[t] = *p_res;
    ++active_launches;
  }

  // 6. Submit ALL active DAG kernels in ONE batched MTLCommandBuffer with
  //    in-encoder MTLBarrierScopeBuffers between dependent kernels and ONE CPU wait.
  if (active_launches == 0u) {
    metrics.kernels_skipped_empty = topo.size();
  } else {
    @autoreleasepool {
      const auto cb_wall0 = Clock::now();
      id<MTLCommandBuffer> cb = [impl_->queue commandBuffer];
      if (!cb) {
        return std::unexpected(PlanError{
            "Metal commandBuffer allocation returned nil",
            "MetalSession::execute",
            ErrorRule::CommandBufferFailed,
            "check Metal command queue health",
        });
      }
      id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
      if (!enc) {
        return std::unexpected(PlanError{
            "Metal computeCommandEncoder returned nil",
            "MetalSession::execute",
            ErrorRule::CommandBufferFailed,
            "verify command buffer state",
        });
      }

      bool pending_barrier = false;
      uint64_t dispatched = 0;
      uint64_t bound_dynamic_scratch = 0;
      for (size_t t = 0; t < topo.size(); ++t) {
        pending_barrier =
            pending_barrier || impl_->plan.needsBarrierBeforeTopo()[t];
        const auto* launch =
            std::get_if<LaunchDispatch>(&resolved->per_topo_kernel[t]);
        if (!launch) {
          ++metrics.kernels_skipped_empty;
          continue;
        }

        if (dispatched > 0u && pending_barrier) {
          [enc memoryBarrierWithScope:MTLBarrierScopeBuffers];
          pending_barrier = false;
        }

        const KernelIdx kidx = topo[t];
        const KernelSpec& k = impl_->plan.kernels()[kidx];
        assert(active_pipelines[t].has_value());
        const CachedPipeline& cp = impl_->pipeline_storage[*active_pipelines[t]];

        [enc setComputePipelineState:cp.pso];

        for (const KernelBinding& b : k.bindings) {
          if (const auto* ba = std::get_if<BufferArg>(&b.payload)) {
            const PhysBufIdx pidx = impl_->plan.viewPhysicalBuffer(ba->view_idx);
            // Array views keep their full footprint for validation. Their
            // element offset is already present in the compiled index.
            const auto& view = impl_->plan.views()[ba->view_idx];
            const uint64_t off = std::holds_alternative<ArrayLaunch>(k.launch_abi)
                ? impl_->plan.resolvedAllocs()[view.alloc_idx].phys_byte_offset
                : impl_->plan.viewPhysicalByteOffset(ba->view_idx);
            [enc setBuffer:impl_->phys_buffers[pidx]
                    offset:static_cast<NSUInteger>(off)
                   atIndex:static_cast<NSUInteger>(b.slot)];
          }
        }
        for (const ResolvedScalarArg& s : launch->scalars) {
          std::visit(
              Overloaded{
                  [&](uint32_t v) {
                    [enc setBytes:&v
                           length:sizeof(uint32_t)
                          atIndex:static_cast<NSUInteger>(s.slot)];
                  },
                  [&](uint64_t v) {
                    [enc setBytes:&v
                           length:sizeof(uint64_t)
                          atIndex:static_cast<NSUInteger>(s.slot)];
                  },
                  [&](int64_t v) {
                    [enc setBytes:&v
                           length:sizeof(int64_t)
                          atIndex:static_cast<NSUInteger>(s.slot)];
                  },
                  [&](float v) {
                    [enc setBytes:&v
                           length:sizeof(float)
                          atIndex:static_cast<NSUInteger>(s.slot)];
                  },
              },
              s.value);
        }

        const auto* session = std::get_if<SessionLaunch>(&k.launch_abi);
        const uint64_t req_scratch = session ? session->dynamic_scratch : 0u;
        if (req_scratch != bound_dynamic_scratch) {
          [enc setThreadgroupMemoryLength:static_cast<NSUInteger>(req_scratch)
                                  atIndex:0u];
          bound_dynamic_scratch = req_scratch;
        }

        [enc dispatchThreadgroups:MTLSizeMake(launch->grid_x, launch->grid_y,
                                              launch->grid_z)
            threadsPerThreadgroup:MTLSizeMake(launch->tg_x, launch->tg_y,
                                              launch->tg_z)];
        ++dispatched;
        ++metrics.kernel_dispatches;
      }

      [enc endEncoding];
      [cb commit];
      ++metrics.command_buffers_submitted;
      [cb waitUntilCompleted];
      ++metrics.cpu_waits;
      const auto cb_wall1 = Clock::now();

      if (cb.status != MTLCommandBufferStatusCompleted) {
        std::ostringstream os;
        os << "MTLCommandBuffer failed with status="
           << static_cast<int>(cb.status);
        if (cb.error) {
          os << " (" << sanitizeMessage(nsStringToStd([cb.error localizedDescription]))
             << ")";
        }
        return std::unexpected(PlanError{
            os.str(),
            "plan." + impl_->plan.name(),
            ErrorRule::CommandBufferFailed,
            "inspect GPU fault/timeout error and buffer bounds",
        });
      }

      const double gpu_start = cb.GPUStartTime;
      const double gpu_end = cb.GPUEndTime;
      if (gpu_start > 0.0 && gpu_end >= gpu_start) {
        metrics.gpu_completed_ms = (gpu_end - gpu_start) * 1000.0;
      } else {
        metrics.gpu_completed_ms =
            std::chrono::duration<double, std::milli>(cb_wall1 - cb_wall0)
                .count();
      }
    }
  }

  // 7. Copy requested caller outputs and account device-to-host bytes.
  for (const BufferDownload& out_dl : inputs.caller_outputs) {
    if (out_dl.alloc_idx >= impl_->plan.allocations().size()) {
      return std::unexpected(PlanError{
          "caller_outputs references out-of-range alloc_idx",
          "MetalSession::execute",
          ErrorRule::UnknownReference,
          "use a ValidatedPlan AllocIdx",
      });
    }
    const AllocSpec& a = impl_->plan.allocations()[out_dl.alloc_idx];
    const ResolvedAlloc& ra = impl_->plan.resolvedAllocs()[out_dl.alloc_idx];
    if (out_dl.dst.size() > a.byte_size) {
      return std::unexpected(PlanError{
          "caller output destination " + std::to_string(out_dl.dst.size()) +
              "B exceeds allocation byte_size=" + std::to_string(a.byte_size) +
              "B",
          "alloc." + a.id,
          ErrorRule::CallerBufferMismatch,
          "size caller output span <= allocation byte_size",
      });
    }
    const uint8_t* src =
        static_cast<const uint8_t*>(
            [impl_->phys_buffers[ra.phys_buf_idx] contents]) +
        ra.phys_byte_offset;
    if (!out_dl.dst.empty()) {
      std::memcpy(out_dl.dst.data(), src, out_dl.dst.size());
    }
    metrics.device_to_host_bytes += out_dl.dst.size();
  }

  const PhysFootprintSample fp = sampleProcessPhysFootprint();
  metrics.phys_footprint_bytes = fp.current_bytes;
  metrics.phys_footprint_peak_bytes = fp.lifetime_peak_bytes;
  metrics.host_wall_ms =
      std::chrono::duration<double, std::milli>(Clock::now() - wall0).count();
  return metrics;
}

std::expected<std::span<const uint8_t>, PlanError>
MetalSession::readAllocationBytes(AllocIdx alloc_idx) const {
  if (!impl_->resident_buffers_allocated) {
    return std::unexpected(PlanError{
        "resident buffers have not been allocated yet",
        "MetalSession::readAllocationBytes",
        ErrorRule::AllocationFailed,
        "call prepare() or execute() before reading allocation bytes",
    });
  }
  if (alloc_idx >= impl_->plan.allocations().size()) {
    return std::unexpected(PlanError{
        "alloc_idx out of range",
        "MetalSession::readAllocationBytes",
        ErrorRule::UnknownReference,
        "use a valid AllocIdx from ValidatedPlan",
    });
  }
  const AllocSpec& a = impl_->plan.allocations()[alloc_idx];
  const ResolvedAlloc& ra = impl_->plan.resolvedAllocs()[alloc_idx];
  const uint8_t* ptr =
      static_cast<const uint8_t*>(
          [impl_->phys_buffers[ra.phys_buf_idx] contents]) +
      ra.phys_byte_offset;
  return std::span<const uint8_t>(ptr, static_cast<size_t>(a.byte_size));
}

const void* MetalSession::nativeBufferIdentity(AllocIdx alloc_idx) const {
  if (!impl_->resident_buffers_allocated ||
      alloc_idx >= impl_->plan.allocations().size()) {
    return nullptr;
  }
  const PhysBufIdx pidx = impl_->plan.resolvedAllocs()[alloc_idx].phys_buf_idx;
  return (__bridge const void*)impl_->phys_buffers[pidx];
}

uint64_t MetalSession::physicalBufferCount() const {
  return static_cast<uint64_t>(impl_->phys_buffers.size());
}

uint64_t MetalSession::cachedPipelineCount() const {
  return static_cast<uint64_t>(impl_->pipeline_storage.size());
}

uint64_t MetalSession::totalAllocatedBytes() const {
  return impl_->total_allocated_bytes;
}

uint64_t MetalSession::allocatedBytesForRole(BufferRole role) const {
  return impl_->bytes_by_role[static_cast<size_t>(role)];
}

std::optional<PipelineInfo> MetalSession::pipelineInfo(
    KernelIdx kernel_idx) const {
  if (kernel_idx >= impl_->kernel_pipeline_idx.size() ||
      !impl_->kernel_pipeline_idx[kernel_idx].has_value()) {
    return std::nullopt;
  }
  const CachedPipeline& cp =
      impl_->pipeline_storage[*impl_->kernel_pipeline_idx[kernel_idx]];
  return PipelineInfo{
      .kernel_id = impl_->plan.kernels()[kernel_idx].id,
      .cache_key = cp.key,
      .max_total_threads_per_threadgroup = cp.max_total_threads_per_threadgroup,
      .thread_execution_width = cp.thread_execution_width,
      .static_threadgroup_memory_length = cp.static_threadgroup_memory_length,
      .compiler_warnings = cp.compiler_warnings,
  };
}

}  // namespace idris::ml
