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
#include <sys/sysctl.h>
#include <unistd.h>

#include <algorithm>
#include <cassert>
#include <cerrno>
#include <chrono>
#include <cstring>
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
    h = mix(h, std::hash<uint64_t>{}(k.registry_id));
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
    if (slice.offset < info->file_offset || slice.offset > tensor_end ||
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
  if (@available(macOS 26.0, *)) {
    info.supports_apple10 = [dev supportsFamily:MTLGPUFamilyApple10];
    info.supports_metal4 = [dev supportsFamily:MTLGPUFamilyMetal4];
  }
  info.supports_metal3 =
      static_cast<bool>([dev supportsFamily:MTLGPUFamilyMetal3]);
  return info;
}

// Safe math still permits contraction within one expression. Compile every
// source under the same no-contract preamble. Only explicit operations fuse.
bool fixedMath(std::string_view src) {
  if (src.contains("_Pragma") || src.contains("__pragma") || src.contains('\\') ||
      src.contains("##") || src.contains('\0')) return false;
  while (!src.empty()) {
    auto line = src.substr(0, src.find_first_of("\n\r"));
    src.remove_prefix(line.size() + (line.size() < src.size() ? 1u : 0u));
    if (!line.contains("pragma")) continue;
    line.remove_prefix(line.find_first_not_of(" \t"));
    if (line != "#pragma clang fp contract(off)" && line != "#pragma unroll" &&
        line != "#pragma clang loop unroll(full)") return false;
  }
  return true;
}

MTLCompileOptions* makeCompileOptions() {
  if (@available(macOS 26.0, *)) {
    MTLCompileOptions* opts = [[MTLCompileOptions alloc] init];
    opts.languageVersion = MTLLanguageVersion4_0;
    opts.mathMode = MTLMathModeSafe;
    opts.mathFloatingPointFunctions = MTLMathFloatingPointFunctionsPrecise;
    return opts;
  }
  return nil;
}

struct CachedLibrary {
  id<MTLLibrary> library = nil;
  std::string warnings;
};

struct CachedPipeline {
  ProgramCacheKey key;
  id<MTLLibrary> library = nil;
  id<MTLComputePipelineState> pso = nil;
  MTLComputePipelineReflection* reflection = nil;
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
  std::optional<PlanError> fault;

  bool resident_buffers_allocated = false;
  std::vector<id<MTLBuffer>> phys_buffers;
  std::vector<uint64_t> phys_alloc_bytes;
  std::array<uint64_t, 5> bytes_by_role{};
  uint64_t total_allocated_bytes = 0;
  std::vector<bool> weight_initialized;

  std::unordered_map<std::string, CachedLibrary> library_map;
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
    const auto& src = plan.source(kidx);

    ProgramCacheKey key{
        .msl_sha256 = sha256Hex(src),
        .entry_name = k.entry_name,
        .schedule_id = k.schedule_id,
        .arith_contract = k.arith_contract,
        .registry_id = device_info.registry_id,
        .shape_class = k.shape_class,
        .view_layout_sig = plan.kernelViewLayoutSig(kidx),
        .scalar_spec_sig = plan.kernelScalarSpecSig(kidx),
    };

    if (const auto it = pipeline_map.find(key); it != pipeline_map.end()) {
      const auto& cached = pipeline_storage[it->second];
      if (auto error = checkPipeline(k, cached.pso, cached.reflection)) return std::unexpected(*error);
      kernel_pipeline_idx[kidx] = it->second;
      return it->second;
    }

    const auto t0 = Clock::now();
    @autoreleasepool {
      id<MTLLibrary> lib = nil;
      std::string warnings;
      if (const auto lit = library_map.find(key.msl_sha256);
          lit != library_map.end()) {
        lib = lit->second.library;
        warnings = lit->second.warnings;
      } else {
        if (!fixedMath(src)) return std::unexpected(PlanError{"invalid Metal source directive", k.id,
            ErrorRule::ShaderCompileFailed, "use the emitter's fixed arithmetic policy"});
        MTLCompileOptions* opts = makeCompileOptions();
        if (!opts) return std::unexpected(PlanError{"Metal 4 unavailable", k.id,
            ErrorRule::DeviceUnsupported, "use a Metal 4 device and compiler"});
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
        NSString* unit = [@"#pragma clang fp contract(off)\n" stringByAppendingString:ns_src];
        lib = [device newLibraryWithSource:unit options:opts error:&comp_err];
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
              "inspect emitted MSL syntax and Metal 4.0 diagnostics",
          });
        }

        if (comp_err) {
          warnings =
              sanitizeMessage(nsStringToStd([comp_err localizedDescription]));
        }
        library_map.emplace(key.msl_sha256, CachedLibrary{lib, warnings});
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
            "check register pressure, threadgroup memory, and Metal 4.0 features",
        });
      }

      if (auto error = checkPipeline(k, pso, refl)) return std::unexpected(*error);

      CachedPipeline entry;
      entry.key = key;
      entry.library = lib;
      entry.pso = pso;
      entry.reflection = refl;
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

  // A pipeline can be reused with a different grid and different alias offsets.
  // Validate every binding against that kernel, even on a cache hit.
  std::optional<PlanError> checkPipeline(const KernelSpec& k, id<MTLComputePipelineState> pso,
                                         MTLComputePipelineReflection* refl) const {
    const auto bad = [&](const char* what, ErrorRule why = ErrorRule::BindingConflict) {
      return PlanError{what, "kernel." + k.id, why, "match the compiled Metal pipeline"};
    };
    const auto limit = device.maxThreadsPerThreadgroup;
    const auto* array = std::get_if<ArrayLaunch>(&k.launch_abi);
    const uint64_t dynamic = array ? 0u : std::get<SessionLaunch>(k.launch_abi).dynamic_scratch;
    const uint64_t available = device_info.max_threadgroup_memory_length;
    const uint64_t fixed = pso.staticThreadgroupMemoryLength;
    if (k.tg_x > limit.width || k.tg_y > limit.height || k.tg_z > limit.depth ||
        uint64_t{k.tg_x} * k.tg_y > pso.maxTotalThreadsPerThreadgroup / k.tg_z)
      return bad("threadgroup exceeds the pipeline limit", ErrorRule::ThreadgroupExceeded);
    if (@available(macOS 26.0, *)) {
      const auto req = pso.requiredThreadsPerThreadgroup;
      if (req.width && (req.width != k.tg_x || req.height != k.tg_y || req.depth != k.tg_z))
        return bad("threadgroup differs from the pipeline", ErrorRule::ThreadgroupExceeded);
    }
    if (fixed > available || dynamic > available - fixed ||
        (array && (array->static_scratch > available || fixed > array->static_scratch)))
      return bad("threadgroup memory exceeds the plan or device", ErrorRule::ThreadgroupExceeded);
    if (dynamic % 16u) return bad("misaligned threadgroup memory", ErrorRule::InvalidAlignment);
    if (pso.threadExecutionWidth != 32 || (array && array->simd_width != pso.threadExecutionWidth))
      return bad("Metal SIMD width differs from the schedule", ErrorRule::DeviceUnsupported);
    if (!refl || std::ranges::any_of(k.bindings, [](const KernelBinding& b) { return b.slot > 30u; }))
      return bad("missing reflection or invalid Metal argument index");
    for (id<MTLBinding> b in refl.bindings) {
      if (!b.used) continue;
      if (b.type == MTLBindingTypeThreadgroupMemory) {
        if (b.index || !dynamic) return bad("missing threadgroup scratch");
        continue;
      }
      const auto it = std::ranges::find(k.bindings, b.index, &KernelBinding::slot);
      if (b.type != MTLBindingTypeBuffer || it == k.bindings.end()) return bad("unbound Metal argument");
      const auto buf = static_cast<id<MTLBufferBinding>>(b);
      if (const auto* arg = std::get_if<BufferArg>(&it->payload)) {
        const auto v = arg->view_idx;
        const auto a = plan.views()[v].alloc_idx;
        const auto off = array ? plan.resolvedAllocs()[a].phys_byte_offset : plan.viewPhysicalByteOffset(v);
        const auto alignment = buf.bufferAlignment;
        if (alignment && (off % alignment || plan.physicalBuffers()[plan.viewPhysicalBuffer(v)].alignment % alignment))
          return bad("misaligned Metal buffer", ErrorRule::InvalidAlignment);
        if (b.access != MTLBindingAccessReadOnly && arg->access == BindingAccess::ReadOnly)
          return bad("mutable shader argument on read-only binding", ErrorRule::ReadOnlyWriteViolation);
      } else {
        const auto* c = std::get_if<ScalarConstArg>(&it->payload);
        const auto n = c ? std::visit([](auto x) { return sizeof(x); }, c->value)
                         : scalarKindInfo(std::get<ScalarExtentArg>(it->payload).kind).byte_size;
        if (buf.bufferDataSize != n || b.access != MTLBindingAccessReadOnly)
          return bad("Metal scalar argument mismatch");
      }
    }
    return {};
  }

  // Compile every listed kernel or none: a failure forgets the pipelines this
  // call cached, so a half-prepared plan never survives a refusal.
  std::expected<void, PlanError> ensurePipelines(std::span<const KernelIdx> kernels,
                                                 CallMetrics& metrics) {
    const size_t cached = pipeline_storage.size();
    for (KernelIdx kidx : kernels) {
      if (const auto p = ensureKernelPipeline(kidx, metrics); !p) {
        std::erase_if(pipeline_map, [cached](const auto& e) { return e.second >= cached; });
        for (auto& i : kernel_pipeline_idx) {
          if (i && *i >= cached) i.reset();
        }
        pipeline_storage.resize(cached);
        return std::unexpected(p.error());
      }
    }
    return {};
  }
};

MetalSession::MetalSession(std::unique_ptr<Impl> impl)
    : impl_(std::move(impl)) {}

MetalSession::~MetalSession() = default;
MetalSession::MetalSession(MetalSession&&) noexcept = default;
MetalSession& MetalSession::operator=(MetalSession&&) noexcept = default;

std::expected<DeviceInfo, PlanError> MetalSession::probe() {
  if (auto dev = MTLCreateSystemDefaultDevice()) return queryDeviceInfo(dev);
  return std::unexpected(PlanError{"no Metal device", "probe", ErrorRule::DeviceUnsupported,
                                   "select a machine with a Metal GPU"});
}

std::expected<MetalSession, PlanError> MetalSession::create(
    ValidatedPlan plan) {
  id<MTLDevice> dev = MTLCreateSystemDefaultDevice();
  const DeviceInfo facts = queryDeviceInfo(dev);
  // The SoC inventory confirms the requested SKU. Only the actual GPU and
  // pipeline can establish features, SIMD width, and dispatch limits.
  char soc[128]{};
  size_t len = sizeof(soc);
  const bool m2 = plan.profile() == MetalProfile::M2Max;
  if (!dev || !facts.registry_id || !facts.has_unified_memory || !facts.supports_metal4 ||
      (m2 ? !facts.supports_apple8 || facts.supports_apple9 : !facts.supports_apple10) ||
      sysctlbyname("machdep.cpu.brand_string", soc, &len, nullptr, 0) != 0 ||
      std::string_view(soc, strnlen(soc, sizeof(soc))) != (m2 ? "Apple M2 Max" : "Apple M5 Ultra")) {
    return std::unexpected(PlanError{
        "selected Metal profile does not match this machine or device",
        "MetalSession::create",
        ErrorRule::DeviceUnsupported,
        "run on the selected Apple SoC with Metal 4 capability",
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

  auto impl = std::make_unique<Impl>(std::move(plan), dev, q, facts);
  return MetalSession(std::move(impl));
}

const ValidatedPlan& MetalSession::plan() const { return impl_->plan; }

const DeviceInfo& MetalSession::deviceInfo() const {
  return impl_->device_info;
}

std::expected<CallMetrics, PlanError> MetalSession::prepare() {
  if (impl_->fault) return std::unexpected(*impl_->fault);
  const auto wall0 = Clock::now();
  CallMetrics metrics;
  if (const auto p = impl_->ensurePipelines(impl_->plan.topoOrder(), metrics); !p) {
    return std::unexpected(p.error());
  }
  const auto alloc_res = impl_->ensureResidentBuffers(metrics);
  if (!alloc_res) return std::unexpected(alloc_res.error());

  const PhysFootprintSample fp = sampleProcessPhysFootprint();
  metrics.phys_footprint_bytes = fp.current_bytes;
  metrics.phys_footprint_peak_bytes = fp.lifetime_peak_bytes;
  metrics.host_wall_ms =
      std::chrono::duration<double, std::milli>(Clock::now() - wall0).count();
  return metrics;
}

std::expected<CallMetrics, PlanError> MetalSession::execute(
    const CallInputs& inputs) {
  if (impl_->fault) return std::unexpected(*impl_->fault);
  const auto wall0 = Clock::now();
  CallMetrics metrics;

  // 1. Resolve all dynamic extents & launch geometries ONCE before GPU work.
  const auto resolved = resolvePlanDispatches(impl_->plan, inputs.extents);
  if (!resolved) return std::unexpected(resolved.error());

  // 2. Check every transfer before any resident byte changes: exact sizes,
  //    one transfer per allocation, immutable weights and complete inputs.
  const auto& allocs = impl_->plan.allocations();
  std::vector<uint8_t> seen(allocs.size(), 0u);
  const auto initialized = [&](AllocIdx i) {
    return impl_->resident_buffers_allocated &&
           impl_->weight_initialized[impl_->plan.resolvedAllocs()[i].root_alloc_idx];
  };
  enum : uint8_t { Weight = 1u, Input = 2u, Output = 4u };
  const auto check = [&](AllocIdx idx, size_t bytes, uint8_t kind) -> std::optional<PlanError> {
    if (idx >= allocs.size()) {
      return PlanError{"transfer references an out-of-range alloc_idx", "MetalSession::execute",
                       ErrorRule::UnknownReference, "use a ValidatedPlan AllocIdx"};
    }
    const AllocSpec& a = allocs[idx];
    const bool weight = impl_->plan.allocations()[impl_->plan.resolvedAllocs()[idx].root_alloc_idx].role ==
                        BufferRole::ReadOnlyWeight;
    const bool supplied = std::holds_alternative<CallerSupplied>(a.backing);
    const struct { bool bad; const char* what; ErrorRule why; } rules[] = {
        {(seen[idx] & kind) != 0u, "duplicate transfer for one allocation", ErrorRule::CallerBufferMismatch},
        {bytes != a.byte_size, "transfer size differs from the allocation byte_size", ErrorRule::CallerBufferMismatch},
        {kind == Weight && (!weight || !supplied),
         "initial_weights can only initialize a CallerSupplied ReadOnlyWeight", ErrorRule::CallerBufferMismatch},
        {kind == Weight && initialized(idx),
         "ReadOnlyWeight was already uploaded and is immutable", ErrorRule::ReadOnlyWriteViolation},
        {kind == Input && weight, "cannot overwrite a ReadOnlyWeight via caller_inputs", ErrorRule::ReadOnlyWriteViolation},
        {kind == Input && (!supplied || a.role != BufferRole::CallerInput),
         "caller_inputs requires a caller-supplied input", ErrorRule::CallerBufferMismatch},
        {kind == Output && a.role != BufferRole::CallerOutput,
         "caller_outputs requires an output allocation", ErrorRule::CallerBufferMismatch},
    };
    seen[idx] |= kind;
    for (const auto& r : rules) {
      if (r.bad) return PlanError{r.what, "alloc." + a.id, r.why, "pass exactly one full payload per allocation"};
    }
    return std::nullopt;
  };
  std::optional<PlanError> refused;
  for (const auto& w : inputs.initial_weights) refused = refused ? refused : check(w.alloc_idx, w.data.size(), Weight);
  for (const auto& in : inputs.caller_inputs) refused = refused ? refused : check(in.alloc_idx, in.data.size(), Input);
  for (const auto& o : inputs.caller_outputs) refused = refused ? refused : check(o.alloc_idx, o.dst.size(), Output);
  for (AllocIdx i = 0; !refused && i < allocs.size(); ++i) {
    const AllocSpec& a = allocs[i];
    const bool owed = std::holds_alternative<CallerSupplied>(a.backing) && a.byte_size > 0u &&
        (a.role == BufferRole::CallerInput ? !(seen[i] & Input)
         : a.role == BufferRole::ReadOnlyWeight &&
               !initialized(i) && !(seen[i] & Weight));
    if (owed) {
      refused = PlanError{"caller-supplied allocation has no payload for this call", "alloc." + a.id,
                          ErrorRule::CallerBufferMismatch, "supply every caller input and each weight once"};
    }
  }
  if (refused) return std::unexpected(*refused);

  // 3. Check every kernel before touching resident buffers.
  const auto& topo = impl_->plan.topoOrder();
  if (const auto p = impl_->ensurePipelines(topo, metrics); !p) return std::unexpected(p.error());
  // 4. Allocate once, after launch and transfer validation.
  if (const auto a = impl_->ensureResidentBuffers(metrics); !a) return std::unexpected(a.error());
  // 5. Write weights and inputs into the resident buffers (zero allocation).
  const auto resident = [&](AllocIdx idx) {
    const ResolvedAlloc& ra = impl_->plan.resolvedAllocs()[idx];
    return static_cast<uint8_t*>([impl_->phys_buffers[ra.phys_buf_idx] contents]) + ra.phys_byte_offset;
  };
  for (const BufferUpload& w : inputs.initial_weights) {
    if (!w.data.empty()) std::memcpy(resident(w.alloc_idx), w.data.data(), w.data.size());
    impl_->weight_initialized[impl_->plan.resolvedAllocs()[w.alloc_idx].root_alloc_idx] = true;
    metrics.weight_bytes_transferred += w.data.size();
    metrics.host_to_device_bytes += w.data.size();
  }
  for (const BufferUpload& in : inputs.caller_inputs) {
    if (!in.data.empty()) std::memcpy(resident(in.alloc_idx), in.data.data(), in.data.size());
    metrics.host_to_device_bytes += in.data.size();
  }

  // 6. Submit ALL active DAG kernels in ONE batched MTLCommandBuffer with
  //    in-encoder MTLBarrierScopeBuffers between dependent kernels and ONE CPU wait.
  if (std::ranges::none_of(resolved->per_topo_kernel, [](const auto& d) {
        return std::holds_alternative<LaunchDispatch>(d); })) {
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

      uint64_t dispatched = 0;
      uint64_t bound_dynamic_scratch = 0;
      for (size_t t = 0; t < topo.size(); ++t) {
        const auto* launch =
            std::get_if<LaunchDispatch>(&resolved->per_topo_kernel[t]);
        if (!launch) {
          ++metrics.kernels_skipped_empty;
          continue;
        }

        const KernelIdx kidx = topo[t];
        const KernelSpec& k = impl_->plan.kernels()[kidx];
        if (dispatched && !k.depends_on.empty()) [enc memoryBarrierWithScope:MTLBarrierScopeBuffers];
        const CachedPipeline& cp = impl_->pipeline_storage[*impl_->kernel_pipeline_idx[kidx]];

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
        impl_->fault = PlanError{os.str(), "plan." + impl_->plan.name(), ErrorRule::CommandBufferFailed,
                                 "discard the session and inspect GPU fault and buffer bounds"};
        return std::unexpected(*impl_->fault);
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
    if (!out_dl.dst.empty()) {
      std::memcpy(out_dl.dst.data(), resident(out_dl.alloc_idx), out_dl.dst.size());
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
  if (impl_->fault) return std::unexpected(*impl_->fault);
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
