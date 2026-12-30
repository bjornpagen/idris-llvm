// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Resident Apple Metal host runtime implementation.
#include "MetalSession.h"

#include <libproc.h>
#include <mach/mach.h>
#include <mach/task_info.h>
#include <unistd.h>

#include <algorithm>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstring>
#include <type_traits>
#include <unordered_map>
#include <utility>

namespace idris::ml {

namespace {

using Clock = std::chrono::steady_clock;
constexpr size_t metalSlots = 31;
using Buffers = std::span<const id<MTLBuffer>>;

double elapsed(Clock::time_point start) {
  return std::chrono::duration<double, std::milli>(Clock::now() - start).count();
}

CallMetrics completed(CallMetrics metrics, Clock::time_point start) {
  const auto fp = sampleProcessPhysFootprint();
  metrics.phys_footprint_bytes = fp.current_bytes;
  metrics.phys_footprint_peak_bytes = fp.lifetime_peak_bytes;
  metrics.host_wall_ms = elapsed(start);
  return metrics;
}

bool overlap(uint64_t a, uint64_t n, uint64_t b, uint64_t m) {
  return n && m && (a < b ? b - a < n : a - b < m);
}

uint64_t bufferLength(const PhysicalBufferSpec& spec) { return std::max<uint64_t>(spec.byte_size, 16); }
MTLSize grid(const LaunchDispatch& d) { return MTLSizeMake(d.grid_x, d.grid_y, d.grid_z); }
MTLSize block(const LaunchDispatch& d) { return MTLSizeMake(d.tg_x, d.tg_y, d.tg_z); }
bool sameSize(MTLSize a, MTLSize b) { return a.width == b.width && a.height == b.height && a.depth == b.depth; }

bool sameScalar(const ResolvedScalarArg& arg, const ResolvedScalarArg& expected) {
  return arg.slot == expected.slot && std::visit([&]<class T>(const T& value) {
    auto actual = std::get_if<T>(&arg.value);
    return actual && !std::memcmp(actual, &value, sizeof(T));
  }, expected.value);
}

struct ProgramCacheKeyHash {
  size_t operator()(const ProgramCacheKey& k) const noexcept {
    auto mix = [](size_t h, size_t v) noexcept { return h ^ (v + 0x9e3779b97f4a7c15ULL + (h << 6u) + (h >> 2u)); };
    return mix(mix(std::hash<std::string>{}(k.code_digest), std::hash<std::string>{}(k.entry_name)),
               std::hash<uint64_t>{}(k.registry_id));
  }
};

std::string nsStringToStd(NSString* s) {
  if (!s) return {};
  const char* p = [s UTF8String];
  return p ? std::string(p) : std::string{};
}

std::string sanitizeMessage(std::string s, size_t max_len = 512u) {
  std::replace_if(s.begin(), s.end(), [](char c) { return c == '\r' || c == '\t'; }, ' ');
  if (s.size() > max_len) { s.resize(max_len - 3u); s += "..."; }
  return s;
}

std::string nsErrText(NSError* err, const char* fallback) {
  return err ? sanitizeMessage(nsStringToStd(err.localizedDescription)) : std::string(fallback);
}

auto fail(std::string what, std::string where, ErrorRule why, std::string guidance) {
  return std::unexpected(PlanError{std::move(what), std::move(where), why, std::move(guidance)});
}

DeviceInfo queryDeviceInfo(id<MTLDevice> dev) {
  DeviceInfo info{};
  static_cast<IdrisMetalFacts&>(info) = idrisMetalFacts(dev);
  info.name = nsStringToStd(dev.name);
  info.registry_id = static_cast<uint64_t>(dev.registryID);
  info.recommended_max_working_set_bytes = static_cast<uint64_t>(dev.recommendedMaxWorkingSetSize);
  info.max_buffer_length = static_cast<uint64_t>(dev.maxBufferLength);
  info.max_threadgroup_memory_length = static_cast<uint64_t>(dev.maxThreadgroupMemoryLength);
  info.has_unified_memory = static_cast<bool>(dev.hasUnifiedMemory);
  return info;
}

struct CachedLibrary {
  id<MTLLibrary> library = nil;
  std::string warnings;
};

struct CachedPipeline {
  ProgramCacheKey key;
  id<MTLComputePipelineState> pso = nil;
  MTLComputePipelineReflection* reflection = nil;
  std::string compiler_warnings;
};

std::expected<id<MTLBuffer>, PlanError> allocateSharedBuffer(
    id<MTLDevice> dev, uint64_t bytes, uint64_t alignment,
    const std::string& where, const DeviceInfo& device_info) {
  const uint64_t alloc_len = std::max<uint64_t>(bytes, 16u);
  if (alloc_len > device_info.max_buffer_length)
    return fail("buffer size " + std::to_string(alloc_len) +
                    " exceeds device maxBufferLength=" +
                    std::to_string(device_info.max_buffer_length),
                where, ErrorRule::AllocationFailed,
                "shard or partition allocations within device maxBufferLength");
  id<MTLBuffer> buf = [dev newBufferWithLength:static_cast<NSUInteger>(alloc_len)
                                          options:MTLResourceStorageModeShared];
  if (!buf)
    return fail("Metal newBufferWithLength failed (OOM) for " +
                    std::to_string(alloc_len) + " bytes",
                where, ErrorRule::AllocationFailed,
                "reduce working set below recommendedMaxWorkingSetSize");
  if (!buf.gpuAddress || buf.gpuAddress % alignment != 0u)
    return fail("Metal buffer does not satisfy the declared alignment",
                where, ErrorRule::InvalidAlignment,
                "Use a supported backing alignment");
  return buf;
}

}  // namespace

PhysFootprintSample sampleProcessPhysFootprint() {
  uint64_t cur = 0;
  uint64_t peak = 0;
  task_vm_info_data_t vm{};
  mach_msg_type_number_t count = TASK_VM_INFO_COUNT;
  if (task_info(mach_task_self(), TASK_VM_INFO,
                reinterpret_cast<task_info_t>(&vm), &count) == KERN_SUCCESS) {
    cur = static_cast<uint64_t>(vm.phys_footprint);
    peak = cur;
#ifdef TASK_VM_INFO_REV2_COUNT
    if (count >= TASK_VM_INFO_REV2_COUNT) {
      peak = std::max(cur, static_cast<uint64_t>(vm.ledger_phys_footprint_peak));
    }
#endif
  }
  rusage_info_v4 ru{};
  if (proc_pid_rusage(getpid(), RUSAGE_INFO_V4,
                      reinterpret_cast<rusage_info_t*>(&ru)) == 0) {
    if (cur == 0u) cur = static_cast<uint64_t>(ru.ri_phys_footprint);
    peak = std::max(peak, static_cast<uint64_t>(ru.ri_lifetime_max_phys_footprint));
  }
  return PhysFootprintSample{cur, peak};
}

struct RingBuffers::Impl {
  id<MTLDevice> device = nil;
  uint64_t elem_bytes = 0;
  std::vector<id<MTLBuffer>> buffers;
};

RingBuffers::RingBuffers(std::unique_ptr<Impl> impl) : impl_(std::move(impl)) {}
RingBuffers::~RingBuffers() = default;
RingBuffers::RingBuffers(RingBuffers&&) noexcept = default;
RingBuffers& RingBuffers::operator=(RingBuffers&&) noexcept = default;

size_t RingBuffers::count() const { return impl_ ? impl_->buffers.size() : 0u; }

std::span<uint8_t> RingBuffers::at(size_t index) {
  if (!impl_ || index >= impl_->buffers.size()) return {};
  return {static_cast<uint8_t*>([impl_->buffers[index] contents]),
          static_cast<size_t>(impl_->elem_bytes)};
}

std::span<const uint8_t> RingBuffers::at(size_t index) const {
  if (!impl_ || index >= impl_->buffers.size()) return {};
  return {static_cast<const uint8_t*>([impl_->buffers[index] contents]),
          static_cast<size_t>(impl_->elem_bytes)};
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

  std::expected<void, PlanError> setFaultVoid(
      std::string what, std::string where, std::string guidance) {
    fault = PlanError{std::move(what), std::move(where), ErrorRule::CommandBufferFailed, std::move(guidance)};
    return std::unexpected(*fault);
  }

  bool resident_buffers_allocated = false;
  uint64_t next_dispatch_ordinal = 1;
  std::vector<id<MTLBuffer>> phys_buffers;
  std::vector<bool> weight_initialized;

  std::unordered_map<std::string, CachedLibrary> library_map;
  std::vector<CachedPipeline> pipeline_storage;
  std::unordered_map<ProgramCacheKey, size_t, ProgramCacheKeyHash> pipeline_map;
  std::vector<std::optional<size_t>> kernel_pipeline_idx;
  mutable std::vector<uint8_t> seen_scratch;
  mutable std::vector<std::pair<uintptr_t, uintptr_t>> ranges_scratch;

  AllocIdx rootIdx(AllocIdx i) const { return plan.resolvedAllocs()[i].root_alloc_idx; }

  std::expected<void, PlanError> ensureResidentBuffers(CallMetrics& metrics) {
    const auto& phys_specs = plan.physicalBuffers();
    std::vector<id<MTLBuffer>> new_bufs;
    new_bufs.reserve(phys_specs.size());
    std::vector<bool> new_weight_init(plan.allocations().size(), false);
    uint64_t total_bytes = 0, made = 0, h2d = 0, weight_xfer = 0;

    for (size_t i = 0; i < phys_specs.size(); ++i) {
      const auto& pb = phys_specs[i];
      const auto& backing = plan.allocations()[pb.member_allocs.front()].backing;
      assert(!std::holds_alternative<AliasOf>(backing));
      const uint64_t alloc_len = bufferLength(pb);
      const std::string where = "phys_buf[" + std::to_string(i) + "](" +
                                plan.allocations()[pb.member_allocs.front()].id + ")";
      auto buf_res = allocateSharedBuffer(device, pb.byte_size, pb.alignment, where, device_info);
      if (!buf_res) return std::unexpected(buf_res.error());
      id<MTLBuffer> buf = *buf_res;
      ++made;
      total_bytes += alloc_len;
      if (device_info.recommended_max_working_set_bytes &&
          total_bytes > device_info.recommended_max_working_set_bytes)
        return fail("total resident allocation exceeds device recommended working set",
                    "phys_buf." + std::to_string(pb.phys_idx), ErrorRule::AllocationFailed,
                    "reduce plan footprint or tile size");
      void* ptr = [buf contents];
      assert(ptr != nullptr);
      if (const auto* st = std::get_if<SafetensorsSlice>(&backing)) {
        // The immutable image is exactly what passed the plan seal and
        // directory check. Binding never resolves a filename a second time.
        std::memcpy(ptr, plan.weights_[st->image].get() + st->offset, st->bytes);
        std::memset(static_cast<uint8_t*>(ptr) + st->bytes, 0, alloc_len - st->bytes);
        h2d += st->bytes;
        weight_xfer += st->bytes;
        new_weight_init[pb.member_allocs.front()] = true;
      } else {
        const AllocSpec& head = plan.allocations()[pb.member_allocs.front()];
        const int fill = head.role == BufferRole::CallerOutput ? 0xFF : 0;
        std::memset(ptr, fill, alloc_len);
      }
      new_bufs.push_back(buf);
    }
    plan.weights_.clear();
    phys_buffers = std::move(new_bufs);
    weight_initialized = std::move(new_weight_init);
    resident_buffers_allocated = true;
    metrics.allocations_made += made;
    metrics.bytes_allocated += total_bytes;
    metrics.host_to_device_bytes += h2d;
    metrics.weight_bytes_transferred += weight_xfer;
    return {};
  }

  std::expected<void, PlanError> ensureKernelPipeline(KernelIdx kidx, CallMetrics& metrics) {
    const KernelSpec& k = plan.kernels()[kidx];
    const auto& program = plan.program(k);
    const auto& src = program.source;
    ProgramCacheKey key{program.digest,program.entry,device_info.registry_id};

    if (const auto it = pipeline_map.find(key); it != pipeline_map.end()) {
      const auto& cached = pipeline_storage[it->second];
      if (auto error = checkPipeline(k, cached.pso, cached.reflection)) return std::unexpected(*error);
      kernel_pipeline_idx[kidx] = it->second;
      return {};
    }

    const auto t0 = Clock::now();
    @autoreleasepool {
      id<MTLLibrary> lib = nil;
      std::string warnings;
      if (const auto lit = library_map.find(key.code_digest);
          lit != library_map.end()) {
        lib = lit->second.library;
        warnings = lit->second.warnings;
      } else {
        // Static source policy (fixedMath, M2Max tensor ban, UTF-8) is enforced ONCE in ValidatedPlan::decode.
        MTLCompileOptions* opts = idrisMetalOptions();
        if (!opts) return fail("Metal 4 unavailable", k.id,
            ErrorRule::DeviceUnsupported, "use a Metal 4 device and compiler");
        NSString* unit = [NSString stringWithUTF8String:src.c_str()];
        if (!unit) return fail("Metal source is not valid UTF-8", "kernel." + k.id,
            ErrorRule::ShaderCompileFailed, "emit valid UTF-8 Metal Shading Language source");

        NSError* comp_err = nil;
        lib = [device newLibraryWithSource:unit options:opts error:&comp_err];
        if (comp_err) warnings = nsErrText(comp_err, "");
        if (!lib) return fail("Metal library compilation failed: " + nsErrText(comp_err, "unknown Metal compiler failure"),
            "kernel." + k.id + " (" + program.digest + ")", ErrorRule::ShaderCompileFailed,
            "inspect emitted MSL syntax and Metal 4.0 diagnostics");
        library_map.emplace(key.code_digest, CachedLibrary{lib, warnings});
      }

      NSString* ns_entry = [NSString stringWithUTF8String:program.entry.c_str()];
      id<MTLFunction> fn = [lib newFunctionWithName:ns_entry];
      if (!fn || fn.functionType != MTLFunctionTypeKernel) return fail(
          "kernel entry '" + program.entry + "' not found in compiled library",
          "kernel." + k.id + " (" + program.digest + ")", ErrorRule::PipelineFailed,
          "match the GPUP entry to kernel void <entry>(...)");

      NSError* pso_err = nil;
      MTLAutoreleasedComputePipelineReflection refl = nil;
      id<MTLComputePipelineState> pso =
          [device newComputePipelineStateWithFunction:fn
                                              options:MTLPipelineOptionBindingInfo
                                           reflection:&refl
                                                error:&pso_err];
      metrics.compile_ms += elapsed(t0);
      const auto message = nsErrText(pso_err, "");
      if (!pso) return fail("Metal pipeline creation failed: " + nsErrText(pso_err, "unknown pipeline state failure"),
          "kernel." + k.id + ":" + program.entry, ErrorRule::PipelineFailed,
          "check register pressure, threadgroup memory, and Metal 4.0 features");
      if (auto error = checkPipeline(k, pso, refl)) return std::unexpected(*error);

      warnings += message;
      const size_t storage_idx = pipeline_storage.size();
      pipeline_storage.push_back({key, pso, refl, std::move(warnings)});
      pipeline_map.emplace(std::move(key), storage_idx);
      kernel_pipeline_idx[kidx] = storage_idx;
      ++metrics.compilations_made;
      return {};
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
    const auto& program = plan.program(k);
    const uint64_t dynamic = program.dynamic_scratch;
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
    if (program.static_scratch > available || dynamic > available - program.static_scratch ||
        fixed > program.static_scratch)
      return bad("threadgroup memory exceeds the plan or device", ErrorRule::ThreadgroupExceeded);
    if (pso.threadExecutionWidth != 32)
      return bad("Metal SIMD width differs from the schedule", ErrorRule::DeviceUnsupported);
    if (!refl) return bad("missing reflection");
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
        const auto off = plan.bindingOffset(k,v);
        const auto alignment = buf.bufferAlignment;
        if (alignment && (off % alignment || plan.physicalBuffers()[plan.viewPhysicalBuffer(v)].alignment % alignment))
          return bad("misaligned Metal buffer", ErrorRule::InvalidAlignment);
        if (b.access != MTLBindingAccessReadOnly && arg->access == BindingAccess::ReadOnly)
          return bad("mutable shader argument on read-only binding", ErrorRule::ReadOnlyWriteViolation);
      } else {
        const auto* c = std::get_if<ScalarConstArg>(&it->payload);
        const auto kind = c ? scalarKindOf(c->value) : std::get<ScalarExtentArg>(it->payload).kind;
        const auto type = kind == ScalarKind::I64 ? MTLDataTypeLong :
                          kind == ScalarKind::U64 ? MTLDataTypeULong :
                          kind == ScalarKind::U32 ? MTLDataTypeUInt : MTLDataTypeFloat;
        if (buf.bufferDataType != type || buf.bufferDataSize != scalarKindBytes(kind) ||
            b.access != MTLBindingAccessReadOnly)
          return bad("Metal scalar argument mismatch");
      }
    }
    return {};
  }

  // Publish pipelines and resident weights together. A failed weight load
  // must not expose a prepared pipeline or retain a staged library.
  std::expected<void, PlanError> ensurePrepared(CallMetrics& metrics) {
    if (resident_buffers_allocated) return {};
    std::expected<void, PlanError> result;
    for (KernelIdx k = 0; result && k < plan.kernels().size(); ++k)
      result = ensureKernelPipeline(k,metrics);
    library_map.clear();
    pipeline_map.clear();
    if (result) result = ensureResidentBuffers(metrics);
    if (!result) {
      pipeline_storage.clear();
      for (auto& i : kernel_pipeline_idx) i.reset();
    }
    return result;
  }

  void encode(id<MTLComputeCommandEncoder> enc, KernelIdx i, Buffers buffers,
              const LaunchDispatch& launch, uint64_t& scratch) const {
    const auto& k = plan.kernels()[i];
    [enc setComputePipelineState:pipeline_storage[*kernel_pipeline_idx[i]].pso];
    for (const auto& b : k.bindings) if (const auto* arg = std::get_if<BufferArg>(&b.payload)) {
      const auto v = arg->view_idx;
      [enc setBuffer:buffers[plan.viewPhysicalBuffer(v)] offset:plan.bindingOffset(k,v) atIndex:b.slot];
    }
    for (const auto& s : launch.scalars)
      std::visit([&](const auto& v) { [enc setBytes:&v length:sizeof(v) atIndex:s.slot]; }, s.value);
    if (const auto bytes = plan.program(k).dynamic_scratch; bytes != scratch) {
      [enc setThreadgroupMemoryLength:bytes atIndex:0];
      scratch = bytes;
    }
    [enc dispatchThreadgroups:grid(launch) threadsPerThreadgroup:block(launch)];
  }

  void encodePlan(id<MTLComputeCommandEncoder> enc,
                  const std::vector<KernelDispatch>& dispatches,
                  Buffers buffers, CallMetrics& metrics) const {
    uint64_t bound_dynamic_scratch = 0;
    for (KernelIdx kidx = 0; kidx < plan.kernels().size(); ++kidx) {
      const auto* launch = std::get_if<LaunchDispatch>(&dispatches[kidx]);
      if (!launch) {
        ++metrics.kernels_skipped_empty;
        continue;
      }
      if (metrics.kernel_dispatches && !plan.kernels()[kidx].depends_on.empty())
        [enc memoryBarrierWithScope:MTLBarrierScopeBuffers];
      encode(enc, kidx, buffers, *launch, bound_dynamic_scratch);
      ++metrics.kernel_dispatches;
    }
  }

  template <class EncodeFn>
  std::expected<void, PlanError> submitBatch(
      CallMetrics& metrics, bool require_gpu_timestamps, EncodeFn&& encode_fn) {
    @autoreleasepool {
      const auto t0 = Clock::now();
      id<MTLCommandBuffer> cb = [queue commandBuffer];
      id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
      if (!enc)
        return setFaultVoid(
            cb ? "Metal computeCommandEncoder returned nil"
               : "Metal commandBuffer allocation returned nil",
            "MetalSession::execute", "verify the queue and command buffer");

      encode_fn(enc);
      [enc endEncoding];
      [cb commit];
      ++metrics.command_buffers_submitted;
      [cb waitUntilCompleted];
      ++metrics.cpu_waits;
      metrics.host_wall_ms = elapsed(t0);

      if (cb.status != MTLCommandBufferStatusCompleted) {
        std::string msg = "MTLCommandBuffer failed with status=" +
                          std::to_string(static_cast<int>(cb.status));
        if (cb.error) msg += " (" + nsErrText(cb.error, "") + ")";
        return setFaultVoid(std::move(msg), "plan." + plan.name(),
                            "discard the session and inspect GPU fault and buffer bounds");
      }

      const double gpu_start = cb.GPUStartTime;
      const double gpu_end = cb.GPUEndTime;
      if (gpu_start > 0.0 && gpu_end > gpu_start) {
        metrics.gpu_start_s = gpu_start;
        metrics.gpu_end_s = gpu_end;
        metrics.gpu_completed_ms = (gpu_end - gpu_start) * 1000.0;
      }
      if (require_gpu_timestamps && metrics.kernel_dispatches &&
          (!(metrics.gpu_completed_ms > 0) || !std::isfinite(metrics.gpu_completed_ms)))
        return setFaultVoid("completed dispatch has no valid GPU timestamps",
                            "MetalSession::execute",
                            "refused before copying outputs; discard this session");
      if (metrics.kernel_dispatches)
        metrics.dispatch_ordinal = next_dispatch_ordinal++;
      return {};
    }
  }
};

MetalSession::MetalSession(std::unique_ptr<Impl> impl)
    : impl_(std::move(impl)) {}

MetalSession::~MetalSession() = default;
MetalSession::MetalSession(MetalSession&&) noexcept = default;
MetalSession& MetalSession::operator=(MetalSession&&) noexcept = default;

static std::expected<DeviceInfo, PlanError> probeDevice(id<MTLDevice> dev,
                                                       std::optional<Profile> profile) {
  if (!dev) return fail("no Metal device", "probe", ErrorRule::DeviceUnsupported,
                        "select a machine with a Metal GPU");
  const DeviceInfo facts = queryDeviceInfo(dev);
  if (!profile) return facts;
  const auto* requested = productFor(*profile);
  if (!requested || !facts.target || requested->name != facts.target)
    return fail("selected Metal profile does not match this machine or device",
                "MetalSession::probe", ErrorRule::DeviceUnsupported,
                "select a reviewed Mac with Metal 4 and a matching SDK and GPU family");
  return facts;
}

std::expected<DeviceInfo, PlanError> MetalSession::probe(std::optional<Profile> profile) {
  return probeDevice(MTLCreateSystemDefaultDevice(),profile);
}

std::expected<MetalSession, PlanError> MetalSession::create(ValidatedPlan plan) {
  id<MTLDevice> dev = MTLCreateSystemDefaultDevice();
  auto facts = probeDevice(dev,plan.profile());
  if (!facts) return std::unexpected(facts.error());
  if (plan.kernels().empty())
    return fail("empty result needs no Metal session", "MetalSession::create",
                ErrorRule::InvalidLayout, "probe the profile and return the empty result");
  id<MTLCommandQueue> q = [dev newCommandQueue];
  if (!q)
    return fail("failed to create MTLCommandQueue", "MetalSession::create",
                ErrorRule::DeviceUnsupported, "verify Metal GPU process limits and driver health");
  return MetalSession(std::make_unique<Impl>(std::move(plan), dev, q, std::move(*facts)));
}

const ValidatedPlan& MetalSession::plan() const { return impl_->plan; }

const DeviceInfo& MetalSession::deviceInfo() const { return impl_->device_info; }

std::expected<CallMetrics, PlanError> MetalSession::prepare() {
  if (impl_->fault) return std::unexpected(*impl_->fault);
  const auto wall0 = Clock::now();
  CallMetrics metrics;
  if (auto p = impl_->ensurePrepared(metrics); !p) return std::unexpected(p.error());

  return completed(metrics, wall0);
}

std::expected<void, PlanError> MetalSession::encodeChecked(id<MTLComputeCommandEncoder> enc,
    KernelIdx idx, Buffers slots, std::span<const ResolvedScalarArg> scalars,
    MTLSize requestedGrid, MTLSize requestedBlock) const {
  const auto bad = [](const char* what, ErrorRule why = ErrorRule::BindingConflict) {
    return std::unexpected(PlanError{what, "MetalSession::encodeChecked", why,
        "use the prepared single dispatch and its exact caller bindings"});
  };
  if (!impl_ || idx || plan().kernels().size() != 1 || !impl_->resident_buffers_allocated ||
      !impl_->kernel_pipeline_idx.front()) return bad("unprepared or non-single dispatch", ErrorRule::PipelineFailed);
  if (impl_->fault) return std::unexpected(*impl_->fault);
  const auto& cp = impl_->pipeline_storage[*impl_->kernel_pipeline_idx.front()];
  if (!enc || enc.device != impl_->device || cp.pso.device != impl_->device ||
      enc.device.registryID != cp.key.registry_id || cp.key.registry_id != deviceInfo().registry_id)
    return bad("foreign encoder or pipeline", ErrorRule::DeviceUnsupported);
  const auto& k = plan().kernels().front();
  // Only declared scalar slots witness extents. Grid dimensions cannot
  // recover an extent lost to ceiling division.
  auto extents = ExtentValues::forPlan(plan());
  for (const auto& s : scalars) {
    if (s.slot >= k.bindings.size()) return bad("unknown scalar slot");
    if (const auto* e = std::get_if<ScalarExtentArg>(&k.bindings[s.slot].payload))
      extents.values[e->extent_idx] = std::visit([](auto v) -> std::optional<int64_t> {
        if constexpr (std::is_integral_v<decltype(v)>)
          if (std::in_range<int64_t>(v)) return static_cast<int64_t>(v);
        return {};
      }, s.value);
  }
  auto resolved = resolvePlanDispatches(plan(), extents);
  if (!resolved) return std::unexpected(resolved.error());
  const auto* launch = std::get_if<LaunchDispatch>(&resolved->per_topo_kernel.front());
  if (!launch || !sameSize(requestedGrid, grid(*launch)) || !sameSize(requestedBlock, block(*launch)) ||
      !std::ranges::equal(scalars, launch->scalars, sameScalar)) return bad("launch differs from plan");

  const auto& specs = plan().physicalBuffers();
  if (!plan().externalDenseOk() || slots.size() > metalSlots)
    return bad("expected dense physical slots", ErrorRule::InvalidLayout);
  std::array<id<MTLBuffer>, metalSlots> roots{};
  for (size_t i = 0; i < slots.size(); ++i)
    if (slots[i] && (i >= k.bindings.size() || !std::holds_alternative<BufferArg>(k.bindings[i].payload)))
      return bad("unexpected buffer slot");
  for (const auto& b : k.bindings) if (const auto* arg = std::get_if<BufferArg>(&b.payload)) {
    const auto& view = plan().views()[arg->view_idx];
    const auto& ra = plan().resolvedAllocs()[view.alloc_idx];
    const auto& root = plan().allocations()[ra.root_alloc_idx];
    const auto& spec = specs[ra.phys_buf_idx];
    const bool input = arg->access == BindingAccess::ReadOnly;
    id<MTLBuffer> buf = b.slot < slots.size() ? slots[b.slot] : nil;
    if (!buf || buf.device != impl_->device || buf.storageMode != MTLStorageModeShared || buf.heap ||
        !buf.contents || buf.length != bufferLength(spec) || !buf.gpuAddress || buf.gpuAddress % spec.alignment)
      return bad("wrong external backing", ErrorRule::CallerBufferMismatch);
    auto& prior = roots[ra.phys_buf_idx];
    if (prior && prior != buf) return bad("split alias root");
    if (prior) continue;
    for (id<MTLBuffer> other : roots) if (other &&
        (overlap(buf.gpuAddress, buf.length, other.gpuAddress, other.length) ||
         overlap(reinterpret_cast<uintptr_t>(buf.contents), buf.length,
                 reinterpret_cast<uintptr_t>(other.contents), other.length))) return bad("overlapping roots");
    if (input && !plan().validPayload(ra.root_alloc_idx, {static_cast<const uint8_t*>(buf.contents), root.byte_size}))
      return bad("invalid indirect indices", ErrorRule::InvalidLayout);
    prior = buf;
  }
  for (const auto& spec : specs) if (!roots[spec.phys_idx]) return bad("missing allocation");
  uint64_t scratch = 0;
  impl_->encode(enc, idx, roots, *launch, scratch);
  return {};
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
  if (impl_->seen_scratch.size() != allocs.size()) impl_->seen_scratch.resize(allocs.size());
  std::fill(impl_->seen_scratch.begin(), impl_->seen_scratch.end(), uint8_t{0});
  auto& seen = impl_->seen_scratch;
  const auto initialized = [&](AllocIdx i) {
    return impl_->resident_buffers_allocated && impl_->weight_initialized[impl_->rootIdx(i)];
  };
  enum : uint8_t { Weight = 1u, Input = 2u, Output = 4u };
  const auto check = [&](AllocIdx idx, size_t bytes, uint8_t kind) -> std::optional<PlanError> {
    if (idx >= allocs.size())
      return PlanError{"transfer references an out-of-range alloc_idx", "MetalSession::execute",
                       ErrorRule::UnknownReference, "use a ValidatedPlan AllocIdx"};
    const AllocSpec& a = allocs[idx];
    const auto mk = [&](const char* what, ErrorRule why) {
      return PlanError{what, "alloc." + a.id, why, "pass exactly one full payload per allocation"};
    };
    const bool weight = allocs[impl_->rootIdx(idx)].role == BufferRole::ReadOnlyWeight;
    const bool supplied = std::holds_alternative<CallerSupplied>(a.backing);
    if (seen[idx] & kind) return mk("duplicate transfer for one allocation", ErrorRule::CallerBufferMismatch);
    seen[idx] |= kind;
    if (bytes != a.byte_size) return mk("transfer size differs from the allocation byte_size", ErrorRule::CallerBufferMismatch);
    if (kind == Weight && (!weight || !supplied)) return mk("initial_weights can only initialize a CallerSupplied ReadOnlyWeight", ErrorRule::CallerBufferMismatch);
    if (kind == Weight && initialized(idx)) return mk("ReadOnlyWeight was already uploaded and is immutable", ErrorRule::ReadOnlyWriteViolation);
    if (kind == Input && weight) return mk("cannot overwrite a ReadOnlyWeight via caller_inputs", ErrorRule::ReadOnlyWriteViolation);
    if (kind == Input && (!supplied || a.role != BufferRole::CallerInput)) return mk("caller_inputs requires a caller-supplied input", ErrorRule::CallerBufferMismatch);
    if (kind == Output && a.role != BufferRole::CallerOutput) return mk("caller_outputs requires an output allocation", ErrorRule::CallerBufferMismatch);
    return std::nullopt;
  };
  std::optional<PlanError> refused;
  const auto validate = [&](const BufferUpload& upload, uint8_t kind) {
    if (refused) return;
    refused = check(upload.alloc_idx, upload.data.size(), kind);
    if (!refused && !impl_->plan.validPayload(upload.alloc_idx, upload.data))
      refused = PlanError{"invalid indirect indices", allocs[upload.alloc_idx].id,
                          ErrorRule::InvalidLayout, "supply checked indices"};
  };
  auto& ranges = impl_->ranges_scratch;
  ranges.clear();
  ranges.reserve(inputs.initial_weights.size() + inputs.caller_inputs.size() + inputs.caller_outputs.size());
  auto addRange = [&](uintptr_t ptr, size_t len) { if (len) ranges.emplace_back(ptr, ptr + len); };
  for (const auto& w : inputs.initial_weights) { validate(w, Weight); addRange(reinterpret_cast<uintptr_t>(w.data.data()), w.data.size()); }
  for (const auto& in : inputs.caller_inputs) { validate(in, Input); addRange(reinterpret_cast<uintptr_t>(in.data.data()), in.data.size()); }
  if (!refused) std::ranges::sort(ranges);
  auto overlapErr = [&](AllocIdx idx) {
    return PlanError{"overlapping host transfer", allocs[idx].id,
                     ErrorRule::BindingConflict, "supply disjoint writable destinations"};
  };
  for (const auto& o : inputs.caller_outputs) {
    if (refused || (refused = check(o.alloc_idx, o.dst.size(), Output))) break;
    if (!o.dst.size()) continue;
    const auto oa = reinterpret_cast<uintptr_t>(o.dst.data());
    for (const auto& prev : inputs.caller_outputs) {
      if (&prev >= &o || !prev.dst.size()) continue;
      if (overlap(oa, o.dst.size(), reinterpret_cast<uintptr_t>(prev.dst.data()), prev.dst.size())) {
        refused = overlapErr(o.alloc_idx);
        break;
      }
    }
    if (!refused) {
      const auto it = std::lower_bound(ranges.begin(), ranges.end(), oa,
          [](const auto& r, uintptr_t v) { return r.second <= v; });
      if (it != ranges.end() && it->first < oa + o.dst.size()) refused = overlapErr(o.alloc_idx);
    }
  }
  for (AllocIdx i = 0; !refused && i < allocs.size(); ++i) {
    const AllocSpec& a = allocs[i];
    const bool owed = std::holds_alternative<CallerSupplied>(a.backing) && a.byte_size > 0u &&
        (a.role == BufferRole::CallerInput ? !(seen[i] & Input)
         : a.role == BufferRole::ReadOnlyWeight && !initialized(i) && !(seen[i] & Weight));
    if (owed)
      refused = PlanError{"caller-supplied allocation has no payload for this call", "alloc." + a.id,
                          ErrorRule::CallerBufferMismatch, "supply every caller input and each weight once"};
  }
  if (refused) return std::unexpected(*refused);

  // 3–4. Check every kernel before allocating resident buffers.
  if (auto p = impl_->ensurePrepared(metrics); !p) return std::unexpected(p.error());
  // 5. Write weights and inputs into the resident buffers (zero allocation).
  const auto resident = [&](AllocIdx idx) {
    const ResolvedAlloc& ra = impl_->plan.resolvedAllocs()[idx];
    return static_cast<uint8_t*>([impl_->phys_buffers[ra.phys_buf_idx] contents]) + ra.phys_byte_offset;
  };
  const auto upload = [&](const std::vector<BufferUpload>& list, bool is_weight) {
    for (const BufferUpload& u : list) {
      if (!u.data.empty()) std::memcpy(resident(u.alloc_idx), u.data.data(), u.data.size());
      if (is_weight) {
        impl_->weight_initialized[impl_->rootIdx(u.alloc_idx)] = true;
        metrics.weight_bytes_transferred += u.data.size();
      }
      metrics.host_to_device_bytes += u.data.size();
    }
  };
  const auto h2d0 = Clock::now();
  upload(inputs.initial_weights, true);
  upload(inputs.caller_inputs, false);
  metrics.h2d_ms = elapsed(h2d0);
  // Close cross-call/cross-tenant partial-write leaks: zero every resident
  // ScratchWorkspace root and poison every CallerOutput root with 0xFF
  // (int32 -1 no-write sentinel / float NaN) before encoding.
  for (AllocIdx i = 0; i < impl_->plan.allocations().size(); ++i) {
    const AllocSpec& a = impl_->plan.allocations()[i];
    if (a.byte_size == 0u || impl_->rootIdx(i) != i) continue;
    if (a.role == BufferRole::ScratchWorkspace)
      std::memset(resident(i), 0, a.byte_size);
    else if (a.role == BufferRole::CallerOutput)
      std::memset(resident(i), 0xFF, a.byte_size);
  }

  // 6. Submit ALL active DAG kernels in ONE batched MTLCommandBuffer with
  //    in-encoder MTLBarrierScopeBuffers between dependent kernels and ONE CPU wait.
  if (std::ranges::none_of(resolved->per_topo_kernel, [](const auto& d) {
        return std::holds_alternative<LaunchDispatch>(d); })) {
    metrics.kernels_skipped_empty = impl_->plan.kernels().size();
  } else {
    auto r = impl_->submitBatch(metrics, true, [&](id<MTLComputeCommandEncoder> enc) {
      impl_->encodePlan(enc, resolved->per_topo_kernel, impl_->phys_buffers, metrics);
    });
    if (!r) return std::unexpected(r.error());
  }

  // 7. Copy requested caller outputs only after completion and timestamp checks succeed.
  const auto d2h0 = Clock::now();
  for (const BufferDownload& out_dl : inputs.caller_outputs) {
    if (!out_dl.dst.empty()) {
      std::memcpy(out_dl.dst.data(), resident(out_dl.alloc_idx), out_dl.dst.size());
    }
    metrics.device_to_host_bytes += out_dl.dst.size();
  }
  metrics.d2h_ms = elapsed(d2h0);

  return completed(metrics, wall0);
}

std::span<uint8_t> MetalSession::residentBuffer(AllocIdx alloc_idx) {
  if (!impl_ || !impl_->resident_buffers_allocated ||
      alloc_idx >= impl_->plan.allocations().size()) return {};
  const AllocSpec& a = impl_->plan.allocations()[alloc_idx];
  if (a.role == BufferRole::ReadOnlyWeight) return {};
  const ResolvedAlloc& ra = impl_->plan.resolvedAllocs()[alloc_idx];
  return {static_cast<uint8_t*>([impl_->phys_buffers[ra.phys_buf_idx] contents]) +
              ra.phys_byte_offset,
          static_cast<size_t>(a.byte_size)};
}

std::span<const uint8_t> MetalSession::residentBuffer(AllocIdx alloc_idx) const {
  if (!impl_ || !impl_->resident_buffers_allocated ||
      alloc_idx >= impl_->plan.allocations().size()) return {};
  const AllocSpec& a = impl_->plan.allocations()[alloc_idx];
  const ResolvedAlloc& ra = impl_->plan.resolvedAllocs()[alloc_idx];
  return {static_cast<const uint8_t*>([impl_->phys_buffers[ra.phys_buf_idx] contents]) +
              ra.phys_byte_offset,
          static_cast<size_t>(a.byte_size)};
}

std::expected<CallMetrics, PlanError> MetalSession::executeResident(
    std::optional<ExtentValues> extents) {
  if (impl_->fault) return std::unexpected(*impl_->fault);
  CallMetrics metrics;
  const ExtentValues ev = extents ? *extents : ExtentValues::forPlan(impl_->plan);
  const auto resolved = resolvePlanDispatches(impl_->plan, ev);
  if (!resolved) return std::unexpected(resolved.error());
  if (auto p = impl_->ensurePrepared(metrics); !p) return std::unexpected(p.error());
  const auto& allocs = impl_->plan.allocations();
  for (AllocIdx i = 0; i < allocs.size(); ++i) {
    if (allocs[i].role == BufferRole::CallerInput && impl_->plan.hasIndexLaw(i) &&
        !impl_->plan.validPayload(i, residentBuffer(i))) {
      return fail("invalid indirect indices", allocs[i].id,
                  ErrorRule::InvalidLayout, "supply checked indices");
    }
  }
  if (std::ranges::none_of(resolved->per_topo_kernel, [](const auto& d) {
        return std::holds_alternative<LaunchDispatch>(d); })) {
    metrics.kernels_skipped_empty = impl_->plan.kernels().size();
  } else {
    auto r = impl_->submitBatch(metrics, false, [&](id<MTLComputeCommandEncoder> enc) {
      impl_->encodePlan(enc, resolved->per_topo_kernel, impl_->phys_buffers, metrics);
    });
    if (!r) return std::unexpected(r.error());
  }
  const auto fp = sampleProcessPhysFootprint();
  metrics.phys_footprint_bytes = fp.current_bytes;
  metrics.phys_footprint_peak_bytes = fp.lifetime_peak_bytes;
  return metrics;
}

std::expected<RingBuffers, PlanError> MetalSession::allocateBuffers(
    AllocIdx alloc_idx, size_t count) const {
  if (impl_->fault) return std::unexpected(*impl_->fault);
  if (alloc_idx >= impl_->plan.allocations().size() || count == 0u)
    return fail("invalid allocation index or zero buffer count",
                "MetalSession::allocateBuffers", ErrorRule::UnknownReference,
                "supply a valid AllocIdx and count >= 1");
  const AllocSpec& a = impl_->plan.allocations()[alloc_idx];
  const ResolvedAlloc& ra = impl_->plan.resolvedAllocs()[alloc_idx];
  if (ra.is_alias)
    return fail("cannot allocate pool from alias allocation",
                "alloc." + a.id, ErrorRule::InvalidLayout,
                "allocate from a non-aliased root allocation");
  const uint64_t align = std::max<uint64_t>(
      a.alignment, impl_->plan.physicalBuffers()[ra.phys_buf_idx].alignment);
  auto ring = std::make_unique<RingBuffers::Impl>();
  ring->device = impl_->device;
  ring->elem_bytes = a.byte_size;
  ring->buffers.reserve(count);
  for (size_t i = 0; i < count; ++i) {
    auto buf = allocateSharedBuffer(
        impl_->device, a.byte_size, align,
        "ring[" + std::to_string(i) + "](" + a.id + ")", impl_->device_info);
    if (!buf) return std::unexpected(buf.error());
    ring->buffers.push_back(*buf);
  }
  return RingBuffers(std::move(ring));
}

std::expected<CallMetrics, PlanError> MetalSession::executeRing(
    AllocIdx ring_alloc, const RingBuffers& ring, size_t rotation,
    AllocIdx output_alloc, const RingBuffers& outputs, size_t output_idx) {
  if (impl_->fault) return std::unexpected(*impl_->fault);
  CallMetrics metrics;
  if (auto p = impl_->ensurePrepared(metrics); !p) return std::unexpected(p.error());
  const auto& allocs = impl_->plan.allocations();
  const auto& ras = impl_->plan.resolvedAllocs();
  if (impl_->plan.kernels().size() != 1u)
    return fail("executeRing requires a single-kernel plan",
                "MetalSession::executeRing", ErrorRule::InvalidLayout,
                "use execute() for multi-kernel plans");
  if (ring_alloc >= allocs.size() || output_alloc >= allocs.size() || ring_alloc == output_alloc)
    return fail("invalid ring or output allocation index",
                "MetalSession::executeRing", ErrorRule::UnknownReference,
                "supply distinct valid AllocIdx values");
  const ResolvedAlloc& ra_ring = ras[ring_alloc];
  const ResolvedAlloc& ra_out = ras[output_alloc];
  if (ra_ring.is_alias || ra_out.is_alias || ra_ring.phys_buf_idx == ra_out.phys_buf_idx)
    return fail("ring and output allocations must be distinct physical roots",
                "MetalSession::executeRing", ErrorRule::InvalidLayout,
                "use non-aliased root allocations");
  if (!ring.impl_ || ring.impl_->device != impl_->device || ring.impl_->buffers.empty() ||
      ring.impl_->elem_bytes != allocs[ring_alloc].byte_size ||
      !outputs.impl_ || outputs.impl_->device != impl_->device ||
      output_idx >= outputs.impl_->buffers.size() ||
      outputs.impl_->elem_bytes != allocs[output_alloc].byte_size)
    return fail("ring or output buffer pool does not match allocation",
                "MetalSession::executeRing", ErrorRule::CallerBufferMismatch,
                "allocate RingBuffers via MetalSession::allocateBuffers");
  if (allocs[ring_alloc].role == BufferRole::ReadOnlyWeight ||
      allocs[output_alloc].role != BufferRole::CallerOutput)
    return fail("invalid allocation roles for ring execution",
                "MetalSession::executeRing", ErrorRule::ReadOnlyWriteViolation,
                "bind ring to CallerInput and output to CallerOutput");

  const auto resolved = resolvePlanDispatches(
      impl_->plan, ExtentValues::forPlan(impl_->plan));
  if (!resolved) return std::unexpected(resolved.error());
  const auto* launch = std::get_if<LaunchDispatch>(&resolved->per_topo_kernel.front());
  if (!launch) {
    metrics.kernels_skipped_empty = 1u;
  } else {
    std::vector<id<MTLBuffer>> bufs = impl_->phys_buffers;
    bufs[ra_out.phys_buf_idx] = outputs.impl_->buffers[output_idx];
    const size_t n = ring.impl_->buffers.size();
    auto r = impl_->submitBatch(metrics, false, [&](id<MTLComputeCommandEncoder> enc) {
      uint64_t bound_dynamic_scratch = 0;
      for (size_t layer = 0; layer < n; ++layer) {
        bufs[ra_ring.phys_buf_idx] = ring.impl_->buffers[(layer + rotation) % n];
        impl_->encode(enc, 0, bufs, *launch, bound_dynamic_scratch);
        ++metrics.kernel_dispatches;
      }
    });
    if (!r) return std::unexpected(r.error());
  }
  const auto fp = sampleProcessPhysFootprint();
  metrics.phys_footprint_bytes = fp.current_bytes;
  metrics.phys_footprint_peak_bytes = fp.lifetime_peak_bytes;
  return metrics;
}

uint64_t MetalSession::cachedPipelineCount() const {
  return static_cast<uint64_t>(impl_->pipeline_storage.size());
}

std::optional<PipelineInfo> MetalSession::pipelineInfo(KernelIdx kernel_idx) const {
  if (kernel_idx >= impl_->kernel_pipeline_idx.size() || !impl_->kernel_pipeline_idx[kernel_idx]) return std::nullopt;
  const auto& cp = impl_->pipeline_storage[*impl_->kernel_pipeline_idx[kernel_idx]];
  return PipelineInfo{
      .kernel_id = impl_->plan.kernels()[kernel_idx].id,
      .cache_key = cp.key,
      .max_total_threads_per_threadgroup = static_cast<uint32_t>(cp.pso.maxTotalThreadsPerThreadgroup),
      .thread_execution_width = static_cast<uint32_t>(cp.pso.threadExecutionWidth),
      .static_threadgroup_memory_length = cp.pso.staticThreadgroupMemoryLength,
      .compiler_warnings = cp.compiler_warnings,
  };
}

}  // namespace idris::ml
