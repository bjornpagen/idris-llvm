// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Resident Apple Metal host runtime implementation.
#include "MetalSession.h"

#include <mach/mach.h>
#include <mach/task_info.h>

#include <algorithm>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstring>
#include <sstream>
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
    auto mix = [](size_t h, size_t v) noexcept -> size_t {
      return h ^ (v + 0x9e3779b97f4a7c15ULL + (h << 6u) + (h >> 2u));
    };
    const auto source = std::hash<std::string>{}(k.code_digest);
    const auto entry = std::hash<std::string>{}(k.entry_name);
    const auto h = mix(mix(source,entry),std::hash<uint64_t>{}(k.registry_id));
    return h;
  }
};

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
  info.recommended_max_working_set_bytes =
      static_cast<uint64_t>(dev.recommendedMaxWorkingSetSize);
  info.max_buffer_length = static_cast<uint64_t>(dev.maxBufferLength);
  info.max_threadgroup_memory_length =
      static_cast<uint64_t>(dev.maxThreadgroupMemoryLength);
  info.has_unified_memory = static_cast<bool>(dev.hasUnifiedMemory);
  return info;
}

// Safe math still permits contraction within one expression. No later
// directive may override the plan's no-contract preamble.
bool fixedMath(std::string_view src) {
  if (src.contains("_Pragma") || src.contains("__pragma") || src.contains('\\') ||
      src.contains("##") || src.contains('\0') || src.contains("fast::")) return false;
  while (!src.empty()) {
    auto line = src.substr(0, src.find_first_of("\n\r"));
    src.remove_prefix(line.size() + (line.size() < src.size() ? 1u : 0u));
    auto first = line.find_first_not_of(" \t");
    if (first == std::string_view::npos) continue;
    line.remove_prefix(first);
    if (line.starts_with("//") || !line.contains("pragma")) continue;
    if (line != "#pragma clang fp contract(off)" && line != "#pragma unroll" &&
        line != "#pragma clang loop unroll(full)") return false;
  }
  return true;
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

  std::expected<CallMetrics, PlanError> setFault(
      std::string what, std::string where, std::string guidance) {
    fault = PlanError{std::move(what), std::move(where), ErrorRule::CommandBufferFailed, std::move(guidance)};
    return std::unexpected(*fault);
  }

  bool resident_buffers_allocated = false;
  std::vector<id<MTLBuffer>> phys_buffers;
  std::vector<bool> weight_initialized;

  std::unordered_map<std::string, CachedLibrary> library_map;
  std::vector<CachedPipeline> pipeline_storage;
  std::unordered_map<ProgramCacheKey, size_t, ProgramCacheKeyHash> pipeline_map;
  std::vector<std::optional<size_t>> kernel_pipeline_idx;

  std::expected<void, PlanError> ensureResidentBuffers(CallMetrics& metrics) {
    const auto& phys_specs = plan.physicalBuffers();
    const size_t n_phys = phys_specs.size();
    std::vector<id<MTLBuffer>> new_bufs;
    new_bufs.reserve(n_phys);
    uint64_t total_bytes = 0;
    std::vector<bool> new_weight_init(plan.allocations().size(), false);

    uint64_t made = 0;
    uint64_t h2d = 0;
    uint64_t weight_xfer = 0;

    for (size_t i = 0; i < n_phys; ++i) {
      const PhysicalBufferSpec& pb = phys_specs[i];
      const auto& backing = plan.allocations()[pb.member_allocs.front()].backing;
      assert(!std::holds_alternative<AliasOf>(backing));
      const uint64_t alloc_len = bufferLength(pb);
      const std::string where =
          "phys_buf[" + std::to_string(i) + "](" +
          plan.allocations()[pb.member_allocs.front()].id + ")";

      if (alloc_len > device_info.max_buffer_length)
        return fail("buffer size " + std::to_string(alloc_len) +
                        " exceeds device maxBufferLength=" + std::to_string(device_info.max_buffer_length),
                    where, ErrorRule::AllocationFailed, "shard or partition allocations within device maxBufferLength");

      id<MTLBuffer> buf =
          [device newBufferWithLength:static_cast<NSUInteger>(alloc_len)
                              options:MTLResourceStorageModeShared];
      if (!buf)
        return fail("Metal newBufferWithLength failed (OOM) for " + std::to_string(alloc_len) + " bytes",
                    where, ErrorRule::AllocationFailed, "reduce working set below recommendedMaxWorkingSetSize");

      if (!buf.gpuAddress || buf.gpuAddress % pb.alignment != 0u)
        return fail("Metal buffer does not satisfy the declared alignment",
                    where, ErrorRule::InvalidAlignment, "Use a supported backing alignment");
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
        std::memcpy(ptr,plan.weights_[st->image].get()+st->offset,st->bytes);
        std::memset(static_cast<uint8_t*>(ptr)+st->bytes,0,alloc_len-st->bytes);
        h2d += st->bytes;
        weight_xfer += st->bytes;
        new_weight_init[pb.member_allocs.front()] = true;
      } else std::memset(ptr,0,alloc_len);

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
        if (plan.profile() == Profile::M2Max && (src.contains("metal_tensor") || src.contains("mpp::")))
          return fail("M2 cannot authorize cooperative tensors", k.id,
              ErrorRule::DeviceUnsupported, "use metal-apple10 or metal-apple11 for cooperative tensors");
        if (!fixedMath(src)) return fail("invalid Metal source directive", k.id,
            ErrorRule::ShaderCompileFailed, "use the emitter's fixed arithmetic policy");
        MTLCompileOptions* opts = idrisMetalOptions();
        if (!opts) return fail("Metal 4 unavailable", k.id,
            ErrorRule::DeviceUnsupported, "use a Metal 4 device and compiler");
        NSString* unit = [NSString stringWithUTF8String:src.c_str()];
        const char* utf8 = unit.UTF8String;
        if (!utf8 || src != utf8) return fail("Metal source is not valid UTF-8", "kernel." + k.id,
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
    if (dynamic % 16u) return bad("misaligned threadgroup memory", ErrorRule::InvalidAlignment);
    if (pso.threadExecutionWidth != 32)
      return bad("Metal SIMD width differs from the schedule", ErrorRule::DeviceUnsupported);
    if (!refl || std::ranges::any_of(k.bindings, [](const KernelBinding& b) { return b.slot >= metalSlots; }))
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
        const auto off = plan.bindingOffset(k,v);
        const auto alignment = buf.bufferAlignment;
        if (alignment && (off % alignment || plan.physicalBuffers()[plan.viewPhysicalBuffer(v)].alignment % alignment))
          return bad("misaligned Metal buffer", ErrorRule::InvalidAlignment);
        if (b.access != MTLBindingAccessReadOnly && arg->access == BindingAccess::ReadOnly)
          return bad("mutable shader argument on read-only binding", ErrorRule::ReadOnlyWriteViolation);
      } else {
        const auto* c = std::get_if<ScalarConstArg>(&it->payload);
        const auto kind = c ? std::visit([](auto val) {
          using T = std::decay_t<decltype(val)>;
          if constexpr (std::is_same_v<T, float>) return ScalarKind::F32;
          else if constexpr (std::is_same_v<T, int64_t>) return ScalarKind::I64;
          else if constexpr (std::is_same_v<T, uint32_t>) return ScalarKind::U32;
          else return ScalarKind::U64;
        }, c->value) : std::get<ScalarExtentArg>(it->payload).kind;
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
  if (k.base != AddressBase::DenseView || specs.size() > metalSlots || slots.size() > metalSlots)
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
    const auto* caller = std::get_if<CallerSupplied>(&root.backing);
    const bool input = root.role == BufferRole::CallerInput && caller && !caller->typed_file &&
                       arg->access == BindingAccess::ReadOnly;
    const bool output = root.role == BufferRole::CallerOutput && std::holds_alternative<ZeroInit>(root.backing) &&
                        arg->access == BindingAccess::WriteOnly;
    if ((!input && !output) || view.byte_offset || (ra.is_alias && ra.phys_byte_offset != 0) ||
        view.rows * view.cols * dtypeInfo(view.dtype).elem_bytes != plan().allocations()[view.alloc_idx].byte_size)
      return bad("external binding requires a whole caller view", ErrorRule::InvalidLayout);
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
    const bool weight = allocs[impl_->plan.resolvedAllocs()[idx].root_alloc_idx].role==BufferRole::ReadOnlyWeight;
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
  const auto validate = [&](const BufferUpload& upload, uint8_t kind) {
    if (refused) return;
    refused = check(upload.alloc_idx,upload.data.size(),kind);
    if (!refused && !impl_->plan.validPayload(upload.alloc_idx,upload.data))
      refused = PlanError{"invalid indirect indices",allocs[upload.alloc_idx].id,
                          ErrorRule::InvalidLayout,"supply checked indices"};
  };
  for (const auto& w : inputs.initial_weights) validate(w,Weight);
  for (const auto& in : inputs.caller_inputs) validate(in,Input);
  for (const auto& o : inputs.caller_outputs) {
    if (refused || (refused = check(o.alloc_idx,o.dst.size(),Output))) break;
    const auto overlaps = [&](std::span<const uint8_t> bytes) {
      const auto a = reinterpret_cast<uintptr_t>(o.dst.data()), b = reinterpret_cast<uintptr_t>(bytes.data());
      return overlap(a, o.dst.size(), b, bytes.size());
    };
    const auto reads = [&](const BufferUpload& in) { return overlaps(in.data); };
    if (std::ranges::any_of(inputs.initial_weights,reads) || std::ranges::any_of(inputs.caller_inputs,reads) ||
        std::ranges::any_of(inputs.caller_outputs,[&](const auto& prev) { return &prev < &o && overlaps(prev.dst); }))
      refused = PlanError{"overlapping host transfer",allocs[o.alloc_idx].id,
                          ErrorRule::BindingConflict,"supply disjoint writable destinations"};
  }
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
        impl_->weight_initialized[impl_->plan.resolvedAllocs()[u.alloc_idx].root_alloc_idx] = true;
        metrics.weight_bytes_transferred += u.data.size();
      }
      metrics.host_to_device_bytes += u.data.size();
    }
  };
  upload(inputs.initial_weights, true);
  upload(inputs.caller_inputs, false);

  // 6. Submit ALL active DAG kernels in ONE batched MTLCommandBuffer with
  //    in-encoder MTLBarrierScopeBuffers between dependent kernels and ONE CPU wait.
  if (std::ranges::none_of(resolved->per_topo_kernel, [](const auto& d) {
        return std::holds_alternative<LaunchDispatch>(d); })) {
    metrics.kernels_skipped_empty = impl_->plan.kernels().size();
  } else {
    @autoreleasepool {
      id<MTLCommandBuffer> cb = [impl_->queue commandBuffer];
      id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
      if (!enc)
        return impl_->setFault(
            cb ? "Metal computeCommandEncoder returned nil" : "Metal commandBuffer allocation returned nil",
            "MetalSession::execute", "verify the queue and command buffer");

      uint64_t bound_dynamic_scratch = 0;
      for (KernelIdx kidx = 0; kidx < impl_->plan.kernels().size(); ++kidx) {
        const auto* launch =
            std::get_if<LaunchDispatch>(&resolved->per_topo_kernel[kidx]);
        if (!launch) {
          ++metrics.kernels_skipped_empty;
          continue;
        }

        if (metrics.kernel_dispatches && !plan().kernels()[kidx].depends_on.empty())
          [enc memoryBarrierWithScope:MTLBarrierScopeBuffers];
        impl_->encode(enc, kidx, impl_->phys_buffers, *launch, bound_dynamic_scratch);
        ++metrics.kernel_dispatches;
      }

      [enc endEncoding];
      [cb commit];
      ++metrics.command_buffers_submitted;
      [cb waitUntilCompleted];
      ++metrics.cpu_waits;

      if (cb.status != MTLCommandBufferStatusCompleted) {
        std::ostringstream os;
        os << "MTLCommandBuffer failed with status=" << static_cast<int>(cb.status);
        if (cb.error) os << " (" << nsErrText(cb.error, "") << ")";
        return impl_->setFault(os.str(), "plan." + impl_->plan.name(),
                               "discard the session and inspect GPU fault and buffer bounds");
      }

      const double gpu_start = cb.GPUStartTime;
      const double gpu_end = cb.GPUEndTime;
      if (gpu_start > 0.0 && gpu_end > gpu_start)
        metrics.gpu_completed_ms = (gpu_end - gpu_start) * 1000.0;
      if (metrics.kernel_dispatches && (!(metrics.gpu_completed_ms > 0) || !std::isfinite(metrics.gpu_completed_ms)))
        return impl_->setFault("completed dispatch has no valid GPU timestamps", "MetalSession::execute",
                               "refused before copying outputs; discard this session");
    }
  }

  // 7. Copy requested caller outputs only after completion and timestamp checks succeed.
  for (const BufferDownload& out_dl : inputs.caller_outputs) {
    if (!out_dl.dst.empty()) {
      std::memcpy(out_dl.dst.data(), resident(out_dl.alloc_idx), out_dl.dst.size());
    }
    metrics.device_to_host_bytes += out_dl.dst.size();
  }

  return completed(metrics, wall0);
}

uint64_t MetalSession::cachedPipelineCount() const {
  return static_cast<uint64_t>(impl_->pipeline_storage.size());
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
      .max_total_threads_per_threadgroup = static_cast<uint32_t>(cp.pso.maxTotalThreadsPerThreadgroup),
      .thread_execution_width = static_cast<uint32_t>(cp.pso.threadExecutionWidth),
      .static_threadgroup_memory_length = cp.pso.staticThreadgroupMemoryLength,
      .compiler_warnings = cp.compiler_warnings,
  };
}

}  // namespace idris::ml
