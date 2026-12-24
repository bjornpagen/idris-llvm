// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Declarative Metal ML execution plan, strict extent resolution, DAG ordering,
// zero-copy alias roots, and proof-carrying scratch buffer pooling.
#ifndef IDRIS_ML_PLAN_H
#define IDRIS_ML_PLAN_H

#include <cstdint>
#include <expected>
#include <filesystem>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <unordered_map>
#include <variant>
#include <vector>

namespace idris::ml {

using AllocIdx = uint32_t;
using ViewIdx = uint32_t;
using KernelIdx = uint32_t;
using ExtentIdx = uint32_t;
using PhysBufIdx = uint32_t;

enum class BufferRole : uint8_t {
  ReadOnlyWeight,
  MutableState,
  CallerInput,
  CallerOutput,
  ScratchWorkspace,
};

enum class DType : uint8_t {
  F32,
  F16,
  BF16,
  F64,
  I64,
  I32,
  U8,
};

enum class ArithContract : uint8_t {
  StrictOrder,
  ContractOnly,
  ReassocOnly,
  RelaxedMma,
};

enum class ScalarKind : uint8_t {
  U32,
  U64,
  I64,
  F32,
};

enum class BindingAccess : uint8_t {
  ReadOnly,
  WriteOnly,
  ReadWrite,
};

enum class ErrorRule : uint8_t {
  ParseSyntax,
  DuplicateId,
  UnknownReference,
  InvalidAlignment,
  InvalidLayout,
  AliasOutOfBounds,
  AliasCycle,
  ReadOnlyWriteViolation,
  DagCycle,
  UnresolvedExtent,
  MissingExtent,
  NegativeExtent,
  OverflowExtent,
  InvalidDivisor,
  ZeroBlockDim,
  BindingConflict,
  DeviceUnsupported,
  AllocationFailed,
  SafetensorsIo,
  ShaderCompileFailed,
  PipelineFailed,
  ThreadgroupExceeded,
  CommandBufferFailed,
  CallerBufferMismatch,
};

// Structured 4-field refusal used across planning, extent resolution, and runtime.
struct PlanError {
  std::string what;
  std::string where;
  ErrorRule why = ErrorRule::ParseSyntax;
  std::string guidance;
};

struct DTypeInfo {
  const char* name;
  uint64_t elem_bytes;
};

struct ScalarKindInfo {
  const char* name;
  uint64_t byte_size;
};

constexpr DTypeInfo dtypeInfo(DType dt) {
  switch (dt) {
    case DType::F32:  return {"f32", 4u};
    case DType::F16:  return {"f16", 2u};
    case DType::BF16: return {"bf16", 2u};
    case DType::F64:  return {"f64", 8u};
    case DType::I64:  return {"i64", 8u};
    case DType::I32:  return {"i32", 4u};
    case DType::U8:   return {"u8", 1u};
  }
}

constexpr ScalarKindInfo scalarKindInfo(ScalarKind k) {
  switch (k) {
    case ScalarKind::U32: return {"u32", 4u};
    case ScalarKind::U64: return {"u64", 8u};
    case ScalarKind::I64: return {"i64", 8u};
    case ScalarKind::F32: return {"f32", 4u};
  }
}

constexpr const char* bufferRoleName(BufferRole role) {
  switch (role) {
    case BufferRole::ReadOnlyWeight:   return "readonly_weight";
    case BufferRole::MutableState:     return "mutable_state";
    case BufferRole::CallerInput:      return "caller_input";
    case BufferRole::CallerOutput:     return "caller_output";
    case BufferRole::ScratchWorkspace: return "scratch_workspace";
  }
}

constexpr const char* arithContractName(ArithContract c) {
  switch (c) {
    case ArithContract::StrictOrder:  return "strict_order";
    case ArithContract::ContractOnly: return "contract_only";
    case ArithContract::ReassocOnly:  return "reassoc_only";
    case ArithContract::RelaxedMma:   return "relaxed_mma";
  }
}

constexpr const char* bindingAccessName(BindingAccess a) {
  switch (a) {
    case BindingAccess::ReadOnly:  return "r";
    case BindingAccess::WriteOnly: return "w";
    case BindingAccess::ReadWrite: return "rw";
  }
}

constexpr const char* errorRuleName(ErrorRule r) {
  switch (r) {
    case ErrorRule::ParseSyntax:            return "parse_syntax";
    case ErrorRule::DuplicateId:            return "duplicate_id";
    case ErrorRule::UnknownReference:       return "unknown_reference";
    case ErrorRule::InvalidAlignment:       return "invalid_alignment";
    case ErrorRule::InvalidLayout:          return "invalid_layout";
    case ErrorRule::AliasOutOfBounds:       return "alias_out_of_bounds";
    case ErrorRule::AliasCycle:             return "alias_cycle";
    case ErrorRule::ReadOnlyWriteViolation: return "readonly_write_violation";
    case ErrorRule::DagCycle:               return "dag_cycle";
    case ErrorRule::UnresolvedExtent:       return "unresolved_extent";
    case ErrorRule::MissingExtent:          return "missing_extent";
    case ErrorRule::NegativeExtent:         return "negative_extent";
    case ErrorRule::OverflowExtent:         return "overflow_extent";
    case ErrorRule::InvalidDivisor:         return "invalid_divisor";
    case ErrorRule::ZeroBlockDim:           return "zero_block_dim";
    case ErrorRule::BindingConflict:        return "binding_conflict";
    case ErrorRule::DeviceUnsupported:      return "device_unsupported";
    case ErrorRule::AllocationFailed:       return "allocation_failed";
    case ErrorRule::SafetensorsIo:          return "safetensors_io";
    case ErrorRule::ShaderCompileFailed:    return "shader_compile_failed";
    case ErrorRule::PipelineFailed:         return "pipeline_failed";
    case ErrorRule::ThreadgroupExceeded:    return "threadgroup_exceeded";
    case ErrorRule::CommandBufferFailed:    return "command_buffer_failed";
    case ErrorRule::CallerBufferMismatch:   return "caller_buffer_mismatch";
  }
}

std::string formatError(const PlanError& err);

std::optional<BufferRole> parseBufferRole(std::string_view sv);
std::optional<DType> parseDType(std::string_view sv);
std::optional<ArithContract> parseArithContract(std::string_view sv);
std::optional<ScalarKind> parseScalarKind(std::string_view sv);
std::optional<BindingAccess> parseBindingAccess(std::string_view sv);

// Closed sum type for logical allocation backing. Tied weights use AliasOf so
// two logical views map to one physical Metal buffer with zero copy.
struct ZeroInit {};
struct CallerSupplied {};
struct SafetensorsSlice {
  std::string file;
  uint64_t offset = 0;
  uint64_t bytes = 0;
  // When non-empty, verified against the shard JSON header at load time.
  std::string verify_tensor;
};
struct AliasOf {
  AllocIdx parent_alloc_idx = 0;
  uint64_t byte_offset = 0;
};

using BackingSource =
    std::variant<ZeroInit, CallerSupplied, SafetensorsSlice, AliasOf>;

struct AllocSpec {
  std::string id;
  BufferRole role = BufferRole::ScratchWorkspace;
  uint64_t byte_size = 0;
  uint64_t alignment = 16;
  BackingSource backing = ZeroInit{};
};

struct ViewSpec {
  std::string id;
  AllocIdx alloc_idx = 0;
  DType dtype = DType::F32;
  uint64_t rows = 0;
  uint64_t cols = 0;
  uint64_t row_stride_elems = 0;
  uint64_t col_stride_elems = 1;
  uint64_t byte_offset = 0;
  bool transposed = false;
};

// Closed per-axis grid rule. Unresolved is distinct from a constant 0 so
// unresolved compiler extents are refused rather than silently skipped.
struct GridAxisRule {
  struct Const {
    uint64_t value = 0;
  };
  struct CeilDivExtent {
    ExtentIdx extent_idx = 0;
    uint64_t divisor = 1;
  };
  struct Unresolved {};

  std::variant<Const, CeilDivExtent, Unresolved> data = Unresolved{};

  static constexpr GridAxisRule makeConst(uint64_t v) { return {Const{v}}; }
  static constexpr GridAxisRule makeCeilDiv(ExtentIdx idx, uint64_t div) {
    return {CeilDivExtent{idx, div}};
  }
  static constexpr GridAxisRule makeUnresolved() { return {Unresolved{}}; }
};

using ScalarValue = std::variant<uint32_t, uint64_t, int64_t, float>;

struct BufferArg {
  ViewIdx view_idx = 0;
  BindingAccess access = BindingAccess::ReadOnly;
};

struct ScalarConstArg {
  ScalarValue value = uint32_t{0};
};

struct ScalarExtentArg {
  ExtentIdx extent_idx = 0;
  ScalarKind kind = ScalarKind::I64;
};

struct KernelBinding {
  uint32_t slot = 0;
  std::variant<BufferArg, ScalarConstArg, ScalarExtentArg> payload =
      ScalarConstArg{};
};

// An emitted kernel indexes original backings itself and declares scratch
// in the shader. A hand-authored session binds views and dynamic scratch.
struct ArrayLaunch {
  uint32_t simd_width;
  uint64_t static_scratch;
};

struct SessionLaunch {
  uint64_t dynamic_scratch = 0;
};

struct KernelSpec {
  std::string id;
  std::string msl_source_path;
  std::string entry_name;
  ArithContract arith_contract = ArithContract::StrictOrder;
  std::string schedule_id;
  std::string shape_class;
  std::vector<KernelBinding> bindings;
  GridAxisRule grid_x = GridAxisRule::makeConst(1u);
  GridAxisRule grid_y = GridAxisRule::makeConst(1u);
  GridAxisRule grid_z = GridAxisRule::makeConst(1u);
  uint32_t tg_x = 1;
  uint32_t tg_y = 1;
  uint32_t tg_z = 1;
  std::variant<SessionLaunch, ArrayLaunch> launch_abi;
  std::vector<KernelIdx> depends_on;
};

enum class MetalProfile : uint8_t { M2Max, M5Ultra };

constexpr std::optional<MetalProfile> metalProfile(std::string_view name) {
  if (name == "metal-m2-max") return MetalProfile::M2Max;
  if (name == "metal-m5-ultra") return MetalProfile::M5Ultra;
  return {};
}

struct ExecutionPlan {
  std::string name;
  std::optional<MetalProfile> profile;
  std::vector<std::string> extent_names;
  std::vector<AllocSpec> allocations;
  std::vector<ViewSpec> views;
  std::vector<KernelSpec> kernels;
};

// Physical buffer descriptor derived once from ValidatedPlan: non-alias
// allocations own distinct buffers, while provably DAG-disjoint scratch
// workspaces share a pooled physical buffer.
struct PhysicalBufferSpec {
  PhysBufIdx phys_idx = 0;
  BufferRole role = BufferRole::ScratchWorkspace;
  uint64_t byte_size = 0;
  uint64_t alignment = 16;
  // Backing source of the owning allocation (ZeroInit for pooled scratch).
  BackingSource backing = ZeroInit{};
  std::vector<AllocIdx> member_allocs;
};

struct ResolvedAlloc {
  AllocIdx alloc_idx = 0;
  AllocIdx root_alloc_idx = 0;
  PhysBufIdx phys_buf_idx = 0;
  uint64_t phys_byte_offset = 0;
  bool is_alias = false;
};

// Proof-carrying execution plan. Constructed only via finalizePlan(), so all
// indices, alias roots, view bounds, DAG acyclicity, scratch pooling, and
// read-only weight invariants hold by construction downstream.
class ValidatedPlan {
 public:
  static std::expected<ValidatedPlan, PlanError> finalize(ExecutionPlan raw);

  const std::string& name() const { return plan_.name; }
  MetalProfile profile() const { return *plan_.profile; }
  const std::string& source(KernelIdx k) const {
    return sources_.at(plan_.kernels[k].msl_source_path);
  }
  const std::vector<std::string>& extentNames() const {
    return plan_.extent_names;
  }
  const std::vector<AllocSpec>& allocations() const {
    return plan_.allocations;
  }
  const std::vector<ViewSpec>& views() const { return plan_.views; }
  const std::vector<KernelSpec>& kernels() const { return plan_.kernels; }

  const std::vector<ResolvedAlloc>& resolvedAllocs() const {
    return resolved_allocs_;
  }
  const std::vector<PhysicalBufferSpec>& physicalBuffers() const {
    return physical_buffers_;
  }
  const std::vector<KernelIdx>& topoOrder() const { return topo_order_; }
  const std::string& viewLayoutSig(ViewIdx idx) const {
    return view_layout_sigs_[idx];
  }
  const std::string& kernelViewLayoutSig(KernelIdx idx) const {
    return kernel_view_layout_sigs_[idx];
  }
  const std::string& kernelScalarSpecSig(KernelIdx idx) const {
    return kernel_scalar_spec_sigs_[idx];
  }

  // Exact physical byte offset for a view inside its owning PhysicalBufferSpec.
  PhysBufIdx viewPhysicalBuffer(ViewIdx v) const;
  uint64_t viewPhysicalByteOffset(ViewIdx v) const;

  std::optional<AllocIdx> findAlloc(std::string_view id) const;
  std::optional<ViewIdx> findView(std::string_view id) const;
  std::optional<KernelIdx> findKernel(std::string_view id) const;
  std::optional<ExtentIdx> findExtent(std::string_view name) const;

 private:
  ValidatedPlan() = default;

  ExecutionPlan plan_;
  std::unordered_map<std::string, std::string> sources_;
  std::vector<ResolvedAlloc> resolved_allocs_;
  std::vector<PhysicalBufferSpec> physical_buffers_;
  std::vector<KernelIdx> topo_order_;
  std::vector<std::string> view_layout_sigs_;
  std::vector<std::string> kernel_view_layout_sigs_;
  std::vector<std::string> kernel_scalar_spec_sigs_;
};

// Runtime extents supplied per execution call (indexed by ExtentIdx; std::nullopt
// denotes a missing extent so missing vs negative vs zero are strictly distinct).
struct ExtentValues {
  std::vector<std::optional<int64_t>> values;

  static ExtentValues forPlan(const ValidatedPlan& plan) {
    ExtentValues ev;
    ev.values.resize(plan.extentNames().size(), std::nullopt);
    return ev;
  }

  bool setByName(const ValidatedPlan& plan, std::string_view name, int64_t v) {
    const auto idx = plan.findExtent(name);
    if (!idx) return false;
    values[*idx] = v;
    return true;
  }
};

struct ResolvedScalarArg {
  uint32_t slot = 0;
  ScalarValue value = uint32_t{0};
};

// Proof-carrying per-kernel dispatch decision resolved once before encoding.
struct EmptyDispatch {};

struct LaunchDispatch {
  uint32_t grid_x = 0;
  uint32_t grid_y = 0;
  uint32_t grid_z = 0;
  uint32_t tg_x = 0;
  uint32_t tg_y = 0;
  uint32_t tg_z = 0;
  std::vector<ResolvedScalarArg> scalars;
};

using KernelDispatch = std::variant<EmptyDispatch, LaunchDispatch>;

struct ResolvedPlanDispatch {
  // Ordered to match ValidatedPlan::topoOrder().
  std::vector<KernelDispatch> per_topo_kernel;
};

std::expected<ResolvedPlanDispatch, PlanError> resolvePlanDispatches(
    const ValidatedPlan& plan, const ExtentValues& extents);

// Safetensors header inspection (reads ONLY the 8-byte header length + small
// JSON header via pread — never touches tensor payload bytes).
struct SafetensorsTensorInfo {
  std::string tensor_name;
  DType dtype = DType::BF16;
  std::vector<uint64_t> shape;
  uint64_t file_offset = 0;
  uint64_t byte_length = 0;
  uint64_t file_size = 0;
};

std::expected<SafetensorsTensorInfo, PlanError> inspectSafetensorsTensor(
    const std::filesystem::path& shard_path, std::string_view tensor_name);

// Declarative TSV/key-value plan parser (resolves relative paths against base_dir).
std::expected<ValidatedPlan, PlanError> parseExecutionPlan(
    std::string_view text, const std::filesystem::path& base_dir);

std::expected<ValidatedPlan, PlanError> parseExecutionPlanFile(
    const std::filesystem::path& plan_path);

}  // namespace idris::ml

#endif  // IDRIS_ML_PLAN_H
