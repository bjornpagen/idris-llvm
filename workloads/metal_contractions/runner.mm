// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Apple Metal 3.2 verification & benchmark harness for idris-llvm GPU contractions,
// GeGLU epilogues, online softmax, row reductions, 1-pass and 2-stage fused vocab
// reductions, blocked-64 weight packing, sparse top-64 gather-dot, and rotated
// 14-step > 48 MiB SLC cold-DRAM sustained benchmarks.
//
// Compiles every emitted `.metal` shader live with MTLLanguageVersion3_2 +
// MTLMathModeSafe, verifies outputs against an independent CPU FP64/FP32 oracle,
// records strictly separated monotonic wall elapsed (`steady_clock`) and hardware
// GPU timestamps (`GPUEndTime - GPUStartTime`) with exact run completion counts,
// defaults to continuous dispatch (`--pace-ms 0`; optional `--pace-ms <N>` labels
// paced runs explicitly), and tracks exact macOS physical footprint
// (`TASK_VM_INFO.phys_footprint` + `RUSAGE_INFO_V4.ri_lifetime_max_phys_footprint`).

#import <Foundation/Foundation.h>
#import <Metal/Metal.h>

#include <libproc.h>
#include <mach/mach.h>
#include <mach/task_info.h>
#include <unistd.h>

#include <algorithm>
#include <bit>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <optional>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <string_view>
#include <thread>
#include <utility>
#include <variant>
#include <vector>

namespace {

using Clock = std::chrono::steady_clock;

// ---------------------------------------------------------------------------
// 1. Closed Boundary Types (Parse Once at manifest.tsv Boundary)
// ---------------------------------------------------------------------------

enum class KernelKind : uint8_t {
  Dense,
  DenseF16Acc,
  DenseExact,
  DenseBT,
  F16AccOverflow,
  F16AccOverflowWidened,
  GeGlu,
  GateUpGeGluFused,
  GateUpGeGluFusedBT,
  GateUpBadConst,
  Softmax,
  SoftmaxStrict,
  SoftmaxTemp,
  SoftmaxAux,
  RowSum,
  RowSumStrict,
  RowSumI64,
  RowSumBF16,
  VocabOnline,
  EmitOnly,
  PackBlk64,
  DenseBlk64,
  DenseBf16ViaF16,
  VocabFusedS1,
  VocabFusedS1Masked,
  VocabFusedS2,
  ScSparseTop64,
};

enum class LaunchMode : uint8_t {
  TiledMma,
  GroupPerRow,
  SingleGroup,
  WarpPerRow,
  GlobalReduce,
  Element1D,
  Element2D,
  Scalar,
};

enum class DType : uint8_t {
  F32,
  F16,
  BF16,
  I64,
};

enum class RunStatus : uint8_t {
  Pass,
  Fail,
  CompileFail,
  RuntimeFail,
  EmitOnlyOk,
  EmitOnlyFail,
};

template <class... Ts>
struct Overloaded : Ts... { using Ts::operator()...; };
template <class... Ts>
Overloaded(Ts...) -> Overloaded<Ts...>;

// Closed per-axis launch extent expression parsed once at the manifest boundary.
// ParamDiv preserves `div >= 1` by construction via parseGridAxisRule.
struct GridAxisRule {
  struct Const { uint64_t val; };
  struct ParamDiv { uint64_t slot; uint64_t div; };
  struct Unresolved {};

  std::variant<Const, ParamDiv, Unresolved> data = Unresolved{};

  static constexpr GridAxisRule makeConst(uint64_t v) { return {Const{v}}; }
  static constexpr GridAxisRule makeParamDiv(uint64_t slot, uint64_t div) {
    return {ParamDiv{slot, div}};
  }
  static constexpr GridAxisRule makeUnresolved() { return {Unresolved{}}; }
};

struct LaunchRules {
  GridAxisRule x = GridAxisRule::makeConst(1u);
  GridAxisRule y = GridAxisRule::makeConst(1u);
  GridAxisRule z = GridAxisRule::makeConst(1u);
};

struct DTypeInfo {
  const char *name;
  uint64_t elemBytes;
};

constexpr DTypeInfo dtypeInfo(DType dt) {
  switch (dt) {
    case DType::F32:  return {"f32", 4u};
    case DType::F16:  return {"f16", 2u};
    case DType::BF16: return {"bf16", 2u};
    case DType::I64:  return {"i64", 8u};
  }
}

struct KernelKindInfo {
  const char *name;
  bool isContraction;
  uint64_t expectedMaxSlot;
};

constexpr KernelKindInfo kindInfo(KernelKind k) {
  switch (k) {
    case KernelKind::Dense:                 return {"dense", true, 2u};
    case KernelKind::DenseF16Acc:           return {"dense_f16_acc", true, 2u};
    case KernelKind::DenseExact:            return {"dense_exact", true, 2u};
    case KernelKind::DenseBT:               return {"dense_bt", true, 2u};
    case KernelKind::F16AccOverflow:        return {"f16_acc_overflow", true, 2u};
    case KernelKind::F16AccOverflowWidened: return {"f16_acc_overflow_widened", true, 2u};
    case KernelKind::GeGlu:                 return {"geglu", false, 1u};
    case KernelKind::GateUpGeGluFused:      return {"gateup_geglu_fused", true, 2u};
    case KernelKind::GateUpGeGluFusedBT:    return {"gateup_geglu_fused_bt", true, 2u};
    case KernelKind::GateUpBadConst:        return {"gateup_bad_const", true, 2u};
    case KernelKind::Softmax:               return {"softmax", false, 3u};
    case KernelKind::SoftmaxStrict:         return {"softmax_strict", false, 3u};
    case KernelKind::SoftmaxTemp:           return {"softmax_temp", false, 4u};
    case KernelKind::SoftmaxAux:            return {"softmax_aux", false, 4u};
    case KernelKind::RowSum:                return {"row_sum", false, 3u};
    case KernelKind::RowSumStrict:          return {"row_sum_strict", false, 3u};
    case KernelKind::RowSumI64:             return {"row_sum_i64", false, 3u};
    case KernelKind::RowSumBF16:            return {"row_sum_bf16", false, 3u};
    case KernelKind::VocabOnline:           return {"vocab_online", false, 5u};
    case KernelKind::EmitOnly:              return {"emit_only", false, 0u};
    case KernelKind::PackBlk64:             return {"pack_blk64", false, 1u};
    case KernelKind::DenseBlk64:            return {"dense_blk64", true, 2u};
    case KernelKind::DenseBf16ViaF16:       return {"dense_bf16_via_f16", true, 2u};
    case KernelKind::VocabFusedS1:          return {"vocab_fused_s1", true, 7u};
    case KernelKind::VocabFusedS1Masked:    return {"vocab_fused_s1_masked", true, 8u};
    case KernelKind::VocabFusedS2:          return {"vocab_fused_s2", false, 9u};
    case KernelKind::ScSparseTop64:         return {"sc_sparse_top64", false, 3u};
  }
}

constexpr KernelKind kAllKernelKinds[] = {
  KernelKind::Dense,
  KernelKind::DenseF16Acc,
  KernelKind::DenseExact,
  KernelKind::DenseBT,
  KernelKind::F16AccOverflow,
  KernelKind::F16AccOverflowWidened,
  KernelKind::GeGlu,
  KernelKind::GateUpGeGluFused,
  KernelKind::GateUpGeGluFusedBT,
  KernelKind::GateUpBadConst,
  KernelKind::Softmax,
  KernelKind::SoftmaxStrict,
  KernelKind::SoftmaxTemp,
  KernelKind::SoftmaxAux,
  KernelKind::RowSum,
  KernelKind::RowSumStrict,
  KernelKind::RowSumI64,
  KernelKind::RowSumBF16,
  KernelKind::VocabOnline,
  KernelKind::EmitOnly,
  KernelKind::PackBlk64,
  KernelKind::DenseBlk64,
  KernelKind::DenseBf16ViaF16,
  KernelKind::VocabFusedS1,
  KernelKind::VocabFusedS1Masked,
  KernelKind::VocabFusedS2,
  KernelKind::ScSparseTop64,
};
static_assert(std::size(kAllKernelKinds) == static_cast<size_t>(KernelKind::ScSparseTop64) + 1u);

constexpr uint64_t kScSparseVocab = 262144u;
constexpr float kVocabSoftcap = 30.0f;
constexpr float kSoftmaxTempInvTemp = 2.0f;

constexpr uint64_t roundUp64(uint64_t n) {
  return (n == 0u) ? 0u : (((n + 63u) / 64u) * 64u);
}
static_assert(roundUp64(0u) == 0u);
static_assert(roundUp64(1u) == 64u);
static_assert(roundUp64(64u) == 64u);
static_assert(roundUp64(515u) == 576u);
static_assert(roundUp64(262144u) == 262144u);

constexpr bool isVocabFusedS1Kind(KernelKind k) {
  return k == KernelKind::VocabFusedS1 || k == KernelKind::VocabFusedS1Masked;
}

constexpr const char *kindName(KernelKind k) {
  return kindInfo(k).name;
}

constexpr bool isContractionKind(KernelKind k) {
  return kindInfo(k).isContraction;
}

constexpr const char *launchModeName(LaunchMode m) {
  switch (m) {
    case LaunchMode::TiledMma:     return "tiled_mma";
    case LaunchMode::GroupPerRow:  return "group_per_row";
    case LaunchMode::SingleGroup:  return "single_group";
    case LaunchMode::WarpPerRow:   return "warp_per_row";
    case LaunchMode::GlobalReduce: return "global_reduce";
    case LaunchMode::Element1D:    return "element_1d";
    case LaunchMode::Element2D:    return "element_2d";
    case LaunchMode::Scalar:       return "scalar";
  }
}

constexpr const char *statusName(RunStatus st) {
  switch (st) {
    case RunStatus::Pass:         return "PASS";
    case RunStatus::Fail:         return "FAIL";
    case RunStatus::CompileFail:  return "COMPILE_FAIL";
    case RunStatus::RuntimeFail:  return "RUNTIME_FAIL";
    case RunStatus::EmitOnlyOk:   return "EMIT_ONLY";
    case RunStatus::EmitOnlyFail: return "EMIT_ONLY_FAIL";
  }
}

constexpr std::optional<KernelKind> parseKernelKind(std::string_view sv) {
  for (KernelKind k : kAllKernelKinds) {
    if (sv == kindInfo(k).name) return k;
  }
  return std::nullopt;
}
static_assert(parseKernelKind("dense") == KernelKind::Dense);
static_assert(parseKernelKind("dense_f16_acc") == KernelKind::DenseF16Acc);
static_assert(parseKernelKind("dense_bt") == KernelKind::DenseBT);
static_assert(parseKernelKind("f16_acc_overflow") == KernelKind::F16AccOverflow);
static_assert(parseKernelKind("f16_acc_overflow_widened") == KernelKind::F16AccOverflowWidened);
static_assert(parseKernelKind("gateup_geglu_fused_bt") == KernelKind::GateUpGeGluFusedBT);
static_assert(parseKernelKind("gateup_bad_const") == KernelKind::GateUpBadConst);
static_assert(parseKernelKind("softmax_temp") == KernelKind::SoftmaxTemp);
static_assert(parseKernelKind("softmax_aux") == KernelKind::SoftmaxAux);
static_assert(parseKernelKind("row_sum_i64") == KernelKind::RowSumI64);
static_assert(parseKernelKind("row_sum_bf16") == KernelKind::RowSumBF16);
static_assert(parseKernelKind("pack_blk64") == KernelKind::PackBlk64);
static_assert(parseKernelKind("dense_blk64") == KernelKind::DenseBlk64);
static_assert(parseKernelKind("dense_bf16_via_f16") == KernelKind::DenseBf16ViaF16);
static_assert(parseKernelKind("vocab_fused_s1") == KernelKind::VocabFusedS1);
static_assert(parseKernelKind("vocab_fused_s1_masked") == KernelKind::VocabFusedS1Masked);
static_assert(parseKernelKind("vocab_fused_s2") == KernelKind::VocabFusedS2);
static_assert(parseKernelKind("sc_sparse_top64") == KernelKind::ScSparseTop64);

std::optional<LaunchMode> parseLaunchMode(std::string_view sv) {
  if (sv == "tiled_mma")     return LaunchMode::TiledMma;
  if (sv == "group_per_row") return LaunchMode::GroupPerRow;
  if (sv == "single_group")  return LaunchMode::SingleGroup;
  if (sv == "warp_per_row")  return LaunchMode::WarpPerRow;
  if (sv == "global_reduce") return LaunchMode::GlobalReduce;
  if (sv == "element_1d")    return LaunchMode::Element1D;
  if (sv == "element_2d")    return LaunchMode::Element2D;
  if (sv == "scalar")        return LaunchMode::Scalar;
  return std::nullopt;
}

std::optional<DType> parseDType(std::string_view sv) {
  if (sv == "f32")  return DType::F32;
  if (sv == "f16")  return DType::F16;
  if (sv == "bf16") return DType::BF16;
  if (sv == "i64")  return DType::I64;
  return std::nullopt;
}

std::string formatGridAxisRule(const GridAxisRule &rule) {
  return std::visit(
      Overloaded{
          [](const GridAxisRule::Const &c) {
            return "const:" + std::to_string(c.val);
          },
          [](const GridAxisRule::ParamDiv &p) {
            return "param:" + std::to_string(p.slot) + ":div:" + std::to_string(p.div);
          },
          [](const GridAxisRule::Unresolved &) {
            return std::string("unresolved");
          },
      },
      rule.data);
}

std::string formatLaunchRules(const LaunchRules &rules) {
  return formatGridAxisRule(rules.x) + ";" +
         formatGridAxisRule(rules.y) + ";" +
         formatGridAxisRule(rules.z);
}

struct ManifestRow {
  std::string name;
  KernelKind kind = KernelKind::Dense;
  DType inTy = DType::F32;
  DType outTy = DType::F32;
  uint64_t M = 0;
  uint64_t N = 0;
  uint64_t K = 0;
  LaunchMode launchMode = LaunchMode::Scalar;
  LaunchRules launchRules;
  uint64_t gridX = 1;
  uint64_t gridY = 1;
  uint64_t gridZ = 1;
  uint64_t blockX = 1;
  uint64_t blockY = 1;
  uint64_t blockZ = 1;
  uint64_t sharedBytes = 0;
  bool usesMma = false;
  bool usesWarp = false;
  uint64_t tileM = 0;
  uint64_t tileN = 0;
  uint64_t tileK = 0;
  std::string metalFile;
};

// Pacing policy parsed once at the CLI boundary. Continuous (paceMs == 0) is
// always the default; paced experiments require explicit --pace-ms <N> and are
// stamped in every row so paced numbers cannot be misread as continuous runs.
struct PacingConfig {
  enum class Mode : uint8_t {
    Continuous,
    Paced,
  };
  Mode mode = Mode::Continuous;
  uint64_t paceMs = 0;

  static constexpr PacingConfig continuous() { return {Mode::Continuous, 0u}; }
  static constexpr PacingConfig fromMs(uint64_t ms) {
    return (ms == 0u) ? continuous() : PacingConfig{Mode::Paced, ms};
  }

  std::string label() const {
    if (mode == Mode::Continuous) return "continuous";
    return "paced_" + std::to_string(paceMs) + "ms";
  }

  void sleepBetweenRuns() const {
    if (mode == Mode::Paced && paceMs > 0u) {
      std::this_thread::sleep_for(std::chrono::milliseconds(paceMs));
    }
  }
};

struct RunAccounting {
  uint64_t warmups = 0;       // warmup iterations completed cleanly
  uint64_t startedRuns = 0;   // timed runs started
  uint64_t completedRuns = 0; // timed runs completed cleanly
  uint64_t failedRuns = 0;    // failed runs/dispatches (never omitted from denominator)
  uint64_t cmdBufs = 0;       // MTLCommandBuffers committed during timed phase
  uint64_t cpuWaits = 0;      // waitUntilCompleted calls during timed phase
};

// Strictly separate clock domains: monotonic steady_clock wall time is primary;
// Metal hardware GPU timestamps (GPUEndTime - GPUStartTime) are secondary and
// remain empty whenever unavailable — never falling back to wall time.
struct ClockSummary {
  std::optional<double> wallP50Ms;
  std::optional<double> wallP95Ms;
  std::optional<double> gpuP50Ms;
  std::optional<double> gpuP95Ms;
};

struct KernelResult {
  std::string label;
  std::string name;
  KernelKind kind = KernelKind::Dense;
  DType inTy = DType::F32;
  DType outTy = DType::F32;
  uint64_t M = 0, N = 0, K = 0;
  LaunchMode launchMode = LaunchMode::Scalar;
  std::string launchRule;
  uint64_t gridX = 0, gridY = 0, gridZ = 0;
  uint64_t blockX = 0, blockY = 0, blockZ = 0;
  uint64_t sharedBytes = 0;
  bool usesMma = false;
  bool usesWarp = false;
  uint64_t tileM = 0, tileN = 0, tileK = 0;
  std::string pacingMode = "continuous";
  RunStatus status = RunStatus::Fail;
  double compileMs = 0.0;
  RunAccounting counts;
  ClockSummary timing;
  double tflops = 0.0;
  double gbps = 0.0;
  double maxAbsErr = 0.0;
  double relL2Err = 0.0;
  uint64_t nanInfCount = 0;
  uint64_t verifiedElems = 0;
  double physFootprintMiB = 0.0;
  double peakPhysMiB = 0.0;
  double deltaPhysMiB = 0.0;
  std::string note;
};

KernelResult makeBaseResult(const ManifestRow &row, const std::string &label,
                            const PacingConfig &pacing) {
  KernelResult res;
  res.label = label;
  res.name = row.name;
  res.kind = row.kind;
  res.inTy = row.inTy;
  res.outTy = row.outTy;
  res.M = row.M; res.N = row.N; res.K = row.K;
  res.launchMode = row.launchMode;
  res.launchRule = formatLaunchRules(row.launchRules);
  res.gridX = row.gridX; res.gridY = row.gridY; res.gridZ = row.gridZ;
  res.blockX = row.blockX; res.blockY = row.blockY; res.blockZ = row.blockZ;
  res.sharedBytes = row.sharedBytes;
  res.usesMma = row.usesMma;
  res.usesWarp = row.usesWarp;
  res.tileM = row.tileM; res.tileN = row.tileN; res.tileK = row.tileK;
  res.pacingMode = pacing.label();
  return res;
}

// Closed runtime scalar parameter bindings shared between launch-grid
// evaluation (integer slots only) and Metal encoder argument binding so slot
// assignments and scalar types cannot drift.
struct ScalarBinding {
  uint64_t slot = 0;
  std::variant<int64_t, float> value = int64_t{0};
};

struct ScalarBindings {
  static constexpr size_t kMaxParams = 4u;
  ScalarBinding entries[kMaxParams]{};
  size_t count = 0;

  void push(uint64_t slot, int64_t val) {
    if (count < kMaxParams) {
      entries[count++] = {slot, val};
    }
  }

  void pushFloat(uint64_t slot, float val) {
    if (count < kMaxParams) {
      entries[count++] = {slot, val};
    }
  }

  std::optional<int64_t> find(uint64_t slot) const {
    for (size_t i = 0; i < count; ++i) {
      if (entries[i].slot == slot) {
        if (const auto *iv = std::get_if<int64_t>(&entries[i].value)) {
          return *iv;
        }
        return std::nullopt;
      }
    }
    return std::nullopt;
  }
};

constexpr float vocabFusedInvTemp(const ManifestRow &row) {
  if (row.kind == KernelKind::VocabFusedS1Masked) return 0.5f;
  return (row.N >= 64u && (row.N % 64u) == 0u) ? 1.0f : 0.7f;
}

ScalarBindings buildRuntimeScalars(const ManifestRow &row) {
  ScalarBindings sb;
  const int64_t mVal = static_cast<int64_t>(row.M);
  const int64_t nVal = static_cast<int64_t>(row.N);
  switch (row.kind) {
    case KernelKind::Softmax:
    case KernelKind::SoftmaxStrict:
    case KernelKind::RowSum:
    case KernelKind::RowSumStrict:
    case KernelKind::RowSumI64:
    case KernelKind::RowSumBF16:
      sb.push(2u, mVal);
      sb.push(3u, nVal);
      break;
    case KernelKind::SoftmaxTemp:
      sb.push(2u, mVal);
      sb.push(3u, nVal);
      sb.pushFloat(4u, kSoftmaxTempInvTemp);
      break;
    case KernelKind::SoftmaxAux:
      sb.push(3u, mVal);
      sb.push(4u, nVal);
      break;
    case KernelKind::VocabOnline:
      sb.push(4u, mVal);
      sb.push(5u, nVal);
      break;
    case KernelKind::VocabFusedS1:
    case KernelKind::VocabFusedS1Masked:
      sb.pushFloat(6u, vocabFusedInvTemp(row));
      sb.pushFloat(7u, kVocabSoftcap);
      break;
    case KernelKind::VocabFusedS2:
      sb.push(8u, mVal);
      sb.push(9u, nVal);
      break;
    case KernelKind::Dense:
    case KernelKind::DenseF16Acc:
    case KernelKind::DenseExact:
    case KernelKind::DenseBT:
    case KernelKind::F16AccOverflow:
    case KernelKind::F16AccOverflowWidened:
    case KernelKind::DenseBlk64:
    case KernelKind::DenseBf16ViaF16:
    case KernelKind::PackBlk64:
    case KernelKind::GeGlu:
    case KernelKind::GateUpGeGluFused:
    case KernelKind::GateUpGeGluFusedBT:
    case KernelKind::GateUpBadConst:
    case KernelKind::ScSparseTop64:
    case KernelKind::EmitOnly:
      break;
  }
  return sb;
}

enum class LaunchErrorKind : uint8_t {
  UnresolvedExtent,
  MissingParamSlot,
  NegativeExtent,
  GridUint32Overflow,
  ZeroBlockDim,
  InvalidDivisor,
};

constexpr const char *launchErrorName(LaunchErrorKind e) {
  switch (e) {
    case LaunchErrorKind::UnresolvedExtent:   return "unresolved_extent";
    case LaunchErrorKind::MissingParamSlot:   return "missing_param_slot";
    case LaunchErrorKind::NegativeExtent:     return "negative_extent";
    case LaunchErrorKind::GridUint32Overflow: return "grid_uint32_overflow";
    case LaunchErrorKind::ZeroBlockDim:       return "zero_block_dim";
    case LaunchErrorKind::InvalidDivisor:     return "invalid_divisor";
  }
}

// Proof-carrying dispatch outcomes from evalLaunchGrid:
// - EmptyNoOp: every axis is well-formed and at least one evaluates to 0.
// - ValidGrid: every grid & block dimension is positive and fits in uint32_t.
// - LaunchError: an exact boundary violation preventing GPU submission.
struct EmptyNoOp {
  uint64_t bX = 0, bY = 0, bZ = 0;
};

struct ValidGrid {
  uint64_t gX = 0, gY = 0, gZ = 0;
  uint64_t bX = 0, bY = 0, bZ = 0;
};

struct LaunchError {
  LaunchErrorKind kind = LaunchErrorKind::UnresolvedExtent;
  std::string detail;
};

using LaunchEval = std::variant<EmptyNoOp, ValidGrid, LaunchError>;

std::variant<uint64_t, LaunchError> evalAxisRule(
    const GridAxisRule &rule, uint64_t blockDim, const ScalarBindings &params,
    const char *axisLabel) {
  constexpr uint64_t kMaxU32 = std::numeric_limits<uint32_t>::max();
  return std::visit(
      Overloaded{
          [&](const GridAxisRule::Unresolved &) -> std::variant<uint64_t, LaunchError> {
            return LaunchError{LaunchErrorKind::UnresolvedExtent, axisLabel};
          },
          [&](const GridAxisRule::Const &c) -> std::variant<uint64_t, LaunchError> {
            if (c.val == 0u) return uint64_t{0u};
            if (c.val > kMaxU32 || c.val > kMaxU32 / blockDim) {
              return LaunchError{LaunchErrorKind::GridUint32Overflow, axisLabel};
            }
            return c.val;
          },
          [&](const GridAxisRule::ParamDiv &p) -> std::variant<uint64_t, LaunchError> {
            if (p.div == 0u) {
              return LaunchError{LaunchErrorKind::InvalidDivisor, axisLabel};
            }
            const auto found = params.find(p.slot);
            if (!found) {
              return LaunchError{LaunchErrorKind::MissingParamSlot,
                                 std::string(axisLabel) + ":slot=" + std::to_string(p.slot)};
            }
            const int64_t raw = *found;
            if (raw < 0) {
              return LaunchError{LaunchErrorKind::NegativeExtent,
                                 std::string(axisLabel) + "=" + std::to_string(raw)};
            }
            if (raw == 0) return uint64_t{0u};
            const uint64_t uval = static_cast<uint64_t>(raw);
            if (uval > kMaxU32) {
              return LaunchError{LaunchErrorKind::GridUint32Overflow, axisLabel};
            }
            const uint64_t grid = 1u + (uval - 1u) / p.div;
            if (grid > kMaxU32 || grid > kMaxU32 / blockDim) {
              return LaunchError{LaunchErrorKind::GridUint32Overflow, axisLabel};
            }
            return grid;
          },
      },
      rule.data);
}

LaunchEval evalLaunchGrid(const LaunchRules &rules,
                          uint64_t bX, uint64_t bY, uint64_t bZ,
                          const ScalarBindings &params) {
  constexpr uint64_t kMaxU32 = std::numeric_limits<uint32_t>::max();
  if (bX == 0u || bY == 0u || bZ == 0u) {
    return LaunchError{LaunchErrorKind::ZeroBlockDim, "block_dim_zero"};
  }
  if (bX > kMaxU32 || bY > kMaxU32 || bZ > kMaxU32) {
    return LaunchError{LaunchErrorKind::GridUint32Overflow, "block_dim"};
  }

  // Evaluate all three axes before deciding EmptyNoOp so an error on Y or Z
  // cannot be masked by a zero extent on X.
  const auto rx = evalAxisRule(rules.x, bX, params, "gridX");
  if (const auto *err = std::get_if<LaunchError>(&rx)) return *err;
  const auto ry = evalAxisRule(rules.y, bY, params, "gridY");
  if (const auto *err = std::get_if<LaunchError>(&ry)) return *err;
  const auto rz = evalAxisRule(rules.z, bZ, params, "gridZ");
  if (const auto *err = std::get_if<LaunchError>(&rz)) return *err;

  const uint64_t gX = std::get<uint64_t>(rx);
  const uint64_t gY = std::get<uint64_t>(ry);
  const uint64_t gZ = std::get<uint64_t>(rz);
  if (gX == 0u || gY == 0u || gZ == 0u) {
    return EmptyNoOp{bX, bY, bZ};
  }
  return ValidGrid{gX, gY, gZ, bX, bY, bZ};
}

// ---------------------------------------------------------------------------
// 2. IEEE-754 Exact Format Conversions & Output Poison / Scan Helpers
// ---------------------------------------------------------------------------

inline uint16_t f32ToBf16(float x) {
  uint32_t u = std::bit_cast<uint32_t>(x);
  if ((u & 0x7FFFFFFFu) > 0x7F800000u) {
    return static_cast<uint16_t>((u >> 16u) | 0x0040u);
  }
  const uint32_t lsb = (u >> 16u) & 1u;
  u += 0x7FFFu + lsb;
  return static_cast<uint16_t>(u >> 16u);
}

inline float bf16ToF32(uint16_t b) {
  return std::bit_cast<float>(static_cast<uint32_t>(b) << 16u);
}

inline uint16_t f32ToF16(float x) {
  const __fp16 h = static_cast<__fp16>(x);
  return std::bit_cast<uint16_t>(h);
}

inline float f16ToF32(uint16_t h) {
  return static_cast<float>(std::bit_cast<__fp16>(h));
}

inline float readElemF32(const void *buf, DType dt, uint64_t idx) {
  switch (dt) {
    case DType::F32:  return static_cast<const float *>(buf)[idx];
    case DType::F16:  return f16ToF32(static_cast<const uint16_t *>(buf)[idx]);
    case DType::BF16: return bf16ToF32(static_cast<const uint16_t *>(buf)[idx]);
    case DType::I64:  return static_cast<float>(static_cast<const int64_t *>(buf)[idx]);
  }
}

inline void writeElemF32(void *buf, DType dt, uint64_t idx, float v) {
  switch (dt) {
    case DType::F32:  static_cast<float *>(buf)[idx] = v; break;
    case DType::F16:  static_cast<uint16_t *>(buf)[idx] = f32ToF16(v); break;
    case DType::BF16: static_cast<uint16_t *>(buf)[idx] = f32ToBf16(v); break;
    case DType::I64:  static_cast<int64_t *>(buf)[idx] = static_cast<int64_t>(v); break;
  }
}

// -32768.0 is exact in F32 (0xC7000000), F16 (0xF800), and BF16 (0xC700),
// and far outside all valid test output ranges. Pre-filling outputs with this
// sentinel guarantees even a single unwritten tail element or skipped row is
// caught with a large finite error while distinguishing true NaN/Inf bugs.
constexpr float kPoisonVal = -32768.0f;
constexpr uint32_t kPoisonBitsF32  = 0xC7000000u;
constexpr uint16_t kPoisonBitsF16  = 0xF800u;
constexpr uint16_t kPoisonBitsBF16 = 0xC700u;
// Distinct from -1 (valid all-masked argmax sentinel) and all [0, N) indices.
constexpr int32_t kPoisonIdxI32    = -777777;
// Distinct from 0, 32 (old lane-0 bug), and 2016 (expected sum(0..63)).
constexpr int64_t kPoisonI64       = -0x77777777777777LL;

void fillPoisonI32(void *buf, uint64_t count) {
  auto *p = static_cast<int32_t *>(buf);
  std::fill(p, p + count, kPoisonIdxI32);
}

void fillPoison(void *buf, DType dt, uint64_t count) {
  switch (dt) {
    case DType::F32: {
      auto *p = static_cast<uint32_t *>(buf);
      std::fill(p, p + count, kPoisonBitsF32);
      break;
    }
    case DType::F16: {
      auto *p = static_cast<uint16_t *>(buf);
      std::fill(p, p + count, kPoisonBitsF16);
      break;
    }
    case DType::BF16: {
      auto *p = static_cast<uint16_t *>(buf);
      std::fill(p, p + count, kPoisonBitsBF16);
      break;
    }
    case DType::I64: {
      auto *p = static_cast<int64_t *>(buf);
      std::fill(p, p + count, kPoisonI64);
      break;
    }
  }
}

struct OutputScan {
  uint64_t nanInfCount = 0;
  uint64_t poisonCount = 0;
};

OutputScan scanOutputBuffer(const void *buf, DType dt, uint64_t count) {
  OutputScan s;
  switch (dt) {
    case DType::F32: {
      const auto *p = static_cast<const uint32_t *>(buf);
      for (uint64_t i = 0; i < count; ++i) {
        const uint32_t u = p[i];
        if ((u & 0x7F800000u) == 0x7F800000u) ++s.nanInfCount;
        else if (u == kPoisonBitsF32) ++s.poisonCount;
      }
      break;
    }
    case DType::F16: {
      const auto *p = static_cast<const uint16_t *>(buf);
      for (uint64_t i = 0; i < count; ++i) {
        const uint16_t u = p[i];
        if ((u & 0x7C00u) == 0x7C00u) ++s.nanInfCount;
        else if (u == kPoisonBitsF16) ++s.poisonCount;
      }
      break;
    }
    case DType::BF16: {
      const auto *p = static_cast<const uint16_t *>(buf);
      for (uint64_t i = 0; i < count; ++i) {
        const uint16_t u = p[i];
        if ((u & 0x7F80u) == 0x7F80u) ++s.nanInfCount;
        else if (u == kPoisonBitsBF16) ++s.poisonCount;
      }
      break;
    }
    case DType::I64: {
      const auto *p = static_cast<const int64_t *>(buf);
      for (uint64_t i = 0; i < count; ++i) {
        if (p[i] == kPoisonI64) ++s.poisonCount;
      }
      break;
    }
  }
  return s;
}

// ---------------------------------------------------------------------------
// 3. Physical Footprint Measurement & Statistics
// ---------------------------------------------------------------------------

struct PhysMemSample {
  double curMiB = 0.0;
  double lifetimePeakMiB = 0.0;
};

PhysMemSample samplePhysFootprint() {
  constexpr double kMiB = 1024.0 * 1024.0;
  double cur = 0.0;
  double peak = 0.0;

  task_vm_info_data_t vm{};
  mach_msg_type_number_t count = TASK_VM_INFO_COUNT;
  if (task_info(mach_task_self(), TASK_VM_INFO,
                reinterpret_cast<task_info_t>(&vm), &count) == KERN_SUCCESS) {
    cur = static_cast<double>(vm.phys_footprint) / kMiB;
    peak = cur;
#ifdef TASK_VM_INFO_REV2_COUNT
    if (count >= TASK_VM_INFO_REV2_COUNT) {
      peak = std::max(peak, static_cast<double>(vm.ledger_phys_footprint_peak) / kMiB);
    }
#endif
  }

  // proc_pid_rusage(RUSAGE_INFO_V4) captures kernel-tracked lifetime peak
  // physical footprint even when unprivileged TASK_VM_INFO omits ledger peak.
  rusage_info_v4 ru{};
  if (proc_pid_rusage(getpid(), RUSAGE_INFO_V4,
                      reinterpret_cast<rusage_info_t *>(&ru)) == 0) {
    if (cur == 0.0) {
      cur = static_cast<double>(ru.ri_phys_footprint) / kMiB;
    }
    peak = std::max(peak, static_cast<double>(ru.ri_lifetime_max_phys_footprint) / kMiB);
  }
  return {cur, peak};
}

double percentile(std::vector<double> vals, double q) {
  if (vals.empty()) return 0.0;
  std::sort(vals.begin(), vals.end());
  const double pos = q * static_cast<double>(vals.size() - 1u);
  const size_t lo = static_cast<size_t>(std::floor(pos));
  const size_t hi = std::min(vals.size() - 1u, lo + 1u);
  const double frac = pos - static_cast<double>(lo);
  return vals[lo] * (1.0 - frac) + vals[hi] * frac;
}

ClockSummary summarizeClocks(const std::vector<double> &wallMs,
                             const std::vector<double> &gpuMs,
                             uint64_t completedRuns) {
  ClockSummary cs;
  if (!wallMs.empty()) {
    cs.wallP50Ms = percentile(wallMs, 0.50);
    cs.wallP95Ms = percentile(wallMs, 0.95);
  }
  // Emit hardware GPU percentiles only when every completed run reported valid
  // GPUStartTime/GPUEndTime timestamps so missing samples cannot skew medians.
  if (!gpuMs.empty() && gpuMs.size() == static_cast<size_t>(completedRuns)) {
    cs.gpuP50Ms = percentile(gpuMs, 0.50);
    cs.gpuP95Ms = percentile(gpuMs, 0.95);
  }
  return cs;
}

std::string formatOptMs(const std::optional<double> &v, int prec) {
  if (!v) return "na";
  std::ostringstream os;
  os << std::fixed << std::setprecision(prec) << *v;
  return os.str();
}

std::string formatRunDenom(const RunAccounting &c) {
  std::ostringstream os;
  os << c.completedRuns << "/" << c.startedRuns;
  if (c.failedRuns > 0u) os << "!";
  return os.str();
}

std::string sanitizeOneLine(std::string s, size_t maxLen = 320) {
  for (char &c : s) {
    if (c == '\n' || c == '\r' || c == '\t') c = ' ';
  }
  if (s.size() > maxLen) {
    s.resize(maxLen - 3);
    s += "...";
  }
  return s;
}

// ---------------------------------------------------------------------------
// 4. Manifest Parser & Launch Boundary Self-Check
// ---------------------------------------------------------------------------

bool parseU64(std::string_view sv, uint64_t &out) {
  if (sv.empty()) return false;
  uint64_t v = 0;
  for (char c : sv) {
    if (c < '0' || c > '9') return false;
    const uint64_t d = static_cast<uint64_t>(c - '0');
    if (v > (std::numeric_limits<uint64_t>::max() - d) / 10u) return false;
    v = v * 10u + d;
  }
  out = v;
  return true;
}

std::optional<GridAxisRule> parseGridAxisRule(std::string_view sv) {
  if (sv == "unresolved") return GridAxisRule::makeUnresolved();
  constexpr std::string_view kConstPfx = "const:";
  if (sv.starts_with(kConstPfx)) {
    uint64_t val = 0;
    if (!parseU64(sv.substr(kConstPfx.size()), val)) return std::nullopt;
    return GridAxisRule::makeConst(val);
  }
  constexpr std::string_view kParamPfx = "param:";
  constexpr std::string_view kDivSep = ":div:";
  if (sv.starts_with(kParamPfx)) {
    const std::string_view rest = sv.substr(kParamPfx.size());
    const size_t sep = rest.find(kDivSep);
    if (sep == std::string_view::npos) return std::nullopt;
    uint64_t slot = 0;
    uint64_t div = 0;
    if (!parseU64(rest.substr(0, sep), slot)) return std::nullopt;
    if (!parseU64(rest.substr(sep + kDivSep.size()), div) || div == 0u) return std::nullopt;
    return GridAxisRule::makeParamDiv(slot, div);
  }
  return std::nullopt;
}

void verifyLaunchBoundaryContract() {
  auto fail = [](const char *checkName, const std::string &why) {
    std::cerr << "runner: fatal: launch boundary self-check failed ["
              << checkName << "]: " << why << "\n";
    std::exit(2);
  };

  const auto c1Opt = parseGridAxisRule("const:1");
  const auto p2d1Opt = parseGridAxisRule("param:2:div:1");
  const auto p2d8Opt = parseGridAxisRule("param:2:div:8");
  const auto unresOpt = parseGridAxisRule("unresolved");
  if (!c1Opt || !p2d1Opt || !p2d8Opt || !unresOpt) {
    fail("parse_rules", "failed to parse canonical GridAxisRule literals");
  }
  const GridAxisRule c1 = *c1Opt;
  const GridAxisRule p2d1 = *p2d1Opt;
  const GridAxisRule p2d8 = *p2d8Opt;
  const GridAxisRule unres = *unresOpt;

  // 1. param:2:div:1 with arg[2] = 256 -> gridX = 256
  {
    ScalarBindings sb;
    sb.push(2u, 256);
    const LaunchEval ev = evalLaunchGrid({p2d1, c1, c1}, 256u, 1u, 1u, sb);
    const auto *vg = std::get_if<ValidGrid>(&ev);
    if (!vg || vg->gX != 256u || vg->gY != 1u || vg->gZ != 1u ||
        vg->bX != 256u || vg->bY != 1u || vg->bZ != 1u) {
      fail("param_256", "expected ValidGrid(256x1x1 / 256x1x1)");
    }
  }

  // 2. param:2:div:1 with arg[2] = 0 -> EmptyNoOp
  {
    ScalarBindings sb;
    sb.push(2u, 0);
    const LaunchEval ev = evalLaunchGrid({p2d1, c1, c1}, 256u, 1u, 1u, sb);
    if (!std::holds_alternative<EmptyNoOp>(ev)) {
      fail("param_zero", "expected EmptyNoOp");
    }
  }

  // 3. param:2:div:1 with arg[2] = -1 -> rejected negative_extent
  {
    ScalarBindings sb;
    sb.push(2u, -1);
    const LaunchEval ev = evalLaunchGrid({p2d1, c1, c1}, 256u, 1u, 1u, sb);
    const auto *err = std::get_if<LaunchError>(&ev);
    if (!err || err->kind != LaunchErrorKind::NegativeExtent) {
      fail("param_neg", "expected LaunchError(negative_extent)");
    }
  }

  // 4. param:2:div:1 with arg[2] = 16777216 (* 256 > UINT32_MAX) -> rejected grid_uint32_overflow
  {
    ScalarBindings sb;
    sb.push(2u, 16777216);
    const LaunchEval ev = evalLaunchGrid({p2d1, c1, c1}, 256u, 1u, 1u, sb);
    const auto *err = std::get_if<LaunchError>(&ev);
    if (!err || err->kind != LaunchErrorKind::GridUint32Overflow) {
      fail("grid_u32_overflow", "expected LaunchError(grid_uint32_overflow)");
    }
  }

  // 5. param:2:div:8 with arg[2] = 17 -> gridX = 3 (partial warp-per-row tile)
  {
    ScalarBindings sb;
    sb.push(2u, 17);
    const LaunchEval ev = evalLaunchGrid({p2d8, c1, c1}, 256u, 1u, 1u, sb);
    const auto *vg = std::get_if<ValidGrid>(&ev);
    if (!vg || vg->gX != 3u || vg->gY != 1u || vg->gZ != 1u) {
      fail("param_div8_17", "expected ValidGrid(gridX=3)");
    }
  }

  // 6. unresolved -> rejected unresolved_extent
  {
    ScalarBindings sb;
    const LaunchEval ev = evalLaunchGrid({unres, c1, c1}, 256u, 1u, 1u, sb);
    const auto *err = std::get_if<LaunchError>(&ev);
    if (!err || err->kind != LaunchErrorKind::UnresolvedExtent) {
      fail("unresolved", "expected LaunchError(unresolved_extent)");
    }
  }

  // 7. float scalar in a ParamDiv slot -> rejected missing_param_slot
  {
    ScalarBindings sb;
    sb.pushFloat(2u, 30.0f);
    const LaunchEval ev = evalLaunchGrid({p2d1, c1, c1}, 256u, 1u, 1u, sb);
    const auto *err = std::get_if<LaunchError>(&ev);
    if (!err || err->kind != LaunchErrorKind::MissingParamSlot) {
      fail("float_slot_reject", "expected LaunchError(missing_param_slot) for float scalar");
    }
  }

  std::cout << "[runner] launch boundary self-check: 7/7 PASSED "
            << "(param:2:div:1@256=256, @0=empty_noop, @-1=negative_extent, "
            << "@16777216*256=grid_uint32_overflow, param:2:div:8@17=3, "
            << "unresolved=unresolved_extent, float_slot=missing_param_slot)\n";
}

std::vector<std::string_view> splitTabs(std::string_view line) {
  std::vector<std::string_view> fields;
  size_t pos = 0;
  while (true) {
    const size_t next = line.find('\t', pos);
    if (next == std::string_view::npos) {
      fields.push_back(line.substr(pos));
      break;
    }
    fields.push_back(line.substr(pos, next - pos));
    pos = next + 1u;
  }
  return fields;
}

std::vector<ManifestRow> parseManifest(const std::filesystem::path &manifestPath) {
  std::ifstream ifs(manifestPath);
  if (!ifs) {
    std::cerr << "runner: fatal: cannot open manifest: " << manifestPath << "\n";
    std::exit(2);
  }
  std::vector<ManifestRow> rows;
  std::string line;
  size_t lineNo = 0;
  bool headerSeen = false;
  while (std::getline(ifs, line)) {
    ++lineNo;
    if (!line.empty() && line.back() == '\r') line.pop_back();
    if (line.empty() || line[0] == '#') continue;
    auto fs = splitTabs(line);
    if (!headerSeen) {
      headerSeen = true;
      if (fs.size() >= 2 && fs[0] == "name" && fs[1] == "kind") {
        if (fs.size() != 24u) {
          std::cerr << "runner: fatal: manifest header line " << lineNo
                    << " expected 24 columns, got " << fs.size() << "\n";
          std::exit(2);
        }
        continue;
      }
    }
    if (fs.size() != 24u) {
      std::cerr << "runner: fatal: manifest line " << lineNo << " expected 24 columns, got "
                << fs.size() << "\n";
      std::exit(2);
    }
    auto kOpt = parseKernelKind(fs[1]);
    auto inOpt = parseDType(fs[2]);
    auto outOpt = parseDType(fs[3]);
    auto lmOpt = parseLaunchMode(fs[7]);
    auto gxRuleOpt = parseGridAxisRule(fs[8]);
    auto gyRuleOpt = parseGridAxisRule(fs[9]);
    auto gzRuleOpt = parseGridAxisRule(fs[10]);
    if (!kOpt || !inOpt || !outOpt) {
      std::cerr << "runner: fatal: manifest line " << lineNo
                << " invalid kind/in_ty/out_ty (" << fs[1] << "/" << fs[2] << "/" << fs[3] << ")\n";
      std::exit(2);
    }
    if (!lmOpt || !gxRuleOpt || !gyRuleOpt || !gzRuleOpt) {
      std::cerr << "runner: fatal: manifest line " << lineNo
                << " invalid launchMode/gridRules (" << fs[7] << " | "
                << fs[8] << ";" << fs[9] << ";" << fs[10] << ")\n";
      std::exit(2);
    }
    ManifestRow r;
    r.name = std::string(fs[0]);
    r.kind = *kOpt;
    r.inTy = *inOpt;
    r.outTy = *outOpt;
    r.launchMode = *lmOpt;
    r.launchRules = {*gxRuleOpt, *gyRuleOpt, *gzRuleOpt};
    uint64_t mmaFlag = 0, warpFlag = 0;
    const bool ok =
        parseU64(fs[4], r.M) && parseU64(fs[5], r.N) && parseU64(fs[6], r.K) &&
        parseU64(fs[11], r.gridX) && parseU64(fs[12], r.gridY) && parseU64(fs[13], r.gridZ) &&
        parseU64(fs[14], r.blockX) && parseU64(fs[15], r.blockY) && parseU64(fs[16], r.blockZ) &&
        parseU64(fs[17], r.sharedBytes) && parseU64(fs[18], mmaFlag) && parseU64(fs[19], warpFlag) &&
        parseU64(fs[20], r.tileM) && parseU64(fs[21], r.tileN) && parseU64(fs[22], r.tileK);
    const uint64_t kMaxI64 = static_cast<uint64_t>(std::numeric_limits<int64_t>::max());
    if (!ok || r.M > kMaxI64 || r.N > kMaxI64 || r.K > kMaxI64) {
      std::cerr << "runner: fatal: manifest line " << lineNo << " invalid integer column\n";
      std::exit(2);
    }
    r.usesMma = (mmaFlag != 0);
    r.usesWarp = (warpFlag != 0);
    r.metalFile = std::string(fs[23]);
    rows.push_back(std::move(r));
  }
  return rows;
}

std::filesystem::path resolveMetalPath(const std::filesystem::path &manifestDir,
                                       const std::string &metalFile) {
  std::filesystem::path p(metalFile);
  if (p.is_absolute()) return p;
  std::filesystem::path rel = manifestDir / p;
  if (std::filesystem::exists(rel)) return rel;
  return p;
}

// ---------------------------------------------------------------------------
// 5. RHS Coordinate Indexing & Deterministic Input Generators (seed=42 + Edge Cases)
// ---------------------------------------------------------------------------

enum class RhsLayout : uint8_t {
  RowMajorKN, // B[K, N]: elem(k, n) = k * N + n
  TransNK,    // B[N, K]: elem(k, n) = n * K + k
  BlockedN64, // W_blk[ceil(N/64), K, 64]: elem(k, n) = (n/64)*(K*64) + k*64 + (n%64)
};

// Homogenized branchless coordinate transform across [K, N], [N, K], and
// N-blocked-64 [ceil(N/64), K, 64] RHS layouts:
//   elem(k, n) = ((n >> shiftN) * strideBlk) + (k * strideK) + ((n & maskN) * strideN)
struct RhsIndexing {
  uint64_t shiftN;
  uint64_t maskN;
  uint64_t strideBlk;
  uint64_t strideK;
  uint64_t strideN;

  constexpr uint64_t at(uint64_t k, uint64_t n) const {
    return ((n >> shiftN) * strideBlk) + (k * strideK) + ((n & maskN) * strideN);
  }
};

constexpr RhsIndexing makeRhsIndexing(RhsLayout layout, uint64_t N, uint64_t K) {
  constexpr uint64_t kAllBits = ~uint64_t{0};
  switch (layout) {
    case RhsLayout::RowMajorKN: return {0u, kAllBits, 0u, N, 1u};
    case RhsLayout::TransNK:    return {0u, kAllBits, 0u, 1u, K};
    case RhsLayout::BlockedN64: return {6u, 63u, K * 64u, 64u, 1u};
  }
}
static_assert(makeRhsIndexing(RhsLayout::RowMajorKN, 8u, 5u).at(3u, 6u) == 3u * 8u + 6u);
static_assert(makeRhsIndexing(RhsLayout::TransNK, 8u, 5u).at(3u, 6u) == 6u * 5u + 3u);
static_assert(makeRhsIndexing(RhsLayout::TransNK, 16u, 5u).at(3u, 8u + 6u) == (6u + 8u) * 5u + 3u);
static_assert(makeRhsIndexing(RhsLayout::BlockedN64, 262144u, 2816u).at(13u, 130u) ==
              2u * (2816u * 64u) + 13u * 64u + 2u);

// VocabFusedS1 / VocabFusedS1Masked select BlockedN64 iff N is a positive
// multiple of 64 (e.g. 262144), and RowMajorKN for odd tails (4099, 515).
constexpr RhsLayout vocabFusedRhsLayout(uint64_t N) {
  return (N >= 64u && (N % 64u) == 0u) ? RhsLayout::BlockedN64 : RhsLayout::RowMajorKN;
}
static_assert(vocabFusedRhsLayout(262144u) == RhsLayout::BlockedN64);
static_assert(vocabFusedRhsLayout(4099u) == RhsLayout::RowMajorKN);
static_assert(vocabFusedRhsLayout(515u) == RhsLayout::RowMajorKN);

void fillUniformRange(void *buf, DType dt, uint64_t count, float halfRange, std::mt19937 &rng) {
  constexpr float kInv2p31 = 1.0f / 2147483648.0f;
  const float scale = halfRange * kInv2p31;
  switch (dt) {
    case DType::F32: {
      auto *p = static_cast<float *>(buf);
      for (uint64_t i = 0; i < count; ++i) {
        p[i] = static_cast<float>(static_cast<int32_t>(rng())) * scale;
      }
      break;
    }
    case DType::F16: {
      auto *p = static_cast<uint16_t *>(buf);
      for (uint64_t i = 0; i < count; ++i) {
        p[i] = f32ToF16(static_cast<float>(static_cast<int32_t>(rng())) * scale);
      }
      break;
    }
    case DType::BF16: {
      auto *p = static_cast<uint16_t *>(buf);
      for (uint64_t i = 0; i < count; ++i) {
        p[i] = f32ToBf16(static_cast<float>(static_cast<int32_t>(rng())) * scale);
      }
      break;
    }
    case DType::I64: {
      auto *p = static_cast<int64_t *>(buf);
      for (uint64_t i = 0; i < count; ++i) {
        p[i] = static_cast<int64_t>(static_cast<int32_t>(rng()));
      }
      break;
    }
  }
}

// Wave 0 Gate 4 input pattern:
// A[r, 0..K/2-1] = +8.0h, A[r, K/2..K-1] = -8.0h, B[0..K-1, c] = +8.0h.
// At K = 2048: first 1024 products sum to +65536.0 (> FP16 max 65504 -> +Inf in
// simdgroup_half8x8), whereas FP32 widened accumulation cancels cleanly to 0.0h.
void populateF16OverflowInputs(void *bufA, void *bufB, uint64_t M, uint64_t N, uint64_t K) {
  const uint16_t pos8 = f32ToF16(8.0f);
  const uint16_t neg8 = f32ToF16(-8.0f);
  const uint64_t halfK = K / 2u;
  auto *a = static_cast<uint16_t *>(bufA);
  auto *b = static_cast<uint16_t *>(bufB);
  for (uint64_t r = 0; r < M; ++r) {
    for (uint64_t k = 0; k < K; ++k) {
      a[r * K + k] = (k < halfK) ? pos8 : neg8;
    }
  }
  for (uint64_t k = 0; k < K; ++k) {
    for (uint64_t c = 0; c < N; ++c) {
      b[k * N + c] = pos8;
    }
  }
}

void populateRowSumI64Input(void *bufX, uint64_t M, uint64_t N) {
  auto *p = static_cast<int64_t *>(bufX);
  for (uint64_t r = 0; r < M; ++r) {
    for (uint64_t c = 0; c < N; ++c) {
      p[r * N + c] = static_cast<int64_t>(c);
    }
  }
}

void populateRowSumBF16Input(void *bufX, uint64_t M, uint64_t N) {
  auto *p = static_cast<uint16_t *>(bufX);
  const uint16_t oneBf = f32ToBf16(1.0f);
  std::fill(p, p + M * N, oneBf);
}

void populateMatmulInputs(void *bufA, void *bufB, uint64_t M, uint64_t N, uint64_t K,
                          DType inTy, bool isExact, float gain = 1.0f) {
  std::mt19937 rng(42u);
  const float invSqrtK = gain / std::sqrt(static_cast<float>(std::max<uint64_t>(1u, K)));
  fillUniformRange(bufA, inTy, M * K, gain, rng);
  fillUniformRange(bufB, inTy, K * N, invSqrtK, rng);

  // Inject negative values and -0.0f edge cases on boundary coordinates.
  if (M > 0 && N > 0 && K > 0) {
    writeElemF32(bufA, inTy, 0, -0.0f);
    writeElemF32(bufB, inTy, 0, -1.0f * invSqrtK);
    if (K > 1) {
      writeElemF32(bufA, inTy, (M - 1) * K + (K - 1), -0.75f);
      writeElemF32(bufB, inTy, (K - 1) * N + (N - 1), -0.5f * invSqrtK);
    }
  }

  // For dense_exact, plant a strict left-to-right non-associativity probe in
  // (row 0, col 0): ((2^17 + 2^-8) - 2^17) == 0.0f in sequential FP32, whereas
  // reassociated ((2^17 - 2^17) + 2^-8) == 2^-8 (0.00390625f >> 1e-6).
  if (isExact && inTy == DType::F32 && M > 0 && N > 0 && K >= 4) {
    writeElemF32(bufA, inTy, 0 * K + 0, 1.0f);
    writeElemF32(bufB, inTy, 0 * N + 0, 131072.0f);
    writeElemF32(bufA, inTy, 0 * K + 1, 1.0f);
    writeElemF32(bufB, inTy, 1 * N + 0, 0.00390625f);
    writeElemF32(bufA, inTy, 0 * K + 2, 1.0f);
    writeElemF32(bufB, inTy, 2 * N + 0, -131072.0f);
    writeElemF32(bufA, inTy, 0 * K + 3, -0.0f);
    writeElemF32(bufB, inTy, 3 * N + 0, 1.0f);
    if (M >= 2 && N >= 2) {
      writeElemF32(bufA, inTy, (M - 1) * K + 0, -0.0f);
      writeElemF32(bufB, inTy, 0 * N + (N - 1), 1.0f);
    }
  }
}

void populateGeGluInput(void *bufH, uint64_t M, uint64_t N, DType inTy) {
  std::mt19937 rng(42u);
  const uint64_t twoN = 2u * N;
  fillUniformRange(bufH, inTy, M * twoN, 3.0f, rng);
  if (M > 0 && N > 0) {
    writeElemF32(bufH, inTy, 0, -0.0f);
    writeElemF32(bufH, inTy, N, -1.5f);
    if (N >= 2) {
      writeElemF32(bufH, inTy, 1, -4.0f);
      writeElemF32(bufH, inTy, N + 1, 2.5f);
    }
    writeElemF32(bufH, inTy, (M - 1) * twoN + (N - 1), -2.25f);
    writeElemF32(bufH, inTy, (M - 1) * twoN + (twoN - 1), -0.0f);
  }
}

void populateLogitInput(void *bufX, uint64_t M, uint64_t N, DType inTy) {
  std::mt19937 rng(42u);
  fillUniformRange(bufX, inTy, M * N, 6.0f, rng);
  if (M == 0 || N == 0) return;

  // Row 0: -0.0f, +0.0f, and wide dynamic range testing max-shift stability.
  writeElemF32(bufX, inTy, 0, -0.0f);
  if (N >= 2) writeElemF32(bufX, inTy, 1, 0.0f);
  if (N >= 3) writeElemF32(bufX, inTy, 2, -20.0f);
  if (N >= 4) writeElemF32(bufX, inTy, N - 1, 20.0f);

  // Row 1 (if present): +95 shift so naive unshifted exp(x) overflows FP32 (> 88.7).
  if (M >= 2) {
    const float shift = (inTy == DType::F16) ? 14.0f : 95.0f;
    for (uint64_t c = 0; c < N; ++c) {
      const float v = readElemF32(bufX, inTy, 1u * N + c);
      writeElemF32(bufX, inTy, 1u * N + c, v + shift);
    }
  }

  // Last row (if M >= 3): strictly negative values catching bad `m = 0.0f` init.
  if (M >= 3) {
    const uint64_t r = M - 1;
    for (uint64_t c = 0; c < N; ++c) {
      const float v = readElemF32(bufX, inTy, r * N + c);
      writeElemF32(bufX, inTy, r * N + c, v - 25.0f);
    }
    writeElemF32(bufX, inTy, r * N + (N - 1), -0.0f);
  }
}

void populateRowSumInput(void *bufX, uint64_t M, uint64_t N, DType inTy, bool isStrict) {
  std::mt19937 rng(42u);
  fillUniformRange(bufX, inTy, M * N, 1.0f, rng);
  if (M == 0 || N == 0) return;

  // Bias slightly away from zero so row sums stay well-conditioned for relL2
  // on small M while retaining ~47.5% negative elements.
  for (uint64_t i = 0; i < M * N; ++i) {
    const float v = readElemF32(bufX, inTy, i);
    writeElemF32(bufX, inTy, i, v + 0.05f);
  }

  writeElemF32(bufX, inTy, 0, -0.0f);
  if (N >= 2) {
    writeElemF32(bufX, inTy, (M - 1u) * N + (N - 1u), -0.75f);
  }

  // For row_sum_strict, plant a strict left-to-right non-associativity probe
  // in row 0: v = 3 * 2^-9 < 0.5 * ULP(2^17) while 2*v > 0.5 * ULP(2^17), so
  // sequential FP32 produces 0.0f across cols 0..4 whereas ascending/descending
  // warp butterflies, 2/4-way ILP unrolls, or FP64 promotion drift by >= 0.0117f.
  if (isStrict && inTy == DType::F32) {
    if (N >= 5) {
      constexpr float kBig = 131072.0f;      // 2^17
      constexpr float kSmall = 0.005859375f; // 3 * 2^-9
      writeElemF32(bufX, inTy, 0, kBig);
      writeElemF32(bufX, inTy, 1, kSmall);
      writeElemF32(bufX, inTy, 2, kSmall);
      writeElemF32(bufX, inTy, 3, kSmall);
      writeElemF32(bufX, inTy, 4, -kBig);
    } else if (N >= 3) {
      writeElemF32(bufX, inTy, 0, 131072.0f);
      writeElemF32(bufX, inTy, 1, 0.00390625f);
      writeElemF32(bufX, inTy, 2, -131072.0f);
    }
  }
}

void populatePackBlk64Input(void *bufSrc, uint64_t nRows, uint64_t kCols, DType inTy) {
  std::mt19937 rng(42u);
  fillUniformRange(bufSrc, inTy, nRows * kCols, 1.0f, rng);
  if (nRows > 0 && kCols > 0) {
    writeElemF32(bufSrc, inTy, 0u, -0.0f);
    writeElemF32(bufSrc, inTy, (nRows - 1u) * kCols + (kCols - 1u), -0.75f);
    if (nRows > 64u) {
      writeElemF32(bufSrc, inTy, 63u * kCols, 0.5f);
      writeElemF32(bufSrc, inTy, 64u * kCols + std::min<uint64_t>(1u, kCols - 1u), -0.25f);
    }
  }
}

void populateBlockedN64Inputs(void *bufA, void *bufWBlk, uint64_t M, uint64_t N, uint64_t K,
                              DType inTy, float gain = 1.0f) {
  std::mt19937 rng(42u);
  const float invSqrtK = gain / std::sqrt(static_cast<float>(std::max<uint64_t>(1u, K)));
  fillUniformRange(bufA, inTy, M * K, gain, rng);

  const uint64_t elemB = dtypeInfo(inTy).elemBytes;
  auto *wBytes = static_cast<uint8_t *>(bufWBlk);
  constexpr float kInv2p31 = 1.0f / 2147483648.0f;
  const float scale = invSqrtK * kInv2p31;

  for (uint64_t nb = 0; nb < N; nb += 64u) {
    const uint64_t blkElemsOff = (nb / 64u) * (K * 64u);
    if (nb + 64u <= N) {
      fillUniformRange(wBytes + blkElemsOff * elemB, inTy, K * 64u, invSqrtK, rng);
    } else {
      const uint64_t validN = N - nb;
      for (uint64_t k = 0; k < K; ++k) {
        const uint64_t rowOff = blkElemsOff + k * 64u;
        for (uint64_t dn = 0; dn < validN; ++dn) {
          const float v = static_cast<float>(static_cast<int32_t>(rng())) * scale;
          writeElemF32(bufWBlk, inTy, rowOff + dn, v);
        }
        for (uint64_t dn = validN; dn < 64u; ++dn) {
          writeElemF32(bufWBlk, inTy, rowOff + dn, 0.0f);
        }
      }
    }
  }

  if (M > 0 && N > 0 && K > 0) {
    const RhsIndexing wIdx = makeRhsIndexing(RhsLayout::BlockedN64, N, K);
    writeElemF32(bufA, inTy, 0u, -0.0f);
    writeElemF32(bufWBlk, inTy, wIdx.at(0u, 0u), -1.0f * invSqrtK);
    if (K > 1u) {
      writeElemF32(bufA, inTy, (M - 1u) * K + (K - 1u), -0.75f);
      writeElemF32(bufWBlk, inTy, wIdx.at(K - 1u, N - 1u), -0.5f * invSqrtK);
    }
  }
}

void populateVocabFusedInputs(const ManifestRow &row, void *bufA, void *bufB,
                              void *bufMaskOrNull) {
  const RhsLayout layout = vocabFusedRhsLayout(row.N);
  if (layout == RhsLayout::BlockedN64) {
    populateBlockedN64Inputs(bufA, bufB, row.M, row.N, row.K, row.inTy, 1.0f);
  } else {
    populateMatmulInputs(bufA, bufB, row.M, row.N, row.K, row.inTy, false, 1.0f);
  }

  if (row.kind == KernelKind::VocabFusedS1Masked && bufMaskOrNull != nullptr) {
    auto *mask = static_cast<int32_t *>(bufMaskOrNull);
    std::fill(mask, mask + row.N, 1);
    // Mask out [128..191] (tile 2) and [256..383] (tiles 4..5) so at least one
    // full chunk is 100% masked under both balanced and tiles_per_chunk splits,
    // while leaving cols 5 (chunk 0), 205 (later chunk), and tail [512..514] active.
    for (uint64_t c = 128u; c < std::min<uint64_t>(192u, row.N); ++c) mask[c] = 0;
    for (uint64_t c = 256u; c < std::min<uint64_t>(384u, row.N); ++c) mask[c] = 0;

    // Plant exact bit-identical maximum logits at cols 5 and 205 (different chunks)
    // on row 0 using exact powers of two so FP32 and FP64 produce identical values
    // and deterministic smallest-index tie-break must pick argmax == 5.
    if (row.M >= 1u && row.N > 205u && row.K >= 1u) {
      const RhsIndexing bIdx = makeRhsIndexing(layout, row.N, row.K);
      for (uint64_t k = 0; k < row.K; ++k) {
        writeElemF32(bufA, row.inTy, k, 0.5f);
        writeElemF32(bufB, row.inTy, bIdx.at(k, 5u), 0.5f);
        writeElemF32(bufB, row.inTy, bIdx.at(k, 205u), 0.5f);
      }
      mask[5] = 1;
      mask[205] = 1;
    }
  }
}

void populateVocabFusedS2Inputs(uint64_t M, uint64_t numChunks,
                                float *partMax, float *partSum,
                                float *partW, int32_t *partArgmax) {
  std::mt19937 rng(42u);
  constexpr float kInv2p32 = 1.0f / 4294967296.0f;
  const float negInf = -std::numeric_limits<float>::infinity();

  for (uint64_t r = 0; r < M; ++r) {
    const uint64_t base = r * numChunks;
    for (uint64_t c = 0; c < numChunks; ++c) {
      const uint64_t pos = base + c;
      if (numChunks >= 2u && ((r + c) % 7u == 0u)) {
        partMax[pos] = negInf;
        partSum[pos] = 0.0f;
        partW[pos] = 0.0f;
        partArgmax[pos] = -1;
      } else {
        const float u1 = static_cast<float>(rng()) * kInv2p32;
        const float u2 = static_cast<float>(rng()) * kInv2p32;
        const float u3 = static_cast<float>(rng()) * kInv2p32;
        partMax[pos] = -5.0f + 10.0f * u1;
        partSum[pos] = 1.0f + 19.0f * u2;
        partW[pos] = 0.5f + 14.5f * u3;
        partArgmax[pos] = static_cast<int32_t>(c * 4096u + (rng() % 4096u));
      }
    }
  }

  // Row 0: empty tiles + exact cross-chunk tie with smaller index in LATER chunk (must pick 1042).
  if (M >= 1u && numChunks >= 4u) {
    const uint64_t base = 0u;
    for (uint64_t c = 0; c < numChunks; ++c) {
      if (partSum[base + c] > 0.0f && partMax[base + c] > 5.0f) {
        partMax[base + c] = 4.0f;
      }
    }
    partMax[base + 0] = negInf; partSum[base + 0] = 0.0f; partW[base + 0] = 0.0f; partArgmax[base + 0] = -1;
    partMax[base + 1] = 12.5f;  partSum[base + 1] = 2.5f; partW[base + 1] = 1.25f; partArgmax[base + 1] = 9001;
    partMax[base + 2] = negInf; partSum[base + 2] = 0.0f; partW[base + 2] = 0.0f; partArgmax[base + 2] = -1;
    partMax[base + 3] = 12.5f;  partSum[base + 3] = 3.0f; partW[base + 3] = 2.0f; partArgmax[base + 3] = 1042;
  }

  // Row 1: empty tile + exact cross-chunk tie with smaller index in EARLIER chunk (must pick 5).
  if (M >= 2u && numChunks >= 4u) {
    const uint64_t base = 1u * numChunks;
    for (uint64_t c = 0; c < numChunks; ++c) {
      if (partSum[base + c] > 0.0f && partMax[base + c] > 5.0f) {
        partMax[base + c] = 4.0f;
      }
    }
    partMax[base + 0] = 14.0f;  partSum[base + 0] = 1.5f; partW[base + 0] = 0.5f; partArgmax[base + 0] = 5;
    partMax[base + 1] = negInf; partSum[base + 1] = 0.0f; partW[base + 1] = 0.0f; partArgmax[base + 1] = -1;
    partMax[base + 2] = 14.0f;  partSum[base + 2] = 2.0f; partW[base + 2] = 0.75f; partArgmax[base + 2] = 205;
  }

  // Row 2: all-masked row (every chunk d=0) -> must output (-inf, 0.0, -inf, -1).
  if (M >= 3u) {
    const uint64_t base = 2u * numChunks;
    for (uint64_t c = 0; c < numChunks; ++c) {
      partMax[base + c] = negInf;
      partSum[base + c] = 0.0f;
      partW[base + c] = 0.0f;
      partArgmax[base + c] = -1;
    }
  }

  // Row 3: extreme large logits (+1000 shift) testing overflow-safe rescaling.
  if (M >= 4u) {
    const uint64_t base = 3u * numChunks;
    for (uint64_t c = 0; c < numChunks; ++c) {
      if (numChunks >= 2u && c == 1u) {
        partMax[base + c] = negInf;
        partSum[base + c] = 0.0f;
        partW[base + c] = 0.0f;
        partArgmax[base + c] = -1;
      } else {
        partMax[base + c] = 1000.0f + static_cast<float>(c % 5u) - 2.0f;
        partSum[base + c] = 2.0f + 0.25f * static_cast<float>(c % 4u);
        partW[base + c] = 0.5f + 0.125f * static_cast<float>(c % 3u);
        partArgmax[base + c] = static_cast<int32_t>(c * 100u + 7u);
      }
    }
  }

  // Row 4: strictly negative logits (-500 range) catching bad 0.0f max init.
  if (M >= 5u) {
    const uint64_t base = 4u * numChunks;
    for (uint64_t c = 0; c < numChunks; ++c) {
      partMax[base + c] = -505.0f + static_cast<float>(c % 9u);
      partSum[base + c] = 1.5f;
      partW[base + c] = 0.25f;
      partArgmax[base + c] = static_cast<int32_t>(c * 100u + 3u);
    }
  }

  // Last row: only the final chunk is active (all prior chunks d=0).
  if (M >= 6u && numChunks >= 2u) {
    const uint64_t base = (M - 1u) * numChunks;
    for (uint64_t c = 0; c + 1u < numChunks; ++c) {
      partMax[base + c] = negInf;
      partSum[base + c] = 0.0f;
      partW[base + c] = 0.0f;
      partArgmax[base + c] = -1;
    }
    partMax[base + numChunks - 1u] = 3.25f;
    partSum[base + numChunks - 1u] = 4.0f;
    partW[base + numChunks - 1u] = 1.5f;
    partArgmax[base + numChunks - 1u] = static_cast<int32_t>(kScSparseVocab - 1u);
  }
}

void populateScSparseInputs(void *bufIdx, void *bufProb, void *bufEmb,
                            uint64_t M, uint64_t N, uint64_t K, DType inTy) {
  std::mt19937 rng(42u);
  fillUniformRange(bufEmb, inTy, kScSparseVocab * N, 1.0f, rng);
  if (N > 0) {
    writeElemF32(bufEmb, inTy, 0u, -0.0f);
    writeElemF32(bufEmb, inTy, (kScSparseVocab - 1u) * N + (N - 1u), -0.75f);
  }

  auto *idx = static_cast<int32_t *>(bufIdx);
  auto *prob = static_cast<float *>(bufProb);
  constexpr float kInv2p32 = 1.0f / 4294967296.0f;

  for (uint64_t r = 0; r < M; ++r) {
    const uint64_t base = r * K;
    float sumP = 0.0f;
    for (uint64_t k = 0; k < K; ++k) {
      idx[base + k] = static_cast<int32_t>(rng() % kScSparseVocab);
      const float jitter = 0.8f + 0.4f * (static_cast<float>(rng()) * kInv2p32);
      const float w = std::exp(-0.12f * static_cast<float>(k)) * jitter;
      prob[base + k] = w;
      sumP += w;
    }
    const float invSum = (sumP > 0.0f) ? (1.0f / sumP) : 1.0f;
    for (uint64_t k = 0; k < K; ++k) {
      prob[base + k] *= invSum;
    }
  }

  // Exercise boundary vocab IDs, zero probability weight, and duplicate indices.
  if (M >= 1u && K >= 5u) {
    idx[0] = 0;
    idx[1] = 1;
    idx[2] = 63;
    idx[3] = 64;
    idx[4] = static_cast<int32_t>(kScSparseVocab - 1u);
    prob[K - 1u] = 0.0f;
  }
  if (M >= 2u && K >= 3u) {
    idx[K + 1u] = idx[K + 0u];
    prob[(M - 1u) * K] = -0.0f;
  }
}

// ---------------------------------------------------------------------------
// 6. Independent CPU FP64 / Sequential-FP32 Oracles
// ---------------------------------------------------------------------------

struct OracleMetrics {
  double maxAbsErr = 0.0;
  double relL2Err = 0.0;
  uint64_t nanInfCount = 0;
  uint64_t poisonCount = 0;
  uint64_t verifiedElems = 0;
  bool passed = false;
  std::string note;
};

constexpr double kGeluCoeffStd = 0.044715;
constexpr double kGeluCoeffBad = static_cast<double>(0.044716f);

inline double geluTanhF64(double x, double coeff = kGeluCoeffStd) {
  constexpr double kSqrt2OverPi = 0.79788456080286535587989211986876;
  const double u = kSqrt2OverPi * (x + coeff * x * x * x);
  return 0.5 * x * (1.0 + std::tanh(u));
}

enum class DenseOracleMode : uint8_t {
  Fp64Ref,
  ExactF32Seq,
  Bf16ViaF16,
  Fp16AccRef,
};

// Shared output thresholds for FP32-accumulated contractions with post-reduction
// narrow casts (F16 / BF16); F32 retains each kernel's strict threshold.
constexpr double contractionElemTol(DType outTy, double f32ElemTol) {
  switch (outTy) {
    case DType::F32:  return f32ElemTol;
    case DType::F16:  return 2e-2;
    case DType::BF16: return 6e-2;
    case DType::I64:  return 0.0;
  }
}

constexpr double contractionRelTol(DType outTy, double f32RelTol) {
  switch (outTy) {
    case DType::F32:  return f32RelTol;
    case DType::F16:  return 2e-3;
    case DType::BF16: return 8e-3;
    case DType::I64:  return 0.0;
  }
}

#pragma clang fp contract(off)
float dotExactF32Seq(const void *bufA, const void *bufB, DType inTy,
                     uint64_t r, uint64_t c, uint64_t K, RhsIndexing bIdx) {
  float acc = 0.0f;
  const uint64_t aBase = r * K;
  for (uint64_t k = 0; k < K; ++k) {
    const float a = readElemF32(bufA, inTy, aBase + k);
    const float b = readElemF32(bufB, inTy, bIdx.at(k, c));
    const float prod = a * b;
    acc = acc + prod;
  }
  return acc;
}

float rowSumExactF32Seq(const void *bufX, DType inTy, uint64_t r, uint64_t N) {
#pragma clang fp contract(off)
#pragma clang fp reassociate(off)
  float acc = 0.0f;
  const uint64_t base = r * N;
  for (uint64_t c = 0; c < N; ++c) {
    acc = acc + readElemF32(bufX, inTy, base + c);
  }
  return acc;
}

std::vector<std::pair<uint64_t, uint64_t>> buildSampleCoords(
    uint64_t M, uint64_t N, uint64_t tileM, uint64_t tileN) {
  const uint64_t total = M * N;
  const uint64_t bm = tileM > 0 ? tileM : 32u;
  const uint64_t bn = tileN > 0 ? tileN : 64u;
  const uint64_t target = std::min<uint64_t>(total, 1536u);

  std::set<std::pair<uint64_t, uint64_t>> seen;
  std::vector<std::pair<uint64_t, uint64_t>> coords;
  coords.reserve(static_cast<size_t>(target));

  auto add = [&](uint64_t r, uint64_t c) {
    if (r < M && c < N && seen.emplace(r, c).second) {
      coords.emplace_back(r, c);
    }
  };

  auto collectBound = [](uint64_t dim, uint64_t tile) {
    std::vector<uint64_t> xs;
    auto push = [&](uint64_t v) { if (v < dim) xs.push_back(v); };
    push(0); push(1); push(7); push(8); push(15); push(16);
    if (tile > 0) {
      if (tile >= 1) push(tile - 1);
      push(tile);
      push(tile + 1);
      if (2 * tile >= 1) push(2 * tile - 1);
      push(2 * tile);
    }
    push(dim / 2);
    if (dim >= 2) push(dim - 2);
    if (dim >= 1) push(dim - 1);
    std::sort(xs.begin(), xs.end());
    xs.erase(std::unique(xs.begin(), xs.end()), xs.end());
    return xs;
  };

  const auto bRows = collectBound(M, bm);
  const auto bCols = collectBound(N, bn);
  for (uint64_t r : bRows) {
    for (uint64_t c : bCols) {
      add(r, c);
    }
  }

  // Cover every row when M <= 512 so no missing row can escape sampling.
  if (M <= 512u && N > 0) {
    for (uint64_t r = 0; r < M; ++r) {
      add(r, (r * 9973u + 17u) % N);
    }
  }

  std::mt19937_64 rng(1337u);
  while (coords.size() < target) {
    add(rng() % M, rng() % N);
  }
  return coords;
}

OracleMetrics verifyDenseMatmul(const ManifestRow &row, const void *bufA, const void *bufB,
                                const void *bufC, DenseOracleMode mode, RhsLayout rhsLayout) {
  OracleMetrics m;
  const uint64_t totalOut = row.M * row.N;
  const OutputScan scan = scanOutputBuffer(bufC, row.outTy, totalOut);
  m.nanInfCount = scan.nanInfCount;
  m.poisonCount = scan.poisonCount;

  const __uint128_t work = static_cast<__uint128_t>(row.M) * row.N * row.K;
  const bool fullCheck = (work <= 64000000ULL);
  const RhsIndexing bIdx = makeRhsIndexing(rhsLayout, row.N, row.K);
  const bool isExact = (mode == DenseOracleMode::ExactF32Seq);
  const bool isBf16ViaF16 = (mode == DenseOracleMode::Bf16ViaF16);
  const bool isFp16Acc = (mode == DenseOracleMode::Fp16AccRef);

  double sumSqDiff = 0.0;
  double sumSqRef = 0.0;
  double exactMaxAbs = 0.0;
  double exactSumSqDiff = 0.0;
  double exactSumSqRef = 0.0;
  uint64_t elemViolations = 0;

  auto checkElem = [&](uint64_t r, uint64_t c) {
    const float gotF32 = readElemF32(bufC, row.outTy, r * row.N + c);
    const double got = static_cast<double>(gotF32);
    double ref = 0.0;
    double refExact = 0.0;
    double sumAbs = 0.0;
    switch (mode) {
      case DenseOracleMode::ExactF32Seq:
        ref = static_cast<double>(dotExactF32Seq(bufA, bufB, row.inTy, r, c, row.K, bIdx));
        break;
      case DenseOracleMode::Fp64Ref: {
        const uint64_t aBase = r * row.K;
        for (uint64_t k = 0; k < row.K; ++k) {
          const double a = static_cast<double>(readElemF32(bufA, row.inTy, aBase + k));
          const double b = static_cast<double>(readElemF32(bufB, row.inTy, bIdx.at(k, c)));
          const double p = a * b;
          ref += p;
          sumAbs += std::abs(p);
        }
        break;
      }
      case DenseOracleMode::Bf16ViaF16: {
        const uint64_t aBase = r * row.K;
        for (uint64_t k = 0; k < row.K; ++k) {
          const float aF32 = readElemF32(bufA, row.inTy, aBase + k);
          const float bF32 = readElemF32(bufB, row.inTy, bIdx.at(k, c));
          const double aH = static_cast<double>(f16ToF32(f32ToF16(aF32)));
          const double bH = static_cast<double>(f16ToF32(f32ToF16(bF32)));
          const double p = aH * bH;
          ref += p;
          sumAbs += std::abs(p);
          refExact += static_cast<double>(aF32) * static_cast<double>(bF32);
        }
        break;
      }
      case DenseOracleMode::Fp16AccRef: {
        const uint64_t aBase = r * row.K;
        __fp16 accH = static_cast<__fp16>(0.0f);
        for (uint64_t kb = 0; kb < row.K; kb += 8u) {
          const uint64_t kEnd = std::min<uint64_t>(kb + 8u, row.K);
          float blkSum = 0.0f;
          for (uint64_t k = kb; k < kEnd; ++k) {
            const double a = static_cast<double>(readElemF32(bufA, row.inTy, aBase + k));
            const double b = static_cast<double>(readElemF32(bufB, row.inTy, bIdx.at(k, c)));
            const double p = a * b;
            blkSum += static_cast<float>(p);
            refExact += p;
            sumAbs += std::abs(p);
          }
          accH = static_cast<__fp16>(static_cast<float>(accH) + blkSum);
        }
        ref = static_cast<double>(static_cast<float>(accH));
        break;
      }
    }
    const double err = std::isnan(got) ? std::numeric_limits<double>::infinity() : std::abs(got - ref);
    if (err > m.maxAbsErr) m.maxAbsErr = err;
    if (std::isfinite(err)) sumSqDiff += err * err;
    sumSqRef += ref * ref;
    ++m.verifiedElems;

    if (isBf16ViaF16 || isFp16Acc) {
      const double exactErr = std::isnan(got)
          ? std::numeric_limits<double>::infinity()
          : std::abs(got - refExact);
      if (exactErr > exactMaxAbs) exactMaxAbs = exactErr;
      if (std::isfinite(exactErr)) exactSumSqDiff += exactErr * exactErr;
      exactSumSqRef += refExact * refExact;
    }

    const double elemTol = isFp16Acc
        ? (5e-2 + 4e-3 * sumAbs)
        : contractionElemTol(
              row.outTy,
              isExact
                  ? 1e-6
                  : (isBf16ViaF16
                         ? 1e-3
                         : ((row.inTy == DType::F32) ? (1e-4 + 2e-5 * sumAbs)
                                                     : (2e-4 + 5e-5 * sumAbs))));
    if (!std::isfinite(err) || err > elemTol) ++elemViolations;
  };

  if (fullCheck) {
    for (uint64_t r = 0; r < row.M; ++r) {
      for (uint64_t c = 0; c < row.N; ++c) {
        checkElem(r, c);
      }
    }
  } else {
    const auto coords = buildSampleCoords(row.M, row.N, row.tileM, row.tileN);
    for (const auto &[r, c] : coords) {
      checkElem(r, c);
    }
  }

  m.relL2Err = std::sqrt(sumSqDiff) / std::max(std::sqrt(sumSqRef), 1e-12);
  if (m.poisonCount > 0) {
    m.maxAbsErr = std::max(m.maxAbsErr, static_cast<double>(std::abs(kPoisonVal)));
    m.note = "unwritten=" + std::to_string(m.poisonCount);
  }
  const double relTol = isFp16Acc ? 5e-2 : contractionRelTol(row.outTy, isExact ? 1e-6 : 1e-3);

  m.passed = (m.nanInfCount == 0 && m.poisonCount == 0 && elemViolations == 0 && m.relL2Err <= relTol);
  if (!m.passed && m.note.empty()) {
    if (m.nanInfCount > 0) m.note = "nan_inf=" + std::to_string(m.nanInfCount);
    else if (elemViolations > 0) m.note = "violations=" + std::to_string(elemViolations);
    else m.note = "rel_l2_exceeded";
  }
  if (isBf16ViaF16 || isFp16Acc) {
    const double exactRelL2 =
        std::sqrt(exactSumSqDiff) / std::max(std::sqrt(exactSumSqRef), 1e-12);
    const char *tag = isBf16ViaF16 ? "vs_exact_bf16_maxAbs=" : "vs_fp64_maxAbs=";
    std::ostringstream os;
    if (!m.note.empty()) os << m.note << ";";
    os << tag << std::scientific << std::setprecision(2) << exactMaxAbs
       << ",relL2=" << std::scientific << std::setprecision(2) << exactRelL2;
    m.note = os.str();
  }
  return m;
}

OracleMetrics verifyF16AccOverflow(const ManifestRow &row, const void *bufC, bool expectWidened) {
  OracleMetrics m;
  const uint64_t totalOut = row.M * row.N;
  const auto *out = static_cast<const uint16_t *>(bufC);
  uint64_t violations = 0;
  uint16_t sampleBits = 0;

  for (uint64_t i = 0; i < totalOut; ++i) {
    const uint16_t bits = out[i];
    if (i == 0u) sampleBits = bits;
    if (bits == kPoisonBitsF16) ++m.poisonCount;
    const float got = f16ToF32(bits);
    ++m.verifiedElems;

    if (!expectWidened) {
      // True simdgroup_half8x8 hardware accumulation overflows 65536 > 65504 -> +Inf (0x7C00).
      if (bits != 0x7C00u) {
        ++violations;
        if (std::isnan(got) || bits == 0xFC00u) ++m.nanInfCount;
        m.maxAbsErr = std::numeric_limits<double>::infinity();
      }
    } else {
      // Explicit widened simdgroup_float8x8 accumulates 65536.0f - 65536.0f = 0.0f -> 0.0h.
      if (!std::isfinite(got)) {
        ++m.nanInfCount;
        ++violations;
        m.maxAbsErr = std::numeric_limits<double>::infinity();
      } else if (got != 0.0f) {
        ++violations;
        m.maxAbsErr = std::max(m.maxAbsErr, std::abs(static_cast<double>(got)));
      }
    }
  }

  m.relL2Err = (violations == 0u) ? 0.0 : m.maxAbsErr;
  m.passed = (m.poisonCount == 0u && m.nanInfCount == 0u && violations == 0u);
  std::ostringstream os;
  if (m.passed) {
    os << (expectWidened ? "f32_widened_acc=0.0h" : "f16_hw_acc=+Inf(0x7c00)");
  } else {
    os << (expectWidened ? "expected_0.0h_got=0x" : "expected_+Inf_got=0x")
       << std::hex << sampleBits;
  }
  m.note = os.str();
  return m;
}

OracleMetrics verifyGeGlu(const ManifestRow &row, const void *bufH, const void *bufO) {
  OracleMetrics m;
  const uint64_t totalOut = row.M * row.N;
  const uint64_t twoN = 2u * row.N;
  const OutputScan scan = scanOutputBuffer(bufO, row.outTy, totalOut);
  m.nanInfCount = scan.nanInfCount;
  m.poisonCount = scan.poisonCount;

  const bool fullCheck = (totalOut <= 64000000ULL);
  double sumSqDiff = 0.0, sumSqRef = 0.0;
  uint64_t elemViolations = 0;

  auto checkElem = [&](uint64_t r, uint64_t c) {
    const double gate = static_cast<double>(readElemF32(bufH, row.inTy, r * twoN + c));
    const double up   = static_cast<double>(readElemF32(bufH, row.inTy, r * twoN + row.N + c));
    const double ref  = geluTanhF64(gate) * up;
    const double got  = static_cast<double>(readElemF32(bufO, row.outTy, r * row.N + c));
    const double err  = std::isnan(got) ? std::numeric_limits<double>::infinity() : std::abs(got - ref);
    if (err > m.maxAbsErr) m.maxAbsErr = err;
    if (std::isfinite(err)) sumSqDiff += err * err;
    sumSqRef += ref * ref;
    ++m.verifiedElems;

    double elemTol = 2e-4 + 2e-4 * std::abs(ref);
    if (row.outTy == DType::F16)  elemTol = 2.0e-2 + 2.0e-2 * std::abs(ref);
    if (row.outTy == DType::BF16) elemTol = 3.0e-2 + 3.0e-2 * std::abs(ref);
    if (!std::isfinite(err) || err > elemTol) ++elemViolations;
  };

  if (fullCheck) {
    for (uint64_t r = 0; r < row.M; ++r) {
      for (uint64_t c = 0; c < row.N; ++c) checkElem(r, c);
    }
  } else {
    for (const auto &[r, c] : buildSampleCoords(row.M, row.N, row.tileM, row.tileN)) {
      checkElem(r, c);
    }
  }

  m.relL2Err = std::sqrt(sumSqDiff) / std::max(std::sqrt(sumSqRef), 1e-12);
  if (m.poisonCount > 0) {
    m.maxAbsErr = std::max(m.maxAbsErr, static_cast<double>(std::abs(kPoisonVal)));
    m.note = "unwritten=" + std::to_string(m.poisonCount);
  }
  const double relTol = (row.outTy == DType::F32) ? 1e-3 : 3e-2;
  m.passed = (m.nanInfCount == 0 && m.poisonCount == 0 && elemViolations == 0 && m.relL2Err <= relTol);
  if (!m.passed && m.note.empty()) m.note = "violations=" + std::to_string(elemViolations);
  return m;
}

OracleMetrics verifyGateUpGeGluFused(const ManifestRow &row, const void *bufA,
                                     const void *bufW, const void *bufO,
                                     RhsLayout rhsLayout, double geluCoeff) {
  OracleMetrics m;
  const uint64_t totalOut = row.M * row.N;
  const uint64_t twoN = 2u * row.N;
  const OutputScan scan = scanOutputBuffer(bufO, row.outTy, totalOut);
  m.nanInfCount = scan.nanInfCount;
  m.poisonCount = scan.poisonCount;

  const __uint128_t work = static_cast<__uint128_t>(row.M) * twoN * row.K;
  const bool fullCheck = (work <= 64000000ULL);
  const RhsIndexing wIdx = makeRhsIndexing(rhsLayout, twoN, row.K);
  double sumSqDiff = 0.0, sumSqRef = 0.0;
  uint64_t elemViolations = 0;

  auto checkElem = [&](uint64_t r, uint64_t c) {
    double gate = 0.0, up = 0.0;
    double sumAbsG = 0.0, sumAbsU = 0.0;
    const uint64_t aBase = r * row.K;
    for (uint64_t k = 0; k < row.K; ++k) {
      const double a  = static_cast<double>(readElemF32(bufA, row.inTy, aBase + k));
      const double wg = static_cast<double>(readElemF32(bufW, row.inTy, wIdx.at(k, c)));
      const double wu = static_cast<double>(readElemF32(bufW, row.inTy, wIdx.at(k, row.N + c)));
      const double pg = a * wg;
      const double pu = a * wu;
      gate += pg; up += pu;
      sumAbsG += std::abs(pg); sumAbsU += std::abs(pu);
    }
    const double gg = geluTanhF64(gate, geluCoeff);
    const double ref = gg * up;
    const double got = static_cast<double>(readElemF32(bufO, row.outTy, r * row.N + c));
    const double err = std::isnan(got) ? std::numeric_limits<double>::infinity() : std::abs(got - ref);
    if (err > m.maxAbsErr) m.maxAbsErr = err;
    if (std::isfinite(err)) sumSqDiff += err * err;
    sumSqRef += ref * ref;
    ++m.verifiedElems;

    const double derivScale = 1.2 * std::abs(up) * sumAbsG + std::abs(gg) * sumAbsU + 1.0;
    const double elemTol = contractionElemTol(row.outTy, 1e-3 + 5e-5 * derivScale);
    if (!std::isfinite(err) || err > elemTol) ++elemViolations;
  };

  if (fullCheck) {
    for (uint64_t r = 0; r < row.M; ++r) {
      for (uint64_t c = 0; c < row.N; ++c) checkElem(r, c);
    }
  } else {
    for (const auto &[r, c] : buildSampleCoords(row.M, row.N, row.tileM, row.tileN)) {
      checkElem(r, c);
    }
  }

  m.relL2Err = std::sqrt(sumSqDiff) / std::max(std::sqrt(sumSqRef), 1e-12);
  if (m.poisonCount > 0) {
    m.maxAbsErr = std::max(m.maxAbsErr, static_cast<double>(std::abs(kPoisonVal)));
    m.note = "unwritten=" + std::to_string(m.poisonCount);
  }
  const double relTol = contractionRelTol(row.outTy, 2e-3);
  m.passed = (m.nanInfCount == 0 && m.poisonCount == 0 && elemViolations == 0 && m.relL2Err <= relTol);
  if (!m.passed && m.note.empty()) {
    if (m.nanInfCount > 0) m.note = "nan_inf=" + std::to_string(m.nanInfCount);
    else if (elemViolations > 0) m.note = "violations=" + std::to_string(elemViolations);
    else m.note = "rel_l2_exceeded";
  }
  return m;
}

OracleMetrics verifySoftmax(const ManifestRow &row, const void *bufX, const void *bufO,
                            float invTemp = 1.0f, const void *bufRowMaxOrNull = nullptr) {
  OracleMetrics m;
  const uint64_t totalOut = row.M * row.N;
  const OutputScan scan = scanOutputBuffer(bufO, row.outTy, totalOut);
  m.nanInfCount = scan.nanInfCount;
  m.poisonCount = scan.poisonCount;
  if (bufRowMaxOrNull != nullptr) {
    const OutputScan maxScan = scanOutputBuffer(bufRowMaxOrNull, row.outTy, row.M);
    m.nanInfCount += maxScan.nanInfCount;
    m.poisonCount += maxScan.poisonCount;
  }

  double sumSqDiff = 0.0, sumSqRef = 0.0;
  uint64_t elemViolations = 0;
  uint64_t auxMaxViolations = 0;
  const double elemTol = (row.outTy == DType::F32) ? 1e-4 : (row.outTy == DType::F16 ? 5e-3 : 1e-2);
  const double scaleD = static_cast<double>(invTemp);

  // Verify 100% of rows (0..M-1) and 100% of columns so any missing-row launch
  // bug, dropped temperature scale, or dropped auxiliary rowMax store is caught.
  std::vector<double> rowExp(static_cast<size_t>(row.N));
  for (uint64_t r = 0; r < row.M; ++r) {
    const uint64_t base = r * row.N;
    double rowMax = -std::numeric_limits<double>::infinity();
    for (uint64_t c = 0; c < row.N; ++c) {
      const double x = static_cast<double>(readElemF32(bufX, row.inTy, base + c)) * scaleD;
      if (x > rowMax) rowMax = x;
    }
    if (bufRowMaxOrNull != nullptr) {
      const double gotMax = static_cast<double>(readElemF32(bufRowMaxOrNull, row.outTy, r));
      const double maxErr = std::isnan(gotMax)
          ? std::numeric_limits<double>::infinity()
          : std::abs(gotMax - rowMax);
      if (maxErr > m.maxAbsErr) m.maxAbsErr = maxErr;
      if (std::isfinite(maxErr)) sumSqDiff += maxErr * maxErr;
      sumSqRef += rowMax * rowMax;
      ++m.verifiedElems;
      if (!std::isfinite(maxErr) || maxErr > 1e-6) {
        ++auxMaxViolations;
        ++elemViolations;
      }
    }
    double denom = 0.0;
    for (uint64_t c = 0; c < row.N; ++c) {
      const double x = static_cast<double>(readElemF32(bufX, row.inTy, base + c)) * scaleD;
      const double ex = std::exp(x - rowMax);
      rowExp[static_cast<size_t>(c)] = ex;
      denom += ex;
    }
    const double invDenom = 1.0 / denom;
    for (uint64_t c = 0; c < row.N; ++c) {
      const double ref = rowExp[static_cast<size_t>(c)] * invDenom;
      const double got = static_cast<double>(readElemF32(bufO, row.outTy, base + c));
      const double err = std::isnan(got) ? std::numeric_limits<double>::infinity() : std::abs(got - ref);
      if (err > m.maxAbsErr) m.maxAbsErr = err;
      if (std::isfinite(err)) sumSqDiff += err * err;
      sumSqRef += ref * ref;
      ++m.verifiedElems;
      if (!std::isfinite(err) || err > elemTol) ++elemViolations;
    }
  }

  m.relL2Err = std::sqrt(sumSqDiff) / std::max(std::sqrt(sumSqRef), 1e-12);
  if (m.poisonCount > 0) {
    m.note = "unwritten=" + std::to_string(m.poisonCount);
  }
  const double relTol = (row.outTy == DType::F32) ? 1e-3 : 3e-2;
  m.passed = (m.nanInfCount == 0 && m.poisonCount == 0 && elemViolations == 0 && m.relL2Err <= relTol);
  if (!m.passed && m.note.empty()) {
    if (auxMaxViolations > 0) m.note = "aux_rowmax_violations=" + std::to_string(auxMaxViolations);
    else m.note = "violations=" + std::to_string(elemViolations);
  } else if (m.passed) {
    if (bufRowMaxOrNull != nullptr) m.note = "aux_rowmax_ok=" + std::to_string(row.M);
    else if (invTemp != 1.0f) m.note = "inv_temp=2.0";
  }
  return m;
}

OracleMetrics verifyVocabOnline(const ManifestRow &row, const void *bufX,
                                const void *bufLse, const void *bufEnt, const void *bufMax) {
  OracleMetrics m;
  const OutputScan sLse = scanOutputBuffer(bufLse, row.outTy, row.M);
  const OutputScan sEnt = scanOutputBuffer(bufEnt, row.outTy, row.M);
  const OutputScan sMax = scanOutputBuffer(bufMax, row.outTy, row.M);
  m.nanInfCount = sLse.nanInfCount + sEnt.nanInfCount + sMax.nanInfCount;
  m.poisonCount = sLse.poisonCount + sEnt.poisonCount + sMax.poisonCount;

  double sumSqDiff = 0.0, sumSqRef = 0.0;
  uint64_t elemViolations = 0;

  // Verify 100% of rows (0..M-1) across all 3 outputs (lse, entropy, max).
  for (uint64_t r = 0; r < row.M; ++r) {
    const uint64_t base = r * row.N;
    double rowMax = -std::numeric_limits<double>::infinity();
    for (uint64_t c = 0; c < row.N; ++c) {
      const double x = static_cast<double>(readElemF32(bufX, row.inTy, base + c));
      if (x > rowMax) rowMax = x;
    }
    double d = 0.0;
    double e = 0.0;
    for (uint64_t c = 0; c < row.N; ++c) {
      const double z = static_cast<double>(readElemF32(bufX, row.inTy, base + c)) - rowMax;
      const double w = std::exp(z);
      d += w;
      e += w * z;
    }
    const double logD = std::log(d);
    const double refs[3] = { rowMax + logD, logD - (e / d), rowMax };
    const double gots[3] = {
      static_cast<double>(readElemF32(bufLse, row.outTy, r)),
      static_cast<double>(readElemF32(bufEnt, row.outTy, r)),
      static_cast<double>(readElemF32(bufMax, row.outTy, r)),
    };
    for (int k = 0; k < 3; ++k) {
      const double err = std::isnan(gots[k])
          ? std::numeric_limits<double>::infinity()
          : std::abs(gots[k] - refs[k]);
      if (err > m.maxAbsErr) m.maxAbsErr = err;
      if (std::isfinite(err)) sumSqDiff += err * err;
      sumSqRef += refs[k] * refs[k];
      ++m.verifiedElems;
      const double tol = (row.outTy == DType::F32)
          ? (5e-4 + 5e-5 * std::abs(refs[k]))
          : (3e-2 + 2e-2 * std::abs(refs[k]));
      if (!std::isfinite(err) || err > tol) ++elemViolations;
    }
  }

  m.relL2Err = std::sqrt(sumSqDiff) / std::max(std::sqrt(sumSqRef), 1e-12);
  if (m.poisonCount > 0) {
    m.note = "unwritten=" + std::to_string(m.poisonCount);
  }
  const double relTol = (row.outTy == DType::F32) ? 1e-3 : 3e-2;
  m.passed = (m.nanInfCount == 0 && m.poisonCount == 0 && elemViolations == 0 && m.relL2Err <= relTol);
  if (!m.passed && m.note.empty()) m.note = "violations=" + std::to_string(elemViolations);
  return m;
}

OracleMetrics verifyRowSum(const ManifestRow &row, const void *bufX, const void *bufO) {
  OracleMetrics m;
  const OutputScan scan = scanOutputBuffer(bufO, row.outTy, row.M);
  m.nanInfCount = scan.nanInfCount;
  m.poisonCount = scan.poisonCount;

  double sumSqDiff = 0.0, sumSqRef = 0.0;
  for (uint64_t r = 0; r < row.M; ++r) {
    const uint64_t base = r * row.N;
    double ref = 0.0;
    for (uint64_t c = 0; c < row.N; ++c) {
      ref += static_cast<double>(readElemF32(bufX, row.inTy, base + c));
    }
    const double got = static_cast<double>(readElemF32(bufO, row.outTy, r));
    const double err = std::isnan(got) ? std::numeric_limits<double>::infinity() : std::abs(got - ref);
    if (err > m.maxAbsErr) m.maxAbsErr = err;
    if (std::isfinite(err)) sumSqDiff += err * err;
    sumSqRef += ref * ref;
    ++m.verifiedElems;
  }

  m.relL2Err = std::sqrt(sumSqDiff) / std::max(std::sqrt(sumSqRef), 1e-12);
  if (m.poisonCount > 0) {
    m.maxAbsErr = std::max(m.maxAbsErr, static_cast<double>(std::abs(kPoisonVal)));
    m.note = "unwritten=" + std::to_string(m.poisonCount);
  }
  const double maxAbsTol = 1e-4 * std::sqrt(static_cast<double>(std::max<uint64_t>(1u, row.N)));
  constexpr double kRelTol = 1e-5;
  m.passed = (m.nanInfCount == 0 && m.poisonCount == 0 &&
              m.maxAbsErr <= maxAbsTol && m.relL2Err <= kRelTol);
  if (!m.passed && m.note.empty()) {
    if (m.nanInfCount > 0) m.note = "nan_inf=" + std::to_string(m.nanInfCount);
    else if (m.maxAbsErr > maxAbsTol) m.note = "max_abs_exceeded";
    else m.note = "rel_l2_exceeded";
  }
  return m;
}

OracleMetrics verifyRowSumStrict(const ManifestRow &row, const void *bufX, const void *bufO) {
  OracleMetrics m;
  const OutputScan scan = scanOutputBuffer(bufO, row.outTy, row.M);
  m.nanInfCount = scan.nanInfCount;
  m.poisonCount = scan.poisonCount;

  double sumSqDiff = 0.0, sumSqRef = 0.0;
  uint64_t elemViolations = 0;
  uint32_t maxUlpDiff = 0;

  for (uint64_t r = 0; r < row.M; ++r) {
    const float refF32 = rowSumExactF32Seq(bufX, row.inTy, r, row.N);
    const float gotF32 = readElemF32(bufO, row.outTy, r);
    const double ref = static_cast<double>(refF32);
    const double got = static_cast<double>(gotF32);
    const double err = std::isnan(got) ? std::numeric_limits<double>::infinity() : std::abs(got - ref);
    if (err > m.maxAbsErr) m.maxAbsErr = err;
    if (std::isfinite(err)) sumSqDiff += err * err;
    sumSqRef += ref * ref;
    ++m.verifiedElems;

    uint32_t ulp = 0;
    if (!std::isfinite(gotF32) || !std::isfinite(refF32)) {
      ulp = std::numeric_limits<uint32_t>::max();
    } else if (gotF32 == 0.0f && refF32 == 0.0f) {
      ulp = 0;
    } else {
      const uint32_t gBits = std::bit_cast<uint32_t>(gotF32);
      const uint32_t rBits = std::bit_cast<uint32_t>(refF32);
      if ((gBits >> 31u) != (rBits >> 31u)) {
        ulp = std::numeric_limits<uint32_t>::max();
      } else {
        ulp = (gBits > rBits) ? (gBits - rBits) : (rBits - gBits);
      }
    }
    if (ulp > maxUlpDiff) maxUlpDiff = ulp;
    if (!std::isfinite(err) || err > 1e-6 || (row.outTy == DType::F32 && ulp > 0u)) {
      ++elemViolations;
    }
  }

  m.relL2Err = std::sqrt(sumSqDiff) / std::max(std::sqrt(sumSqRef), 1e-12);
  if (m.poisonCount > 0) {
    m.maxAbsErr = std::max(m.maxAbsErr, static_cast<double>(std::abs(kPoisonVal)));
    m.note = "unwritten=" + std::to_string(m.poisonCount);
  }
  m.passed = (m.nanInfCount == 0 && m.poisonCount == 0 &&
              elemViolations == 0 && m.maxAbsErr <= 1e-6);
  if (!m.passed && m.note.empty()) {
    m.note = "violations=" + std::to_string(elemViolations) +
             ",maxUlp=" + std::to_string(maxUlpDiff);
  }
  return m;
}

OracleMetrics verifyRowSumI64(const ManifestRow &row, const void *bufX, const void *bufO) {
  OracleMetrics m;
  const auto *x = static_cast<const int64_t *>(bufX);
  const auto *o = static_cast<const int64_t *>(bufO);
  const OutputScan scan = scanOutputBuffer(bufO, DType::I64, row.M);
  m.poisonCount = scan.poisonCount;

  uint64_t mismatches = 0;
  int64_t sampleGot = 0;
  int64_t sampleRef = 0;
  double sumSqDiff = 0.0, sumSqRef = 0.0;
  for (uint64_t r = 0; r < row.M; ++r) {
    int64_t ref = 0;
    for (uint64_t c = 0; c < row.N; ++c) {
      ref += x[r * row.N + c];
    }
    const int64_t got = o[r];
    if (r == 0u || (mismatches == 0u && got != ref)) {
      sampleGot = got;
      sampleRef = ref;
    }
    const double diff = std::abs(static_cast<double>(got) - static_cast<double>(ref));
    if (diff > m.maxAbsErr) m.maxAbsErr = diff;
    sumSqDiff += diff * diff;
    sumSqRef += static_cast<double>(ref) * static_cast<double>(ref);
    ++m.verifiedElems;
    if (got != ref) ++mismatches;
  }

  m.relL2Err = std::sqrt(sumSqDiff) / std::max(std::sqrt(sumSqRef), 1e-12);
  m.passed = (m.poisonCount == 0u && mismatches == 0u);
  if (m.passed) {
    m.note = "i64_sum=" + std::to_string(sampleGot);
  } else if (m.poisonCount > 0u) {
    m.note = "unwritten=" + std::to_string(m.poisonCount);
  } else {
    m.note = "i64_mismatch(got=" + std::to_string(sampleGot) +
             ",ref=" + std::to_string(sampleRef) + ")";
  }
  return m;
}

OracleMetrics verifyRowSumBF16(const ManifestRow &row, const void *bufX, const void *bufO) {
  OracleMetrics m;
  const auto *x = static_cast<const uint16_t *>(bufX);
  const auto *o = static_cast<const uint16_t *>(bufO);
  const OutputScan scan = scanOutputBuffer(bufO, DType::BF16, row.M);
  m.nanInfCount = scan.nanInfCount;
  m.poisonCount = scan.poisonCount;

  uint64_t mismatches = 0;
  float sampleGot = 0.0f;
  float sampleRef = 0.0f;
  double sumSqDiff = 0.0, sumSqRef = 0.0;
  for (uint64_t r = 0; r < row.M; ++r) {
    uint16_t accBits = f32ToBf16(0.0f);
    for (uint64_t c = 0; c < row.N; ++c) {
      accBits = f32ToBf16(bf16ToF32(accBits) + bf16ToF32(x[r * row.N + c]));
    }
    const uint16_t gotBits = o[r];
    const float refF = bf16ToF32(accBits);
    const float gotF = bf16ToF32(gotBits);
    if (r == 0u || (mismatches == 0u && gotBits != accBits)) {
      sampleGot = gotF;
      sampleRef = refF;
    }
    const double diff = std::isnan(gotF)
        ? std::numeric_limits<double>::infinity()
        : std::abs(static_cast<double>(gotF) - static_cast<double>(refF));
    if (diff > m.maxAbsErr) m.maxAbsErr = diff;
    if (std::isfinite(diff)) sumSqDiff += diff * diff;
    sumSqRef += static_cast<double>(refF) * static_cast<double>(refF);
    ++m.verifiedElems;
    if (gotBits != accBits) ++mismatches;
  }

  m.relL2Err = std::sqrt(sumSqDiff) / std::max(std::sqrt(sumSqRef), 1e-12);
  m.passed = (m.nanInfCount == 0u && m.poisonCount == 0u && mismatches == 0u);
  std::ostringstream os;
  if (m.passed) {
    os << "bf16_sum=" << std::fixed << std::setprecision(1) << sampleGot;
  } else if (m.poisonCount > 0u) {
    os << "unwritten=" << m.poisonCount;
  } else {
    os << "bf16_mismatch(got=" << std::fixed << std::setprecision(2) << sampleGot
       << ",ref=" << std::fixed << std::setprecision(2) << sampleRef << ")";
  }
  m.note = os.str();
  return m;
}

// Single shared FP64 Form-B online-vocab monoid (empty-safe, overflow-safe,
// deterministic smallest-index tie-break) reused by Stage-2 and full pipeline oracles.
struct OnlineVocabF64 {
  double m = -std::numeric_limits<double>::infinity();
  double d = 0.0;
  double w = 0.0;
  int32_t idx = std::numeric_limits<int32_t>::max();

  void push(double x, int32_t col) {
    if (d <= 0.0) {
      m = x;
      d = 1.0;
      w = 0.0;
      idx = col;
      return;
    }
    if (x > m) {
      const double dm = x - m;
      const double sc = std::exp(-dm);
      w = (sc > 0.0) ? ((w + d * dm) * sc) : 0.0;
      d = d * sc + 1.0;
      m = x;
      idx = col;
    } else {
      const double dz = m - x;
      const double ex = std::exp(-dz);
      if (ex > 0.0) {
        w += ex * dz;
        d += ex;
      }
      if (x == m && col < idx) {
        idx = col;
      }
    }
  }

  static OnlineVocabF64 combine(const OnlineVocabF64 &a, const OnlineVocabF64 &b) {
    if (a.d <= 0.0) return b;
    if (b.d <= 0.0) return a;
    const double gm = std::max(a.m, b.m);
    const double dmA = gm - a.m;
    const double dmB = gm - b.m;
    const double scA = std::exp(-dmA);
    const double scB = std::exp(-dmB);
    const double nd = a.d * scA + b.d * scB;
    const double wa = (scA > 0.0) ? ((a.w + a.d * dmA) * scA) : 0.0;
    const double wb = (scB > 0.0) ? ((b.w + b.d * dmB) * scB) : 0.0;
    const int32_t ni = (a.m > b.m) ? a.idx : ((b.m > a.m) ? b.idx : std::min(a.idx, b.idx));
    return {gm, nd, wa + wb, ni};
  }
};

inline double applyVocabLogitF64(double raw, double invTemp, double softcap) {
  const double z = raw * invTemp;
  return (softcap > 0.0) ? (softcap * std::tanh(z / softcap)) : z;
}

inline void decodeContiguousToF64(const void *buf, DType dt, uint64_t offset,
                                  uint64_t count, double *dst) {
  switch (dt) {
    case DType::F32: {
      const float *p = static_cast<const float *>(buf) + offset;
      for (uint64_t i = 0; i < count; ++i) dst[i] = static_cast<double>(p[i]);
      break;
    }
    case DType::F16: {
      const uint16_t *p = static_cast<const uint16_t *>(buf) + offset;
      for (uint64_t i = 0; i < count; ++i) dst[i] = static_cast<double>(f16ToF32(p[i]));
      break;
    }
    case DType::BF16: {
      const uint16_t *p = static_cast<const uint16_t *>(buf) + offset;
      for (uint64_t i = 0; i < count; ++i) dst[i] = static_cast<double>(bf16ToF32(p[i]));
      break;
    }
    case DType::I64: {
      const int64_t *p = static_cast<const int64_t *>(buf) + offset;
      for (uint64_t i = 0; i < count; ++i) dst[i] = static_cast<double>(p[i]);
      break;
    }
  }
}

OracleMetrics verifyPackBlk64(const ManifestRow &row, const void *bufSrc, const void *bufBlk) {
  OracleMetrics m;
  const uint64_t nRows = row.M;
  const uint64_t kCols = row.N;
  uint64_t bitMismatches = 0;

  auto checkBitExact = [&]<typename UInt>(UInt expMask, UInt poisonBits, auto toF32) {
    const auto *src = static_cast<const UInt *>(bufSrc);
    const auto *dst = static_cast<const UInt *>(bufBlk);
    for (uint64_t rb = 0; rb < nRows; rb += 64u) {
      const uint64_t rEnd = std::min(nRows, rb + 64u);
      const uint64_t blkBase = (rb / 64u) * (kCols * 64u);
      for (uint64_t c0 = 0; c0 < kCols; c0 += 64u) {
        const uint64_t cEnd = std::min(kCols, c0 + 64u);
        for (uint64_t r = rb; r < rEnd; ++r) {
          const uint64_t dr = r - rb;
          const uint64_t srcRow = r * kCols;
          for (uint64_t c = c0; c < cEnd; ++c) {
            const UInt sBits = src[srcRow + c];
            const UInt dBits = dst[blkBase + c * 64u + dr];
            if (dBits != sBits) {
              ++bitMismatches;
              if ((dBits & expMask) == expMask) ++m.nanInfCount;
              else if (dBits == poisonBits) ++m.poisonCount;
              const double diff = std::abs(static_cast<double>(toF32(dBits)) -
                                           static_cast<double>(toF32(sBits)));
              m.maxAbsErr = std::max(m.maxAbsErr, std::isfinite(diff) ? std::max(diff, 1e-38) : diff);
            }
          }
        }
      }
    }
  };

  if (row.inTy == row.outTy) {
    switch (row.inTy) {
      case DType::F32:
        checkBitExact.template operator()<uint32_t>(
            0x7F800000u, kPoisonBitsF32, [](uint32_t u) { return std::bit_cast<float>(u); });
        break;
      case DType::F16:
        checkBitExact.template operator()<uint16_t>(0x7C00u, kPoisonBitsF16, f16ToF32);
        break;
      case DType::BF16:
        checkBitExact.template operator()<uint16_t>(0x7F80u, kPoisonBitsBF16, bf16ToF32);
        break;
      case DType::I64:
        checkBitExact.template operator()<uint64_t>(
            ~uint64_t{0}, static_cast<uint64_t>(kPoisonI64),
            [](uint64_t u) { return static_cast<float>(static_cast<int64_t>(u)); });
        break;
    }
  } else {
    for (uint64_t r = 0; r < nRows; ++r) {
      const uint64_t blkBase = (r / 64u) * (kCols * 64u);
      const uint64_t dr = r % 64u;
      for (uint64_t c = 0; c < kCols; ++c) {
        const double sf = static_cast<double>(readElemF32(bufSrc, row.inTy, r * kCols + c));
        const double df = static_cast<double>(readElemF32(bufBlk, row.outTy, blkBase + c * 64u + dr));
        const double diff = std::abs(df - sf);
        if (!std::isfinite(df) || diff > 1e-6) {
          ++bitMismatches;
          if (!std::isfinite(df)) ++m.nanInfCount;
          m.maxAbsErr = std::max(m.maxAbsErr, diff);
        }
      }
    }
  }

  m.verifiedElems = nRows * kCols;
  m.relL2Err = (bitMismatches == 0) ? 0.0 : m.maxAbsErr;
  m.passed = (m.nanInfCount == 0 && m.poisonCount == 0 && bitMismatches == 0);
  if (!m.passed) {
    if (m.poisonCount > 0) m.note = "unwritten=" + std::to_string(m.poisonCount);
    else m.note = "bit_mismatches=" + std::to_string(bitMismatches);
  }
  return m;
}

OracleMetrics verifyVocabFusedS2(const ManifestRow &row,
                                 const float *partMax, const float *partSum,
                                 const float *partW, const int32_t *partArgmax,
                                 const float *outLse, const float *outEnt,
                                 const float *outMax, const int32_t *outArgmax) {
  OracleMetrics m;
  double sumSqDiff = 0.0, sumSqRef = 0.0;
  uint64_t elemViolations = 0;
  uint64_t argmaxMismatches = 0;
  uint64_t maskedViolations = 0;

  for (uint64_t r = 0; r < row.M; ++r) {
    const uint64_t base = r * row.N;
    OnlineVocabF64 acc;
    for (uint64_t c = 0; c < row.N; ++c) {
      const double dc = static_cast<double>(partSum[base + c]);
      if (dc > 0.0) {
        OnlineVocabF64 cur{
            static_cast<double>(partMax[base + c]),
            dc,
            static_cast<double>(partW[base + c]),
            partArgmax[base + c],
        };
        acc = OnlineVocabF64::combine(acc, cur);
      }
    }

    const float gLse = outLse[r];
    const float gEnt = outEnt[r];
    const float gMax = outMax[r];
    const int32_t gIdx = outArgmax[r];

    if (std::bit_cast<uint32_t>(gLse) == kPoisonBitsF32) ++m.poisonCount;
    if (std::bit_cast<uint32_t>(gEnt) == kPoisonBitsF32) ++m.poisonCount;
    if (std::bit_cast<uint32_t>(gMax) == kPoisonBitsF32) ++m.poisonCount;
    if (gIdx == kPoisonIdxI32) ++m.poisonCount;

    if (acc.d <= 0.0) {
      // All-masked row must emit (-inf, 0.0f, -inf, -1).
      const bool lseOk = std::isinf(gLse) && (gLse < 0.0f);
      const bool entOk = std::isfinite(gEnt) && (gEnt == 0.0f);
      const bool maxOk = std::isinf(gMax) && (gMax < 0.0f);
      const bool idxOk = (gIdx == -1);
      if (std::isnan(gLse) || (std::isinf(gLse) && gLse > 0.0f)) ++m.nanInfCount;
      if (!std::isfinite(gEnt)) ++m.nanInfCount;
      if (std::isnan(gMax) || (std::isinf(gMax) && gMax > 0.0f)) ++m.nanInfCount;
      if (!lseOk || !entOk || !maxOk || !idxOk) {
        ++maskedViolations;
        ++elemViolations;
        if (!idxOk) ++argmaxMismatches;
      }
      m.verifiedElems += 4u;
      continue;
    }

    const double logD = std::log(acc.d);
    const double refs[3] = { acc.m + logD, logD + (acc.w / acc.d), acc.m };
    const double gots[3] = { static_cast<double>(gLse),
                             static_cast<double>(gEnt),
                             static_cast<double>(gMax) };
    for (int k = 0; k < 3; ++k) {
      if (!std::isfinite(gots[k])) ++m.nanInfCount;
      const double err = std::isfinite(gots[k])
          ? std::abs(gots[k] - refs[k])
          : std::numeric_limits<double>::infinity();
      if (err > m.maxAbsErr) m.maxAbsErr = err;
      if (std::isfinite(err)) sumSqDiff += err * err;
      sumSqRef += refs[k] * refs[k];
      const double tol = 5e-4 + 5e-5 * std::abs(refs[k]);
      if (!std::isfinite(err) || err > tol) ++elemViolations;
    }
    if (gIdx != acc.idx) {
      ++argmaxMismatches;
      ++elemViolations;
    }
    m.verifiedElems += 4u;
  }

  m.relL2Err = std::sqrt(sumSqDiff) / std::max(std::sqrt(sumSqRef), 1e-12);
  m.passed = (m.nanInfCount == 0 && m.poisonCount == 0 &&
              elemViolations == 0 && argmaxMismatches == 0 && m.relL2Err <= 1e-3);
  if (!m.passed) {
    if (m.poisonCount > 0) m.note = "unwritten=" + std::to_string(m.poisonCount);
    else if (maskedViolations > 0) m.note = "all_masked_mismatch=" + std::to_string(maskedViolations);
    else if (argmaxMismatches > 0) m.note = "argmax_mismatch=" + std::to_string(argmaxMismatches);
    else if (m.nanInfCount > 0) m.note = "nan_inf=" + std::to_string(m.nanInfCount);
    else m.note = "violations=" + std::to_string(elemViolations);
  }
  return m;
}

OracleMetrics verifyVocabFusedPipeline(const ManifestRow &row,
                                       const void *bufA, const void *bufB,
                                       const int32_t *maskOrNull,
                                       float invTemp, float softcap,
                                       const float *outLse, const float *outEnt,
                                       const float *outMax, const int32_t *outArgmax) {
  OracleMetrics m;
  if (row.M == 0 || row.N == 0) {
    m.passed = true;
    return m;
  }

  // Full output scan across all M rows for NaN/Inf, poison, and valid argmax bounds.
  const OutputScan sLse = scanOutputBuffer(outLse, DType::F32, row.M);
  const OutputScan sEnt = scanOutputBuffer(outEnt, DType::F32, row.M);
  const OutputScan sMax = scanOutputBuffer(outMax, DType::F32, row.M);
  m.nanInfCount = sLse.nanInfCount + sEnt.nanInfCount + sMax.nanInfCount;
  m.poisonCount = sLse.poisonCount + sEnt.poisonCount + sMax.poisonCount;
  uint64_t oobArgmax = 0;
  for (uint64_t r = 0; r < row.M; ++r) {
    const int32_t ix = outArgmax[r];
    if (ix == kPoisonIdxI32) ++m.poisonCount;
    else if (ix < 0 || static_cast<uint64_t>(ix) >= row.N) ++oobArgmax;
  }

  // Verify 100% of rows on odd/adversarial workloads, and 16 tile-boundary rows
  // across the full 262,144-wide vocabulary on 256x262144x2816 (parallel FP64).
  const __uint128_t work = static_cast<__uint128_t>(row.M) * row.N * row.K;
  std::vector<uint64_t> selRows;
  if (work <= 64000000ULL || row.M <= 16u) {
    selRows.reserve(static_cast<size_t>(row.M));
    for (uint64_t r = 0; r < row.M; ++r) selRows.push_back(r);
  } else {
    constexpr uint64_t kSampled[16] = {
        0u, 1u, 7u, 8u, 15u, 31u, 32u, 63u, 64u, 95u, 127u, 128u, 160u, 191u, 223u, 255u};
    for (uint64_t cand : kSampled) {
      if (cand < row.M && (selRows.empty() || selRows.back() != cand)) {
        selRows.push_back(cand);
      }
    }
    if (selRows.empty() || selRows.back() != row.M - 1u) {
      selRows.push_back(row.M - 1u);
    }
  }

  const size_t numSel = selRows.size();
  const uint64_t K = row.K;
  const uint64_t N = row.N;
  const RhsLayout layout = vocabFusedRhsLayout(N);
  std::vector<double> aRows(numSel * static_cast<size_t>(K));
  for (size_t ri = 0; ri < numSel; ++ri) {
    decodeContiguousToF64(bufA, row.inTy, selRows[ri] * K, K, &aRows[ri * static_cast<size_t>(K)]);
  }

  const uint64_t numBlocks = (N + 63u) / 64u;
  const __uint128_t selWork = static_cast<__uint128_t>(numSel) * N * K;
  const unsigned hwThreads = std::max(1u, std::thread::hardware_concurrency());
  const size_t numThreads = (selWork > 50000000ULL && numBlocks >= 8u)
      ? std::min<size_t>(std::min<unsigned>(8u, hwThreads), static_cast<size_t>(numBlocks))
      : 1u;

  std::vector<std::vector<OnlineVocabF64>> threadAcc(
      numThreads, std::vector<OnlineVocabF64>(numSel));

  auto worker = [&](size_t tid) {
    const uint64_t blkStart = (numBlocks * tid) / numThreads;
    const uint64_t blkEnd = (numBlocks * (tid + 1u)) / numThreads;
    std::vector<double> dots(numSel * 64u);
    double wChunk[64];
    auto &acc = threadAcc[tid];

    for (uint64_t nb = blkStart; nb < blkEnd; ++nb) {
      const uint64_t colBase = nb * 64u;
      const uint64_t validN = std::min<uint64_t>(64u, N - colBase);
      std::fill(dots.begin(), dots.end(), 0.0);

      const uint64_t bBase = (layout == RhsLayout::BlockedN64) ? (nb * (K * 64u)) : colBase;
      const uint64_t bStrideK = (layout == RhsLayout::BlockedN64) ? 64u : N;
      for (uint64_t k = 0; k < K; ++k) {
        decodeContiguousToF64(bufB, row.inTy, bBase + k * bStrideK, validN, wChunk);
        for (size_t ri = 0; ri < numSel; ++ri) {
          const double a = aRows[ri * static_cast<size_t>(K) + static_cast<size_t>(k)];
          double *dRow = &dots[ri * 64u];
          for (uint64_t dn = 0; dn < validN; ++dn) {
            dRow[dn] += a * wChunk[dn];
          }
        }
      }

      for (uint64_t dn = 0; dn < validN; ++dn) {
        const uint64_t col = colBase + dn;
        if (maskOrNull != nullptr && maskOrNull[col] == 0) continue;
        const int32_t colI32 = static_cast<int32_t>(col);
        for (size_t ri = 0; ri < numSel; ++ri) {
          const double z = applyVocabLogitF64(dots[ri * 64u + dn],
                                              static_cast<double>(invTemp),
                                              static_cast<double>(softcap));
          acc[ri].push(z, colI32);
        }
      }
    }
  };

  if (numThreads == 1u) {
    worker(0u);
  } else {
    std::vector<std::thread> pool;
    pool.reserve(numThreads);
    for (size_t t = 0; t < numThreads; ++t) pool.emplace_back(worker, t);
    for (auto &th : pool) th.join();
  }

  double sumSqDiff = 0.0, sumSqRef = 0.0;
  uint64_t elemViolations = 0;
  uint64_t argmaxMismatches = 0;

  for (size_t ri = 0; ri < numSel; ++ri) {
    OnlineVocabF64 acc = threadAcc[0][ri];
    for (size_t t = 1; t < numThreads; ++t) {
      acc = OnlineVocabF64::combine(acc, threadAcc[t][ri]);
    }
    const uint64_t r = selRows[ri];
    const double logD = std::log(acc.d);
    const double refs[3] = { acc.m + logD, logD + (acc.w / acc.d), acc.m };
    const double gots[3] = { static_cast<double>(outLse[r]),
                             static_cast<double>(outEnt[r]),
                             static_cast<double>(outMax[r]) };
    for (int k = 0; k < 3; ++k) {
      const double err = std::isfinite(gots[k])
          ? std::abs(gots[k] - refs[k])
          : std::numeric_limits<double>::infinity();
      if (err > m.maxAbsErr) m.maxAbsErr = err;
      if (std::isfinite(err)) sumSqDiff += err * err;
      sumSqRef += refs[k] * refs[k];
      const double tol = 5e-3 + 5e-4 * std::abs(refs[k]);
      if (!std::isfinite(err) || err > tol) ++elemViolations;
    }
    if (outArgmax[r] != acc.idx) {
      ++argmaxMismatches;
      ++elemViolations;
    }
    m.verifiedElems += 4u;
  }

  m.relL2Err = std::sqrt(sumSqDiff) / std::max(std::sqrt(sumSqRef), 1e-12);
  if (m.poisonCount > 0) {
    m.maxAbsErr = std::max(m.maxAbsErr, static_cast<double>(std::abs(kPoisonVal)));
    m.note = "unwritten=" + std::to_string(m.poisonCount);
  }
  m.passed = (m.nanInfCount == 0 && m.poisonCount == 0 && oobArgmax == 0 &&
              elemViolations == 0 && argmaxMismatches == 0 && m.relL2Err <= 2e-3);
  if (!m.passed && m.note.empty()) {
    if (oobArgmax > 0) m.note = "oob_argmax=" + std::to_string(oobArgmax);
    else if (argmaxMismatches > 0) m.note = "argmax_mismatch=" + std::to_string(argmaxMismatches);
    else if (m.nanInfCount > 0) m.note = "nan_inf=" + std::to_string(m.nanInfCount);
    else m.note = "violations=" + std::to_string(elemViolations);
  }
  return m;
}

OracleMetrics verifyScSparseTop64(const ManifestRow &row,
                                  const int32_t *idx, const float *prob,
                                  const void *emb, const void *out) {
  OracleMetrics m;
  const uint64_t totalOut = row.M * row.N;
  const OutputScan scan = scanOutputBuffer(out, row.outTy, totalOut);
  m.nanInfCount = scan.nanInfCount;
  m.poisonCount = scan.poisonCount;

  double sumSqDiff = 0.0, sumSqRef = 0.0;
  uint64_t elemViolations = 0;

  std::vector<double> rowRef(static_cast<size_t>(row.N));
  std::vector<double> rowSumAbs(static_cast<size_t>(row.N));
  std::vector<double> embRow(static_cast<size_t>(row.N));

  for (uint64_t r = 0; r < row.M; ++r) {
    std::fill(rowRef.begin(), rowRef.end(), 0.0);
    std::fill(rowSumAbs.begin(), rowSumAbs.end(), 0.0);
    const uint64_t idxBase = r * row.K;
    for (uint64_t k = 0; k < row.K; ++k) {
      const double p = static_cast<double>(prob[idxBase + k]);
      const uint64_t tok = static_cast<uint64_t>(idx[idxBase + k]);
      decodeContiguousToF64(emb, row.inTy, tok * row.N, row.N, embRow.data());
      for (uint64_t c = 0; c < row.N; ++c) {
        const double prod = p * embRow[static_cast<size_t>(c)];
        rowRef[static_cast<size_t>(c)] += prod;
        rowSumAbs[static_cast<size_t>(c)] += std::abs(prod);
      }
    }
    const uint64_t outBase = r * row.N;
    for (uint64_t c = 0; c < row.N; ++c) {
      const double ref = rowRef[static_cast<size_t>(c)];
      const double got = static_cast<double>(readElemF32(out, row.outTy, outBase + c));
      const double err = std::isnan(got) ? std::numeric_limits<double>::infinity() : std::abs(got - ref);
      if (err > m.maxAbsErr) m.maxAbsErr = err;
      if (std::isfinite(err)) sumSqDiff += err * err;
      sumSqRef += ref * ref;
      ++m.verifiedElems;
      const double elemTol = contractionElemTol(row.outTy, 2e-4 + 5e-5 * rowSumAbs[static_cast<size_t>(c)]);
      if (!std::isfinite(err) || err > elemTol) ++elemViolations;
    }
  }

  m.relL2Err = std::sqrt(sumSqDiff) / std::max(std::sqrt(sumSqRef), 1e-12);
  if (m.poisonCount > 0) {
    m.maxAbsErr = std::max(m.maxAbsErr, static_cast<double>(std::abs(kPoisonVal)));
    m.note = "unwritten=" + std::to_string(m.poisonCount);
  }
  const double relTol = contractionRelTol(row.outTy, 1e-3);
  m.passed = (m.nanInfCount == 0 && m.poisonCount == 0 && elemViolations == 0 && m.relL2Err <= relTol);
  if (!m.passed && m.note.empty()) {
    if (m.nanInfCount > 0) m.note = "nan_inf=" + std::to_string(m.nanInfCount);
    else if (elemViolations > 0) m.note = "violations=" + std::to_string(elemViolations);
    else m.note = "rel_l2_exceeded";
  }
  return m;
}

// ---------------------------------------------------------------------------
// 7. Throughput Formulas (Single Source of Truth)
// ---------------------------------------------------------------------------

void computeThroughput(KernelResult &res) {
  if (res.status == RunStatus::RuntimeFail ||
      !res.timing.wallP50Ms || *res.timing.wallP50Ms <= 0.0) {
    return;
  }
  const double wallMs = *res.timing.wallP50Ms;
  const double inB  = static_cast<double>(dtypeInfo(res.inTy).elemBytes);
  const double outB = static_cast<double>(dtypeInfo(res.outTy).elemBytes);
  const double M = static_cast<double>(res.M);
  const double N = static_cast<double>(res.N);
  const double K = static_cast<double>(res.K);

  double bytes = 0.0;
  double flops = 0.0;
  switch (res.kind) {
    case KernelKind::Dense:
    case KernelKind::DenseF16Acc:
    case KernelKind::DenseExact:
    case KernelKind::DenseBT:
    case KernelKind::F16AccOverflow:
    case KernelKind::F16AccOverflowWidened:
    case KernelKind::DenseBlk64:
    case KernelKind::DenseBf16ViaF16:
      flops = 2.0 * M * N * K;
      bytes = (M * K + N * K) * inB + (M * N) * outB;
      break;
    case KernelKind::GateUpGeGluFused:
    case KernelKind::GateUpGeGluFusedBT:
    case KernelKind::GateUpBadConst:
      // A[M, K] @ W[K, 2*N] (or W[2*N, K]^T) -> O[M, N] performs a 2*N-wide contraction.
      flops = 4.0 * M * N * K;
      bytes = (M * K + 2.0 * N * K) * inB + (M * N) * outB;
      break;
    case KernelKind::GeGlu:
      bytes = (M * 2.0 * N) * inB + (M * N) * outB;
      break;
    case KernelKind::Softmax:
    case KernelKind::SoftmaxStrict:
    case KernelKind::SoftmaxTemp:
      bytes = (M * N) * (inB + outB);
      break;
    case KernelKind::SoftmaxAux:
      bytes = (M * N) * (inB + outB) + M * outB;
      break;
    case KernelKind::RowSum:
    case KernelKind::RowSumStrict:
    case KernelKind::RowSumI64:
    case KernelKind::RowSumBF16:
      bytes = (M * N) * inB + M * outB;
      break;
    case KernelKind::VocabOnline:
      bytes = (M * N) * inB + (3.0 * M) * outB;
      break;
    case KernelKind::PackBlk64:
      bytes = (M * N) * inB + (static_cast<double>(roundUp64(res.M)) * N) * outB;
      break;
    case KernelKind::VocabFusedS1:
    case KernelKind::VocabFusedS1Masked:
      flops = 2.0 * M * N * K;
      bytes = (M * K + N * K) * inB + (4.0 * M) * 4.0;
      break;
    case KernelKind::VocabFusedS2:
      bytes = (4.0 * M * N + 4.0 * M) * 4.0;
      break;
    case KernelKind::ScSparseTop64:
      flops = 2.0 * M * N * K;
      bytes = (M * K) * 8.0 + (M * K * N) * inB + (M * N) * outB;
      break;
    case KernelKind::EmitOnly:
      return;
  }
  res.tflops = flops / (wallMs * 1e9);
  res.gbps = bytes / (wallMs * 1e6);
}

// ---------------------------------------------------------------------------
// 8. Emit-Only Inspector & Metal 3.2 Live Executor
// ---------------------------------------------------------------------------

std::string extractShaderMetaNote(const std::string &src) {
  std::string accFrag = "scalar";
  if (src.find("simdgroup_half8x8 acc") != std::string::npos) {
    accFrag = "simdgroup_half8x8";
  } else if (src.find("simdgroup_float8x8 acc") != std::string::npos) {
    accFrag = "simdgroup_float8x8";
  }

  std::string contract;
  constexpr std::string_view kHdr = "// idris-mma-contract:";
  const size_t hdrPos = src.find(kHdr);
  if (hdrPos != std::string::npos) {
    const size_t lineEnd = src.find('\n', hdrPos);
    const std::string_view line = (lineEnd == std::string::npos)
        ? std::string_view(src).substr(hdrPos)
        : std::string_view(src).substr(hdrPos, lineEnd - hdrPos);
    constexpr std::string_view kKey = "contract=";
    const size_t cPos = line.find(kKey);
    if (cPos != std::string_view::npos) {
      const std::string_view rest = line.substr(cPos + kKey.size());
      size_t tokEnd = rest.find_first_of(" \t\r\n,;");
      contract = std::string(tokEnd == std::string_view::npos ? rest : rest.substr(0, tokEnd));
    }
  }

  if (!contract.empty()) {
    return "contract=" + contract + ",acc_frag=" + accFrag;
  }
  return "acc_frag=" + accFrag;
}

std::string appendMetaNote(const std::string &baseNote, const std::string &metaNote) {
  if (metaNote.empty()) return baseNote;
  if (baseNote.empty()) return metaNote;
  return baseNote + ";" + metaNote;
}

KernelResult inspectEmitOnly(const ManifestRow &row, const std::string &label,
                             const PacingConfig &pacing,
                             const std::filesystem::path &metalPath) {
  KernelResult res = makeBaseResult(row, label, pacing);

  const PhysMemSample pm = samplePhysFootprint();
  res.physFootprintMiB = pm.curMiB;
  res.peakPhysMiB = pm.curMiB;

  std::ifstream ifs(metalPath);
  if (!ifs) {
    res.status = RunStatus::EmitOnlyFail;
    res.note = "missing:" + metalPath.string();
    return res;
  }
  std::ostringstream ss;
  ss << ifs.rdbuf();
  const std::string src = ss.str();
  const size_t lines = static_cast<size_t>(std::count(src.begin(), src.end(), '\n'));
  const bool hasKernel = src.find("kernel void") != std::string::npos;

  std::vector<std::string> tags;
  tags.push_back("bytes=" + std::to_string(src.size()));
  tags.push_back("lines=" + std::to_string(lines));
  tags.push_back(extractShaderMetaNote(src));
  if (src.find("mpp::tensor_ops") != std::string::npos || src.find("matmul2d") != std::string::npos) {
    tags.push_back("metal4_coop_tensor");
  }
  if (src.find("simdgroup_bfloat8x8") != std::string::npos) {
    tags.push_back("simdgroup_bfloat8x8");
  } else if (src.find("bfloat") != std::string::npos) {
    tags.push_back("bfloat");
  }
  if (src.find("@idris-metal-residency-set") != std::string::npos) {
    tags.push_back("residency_set");
  }
  if (src.find("metal-m6") != std::string::npos) {
    tags.push_back("metal-m6");
  }

  std::ostringstream note;
  for (size_t i = 0; i < tags.size(); ++i) {
    if (i > 0) note << ",";
    note << tags[i];
  }
  res.status = (hasKernel && !src.empty()) ? RunStatus::EmitOnlyOk : RunStatus::EmitOnlyFail;
  res.note = hasKernel ? note.str() : ("no_kernel_void;" + note.str());
  return res;
}

std::string sanitizeKernelNameLocal(const std::string &raw) {
  if (raw.empty()) return "idris_kernel";
  std::string out;
  out.reserve(raw.size() + 2);
  for (unsigned char c : raw) {
    const bool ok = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
                    (c >= '0' && c <= '9') || c == '_';
    out.push_back(ok ? static_cast<char>(c) : '_');
  }
  if (out[0] >= '0' && out[0] <= '9') return "k_" + out;
  return out;
}

id<MTLFunction> findKernelFunction(id<MTLLibrary> lib, const std::string &name) {
  NSString *exact = [NSString stringWithUTF8String:name.c_str()];
  id<MTLFunction> fn = [lib newFunctionWithName:exact];
  if (fn) return fn;

  const std::string san = sanitizeKernelNameLocal(name);
  fn = [lib newFunctionWithName:[NSString stringWithUTF8String:san.c_str()]];
  if (fn) return fn;

  NSArray<NSString *> *names = [lib functionNames];
  if (names.count == 1u) {
    return [lib newFunctionWithName:names[0]];
  }
  for (NSString *cand in names) {
    id<MTLFunction> f = [lib newFunctionWithName:cand];
    if (f && f.functionType == MTLFunctionTypeKernel) {
      return f;
    }
  }
  return nil;
}

struct CompiledShader {
  id<MTLComputePipelineState> pso = nil;
  double compileMs = 0.0;
  RunStatus failStatus = RunStatus::CompileFail;
  std::string errMsg;
  std::string metaNote;
};

CompiledShader compileMetalShader(id<MTLDevice> dev,
                                  const std::filesystem::path &metalPath,
                                  const std::string &fnName,
                                  uint64_t expectedMaxSlot,
                                  const std::string &label) {
  CompiledShader cs;
  std::ifstream ifs(metalPath);
  if (!ifs) {
    cs.errMsg = "missing_metal_file:" + metalPath.string();
    return cs;
  }
  std::ostringstream ss;
  ss << ifs.rdbuf();
  const std::string src = ss.str();
  cs.metaNote = extractShaderMetaNote(src);

  const auto c0 = Clock::now();
  MTLCompileOptions *opts = [[MTLCompileOptions alloc] init];
  if (@available(macOS 15.0, *)) {
    opts.languageVersion = MTLLanguageVersion3_2;
    opts.mathMode = MTLMathModeSafe;
  } else {
    opts.languageVersion = MTLLanguageVersion3_1;
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wdeprecated-declarations"
    opts.fastMathEnabled = NO;
#pragma clang diagnostic pop
  }

  NSError *compErr = nil;
  NSString *nsSrc = [[NSString alloc] initWithBytes:src.data()
                                             length:src.size()
                                           encoding:NSUTF8StringEncoding];
  id<MTLLibrary> lib = [dev newLibraryWithSource:nsSrc options:opts error:&compErr];
  if (!lib) {
    cs.compileMs = std::chrono::duration<double, std::milli>(Clock::now() - c0).count();
    cs.errMsg = compErr ? [[compErr localizedDescription] UTF8String] : "unknown_compile_error";
    std::cerr << "[" << label << "] COMPILE_FAIL " << fnName << ": "
              << sanitizeOneLine(cs.errMsg, 240) << "\n";
    return cs;
  }

  id<MTLFunction> fn = findKernelFunction(lib, fnName);
  if (!fn) {
    cs.compileMs = std::chrono::duration<double, std::milli>(Clock::now() - c0).count();
    cs.errMsg = "kernel_function_not_found:" + fnName;
    return cs;
  }

  NSError *psoErr = nil;
  MTLAutoreleasedComputePipelineReflection refl = nil;
  id<MTLComputePipelineState> pso =
      [dev newComputePipelineStateWithFunction:fn
                                       options:MTLPipelineOptionBindingInfo
                                    reflection:&refl
                                         error:&psoErr];
  cs.compileMs = std::chrono::duration<double, std::milli>(Clock::now() - c0).count();
  if (!pso) {
    cs.errMsg = psoErr ? [[psoErr localizedDescription] UTF8String] : "unknown_pso_error";
    std::cerr << "[" << label << "] COMPILE_FAIL(PSO) " << fnName << ": "
              << sanitizeOneLine(cs.errMsg, 240) << "\n";
    return cs;
  }

  // Guard against shaders expecting buffer slots beyond the manifest contract.
  if (refl) {
    for (id<MTLBinding> b in refl.bindings) {
      if (b.type == MTLBindingTypeBuffer && b.used && b.index > expectedMaxSlot) {
        cs.failStatus = RunStatus::RuntimeFail;
        cs.errMsg = "unexpected_buffer_slot(" +
                    std::to_string(static_cast<uint64_t>(b.index)) +
                    ">max_" + std::to_string(expectedMaxSlot) + ")";
        return cs;
      }
    }
  }

  cs.pso = pso;
  return cs;
}

// Single-compilation cache for the Stage-2 merge shader paired with VocabFusedS1*.
struct Stage2PipelineCache {
  bool attempted = false;
  CompiledShader compiled;
  LaunchRules launchRules = {GridAxisRule::makeParamDiv(8u, 1u),
                             GridAxisRule::makeConst(1u),
                             GridAxisRule::makeConst(1u)};
  uint64_t blockX = 64u;
  uint64_t blockY = 1u;
  uint64_t blockZ = 1u;

  const CompiledShader &getOrCompile(id<MTLDevice> dev,
                                     const std::filesystem::path &manifestDir,
                                     const ManifestRow *s2RowOrNull,
                                     const std::string &label) {
    if (attempted) return compiled;
    attempted = true;
    std::filesystem::path s2Path = manifestDir / "vocab_fused_s2_merge_f32.metal";
    std::string fnName = "vocab_fused_s2_merge_f32";
    if (s2RowOrNull != nullptr) {
      s2Path = resolveMetalPath(manifestDir, s2RowOrNull->metalFile);
      fnName = s2RowOrNull->name;
      launchRules = s2RowOrNull->launchRules;
      blockX = s2RowOrNull->blockX;
      blockY = s2RowOrNull->blockY;
      blockZ = s2RowOrNull->blockZ;
    }
    compiled = compileMetalShader(
        dev, s2Path, fnName, kindInfo(KernelKind::VocabFusedS2).expectedMaxSlot, label);
    return compiled;
  }
};

// Measured PackBlk64 p50_ms cache keyed by (DType, nRows, kCols) with DType fallback
// so DenseBlk64 reports exact first-use pack time and 14/48-step amortization.
struct PackTimingCache {
  struct Entry {
    DType dt;
    uint64_t nRows;
    uint64_t kCols;
    double p50Ms;
  };
  std::vector<Entry> exactEntries;
  std::optional<double> byDType[static_cast<size_t>(DType::I64) + 1u];

  void record(DType dt, uint64_t nRows, uint64_t kCols, double p50Ms) {
    exactEntries.push_back({dt, nRows, kCols, p50Ms});
    byDType[static_cast<size_t>(dt)] = p50Ms;
  }

  std::optional<double> lookup(DType dt, uint64_t nRows, uint64_t kCols) const {
    for (auto it = exactEntries.rbegin(); it != exactEntries.rend(); ++it) {
      if (it->dt == dt && it->nRows == nRows && it->kCols == kCols) {
        return it->p50Ms;
      }
    }
    return byDType[static_cast<size_t>(dt)];
  }
};

std::string formatDenseBlk64Note(DType inTy, uint64_t N, uint64_t K,
                                 const PackTimingCache &packCache,
                                 const std::string &baseNote) {
  const double extraMiB =
      static_cast<double>(roundUp64(N) * K * dtypeInfo(inTy).elemBytes) / (1024.0 * 1024.0);
  const auto packMsOpt = packCache.lookup(inTy, N, K);
  std::ostringstream os;
  if (!baseNote.empty()) os << baseNote << ";";
  if (packMsOpt) {
    const double p = *packMsOpt;
    os << "pack_ms=" << std::fixed << std::setprecision(3) << p
       << ",amort14_ms=" << std::fixed << std::setprecision(4) << (p / 14.0)
       << ",amort48_ms=" << std::fixed << std::setprecision(4) << (p / 48.0)
       << ",extra_mib=" << std::fixed << std::setprecision(1) << extraMiB;
  } else {
    os << "pack_ms=na,amort14_ms=na,amort48_ms=na,extra_mib="
       << std::fixed << std::setprecision(1) << extraMiB;
  }
  return os.str();
}

// Slot-indexed Metal buffer set eliminating per-kind binding switches.
struct KernelBuffers {
  static constexpr size_t kMaxBufSlots = 9u;
  id<MTLBuffer> slots[kMaxBufSlots] = {nil};
  // Paired Stage-2 final output buffers used exclusively by VocabFusedS1 / VocabFusedS1Masked.
  id<MTLBuffer> s2Out[4] = {nil}; // [0]=lse, [1]=ent, [2]=max, [3]=argmax
  uint64_t numChunks = 0;
  std::string errMsg;
};

id<MTLBuffer> allocSharedBuf(id<MTLDevice> dev, uint64_t bytes, std::string &errOut) {
  const uint64_t safeBytes = std::max<uint64_t>(bytes, 16u);
  if (safeBytes > dev.maxBufferLength) {
    errOut = "buffer_too_large(" + std::to_string(safeBytes) + ">" +
             std::to_string(static_cast<uint64_t>(dev.maxBufferLength)) + ")";
    return nil;
  }
  id<MTLBuffer> buf = [dev newBufferWithLength:static_cast<NSUInteger>(safeBytes)
                                       options:MTLResourceStorageModeShared];
  if (!buf) {
    errOut = "oom_alloc(" + std::to_string(safeBytes) + "B)";
  }
  return buf;
}

KernelBuffers allocateAndPopulate(id<MTLDevice> dev, const ManifestRow &row, uint64_t numChunks) {
  KernelBuffers kb;
  const uint64_t inB  = dtypeInfo(row.inTy).elemBytes;
  const uint64_t outB = dtypeInfo(row.outTy).elemBytes;

  switch (row.kind) {
    case KernelKind::Dense:
    case KernelKind::DenseF16Acc:
    case KernelKind::DenseExact:
    case KernelKind::DenseBT:
    case KernelKind::DenseBf16ViaF16: {
      kb.slots[0] = allocSharedBuf(dev, row.M * row.K * inB, kb.errMsg);
      if (!kb.slots[0]) return kb;
      kb.slots[1] = allocSharedBuf(dev, row.K * row.N * inB, kb.errMsg);
      if (!kb.slots[1]) return kb;
      kb.slots[2] = allocSharedBuf(dev, row.M * row.N * outB, kb.errMsg);
      if (!kb.slots[2]) return kb;
      populateMatmulInputs([kb.slots[0] contents], [kb.slots[1] contents], row.M, row.N, row.K,
                           row.inTy, row.kind == KernelKind::DenseExact, 1.0f);
      break;
    }
    case KernelKind::F16AccOverflow:
    case KernelKind::F16AccOverflowWidened: {
      kb.slots[0] = allocSharedBuf(dev, row.M * row.K * inB, kb.errMsg);
      if (!kb.slots[0]) return kb;
      kb.slots[1] = allocSharedBuf(dev, row.K * row.N * inB, kb.errMsg);
      if (!kb.slots[1]) return kb;
      kb.slots[2] = allocSharedBuf(dev, row.M * row.N * outB, kb.errMsg);
      if (!kb.slots[2]) return kb;
      populateF16OverflowInputs([kb.slots[0] contents], [kb.slots[1] contents], row.M, row.N, row.K);
      break;
    }
    case KernelKind::PackBlk64: {
      kb.slots[0] = allocSharedBuf(dev, row.M * row.N * inB, kb.errMsg);
      if (!kb.slots[0]) return kb;
      kb.slots[1] = allocSharedBuf(dev, roundUp64(row.M) * row.N * outB, kb.errMsg);
      if (!kb.slots[1]) return kb;
      populatePackBlk64Input([kb.slots[0] contents], row.M, row.N, row.inTy);
      break;
    }
    case KernelKind::DenseBlk64: {
      kb.slots[0] = allocSharedBuf(dev, row.M * row.K * inB, kb.errMsg);
      if (!kb.slots[0]) return kb;
      kb.slots[1] = allocSharedBuf(dev, roundUp64(row.N) * row.K * inB, kb.errMsg);
      if (!kb.slots[1]) return kb;
      kb.slots[2] = allocSharedBuf(dev, row.M * row.N * outB, kb.errMsg);
      if (!kb.slots[2]) return kb;
      populateBlockedN64Inputs([kb.slots[0] contents], [kb.slots[1] contents],
                               row.M, row.N, row.K, row.inTy, 1.0f);
      break;
    }
    case KernelKind::GeGlu: {
      kb.slots[0] = allocSharedBuf(dev, row.M * 2u * row.N * inB, kb.errMsg);
      if (!kb.slots[0]) return kb;
      kb.slots[1] = allocSharedBuf(dev, row.M * row.N * outB, kb.errMsg);
      if (!kb.slots[1]) return kb;
      populateGeGluInput([kb.slots[0] contents], row.M, row.N, row.inTy);
      break;
    }
    case KernelKind::GateUpGeGluFused:
    case KernelKind::GateUpGeGluFusedBT:
    case KernelKind::GateUpBadConst: {
      kb.slots[0] = allocSharedBuf(dev, row.M * row.K * inB, kb.errMsg);
      if (!kb.slots[0]) return kb;
      kb.slots[1] = allocSharedBuf(dev, row.K * 2u * row.N * inB, kb.errMsg);
      if (!kb.slots[1]) return kb;
      kb.slots[2] = allocSharedBuf(dev, row.M * row.N * outB, kb.errMsg);
      if (!kb.slots[2]) return kb;
      populateMatmulInputs([kb.slots[0] contents], [kb.slots[1] contents], row.M, 2u * row.N, row.K,
                           row.inTy, false, 1.5f);
      break;
    }
    case KernelKind::Softmax:
    case KernelKind::SoftmaxStrict:
    case KernelKind::SoftmaxTemp: {
      kb.slots[0] = allocSharedBuf(dev, row.M * row.N * inB, kb.errMsg);
      if (!kb.slots[0]) return kb;
      kb.slots[1] = allocSharedBuf(dev, row.M * row.N * outB, kb.errMsg);
      if (!kb.slots[1]) return kb;
      populateLogitInput([kb.slots[0] contents], row.M, row.N, row.inTy);
      break;
    }
    case KernelKind::SoftmaxAux: {
      kb.slots[0] = allocSharedBuf(dev, row.M * row.N * inB, kb.errMsg);
      if (!kb.slots[0]) return kb;
      kb.slots[1] = allocSharedBuf(dev, row.M * row.N * outB, kb.errMsg);
      if (!kb.slots[1]) return kb;
      kb.slots[2] = allocSharedBuf(dev, row.M * outB, kb.errMsg);
      if (!kb.slots[2]) return kb;
      populateLogitInput([kb.slots[0] contents], row.M, row.N, row.inTy);
      break;
    }
    case KernelKind::RowSum:
    case KernelKind::RowSumStrict: {
      kb.slots[0] = allocSharedBuf(dev, row.M * row.N * inB, kb.errMsg);
      if (!kb.slots[0]) return kb;
      kb.slots[1] = allocSharedBuf(dev, row.M * outB, kb.errMsg);
      if (!kb.slots[1]) return kb;
      populateRowSumInput([kb.slots[0] contents], row.M, row.N, row.inTy,
                          row.kind == KernelKind::RowSumStrict);
      break;
    }
    case KernelKind::RowSumI64: {
      kb.slots[0] = allocSharedBuf(dev, row.M * row.N * inB, kb.errMsg);
      if (!kb.slots[0]) return kb;
      kb.slots[1] = allocSharedBuf(dev, row.M * outB, kb.errMsg);
      if (!kb.slots[1]) return kb;
      populateRowSumI64Input([kb.slots[0] contents], row.M, row.N);
      break;
    }
    case KernelKind::RowSumBF16: {
      kb.slots[0] = allocSharedBuf(dev, row.M * row.N * inB, kb.errMsg);
      if (!kb.slots[0]) return kb;
      kb.slots[1] = allocSharedBuf(dev, row.M * outB, kb.errMsg);
      if (!kb.slots[1]) return kb;
      populateRowSumBF16Input([kb.slots[0] contents], row.M, row.N);
      break;
    }
    case KernelKind::VocabOnline: {
      kb.slots[0] = allocSharedBuf(dev, row.M * row.N * inB, kb.errMsg);
      if (!kb.slots[0]) return kb;
      kb.slots[1] = allocSharedBuf(dev, row.M * outB, kb.errMsg);
      if (!kb.slots[1]) return kb;
      kb.slots[2] = allocSharedBuf(dev, row.M * outB, kb.errMsg);
      if (!kb.slots[2]) return kb;
      kb.slots[3] = allocSharedBuf(dev, row.M * outB, kb.errMsg);
      if (!kb.slots[3]) return kb;
      populateLogitInput([kb.slots[0] contents], row.M, row.N, row.inTy);
      break;
    }
    case KernelKind::VocabFusedS1:
    case KernelKind::VocabFusedS1Masked: {
      kb.numChunks = numChunks;
      const uint64_t bElems = (vocabFusedRhsLayout(row.N) == RhsLayout::BlockedN64)
          ? (roundUp64(row.N) * row.K)
          : (row.K * row.N);
      const uint64_t partBytes = row.M * numChunks * sizeof(float);
      const uint64_t outBytes = row.M * sizeof(float);
      kb.slots[0] = allocSharedBuf(dev, row.M * row.K * inB, kb.errMsg);
      if (!kb.slots[0]) return kb;
      kb.slots[1] = allocSharedBuf(dev, bElems * inB, kb.errMsg);
      if (!kb.slots[1]) return kb;
      for (size_t i = 2; i <= 5; ++i) {
        kb.slots[i] = allocSharedBuf(dev, partBytes, kb.errMsg);
        if (!kb.slots[i]) return kb;
      }
      if (row.kind == KernelKind::VocabFusedS1Masked) {
        kb.slots[8] = allocSharedBuf(dev, row.N * sizeof(int32_t), kb.errMsg);
        if (!kb.slots[8]) return kb;
      }
      for (size_t i = 0; i < 4; ++i) {
        kb.s2Out[i] = allocSharedBuf(dev, outBytes, kb.errMsg);
        if (!kb.s2Out[i]) return kb;
      }
      populateVocabFusedInputs(row, [kb.slots[0] contents], [kb.slots[1] contents],
                               kb.slots[8] ? [kb.slots[8] contents] : nullptr);
      break;
    }
    case KernelKind::VocabFusedS2: {
      const uint64_t partBytes = row.M * row.N * sizeof(float);
      const uint64_t outBytes = row.M * sizeof(float);
      for (size_t i = 0; i < 4; ++i) {
        kb.slots[i] = allocSharedBuf(dev, partBytes, kb.errMsg);
        if (!kb.slots[i]) return kb;
      }
      for (size_t i = 4; i < 8; ++i) {
        kb.slots[i] = allocSharedBuf(dev, outBytes, kb.errMsg);
        if (!kb.slots[i]) return kb;
      }
      populateVocabFusedS2Inputs(
          row.M, row.N,
          static_cast<float *>([kb.slots[0] contents]),
          static_cast<float *>([kb.slots[1] contents]),
          static_cast<float *>([kb.slots[2] contents]),
          static_cast<int32_t *>([kb.slots[3] contents]));
      break;
    }
    case KernelKind::ScSparseTop64: {
      kb.slots[0] = allocSharedBuf(dev, row.M * row.K * sizeof(int32_t), kb.errMsg);
      if (!kb.slots[0]) return kb;
      kb.slots[1] = allocSharedBuf(dev, row.M * row.K * sizeof(float), kb.errMsg);
      if (!kb.slots[1]) return kb;
      kb.slots[2] = allocSharedBuf(dev, kScSparseVocab * row.N * inB, kb.errMsg);
      if (!kb.slots[2]) return kb;
      kb.slots[3] = allocSharedBuf(dev, row.M * row.N * outB, kb.errMsg);
      if (!kb.slots[3]) return kb;
      populateScSparseInputs([kb.slots[0] contents], [kb.slots[1] contents],
                             [kb.slots[2] contents], row.M, row.N, row.K, row.inTy);
      break;
    }
    case KernelKind::EmitOnly:
      break;
  }
  return kb;
}

void poisonOutputs(const ManifestRow &row, const KernelBuffers &kb) {
  switch (row.kind) {
    case KernelKind::Dense:
    case KernelKind::DenseF16Acc:
    case KernelKind::DenseExact:
    case KernelKind::DenseBT:
    case KernelKind::F16AccOverflow:
    case KernelKind::F16AccOverflowWidened:
    case KernelKind::DenseBlk64:
    case KernelKind::DenseBf16ViaF16:
    case KernelKind::GateUpGeGluFused:
    case KernelKind::GateUpGeGluFusedBT:
    case KernelKind::GateUpBadConst:
      fillPoison([kb.slots[2] contents], row.outTy, row.M * row.N);
      break;
    case KernelKind::PackBlk64:
      fillPoison([kb.slots[1] contents], row.outTy, roundUp64(row.M) * row.N);
      break;
    case KernelKind::GeGlu:
    case KernelKind::Softmax:
    case KernelKind::SoftmaxStrict:
    case KernelKind::SoftmaxTemp:
      fillPoison([kb.slots[1] contents], row.outTy, row.M * row.N);
      break;
    case KernelKind::SoftmaxAux:
      fillPoison([kb.slots[1] contents], row.outTy, row.M * row.N);
      fillPoison([kb.slots[2] contents], row.outTy, row.M);
      break;
    case KernelKind::RowSum:
    case KernelKind::RowSumStrict:
    case KernelKind::RowSumI64:
    case KernelKind::RowSumBF16:
      fillPoison([kb.slots[1] contents], row.outTy, row.M);
      break;
    case KernelKind::VocabOnline:
      fillPoison([kb.slots[1] contents], row.outTy, row.M);
      fillPoison([kb.slots[2] contents], row.outTy, row.M);
      fillPoison([kb.slots[3] contents], row.outTy, row.M);
      break;
    case KernelKind::VocabFusedS1:
    case KernelKind::VocabFusedS1Masked:
      fillPoison([kb.slots[2] contents], DType::F32, row.M * kb.numChunks);
      fillPoison([kb.slots[3] contents], DType::F32, row.M * kb.numChunks);
      fillPoison([kb.slots[4] contents], DType::F32, row.M * kb.numChunks);
      fillPoisonI32([kb.slots[5] contents], row.M * kb.numChunks);
      fillPoison([kb.s2Out[0] contents], DType::F32, row.M);
      fillPoison([kb.s2Out[1] contents], DType::F32, row.M);
      fillPoison([kb.s2Out[2] contents], DType::F32, row.M);
      fillPoisonI32([kb.s2Out[3] contents], row.M);
      break;
    case KernelKind::VocabFusedS2:
      fillPoison([kb.slots[4] contents], DType::F32, row.M);
      fillPoison([kb.slots[5] contents], DType::F32, row.M);
      fillPoison([kb.slots[6] contents], DType::F32, row.M);
      fillPoisonI32([kb.slots[7] contents], row.M);
      break;
    case KernelKind::ScSparseTop64:
      fillPoison([kb.slots[3] contents], row.outTy, row.M * row.N);
      break;
    case KernelKind::EmitOnly:
      break;
  }
}

void bindKernelArgs(id<MTLComputeCommandEncoder> enc,
                    const KernelBuffers &kb, const ScalarBindings &scalars) {
  for (size_t i = 0; i < KernelBuffers::kMaxBufSlots; ++i) {
    if (kb.slots[i] != nil) {
      [enc setBuffer:kb.slots[i] offset:0 atIndex:static_cast<NSUInteger>(i)];
    }
  }
  for (size_t i = 0; i < scalars.count; ++i) {
    const NSUInteger idx = static_cast<NSUInteger>(scalars.entries[i].slot);
    std::visit(
        Overloaded{
            [&](int64_t val) {
              [enc setBytes:&val length:sizeof(int64_t) atIndex:idx];
            },
            [&](float val) {
              [enc setBytes:&val length:sizeof(float) atIndex:idx];
            },
        },
        scalars.entries[i].value);
  }
}

// Strictly separate wall and hardware GPU timestamps; an error carries no
// timing payload, and missing GPU timestamps remain std::nullopt rather than
// silently aliasing steady_clock wall time.
struct DispatchTiming {
  double wallMs = 0.0;
  std::optional<double> gpuMs;
};

struct DispatchError {
  std::string errMsg;
};

using DispatchOutcome = std::variant<DispatchTiming, DispatchError>;

std::string formatCmdBufError(id<MTLCommandBuffer> cb) {
  std::ostringstream os;
  os << "cmdbuf_status=" << static_cast<int>(cb.status);
  if (cb.error) {
    const char *dom = cb.error.domain ? [cb.error.domain UTF8String] : "";
    const char *desc = cb.error.localizedDescription ? [cb.error.localizedDescription UTF8String] : "";
    os << ":" << dom << "(" << static_cast<long>(cb.error.code) << "):"
       << sanitizeOneLine(desc, 220);
  }
  return os.str();
}

DispatchOutcome dispatchOnce(id<MTLCommandQueue> queue, id<MTLComputePipelineState> pso,
                             const KernelBuffers &kb,
                             const ScalarBindings &scalars, const ValidGrid &grid,
                             RunAccounting *timedCounts = nullptr) {
  @autoreleasepool {
    const auto w0 = Clock::now();
    id<MTLCommandBuffer> cb = [queue commandBuffer];
    if (!cb) {
      return DispatchError{"commandBuffer_nil"};
    }
    id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
    if (!enc) {
      return DispatchError{"computeCommandEncoder_nil"};
    }
    [enc setComputePipelineState:pso];
    bindKernelArgs(enc, kb, scalars);
    [enc dispatchThreadgroups:MTLSizeMake(grid.gX, grid.gY, grid.gZ)
        threadsPerThreadgroup:MTLSizeMake(grid.bX, grid.bY, grid.bZ)];
    [enc endEncoding];
    if (timedCounts) ++timedCounts->cmdBufs;
    [cb commit];
    if (timedCounts) ++timedCounts->cpuWaits;
    [cb waitUntilCompleted];
    const auto w1 = Clock::now();

    if (cb.status != MTLCommandBufferStatusCompleted) {
      return DispatchError{formatCmdBufError(cb)};
    }
    DispatchTiming t;
    t.wallMs = std::chrono::duration<double, std::milli>(w1 - w0).count();
    const double gpuStart = cb.GPUStartTime;
    const double gpuEnd = cb.GPUEndTime;
    if (gpuStart > 0.0 && gpuEnd >= gpuStart) {
      t.gpuMs = (gpuEnd - gpuStart) * 1000.0;
    }
    return t;
  }
}

OracleMetrics runOracle(const ManifestRow &row, const KernelBuffers &kb) {
  switch (row.kind) {
    case KernelKind::Dense:
      return verifyDenseMatmul(row, [kb.slots[0] contents], [kb.slots[1] contents],
                               [kb.slots[2] contents], DenseOracleMode::Fp64Ref,
                               RhsLayout::RowMajorKN);
    case KernelKind::DenseF16Acc:
      return verifyDenseMatmul(row, [kb.slots[0] contents], [kb.slots[1] contents],
                               [kb.slots[2] contents], DenseOracleMode::Fp16AccRef,
                               RhsLayout::RowMajorKN);
    case KernelKind::DenseExact:
      return verifyDenseMatmul(row, [kb.slots[0] contents], [kb.slots[1] contents],
                               [kb.slots[2] contents], DenseOracleMode::ExactF32Seq,
                               RhsLayout::RowMajorKN);
    case KernelKind::DenseBT:
      return verifyDenseMatmul(row, [kb.slots[0] contents], [kb.slots[1] contents],
                               [kb.slots[2] contents], DenseOracleMode::Fp64Ref,
                               RhsLayout::TransNK);
    case KernelKind::F16AccOverflow:
      return verifyF16AccOverflow(row, [kb.slots[2] contents], false);
    case KernelKind::F16AccOverflowWidened:
      return verifyF16AccOverflow(row, [kb.slots[2] contents], true);
    case KernelKind::PackBlk64:
      return verifyPackBlk64(row, [kb.slots[0] contents], [kb.slots[1] contents]);
    case KernelKind::DenseBlk64:
      return verifyDenseMatmul(row, [kb.slots[0] contents], [kb.slots[1] contents],
                               [kb.slots[2] contents], DenseOracleMode::Fp64Ref,
                               RhsLayout::BlockedN64);
    case KernelKind::DenseBf16ViaF16:
      return verifyDenseMatmul(row, [kb.slots[0] contents], [kb.slots[1] contents],
                               [kb.slots[2] contents], DenseOracleMode::Bf16ViaF16,
                               RhsLayout::RowMajorKN);
    case KernelKind::GeGlu:
      return verifyGeGlu(row, [kb.slots[0] contents], [kb.slots[1] contents]);
    case KernelKind::GateUpGeGluFused:
      return verifyGateUpGeGluFused(row, [kb.slots[0] contents], [kb.slots[1] contents],
                                    [kb.slots[2] contents], RhsLayout::RowMajorKN, kGeluCoeffStd);
    case KernelKind::GateUpGeGluFusedBT:
      return verifyGateUpGeGluFused(row, [kb.slots[0] contents], [kb.slots[1] contents],
                                    [kb.slots[2] contents], RhsLayout::TransNK, kGeluCoeffStd);
    case KernelKind::GateUpBadConst:
      return verifyGateUpGeGluFused(row, [kb.slots[0] contents], [kb.slots[1] contents],
                                    [kb.slots[2] contents], RhsLayout::RowMajorKN, kGeluCoeffBad);
    case KernelKind::Softmax:
    case KernelKind::SoftmaxStrict:
      return verifySoftmax(row, [kb.slots[0] contents], [kb.slots[1] contents]);
    case KernelKind::SoftmaxTemp:
      return verifySoftmax(row, [kb.slots[0] contents], [kb.slots[1] contents], kSoftmaxTempInvTemp);
    case KernelKind::SoftmaxAux:
      return verifySoftmax(row, [kb.slots[0] contents], [kb.slots[1] contents],
                           1.0f, [kb.slots[2] contents]);
    case KernelKind::RowSum:
      return verifyRowSum(row, [kb.slots[0] contents], [kb.slots[1] contents]);
    case KernelKind::RowSumStrict:
      return verifyRowSumStrict(row, [kb.slots[0] contents], [kb.slots[1] contents]);
    case KernelKind::RowSumI64:
      return verifyRowSumI64(row, [kb.slots[0] contents], [kb.slots[1] contents]);
    case KernelKind::RowSumBF16:
      return verifyRowSumBF16(row, [kb.slots[0] contents], [kb.slots[1] contents]);
    case KernelKind::VocabOnline:
      return verifyVocabOnline(row, [kb.slots[0] contents], [kb.slots[1] contents],
                               [kb.slots[2] contents], [kb.slots[3] contents]);
    case KernelKind::VocabFusedS1:
    case KernelKind::VocabFusedS1Masked:
      return verifyVocabFusedPipeline(
          row, [kb.slots[0] contents], [kb.slots[1] contents],
          kb.slots[8] ? static_cast<const int32_t *>([kb.slots[8] contents]) : nullptr,
          vocabFusedInvTemp(row), kVocabSoftcap,
          static_cast<const float *>([kb.s2Out[0] contents]),
          static_cast<const float *>([kb.s2Out[1] contents]),
          static_cast<const float *>([kb.s2Out[2] contents]),
          static_cast<const int32_t *>([kb.s2Out[3] contents]));
    case KernelKind::VocabFusedS2:
      return verifyVocabFusedS2(
          row,
          static_cast<const float *>([kb.slots[0] contents]),
          static_cast<const float *>([kb.slots[1] contents]),
          static_cast<const float *>([kb.slots[2] contents]),
          static_cast<const int32_t *>([kb.slots[3] contents]),
          static_cast<const float *>([kb.slots[4] contents]),
          static_cast<const float *>([kb.slots[5] contents]),
          static_cast<const float *>([kb.slots[6] contents]),
          static_cast<const int32_t *>([kb.slots[7] contents]));
    case KernelKind::ScSparseTop64:
      return verifyScSparseTop64(
          row,
          static_cast<const int32_t *>([kb.slots[0] contents]),
          static_cast<const float *>([kb.slots[1] contents]),
          [kb.slots[2] contents],
          [kb.slots[3] contents]);
    case KernelKind::EmitOnly:
      return {};
  }
}

void recordResultMemory(KernelResult &res, double beforeMiB, double &peakMiB) {
  const PhysMemSample now = samplePhysFootprint();
  peakMiB = std::max(peakMiB, now.curMiB);
  res.physFootprintMiB = now.curMiB;
  res.peakPhysMiB = peakMiB;
  res.deltaPhysMiB = std::max(0.0, peakMiB - beforeMiB);
}

KernelResult executeVocabFusedPipeline(
    id<MTLCommandQueue> queue,
    id<MTLComputePipelineState> psoS1, id<MTLComputePipelineState> psoS2,
    const ManifestRow &row, const KernelBuffers &kb,
    const ScalarBindings &scalarsS1, const ValidGrid &gridS1,
    const ScalarBindings &scalarsS2, const ValidGrid &gridS2,
    const std::string &label, const PacingConfig &pacing,
    double compileMs, const std::string &shaderMetaNote,
    uint64_t warmups, uint64_t runs, double beforeMiB, double &peakMiB) {
  KernelResult res = makeBaseResult(row, label, pacing);
  res.gridX = gridS1.gX; res.gridY = gridS1.gY; res.gridZ = gridS1.gZ;
  res.blockX = gridS1.bX; res.blockY = gridS1.bY; res.blockZ = gridS1.bZ;
  res.compileMs = compileMs;

  auto checkTg = [&](id<MTLComputePipelineState> pso, const ValidGrid &g, const char *stage) -> bool {
    const __uint128_t tgThreads = static_cast<__uint128_t>(g.bX) * g.bY * g.bZ;
    const uint64_t maxTg = static_cast<uint64_t>(pso.maxTotalThreadsPerThreadgroup);
    if (tgThreads > maxTg) {
      res.status = RunStatus::RuntimeFail;
      res.note = std::string(stage) + "_bad_launch(tgThreads=" +
                 std::to_string(static_cast<uint64_t>(tgThreads)) +
                 ",max=" + std::to_string(maxTg) + ")";
      recordResultMemory(res, beforeMiB, peakMiB);
      return false;
    }
    return true;
  };
  if (!checkTg(psoS1, gridS1, "s1") || !checkTg(psoS2, gridS2, "s2")) {
    return res;
  }

  // Zero-copy buffer view binding Stage-1 partials -> Stage-2 final outputs.
  KernelBuffers kbS2;
  kbS2.slots[0] = kb.slots[2];
  kbS2.slots[1] = kb.slots[3];
  kbS2.slots[2] = kb.slots[4];
  kbS2.slots[3] = kb.slots[5];
  kbS2.slots[4] = kb.s2Out[0];
  kbS2.slots[5] = kb.s2Out[1];
  kbS2.slots[6] = kb.s2Out[2];
  kbS2.slots[7] = kb.s2Out[3];

  // Dedicated 2-dispatch verification on freshly poisoned partials & outputs.
  poisonOutputs(row, kb);
  const DispatchOutcome v1 = dispatchOnce(queue, psoS1, kb, scalarsS1, gridS1);
  if (const auto *err = std::get_if<DispatchError>(&v1)) {
    res.status = RunStatus::RuntimeFail;
    res.counts.failedRuns = 1u;
    res.note = appendMetaNote("s1_verify:" + err->errMsg, shaderMetaNote);
    recordResultMemory(res, beforeMiB, peakMiB);
    return res;
  }
  const DispatchOutcome v2 = dispatchOnce(queue, psoS2, kbS2, scalarsS2, gridS2);
  peakMiB = std::max(peakMiB, samplePhysFootprint().curMiB);
  if (const auto *err = std::get_if<DispatchError>(&v2)) {
    res.status = RunStatus::RuntimeFail;
    res.counts.failedRuns = 1u;
    res.note = appendMetaNote("s2_verify:" + err->errMsg, shaderMetaNote);
    recordResultMemory(res, beforeMiB, peakMiB);
    return res;
  }

  const OracleMetrics om = runOracle(row, kb);
  res.maxAbsErr = om.maxAbsErr;
  res.relL2Err = om.relL2Err;
  res.nanInfCount = om.nanInfCount;
  res.verifiedElems = om.verifiedElems;
  res.status = om.passed ? RunStatus::Pass : RunStatus::Fail;
  res.note = om.note;
  pacing.sleepBetweenRuns();

  // Warmup Stage-1 + Stage-2 runs; stop immediately on any device error.
  for (uint64_t w = 0; w < warmups; ++w) {
    const DispatchOutcome d1 = dispatchOnce(queue, psoS1, kb, scalarsS1, gridS1);
    if (const auto *err = std::get_if<DispatchError>(&d1)) {
      res.status = RunStatus::RuntimeFail;
      res.counts.failedRuns = 1u;
      res.note = appendMetaNote("s1_warmup_" + std::to_string(w) + "/" +
                                std::to_string(warmups) + ":" + err->errMsg,
                                shaderMetaNote);
      recordResultMemory(res, beforeMiB, peakMiB);
      return res;
    }
    const DispatchOutcome d2 = dispatchOnce(queue, psoS2, kbS2, scalarsS2, gridS2);
    if (const auto *err = std::get_if<DispatchError>(&d2)) {
      res.status = RunStatus::RuntimeFail;
      res.counts.failedRuns = 1u;
      res.note = appendMetaNote("s2_warmup_" + std::to_string(w) + "/" +
                                std::to_string(warmups) + ":" + err->errMsg,
                                shaderMetaNote);
      recordResultMemory(res, beforeMiB, peakMiB);
      return res;
    }
    ++res.counts.warmups;
    pacing.sleepBetweenRuns();
  }

  std::vector<double> s1WallMs;
  std::vector<double> s2WallMs;
  std::vector<double> totWallMs;
  std::vector<double> s1GpuMs;
  std::vector<double> s2GpuMs;
  std::vector<double> totGpuMs;
  s1WallMs.reserve(static_cast<size_t>(std::max<uint64_t>(1u, runs)));
  s2WallMs.reserve(static_cast<size_t>(std::max<uint64_t>(1u, runs)));
  totWallMs.reserve(static_cast<size_t>(std::max<uint64_t>(1u, runs)));
  s1GpuMs.reserve(static_cast<size_t>(std::max<uint64_t>(1u, runs)));
  s2GpuMs.reserve(static_cast<size_t>(std::max<uint64_t>(1u, runs)));
  totGpuMs.reserve(static_cast<size_t>(std::max<uint64_t>(1u, runs)));

  for (uint64_t r = 0; r < runs; ++r) {
    ++res.counts.startedRuns;
    const auto runW0 = Clock::now();
    const DispatchOutcome d1 = dispatchOnce(queue, psoS1, kb, scalarsS1, gridS1, &res.counts);
    if (const auto *err = std::get_if<DispatchError>(&d1)) {
      ++res.counts.failedRuns;
      res.status = RunStatus::RuntimeFail;
      res.timing = summarizeClocks(totWallMs, totGpuMs, res.counts.completedRuns);
      res.note = appendMetaNote("s1_run_" + std::to_string(r) + "/" +
                                std::to_string(runs) + ":" + err->errMsg,
                                shaderMetaNote);
      recordResultMemory(res, beforeMiB, peakMiB);
      return res;
    }
    const DispatchOutcome d2 = dispatchOnce(queue, psoS2, kbS2, scalarsS2, gridS2, &res.counts);
    if (const auto *err = std::get_if<DispatchError>(&d2)) {
      ++res.counts.failedRuns;
      res.status = RunStatus::RuntimeFail;
      res.timing = summarizeClocks(totWallMs, totGpuMs, res.counts.completedRuns);
      res.note = appendMetaNote("s2_run_" + std::to_string(r) + "/" +
                                std::to_string(runs) + ":" + err->errMsg,
                                shaderMetaNote);
      recordResultMemory(res, beforeMiB, peakMiB);
      return res;
    }
    const auto runW1 = Clock::now();
    ++res.counts.completedRuns;

    const auto &t1 = std::get<DispatchTiming>(d1);
    const auto &t2 = std::get<DispatchTiming>(d2);
    const double runWallMs = std::chrono::duration<double, std::milli>(runW1 - runW0).count();
    s1WallMs.push_back(t1.wallMs);
    s2WallMs.push_back(t2.wallMs);
    totWallMs.push_back(runWallMs);
    if (t1.gpuMs && t2.gpuMs) {
      s1GpuMs.push_back(*t1.gpuMs);
      s2GpuMs.push_back(*t2.gpuMs);
      totGpuMs.push_back(*t1.gpuMs + *t2.gpuMs);
    }
    pacing.sleepBetweenRuns();
  }

  res.timing = summarizeClocks(totWallMs, totGpuMs, res.counts.completedRuns);
  computeThroughput(res);

  const double s1WallP50 = percentile(s1WallMs, 0.50);
  const double s2WallP50 = percentile(s2WallMs, 0.50);
  const double scratchKiB = static_cast<double>(row.M * kb.numChunks * 16u) / 1024.0;
  const double logitsKiB = static_cast<double>(row.M * row.N * 4u) / 1024.0;
  std::ostringstream noteOs;
  if (!res.note.empty()) noteOs << res.note << ";";
  noteOs << "s1_wall_ms=" << std::fixed << std::setprecision(3) << s1WallP50
         << ",s2_wall_ms=" << std::fixed << std::setprecision(3) << s2WallP50
         << ",total_wall_ms=" << std::fixed << std::setprecision(3)
         << (res.timing.wallP50Ms ? *res.timing.wallP50Ms : 0.0);
  if (totGpuMs.size() == static_cast<size_t>(res.counts.completedRuns) && !totGpuMs.empty()) {
    noteOs << ",s1_gpu_ms=" << std::fixed << std::setprecision(3) << percentile(s1GpuMs, 0.50)
           << ",s2_gpu_ms=" << std::fixed << std::setprecision(3) << percentile(s2GpuMs, 0.50)
           << ",total_gpu_ms=" << std::fixed << std::setprecision(3) << *res.timing.gpuP50Ms;
  }
  noteOs << ",scratch_kib=" << std::fixed << std::setprecision(1) << scratchKiB
         << ",logits_kib=" << std::fixed << std::setprecision(1) << logitsKiB;
  res.note = appendMetaNote(noteOs.str(), shaderMetaNote);

  recordResultMemory(res, beforeMiB, peakMiB);
  return res;
}

KernelResult executeKernel(
    id<MTLCommandQueue> queue, id<MTLComputePipelineState> pso,
    const ManifestRow &row, const KernelBuffers &kb, const ScalarBindings &scalars,
    const std::string &label, const PacingConfig &pacing, const ValidGrid &grid,
    double compileMs, const std::string &shaderMetaNote, uint64_t warmups, uint64_t runs,
    double beforeMiB, double &peakMiB,
    PackTimingCache &packCache) {
  KernelResult res = makeBaseResult(row, label, pacing);
  res.gridX = grid.gX; res.gridY = grid.gY; res.gridZ = grid.gZ;
  res.blockX = grid.bX; res.blockY = grid.bY; res.blockZ = grid.bZ;
  res.compileMs = compileMs;

  const __uint128_t tgThreads =
      static_cast<__uint128_t>(grid.bX) * grid.bY * grid.bZ;
  const uint64_t maxTg = static_cast<uint64_t>(pso.maxTotalThreadsPerThreadgroup);
  if (tgThreads > maxTg) {
    res.status = RunStatus::RuntimeFail;
    res.note = "bad_launch(tgThreads=" + std::to_string(static_cast<uint64_t>(tgThreads)) +
               ",max=" + std::to_string(maxTg) + ")";
    recordResultMemory(res, beforeMiB, peakMiB);
    return res;
  }

  // Dedicated verification dispatch on freshly poisoned outputs.
  poisonOutputs(row, kb);
  const DispatchOutcome verifyDisp = dispatchOnce(queue, pso, kb, scalars, grid);
  peakMiB = std::max(peakMiB, samplePhysFootprint().curMiB);
  if (const auto *err = std::get_if<DispatchError>(&verifyDisp)) {
    res.status = RunStatus::RuntimeFail;
    res.counts.failedRuns = 1u;
    res.note = appendMetaNote("verify:" + err->errMsg, shaderMetaNote);
    recordResultMemory(res, beforeMiB, peakMiB);
    return res;
  }

  const OracleMetrics om = runOracle(row, kb);
  res.maxAbsErr = om.maxAbsErr;
  res.relL2Err = om.relL2Err;
  res.nanInfCount = om.nanInfCount;
  res.verifiedElems = om.verifiedElems;
  res.status = om.passed ? RunStatus::Pass : RunStatus::Fail;
  res.note = om.note;
  pacing.sleepBetweenRuns();

  // Warmups; stop immediately on any device error.
  for (uint64_t w = 0; w < warmups; ++w) {
    const DispatchOutcome d = dispatchOnce(queue, pso, kb, scalars, grid);
    if (const auto *err = std::get_if<DispatchError>(&d)) {
      res.status = RunStatus::RuntimeFail;
      res.counts.failedRuns = 1u;
      res.note = appendMetaNote("warmup_" + std::to_string(w) + "/" +
                                std::to_string(warmups) + ":" + err->errMsg,
                                shaderMetaNote);
      recordResultMemory(res, beforeMiB, peakMiB);
      return res;
    }
    ++res.counts.warmups;
    pacing.sleepBetweenRuns();
  }

  std::vector<double> wallTimesMs;
  std::vector<double> gpuTimesMs;
  wallTimesMs.reserve(static_cast<size_t>(std::max<uint64_t>(1u, runs)));
  gpuTimesMs.reserve(static_cast<size_t>(std::max<uint64_t>(1u, runs)));
  for (uint64_t r = 0; r < runs; ++r) {
    ++res.counts.startedRuns;
    const DispatchOutcome d = dispatchOnce(queue, pso, kb, scalars, grid, &res.counts);
    if (const auto *err = std::get_if<DispatchError>(&d)) {
      ++res.counts.failedRuns;
      res.status = RunStatus::RuntimeFail;
      res.timing = summarizeClocks(wallTimesMs, gpuTimesMs, res.counts.completedRuns);
      res.note = appendMetaNote("run_" + std::to_string(r) + "/" +
                                std::to_string(runs) + ":" + err->errMsg,
                                shaderMetaNote);
      recordResultMemory(res, beforeMiB, peakMiB);
      return res;
    }
    const auto &t = std::get<DispatchTiming>(d);
    ++res.counts.completedRuns;
    wallTimesMs.push_back(t.wallMs);
    if (t.gpuMs) gpuTimesMs.push_back(*t.gpuMs);
    pacing.sleepBetweenRuns();
  }

  res.timing = summarizeClocks(wallTimesMs, gpuTimesMs, res.counts.completedRuns);
  computeThroughput(res);

  res.note = appendMetaNote(res.note, shaderMetaNote);

  if (row.kind == KernelKind::PackBlk64 && res.status == RunStatus::Pass && res.timing.wallP50Ms) {
    packCache.record(row.inTy, row.M, row.N, *res.timing.wallP50Ms);
  } else if (row.kind == KernelKind::DenseBlk64) {
    res.note = formatDenseBlk64Note(row.inTy, row.N, row.K, packCache, res.note);
  }

  recordResultMemory(res, beforeMiB, peakMiB);
  return res;
}

void runManifestRow(id<MTLDevice> dev, id<MTLCommandQueue> queue,
                    const ManifestRow &row, const std::string &label,
                    const PacingConfig &pacing,
                    const std::filesystem::path &manifestDir,
                    const ManifestRow *s2RowOrNull,
                    Stage2PipelineCache &s2Cache,
                    PackTimingCache &packCache,
                    uint64_t warmups, uint64_t runs,
                    std::vector<KernelResult> &allResults,
                    double &globalPeakMiB) {
  const std::filesystem::path metalPath = resolveMetalPath(manifestDir, row.metalFile);
  if (row.kind == KernelKind::EmitOnly) {
    KernelResult r = inspectEmitOnly(row, label, pacing, metalPath);
    globalPeakMiB = std::max(globalPeakMiB, r.peakPhysMiB);
    allResults.push_back(std::move(r));
    return;
  }

  // Isolate shader compilation, PSO, and large MTLBuffers inside a dedicated
  // @autoreleasepool so multi-GB buffers (e.g. vocab_lmhead) release before the
  // next kernel allocates.
  @autoreleasepool {
    const PhysMemSample before = samplePhysFootprint();
    double localPeakMiB = before.curMiB;
    globalPeakMiB = std::max(globalPeakMiB, before.lifetimePeakMiB);

    auto makeFail = [&](RunStatus st, double compileMs, const std::string &msg,
                        bool zeroSubmittedGrid = false) {
      KernelResult res = makeBaseResult(row, label, pacing);
      if (zeroSubmittedGrid) {
        res.gridX = 0; res.gridY = 0; res.gridZ = 0;
      }
      res.status = st;
      res.compileMs = compileMs;
      const PhysMemSample now = samplePhysFootprint();
      localPeakMiB = std::max(localPeakMiB, now.curMiB);
      globalPeakMiB = std::max({globalPeakMiB, localPeakMiB, now.lifetimePeakMiB});
      res.physFootprintMiB = now.curMiB;
      res.peakPhysMiB = localPeakMiB;
      res.deltaPhysMiB = std::max(0.0, localPeakMiB - before.curMiB);
      res.note = sanitizeOneLine(msg);
      return res;
    };

    const CompiledShader cs = compileMetalShader(
        dev, metalPath, row.name, kindInfo(row.kind).expectedMaxSlot, label);
    if (!cs.pso) {
      allResults.push_back(makeFail(cs.failStatus, cs.compileMs, cs.errMsg));
      return;
    }

    // Evaluate production launch geometry strictly from manifest launch rules
    // and declared runtime scalar parameters — zero geometry overrides.
    const ScalarBindings scalars = buildRuntimeScalars(row);
    const LaunchEval launch = evalLaunchGrid(
        row.launchRules, row.blockX, row.blockY, row.blockZ, scalars);

    std::visit(
        Overloaded{
            [&](const LaunchError &err) {
              const std::string msg = err.detail.empty()
                  ? std::string(launchErrorName(err.kind))
                  : (std::string(launchErrorName(err.kind)) + ":" + err.detail);
              allResults.push_back(makeFail(RunStatus::RuntimeFail, cs.compileMs, msg, true));
            },
            [&](const EmptyNoOp &noop) {
              KernelResult res = makeBaseResult(row, label, pacing);
              res.gridX = 0; res.gridY = 0; res.gridZ = 0;
              res.blockX = noop.bX; res.blockY = noop.bY; res.blockZ = noop.bZ;
              res.compileMs = cs.compileMs;
              res.status = RunStatus::Pass;
              res.timing.wallP50Ms = 0.0;
              res.timing.wallP95Ms = 0.0;
              res.note = "empty_noop";
              const PhysMemSample now = samplePhysFootprint();
              localPeakMiB = std::max(localPeakMiB, now.curMiB);
              globalPeakMiB = std::max({globalPeakMiB, localPeakMiB, now.lifetimePeakMiB});
              res.physFootprintMiB = now.curMiB;
              res.peakPhysMiB = localPeakMiB;
              res.deltaPhysMiB = std::max(0.0, localPeakMiB - before.curMiB);
              allResults.push_back(std::move(res));
            },
            [&](const ValidGrid &grid) {
              if (isVocabFusedS1Kind(row.kind)) {
                const CompiledShader &s2Cs =
                    s2Cache.getOrCompile(dev, manifestDir, s2RowOrNull, label);
                if (!s2Cs.pso) {
                  allResults.push_back(makeFail(
                      s2Cs.failStatus, cs.compileMs + s2Cs.compileMs,
                      "stage2:" + s2Cs.errMsg));
                  return;
                }
                const uint64_t numChunks = grid.gX;
                ScalarBindings s2Scalars;
                s2Scalars.push(8u, static_cast<int64_t>(row.M));
                s2Scalars.push(9u, static_cast<int64_t>(numChunks));
                const LaunchEval s2Launch = evalLaunchGrid(
                    s2Cache.launchRules, s2Cache.blockX, s2Cache.blockY, s2Cache.blockZ, s2Scalars);
                const auto *s2Grid = std::get_if<ValidGrid>(&s2Launch);
                if (!s2Grid) {
                  std::string msg = "stage2_invalid_launch";
                  if (const auto *le = std::get_if<LaunchError>(&s2Launch)) {
                    msg = "stage2_" + std::string(launchErrorName(le->kind)) + ":" + le->detail;
                  }
                  allResults.push_back(makeFail(RunStatus::RuntimeFail, cs.compileMs, msg));
                  return;
                }
                KernelBuffers kb = allocateAndPopulate(dev, row, numChunks);
                localPeakMiB = std::max(localPeakMiB, samplePhysFootprint().curMiB);
                if (!kb.errMsg.empty()) {
                  allResults.push_back(makeFail(RunStatus::RuntimeFail, cs.compileMs, kb.errMsg));
                  return;
                }
                KernelResult res = executeVocabFusedPipeline(
                    queue, cs.pso, s2Cs.pso, row, kb,
                    scalars, grid, s2Scalars, *s2Grid,
                    label, pacing, cs.compileMs, cs.metaNote, warmups, runs, before.curMiB, localPeakMiB);
                globalPeakMiB = std::max({globalPeakMiB, localPeakMiB, samplePhysFootprint().lifetimePeakMiB});
                allResults.push_back(std::move(res));
                return;
              }

              KernelBuffers kb = allocateAndPopulate(dev, row, 0u);
              localPeakMiB = std::max(localPeakMiB, samplePhysFootprint().curMiB);
              if (!kb.errMsg.empty()) {
                allResults.push_back(makeFail(RunStatus::RuntimeFail, cs.compileMs, kb.errMsg));
                return;
              }
              KernelResult res = executeKernel(
                  queue, cs.pso, row, kb, scalars, label, pacing, grid,
                  cs.compileMs, cs.metaNote, warmups, runs, before.curMiB, localPeakMiB, packCache);
              globalPeakMiB = std::max({globalPeakMiB, localPeakMiB, samplePhysFootprint().lifetimePeakMiB});
              allResults.push_back(std::move(res));
            },
        },
        launch);
  }
}

// ---------------------------------------------------------------------------
// 8b. Rotated 14-Step > 48 MiB SLC Cold-DRAM Sustained Benchmark Mode
// ---------------------------------------------------------------------------

enum class PrecisionContract : uint8_t {
  StrictF32,
  StrictBf16,
  Fp16F32Acc,
  Bf16ViaFp16,
};

struct ContractSpec {
  PrecisionContract id;
  const char *contractName;
  const char *manifestName;
};

constexpr ContractSpec kSustained14Contracts[] = {
  {PrecisionContract::StrictF32,   "strict_f32",    "dense_256x2816x2816_f32"},
  {PrecisionContract::StrictBf16,  "strict_bf16",   "dense_256x2816x2816_bf16_f32"},
  {PrecisionContract::Fp16F32Acc,  "fp16_f32acc",   "dense_256x2816x2816_f16_f32"},
  {PrecisionContract::Bf16ViaFp16, "bf16_via_fp16", "dense_bf16_via_fp16_256x2816x2816"},
};

struct Sustained14Result {
  std::string order;
  std::string contract;
  std::string pacingMode = "continuous";
  RunStatus status = RunStatus::RuntimeFail;
  RunAccounting counts;
  double ringMiB = 0.0;
  std::optional<double> step0WallMs;
  std::optional<double> step13WallMs;
  std::optional<double> step0GpuMs;
  std::optional<double> step13GpuMs;
  ClockSummary timing;
  double tflops = 0.0;
  double physFootprintMiB = 0.0;
  double peakPhysMiB = 0.0;
  std::string note;
};

// Fast per-slot deterministic page-touching weight fill guaranteeing every ring
// slot faults distinct non-zero physical DRAM pages without identical-page dedup.
void fillColdRingSlot(void *buf, DType dt, uint64_t count, float halfRange, uint32_t seed) {
  uint32_t s = seed ? seed : 0x9E3779B9u;
  constexpr float kInv2p31 = 1.0f / 2147483648.0f;
  const float scale = halfRange * kInv2p31;
  auto nextF32 = [&]() -> float {
    s ^= s << 13u;
    s ^= s >> 17u;
    s ^= s << 5u;
    return static_cast<float>(static_cast<int32_t>(s)) * scale;
  };
  switch (dt) {
    case DType::F32: {
      auto *p = static_cast<float *>(buf);
      for (uint64_t i = 0; i < count; ++i) p[i] = nextF32();
      break;
    }
    case DType::F16: {
      auto *p = static_cast<uint16_t *>(buf);
      for (uint64_t i = 0; i < count; ++i) p[i] = f32ToF16(nextF32());
      break;
    }
    case DType::BF16: {
      auto *p = static_cast<uint16_t *>(buf);
      for (uint64_t i = 0; i < count; ++i) p[i] = f32ToBf16(nextF32());
      break;
    }
    case DType::I64: {
      auto *p = static_cast<int64_t *>(buf);
      for (uint64_t i = 0; i < count; ++i) p[i] = static_cast<int64_t>(nextF32());
      break;
    }
  }
}

const ManifestRow *findSustainedContractRow(const std::vector<ManifestRow> &rows,
                                            const ContractSpec &cs) {
  for (const auto &r : rows) {
    if (r.name == cs.manifestName) return &r;
  }
  if (cs.id == PrecisionContract::Bf16ViaFp16) {
    for (const auto &r : rows) {
      if (r.kind == KernelKind::DenseBf16ViaF16 &&
          r.M == 256u && r.N == 2816u && r.K == 2816u) {
        return &r;
      }
    }
  }
  return nullptr;
}

Sustained14Result runOneSustained14Contract(id<MTLDevice> dev, id<MTLCommandQueue> queue,
                                            const ManifestRow *row, const ContractSpec &cs,
                                            const std::string &orderName,
                                            const PacingConfig &pacing,
                                            const std::filesystem::path &manifestDir,
                                            const std::string &label) {
  constexpr size_t kRingSlots = 16u;
  constexpr size_t kSteps = 14u;
  Sustained14Result sr;
  sr.order = orderName;
  sr.contract = cs.contractName;
  sr.pacingMode = pacing.label();

  if (row == nullptr) {
    sr.note = std::string("missing_manifest_row:") + cs.manifestName;
    const PhysMemSample pm = samplePhysFootprint();
    sr.physFootprintMiB = pm.curMiB;
    sr.peakPhysMiB = pm.curMiB;
    return sr;
  }

  @autoreleasepool {
    double localPeakMiB = samplePhysFootprint().curMiB;
    auto recordMem = [&]() {
      const PhysMemSample pm = samplePhysFootprint();
      localPeakMiB = std::max(localPeakMiB, pm.curMiB);
      sr.physFootprintMiB = pm.curMiB;
      sr.peakPhysMiB = localPeakMiB;
    };

    const std::filesystem::path metalPath = resolveMetalPath(manifestDir, row->metalFile);
    const CompiledShader compiled = compileMetalShader(
        dev, metalPath, row->name, kindInfo(row->kind).expectedMaxSlot, label);
    if (!compiled.pso) {
      sr.status = compiled.failStatus;
      sr.note = "compile_fail:" + compiled.errMsg;
      recordMem();
      return sr;
    }

    const ScalarBindings scalars = buildRuntimeScalars(*row);
    const LaunchEval launch = evalLaunchGrid(
        row->launchRules, row->blockX, row->blockY, row->blockZ, scalars);
    const auto *grid = std::get_if<ValidGrid>(&launch);
    if (!grid) {
      sr.note = "invalid_launch_grid";
      recordMem();
      return sr;
    }

    const uint64_t inB = dtypeInfo(row->inTy).elemBytes;
    const uint64_t outB = dtypeInfo(row->outTy).elemBytes;
    const uint64_t bElems = row->K * row->N;
    const uint64_t bBytes = bElems * inB;
    sr.ringMiB = static_cast<double>(kRingSlots * bBytes) / (1024.0 * 1024.0);

    std::string allocErr;
    id<MTLBuffer> bufA = allocSharedBuf(dev, row->M * row->K * inB, allocErr);
    id<MTLBuffer> bufC = bufA ? allocSharedBuf(dev, row->M * row->N * outB, allocErr) : nil;
    if (!bufA || !bufC) {
      sr.note = allocErr;
      recordMem();
      return sr;
    }

    const float invSqrtK = 1.0f / std::sqrt(static_cast<float>(std::max<uint64_t>(1u, row->K)));
    fillColdRingSlot([bufA contents], row->inTy, row->M * row->K, 1.0f, 0x12345678u);
    fillPoison([bufC contents], row->outTy, row->M * row->N);

    std::vector<id<MTLBuffer>> ringB(kRingSlots, nil);
    for (size_t s = 0; s < kRingSlots; ++s) {
      ringB[s] = allocSharedBuf(dev, bBytes, allocErr);
      if (!ringB[s]) {
        sr.note = "ring_slot_" + std::to_string(s) + ":" + allocErr;
        recordMem();
        return sr;
      }
      fillColdRingSlot([ringB[s] contents], row->inTy, bElems, invSqrtK,
                       0x9E3779B9u * static_cast<uint32_t>(s + 1u));
    }
    localPeakMiB = std::max(localPeakMiB, samplePhysFootprint().curMiB);

    // Single untimed PSO-residency warmup on slot 15 (slots 0..14 remain cold).
    {
      KernelBuffers warmKb;
      warmKb.slots[0] = bufA;
      warmKb.slots[1] = ringB[kRingSlots - 1u];
      warmKb.slots[2] = bufC;
      const DispatchOutcome wd = dispatchOnce(queue, compiled.pso, warmKb, scalars, *grid);
      if (const auto *err = std::get_if<DispatchError>(&wd)) {
        sr.counts.failedRuns = 1u;
        sr.note = "warmup:" + err->errMsg;
        recordMem();
        return sr;
      }
      sr.counts.warmups = 1u;
      pacing.sleepBetweenRuns();
    }

    // 14 back-to-back sustained steps; each step sweeps all 16 distinct layers
    // in rotated slot order so zero weight matrices remain resident in 48 MiB SLC.
    std::vector<double> stepWallMs;
    std::vector<double> stepGpuMs;
    stepWallMs.reserve(kSteps);
    stepGpuMs.reserve(kSteps);
    for (size_t step = 0; step < kSteps; ++step) {
      ++sr.counts.startedRuns;
      bool stepFailed = false;
      @autoreleasepool {
        const auto w0 = Clock::now();
        id<MTLCommandBuffer> cb = [queue commandBuffer];
        if (!cb) {
          ++sr.counts.failedRuns;
          sr.note = "step_" + std::to_string(step) + ":commandBuffer_nil";
          stepFailed = true;
        } else {
          id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
          if (!enc) {
            ++sr.counts.failedRuns;
            sr.note = "step_" + std::to_string(step) + ":computeCommandEncoder_nil";
            stepFailed = true;
          } else {
            [enc setComputePipelineState:compiled.pso];
            [enc setBuffer:bufA offset:0 atIndex:0];
            [enc setBuffer:bufC offset:0 atIndex:2];
            for (size_t layer = 0; layer < kRingSlots; ++layer) {
              const size_t slot = (layer + step) % kRingSlots;
              [enc setBuffer:ringB[slot] offset:0 atIndex:1];
              [enc dispatchThreadgroups:MTLSizeMake(grid->gX, grid->gY, grid->gZ)
                  threadsPerThreadgroup:MTLSizeMake(grid->bX, grid->bY, grid->bZ)];
            }
            [enc endEncoding];
            ++sr.counts.cmdBufs;
            [cb commit];
            ++sr.counts.cpuWaits;
            [cb waitUntilCompleted];
            const auto w1 = Clock::now();

            if (cb.status != MTLCommandBufferStatusCompleted) {
              ++sr.counts.failedRuns;
              sr.note = "step_" + std::to_string(step) + ":" + formatCmdBufError(cb);
              stepFailed = true;
            } else {
              ++sr.counts.completedRuns;
              const double wallMs = std::chrono::duration<double, std::milli>(w1 - w0).count();
              stepWallMs.push_back(wallMs);
              const double gpuStart = cb.GPUStartTime;
              const double gpuEnd = cb.GPUEndTime;
              if (gpuStart > 0.0 && gpuEnd >= gpuStart) {
                stepGpuMs.push_back((gpuEnd - gpuStart) * 1000.0);
              }
            }
          }
        }
      }
      localPeakMiB = std::max(localPeakMiB, samplePhysFootprint().curMiB);
      if (stepFailed) {
        if (!stepWallMs.empty()) sr.step0WallMs = stepWallMs.front();
        if (!stepGpuMs.empty() && stepGpuMs.size() == stepWallMs.size()) {
          sr.step0GpuMs = stepGpuMs.front();
        }
        sr.timing = summarizeClocks(stepWallMs, stepGpuMs, sr.counts.completedRuns);
        recordMem();
        return sr;
      }
      pacing.sleepBetweenRuns();
    }

    sr.step0WallMs = stepWallMs.front();
    sr.step13WallMs = stepWallMs.back();
    if (stepGpuMs.size() == kSteps) {
      sr.step0GpuMs = stepGpuMs.front();
      sr.step13GpuMs = stepGpuMs.back();
    }
    sr.timing = summarizeClocks(stepWallMs, stepGpuMs, sr.counts.completedRuns);
    const double stepFlops =
        static_cast<double>(kRingSlots) * 2.0 *
        static_cast<double>(row->M) * static_cast<double>(row->N) * static_cast<double>(row->K);
    sr.tflops = (sr.timing.wallP50Ms && *sr.timing.wallP50Ms > 0.0)
        ? (stepFlops / (*sr.timing.wallP50Ms * 1e9))
        : 0.0;
    sr.status = RunStatus::Pass;
    recordMem();
  }
  return sr;
}

bool runSustained14Benchmark(id<MTLDevice> dev, id<MTLCommandQueue> queue,
                             const std::vector<ManifestRow> &rows,
                             const std::filesystem::path &manifestDir,
                             const std::string &label,
                             const PacingConfig &pacing,
                             const std::string &gpuName,
                             const std::filesystem::path &tsvOutPath) {
  constexpr size_t kForwardIdx[4] = {0u, 1u, 2u, 3u};
  constexpr size_t kReverseIdx[4] = {3u, 2u, 1u, 0u};

  std::vector<Sustained14Result> out;
  out.reserve(8u);
  bool allOk = true;

  for (size_t idx : kForwardIdx) {
    const auto &cs = kSustained14Contracts[idx];
    const ManifestRow *mr = findSustainedContractRow(rows, cs);
    Sustained14Result sr = runOneSustained14Contract(
        dev, queue, mr, cs, "forward", pacing, manifestDir, label);
    if (sr.status != RunStatus::Pass) allOk = false;
    out.push_back(std::move(sr));
  }
  for (size_t idx : kReverseIdx) {
    const auto &cs = kSustained14Contracts[idx];
    const ManifestRow *mr = findSustainedContractRow(rows, cs);
    Sustained14Result sr = runOneSustained14Contract(
        dev, queue, mr, cs, "reversed", pacing, manifestDir, label);
    if (sr.status != RunStatus::Pass) allOk = false;
    out.push_back(std::move(sr));
  }

  std::ofstream ofs(tsvOutPath);
  if (!ofs) {
    std::cerr << "runner: fatal: cannot write sustained-14 TSV: " << tsvOutPath << "\n";
    std::exit(2);
  }
  ofs << "order\tcontract\tpacing_mode\tstatus\twarmups\tstarted_runs\tcompleted_runs\t"
         "failed_runs\tcmd_bufs\tcpu_waits\tring_mib\t"
         "step0_wall_ms\tstep13_wall_ms\twall_p50_ms\twall_p95_ms\t"
         "step0_gpu_ms\tstep13_gpu_ms\tgpu_p50_ms\tgpu_p95_ms\t"
         "tflops\tphys_footprint_mib\tpeak_phys_mib\tnote\n";
  for (const auto &r : out) {
    ofs << r.order << '\t' << r.contract << '\t' << r.pacingMode << '\t'
        << statusName(r.status) << '\t'
        << r.counts.warmups << '\t' << r.counts.startedRuns << '\t'
        << r.counts.completedRuns << '\t' << r.counts.failedRuns << '\t'
        << r.counts.cmdBufs << '\t' << r.counts.cpuWaits << '\t'
        << std::fixed << std::setprecision(1) << r.ringMiB << '\t'
        << formatOptMs(r.step0WallMs, 4) << '\t'
        << formatOptMs(r.step13WallMs, 4) << '\t'
        << formatOptMs(r.timing.wallP50Ms, 4) << '\t'
        << formatOptMs(r.timing.wallP95Ms, 4) << '\t'
        << formatOptMs(r.step0GpuMs, 4) << '\t'
        << formatOptMs(r.step13GpuMs, 4) << '\t'
        << formatOptMs(r.timing.gpuP50Ms, 4) << '\t'
        << formatOptMs(r.timing.gpuP95Ms, 4) << '\t'
        << std::fixed << std::setprecision(4) << r.tflops << '\t'
        << std::fixed << std::setprecision(1) << r.physFootprintMiB << '\t'
        << std::fixed << std::setprecision(1) << r.peakPhysMiB << '\t'
        << sanitizeOneLine(r.note) << '\n';
  }

  std::cout << "\n=== Rotated 14-Step >48 MiB SLC Cold-DRAM Sustained [" << label
            << "] | GPU: " << gpuName << " | pacing_mode=" << pacing.label()
            << " | 16 layers/step x 14 steps ===\n";
  if (pacing.mode == PacingConfig::Mode::Paced) {
    std::cout << "  NOTE: PACED EXPERIMENT (" << pacing.label()
              << ") — NOT continuous throughput.\n";
  }
  std::cout << std::left
            << std::setw(10) << "order"
            << std::setw(16) << "contract"
            << std::setw(13) << "status"
            << std::setw(8)  << "runs"
            << std::right
            << std::setw(9)  << "ring_mib"
            << std::setw(10) << "s0_wall"
            << std::setw(10) << "s13_wall"
            << std::setw(10) << "wall_p50"
            << std::setw(10) << "wall_p95"
            << std::setw(10) << "gpu_p50"
            << std::setw(10) << "gpu_p95"
            << std::setw(8)  << "tflops"
            << std::setw(10) << "phys_mib"
            << std::setw(10) << "peak_mib"
            << "\n";
  std::cout << std::string(144, '-') << "\n";
  for (const auto &r : out) {
    std::cout << std::left
              << std::setw(10) << r.order
              << std::setw(16) << r.contract
              << std::setw(13) << statusName(r.status)
              << std::setw(8)  << formatRunDenom(r.counts)
              << std::right
              << std::setw(9)  << std::fixed << std::setprecision(1) << r.ringMiB
              << std::setw(10) << formatOptMs(r.step0WallMs, 3)
              << std::setw(10) << formatOptMs(r.step13WallMs, 3)
              << std::setw(10) << formatOptMs(r.timing.wallP50Ms, 3)
              << std::setw(10) << formatOptMs(r.timing.wallP95Ms, 3)
              << std::setw(10) << formatOptMs(r.timing.gpuP50Ms, 3)
              << std::setw(10) << formatOptMs(r.timing.gpuP95Ms, 3)
              << std::setw(8)  << std::fixed << std::setprecision(2) << r.tflops
              << std::setw(10) << std::fixed << std::setprecision(1) << r.physFootprintMiB
              << std::setw(10) << std::fixed << std::setprecision(1) << r.peakPhysMiB;
    if (!r.note.empty()) {
      std::cout << "  [" << sanitizeOneLine(r.note, 96) << "]";
    }
    std::cout << "\n";
  }
  std::cout << std::string(144, '-') << "\n";
  return allOk;
}

// ---------------------------------------------------------------------------
// 9. TSV Writer & Formatted Console Report
// ---------------------------------------------------------------------------

void writeTsv(const std::filesystem::path &path, const std::vector<KernelResult> &results) {
  std::ofstream ofs(path);
  if (!ofs) {
    std::cerr << "runner: fatal: cannot write TSV: " << path << "\n";
    std::exit(2);
  }
  ofs << "label\tname\tvariant\tkind\tin_ty\tout_ty\tM\tN\tK\t"
         "launch_mode\tlaunch_rule\t"
         "gridX\tgridY\tgridZ\tblockX\tblockY\tblockZ\tsharedBytes\t"
         "usesMma\tusesWarp\ttileM\ttileN\ttileK\tpacing_mode\tstatus\tcompile_ms\t"
         "warmups\tstarted_runs\tcompleted_runs\tfailed_runs\tcmd_bufs\tcpu_waits\t"
         "wall_p50_ms\twall_p95_ms\tgpu_p50_ms\tgpu_p95_ms\t"
         "tflops\tgbps\tmax_abs_err\trel_l2_err\tnan_inf\t"
         "verified_elems\tphys_footprint_mib\tpeak_phys_mib\tdelta_phys_mib\tnote\n";
  for (const auto &r : results) {
    ofs << r.label << '\t' << r.name << "\tspec\t"
        << kindName(r.kind) << '\t' << dtypeInfo(r.inTy).name << '\t' << dtypeInfo(r.outTy).name << '\t'
        << r.M << '\t' << r.N << '\t' << r.K << '\t'
        << launchModeName(r.launchMode) << '\t' << r.launchRule << '\t'
        << r.gridX << '\t' << r.gridY << '\t' << r.gridZ << '\t'
        << r.blockX << '\t' << r.blockY << '\t' << r.blockZ << '\t'
        << r.sharedBytes << '\t' << (r.usesMma ? 1 : 0) << '\t' << (r.usesWarp ? 1 : 0) << '\t'
        << r.tileM << '\t' << r.tileN << '\t' << r.tileK << '\t'
        << r.pacingMode << '\t' << statusName(r.status) << '\t'
        << std::fixed << std::setprecision(3) << r.compileMs << '\t'
        << r.counts.warmups << '\t' << r.counts.startedRuns << '\t'
        << r.counts.completedRuns << '\t' << r.counts.failedRuns << '\t'
        << r.counts.cmdBufs << '\t' << r.counts.cpuWaits << '\t'
        << formatOptMs(r.timing.wallP50Ms, 4) << '\t'
        << formatOptMs(r.timing.wallP95Ms, 4) << '\t'
        << formatOptMs(r.timing.gpuP50Ms, 4) << '\t'
        << formatOptMs(r.timing.gpuP95Ms, 4) << '\t'
        << std::fixed << std::setprecision(4) << r.tflops << '\t'
        << std::fixed << std::setprecision(2) << r.gbps << '\t'
        << std::scientific << std::setprecision(3) << r.maxAbsErr << '\t'
        << std::scientific << std::setprecision(3) << r.relL2Err << '\t'
        << r.nanInfCount << '\t' << r.verifiedElems << '\t'
        << std::fixed << std::setprecision(1) << r.physFootprintMiB << '\t'
        << std::fixed << std::setprecision(1) << r.peakPhysMiB << '\t'
        << std::fixed << std::setprecision(1) << r.deltaPhysMiB << '\t'
        << sanitizeOneLine(r.note) << '\n';
  }
}

void printTable(const std::string &label, const std::string &gpuName,
                const PacingConfig &pacing, uint64_t warmups, uint64_t runs,
                double globalPeakMiB,
                const std::vector<KernelResult> &results) {
  std::cout << "\n=== Metal 3.2 Runner [" << label << "] | GPU: " << gpuName
            << " | pacing_mode=" << pacing.label()
            << " | warmups=" << warmups << " runs=" << runs << " ===\n";
  if (pacing.mode == PacingConfig::Mode::Paced) {
    std::cout << "  NOTE: PACED EXPERIMENT (" << pacing.label()
              << ") — NOT continuous throughput.\n";
  }
  std::cout << std::left
            << std::setw(46) << "name"
            << std::setw(22) << "kind"
            << std::setw(11) << "types"
            << std::setw(17) << "MxNxK"
            << std::setw(14) << "mode"
            << std::setw(13) << "status"
            << std::setw(9)  << "runs"
            << std::right
            << std::setw(9)  << "wall_p50"
            << std::setw(9)  << "wall_p95"
            << std::setw(9)  << "gpu_p50"
            << std::setw(9)  << "gpu_p95"
            << std::setw(11) << "wall_perf"
            << std::setw(10) << "maxAbs"
            << std::setw(10) << "relL2"
            << std::setw(9)  << "physMiB"
            << std::setw(9)  << "peakMiB"
            << "\n";
  std::cout << std::string(217, '-') << "\n";

  int nPass = 0, nFail = 0, nCompFail = 0, nRtFail = 0, nEmitOnly = 0;
  uint64_t totStarted = 0, totCompleted = 0, totFailed = 0, totCmdBufs = 0, totCpuWaits = 0;
  for (const auto &r : results) {
    switch (r.status) {
      case RunStatus::Pass:         ++nPass; break;
      case RunStatus::Fail:         ++nFail; break;
      case RunStatus::CompileFail:  ++nCompFail; break;
      case RunStatus::RuntimeFail:  ++nRtFail; break;
      case RunStatus::EmitOnlyOk:   ++nEmitOnly; break;
      case RunStatus::EmitOnlyFail: ++nFail; break;
    }
    totStarted += r.counts.startedRuns;
    totCompleted += r.counts.completedRuns;
    totFailed += r.counts.failedRuns;
    totCmdBufs += r.counts.cmdBufs;
    totCpuWaits += r.counts.cpuWaits;

    const std::string types = std::string(dtypeInfo(r.inTy).name) + "->" + dtypeInfo(r.outTy).name;
    const std::string shape = std::to_string(r.M) + "x" + std::to_string(r.N) + "x" + std::to_string(r.K);
    std::ostringstream perf;
    if ((r.status == RunStatus::Pass || r.status == RunStatus::Fail) &&
        r.timing.wallP50Ms && *r.timing.wallP50Ms > 0.0) {
      if (isContractionKind(r.kind)) {
        perf << std::fixed << std::setprecision(2) << r.tflops << " TF";
      } else {
        perf << std::fixed << std::setprecision(1) << r.gbps << " GB";
      }
    } else {
      perf << "-";
    }

    const bool hasOracle = (r.status == RunStatus::Pass || r.status == RunStatus::Fail);
    std::cout << std::left
              << std::setw(46) << (r.name.size() > 45 ? r.name.substr(0, 45) : r.name)
              << std::setw(22) << kindName(r.kind)
              << std::setw(11) << types
              << std::setw(17) << shape
              << std::setw(14) << launchModeName(r.launchMode)
              << std::setw(13) << statusName(r.status)
              << std::setw(9)  << formatRunDenom(r.counts)
              << std::right
              << std::setw(9)  << (r.timing.wallP50Ms ? formatOptMs(r.timing.wallP50Ms, 3) : "-")
              << std::setw(9)  << (r.timing.wallP95Ms ? formatOptMs(r.timing.wallP95Ms, 3) : "-")
              << std::setw(9)  << (r.timing.gpuP50Ms ? formatOptMs(r.timing.gpuP50Ms, 3) : "-")
              << std::setw(9)  << (r.timing.gpuP95Ms ? formatOptMs(r.timing.gpuP95Ms, 3) : "-")
              << std::setw(11) << perf.str();
    if (hasOracle) {
      std::cout << std::setw(10) << std::scientific << std::setprecision(2) << r.maxAbsErr
                << std::setw(10) << std::scientific << std::setprecision(2) << r.relL2Err;
    } else {
      std::cout << std::setw(10) << "-"
                << std::setw(10) << "-";
    }
    std::cout << std::setw(9)  << std::fixed << std::setprecision(1) << r.physFootprintMiB
              << std::setw(9)  << std::fixed << std::setprecision(1) << r.peakPhysMiB;
    if (!r.note.empty()) {
      std::cout << "  [" << sanitizeOneLine(r.note, 110) << "]";
    }
    std::cout << "\n";
  }

  const PhysMemSample finalMem = samplePhysFootprint();
  const double peak = std::max({globalPeakMiB, finalMem.lifetimePeakMiB, finalMem.curMiB});
  std::cout << std::string(217, '-') << "\n";
  std::cout << "Summary [" << label << " | " << pacing.label() << "]: PASS=" << nPass
            << " FAIL=" << nFail << " COMPILE_FAIL=" << nCompFail
            << " RUNTIME_FAIL=" << nRtFail << " EMIT_ONLY=" << nEmitOnly
            << " | runs=" << totCompleted << "/" << totStarted
            << " (failed=" << totFailed << ", cmd_bufs=" << totCmdBufs
            << ", cpu_waits=" << totCpuWaits << ")"
            << " | peak_phys_footprint=" << std::fixed << std::setprecision(1) << peak << " MiB"
            << " (cur=" << finalMem.curMiB << " MiB)\n";
}

} // namespace

int main(int argc, char **argv) {
  if (argc >= 2 && (std::string_view(argv[1]) == "-h" || std::string_view(argv[1]) == "--help")) {
    std::cout << "Usage: " << argv[0]
              << " <manifest.tsv> <label> [--warmups 10] [--runs 50] [--pace-ms 0]"
              << " [--tsv-out <out.tsv>] [--sustained-14 <tsv_out>] [--strict]\n"
              << "  --pace-ms N  Inter-dispatch sleep outside timers (default: 0 = continuous;\n"
              << "               N > 0 labels every row pacing_mode=paced_<N>ms)\n";
    return 0;
  }
  if (argc < 3) {
    std::cerr << "Usage: " << argv[0]
              << " <manifest.tsv> <label> [--warmups 10] [--runs 50] [--pace-ms 0]"
              << " [--tsv-out <out.tsv>] [--sustained-14 <tsv_out>] [--strict]\n";
    return 2;
  }

  const std::filesystem::path manifestPath(argv[1]);
  const std::string label(argv[2]);
  uint64_t warmups = 10u;
  uint64_t runs = 50u;
  uint64_t paceMs = 0u;
  std::optional<std::filesystem::path> tsvOut;
  std::optional<std::filesystem::path> sustained14Out;
  bool strict = false;

  for (int i = 3; i < argc; ++i) {
    const std::string_view arg(argv[i]);
    if (arg == "--warmups" && i + 1 < argc) {
      if (!parseU64(argv[++i], warmups)) {
        std::cerr << "runner: invalid --warmups value\n";
        return 2;
      }
    } else if (arg == "--runs" && i + 1 < argc) {
      if (!parseU64(argv[++i], runs) || runs < 1u) {
        std::cerr << "runner: invalid --runs value (must be >= 1)\n";
        return 2;
      }
    } else if (arg == "--pace-ms" && i + 1 < argc) {
      if (!parseU64(argv[++i], paceMs)) {
        std::cerr << "runner: invalid --pace-ms value (must be non-negative integer)\n";
        return 2;
      }
    } else if (arg == "--tsv-out" && i + 1 < argc) {
      tsvOut = std::filesystem::path(argv[++i]);
    } else if (arg == "--sustained-14" && i + 1 < argc) {
      sustained14Out = std::filesystem::path(argv[++i]);
    } else if (arg == "--strict") {
      strict = true;
    } else {
      std::cerr << "runner: unknown argument: " << arg << "\n";
      return 2;
    }
  }

  const PacingConfig pacing = PacingConfig::fromMs(paceMs);
  verifyLaunchBoundaryContract();

  id<MTLDevice> dev = MTLCreateSystemDefaultDevice();
  if (!dev) {
    std::cerr << "runner: fatal: no Metal GPU device available\n";
    return 2;
  }
  id<MTLCommandQueue> queue = [dev newCommandQueue];
  if (!queue) {
    std::cerr << "runner: fatal: failed to create MTLCommandQueue\n";
    return 2;
  }

  const std::string gpuName = [[dev name] UTF8String];
  const std::vector<ManifestRow> rows = parseManifest(manifestPath);
  const std::filesystem::path manifestDir = manifestPath.parent_path();

  const ManifestRow *s2ManifestRow = nullptr;
  for (const auto &r : rows) {
    if (r.kind == KernelKind::VocabFusedS2) {
      s2ManifestRow = &r;
      if (r.name == "vocab_fused_s2_merge_f32") break;
    }
  }

  Stage2PipelineCache s2Cache;
  PackTimingCache packCache;
  std::vector<KernelResult> results;
  results.reserve(rows.size() + 4);
  double globalPeakMiB = samplePhysFootprint().curMiB;

  for (const auto &row : rows) {
    runManifestRow(dev, queue, row, label, pacing, manifestDir, s2ManifestRow,
                   s2Cache, packCache, warmups, runs, results, globalPeakMiB);
  }

  // Backfill DenseBlk64 amortization notes if PackBlk64 appeared later in manifest.tsv.
  for (auto &r : results) {
    if (r.kind == KernelKind::DenseBlk64 &&
        (r.status == RunStatus::Pass || r.status == RunStatus::Fail) &&
        r.note.find("pack_ms=na") != std::string::npos) {
      const auto pos = r.note.find("pack_ms=na");
      std::string prefix = (pos > 0u && r.note[pos - 1u] == ';')
          ? r.note.substr(0, pos - 1u)
          : r.note.substr(0, pos);
      r.note = formatDenseBlk64Note(r.inTy, r.N, r.K, packCache, prefix);
    }
  }

  printTable(label, gpuName, pacing, warmups, runs, globalPeakMiB, results);
  if (tsvOut) {
    writeTsv(*tsvOut, results);
  }

  bool sustainedOk = true;
  if (sustained14Out) {
    sustainedOk = runSustained14Benchmark(
        dev, queue, rows, manifestDir, label, pacing, gpuName, *sustained14Out);
  }

  if (strict) {
    for (const auto &r : results) {
      if (r.status != RunStatus::Pass && r.status != RunStatus::EmitOnlyOk) {
        return 1;
      }
    }
    if (!sustainedOk) return 1;
  }
  return 0;
}
