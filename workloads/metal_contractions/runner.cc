// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Pure-C++26 Apple Metal verification & benchmark harness for idris-llvm GPU
// contractions, GeGLU epilogues, online softmax, row reductions, 1-pass and
// 2-stage fused vocab reductions, blocked-64 weight packing, sparse top-64
// gather-dot, and rotated 14-step >48 MiB SLC cold-DRAM sustained benchmarks.
//
// Delegates GPUP verification, Metal compilation, resident buffer lifecycle,
// command buffer submission, hardware GPU timestamps, and macOS physical
// footprint accounting to idris::ml (packages/device-hosts/Ml/).

#include "../../packages/device-hosts/Ml/MetalSession.h"

#include <algorithm>
#include <array>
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

namespace ml = idris::ml;
using Clock = std::chrono::steady_clock;

constexpr std::string_view liveProfile = "metal-m2-max";
constexpr uint64_t kScSparseVocab = 262144u;
constexpr float kVocabSoftcap = 30.0f;
constexpr float kSoftmaxTempInvTemp = 2.0f;

// ---------------------------------------------------------------------------
// 1. Closed Workload Metadata & Reporting Types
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

enum class RunStatus : uint8_t {
  Pass,
  Fail,
  CompileFail,
  RuntimeFail,
  Empty,
};

struct KernelKindInfo {
  KernelKind kind;
  const char *name;
  bool isContraction;
  uint64_t expectedMaxSlot;
};

constexpr KernelKindInfo kKindTable[] = {
  {KernelKind::Dense,                 "dense",                    true,  2u},
  {KernelKind::DenseF16Acc,           "dense_f16_acc",            true,  2u},
  {KernelKind::DenseExact,            "dense_exact",              true,  2u},
  {KernelKind::DenseBT,               "dense_bt",                 true,  2u},
  {KernelKind::F16AccOverflow,        "f16_acc_overflow",         true,  2u},
  {KernelKind::F16AccOverflowWidened, "f16_acc_overflow_widened", true,  2u},
  {KernelKind::GeGlu,                 "geglu",                    false, 1u},
  {KernelKind::GateUpGeGluFused,      "gateup_geglu_fused",       true,  2u},
  {KernelKind::GateUpGeGluFusedBT,    "gateup_geglu_fused_bt",    true,  2u},
  {KernelKind::GateUpBadConst,        "gateup_bad_const",         true,  2u},
  {KernelKind::Softmax,               "softmax",                  false, 3u},
  {KernelKind::SoftmaxStrict,         "softmax_strict",           false, 3u},
  {KernelKind::SoftmaxTemp,           "softmax_temp",             false, 4u},
  {KernelKind::SoftmaxAux,            "softmax_aux",              false, 4u},
  {KernelKind::RowSum,                "row_sum",                  false, 3u},
  {KernelKind::RowSumStrict,          "row_sum_strict",           false, 3u},
  {KernelKind::RowSumI64,             "row_sum_i64",              false, 3u},
  {KernelKind::RowSumBF16,            "row_sum_bf16",             false, 3u},
  {KernelKind::VocabOnline,           "vocab_online",             false, 5u},
  {KernelKind::PackBlk64,             "pack_blk64",               false, 1u},
  {KernelKind::DenseBlk64,            "dense_blk64",              true,  2u},
  {KernelKind::DenseBf16ViaF16,       "dense_bf16_via_f16",       true,  2u},
  {KernelKind::VocabFusedS1,          "vocab_fused_s1",           true,  7u},
  {KernelKind::VocabFusedS1Masked,    "vocab_fused_s1_masked",    true,  8u},
  {KernelKind::VocabFusedS2,          "vocab_fused_s2",           false, 9u},
  {KernelKind::ScSparseTop64,         "sc_sparse_top64",          false, 3u},
};
static_assert(std::size(kKindTable) == static_cast<size_t>(KernelKind::ScSparseTop64) + 1u);

constexpr const KernelKindInfo &kindInfo(KernelKind k) {
  return kKindTable[static_cast<size_t>(k)];
}

constexpr const char *kindName(KernelKind k) { return kindInfo(k).name; }
constexpr bool isContractionKind(KernelKind k) { return kindInfo(k).isContraction; }

constexpr std::optional<KernelKind> parseKernelKind(std::string_view sv) {
  for (const auto &entry : kKindTable) {
    if (sv == entry.name) return entry.kind;
  }
  return std::nullopt;
}

constexpr std::array<const char *, 8> kLaunchModeNames = {
  "tiled_mma", "group_per_row", "single_group", "warp_per_row",
  "global_reduce", "element_1d", "element_2d", "scalar",
};

constexpr const char *launchModeName(LaunchMode m) {
  return kLaunchModeNames[static_cast<size_t>(m)];
}

constexpr std::optional<LaunchMode> parseLaunchMode(std::string_view sv) {
  for (size_t i = 0; i < kLaunchModeNames.size(); ++i) {
    if (sv == kLaunchModeNames[i]) return static_cast<LaunchMode>(i);
  }
  return std::nullopt;
}

constexpr std::optional<ml::DType> parseDType(std::string_view sv) {
  if (sv == "f32")  return ml::DType::F32;
  if (sv == "f16")  return ml::DType::F16;
  if (sv == "bf16") return ml::DType::BF16;
  if (sv == "i64")  return ml::DType::I64;
  return std::nullopt;
}

constexpr const char *statusName(RunStatus st) {
  constexpr std::array<const char *, 5> kNames = {
    "PASS", "FAIL", "COMPILE_FAIL", "RUNTIME_FAIL", "EMPTY",
  };
  return kNames[static_cast<size_t>(st)];
}

constexpr uint64_t roundUp64(uint64_t n) {
  return (n == 0u) ? 0u : (((n + 63u) / 64u) * 64u);
}

constexpr bool isVocabFusedS1Kind(KernelKind k) {
  return k == KernelKind::VocabFusedS1 || k == KernelKind::VocabFusedS1Masked;
}

struct ManifestRow {
  std::string name;
  KernelKind kind = KernelKind::Dense;
  ml::DType inTy = ml::DType::F32;
  ml::DType outTy = ml::DType::F32;
  uint64_t M = 0, N = 0, K = 0;
  LaunchMode launchMode = LaunchMode::Scalar;
  std::string launchRule;
  uint64_t gridX = 1, gridY = 1, gridZ = 1;
  uint64_t blockX = 1, blockY = 1, blockZ = 1;
  uint64_t sharedBytes = 0;
  bool usesMma = false;
  bool usesWarp = false;
  uint64_t tileM = 0, tileN = 0, tileK = 0;
  std::filesystem::path plan;
  std::string expectedDigest;
};

struct PacingConfig {
  uint64_t paceMs = 0;
  bool isPaced() const { return paceMs > 0u; }
  std::string label() const {
    return isPaced() ? ("paced_" + std::to_string(paceMs) + "ms") : "continuous";
  }
  void sleepBetweenRuns() const {
    if (paceMs > 0u) std::this_thread::sleep_for(std::chrono::milliseconds(paceMs));
  }
};

struct RunAccounting {
  uint64_t warmups = 0;
  uint64_t startedRuns = 0;
  uint64_t completedRuns = 0;
  uint64_t failedRuns = 0;
  uint64_t cmdBufs = 0;
  uint64_t cpuWaits = 0;
};

struct ClockSummary {
  std::optional<double> wallP50Ms;
  std::optional<double> wallP95Ms;
  std::optional<double> gpuP50Ms;
  std::optional<double> gpuP95Ms;
};

struct KernelResult {
  std::string label;
  ManifestRow row;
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
  res.row = row;
  res.pacingMode = pacing.label();
  return res;
}

constexpr float vocabFusedInvTemp(const ManifestRow &row) {
  if (row.kind == KernelKind::VocabFusedS1Masked) return 0.5f;
  return (row.N >= 64u && (row.N % 64u) == 0u) ? 1.0f : 0.7f;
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
  return std::bit_cast<uint16_t>(static_cast<__fp16>(x));
}

inline float f16ToF32(uint16_t h) {
  return static_cast<float>(std::bit_cast<__fp16>(h));
}

inline float readElemF32(const void *buf, ml::DType dt, uint64_t idx) {
  switch (dt) {
    case ml::DType::F32:  return static_cast<const float *>(buf)[idx];
    case ml::DType::F16:  return f16ToF32(static_cast<const uint16_t *>(buf)[idx]);
    case ml::DType::BF16: return bf16ToF32(static_cast<const uint16_t *>(buf)[idx]);
    case ml::DType::I64:  return static_cast<float>(static_cast<const int64_t *>(buf)[idx]);
    default:              return 0.0f;
  }
}

inline void writeElemF32(void *buf, ml::DType dt, uint64_t idx, float v) {
  switch (dt) {
    case ml::DType::F32:  static_cast<float *>(buf)[idx] = v; break;
    case ml::DType::F16:  static_cast<uint16_t *>(buf)[idx] = f32ToF16(v); break;
    case ml::DType::BF16: static_cast<uint16_t *>(buf)[idx] = f32ToBf16(v); break;
    case ml::DType::I64:  static_cast<int64_t *>(buf)[idx] = static_cast<int64_t>(v); break;
    default:              break;
  }
}

// -32768.0 is exact in F32 (0xC7000000), F16 (0xF800), and BF16 (0xC700),
// catching unwritten tail elements or skipped rows while remaining finite.
constexpr float kPoisonVal = -32768.0f;
constexpr uint32_t kPoisonBitsF32 = 0xC7000000u;
constexpr uint16_t kPoisonBitsF16 = 0xF800u;
constexpr uint16_t kPoisonBitsBF16 = 0xC700u;
constexpr int32_t kPoisonIdxI32 = -777777;
constexpr int64_t kPoisonI64 = -0x77777777777777LL;

void fillPoisonI32(void *buf, uint64_t count) {
  auto *p = static_cast<int32_t *>(buf);
  std::fill(p, p + count, kPoisonIdxI32);
}

void fillPoison(void *buf, ml::DType dt, uint64_t count) {
  switch (dt) {
    case ml::DType::F32:
      std::fill_n(static_cast<uint32_t *>(buf), count, kPoisonBitsF32);
      break;
    case ml::DType::F16:
      std::fill_n(static_cast<uint16_t *>(buf), count, kPoisonBitsF16);
      break;
    case ml::DType::BF16:
      std::fill_n(static_cast<uint16_t *>(buf), count, kPoisonBitsBF16);
      break;
    case ml::DType::I64:
      std::fill_n(static_cast<int64_t *>(buf), count, kPoisonI64);
      break;
    default:
      break;
  }
}

struct OutputScan {
  uint64_t nanInfCount = 0;
  uint64_t poisonCount = 0;
};

OutputScan scanOutputBuffer(const void *buf, ml::DType dt, uint64_t count) {
  OutputScan s;
  auto scanU = [&]<class UInt>(UInt nanMask, UInt poisonBits) {
    const auto *p = static_cast<const UInt *>(buf);
    for (uint64_t i = 0; i < count; ++i) {
      const UInt u = p[i];
      if ((u & nanMask) == nanMask) ++s.nanInfCount;
      else if (u == poisonBits) ++s.poisonCount;
    }
  };
  switch (dt) {
    case ml::DType::F32:  scanU(uint32_t{0x7F800000u}, kPoisonBitsF32); break;
    case ml::DType::F16:  scanU(uint16_t{0x7C00u}, kPoisonBitsF16); break;
    case ml::DType::BF16: scanU(uint16_t{0x7F80u}, kPoisonBitsBF16); break;
    case ml::DType::I64: {
      const auto *p = static_cast<const int64_t *>(buf);
      for (uint64_t i = 0; i < count; ++i) {
        if (p[i] == kPoisonI64) ++s.poisonCount;
      }
      break;
    }
    default: break;
  }
  return s;
}

// ---------------------------------------------------------------------------
// 3. Physical Footprint Measurement & Statistics
// ---------------------------------------------------------------------------

inline double toMiB(uint64_t bytes) {
  return static_cast<double>(bytes) / (1024.0 * 1024.0);
}

struct MemSampleMiB {
  double curMiB = 0.0;
  double peakMiB = 0.0;
};

MemSampleMiB sampleMemMiB() {
  const ml::PhysFootprintSample s = ml::sampleProcessPhysFootprint();
  return {toMiB(s.current_bytes), toMiB(s.lifetime_peak_bytes)};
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
  // GPU timestamps so missing samples cannot skew medians.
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
// 4. Manifest Parser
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

bool validAxisRule(std::string_view sv) {
  if (sv == "unresolved") return true;
  if (sv.starts_with("const:")) {
    uint64_t v = 0;
    return parseU64(sv.substr(6u), v);
  }
  if (sv.starts_with("param:")) {
    const std::string_view rest = sv.substr(6u);
    const size_t sep = rest.find(":div:");
    if (sep == std::string_view::npos) return false;
    uint64_t slot = 0, div = 0;
    return parseU64(rest.substr(0, sep), slot) &&
           parseU64(rest.substr(sep + 5u), div) && div > 0u;
  }
  return false;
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

std::vector<ManifestRow> parseManifest(const std::filesystem::path &manifestPath,
                                       const char *expectations) {
  std::ifstream ifs(manifestPath), pins(expectations);
  if (!ifs) {
    std::cerr << "runner: fatal: cannot open manifest: " << manifestPath << "\n";
    std::exit(2);
  }
  std::vector<ManifestRow> rows;
  std::set<std::string> names;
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
      if (fs.size() == 24u && fs[0] == "name" && fs[1] == "kind" && fs[23] == "gpupFile") continue;
      std::cerr << "runner: fatal: invalid manifest header\n";
      std::exit(2);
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
    if (!kOpt || !inOpt || !outOpt || !lmOpt ||
        !validAxisRule(fs[8]) || !validAxisRule(fs[9]) || !validAxisRule(fs[10])) {
      std::cerr << "runner: fatal: manifest line " << lineNo
                << " invalid kind/dtype/launch fields\n";
      std::exit(2);
    }
    ManifestRow r;
    r.name = std::string(fs[0]);
    r.kind = *kOpt;
    r.inTy = *inOpt;
    r.outTy = *outOpt;
    r.launchMode = *lmOpt;
    r.launchRule = std::string(fs[8]) + ";" + std::string(fs[9]) + ";" + std::string(fs[10]);
    uint64_t mmaFlag = 0, warpFlag = 0;
    const bool ok =
        parseU64(fs[4], r.M) && parseU64(fs[5], r.N) && parseU64(fs[6], r.K) &&
        parseU64(fs[11], r.gridX) && parseU64(fs[12], r.gridY) && parseU64(fs[13], r.gridZ) &&
        parseU64(fs[14], r.blockX) && parseU64(fs[15], r.blockY) && parseU64(fs[16], r.blockZ) &&
        parseU64(fs[17], r.sharedBytes) && parseU64(fs[18], mmaFlag) && parseU64(fs[19], warpFlag) &&
        parseU64(fs[20], r.tileM) && parseU64(fs[21], r.tileN) && parseU64(fs[22], r.tileK);
    constexpr uint64_t kMaxI64 = static_cast<uint64_t>(std::numeric_limits<int64_t>::max());
    std::string pin;
    if (!ok || r.M > kMaxI64 || r.N > kMaxI64 || r.K > kMaxI64 || mmaFlag > 1 || warpFlag > 1 ||
        r.name.empty() || !names.insert(r.name).second || fs[23] != r.name + ".gpup" ||
        r.name.find_first_of("/\\") != std::string::npos || line.contains('\0') ||
        !std::getline(pins, pin) || !pin.starts_with(line + "\t")) {
      std::cerr << "runner: fatal: invalid, duplicate or unpinned manifest row " << lineNo << "\n";
      std::exit(2);
    }
    r.expectedDigest = pin.substr(line.size() + 1);
    r.usesMma = (mmaFlag != 0);
    r.usesWarp = (warpFlag != 0);
    r.plan = manifestPath.parent_path() / fs[23];
    rows.push_back(std::move(r));
  }
  if (ifs.bad() || rows.empty() || std::getline(pins, line) || pins.bad()) {
    std::cerr << "runner: fatal: empty or unreadable manifest or unmatched expectations\n";
    std::exit(2);
  }
  return rows;
}

// ---------------------------------------------------------------------------
// 5. RHS Coordinate Indexing & Deterministic Input Generators (seed=42)
// ---------------------------------------------------------------------------

enum class RhsLayout : uint8_t {
  RowMajorKN, // B[K, N]: elem(k, n) = k * N + n
  TransNK,    // B[N, K]: elem(k, n) = n * K + k
  BlockedN64, // W_blk[ceil(N/64), K, 64]: elem(k, n) = (n/64)*(K*64) + k*64 + (n%64)
};

struct RhsIndexing {
  uint64_t shiftN, maskN, strideBlk, strideK, strideN;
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

constexpr RhsLayout vocabFusedRhsLayout(uint64_t N) {
  return (N >= 64u && (N % 64u) == 0u) ? RhsLayout::BlockedN64 : RhsLayout::RowMajorKN;
}

template <class GenI32>
void fillScaledI32Stream(void *buf, ml::DType dt, uint64_t count, float halfRange, GenI32 &&nextI32) {
  constexpr float kInv2p31 = 1.0f / 2147483648.0f;
  const float scale = halfRange * kInv2p31;
  switch (dt) {
    case ml::DType::F32: {
      auto *p = static_cast<float *>(buf);
      for (uint64_t i = 0; i < count; ++i) p[i] = static_cast<float>(nextI32()) * scale;
      break;
    }
    case ml::DType::F16: {
      auto *p = static_cast<uint16_t *>(buf);
      for (uint64_t i = 0; i < count; ++i) p[i] = f32ToF16(static_cast<float>(nextI32()) * scale);
      break;
    }
    case ml::DType::BF16: {
      auto *p = static_cast<uint16_t *>(buf);
      for (uint64_t i = 0; i < count; ++i) p[i] = f32ToBf16(static_cast<float>(nextI32()) * scale);
      break;
    }
    case ml::DType::I64: {
      auto *p = static_cast<int64_t *>(buf);
      for (uint64_t i = 0; i < count; ++i) p[i] = static_cast<int64_t>(nextI32());
      break;
    }
    default:
      break;
  }
}

void fillUniformRange(void *buf, ml::DType dt, uint64_t count, float halfRange, std::mt19937 &rng) {
  fillScaledI32Stream(buf, dt, count, halfRange, [&]() { return static_cast<int32_t>(rng()); });
}

void populateF16OverflowInputs(void *bufA, void *bufB, uint64_t M, uint64_t N, uint64_t K) {
  const uint16_t pos8 = f32ToF16(8.0f);
  const uint16_t neg8 = f32ToF16(-8.0f);
  const uint64_t halfK = K / 2u;
  auto *a = static_cast<uint16_t *>(bufA);
  auto *b = static_cast<uint16_t *>(bufB);
  for (uint64_t r = 0; r < M; ++r) {
    for (uint64_t k = 0; k < K; ++k) a[r * K + k] = (k < halfK) ? pos8 : neg8;
  }
  std::fill_n(b, K * N, pos8);
}

void populateRowSumI64Input(void *bufX, uint64_t M, uint64_t N) {
  auto *p = static_cast<int64_t *>(bufX);
  for (uint64_t r = 0; r < M; ++r) {
    for (uint64_t c = 0; c < N; ++c) p[r * N + c] = static_cast<int64_t>(c);
  }
}

void populateMatmulInputs(void *bufA, void *bufB, uint64_t M, uint64_t N, uint64_t K,
                          ml::DType inTy, bool isExact, float gain = 1.0f) {
  std::mt19937 rng(42u);
  const float invSqrtK = gain / std::sqrt(static_cast<float>(std::max<uint64_t>(1u, K)));
  fillUniformRange(bufA, inTy, M * K, gain, rng);
  fillUniformRange(bufB, inTy, K * N, invSqrtK, rng);

  if (M > 0 && N > 0 && K > 0) {
    writeElemF32(bufA, inTy, 0, -0.0f);
    writeElemF32(bufB, inTy, 0, -1.0f * invSqrtK);
    if (K > 1) {
      writeElemF32(bufA, inTy, (M - 1) * K + (K - 1), -0.75f);
      writeElemF32(bufB, inTy, (K - 1) * N + (N - 1), -0.5f * invSqrtK);
    }
  }

  // Strict left-to-right non-associativity probe for dense_exact.
  if (isExact && inTy == ml::DType::F32 && M > 0 && N > 0 && K >= 4) {
    writeElemF32(bufA, inTy, 0, 1.0f);
    writeElemF32(bufB, inTy, 0, 131072.0f);
    writeElemF32(bufA, inTy, 1, 1.0f);
    writeElemF32(bufB, inTy, N, 0.00390625f);
    writeElemF32(bufA, inTy, 2, 1.0f);
    writeElemF32(bufB, inTy, 2 * N, -131072.0f);
    writeElemF32(bufA, inTy, 3, -0.0f);
    writeElemF32(bufB, inTy, 3 * N, 1.0f);
    if (M >= 2 && N >= 2) {
      writeElemF32(bufA, inTy, (M - 1) * K, -0.0f);
      writeElemF32(bufB, inTy, N - 1, 1.0f);
    }
  }
}

void populateGeGluInput(void *bufH, uint64_t M, uint64_t N, ml::DType inTy) {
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

void populateLogitInput(void *bufX, uint64_t M, uint64_t N, ml::DType inTy) {
  std::mt19937 rng(42u);
  fillUniformRange(bufX, inTy, M * N, 6.0f, rng);
  if (M == 0 || N == 0) return;

  writeElemF32(bufX, inTy, 0, -0.0f);
  if (N >= 2) writeElemF32(bufX, inTy, 1, 0.0f);
  if (N >= 3) writeElemF32(bufX, inTy, 2, -20.0f);
  if (N >= 4) writeElemF32(bufX, inTy, N - 1, 20.0f);

  if (M >= 2) {
    const float shift = (inTy == ml::DType::F16) ? 14.0f : 95.0f;
    for (uint64_t c = 0; c < N; ++c) {
      writeElemF32(bufX, inTy, N + c, readElemF32(bufX, inTy, N + c) + shift);
    }
  }
  if (M >= 3) {
    const uint64_t r = M - 1;
    for (uint64_t c = 0; c < N; ++c) {
      writeElemF32(bufX, inTy, r * N + c, readElemF32(bufX, inTy, r * N + c) - 25.0f);
    }
    writeElemF32(bufX, inTy, r * N + (N - 1), -0.0f);
  }
}

void populateRowSumInput(void *bufX, uint64_t M, uint64_t N, ml::DType inTy, bool isStrict) {
  std::mt19937 rng(42u);
  fillUniformRange(bufX, inTy, M * N, 1.0f, rng);
  if (M == 0 || N == 0) return;

  for (uint64_t i = 0; i < M * N; ++i) {
    writeElemF32(bufX, inTy, i, readElemF32(bufX, inTy, i) + 0.05f);
  }
  writeElemF32(bufX, inTy, 0, -0.0f);
  if (N >= 2) writeElemF32(bufX, inTy, (M - 1u) * N + (N - 1u), -0.75f);

  if (isStrict && inTy == ml::DType::F32) {
    if (N >= 5) {
      constexpr float kBig = 131072.0f;
      constexpr float kSmall = 0.005859375f;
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

void populatePackBlk64Input(void *bufSrc, uint64_t nRows, uint64_t kCols, ml::DType inTy) {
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
                              ml::DType inTy, float gain = 1.0f) {
  std::mt19937 rng(42u);
  const float invSqrtK = gain / std::sqrt(static_cast<float>(std::max<uint64_t>(1u, K)));
  fillUniformRange(bufA, inTy, M * K, gain, rng);

  const uint64_t elemB = ml::dtypeInfo(inTy).elem_bytes;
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
          writeElemF32(bufWBlk, inTy, rowOff + dn, static_cast<float>(static_cast<int32_t>(rng())) * scale);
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
    std::fill_n(mask, row.N, 1);
    for (uint64_t c = 128u; c < std::min<uint64_t>(192u, row.N); ++c) mask[c] = 0;
    for (uint64_t c = 256u; c < std::min<uint64_t>(384u, row.N); ++c) mask[c] = 0;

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
  auto setEmpty = [&](uint64_t pos) {
    partMax[pos] = negInf; partSum[pos] = 0.0f; partW[pos] = 0.0f; partArgmax[pos] = -1;
  };
  auto setChunk = [&](uint64_t pos, float mx, float sm, float wt, int32_t ix) {
    partMax[pos] = mx; partSum[pos] = sm; partW[pos] = wt; partArgmax[pos] = ix;
  };

  for (uint64_t r = 0; r < M; ++r) {
    for (uint64_t c = 0; c < numChunks; ++c) {
      const uint64_t pos = r * numChunks + c;
      if (numChunks >= 2u && ((r + c) % 7u == 0u)) {
        setEmpty(pos);
      } else {
        const float u1 = static_cast<float>(rng()) * kInv2p32;
        const float u2 = static_cast<float>(rng()) * kInv2p32;
        const float u3 = static_cast<float>(rng()) * kInv2p32;
        setChunk(pos, -5.0f + 10.0f * u1, 1.0f + 19.0f * u2, 0.5f + 14.5f * u3,
                 static_cast<int32_t>(c * 4096u + (rng() % 4096u)));
      }
    }
  }
  if (M >= 1u && numChunks >= 4u) {
    for (uint64_t c = 0; c < numChunks; ++c) {
      if (partSum[c] > 0.0f && partMax[c] > 5.0f) partMax[c] = 4.0f;
    }
    setEmpty(0); setChunk(1, 12.5f, 2.5f, 1.25f, 9001);
    setEmpty(2); setChunk(3, 12.5f, 3.0f, 2.0f, 1042);
  }
  if (M >= 2u && numChunks >= 4u) {
    const uint64_t base = numChunks;
    for (uint64_t c = 0; c < numChunks; ++c) {
      if (partSum[base + c] > 0.0f && partMax[base + c] > 5.0f) partMax[base + c] = 4.0f;
    }
    setChunk(base + 0, 14.0f, 1.5f, 0.5f, 5);
    setEmpty(base + 1);
    setChunk(base + 2, 14.0f, 2.0f, 0.75f, 205);
  }
  if (M >= 3u) {
    for (uint64_t c = 0; c < numChunks; ++c) setEmpty(2u * numChunks + c);
  }
  if (M >= 4u) {
    const uint64_t base = 3u * numChunks;
    for (uint64_t c = 0; c < numChunks; ++c) {
      if (numChunks >= 2u && c == 1u) setEmpty(base + c);
      else setChunk(base + c, 1000.0f + static_cast<float>(c % 5u) - 2.0f,
                    2.0f + 0.25f * static_cast<float>(c % 4u),
                    0.5f + 0.125f * static_cast<float>(c % 3u),
                    static_cast<int32_t>(c * 100u + 7u));
    }
  }
  if (M >= 5u) {
    const uint64_t base = 4u * numChunks;
    for (uint64_t c = 0; c < numChunks; ++c) {
      setChunk(base + c, -505.0f + static_cast<float>(c % 9u), 1.5f, 0.25f,
               static_cast<int32_t>(c * 100u + 3u));
    }
  }
  if (M >= 6u && numChunks >= 2u) {
    const uint64_t base = (M - 1u) * numChunks;
    for (uint64_t c = 0; c + 1u < numChunks; ++c) setEmpty(base + c);
    setChunk(base + numChunks - 1u, 3.25f, 4.0f, 1.5f, static_cast<int32_t>(kScSparseVocab - 1u));
  }
}

void populateScSparseInputs(void *bufIdx, void *bufProb, void *bufEmb,
                            uint64_t M, uint64_t N, uint64_t K, ml::DType inTy) {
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
    for (uint64_t k = 0; k < K; ++k) prob[base + k] *= invSum;
  }
  if (M >= 1u && K >= 5u) {
    idx[0] = 0; idx[1] = 1; idx[2] = 63; idx[3] = 64;
    idx[4] = static_cast<int32_t>(kScSparseVocab - 1u);
    prob[K - 1u] = 0.0f;
  }
  if (M >= 2u && K >= 3u) {
    idx[K + 1u] = idx[K];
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

struct ErrAccum {
  double sumSqDiff = 0.0;
  double sumSqRef = 0.0;
  uint64_t elemViolations = 0;

  void record(OracleMetrics &m, double got, double ref, double tol) {
    const double err = std::isnan(got)
        ? std::numeric_limits<double>::infinity()
        : std::abs(got - ref);
    if (err > m.maxAbsErr) m.maxAbsErr = err;
    if (std::isfinite(err)) sumSqDiff += err * err;
    sumSqRef += ref * ref;
    ++m.verifiedElems;
    if (!std::isfinite(err) || err > tol) ++elemViolations;
  }

  void finalize(OracleMetrics &m, double relTol, bool poisonMax = true) const {
    m.relL2Err = std::sqrt(sumSqDiff) / std::max(std::sqrt(sumSqRef), 1e-12);
    if (m.poisonCount > 0) {
      if (poisonMax) m.maxAbsErr = std::max(m.maxAbsErr, static_cast<double>(std::abs(kPoisonVal)));
      m.note = "unwritten=" + std::to_string(m.poisonCount);
    }
    m.passed = (m.nanInfCount == 0 && m.poisonCount == 0 &&
                elemViolations == 0 && m.relL2Err <= relTol);
    if (!m.passed && m.note.empty()) {
      if (m.nanInfCount > 0) m.note = "nan_inf=" + std::to_string(m.nanInfCount);
      else if (elemViolations > 0) m.note = "violations=" + std::to_string(elemViolations);
      else m.note = "rel_l2_exceeded";
    }
  }
};

constexpr double kGeluCoeffStd = 0.044715;
constexpr double kGeluCoeffBad = static_cast<double>(0.044716f);

inline double geluTanhF64(double x, double coeff = kGeluCoeffStd) {
  constexpr double kSqrt2OverPi = 0.79788456080286535587989211986876;
  const double u = kSqrt2OverPi * (x + coeff * x * x * x);
  return 0.5 * x * (1.0 + std::tanh(u));
}

enum class DenseOracleMode : uint8_t { Fp64Ref, ExactF32Seq, Bf16ViaF16, Fp16AccRef };

constexpr double contractionElemTol(ml::DType outTy, double f32ElemTol) {
  switch (outTy) {
    case ml::DType::F32:  return f32ElemTol;
    case ml::DType::F16:  return 2e-2;
    case ml::DType::BF16: return 6e-2;
    default:              return 0.0;
  }
}

constexpr double contractionRelTol(ml::DType outTy, double f32RelTol) {
  switch (outTy) {
    case ml::DType::F32:  return f32RelTol;
    case ml::DType::F16:  return 2e-3;
    case ml::DType::BF16: return 8e-3;
    default:              return 0.0;
  }
}

#pragma clang fp contract(off)
float dotExactF32Seq(const void *bufA, const void *bufB, ml::DType inTy,
                     uint64_t r, uint64_t c, uint64_t K, RhsIndexing bIdx) {
  float acc = 0.0f;
  const uint64_t aBase = r * K;
  for (uint64_t k = 0; k < K; ++k) {
    const float prod = readElemF32(bufA, inTy, aBase + k) * readElemF32(bufB, inTy, bIdx.at(k, c));
    acc = acc + prod;
  }
  return acc;
}

float rowSumExactF32Seq(const void *bufX, ml::DType inTy, uint64_t r, uint64_t N) {
#pragma clang fp contract(off)
#pragma clang fp reassociate(off)
  float acc = 0.0f;
  const uint64_t base = r * N;
  for (uint64_t c = 0; c < N; ++c) acc = acc + readElemF32(bufX, inTy, base + c);
  return acc;
}

std::vector<std::pair<uint64_t, uint64_t>> buildSampleCoords(
    uint64_t M, uint64_t N, uint64_t tileM, uint64_t tileN) {
  const uint64_t target = std::min<uint64_t>(M * N, 1536u);
  std::set<std::pair<uint64_t, uint64_t>> seen;
  std::vector<std::pair<uint64_t, uint64_t>> coords;
  coords.reserve(static_cast<size_t>(target));
  auto add = [&](uint64_t r, uint64_t c) {
    if (r < M && c < N && seen.emplace(r, c).second) coords.emplace_back(r, c);
  };
  auto collectBound = [](uint64_t dim, uint64_t tile) {
    std::vector<uint64_t> xs;
    auto push = [&](uint64_t v) { if (v < dim) xs.push_back(v); };
    for (uint64_t v : {0ULL, 1ULL, 7ULL, 8ULL, 15ULL, 16ULL}) push(v);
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
  for (uint64_t r : collectBound(M, tileM > 0 ? tileM : 32u)) {
    for (uint64_t c : collectBound(N, tileN > 0 ? tileN : 64u)) add(r, c);
  }
  if (M <= 512u && N > 0) {
    for (uint64_t r = 0; r < M; ++r) add(r, (r * 9973u + 17u) % N);
  }
  std::mt19937_64 rng(1337u);
  while (coords.size() < target) add(rng() % M, rng() % N);
  return coords;
}

template <class Fn>
void visitOutCoords(const ManifestRow &row, __uint128_t work, Fn &&fn) {
  if (work <= 64000000ULL) {
    for (uint64_t r = 0; r < row.M; ++r) {
      for (uint64_t c = 0; c < row.N; ++c) fn(r, c);
    }
  } else {
    for (const auto &[r, c] : buildSampleCoords(row.M, row.N, row.tileM, row.tileN)) {
      fn(r, c);
    }
  }
}

OracleMetrics verifyDenseMatmul(const ManifestRow &row, const void *bufA, const void *bufB,
                                const void *bufC, DenseOracleMode mode, RhsLayout rhsLayout) {
  OracleMetrics m;
  const OutputScan scan = scanOutputBuffer(bufC, row.outTy, row.M * row.N);
  m.nanInfCount = scan.nanInfCount;
  m.poisonCount = scan.poisonCount;

  const __uint128_t work = static_cast<__uint128_t>(row.M) * row.N * row.K;
  const RhsIndexing bIdx = makeRhsIndexing(rhsLayout, row.N, row.K);
  const bool isExact = (mode == DenseOracleMode::ExactF32Seq);
  const bool isBf16ViaF16 = (mode == DenseOracleMode::Bf16ViaF16);
  const bool isFp16Acc = (mode == DenseOracleMode::Fp16AccRef);

  ErrAccum ea;
  double exactMaxAbs = 0.0, exactSumSqDiff = 0.0, exactSumSqRef = 0.0;

  auto checkElem = [&](uint64_t r, uint64_t c) {
    const double got = static_cast<double>(readElemF32(bufC, row.outTy, r * row.N + c));
    double ref = 0.0, refExact = 0.0, sumAbs = 0.0;
    const uint64_t aBase = r * row.K;
    switch (mode) {
      case DenseOracleMode::ExactF32Seq:
        ref = static_cast<double>(dotExactF32Seq(bufA, bufB, row.inTy, r, c, row.K, bIdx));
        break;
      case DenseOracleMode::Fp64Ref:
        for (uint64_t k = 0; k < row.K; ++k) {
          const double p = static_cast<double>(readElemF32(bufA, row.inTy, aBase + k)) *
                           static_cast<double>(readElemF32(bufB, row.inTy, bIdx.at(k, c)));
          ref += p;
          sumAbs += std::abs(p);
        }
        break;
      case DenseOracleMode::Bf16ViaF16:
        for (uint64_t k = 0; k < row.K; ++k) {
          const float aF32 = readElemF32(bufA, row.inTy, aBase + k);
          const float bF32 = readElemF32(bufB, row.inTy, bIdx.at(k, c));
          const double p = static_cast<double>(f16ToF32(f32ToF16(aF32))) *
                           static_cast<double>(f16ToF32(f32ToF16(bF32)));
          ref += p;
          sumAbs += std::abs(p);
          refExact += static_cast<double>(aF32) * static_cast<double>(bF32);
        }
        break;
      case DenseOracleMode::Fp16AccRef: {
        __fp16 accH = static_cast<__fp16>(0.0f);
        for (uint64_t kb = 0; kb < row.K; kb += 8u) {
          const uint64_t kEnd = std::min<uint64_t>(kb + 8u, row.K);
          float blkSum = 0.0f;
          for (uint64_t k = kb; k < kEnd; ++k) {
            const double p = static_cast<double>(readElemF32(bufA, row.inTy, aBase + k)) *
                             static_cast<double>(readElemF32(bufB, row.inTy, bIdx.at(k, c)));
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
    const double elemTol = isFp16Acc
        ? (5e-2 + 4e-3 * sumAbs)
        : contractionElemTol(row.outTy,
              isExact ? 1e-6
                      : (isBf16ViaF16 ? 1e-3
                                      : ((row.inTy == ml::DType::F32) ? (1e-4 + 2e-5 * sumAbs)
                                                                      : (2e-4 + 5e-5 * sumAbs))));
    ea.record(m, got, ref, elemTol);
    if (isBf16ViaF16 || isFp16Acc) {
      const double exactErr = std::isnan(got)
          ? std::numeric_limits<double>::infinity()
          : std::abs(got - refExact);
      if (exactErr > exactMaxAbs) exactMaxAbs = exactErr;
      if (std::isfinite(exactErr)) exactSumSqDiff += exactErr * exactErr;
      exactSumSqRef += refExact * refExact;
    }
  };

  visitOutCoords(row, work, checkElem);

  const double relTol = isFp16Acc ? 5e-2 : contractionRelTol(row.outTy, isExact ? 1e-6 : 1e-3);
  ea.finalize(m, relTol);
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
      if (bits != 0x7C00u) {
        ++violations;
        if (std::isnan(got) || bits == 0xFC00u) ++m.nanInfCount;
        m.maxAbsErr = std::numeric_limits<double>::infinity();
      }
    } else if (!std::isfinite(got)) {
      ++m.nanInfCount;
      ++violations;
      m.maxAbsErr = std::numeric_limits<double>::infinity();
    } else if (got != 0.0f) {
      ++violations;
      m.maxAbsErr = std::max(m.maxAbsErr, std::abs(static_cast<double>(got)));
    }
  }
  m.relL2Err = (violations == 0u) ? 0.0 : m.maxAbsErr;
  m.passed = (m.poisonCount == 0u && m.nanInfCount == 0u && violations == 0u);
  std::ostringstream os;
  if (m.passed) os << (expectWidened ? "f32_widened_acc=0.0h" : "f16_hw_acc=+Inf(0x7c00)");
  else os << (expectWidened ? "expected_0.0h_got=0x" : "expected_+Inf_got=0x") << std::hex << sampleBits;
  m.note = os.str();
  return m;
}

OracleMetrics verifyGeGlu(const ManifestRow &row, const void *bufH, const void *bufO) {
  OracleMetrics m;
  const uint64_t totalOut = row.M * row.N, twoN = 2u * row.N;
  const OutputScan scan = scanOutputBuffer(bufO, row.outTy, totalOut);
  m.nanInfCount = scan.nanInfCount;
  m.poisonCount = scan.poisonCount;
  ErrAccum ea;
  auto checkElem = [&](uint64_t r, uint64_t c) {
    const double gate = static_cast<double>(readElemF32(bufH, row.inTy, r * twoN + c));
    const double up = static_cast<double>(readElemF32(bufH, row.inTy, r * twoN + row.N + c));
    const double ref = geluTanhF64(gate) * up;
    const double got = static_cast<double>(readElemF32(bufO, row.outTy, r * row.N + c));
    double elemTol = 2e-4 + 2e-4 * std::abs(ref);
    if (row.outTy == ml::DType::F16) elemTol = 2.0e-2 + 2.0e-2 * std::abs(ref);
    if (row.outTy == ml::DType::BF16) elemTol = 3.0e-2 + 3.0e-2 * std::abs(ref);
    ea.record(m, got, ref, elemTol);
  };
  visitOutCoords(row, totalOut, checkElem);
  ea.finalize(m, (row.outTy == ml::DType::F32) ? 1e-3 : 3e-2);
  return m;
}

OracleMetrics verifyGateUpGeGluFused(const ManifestRow &row, const void *bufA,
                                     const void *bufW, const void *bufO,
                                     RhsLayout rhsLayout, double geluCoeff) {
  OracleMetrics m;
  const uint64_t twoN = 2u * row.N;
  const OutputScan scan = scanOutputBuffer(bufO, row.outTy, row.M * row.N);
  m.nanInfCount = scan.nanInfCount;
  m.poisonCount = scan.poisonCount;
  const __uint128_t work = static_cast<__uint128_t>(row.M) * twoN * row.K;
  const RhsIndexing wIdx = makeRhsIndexing(rhsLayout, twoN, row.K);
  ErrAccum ea;
  auto checkElem = [&](uint64_t r, uint64_t c) {
    double gate = 0.0, up = 0.0, sumAbsG = 0.0, sumAbsU = 0.0;
    const uint64_t aBase = r * row.K;
    for (uint64_t k = 0; k < row.K; ++k) {
      const double a = static_cast<double>(readElemF32(bufA, row.inTy, aBase + k));
      const double pg = a * static_cast<double>(readElemF32(bufW, row.inTy, wIdx.at(k, c)));
      const double pu = a * static_cast<double>(readElemF32(bufW, row.inTy, wIdx.at(k, row.N + c)));
      gate += pg; up += pu;
      sumAbsG += std::abs(pg); sumAbsU += std::abs(pu);
    }
    const double gg = geluTanhF64(gate, geluCoeff);
    const double ref = gg * up;
    const double got = static_cast<double>(readElemF32(bufO, row.outTy, r * row.N + c));
    const double derivScale = 1.2 * std::abs(up) * sumAbsG + std::abs(gg) * sumAbsU + 1.0;
    ea.record(m, got, ref, contractionElemTol(row.outTy, 1e-3 + 5e-5 * derivScale));
  };
  if (work <= 64000000ULL) {
    for (uint64_t r = 0; r < row.M; ++r) {
      for (uint64_t c = 0; c < row.N; ++c) checkElem(r, c);
    }
  } else {
    for (const auto &[r, c] : buildSampleCoords(row.M, row.N, row.tileM, row.tileN)) checkElem(r, c);
  }
  ea.finalize(m, contractionRelTol(row.outTy, 2e-3));
  return m;
}

OracleMetrics verifySoftmax(const ManifestRow &row, const void *bufX, const void *bufO,
                            float invTemp = 1.0f, const void *bufRowMaxOrNull = nullptr) {
  OracleMetrics m;
  const OutputScan scan = scanOutputBuffer(bufO, row.outTy, row.M * row.N);
  m.nanInfCount = scan.nanInfCount;
  m.poisonCount = scan.poisonCount;
  if (bufRowMaxOrNull != nullptr) {
    const OutputScan maxScan = scanOutputBuffer(bufRowMaxOrNull, row.outTy, row.M);
    m.nanInfCount += maxScan.nanInfCount;
    m.poisonCount += maxScan.poisonCount;
  }
  ErrAccum ea;
  uint64_t auxMaxViolations = 0;
  const double elemTol = (row.outTy == ml::DType::F32) ? 1e-4 : (row.outTy == ml::DType::F16 ? 5e-3 : 1e-2);
  const double scaleD = static_cast<double>(invTemp);
  std::vector<double> rowExp(static_cast<size_t>(row.N));

  for (uint64_t r = 0; r < row.M; ++r) {
    const uint64_t base = r * row.N;
    double rowMax = -std::numeric_limits<double>::infinity();
    for (uint64_t c = 0; c < row.N; ++c) {
      rowMax = std::max(rowMax, static_cast<double>(readElemF32(bufX, row.inTy, base + c)) * scaleD);
    }
    if (bufRowMaxOrNull != nullptr) {
      const uint64_t prevV = ea.elemViolations;
      ea.record(m, static_cast<double>(readElemF32(bufRowMaxOrNull, row.outTy, r)), rowMax, 1e-6);
      if (ea.elemViolations > prevV) ++auxMaxViolations;
    }
    double denom = 0.0;
    for (uint64_t c = 0; c < row.N; ++c) {
      const double ex = std::exp(static_cast<double>(readElemF32(bufX, row.inTy, base + c)) * scaleD - rowMax);
      rowExp[static_cast<size_t>(c)] = ex;
      denom += ex;
    }
    const double invDenom = 1.0 / denom;
    for (uint64_t c = 0; c < row.N; ++c) {
      ea.record(m, static_cast<double>(readElemF32(bufO, row.outTy, base + c)),
                rowExp[static_cast<size_t>(c)] * invDenom, elemTol);
    }
  }
  ea.finalize(m, (row.outTy == ml::DType::F32) ? 1e-3 : 3e-2, false);
  if (!m.passed && auxMaxViolations > 0 && m.poisonCount == 0) {
    m.note = "aux_rowmax_violations=" + std::to_string(auxMaxViolations);
  } else if (m.passed) {
    if (bufRowMaxOrNull != nullptr) m.note = "aux_rowmax_ok=" + std::to_string(row.M);
    else if (invTemp != 1.0f) m.note = "inv_temp=2.0";
  }
  return m;
}

OracleMetrics verifyVocabOnline(const ManifestRow &row, const void *bufX,
                                const void *bufLse, const void *bufEnt, const void *bufMax) {
  OracleMetrics m;
  for (const void *buf : {bufLse, bufEnt, bufMax}) {
    const OutputScan s = scanOutputBuffer(buf, row.outTy, row.M);
    m.nanInfCount += s.nanInfCount;
    m.poisonCount += s.poisonCount;
  }
  ErrAccum ea;
  for (uint64_t r = 0; r < row.M; ++r) {
    const uint64_t base = r * row.N;
    double rowMax = -std::numeric_limits<double>::infinity();
    for (uint64_t c = 0; c < row.N; ++c) {
      rowMax = std::max(rowMax, static_cast<double>(readElemF32(bufX, row.inTy, base + c)));
    }
    double d = 0.0, e = 0.0;
    for (uint64_t c = 0; c < row.N; ++c) {
      const double z = static_cast<double>(readElemF32(bufX, row.inTy, base + c)) - rowMax;
      const double w = std::exp(z);
      d += w;
      e += w * z;
    }
    const double logD = std::log(d);
    const double refs[3] = {rowMax + logD, logD - (e / d), rowMax};
    const double gots[3] = {
      static_cast<double>(readElemF32(bufLse, row.outTy, r)),
      static_cast<double>(readElemF32(bufEnt, row.outTy, r)),
      static_cast<double>(readElemF32(bufMax, row.outTy, r)),
    };
    for (int k = 0; k < 3; ++k) {
      const double tol = (row.outTy == ml::DType::F32)
          ? (5e-4 + 5e-5 * std::abs(refs[k]))
          : (3e-2 + 2e-2 * std::abs(refs[k]));
      ea.record(m, gots[k], refs[k], tol);
    }
  }
  ea.finalize(m, (row.outTy == ml::DType::F32) ? 1e-3 : 3e-2, false);
  return m;
}

OracleMetrics verifyRowSum(const ManifestRow &row, const void *bufX, const void *bufO) {
  OracleMetrics m;
  const OutputScan scan = scanOutputBuffer(bufO, row.outTy, row.M);
  m.nanInfCount = scan.nanInfCount;
  m.poisonCount = scan.poisonCount;
  const double maxAbsTol = 1e-4 * std::sqrt(static_cast<double>(std::max<uint64_t>(1u, row.N)));
  ErrAccum ea;
  for (uint64_t r = 0; r < row.M; ++r) {
    double ref = 0.0;
    const uint64_t base = r * row.N;
    for (uint64_t c = 0; c < row.N; ++c) ref += static_cast<double>(readElemF32(bufX, row.inTy, base + c));
    ea.record(m, static_cast<double>(readElemF32(bufO, row.outTy, r)), ref, maxAbsTol);
  }
  ea.finalize(m, 1e-5);
  return m;
}

OracleMetrics verifyRowSumStrict(const ManifestRow &row, const void *bufX, const void *bufO) {
  OracleMetrics m;
  const OutputScan scan = scanOutputBuffer(bufO, row.outTy, row.M);
  m.nanInfCount = scan.nanInfCount;
  m.poisonCount = scan.poisonCount;
  ErrAccum ea;
  uint32_t maxUlpDiff = 0;
  for (uint64_t r = 0; r < row.M; ++r) {
    const float refF32 = rowSumExactF32Seq(bufX, row.inTy, r, row.N);
    const float gotF32 = readElemF32(bufO, row.outTy, r);
    const uint64_t prevV = ea.elemViolations;
    ea.record(m, static_cast<double>(gotF32), static_cast<double>(refF32), 1e-6);
    uint32_t ulp = 0;
    if (!std::isfinite(gotF32) || !std::isfinite(refF32)) {
      ulp = std::numeric_limits<uint32_t>::max();
    } else if (!(gotF32 == 0.0f && refF32 == 0.0f)) {
      const uint32_t gBits = std::bit_cast<uint32_t>(gotF32);
      const uint32_t rBits = std::bit_cast<uint32_t>(refF32);
      ulp = ((gBits >> 31u) != (rBits >> 31u))
          ? std::numeric_limits<uint32_t>::max()
          : (gBits > rBits ? gBits - rBits : rBits - gBits);
    }
    maxUlpDiff = std::max(maxUlpDiff, ulp);
    if (ea.elemViolations == prevV && row.outTy == ml::DType::F32 && ulp > 0u) ++ea.elemViolations;
  }
  ea.finalize(m, 1.0);
  if (m.passed && m.maxAbsErr > 1e-6) m.passed = false;
  if (!m.passed && m.poisonCount == 0) {
    m.note = "violations=" + std::to_string(ea.elemViolations) + ",maxUlp=" + std::to_string(maxUlpDiff);
  }
  return m;
}

OracleMetrics verifyRowSumI64(const ManifestRow &row, const void *bufX, const void *bufO) {
  OracleMetrics m;
  const auto *x = static_cast<const int64_t *>(bufX);
  const auto *o = static_cast<const int64_t *>(bufO);
  m.poisonCount = scanOutputBuffer(bufO, ml::DType::I64, row.M).poisonCount;
  ErrAccum ea;
  int64_t sampleGot = 0, sampleRef = 0;
  for (uint64_t r = 0; r < row.M; ++r) {
    int64_t ref = 0;
    for (uint64_t c = 0; c < row.N; ++c) ref += x[r * row.N + c];
    const int64_t got = o[r];
    if (r == 0u || (ea.elemViolations == 0u && got != ref)) {
      sampleGot = got;
      sampleRef = ref;
    }
    ea.record(m, static_cast<double>(got), static_cast<double>(ref), 0.0);
    if (got != ref && std::abs(static_cast<double>(got) - static_cast<double>(ref)) == 0.0) {
      ++ea.elemViolations;
    }
  }
  ea.finalize(m, 1.0, false);
  m.passed = (m.poisonCount == 0u && ea.elemViolations == 0u);
  if (m.passed) m.note = "i64_sum=" + std::to_string(sampleGot);
  else if (m.poisonCount == 0u) {
    m.note = "i64_mismatch(got=" + std::to_string(sampleGot) + ",ref=" + std::to_string(sampleRef) + ")";
  }
  return m;
}

OracleMetrics verifyRowSumBF16(const ManifestRow &row, const void *bufX, const void *bufO) {
  OracleMetrics m;
  const auto *x = static_cast<const uint16_t *>(bufX);
  const auto *o = static_cast<const uint16_t *>(bufO);
  const OutputScan scan = scanOutputBuffer(bufO, ml::DType::BF16, row.M);
  m.nanInfCount = scan.nanInfCount;
  m.poisonCount = scan.poisonCount;
  ErrAccum ea;
  float sampleGot = 0.0f, sampleRef = 0.0f;
  for (uint64_t r = 0; r < row.M; ++r) {
    uint16_t accBits = f32ToBf16(0.0f);
    for (uint64_t c = 0; c < row.N; ++c) {
      accBits = f32ToBf16(bf16ToF32(accBits) + bf16ToF32(x[r * row.N + c]));
    }
    const uint16_t gotBits = o[r];
    const float refF = bf16ToF32(accBits), gotF = bf16ToF32(gotBits);
    if (r == 0u || (ea.elemViolations == 0u && gotBits != accBits)) {
      sampleGot = gotF;
      sampleRef = refF;
    }
    const uint64_t prevV = ea.elemViolations;
    ea.record(m, static_cast<double>(gotF), static_cast<double>(refF), 0.0);
    if (gotBits == accBits) ea.elemViolations = prevV;
    else if (ea.elemViolations == prevV) ++ea.elemViolations;
  }
  ea.finalize(m, 1.0, false);
  m.passed = (m.nanInfCount == 0u && m.poisonCount == 0u && ea.elemViolations == 0u);
  std::ostringstream os;
  if (m.passed) os << "bf16_sum=" << std::fixed << std::setprecision(1) << sampleGot;
  else if (m.poisonCount > 0u) os << "unwritten=" << m.poisonCount;
  else os << "bf16_mismatch(got=" << std::fixed << std::setprecision(2) << sampleGot
          << ",ref=" << std::fixed << std::setprecision(2) << sampleRef << ")";
  m.note = os.str();
  return m;
}

struct OnlineVocabF64 {
  double m = -std::numeric_limits<double>::infinity();
  double d = 0.0;
  double w = 0.0;
  int32_t idx = std::numeric_limits<int32_t>::max();

  void push(double x, int32_t col) {
    if (d <= 0.0) { m = x; d = 1.0; w = 0.0; idx = col; return; }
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
      if (ex > 0.0) { w += ex * dz; d += ex; }
      if (x == m && col < idx) idx = col;
    }
  }

  static OnlineVocabF64 combine(const OnlineVocabF64 &a, const OnlineVocabF64 &b) {
    if (a.d <= 0.0) return b;
    if (b.d <= 0.0) return a;
    const double gm = std::max(a.m, b.m);
    const double dmA = gm - a.m, dmB = gm - b.m;
    const double scA = std::exp(-dmA), scB = std::exp(-dmB);
    const double wa = (scA > 0.0) ? ((a.w + a.d * dmA) * scA) : 0.0;
    const double wb = (scB > 0.0) ? ((b.w + b.d * dmB) * scB) : 0.0;
    const int32_t ni = (a.m > b.m) ? a.idx : ((b.m > a.m) ? b.idx : std::min(a.idx, b.idx));
    return {gm, a.d * scA + b.d * scB, wa + wb, ni};
  }
};

inline double applyVocabLogitF64(double raw, double invTemp, double softcap) {
  const double z = raw * invTemp;
  return (softcap > 0.0) ? (softcap * std::tanh(z / softcap)) : z;
}

inline void decodeContiguousToF64(const void *buf, ml::DType dt, uint64_t offset,
                                  uint64_t count, double *dst) {
  for (uint64_t i = 0; i < count; ++i) {
    dst[i] = static_cast<double>(readElemF32(buf, dt, offset + i));
  }
}

OracleMetrics verifyPackBlk64(const ManifestRow &row, const void *bufSrc, const void *bufBlk) {
  OracleMetrics m;
  const uint64_t nRows = row.M, kCols = row.N;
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
          const uint64_t dr = r - rb, srcRow = r * kCols;
          for (uint64_t c = c0; c < cEnd; ++c) {
            const UInt sBits = src[srcRow + c], dBits = dst[blkBase + c * 64u + dr];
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
      case ml::DType::F32:
        checkBitExact(uint32_t{0x7F800000u}, kPoisonBitsF32, [](uint32_t u) { return std::bit_cast<float>(u); });
        break;
      case ml::DType::F16:
        checkBitExact(uint16_t{0x7C00u}, kPoisonBitsF16, f16ToF32);
        break;
      case ml::DType::BF16:
        checkBitExact(uint16_t{0x7F80u}, kPoisonBitsBF16, bf16ToF32);
        break;
      case ml::DType::I64:
        checkBitExact(~uint64_t{0}, static_cast<uint64_t>(kPoisonI64),
                      [](uint64_t u) { return static_cast<float>(static_cast<int64_t>(u)); });
        break;
      default:
        break;
    }
  } else {
    for (uint64_t r = 0; r < nRows; ++r) {
      const uint64_t blkBase = (r / 64u) * (kCols * 64u), dr = r % 64u;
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
    m.note = (m.poisonCount > 0) ? ("unwritten=" + std::to_string(m.poisonCount))
                                 : ("bit_mismatches=" + std::to_string(bitMismatches));
  }
  return m;
}

void checkVocabRow(OracleMetrics &m, ErrAccum &ea, const OnlineVocabF64 &acc,
                   float gLse, float gEnt, float gMax, int32_t gIdx,
                   double tolBase, double tolScale, uint64_t &argmaxMismatches) {
  const double logD = std::log(acc.d);
  const double refs[3] = {acc.m + logD, logD + (acc.w / acc.d), acc.m};
  const double gots[3] = {static_cast<double>(gLse), static_cast<double>(gEnt), static_cast<double>(gMax)};
  for (int k = 0; k < 3; ++k) {
    if (!std::isfinite(gots[k])) ++m.nanInfCount;
    ea.record(m, gots[k], refs[k], tolBase + tolScale * std::abs(refs[k]));
  }
  if (gIdx != acc.idx) {
    ++argmaxMismatches;
    ++ea.elemViolations;
  }
  ++m.verifiedElems;
}

OracleMetrics verifyVocabFusedS2(const ManifestRow &row,
                                 const float *partMax, const float *partSum,
                                 const float *partW, const int32_t *partArgmax,
                                 const float *outLse, const float *outEnt,
                                 const float *outMax, const int32_t *outArgmax) {
  OracleMetrics m;
  ErrAccum ea;
  uint64_t argmaxMismatches = 0, maskedViolations = 0;

  for (uint64_t r = 0; r < row.M; ++r) {
    const uint64_t base = r * row.N;
    OnlineVocabF64 acc;
    for (uint64_t c = 0; c < row.N; ++c) {
      const double dc = static_cast<double>(partSum[base + c]);
      if (dc > 0.0) {
        acc = OnlineVocabF64::combine(
            acc, {static_cast<double>(partMax[base + c]), dc,
                  static_cast<double>(partW[base + c]), partArgmax[base + c]});
      }
    }

    const float gLse = outLse[r], gEnt = outEnt[r], gMax = outMax[r];
    const int32_t gIdx = outArgmax[r];
    for (float fv : {gLse, gEnt, gMax}) {
      if (std::bit_cast<uint32_t>(fv) == kPoisonBitsF32) ++m.poisonCount;
    }
    if (gIdx == kPoisonIdxI32) ++m.poisonCount;

    if (acc.d <= 0.0) {
      const bool lseOk = std::isinf(gLse) && (gLse < 0.0f);
      const bool entOk = std::isfinite(gEnt) && (gEnt == 0.0f);
      const bool maxOk = std::isinf(gMax) && (gMax < 0.0f);
      const bool idxOk = (gIdx == -1);
      if (std::isnan(gLse) || (std::isinf(gLse) && gLse > 0.0f)) ++m.nanInfCount;
      if (!std::isfinite(gEnt)) ++m.nanInfCount;
      if (std::isnan(gMax) || (std::isinf(gMax) && gMax > 0.0f)) ++m.nanInfCount;
      if (!lseOk || !entOk || !maxOk || !idxOk) {
        ++maskedViolations;
        ++ea.elemViolations;
        if (!idxOk) ++argmaxMismatches;
      }
      m.verifiedElems += 4u;
      continue;
    }

    checkVocabRow(m, ea, acc, gLse, gEnt, gMax, gIdx, 5e-4, 5e-5, argmaxMismatches);
  }

  ea.finalize(m, 1e-3, false);
  m.passed = m.passed && (argmaxMismatches == 0);
  if (!m.passed) {
    if (m.poisonCount > 0) m.note = "unwritten=" + std::to_string(m.poisonCount);
    else if (maskedViolations > 0) m.note = "all_masked_mismatch=" + std::to_string(maskedViolations);
    else if (argmaxMismatches > 0) m.note = "argmax_mismatch=" + std::to_string(argmaxMismatches);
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
  if (row.M == 0 || row.N == 0) { m.passed = true; return m; }

  for (const float *buf : {outLse, outEnt, outMax}) {
    const OutputScan s = scanOutputBuffer(buf, ml::DType::F32, row.M);
    m.nanInfCount += s.nanInfCount;
    m.poisonCount += s.poisonCount;
  }
  uint64_t oobArgmax = 0;
  for (uint64_t r = 0; r < row.M; ++r) {
    const int32_t ix = outArgmax[r];
    if (ix == kPoisonIdxI32) ++m.poisonCount;
    else if (ix < 0 || static_cast<uint64_t>(ix) >= row.N) ++oobArgmax;
  }

  const __uint128_t work = static_cast<__uint128_t>(row.M) * row.N * row.K;
  std::vector<uint64_t> selRows;
  if (work <= 64000000ULL || row.M <= 16u) {
    selRows.reserve(static_cast<size_t>(row.M));
    for (uint64_t r = 0; r < row.M; ++r) selRows.push_back(r);
  } else {
    constexpr uint64_t kSampled[16] = {
        0u, 1u, 7u, 8u, 15u, 31u, 32u, 63u, 64u, 95u, 127u, 128u, 160u, 191u, 223u, 255u};
    for (uint64_t cand : kSampled) {
      if (cand < row.M && (selRows.empty() || selRows.back() != cand)) selRows.push_back(cand);
    }
    if (selRows.empty() || selRows.back() != row.M - 1u) selRows.push_back(row.M - 1u);
  }

  const size_t numSel = selRows.size();
  const uint64_t K = row.K, N = row.N;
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

  std::vector<std::vector<OnlineVocabF64>> threadAcc(numThreads, std::vector<OnlineVocabF64>(numSel));
  auto worker = [&](size_t tid) {
    const uint64_t blkStart = (numBlocks * tid) / numThreads;
    const uint64_t blkEnd = (numBlocks * (tid + 1u)) / numThreads;
    std::vector<double> dots(numSel * 64u);
    double wChunk[64];
    auto &acc = threadAcc[tid];
    for (uint64_t nb = blkStart; nb < blkEnd; ++nb) {
      const uint64_t colBase = nb * 64u, validN = std::min<uint64_t>(64u, N - colBase);
      std::fill(dots.begin(), dots.end(), 0.0);
      const uint64_t bBase = (layout == RhsLayout::BlockedN64) ? (nb * (K * 64u)) : colBase;
      const uint64_t bStrideK = (layout == RhsLayout::BlockedN64) ? 64u : N;
      for (uint64_t k = 0; k < K; ++k) {
        decodeContiguousToF64(bufB, row.inTy, bBase + k * bStrideK, validN, wChunk);
        for (size_t ri = 0; ri < numSel; ++ri) {
          const double a = aRows[ri * static_cast<size_t>(K) + static_cast<size_t>(k)];
          double *dRow = &dots[ri * 64u];
          for (uint64_t dn = 0; dn < validN; ++dn) dRow[dn] += a * wChunk[dn];
        }
      }
      for (uint64_t dn = 0; dn < validN; ++dn) {
        const uint64_t col = colBase + dn;
        if (maskOrNull != nullptr && maskOrNull[col] == 0) continue;
        const int32_t colI32 = static_cast<int32_t>(col);
        for (size_t ri = 0; ri < numSel; ++ri) {
          acc[ri].push(applyVocabLogitF64(dots[ri * 64u + dn], static_cast<double>(invTemp),
                                          static_cast<double>(softcap)),
                       colI32);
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

  ErrAccum ea;
  uint64_t argmaxMismatches = 0;
  for (size_t ri = 0; ri < numSel; ++ri) {
    OnlineVocabF64 acc = threadAcc[0][ri];
    for (size_t t = 1; t < numThreads; ++t) acc = OnlineVocabF64::combine(acc, threadAcc[t][ri]);
    const uint64_t r = selRows[ri];
    checkVocabRow(m, ea, acc, outLse[r], outEnt[r], outMax[r], outArgmax[r], 5e-3, 5e-4, argmaxMismatches);
  }

  ea.finalize(m, 2e-3);
  m.passed = m.passed && (oobArgmax == 0 && argmaxMismatches == 0);
  if (!m.passed && m.poisonCount == 0) {
    if (oobArgmax > 0) m.note = "oob_argmax=" + std::to_string(oobArgmax);
    else if (argmaxMismatches > 0) m.note = "argmax_mismatch=" + std::to_string(argmaxMismatches);
  }
  return m;
}

OracleMetrics verifyScSparseTop64(const ManifestRow &row,
                                  const int32_t *idx, const float *prob,
                                  const void *emb, const void *out) {
  OracleMetrics m;
  const OutputScan scan = scanOutputBuffer(out, row.outTy, row.M * row.N);
  m.nanInfCount = scan.nanInfCount;
  m.poisonCount = scan.poisonCount;

  ErrAccum ea;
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
      const double got = static_cast<double>(readElemF32(out, row.outTy, outBase + c));
      ea.record(m, got, rowRef[static_cast<size_t>(c)],
                contractionElemTol(row.outTy, 2e-4 + 5e-5 * rowSumAbs[static_cast<size_t>(c)]));
    }
  }
  ea.finalize(m, contractionRelTol(row.outTy, 1e-3));
  return m;
}

// ---------------------------------------------------------------------------
// 7. Throughput Formulas
// ---------------------------------------------------------------------------

void computeThroughput(KernelResult &res) {
  if (res.status == RunStatus::RuntimeFail ||
      !res.timing.wallP50Ms || *res.timing.wallP50Ms <= 0.0) {
    return;
  }
  const double wallMs = *res.timing.wallP50Ms;
  const double inB = static_cast<double>(ml::dtypeInfo(res.row.inTy).elem_bytes);
  const double outB = static_cast<double>(ml::dtypeInfo(res.row.outTy).elem_bytes);
  const double M = static_cast<double>(res.row.M);
  const double N = static_cast<double>(res.row.N);
  const double K = static_cast<double>(res.row.K);
  double bytes = 0.0, flops = 0.0;

  switch (res.row.kind) {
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
      bytes = (M * N) * inB + (static_cast<double>(roundUp64(res.row.M)) * N) * outB;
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
  }
  res.tflops = flops / (wallMs * 1e9);
  res.gbps = bytes / (wallMs * 1e6);
}

// ---------------------------------------------------------------------------
// 8. Digest-Bound Execution via idris::ml::MetalSession
// ---------------------------------------------------------------------------

std::string extractShaderMetaNote(const std::string &src) {
  std::string accFrag = "scalar";
  if (src.find("simdgroup_half8x8 acc") != std::string::npos) accFrag = "simdgroup_half8x8";
  else if (src.find("simdgroup_float8x8 acc") != std::string::npos) accFrag = "simdgroup_float8x8";

  std::string contract;
  constexpr std::string_view kHdr = "// idris-mma-contract:";
  const size_t hdrPos = src.find(kHdr);
  if (hdrPos != std::string::npos) {
    const size_t lineEnd = src.find('\n', hdrPos);
    const std::string_view line = (lineEnd == std::string::npos)
        ? std::string_view(src).substr(hdrPos)
        : std::string_view(src).substr(hdrPos, lineEnd - hdrPos);
    constexpr std::string_view kKey = "contract=";
    if (const size_t cPos = line.find(kKey); cPos != std::string_view::npos) {
      const std::string_view rest = line.substr(cPos + kKey.size());
      const size_t tokEnd = rest.find_first_of(" \t\r\n,;");
      contract = std::string(tokEnd == std::string_view::npos ? rest : rest.substr(0, tokEnd));
    }
  }
  return contract.empty() ? ("acc_frag=" + accFrag)
                          : ("contract=" + contract + ",acc_frag=" + accFrag);
}

std::string appendMetaNote(const std::string &baseNote, const std::string &metaNote) {
  if (metaNote.empty()) return baseNote;
  return baseNote.empty() ? metaNote : (baseNote + ";" + metaNote);
}

struct ExpectedScalars {
  ml::ResolvedScalarArg entries[3]{};
  size_t count = 0;
  void push(uint32_t slot, int64_t val) { entries[count++] = {slot, val}; }
  void pushFloat(uint32_t slot, float val) { entries[count++] = {slot, val}; }
};

ExpectedScalars buildExpectedScalars(const ManifestRow &row) {
  ExpectedScalars es;
  const int64_t mVal = static_cast<int64_t>(row.M);
  const int64_t nVal = static_cast<int64_t>(row.N);
  switch (row.kind) {
    case KernelKind::Softmax:
    case KernelKind::SoftmaxStrict:
    case KernelKind::RowSum:
    case KernelKind::RowSumStrict:
    case KernelKind::RowSumI64:
    case KernelKind::RowSumBF16:
      es.push(2u, mVal); es.push(3u, nVal); break;
    case KernelKind::SoftmaxTemp:
      es.push(2u, mVal); es.push(3u, nVal); es.pushFloat(4u, kSoftmaxTempInvTemp); break;
    case KernelKind::SoftmaxAux:
      es.push(3u, mVal); es.push(4u, nVal); break;
    case KernelKind::VocabOnline:
      es.push(4u, mVal); es.push(5u, nVal); break;
    case KernelKind::VocabFusedS1:
    case KernelKind::VocabFusedS1Masked:
      es.pushFloat(6u, vocabFusedInvTemp(row)); es.pushFloat(7u, kVocabSoftcap); break;
    case KernelKind::VocabFusedS2:
      es.push(8u, mVal); es.push(9u, nVal); break;
    default:
      break;
  }
  return es;
}

bool matchesWorkload(const ManifestRow &r, const ml::ValidatedPlan &plan) {
  using T = ml::DType;
  using K = KernelKind;
  const auto &kernel = plan.kernels().front();
  const auto &program = plan.program(kernel);
  const auto expected = buildExpectedScalars(r);
  const auto resolved = ml::resolvePlanDispatches(plan, ml::ExtentValues::forPlan(plan));
  if (!resolved || resolved->per_topo_kernel.size() != 1u) return false;
  if (const auto *ld = std::get_if<ml::LaunchDispatch>(&resolved->per_topo_kernel.front())) {
    if (!r.M || ld->grid_x != r.gridX || ld->grid_y != r.gridY || ld->grid_z != r.gridZ ||
        ld->tg_x != r.blockX || ld->tg_y != r.blockY || ld->tg_z != r.blockZ) return false;
  } else if (r.M || r.gridX || r.gridY || r.gridZ) {
    return false;
  }
  if (!r.N || !plan.laws().empty() || kernel.base != ml::AddressBase::DenseView ||
      kernel.grid_x.value != r.gridX || kernel.grid_y.value != r.gridY || kernel.grid_z.value != r.gridZ ||
      kernel.tg_x != r.blockX || kernel.tg_y != r.blockY || kernel.tg_z != r.blockZ ||
      program.static_scratch + program.dynamic_scratch != r.sharedBytes ||
      bool(program.features & 1u) != r.usesMma || r.usesMma != (r.launchMode == LaunchMode::TiledMma) ||
      r.usesWarp != (r.launchMode == LaunchMode::WarpPerRow || r.launchMode == LaunchMode::GroupPerRow) ||
      kernel.bindings.size() != kindInfo(r.kind).expectedMaxSlot + 1 ||
      plan.allocations().size() + expected.count != kernel.bindings.size()) {
    return false;
  }
  for (size_t i = 0; i < expected.count; ++i) {
    const auto &s = expected.entries[i];
    if (s.slot >= kernel.bindings.size()) return false;
    const auto *c = std::get_if<ml::ScalarConstArg>(&kernel.bindings[s.slot].payload);
    if (!c || !std::visit([&]<class A>(const A &v) {
          const auto *p = std::get_if<A>(&c->value);
          return p && !std::memcmp(p, &v, sizeof(A));
        }, s.value)) {
      return false;
    }
  }

  unsigned roots = 0;
  auto port = [&](unsigned slot, T type, __uint128_t rows, uint64_t cols, bool write = false) {
    const auto *arg = std::get_if<ml::BufferArg>(&kernel.bindings[slot].payload);
    if (!arg || arg->access != (write ? ml::BindingAccess::WriteOnly : ml::BindingAccess::ReadOnly)) return false;
    const auto &v = plan.views()[arg->view_idx];
    const auto &a = plan.allocations()[v.alloc_idx];
    const unsigned bit = 1u << v.alloc_idx;
    if ((roots & bit) || v.dtype != type || v.rows != rows || v.cols != cols || v.byte_offset ||
        rows * cols * ml::dtypeInfo(type).elem_bytes != a.byte_size) return false;
    roots |= bit;
    const auto *caller = std::get_if<ml::CallerSupplied>(&a.backing);
    return write ? (a.role == ml::BufferRole::CallerOutput && std::holds_alternative<ml::ZeroInit>(a.backing))
                 : (a.role == ml::BufferRole::CallerInput && caller && !caller->typed_file);
  };
  const auto m = r.M, n = r.N, k = r.K;
  const auto x = r.inTy, y = r.outTy;
  const bool f32 = (x == T::F32 && y == T::F32);
  const auto packed = [](uint64_t rows, uint64_t cols) { return __uint128_t(roundUp64(rows) / 64u) * cols; };
  const auto stats = [&](unsigned start, uint64_t width, bool write) {
    for (unsigned j = 0; j < 4; ++j) {
      if (!port(start + j, j == 3 ? T::I32 : T::F32, m, width, write)) return false;
    }
    return true;
  };
  if ((x == T::I64 || y == T::I64) && r.kind != K::RowSumI64) return false;
  switch (r.kind) {
    case K::DenseF16Acc: case K::F16AccOverflow: case K::F16AccOverflowWidened:
      if (x != T::F16 || y != T::F16) return false;
      [[fallthrough]];
    case K::Dense: case K::DenseExact: case K::DenseBT: case K::DenseBf16ViaF16:
    case K::DenseBlk64: case K::GateUpGeGluFused: case K::GateUpGeGluFusedBT: case K::GateUpBadConst: {
      const bool flipped = (r.kind == K::DenseBT || r.kind == K::GateUpGeGluFusedBT);
      const bool gate = (r.kind == K::GateUpGeGluFused || r.kind == K::GateUpGeGluFusedBT ||
                         r.kind == K::GateUpBadConst);
      const auto width = gate ? n * 2 : n;
      return k && port(0, x, m, k) && port(2, y, m, n, true) &&
             (r.kind == K::DenseBlk64 ? port(1, x, packed(n, k), 64)
                                      : (flipped ? port(1, x, width, k) : port(1, x, k, width)));
    }
    case K::PackBlk64: return !k && x == y && port(0, x, m, n) && port(1, y, packed(m, n), 64, true);
    case K::GeGlu: return !k && f32 && port(0, x, m, 2 * n) && port(1, y, m, n, true);
    case K::Softmax: case K::SoftmaxStrict: case K::SoftmaxTemp: case K::SoftmaxAux:
      return !k && f32 && port(0, x, m, n) && port(1, y, m, n, true) &&
             (r.kind != K::SoftmaxAux || port(2, y, m, 1, true));
    case K::RowSum: case K::RowSumStrict: case K::RowSumI64: case K::RowSumBF16:
      return !k && x == y &&
             x == (r.kind == K::RowSumI64 ? T::I64 : r.kind == K::RowSumBF16 ? T::BF16 : T::F32) &&
             port(0, x, m, n) && port(1, y, m, 1, true);
    case K::VocabOnline:
      return !k && f32 && port(0, x, m, n) && port(1, y, m, 1, true) &&
             port(2, y, m, 1, true) && port(3, y, m, 1, true);
    case K::VocabFusedS1: case K::VocabFusedS1Masked:
      return k && y == T::F32 && port(0, x, m, k) && stats(2, r.gridX, true) &&
             (vocabFusedRhsLayout(n) == RhsLayout::BlockedN64 ? port(1, x, packed(n, k), 64)
                                                              : port(1, x, k, n)) &&
             (r.kind != K::VocabFusedS1Masked || port(8, T::I32, 1, n));
    case K::VocabFusedS2: return !k && f32 && stats(0, n, false) && stats(4, 1, true);
    case K::ScSparseTop64:
      return k == 64 && x == T::F16 && y == T::F32 && port(0, T::I32, m, k) && port(1, T::F32, m, k) &&
             plan.hasIndexLaw(plan.views()[std::get<ml::BufferArg>(kernel.bindings[0].payload).view_idx].alloc_idx) &&
             port(2, x, kScSparseVocab, n) && port(3, y, m, n, true);
  }
}

struct PreparedSession {
  std::optional<ml::MetalSession> session;
  double compileMs = 0.0;
  RunStatus failStatus = RunStatus::CompileFail;
  std::string errMsg;
  std::string metaNote;
};

PreparedSession prepareShader(uint64_t expectedRegistryId, const ManifestRow &row,
                              const std::string &label) {
  PreparedSession ps;
  auto plan = ml::readPlan(row.plan, row.expectedDigest);
  if (!plan || plan->profile() != ml::Profile::M2Max || plan->kernels().size() != 1 ||
      plan->program(plan->kernels().front()).entry != row.name || !matchesWorkload(row, *plan)) {
    std::cerr << "runner: " << row.name << ": "
              << (plan ? "expected one matching Metal kernel" : ml::formatError(plan.error())) << "\n";
    std::exit(2);
  }
  ps.metaNote = extractShaderMetaNote(plan->program(plan->kernels().front()).source);
  auto session = ml::MetalSession::create(std::move(*plan));
  if (!session || session->deviceInfo().registry_id != expectedRegistryId) {
    ps.errMsg = session ? "device_mismatch" : ml::formatError(session.error());
    return ps;
  }
  const auto start = Clock::now();
  auto ready = session->prepare();
  ps.compileMs = ready ? ready->compile_ms
                       : std::chrono::duration<double, std::milli>(Clock::now() - start).count();
  if (!ready) {
    ps.errMsg = ml::formatError(ready.error());
  } else if (auto info = session->pipelineInfo(0); !info || !info->compiler_warnings.empty()) {
    ps.errMsg = info ? info->compiler_warnings : "missing_pipeline";
  } else {
    ps.session.emplace(std::move(*session));
  }
  if (!ps.session) {
    std::cerr << "[" << label << "] COMPILE_FAIL " << row.name << ": "
              << sanitizeOneLine(ps.errMsg, 240) << "\n";
  }
  return ps;
}

struct PackTimingCache {
  struct Entry { ml::DType dt; uint64_t nRows, kCols; double p50Ms; };
  std::vector<Entry> exactEntries;
  std::optional<double> byDType[8];

  void record(ml::DType dt, uint64_t nRows, uint64_t kCols, double p50Ms) {
    exactEntries.push_back({dt, nRows, kCols, p50Ms});
    byDType[static_cast<size_t>(dt)] = p50Ms;
  }

  std::optional<double> lookup(ml::DType dt, uint64_t nRows, uint64_t kCols) const {
    for (auto it = exactEntries.rbegin(); it != exactEntries.rend(); ++it) {
      if (it->dt == dt && it->nRows == nRows && it->kCols == kCols) return it->p50Ms;
    }
    return byDType[static_cast<size_t>(dt)];
  }
};

std::string formatDenseBlk64Note(ml::DType inTy, uint64_t N, uint64_t K,
                                 const PackTimingCache &packCache,
                                 const std::string &baseNote) {
  const double extraMiB =
      static_cast<double>(roundUp64(N) * K * ml::dtypeInfo(inTy).elem_bytes) / (1024.0 * 1024.0);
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

ml::AllocIdx slotAlloc(const ml::ValidatedPlan &plan, uint32_t slot) {
  return plan.views()[std::get<ml::BufferArg>(plan.kernels().front().bindings[slot].payload).view_idx].alloc_idx;
}

void *slotPtr(ml::MetalSession &s, uint32_t slot) {
  return s.residentBuffer(slotAlloc(s.plan(), slot)).data();
}

const void *slotCPtr(const ml::MetalSession &s, uint32_t slot) {
  return s.residentBuffer(slotAlloc(s.plan(), slot)).data();
}

std::string populateInputs(const ManifestRow &row, ml::MetalSession &s) {
  switch (row.kind) {
    case KernelKind::Dense:
    case KernelKind::DenseF16Acc:
    case KernelKind::DenseExact:
    case KernelKind::DenseBT:
    case KernelKind::DenseBf16ViaF16:
      populateMatmulInputs(slotPtr(s, 0), slotPtr(s, 1), row.M, row.N, row.K,
                           row.inTy, row.kind == KernelKind::DenseExact, 1.0f);
      break;
    case KernelKind::F16AccOverflow:
    case KernelKind::F16AccOverflowWidened:
      populateF16OverflowInputs(slotPtr(s, 0), slotPtr(s, 1), row.M, row.N, row.K);
      break;
    case KernelKind::PackBlk64:
      populatePackBlk64Input(slotPtr(s, 0), row.M, row.N, row.inTy);
      break;
    case KernelKind::DenseBlk64:
      populateBlockedN64Inputs(slotPtr(s, 0), slotPtr(s, 1), row.M, row.N, row.K, row.inTy, 1.0f);
      break;
    case KernelKind::GeGlu:
      populateGeGluInput(slotPtr(s, 0), row.M, row.N, row.inTy);
      break;
    case KernelKind::GateUpGeGluFused:
    case KernelKind::GateUpGeGluFusedBT:
    case KernelKind::GateUpBadConst:
      populateMatmulInputs(slotPtr(s, 0), slotPtr(s, 1), row.M, 2u * row.N, row.K,
                           row.inTy, false, 1.5f);
      break;
    case KernelKind::Softmax:
    case KernelKind::SoftmaxStrict:
    case KernelKind::SoftmaxTemp:
    case KernelKind::VocabOnline:
    case KernelKind::SoftmaxAux:
      populateLogitInput(slotPtr(s, 0), row.M, row.N, row.inTy);
      break;
    case KernelKind::RowSum:
    case KernelKind::RowSumStrict:
      populateRowSumInput(slotPtr(s, 0), row.M, row.N, row.inTy, row.kind == KernelKind::RowSumStrict);
      break;
    case KernelKind::RowSumI64:
      populateRowSumI64Input(slotPtr(s, 0), row.M, row.N);
      break;
    case KernelKind::RowSumBF16:
      std::fill_n(static_cast<uint16_t *>(slotPtr(s, 0)), row.M * row.N, f32ToBf16(1.0f));
      break;
    case KernelKind::VocabFusedS1:
    case KernelKind::VocabFusedS1Masked:
      populateVocabFusedInputs(row, slotPtr(s, 0), slotPtr(s, 1),
                               row.kind == KernelKind::VocabFusedS1Masked ? slotPtr(s, 8) : nullptr);
      break;
    case KernelKind::VocabFusedS2:
      populateVocabFusedS2Inputs(row.M, row.N,
                                 static_cast<float *>(slotPtr(s, 0)),
                                 static_cast<float *>(slotPtr(s, 1)),
                                 static_cast<float *>(slotPtr(s, 2)),
                                 static_cast<int32_t *>(slotPtr(s, 3)));
      break;
    case KernelKind::ScSparseTop64: {
      populateScSparseInputs(slotPtr(s, 0), slotPtr(s, 1), slotPtr(s, 2),
                             row.M, row.N, row.K, row.inTy);
      const auto *ids = static_cast<const int32_t *>(slotCPtr(s, 0));
      for (uint64_t i = 0; i < row.M * row.K; ++i) {
        if (static_cast<uint64_t>(ids[i]) >= kScSparseVocab) return "sparse_index_out_of_range";
      }
      break;
    }
  }
  return {};
}

void poisonOutputs(const ManifestRow &row, ml::MetalSession &s, ml::MetalSession *s2OrNull = nullptr) {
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
      fillPoison(slotPtr(s, 2), row.outTy, row.M * row.N);
      break;
    case KernelKind::PackBlk64:
      fillPoison(slotPtr(s, 1), row.outTy, roundUp64(row.M) * row.N);
      break;
    case KernelKind::GeGlu:
    case KernelKind::Softmax:
    case KernelKind::SoftmaxStrict:
    case KernelKind::SoftmaxTemp:
      fillPoison(slotPtr(s, 1), row.outTy, row.M * row.N);
      break;
    case KernelKind::SoftmaxAux:
      fillPoison(slotPtr(s, 1), row.outTy, row.M * row.N);
      fillPoison(slotPtr(s, 2), row.outTy, row.M);
      break;
    case KernelKind::RowSum:
    case KernelKind::RowSumStrict:
    case KernelKind::RowSumI64:
    case KernelKind::RowSumBF16:
      fillPoison(slotPtr(s, 1), row.outTy, row.M);
      break;
    case KernelKind::VocabOnline:
      fillPoison(slotPtr(s, 1), row.outTy, row.M);
      fillPoison(slotPtr(s, 2), row.outTy, row.M);
      fillPoison(slotPtr(s, 3), row.outTy, row.M);
      break;
    case KernelKind::VocabFusedS1:
    case KernelKind::VocabFusedS1Masked:
      for (uint32_t j = 0; j < 3u; ++j) fillPoison(slotPtr(s, 2u + j), ml::DType::F32, row.M * row.gridX);
      fillPoisonI32(slotPtr(s, 5), row.M * row.gridX);
      if (s2OrNull) {
        for (uint32_t j = 0; j < 3u; ++j) fillPoison(slotPtr(*s2OrNull, 4u + j), ml::DType::F32, row.M);
        fillPoisonI32(slotPtr(*s2OrNull, 7), row.M);
      }
      break;
    case KernelKind::VocabFusedS2:
      for (uint32_t j = 0; j < 3u; ++j) fillPoison(slotPtr(s, 4u + j), ml::DType::F32, row.M);
      fillPoisonI32(slotPtr(s, 7), row.M);
      break;
    case KernelKind::ScSparseTop64:
      fillPoison(slotPtr(s, 3), row.outTy, row.M * row.N);
      break;
  }
}

OracleMetrics runDenseOraclePtrs(const ManifestRow &row, const void *ptrA, const void *ptrB, const void *ptrC) {
  switch (row.kind) {
    case KernelKind::Dense:
      return verifyDenseMatmul(row, ptrA, ptrB, ptrC, DenseOracleMode::Fp64Ref, RhsLayout::RowMajorKN);
    case KernelKind::DenseBf16ViaF16:
      return verifyDenseMatmul(row, ptrA, ptrB, ptrC, DenseOracleMode::Bf16ViaF16, RhsLayout::RowMajorKN);
    case KernelKind::DenseF16Acc:
      return verifyDenseMatmul(row, ptrA, ptrB, ptrC, DenseOracleMode::Fp16AccRef, RhsLayout::RowMajorKN);
    case KernelKind::DenseExact:
      return verifyDenseMatmul(row, ptrA, ptrB, ptrC, DenseOracleMode::ExactF32Seq, RhsLayout::RowMajorKN);
    case KernelKind::DenseBT:
      return verifyDenseMatmul(row, ptrA, ptrB, ptrC, DenseOracleMode::Fp64Ref, RhsLayout::TransNK);
    case KernelKind::DenseBlk64:
      return verifyDenseMatmul(row, ptrA, ptrB, ptrC, DenseOracleMode::Fp64Ref, RhsLayout::BlockedN64);
    default:
      return {};
  }
}

OracleMetrics runOracle(const ManifestRow &row, const ml::MetalSession &s,
                        const ml::MetalSession *s2OrNull = nullptr) {
  switch (row.kind) {
    case KernelKind::Dense:
    case KernelKind::DenseF16Acc:
    case KernelKind::DenseExact:
    case KernelKind::DenseBT:
    case KernelKind::DenseBlk64:
    case KernelKind::DenseBf16ViaF16:
      return runDenseOraclePtrs(row, slotCPtr(s, 0), slotCPtr(s, 1), slotCPtr(s, 2));
    case KernelKind::F16AccOverflow:
      return verifyF16AccOverflow(row, slotCPtr(s, 2), false);
    case KernelKind::F16AccOverflowWidened:
      return verifyF16AccOverflow(row, slotCPtr(s, 2), true);
    case KernelKind::PackBlk64:
      return verifyPackBlk64(row, slotCPtr(s, 0), slotCPtr(s, 1));
    case KernelKind::GeGlu:
      return verifyGeGlu(row, slotCPtr(s, 0), slotCPtr(s, 1));
    case KernelKind::GateUpGeGluFused:
      return verifyGateUpGeGluFused(row, slotCPtr(s, 0), slotCPtr(s, 1), slotCPtr(s, 2),
                                    RhsLayout::RowMajorKN, kGeluCoeffStd);
    case KernelKind::GateUpGeGluFusedBT:
      return verifyGateUpGeGluFused(row, slotCPtr(s, 0), slotCPtr(s, 1), slotCPtr(s, 2),
                                    RhsLayout::TransNK, kGeluCoeffStd);
    case KernelKind::GateUpBadConst:
      return verifyGateUpGeGluFused(row, slotCPtr(s, 0), slotCPtr(s, 1), slotCPtr(s, 2),
                                    RhsLayout::RowMajorKN, kGeluCoeffBad);
    case KernelKind::Softmax:
    case KernelKind::SoftmaxStrict:
      return verifySoftmax(row, slotCPtr(s, 0), slotCPtr(s, 1));
    case KernelKind::SoftmaxTemp:
      return verifySoftmax(row, slotCPtr(s, 0), slotCPtr(s, 1), kSoftmaxTempInvTemp);
    case KernelKind::SoftmaxAux:
      return verifySoftmax(row, slotCPtr(s, 0), slotCPtr(s, 1), 1.0f, slotCPtr(s, 2));
    case KernelKind::RowSum:
      return verifyRowSum(row, slotCPtr(s, 0), slotCPtr(s, 1));
    case KernelKind::RowSumStrict:
      return verifyRowSumStrict(row, slotCPtr(s, 0), slotCPtr(s, 1));
    case KernelKind::RowSumI64:
      return verifyRowSumI64(row, slotCPtr(s, 0), slotCPtr(s, 1));
    case KernelKind::RowSumBF16:
      return verifyRowSumBF16(row, slotCPtr(s, 0), slotCPtr(s, 1));
    case KernelKind::VocabOnline:
      return verifyVocabOnline(row, slotCPtr(s, 0), slotCPtr(s, 1), slotCPtr(s, 2), slotCPtr(s, 3));
    case KernelKind::VocabFusedS1:
    case KernelKind::VocabFusedS1Masked:
      return verifyVocabFusedPipeline(
          row, slotCPtr(s, 0), slotCPtr(s, 1),
          row.kind == KernelKind::VocabFusedS1Masked ? static_cast<const int32_t *>(slotCPtr(s, 8)) : nullptr,
          vocabFusedInvTemp(row), kVocabSoftcap,
          static_cast<const float *>(slotCPtr(*s2OrNull, 4)),
          static_cast<const float *>(slotCPtr(*s2OrNull, 5)),
          static_cast<const float *>(slotCPtr(*s2OrNull, 6)),
          static_cast<const int32_t *>(slotCPtr(*s2OrNull, 7)));
    case KernelKind::VocabFusedS2:
      return verifyVocabFusedS2(
          row, static_cast<const float *>(slotCPtr(s, 0)), static_cast<const float *>(slotCPtr(s, 1)),
          static_cast<const float *>(slotCPtr(s, 2)), static_cast<const int32_t *>(slotCPtr(s, 3)),
          static_cast<const float *>(slotCPtr(s, 4)), static_cast<const float *>(slotCPtr(s, 5)),
          static_cast<const float *>(slotCPtr(s, 6)), static_cast<const int32_t *>(slotCPtr(s, 7)));
    case KernelKind::ScSparseTop64:
      return verifyScSparseTop64(row, static_cast<const int32_t *>(slotCPtr(s, 0)),
                                 static_cast<const float *>(slotCPtr(s, 1)),
                                 slotCPtr(s, 2), slotCPtr(s, 3));
  }
}

void recordResultMemory(KernelResult &res, double beforeMiB, double &peakMiB) {
  const MemSampleMiB now = sampleMemMiB();
  peakMiB = std::max(peakMiB, now.curMiB);
  res.physFootprintMiB = now.curMiB;
  res.peakPhysMiB = peakMiB;
  res.deltaPhysMiB = std::max(0.0, peakMiB - beforeMiB);
}

struct StepTiming {
  double wallMs = 0.0;
  std::optional<double> gpuMs;
  double s1WallMs = 0.0, s2WallMs = 0.0;
  std::optional<double> s1GpuMs, s2GpuMs;
};

template <class StepFn, class OracleFn>
bool runVerifyWarmupTimed(KernelResult &res, const std::string &shaderMetaNote,
                          const PacingConfig &pacing, uint64_t warmups, uint64_t runs,
                          double beforeMiB, double &peakMiB,
                          StepFn &&stepFn, OracleFn &&oracleFn,
                          std::vector<double> &wallTimesMs, std::vector<double> &gpuTimesMs,
                          std::vector<StepTiming> *detailedOut = nullptr) {
  StepTiming vt{};
  std::string errMsg;
  if (!stepFn("verify", nullptr, vt, errMsg)) {
    res.status = RunStatus::RuntimeFail;
    res.counts.failedRuns = 1u;
    res.note = appendMetaNote(errMsg, shaderMetaNote);
    recordResultMemory(res, beforeMiB, peakMiB);
    return false;
  }
  peakMiB = std::max(peakMiB, sampleMemMiB().curMiB);
  const OracleMetrics om = oracleFn();
  res.maxAbsErr = om.maxAbsErr;
  res.relL2Err = om.relL2Err;
  res.nanInfCount = om.nanInfCount;
  res.verifiedElems = om.verifiedElems;
  res.status = om.passed ? RunStatus::Pass : RunStatus::Fail;
  res.note = om.note;
  pacing.sleepBetweenRuns();

  for (uint64_t w = 0; w < warmups; ++w) {
    StepTiming wt{};
    if (!stepFn("warmup_" + std::to_string(w) + "/" + std::to_string(warmups), nullptr, wt, errMsg)) {
      res.status = RunStatus::RuntimeFail;
      res.counts.failedRuns = 1u;
      res.note = appendMetaNote(errMsg, shaderMetaNote);
      recordResultMemory(res, beforeMiB, peakMiB);
      return false;
    }
    ++res.counts.warmups;
    pacing.sleepBetweenRuns();
  }

  wallTimesMs.reserve(static_cast<size_t>(std::max<uint64_t>(1u, runs)));
  gpuTimesMs.reserve(static_cast<size_t>(std::max<uint64_t>(1u, runs)));
  for (uint64_t r = 0; r < runs; ++r) {
    ++res.counts.startedRuns;
    StepTiming rt{};
    if (!stepFn("run_" + std::to_string(r) + "/" + std::to_string(runs), &res.counts, rt, errMsg)) {
      ++res.counts.failedRuns;
      res.status = RunStatus::RuntimeFail;
      res.timing = summarizeClocks(wallTimesMs, gpuTimesMs, res.counts.completedRuns);
      res.note = appendMetaNote(errMsg, shaderMetaNote);
      recordResultMemory(res, beforeMiB, peakMiB);
      return false;
    }
    ++res.counts.completedRuns;
    wallTimesMs.push_back(rt.wallMs);
    if (rt.gpuMs) gpuTimesMs.push_back(*rt.gpuMs);
    if (detailedOut) detailedOut->push_back(rt);
    pacing.sleepBetweenRuns();
  }

  res.timing = summarizeClocks(wallTimesMs, gpuTimesMs, res.counts.completedRuns);
  computeThroughput(res);
  return true;
}

KernelResult executeVocabFusedPipeline(
    ml::MetalSession &s1, ml::MetalSession &s2, const ManifestRow &row,
    const std::string &label, const PacingConfig &pacing, double compileMs,
    const std::string &shaderMetaNote, uint64_t warmups, uint64_t runs,
    double beforeMiB, double &peakMiB) {
  KernelResult res = makeBaseResult(row, label, pacing);
  res.compileMs = compileMs;
  poisonOutputs(row, s1, &s2);

  auto step = [&](const std::string &phase, RunAccounting *counts, StepTiming &st, std::string &errOut) {
    const auto w0 = Clock::now();
    auto m1 = s1.executeResident();
    if (!m1) { errOut = "s1_" + phase + ":" + ml::formatError(m1.error()); return false; }
    if (counts) { counts->cmdBufs += m1->command_buffers_submitted; counts->cpuWaits += m1->cpu_waits; }
    for (uint32_t j = 0; j < 4u; ++j) {
      const auto src = s1.residentBuffer(slotAlloc(s1.plan(), 2u + j));
      const auto dst = s2.residentBuffer(slotAlloc(s2.plan(), j));
      if (src.size() != dst.size()) { errOut = "s1_s2_partial_size_mismatch"; return false; }
      if (!src.empty()) std::memcpy(dst.data(), src.data(), src.size());
    }
    auto m2 = s2.executeResident();
    if (!m2) { errOut = "s2_" + phase + ":" + ml::formatError(m2.error()); return false; }
    if (counts) { counts->cmdBufs += m2->command_buffers_submitted; counts->cpuWaits += m2->cpu_waits; }
    st.wallMs = std::chrono::duration<double, std::milli>(Clock::now() - w0).count();
    st.s1WallMs = m1->host_wall_ms;
    st.s2WallMs = m2->host_wall_ms;
    if (m1->gpu_completed_ms > 0.0 && m2->gpu_completed_ms > 0.0) {
      st.s1GpuMs = m1->gpu_completed_ms;
      st.s2GpuMs = m2->gpu_completed_ms;
      st.gpuMs = m1->gpu_completed_ms + m2->gpu_completed_ms;
    }
    return true;
  };

  std::vector<double> totWallMs, totGpuMs;
  std::vector<StepTiming> steps;
  steps.reserve(static_cast<size_t>(std::max<uint64_t>(1u, runs)));
  if (!runVerifyWarmupTimed(res, shaderMetaNote, pacing, warmups, runs, beforeMiB, peakMiB,
                            step, [&]() { return runOracle(row, s1, &s2); },
                            totWallMs, totGpuMs, &steps)) {
    return res;
  }

  std::vector<double> s1WallMs, s2WallMs, s1GpuMs, s2GpuMs;
  for (const auto &st : steps) {
    s1WallMs.push_back(st.s1WallMs);
    s2WallMs.push_back(st.s2WallMs);
    if (st.s1GpuMs && st.s2GpuMs) {
      s1GpuMs.push_back(*st.s1GpuMs);
      s2GpuMs.push_back(*st.s2GpuMs);
    }
  }
  const double scratchKiB = static_cast<double>(row.M * row.gridX * 16u) / 1024.0;
  const double logitsKiB = static_cast<double>(row.M * row.N * 4u) / 1024.0;
  std::ostringstream noteOs;
  if (!res.note.empty()) noteOs << res.note << ";";
  noteOs << "s1_wall_ms=" << std::fixed << std::setprecision(3) << percentile(s1WallMs, 0.50)
         << ",s2_wall_ms=" << std::fixed << std::setprecision(3) << percentile(s2WallMs, 0.50)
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
    ml::MetalSession &session, const ManifestRow &row, const std::string &label,
    const PacingConfig &pacing, double compileMs, const std::string &shaderMetaNote,
    uint64_t warmups, uint64_t runs, double beforeMiB, double &peakMiB,
    PackTimingCache &packCache) {
  KernelResult res = makeBaseResult(row, label, pacing);
  res.compileMs = compileMs;
  poisonOutputs(row, session);

  auto step = [&](const std::string &phase, RunAccounting *counts, StepTiming &st, std::string &errOut) {
    auto m = session.executeResident();
    if (!m) { errOut = phase + ":" + ml::formatError(m.error()); return false; }
    if (counts) { counts->cmdBufs += m->command_buffers_submitted; counts->cpuWaits += m->cpu_waits; }
    st.wallMs = m->host_wall_ms;
    if (m->gpu_completed_ms > 0.0) st.gpuMs = m->gpu_completed_ms;
    return true;
  };

  std::vector<double> wallTimesMs, gpuTimesMs;
  if (!runVerifyWarmupTimed(res, shaderMetaNote, pacing, warmups, runs, beforeMiB, peakMiB,
                            step, [&]() { return runOracle(row, session); },
                            wallTimesMs, gpuTimesMs)) {
    return res;
  }
  res.note = appendMetaNote(res.note, shaderMetaNote);
  if (row.kind == KernelKind::PackBlk64 && res.status == RunStatus::Pass && res.timing.wallP50Ms) {
    packCache.record(row.inTy, row.M, row.N, *res.timing.wallP50Ms);
  } else if (row.kind == KernelKind::DenseBlk64) {
    res.note = formatDenseBlk64Note(row.inTy, row.N, row.K, packCache, res.note);
  }
  recordResultMemory(res, beforeMiB, peakMiB);
  return res;
}

void runManifestRow(uint64_t registryId, const ManifestRow &row, const std::string &label,
                    const PacingConfig &pacing, const ManifestRow *s2RowOrNull,
                    PackTimingCache &packCache, uint64_t warmups, uint64_t runs,
                    std::vector<KernelResult> &allResults, double &globalPeakMiB) {
  const MemSampleMiB before = sampleMemMiB();
  double localPeakMiB = before.curMiB;
  globalPeakMiB = std::max(globalPeakMiB, before.peakMiB);

  auto makeFail = [&](RunStatus st, double compileMs, const std::string &msg,
                      bool zeroSubmittedGrid = false) {
    KernelResult res = makeBaseResult(row, label, pacing);
    if (zeroSubmittedGrid) { res.row.gridX = 0; res.row.gridY = 0; res.row.gridZ = 0; }
    res.status = st;
    res.compileMs = compileMs;
    const MemSampleMiB now = sampleMemMiB();
    localPeakMiB = std::max(localPeakMiB, now.curMiB);
    globalPeakMiB = std::max({globalPeakMiB, localPeakMiB, now.peakMiB});
    res.physFootprintMiB = now.curMiB;
    res.peakPhysMiB = localPeakMiB;
    res.deltaPhysMiB = std::max(0.0, localPeakMiB - before.curMiB);
    res.note = sanitizeOneLine(msg);
    return res;
  };

  PreparedSession ps = prepareShader(registryId, row, label);
  if (!ps.session) {
    allResults.push_back(makeFail(ps.failStatus, ps.compileMs, ps.errMsg));
    return;
  }

  const auto resolved = ml::resolvePlanDispatches(
      ps.session->plan(), ml::ExtentValues::forPlan(ps.session->plan()));
  if (!resolved) {
    allResults.push_back(makeFail(RunStatus::RuntimeFail, ps.compileMs,
                                  ml::formatError(resolved.error()), true));
    return;
  }

  if (std::holds_alternative<ml::EmptyDispatch>(resolved->per_topo_kernel.front())) {
    KernelResult res = makeBaseResult(row, label, pacing);
    res.row.gridX = 0; res.row.gridY = 0; res.row.gridZ = 0;
    res.compileMs = ps.compileMs;
    res.status = (row.M == 0) ? RunStatus::Empty : RunStatus::RuntimeFail;
    res.timing.wallP50Ms = 0.0;
    res.timing.wallP95Ms = 0.0;
    res.note = "empty_noop";
    recordResultMemory(res, before.curMiB, localPeakMiB);
    globalPeakMiB = std::max({globalPeakMiB, localPeakMiB, sampleMemMiB().peakMiB});
    allResults.push_back(std::move(res));
    return;
  }

  if (const std::string popErr = populateInputs(row, *ps.session); !popErr.empty()) {
    allResults.push_back(makeFail(RunStatus::RuntimeFail, ps.compileMs, popErr));
    return;
  }
  localPeakMiB = std::max(localPeakMiB, sampleMemMiB().curMiB);

  if (s2RowOrNull) {
    PreparedSession s2Ps = prepareShader(registryId, *s2RowOrNull, label);
    if (!s2Ps.session) {
      allResults.push_back(makeFail(s2Ps.failStatus, ps.compileMs + s2Ps.compileMs,
                                    "stage2:" + s2Ps.errMsg));
      return;
    }
    KernelResult res = executeVocabFusedPipeline(
        *ps.session, *s2Ps.session, row, label, pacing,
        ps.compileMs + s2Ps.compileMs, ps.metaNote,
        warmups, runs, before.curMiB, localPeakMiB);
    globalPeakMiB = std::max({globalPeakMiB, localPeakMiB, sampleMemMiB().peakMiB});
    allResults.push_back(std::move(res));
    return;
  }

  KernelResult res = executeKernel(
      *ps.session, row, label, pacing, ps.compileMs, ps.metaNote,
      warmups, runs, before.curMiB, localPeakMiB, packCache);
  globalPeakMiB = std::max({globalPeakMiB, localPeakMiB, sampleMemMiB().peakMiB});
  allResults.push_back(std::move(res));
}

// ---------------------------------------------------------------------------
// 8b. Rotated 14-Step >48 MiB SLC Cold-DRAM Sustained Benchmark Mode
// ---------------------------------------------------------------------------

struct ContractSpec {
  const char *contractName;
  const char *manifestName;
  ml::DType input;
  KernelKind kind;
};

constexpr ContractSpec kSustained14Contracts[] = {
  {"f32", "dense_256x2816x2816_f32", ml::DType::F32, KernelKind::Dense},
  {"bf16", "dense_256x2816x2816_bf16_f32", ml::DType::BF16, KernelKind::Dense},
  {"fp16_f32acc", "dense_256x2816x2816_f16_f32", ml::DType::F16, KernelKind::Dense},
  {"bf16_via_fp16", "dense_bf16_via_fp16_256x2816x2816", ml::DType::BF16, KernelKind::DenseBf16ViaF16},
};

struct Sustained14Result {
  std::string order, contract, pacingMode = "continuous";
  RunStatus status = RunStatus::RuntimeFail;
  RunAccounting counts;
  uint64_t verifiedElems = 0;
  double ringMiB = 0.0;
  std::optional<double> step0WallMs, step13WallMs, step0GpuMs, step13GpuMs;
  ClockSummary timing;
  double tflops = 0.0, physFootprintMiB = 0.0, peakPhysMiB = 0.0;
  std::string note;
};

void fillColdRingSlot(void *buf, ml::DType dt, uint64_t count, float halfRange, uint32_t seed) {
  uint32_t s = seed ? seed : 0x9E3779B9u;
  fillScaledI32Stream(buf, dt, count, halfRange, [&]() {
    s ^= s << 13u;
    s ^= s >> 17u;
    s ^= s << 5u;
    return static_cast<int32_t>(s);
  });
}

const ManifestRow *findSustainedContractRow(const std::vector<ManifestRow> &rows,
                                            const ContractSpec &cs) {
  for (const auto &r : rows) {
    if (r.name == cs.manifestName && r.kind == cs.kind && r.inTy == cs.input &&
        r.outTy == ml::DType::F32 && r.M == 256 && r.N == 2816 && r.K == 2816) return &r;
  }
  return nullptr;
}

Sustained14Result runOneSustained14Contract(uint64_t registryId,
                                            const ManifestRow *row, const ContractSpec &cs,
                                            const std::string &orderName,
                                            const PacingConfig &pacing,
                                            const std::string &label) {
  constexpr size_t kRingSlots = 16u;
  constexpr size_t kSteps = 14u;
  Sustained14Result sr;
  sr.order = orderName;
  sr.contract = cs.contractName;
  sr.pacingMode = pacing.label();

  if (row == nullptr) {
    sr.note = std::string("missing_manifest_row:") + cs.manifestName;
    const MemSampleMiB pm = sampleMemMiB();
    sr.physFootprintMiB = pm.curMiB;
    sr.peakPhysMiB = pm.curMiB;
    return sr;
  }

  double localPeakMiB = sampleMemMiB().curMiB;
  auto recordMem = [&]() {
    const MemSampleMiB pm = sampleMemMiB();
    localPeakMiB = std::max(localPeakMiB, pm.curMiB);
    sr.physFootprintMiB = pm.curMiB;
    sr.peakPhysMiB = localPeakMiB;
  };

  PreparedSession compiled = prepareShader(registryId, *row, label);
  if (!compiled.session) {
    sr.status = compiled.failStatus;
    sr.note = "compile_fail:" + compiled.errMsg;
    recordMem();
    return sr;
  }
  ml::MetalSession &sess = *compiled.session;
  const ml::AllocIdx allocA = slotAlloc(sess.plan(), 0u);
  const ml::AllocIdx allocB = slotAlloc(sess.plan(), 1u);
  const ml::AllocIdx allocC = slotAlloc(sess.plan(), 2u);

  auto ringB = sess.allocateBuffers(allocB, kRingSlots);
  if (!ringB) { sr.note = ml::formatError(ringB.error()); recordMem(); return sr; }
  auto outputs = sess.allocateBuffers(allocC, kSteps);
  if (!outputs) { sr.note = ml::formatError(outputs.error()); recordMem(); return sr; }

  const uint64_t bElems = row->K * row->N;
  sr.ringMiB = static_cast<double>(kRingSlots * bElems * ml::dtypeInfo(row->inTy).elem_bytes) /
               (1024.0 * 1024.0);

  const float invSqrtK = 1.0f / std::sqrt(static_cast<float>(std::max<uint64_t>(1u, row->K)));
  fillColdRingSlot(sess.residentBuffer(allocA).data(), row->inTy, row->M * row->K, 1.0f, 0x12345678u);
  fillPoison(sess.residentBuffer(allocC).data(), row->outTy, row->M * row->N);
  for (size_t step = 0; step < kSteps; ++step) {
    fillPoison(outputs->at(step).data(), row->outTy, row->M * row->N);
  }
  for (size_t s = 0; s < kRingSlots; ++s) {
    fillColdRingSlot(ringB->at(s).data(), row->inTy, bElems, invSqrtK,
                     0x9E3779B9u * static_cast<uint32_t>(s + 1u));
  }
  std::memcpy(sess.residentBuffer(allocB).data(),
              ringB->at(kRingSlots - 1u).data(),
              ringB->at(kRingSlots - 1u).size());
  localPeakMiB = std::max(localPeakMiB, sampleMemMiB().curMiB);

  // Single untimed residency warmup on slot 15 (slots 0..14 remain cold).
  if (auto wm = sess.executeResident(); !wm) {
    sr.counts.failedRuns = 1u;
    sr.note = "warmup:" + ml::formatError(wm.error());
    recordMem();
    return sr;
  }
  sr.counts.warmups = 1u;
  pacing.sleepBetweenRuns();

  std::vector<double> stepWallMs, stepGpuMs;
  stepWallMs.reserve(kSteps);
  stepGpuMs.reserve(kSteps);
  for (size_t step = 0; step < kSteps; ++step) {
    ++sr.counts.startedRuns;
    const auto result = sess.executeRing(allocB, *ringB, step, allocC, *outputs, step);
    localPeakMiB = std::max(localPeakMiB, sampleMemMiB().curMiB);
    if (!result) {
      ++sr.counts.failedRuns;
      sr.note = "step_" + std::to_string(step) + ":" + ml::formatError(result.error());
      if (!stepWallMs.empty()) sr.step0WallMs = stepWallMs.front();
      if (!stepGpuMs.empty() && stepGpuMs.size() == stepWallMs.size()) sr.step0GpuMs = stepGpuMs.front();
      sr.timing = summarizeClocks(stepWallMs, stepGpuMs, sr.counts.completedRuns);
      recordMem();
      return sr;
    }
    sr.counts.cmdBufs += result->command_buffers_submitted;
    sr.counts.cpuWaits += result->cpu_waits;
    ++sr.counts.completedRuns;
    stepWallMs.push_back(result->host_wall_ms);
    if (result->gpu_completed_ms > 0.0) stepGpuMs.push_back(result->gpu_completed_ms);
    pacing.sleepBetweenRuns();
  }

  sr.step0WallMs = stepWallMs.front();
  sr.step13WallMs = stepWallMs.back();
  const void *ptrA = sess.residentBuffer(allocA).data();
  for (size_t step = 0; step < kSteps; ++step) {
    const void *ptrB = ringB->at((step + kRingSlots - 1u) % kRingSlots).data();
    const void *ptrC = outputs->at(step).data();
    const OracleMetrics om = runDenseOraclePtrs(*row, ptrA, ptrB, ptrC);
    if (!om.passed || !om.verifiedElems || om.nanInfCount) {
      sr.status = RunStatus::Fail;
      sr.note = "step_" + std::to_string(step) + ":" + om.note;
      recordMem();
      return sr;
    }
    sr.verifiedElems += om.verifiedElems;
  }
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
  return sr;
}

bool runSustained14Benchmark(uint64_t registryId, const std::string &gpuName,
                             const std::vector<ManifestRow> &rows,
                             const std::string &label, const PacingConfig &pacing,
                             const std::filesystem::path &tsvOutPath) {
  constexpr size_t kOrderIdx[8] = {0u, 1u, 2u, 3u, 3u, 2u, 1u, 0u};
  std::vector<Sustained14Result> out;
  out.reserve(8u);
  bool allOk = true;
  for (size_t pos = 0; pos < 8u; ++pos) {
    const auto &cs = kSustained14Contracts[kOrderIdx[pos]];
    Sustained14Result sr = runOneSustained14Contract(
        registryId, findSustainedContractRow(rows, cs), cs,
        pos < 4u ? "forward" : "reversed", pacing, label);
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
         "tflops\tphys_footprint_mib\tpeak_phys_mib\tverified_elems\tnote\n";
  for (const auto &r : out) {
    ofs << r.order << '\t' << r.contract << '\t' << r.pacingMode << '\t'
        << statusName(r.status) << '\t'
        << r.counts.warmups << '\t' << r.counts.startedRuns << '\t'
        << r.counts.completedRuns << '\t' << r.counts.failedRuns << '\t'
        << r.counts.cmdBufs << '\t' << r.counts.cpuWaits << '\t'
        << std::fixed << std::setprecision(1) << r.ringMiB << '\t'
        << formatOptMs(r.step0WallMs, 4) << '\t' << formatOptMs(r.step13WallMs, 4) << '\t'
        << formatOptMs(r.timing.wallP50Ms, 4) << '\t' << formatOptMs(r.timing.wallP95Ms, 4) << '\t'
        << formatOptMs(r.step0GpuMs, 4) << '\t' << formatOptMs(r.step13GpuMs, 4) << '\t'
        << formatOptMs(r.timing.gpuP50Ms, 4) << '\t' << formatOptMs(r.timing.gpuP95Ms, 4) << '\t'
        << std::fixed << std::setprecision(4) << r.tflops << '\t'
        << std::fixed << std::setprecision(1) << r.physFootprintMiB << '\t'
        << std::fixed << std::setprecision(1) << r.peakPhysMiB << '\t'
        << r.verifiedElems << '\t' << sanitizeOneLine(r.note) << '\n';
  }
  ofs.close();
  if (!ofs) return false;

  std::cout << "\n=== Rotated 14-Step >48 MiB SLC Cold-DRAM Sustained [" << label
            << "] | GPU: " << gpuName << " | pacing_mode=" << pacing.label()
            << " | 16 layers/step x 14 steps ===\n";
  if (pacing.isPaced()) {
    std::cout << "  NOTE: PACED EXPERIMENT (" << pacing.label() << ") — NOT continuous throughput.\n";
  }
  std::cout << std::left
            << std::setw(10) << "order" << std::setw(16) << "contract"
            << std::setw(13) << "status" << std::setw(8) << "runs"
            << std::right << std::setw(9) << "ring_mib"
            << std::setw(10) << "s0_wall" << std::setw(10) << "s13_wall"
            << std::setw(10) << "wall_p50" << std::setw(10) << "wall_p95"
            << std::setw(10) << "gpu_p50" << std::setw(10) << "gpu_p95"
            << std::setw(8) << "tflops" << std::setw(10) << "phys_mib"
            << std::setw(10) << "peak_mib" << "\n"
            << std::string(144, '-') << "\n";
  for (const auto &r : out) {
    std::cout << std::left
              << std::setw(10) << r.order << std::setw(16) << r.contract
              << std::setw(13) << statusName(r.status) << std::setw(8) << formatRunDenom(r.counts)
              << std::right << std::setw(9) << std::fixed << std::setprecision(1) << r.ringMiB
              << std::setw(10) << formatOptMs(r.step0WallMs, 3)
              << std::setw(10) << formatOptMs(r.step13WallMs, 3)
              << std::setw(10) << formatOptMs(r.timing.wallP50Ms, 3)
              << std::setw(10) << formatOptMs(r.timing.wallP95Ms, 3)
              << std::setw(10) << formatOptMs(r.timing.gpuP50Ms, 3)
              << std::setw(10) << formatOptMs(r.timing.gpuP95Ms, 3)
              << std::setw(8) << std::fixed << std::setprecision(2) << r.tflops
              << std::setw(10) << std::fixed << std::setprecision(1) << r.physFootprintMiB
              << std::setw(10) << std::fixed << std::setprecision(1) << r.peakPhysMiB;
    if (!r.note.empty()) std::cout << "  [" << sanitizeOneLine(r.note, 96) << "]";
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
    ofs << r.label << '\t' << r.row.name << "\tspec\t"
        << kindName(r.row.kind) << '\t' << ml::dtypeInfo(r.row.inTy).name << '\t' << ml::dtypeInfo(r.row.outTy).name << '\t'
        << r.row.M << '\t' << r.row.N << '\t' << r.row.K << '\t'
        << launchModeName(r.row.launchMode) << '\t' << r.row.launchRule << '\t'
        << r.row.gridX << '\t' << r.row.gridY << '\t' << r.row.gridZ << '\t'
        << r.row.blockX << '\t' << r.row.blockY << '\t' << r.row.blockZ << '\t'
        << r.row.sharedBytes << '\t' << (r.row.usesMma ? 1 : 0) << '\t' << (r.row.usesWarp ? 1 : 0) << '\t'
        << r.row.tileM << '\t' << r.row.tileN << '\t' << r.row.tileK << '\t'
        << r.pacingMode << '\t' << statusName(r.status) << '\t'
        << std::fixed << std::setprecision(3) << r.compileMs << '\t'
        << r.counts.warmups << '\t' << r.counts.startedRuns << '\t'
        << r.counts.completedRuns << '\t' << r.counts.failedRuns << '\t'
        << r.counts.cmdBufs << '\t' << r.counts.cpuWaits << '\t'
        << formatOptMs(r.timing.wallP50Ms, 4) << '\t' << formatOptMs(r.timing.wallP95Ms, 4) << '\t'
        << formatOptMs(r.timing.gpuP50Ms, 4) << '\t' << formatOptMs(r.timing.gpuP95Ms, 4) << '\t'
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
  ofs.close();
  if (!ofs) { std::cerr << "runner: incomplete results TSV\n"; std::exit(2); }
}

void printTable(const std::string &label, const std::string &gpuName,
                const PacingConfig &pacing, uint64_t warmups, uint64_t runs,
                double globalPeakMiB, const std::vector<KernelResult> &results) {
  std::cout << "\n=== Metal Runner [" << label << "] | GPU: " << gpuName
            << " | pacing_mode=" << pacing.label()
            << " | warmups=" << warmups << " runs=" << runs << " ===\n";
  if (pacing.isPaced()) {
    std::cout << "  NOTE: PACED EXPERIMENT (" << pacing.label() << ") — NOT continuous throughput.\n";
  }
  std::cout << std::left
            << std::setw(46) << "name" << std::setw(22) << "kind"
            << std::setw(11) << "types" << std::setw(17) << "MxNxK"
            << std::setw(14) << "mode" << std::setw(13) << "status" << std::setw(9) << "runs"
            << std::right << std::setw(9) << "wall_p50" << std::setw(9) << "wall_p95"
            << std::setw(9) << "gpu_p50" << std::setw(9) << "gpu_p95"
            << std::setw(11) << "wall_perf" << std::setw(10) << "maxAbs"
            << std::setw(10) << "relL2" << std::setw(9) << "physMiB" << std::setw(9) << "peakMiB" << "\n"
            << std::string(217, '-') << "\n";

  int statusCounts[5]{};
  uint64_t totStarted = 0, totCompleted = 0, totFailed = 0, totCmdBufs = 0, totCpuWaits = 0;
  for (const auto &r : results) {
    ++statusCounts[static_cast<size_t>(r.status)];
    totStarted += r.counts.startedRuns;
    totCompleted += r.counts.completedRuns;
    totFailed += r.counts.failedRuns;
    totCmdBufs += r.counts.cmdBufs;
    totCpuWaits += r.counts.cpuWaits;

    const std::string types = std::string(ml::dtypeInfo(r.row.inTy).name) + "->" + ml::dtypeInfo(r.row.outTy).name;
    const std::string shape = std::to_string(r.row.M) + "x" + std::to_string(r.row.N) + "x" + std::to_string(r.row.K);
    std::ostringstream perf;
    if ((r.status == RunStatus::Pass || r.status == RunStatus::Fail) &&
        r.timing.wallP50Ms && *r.timing.wallP50Ms > 0.0) {
      if (isContractionKind(r.row.kind)) perf << std::fixed << std::setprecision(2) << r.tflops << " TF";
      else perf << std::fixed << std::setprecision(1) << r.gbps << " GB";
    } else {
      perf << "-";
    }

    const bool hasOracle = (r.status == RunStatus::Pass || r.status == RunStatus::Fail);
    std::cout << std::left
              << std::setw(46) << (r.row.name.size() > 45 ? r.row.name.substr(0, 45) : r.row.name)
              << std::setw(22) << kindName(r.row.kind) << std::setw(11) << types
              << std::setw(17) << shape << std::setw(14) << launchModeName(r.row.launchMode)
              << std::setw(13) << statusName(r.status) << std::setw(9) << formatRunDenom(r.counts)
              << std::right
              << std::setw(9) << (r.timing.wallP50Ms ? formatOptMs(r.timing.wallP50Ms, 3) : "-")
              << std::setw(9) << (r.timing.wallP95Ms ? formatOptMs(r.timing.wallP95Ms, 3) : "-")
              << std::setw(9) << (r.timing.gpuP50Ms ? formatOptMs(r.timing.gpuP50Ms, 3) : "-")
              << std::setw(9) << (r.timing.gpuP95Ms ? formatOptMs(r.timing.gpuP95Ms, 3) : "-")
              << std::setw(11) << perf.str();
    if (hasOracle) {
      std::cout << std::setw(10) << std::scientific << std::setprecision(2) << r.maxAbsErr
                << std::setw(10) << std::scientific << std::setprecision(2) << r.relL2Err;
    } else {
      std::cout << std::setw(10) << "-" << std::setw(10) << "-";
    }
    std::cout << std::setw(9) << std::fixed << std::setprecision(1) << r.physFootprintMiB
              << std::setw(9) << std::fixed << std::setprecision(1) << r.peakPhysMiB;
    if (!r.note.empty()) std::cout << "  [" << sanitizeOneLine(r.note, 110) << "]";
    std::cout << "\n";
  }

  const MemSampleMiB finalMem = sampleMemMiB();
  const double peak = std::max({globalPeakMiB, finalMem.peakMiB, finalMem.curMiB});
  std::cout << std::string(217, '-') << "\n"
            << "Summary [" << label << " | " << pacing.label() << "]: PASS=" << statusCounts[0]
            << " FAIL=" << statusCounts[1] << " COMPILE_FAIL=" << statusCounts[2]
            << " RUNTIME_FAIL=" << statusCounts[3] << " EMPTY=" << statusCounts[4]
            << " | runs=" << totCompleted << "/" << totStarted
            << " (failed=" << totFailed << ", cmd_bufs=" << totCmdBufs
            << ", cpu_waits=" << totCpuWaits << ")"
            << " | peak_phys_footprint=" << std::fixed << std::setprecision(1) << peak << " MiB"
            << " (cur=" << finalMem.curMiB << " MiB)\n";
}

}  // namespace

int main(int argc, char **argv) {
  if (argc >= 2 && (std::string_view(argv[1]) == "-h" || std::string_view(argv[1]) == "--help")) {
    std::cout << "Usage: " << argv[0]
              << " <manifest.tsv> <label> <expected.tsv> [--warmups 10] [--runs 50] [--pace-ms 0]"
              << " [--tsv-out <out.tsv>] [--sustained-14 <tsv_out>] [--strict]\n"
              << "  expected.tsv supplies each exact manifest data row, a tab and its independent GPUP digest\n"
              << "  --pace-ms N  Inter-dispatch sleep outside timers (default: 0 = continuous;\n"
              << "               N > 0 labels every row pacing_mode=paced_<N>ms)\n";
    return 0;
  }
  if (argc < 4) {
    std::cerr << "Usage: " << argv[0]
              << " <manifest.tsv> <label> <expected.tsv> [--warmups 10] [--runs 50] [--pace-ms 0]"
              << " [--tsv-out <out.tsv>] [--sustained-14 <tsv_out>] [--strict]\n";
    return 2;
  }

  const std::filesystem::path manifestPath(argv[1]);
  const std::string label(argv[2]);
  uint64_t warmups = 10u, runs = 50u, paceMs = 0u;
  std::optional<std::filesystem::path> tsvOut, sustained14Out;
  bool strict = false;

  for (int i = 4; i < argc; ++i) {
    const std::string_view arg(argv[i]);
    if (arg == "--warmups" && i + 1 < argc) {
      if (!parseU64(argv[++i], warmups)) { std::cerr << "runner: invalid --warmups value\n"; return 2; }
    } else if (arg == "--runs" && i + 1 < argc) {
      if (!parseU64(argv[++i], runs) || runs < 1u) {
        std::cerr << "runner: invalid --runs value (must be >= 1)\n"; return 2;
      }
    } else if (arg == "--pace-ms" && i + 1 < argc) {
      if (!parseU64(argv[++i], paceMs)) {
        std::cerr << "runner: invalid --pace-ms value (must be non-negative integer)\n"; return 2;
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

  const PacingConfig pacing{paceMs};
  const auto devProbe = ml::MetalSession::probe(ml::Profile::M2Max);
  if (!devProbe || !devProbe->target || liveProfile != devProbe->target) {
    std::cerr << "runner: expected a reviewed " << liveProfile << " device with Metal 4"
              << (devProbe ? "" : (" (" + ml::formatError(devProbe.error()) + ")")) << "\n";
    return 2;
  }

  const std::vector<ManifestRow> rows = parseManifest(manifestPath, argv[3]);
  std::vector<const ManifestRow *> merges(rows.size(), nullptr);
  for (size_t i = 0; i < rows.size(); ++i) {
    if (isVocabFusedS1Kind(rows[i].kind)) {
      const auto &r = rows[i];
      const auto it = std::ranges::find(rows, r.name + "_merge", &ManifestRow::name);
      if (it == rows.end() || it->kind != KernelKind::VocabFusedS2 ||
          it->M != r.M || it->N != r.gridX || it->K) {
        std::cerr << "runner: missing or mismatched merge for " << r.name << "\n";
        return 2;
      }
      merges[i] = &*it;
    }
  }

  PackTimingCache packCache;
  std::vector<KernelResult> results;
  results.reserve(rows.size() + 4);
  double globalPeakMiB = sampleMemMiB().curMiB;

  for (size_t i = 0; i < rows.size(); ++i) {
    runManifestRow(devProbe->registry_id, rows[i], label, pacing, merges[i],
                   packCache, warmups, runs, results, globalPeakMiB);
    if (strict && results.back().status == RunStatus::RuntimeFail) {
      std::cerr << "runner: stopping after runtime failure; unrun=" << rows.size() - results.size() << "\n";
      break;
    }
  }

  for (auto &r : results) {
    if (r.row.kind == KernelKind::DenseBlk64 &&
        (r.status == RunStatus::Pass || r.status == RunStatus::Fail) &&
        r.note.find("pack_ms=na") != std::string::npos) {
      const auto pos = r.note.find("pack_ms=na");
      const std::string prefix = (pos > 0u && r.note[pos - 1u] == ';')
          ? r.note.substr(0, pos - 1u)
          : r.note.substr(0, pos);
      r.note = formatDenseBlk64Note(r.row.inTy, r.row.N, r.row.K, packCache, prefix);
    }
  }

  printTable(label, devProbe->name, pacing, warmups, runs, globalPeakMiB, results);
  if (tsvOut) writeTsv(*tsvOut, results);

  if (strict) {
    bool measured = false;
    for (const auto &r : results) {
      const auto &c = r.counts;
      if (c.failedRuns || r.nanInfCount) return 1;
      if (r.status == RunStatus::Empty && r.row.M == 0 && !c.startedRuns && !c.completedRuns) continue;
      if (r.status != RunStatus::Pass || !r.verifiedElems || c.warmups != warmups ||
          c.startedRuns != runs || c.completedRuns != runs || !c.cmdBufs || c.cmdBufs != c.cpuWaits) return 1;
      measured = true;
    }
    if (!measured || results.size() != rows.size()) return 1;
  }
  if (sustained14Out && !runSustained14Benchmark(
          devProbe->registry_id, devProbe->name, rows, label, pacing, *sustained14Out)) return 1;
  return 0;
}
