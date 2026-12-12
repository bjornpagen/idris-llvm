// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Apple Metal 3.2 verification & benchmark harness for idris-llvm GPU contractions,
// GeGLU epilogues, online softmax, and 1-pass vocab reductions.
//
// Compiles every emitted `.metal` shader live with MTLLanguageVersion3_2 +
// MTLMathModeSafe, verifies outputs against an independent CPU FP64/FP32 oracle,
// dispatches watchdog-safe per-command-buffer timings (warmups + runs), and
// tracks exact macOS physical footprint (`TASK_VM_INFO.phys_footprint`).

#import <Foundation/Foundation.h>
#import <Metal/Metal.h>

#include <mach/mach.h>
#include <mach/task_info.h>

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
#include <utility>
#include <vector>

namespace {

using Clock = std::chrono::steady_clock;

// ---------------------------------------------------------------------------
// 1. Closed Boundary Types (Parse Once at manifest.tsv Boundary)
// ---------------------------------------------------------------------------

enum class KernelKind : uint8_t {
  Dense,
  DenseExact,
  GeGlu,
  GateUpGeGluFused,
  Softmax,
  VocabOnline,
  EmitOnly,
};

enum class DType : uint8_t {
  F32,
  F16,
  BF16,
};

enum class RunStatus : uint8_t {
  Pass,
  Fail,
  CompileFail,
  RuntimeFail,
  EmitOnlyOk,
  EmitOnlyFail,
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
  }
}

constexpr const char *kindName(KernelKind k) {
  switch (k) {
    case KernelKind::Dense:            return "dense";
    case KernelKind::DenseExact:       return "dense_exact";
    case KernelKind::GeGlu:            return "geglu";
    case KernelKind::GateUpGeGluFused: return "gateup_geglu_fused";
    case KernelKind::Softmax:          return "softmax";
    case KernelKind::VocabOnline:      return "vocab_online";
    case KernelKind::EmitOnly:         return "emit_only";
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

constexpr bool isContractionKind(KernelKind k) {
  return k == KernelKind::Dense || k == KernelKind::DenseExact || k == KernelKind::GateUpGeGluFused;
}

std::optional<KernelKind> parseKernelKind(std::string_view sv) {
  if (sv == "dense")              return KernelKind::Dense;
  if (sv == "dense_exact")        return KernelKind::DenseExact;
  if (sv == "geglu")              return KernelKind::GeGlu;
  if (sv == "gateup_geglu_fused") return KernelKind::GateUpGeGluFused;
  if (sv == "softmax")            return KernelKind::Softmax;
  if (sv == "vocab_online")       return KernelKind::VocabOnline;
  if (sv == "emit_only")          return KernelKind::EmitOnly;
  return std::nullopt;
}

std::optional<DType> parseDType(std::string_view sv) {
  if (sv == "f32")  return DType::F32;
  if (sv == "f16")  return DType::F16;
  if (sv == "bf16") return DType::BF16;
  return std::nullopt;
}

struct ManifestRow {
  std::string name;
  KernelKind kind = KernelKind::Dense;
  DType inTy = DType::F32;
  DType outTy = DType::F32;
  uint64_t M = 0;
  uint64_t N = 0;
  uint64_t K = 0;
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

struct KernelResult {
  std::string label;
  std::string name;
  std::string variant; // "spec" or "1tg_per_row"
  KernelKind kind = KernelKind::Dense;
  DType inTy = DType::F32;
  DType outTy = DType::F32;
  uint64_t M = 0, N = 0, K = 0;
  uint64_t gridX = 0, gridY = 0, gridZ = 0;
  uint64_t blockX = 0, blockY = 0, blockZ = 0;
  uint64_t sharedBytes = 0;
  bool usesMma = false;
  bool usesWarp = false;
  uint64_t tileM = 0, tileN = 0, tileK = 0;
  RunStatus status = RunStatus::Fail;
  double compileMs = 0.0;
  double p50Ms = 0.0;
  double p95Ms = 0.0;
  double tflops = 0.0;
  double gbps = 0.0;
  double maxAbsErr = 0.0;
  double relL2Err = 0.0;
  uint64_t nanInfCount = 0;
  uint64_t verifiedElems = 0;
  double peakPhysMiB = 0.0;
  double deltaPhysMiB = 0.0;
  std::string note;
};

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
  }
}

inline void writeElemF32(void *buf, DType dt, uint64_t idx, float v) {
  switch (dt) {
    case DType::F32:  static_cast<float *>(buf)[idx] = v; break;
    case DType::F16:  static_cast<uint16_t *>(buf)[idx] = f32ToF16(v); break;
    case DType::BF16: static_cast<uint16_t *>(buf)[idx] = f32ToBf16(v); break;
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
  task_vm_info_data_t vm{};
  mach_msg_type_number_t count = TASK_VM_INFO_COUNT;
  if (task_info(mach_task_self(), TASK_VM_INFO,
                reinterpret_cast<task_info_t>(&vm), &count) == KERN_SUCCESS) {
    constexpr double kMiB = 1024.0 * 1024.0;
    double cur = static_cast<double>(vm.phys_footprint) / kMiB;
    double peak = cur;
#ifdef TASK_VM_INFO_REV2_COUNT
    if (count >= TASK_VM_INFO_REV2_COUNT) {
      peak = std::max(cur, static_cast<double>(vm.ledger_phys_footprint_peak) / kMiB);
    }
#endif
    return {cur, peak};
  }
  return {};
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

std::string sanitizeOneLine(std::string s, size_t maxLen = 180) {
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
    v = v * 10u + static_cast<uint64_t>(c - '0');
  }
  out = v;
  return true;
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
      if (fs.size() >= 2 && fs[0] == "name" && fs[1] == "kind") continue;
    }
    if (fs.size() != 20u) {
      std::cerr << "runner: fatal: manifest line " << lineNo << " expected 20 columns, got "
                << fs.size() << "\n";
      std::exit(2);
    }
    auto kOpt = parseKernelKind(fs[1]);
    auto inOpt = parseDType(fs[2]);
    auto outOpt = parseDType(fs[3]);
    if (!kOpt || !inOpt || !outOpt) {
      std::cerr << "runner: fatal: manifest line " << lineNo
                << " invalid kind/in_ty/out_ty (" << fs[1] << "/" << fs[2] << "/" << fs[3] << ")\n";
      std::exit(2);
    }
    ManifestRow r;
    r.name = std::string(fs[0]);
    r.kind = *kOpt;
    r.inTy = *inOpt;
    r.outTy = *outOpt;
    uint64_t mmaFlag = 0, warpFlag = 0;
    const bool ok =
        parseU64(fs[4], r.M) && parseU64(fs[5], r.N) && parseU64(fs[6], r.K) &&
        parseU64(fs[7], r.gridX) && parseU64(fs[8], r.gridY) && parseU64(fs[9], r.gridZ) &&
        parseU64(fs[10], r.blockX) && parseU64(fs[11], r.blockY) && parseU64(fs[12], r.blockZ) &&
        parseU64(fs[13], r.sharedBytes) && parseU64(fs[14], mmaFlag) && parseU64(fs[15], warpFlag) &&
        parseU64(fs[16], r.tileM) && parseU64(fs[17], r.tileN) && parseU64(fs[18], r.tileK);
    if (!ok) {
      std::cerr << "runner: fatal: manifest line " << lineNo << " invalid integer column\n";
      std::exit(2);
    }
    r.usesMma = (mmaFlag != 0);
    r.usesWarp = (warpFlag != 0);
    r.metalFile = std::string(fs[19]);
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
// 5. Deterministic Input Generators (mt19937 seed=42 + Edge Cases)
// ---------------------------------------------------------------------------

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
  }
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

inline double geluTanhF64(double x) {
  constexpr double kSqrt2OverPi = 0.79788456080286535587989211986876;
  constexpr double kCoeff = 0.044715;
  const double u = kSqrt2OverPi * (x + kCoeff * x * x * x);
  return 0.5 * x * (1.0 + std::tanh(u));
}

#pragma clang fp contract(off)
float dotExactF32Seq(const void *bufA, const void *bufB, DType inTy,
                     uint64_t r, uint64_t c, uint64_t N, uint64_t K) {
  float acc = 0.0f;
  const uint64_t aBase = r * K;
  for (uint64_t k = 0; k < K; ++k) {
    const float a = readElemF32(bufA, inTy, aBase + k);
    const float b = readElemF32(bufB, inTy, k * N + c);
    const float prod = a * b;
    acc = acc + prod;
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
                                const void *bufC, bool isExact) {
  OracleMetrics m;
  const uint64_t totalOut = row.M * row.N;
  const OutputScan scan = scanOutputBuffer(bufC, row.outTy, totalOut);
  m.nanInfCount = scan.nanInfCount;
  m.poisonCount = scan.poisonCount;

  const __uint128_t work = static_cast<__uint128_t>(row.M) * row.N * row.K;
  const bool fullCheck = (work <= 64000000ULL);

  double sumSqDiff = 0.0;
  double sumSqRef = 0.0;
  uint64_t elemViolations = 0;

  auto checkElem = [&](uint64_t r, uint64_t c) {
    const float gotF32 = readElemF32(bufC, row.outTy, r * row.N + c);
    const double got = static_cast<double>(gotF32);
    double ref = 0.0;
    double sumAbs = 0.0;
    if (isExact) {
      ref = static_cast<double>(dotExactF32Seq(bufA, bufB, row.inTy, r, c, row.N, row.K));
    } else {
      const uint64_t aBase = r * row.K;
      for (uint64_t k = 0; k < row.K; ++k) {
        const double a = static_cast<double>(readElemF32(bufA, row.inTy, aBase + k));
        const double b = static_cast<double>(readElemF32(bufB, row.inTy, k * row.N + c));
        const double p = a * b;
        ref += p;
        sumAbs += std::abs(p);
      }
    }
    const double err = std::isnan(got) ? std::numeric_limits<double>::infinity() : std::abs(got - ref);
    if (err > m.maxAbsErr) m.maxAbsErr = err;
    if (std::isfinite(err)) sumSqDiff += err * err;
    sumSqRef += ref * ref;
    ++m.verifiedElems;

    double elemTol = 1e-6;
    if (!isExact) {
      switch (row.outTy) {
        case DType::F32:
          elemTol = (row.inTy == DType::F32)
              ? (1e-4 + 2e-5 * sumAbs)
              : (2e-4 + 5e-5 * sumAbs);
          break;
        case DType::F16:
          // Baseline MSL 3.2 f16->f16 may accumulate in half (eps ~ 9.77e-4).
          elemTol = 1.5e-2 + 5e-3 * sumAbs + 2e-2 * std::abs(ref);
          break;
        case DType::BF16:
          elemTol = 2.0e-2 + 2e-3 * sumAbs + 2.5e-2 * std::abs(ref);
          break;
      }
    } else if (row.outTy != DType::F32) {
      elemTol = (row.outTy == DType::F16) ? 1.5e-2 : 2.5e-2;
    }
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
  double relTol = 1e-3;
  if (isExact && row.outTy == DType::F32) relTol = 1e-6;
  else if (row.outTy == DType::F16) relTol = 5e-2;
  else if (row.outTy == DType::BF16) relTol = 3e-2;

  m.passed = (m.nanInfCount == 0 && m.poisonCount == 0 && elemViolations == 0 && m.relL2Err <= relTol);
  if (!m.passed && m.note.empty()) {
    m.note = "violations=" + std::to_string(elemViolations);
  }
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
                                     const void *bufW, const void *bufO) {
  OracleMetrics m;
  const uint64_t totalOut = row.M * row.N;
  const uint64_t twoN = 2u * row.N;
  const OutputScan scan = scanOutputBuffer(bufO, row.outTy, totalOut);
  m.nanInfCount = scan.nanInfCount;
  m.poisonCount = scan.poisonCount;

  const __uint128_t work = static_cast<__uint128_t>(row.M) * twoN * row.K;
  const bool fullCheck = (work <= 64000000ULL);
  double sumSqDiff = 0.0, sumSqRef = 0.0;
  uint64_t elemViolations = 0;

  auto checkElem = [&](uint64_t r, uint64_t c) {
    double gate = 0.0, up = 0.0;
    double sumAbsG = 0.0, sumAbsU = 0.0;
    const uint64_t aBase = r * row.K;
    for (uint64_t k = 0; k < row.K; ++k) {
      const double a  = static_cast<double>(readElemF32(bufA, row.inTy, aBase + k));
      const double wg = static_cast<double>(readElemF32(bufW, row.inTy, k * twoN + c));
      const double wu = static_cast<double>(readElemF32(bufW, row.inTy, k * twoN + row.N + c));
      const double pg = a * wg;
      const double pu = a * wu;
      gate += pg; up += pu;
      sumAbsG += std::abs(pg); sumAbsU += std::abs(pu);
    }
    const double gg = geluTanhF64(gate);
    const double ref = gg * up;
    const double got = static_cast<double>(readElemF32(bufO, row.outTy, r * row.N + c));
    const double err = std::isnan(got) ? std::numeric_limits<double>::infinity() : std::abs(got - ref);
    if (err > m.maxAbsErr) m.maxAbsErr = err;
    if (std::isfinite(err)) sumSqDiff += err * err;
    sumSqRef += ref * ref;
    ++m.verifiedElems;

    const double derivScale = 1.2 * std::abs(up) * sumAbsG + std::abs(gg) * sumAbsU + 1.0;
    double elemTol = 1e-3 + 5e-5 * derivScale;
    if (row.outTy == DType::F16)  elemTol = 3.0e-2 + 6e-3 * derivScale + 2.5e-2 * std::abs(ref);
    if (row.outTy == DType::BF16) elemTol = 4.0e-2 + 3e-3 * derivScale + 3.0e-2 * std::abs(ref);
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
  const double relTol = (row.outTy == DType::F32) ? 2e-3 : 5e-2;
  m.passed = (m.nanInfCount == 0 && m.poisonCount == 0 && elemViolations == 0 && m.relL2Err <= relTol);
  if (!m.passed && m.note.empty()) m.note = "violations=" + std::to_string(elemViolations);
  return m;
}

OracleMetrics verifySoftmax(const ManifestRow &row, const void *bufX, const void *bufO) {
  OracleMetrics m;
  const uint64_t totalOut = row.M * row.N;
  const OutputScan scan = scanOutputBuffer(bufO, row.outTy, totalOut);
  m.nanInfCount = scan.nanInfCount;
  m.poisonCount = scan.poisonCount;

  double sumSqDiff = 0.0, sumSqRef = 0.0;
  uint64_t elemViolations = 0;
  const double elemTol = (row.outTy == DType::F32) ? 1e-4 : (row.outTy == DType::F16 ? 5e-3 : 1e-2);

  // Verify 100% of rows (0..M-1) and 100% of columns so any missing-row launch
  // bug is caught immediately with a huge maxAbs error.
  std::vector<double> rowExp(static_cast<size_t>(row.N));
  for (uint64_t r = 0; r < row.M; ++r) {
    const uint64_t base = r * row.N;
    double rowMax = -std::numeric_limits<double>::infinity();
    for (uint64_t c = 0; c < row.N; ++c) {
      const double x = static_cast<double>(readElemF32(bufX, row.inTy, base + c));
      if (x > rowMax) rowMax = x;
    }
    double denom = 0.0;
    for (uint64_t c = 0; c < row.N; ++c) {
      const double x = static_cast<double>(readElemF32(bufX, row.inTy, base + c));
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
  if (!m.passed && m.note.empty()) m.note = "violations=" + std::to_string(elemViolations);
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

// ---------------------------------------------------------------------------
// 7. Throughput Formulas (Single Source of Truth)
// ---------------------------------------------------------------------------

void computeThroughput(KernelResult &res) {
  if (res.p50Ms <= 0.0) return;
  const double inB  = static_cast<double>(dtypeInfo(res.inTy).elemBytes);
  const double outB = static_cast<double>(dtypeInfo(res.outTy).elemBytes);
  const double M = static_cast<double>(res.M);
  const double N = static_cast<double>(res.N);
  const double K = static_cast<double>(res.K);

  double bytes = 0.0;
  double flops = 0.0;
  switch (res.kind) {
    case KernelKind::Dense:
    case KernelKind::DenseExact:
      flops = 2.0 * M * N * K;
      bytes = (M * K + K * N) * inB + (M * N) * outB;
      break;
    case KernelKind::GateUpGeGluFused:
      // A[M, K] @ W[K, 2*N] -> O[M, N] performs a 2*N-wide contraction.
      flops = 4.0 * M * N * K;
      bytes = (M * K + K * 2.0 * N) * inB + (M * N) * outB;
      break;
    case KernelKind::GeGlu:
      bytes = (M * 2.0 * N) * inB + (M * N) * outB;
      break;
    case KernelKind::Softmax:
      bytes = (M * N) * (inB + outB);
      break;
    case KernelKind::VocabOnline:
      bytes = (M * N) * inB + (3.0 * M) * outB;
      break;
    case KernelKind::EmitOnly:
      return;
  }
  res.tflops = flops / (res.p50Ms * 1e9);
  res.gbps = bytes / (res.p50Ms * 1e6);
}

// ---------------------------------------------------------------------------
// 8. Emit-Only Inspector & Metal 3.2 Live Executor
// ---------------------------------------------------------------------------

KernelResult inspectEmitOnly(const ManifestRow &row, const std::string &label,
                             const std::filesystem::path &metalPath) {
  KernelResult res;
  res.label = label;
  res.name = row.name;
  res.variant = "spec";
  res.kind = row.kind;
  res.inTy = row.inTy;
  res.outTy = row.outTy;
  res.M = row.M; res.N = row.N; res.K = row.K;
  res.gridX = row.gridX; res.gridY = row.gridY; res.gridZ = row.gridZ;
  res.blockX = row.blockX; res.blockY = row.blockY; res.blockZ = row.blockZ;
  res.sharedBytes = row.sharedBytes;
  res.usesMma = row.usesMma;
  res.usesWarp = row.usesWarp;
  res.tileM = row.tileM; res.tileN = row.tileN; res.tileK = row.tileK;

  const PhysMemSample pm = samplePhysFootprint();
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

struct KernelBuffers {
  id<MTLBuffer> b0 = nil;
  id<MTLBuffer> b1 = nil;
  id<MTLBuffer> b2 = nil;
  id<MTLBuffer> b3 = nil;
  uint64_t expectedMaxSlot = 0;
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

KernelBuffers allocateAndPopulate(id<MTLDevice> dev, const ManifestRow &row) {
  KernelBuffers kb;
  const uint64_t inB  = dtypeInfo(row.inTy).elemBytes;
  const uint64_t outB = dtypeInfo(row.outTy).elemBytes;

  switch (row.kind) {
    case KernelKind::Dense:
    case KernelKind::DenseExact: {
      kb.b0 = allocSharedBuf(dev, row.M * row.K * inB, kb.errMsg);
      if (!kb.b0) return kb;
      kb.b1 = allocSharedBuf(dev, row.K * row.N * inB, kb.errMsg);
      if (!kb.b1) return kb;
      kb.b2 = allocSharedBuf(dev, row.M * row.N * outB, kb.errMsg);
      if (!kb.b2) return kb;
      kb.expectedMaxSlot = 2;
      populateMatmulInputs([kb.b0 contents], [kb.b1 contents], row.M, row.N, row.K,
                           row.inTy, row.kind == KernelKind::DenseExact, 1.0f);
      break;
    }
    case KernelKind::GeGlu: {
      kb.b0 = allocSharedBuf(dev, row.M * 2u * row.N * inB, kb.errMsg);
      if (!kb.b0) return kb;
      kb.b1 = allocSharedBuf(dev, row.M * row.N * outB, kb.errMsg);
      if (!kb.b1) return kb;
      kb.expectedMaxSlot = 1;
      populateGeGluInput([kb.b0 contents], row.M, row.N, row.inTy);
      break;
    }
    case KernelKind::GateUpGeGluFused: {
      kb.b0 = allocSharedBuf(dev, row.M * row.K * inB, kb.errMsg);
      if (!kb.b0) return kb;
      kb.b1 = allocSharedBuf(dev, row.K * 2u * row.N * inB, kb.errMsg);
      if (!kb.b1) return kb;
      kb.b2 = allocSharedBuf(dev, row.M * row.N * outB, kb.errMsg);
      if (!kb.b2) return kb;
      kb.expectedMaxSlot = 2;
      populateMatmulInputs([kb.b0 contents], [kb.b1 contents], row.M, 2u * row.N, row.K,
                           row.inTy, false, 1.5f);
      break;
    }
    case KernelKind::Softmax: {
      kb.b0 = allocSharedBuf(dev, row.M * row.N * inB, kb.errMsg);
      if (!kb.b0) return kb;
      kb.b1 = allocSharedBuf(dev, row.M * row.N * outB, kb.errMsg);
      if (!kb.b1) return kb;
      kb.expectedMaxSlot = 3;
      populateLogitInput([kb.b0 contents], row.M, row.N, row.inTy);
      break;
    }
    case KernelKind::VocabOnline: {
      kb.b0 = allocSharedBuf(dev, row.M * row.N * inB, kb.errMsg);
      if (!kb.b0) return kb;
      kb.b1 = allocSharedBuf(dev, row.M * outB, kb.errMsg);
      if (!kb.b1) return kb;
      kb.b2 = allocSharedBuf(dev, row.M * outB, kb.errMsg);
      if (!kb.b2) return kb;
      kb.b3 = allocSharedBuf(dev, row.M * outB, kb.errMsg);
      if (!kb.b3) return kb;
      kb.expectedMaxSlot = 5;
      populateLogitInput([kb.b0 contents], row.M, row.N, row.inTy);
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
    case KernelKind::DenseExact:
    case KernelKind::GateUpGeGluFused:
      fillPoison([kb.b2 contents], row.outTy, row.M * row.N);
      break;
    case KernelKind::GeGlu:
    case KernelKind::Softmax:
      fillPoison([kb.b1 contents], row.outTy, row.M * row.N);
      break;
    case KernelKind::VocabOnline:
      fillPoison([kb.b1 contents], row.outTy, row.M);
      fillPoison([kb.b2 contents], row.outTy, row.M);
      fillPoison([kb.b3 contents], row.outTy, row.M);
      break;
    case KernelKind::EmitOnly:
      break;
  }
}

void bindKernelArgs(id<MTLComputeCommandEncoder> enc, const ManifestRow &row,
                    const KernelBuffers &kb) {
  const int64_t mVal = static_cast<int64_t>(row.M);
  const int64_t nVal = static_cast<int64_t>(row.N);
  switch (row.kind) {
    case KernelKind::Dense:
    case KernelKind::DenseExact:
    case KernelKind::GateUpGeGluFused:
      [enc setBuffer:kb.b0 offset:0 atIndex:0];
      [enc setBuffer:kb.b1 offset:0 atIndex:1];
      [enc setBuffer:kb.b2 offset:0 atIndex:2];
      break;
    case KernelKind::GeGlu:
      [enc setBuffer:kb.b0 offset:0 atIndex:0];
      [enc setBuffer:kb.b1 offset:0 atIndex:1];
      break;
    case KernelKind::Softmax:
      [enc setBuffer:kb.b0 offset:0 atIndex:0];
      [enc setBuffer:kb.b1 offset:0 atIndex:1];
      [enc setBytes:&mVal length:sizeof(int64_t) atIndex:2];
      [enc setBytes:&nVal length:sizeof(int64_t) atIndex:3];
      break;
    case KernelKind::VocabOnline:
      [enc setBuffer:kb.b0 offset:0 atIndex:0];
      [enc setBuffer:kb.b1 offset:0 atIndex:1];
      [enc setBuffer:kb.b2 offset:0 atIndex:2];
      [enc setBuffer:kb.b3 offset:0 atIndex:3];
      [enc setBytes:&mVal length:sizeof(int64_t) atIndex:4];
      [enc setBytes:&nVal length:sizeof(int64_t) atIndex:5];
      break;
    case KernelKind::EmitOnly:
      break;
  }
}

struct DispatchOutcome {
  bool ok = false;
  double gpuMs = 0.0;
  std::string errMsg;
};

DispatchOutcome dispatchOnce(id<MTLCommandQueue> queue, id<MTLComputePipelineState> pso,
                             const ManifestRow &row, const KernelBuffers &kb,
                             uint64_t gX, uint64_t gY, uint64_t gZ,
                             uint64_t bX, uint64_t bY, uint64_t bZ) {
  DispatchOutcome out;
  @autoreleasepool {
    const auto w0 = Clock::now();
    id<MTLCommandBuffer> cb = [queue commandBuffer];
    if (!cb) {
      out.errMsg = "commandBuffer_nil";
      return out;
    }
    id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
    if (!enc) {
      out.errMsg = "computeCommandEncoder_nil";
      return out;
    }
    [enc setComputePipelineState:pso];
    bindKernelArgs(enc, row, kb);
    [enc dispatchThreadgroups:MTLSizeMake(gX, gY, gZ)
        threadsPerThreadgroup:MTLSizeMake(bX, bY, bZ)];
    [enc endEncoding];
    [cb commit];
    [cb waitUntilCompleted];
    const auto w1 = Clock::now();

    if (cb.status != MTLCommandBufferStatusCompleted) {
      std::ostringstream os;
      os << "cmdbuf_status=" << static_cast<int>(cb.status);
      if (cb.error) {
        os << ":" << sanitizeOneLine([[cb.error localizedDescription] UTF8String], 120);
      }
      out.errMsg = os.str();
      return out;
    }
    const double gpuStart = cb.GPUStartTime;
    const double gpuEnd = cb.GPUEndTime;
    if (gpuStart > 0.0 && gpuEnd >= gpuStart) {
      out.gpuMs = (gpuEnd - gpuStart) * 1000.0;
    } else {
      out.gpuMs = std::chrono::duration<double, std::milli>(w1 - w0).count();
    }
    out.ok = true;
  }
  return out;
}

OracleMetrics runOracle(const ManifestRow &row, const KernelBuffers &kb) {
  switch (row.kind) {
    case KernelKind::Dense:
      return verifyDenseMatmul(row, [kb.b0 contents], [kb.b1 contents], [kb.b2 contents], false);
    case KernelKind::DenseExact:
      return verifyDenseMatmul(row, [kb.b0 contents], [kb.b1 contents], [kb.b2 contents], true);
    case KernelKind::GeGlu:
      return verifyGeGlu(row, [kb.b0 contents], [kb.b1 contents]);
    case KernelKind::GateUpGeGluFused:
      return verifyGateUpGeGluFused(row, [kb.b0 contents], [kb.b1 contents], [kb.b2 contents]);
    case KernelKind::Softmax:
      return verifySoftmax(row, [kb.b0 contents], [kb.b1 contents]);
    case KernelKind::VocabOnline:
      return verifyVocabOnline(row, [kb.b0 contents], [kb.b1 contents], [kb.b2 contents], [kb.b3 contents]);
    case KernelKind::EmitOnly:
      return {};
  }
}

KernelResult executeVariant(
    id<MTLDevice> dev, id<MTLCommandQueue> queue, id<MTLComputePipelineState> pso,
    const ManifestRow &row, const KernelBuffers &kb,
    const std::string &label, const std::string &resName, const std::string &variant,
    uint64_t gX, uint64_t gY, uint64_t gZ, uint64_t bX, uint64_t bY, uint64_t bZ,
    double compileMs, int warmups, int runs,
    double beforeMiB, double &peakMiB, const std::string &extraNote) {
  KernelResult res;
  res.label = label;
  res.name = resName;
  res.variant = variant;
  res.kind = row.kind;
  res.inTy = row.inTy;
  res.outTy = row.outTy;
  res.M = row.M; res.N = row.N; res.K = row.K;
  res.gridX = gX; res.gridY = gY; res.gridZ = gZ;
  res.blockX = bX; res.blockY = bY; res.blockZ = bZ;
  res.sharedBytes = row.sharedBytes;
  res.usesMma = row.usesMma;
  res.usesWarp = row.usesWarp;
  res.tileM = row.tileM; res.tileN = row.tileN; res.tileK = row.tileK;
  res.compileMs = compileMs;

  const uint64_t tgThreads = bX * bY * bZ;
  if (gX == 0 || gY == 0 || gZ == 0 || bX == 0 || bY == 0 || bZ == 0 ||
      tgThreads > static_cast<uint64_t>(pso.maxTotalThreadsPerThreadgroup)) {
    res.status = RunStatus::RuntimeFail;
    res.note = "bad_launch(tgThreads=" + std::to_string(tgThreads) + ",max=" +
               std::to_string(static_cast<uint64_t>(pso.maxTotalThreadsPerThreadgroup)) + ")";
    res.peakPhysMiB = peakMiB;
    res.deltaPhysMiB = std::max(0.0, peakMiB - beforeMiB);
    return res;
  }

  // Dedicated verification dispatch on freshly poisoned outputs.
  poisonOutputs(row, kb);
  const DispatchOutcome verifyDisp = dispatchOnce(queue, pso, row, kb, gX, gY, gZ, bX, bY, bZ);
  peakMiB = std::max(peakMiB, samplePhysFootprint().curMiB);
  if (!verifyDisp.ok) {
    res.status = RunStatus::RuntimeFail;
    res.note = verifyDisp.errMsg;
    res.peakPhysMiB = peakMiB;
    res.deltaPhysMiB = std::max(0.0, peakMiB - beforeMiB);
    return res;
  }

  const OracleMetrics om = runOracle(row, kb);
  res.maxAbsErr = om.maxAbsErr;
  res.relL2Err = om.relL2Err;
  res.nanInfCount = om.nanInfCount;
  res.verifiedElems = om.verifiedElems;
  res.status = om.passed ? RunStatus::Pass : RunStatus::Fail;
  res.note = extraNote;
  if (!om.note.empty()) {
    if (!res.note.empty()) res.note += ";";
    res.note += om.note;
  }

  // Watchdog-safe warmup + timed runs (each in its own MTLCommandBuffer).
  for (int w = 0; w < warmups; ++w) {
    const DispatchOutcome d = dispatchOnce(queue, pso, row, kb, gX, gY, gZ, bX, bY, bZ);
    if (!d.ok) {
      res.status = RunStatus::RuntimeFail;
      res.note = "warmup_" + std::to_string(w) + ":" + d.errMsg;
      res.peakPhysMiB = std::max(peakMiB, samplePhysFootprint().curMiB);
      res.deltaPhysMiB = std::max(0.0, res.peakPhysMiB - beforeMiB);
      return res;
    }
  }

  std::vector<double> gpuTimesMs;
  gpuTimesMs.reserve(static_cast<size_t>(std::max(1, runs)));
  for (int r = 0; r < runs; ++r) {
    const DispatchOutcome d = dispatchOnce(queue, pso, row, kb, gX, gY, gZ, bX, bY, bZ);
    if (!d.ok) {
      res.status = RunStatus::RuntimeFail;
      res.note = "run_" + std::to_string(r) + ":" + d.errMsg;
      res.peakPhysMiB = std::max(peakMiB, samplePhysFootprint().curMiB);
      res.deltaPhysMiB = std::max(0.0, res.peakPhysMiB - beforeMiB);
      return res;
    }
    gpuTimesMs.push_back(d.gpuMs);
  }

  peakMiB = std::max(peakMiB, samplePhysFootprint().curMiB);
  res.p50Ms = percentile(gpuTimesMs, 0.50);
  res.p95Ms = percentile(gpuTimesMs, 0.95);
  computeThroughput(res);
  res.peakPhysMiB = peakMiB;
  res.deltaPhysMiB = std::max(0.0, peakMiB - beforeMiB);
  (void)dev;
  return res;
}

void runManifestRow(id<MTLDevice> dev, id<MTLCommandQueue> queue,
                    const ManifestRow &row, const std::string &label,
                    const std::filesystem::path &manifestDir,
                    int warmups, int runs,
                    std::vector<KernelResult> &allResults,
                    double &globalPeakMiB) {
  const std::filesystem::path metalPath = resolveMetalPath(manifestDir, row.metalFile);
  if (row.kind == KernelKind::EmitOnly) {
    KernelResult r = inspectEmitOnly(row, label, metalPath);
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

    auto makeFail = [&](RunStatus st, double compileMs, const std::string &msg) {
      KernelResult res;
      res.label = label;
      res.name = row.name;
      res.variant = "spec";
      res.kind = row.kind;
      res.inTy = row.inTy;
      res.outTy = row.outTy;
      res.M = row.M; res.N = row.N; res.K = row.K;
      res.gridX = row.gridX; res.gridY = row.gridY; res.gridZ = row.gridZ;
      res.blockX = row.blockX; res.blockY = row.blockY; res.blockZ = row.blockZ;
      res.sharedBytes = row.sharedBytes;
      res.usesMma = row.usesMma;
      res.usesWarp = row.usesWarp;
      res.tileM = row.tileM; res.tileN = row.tileN; res.tileK = row.tileK;
      res.status = st;
      res.compileMs = compileMs;
      const PhysMemSample now = samplePhysFootprint();
      localPeakMiB = std::max(localPeakMiB, now.curMiB);
      globalPeakMiB = std::max({globalPeakMiB, localPeakMiB, now.lifetimePeakMiB});
      res.peakPhysMiB = localPeakMiB;
      res.deltaPhysMiB = std::max(0.0, localPeakMiB - before.curMiB);
      res.note = sanitizeOneLine(msg);
      return res;
    };

    std::ifstream ifs(metalPath);
    if (!ifs) {
      allResults.push_back(makeFail(RunStatus::CompileFail, 0.0,
                                    "missing_metal_file:" + metalPath.string()));
      return;
    }
    std::ostringstream ss;
    ss << ifs.rdbuf();
    const std::string src = ss.str();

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
      const double cMs = std::chrono::duration<double, std::milli>(Clock::now() - c0).count();
      const std::string msg = compErr ? [[compErr localizedDescription] UTF8String] : "unknown_compile_error";
      std::cerr << "[" << label << "] COMPILE_FAIL " << row.name << ": "
                << sanitizeOneLine(msg, 240) << "\n";
      allResults.push_back(makeFail(RunStatus::CompileFail, cMs, msg));
      return;
    }

    id<MTLFunction> fn = findKernelFunction(lib, row.name);
    if (!fn) {
      const double cMs = std::chrono::duration<double, std::milli>(Clock::now() - c0).count();
      allResults.push_back(makeFail(RunStatus::CompileFail, cMs,
                                    "kernel_function_not_found:" + row.name));
      return;
    }

    NSError *psoErr = nil;
    MTLAutoreleasedComputePipelineReflection refl = nil;
    id<MTLComputePipelineState> pso =
        [dev newComputePipelineStateWithFunction:fn
                                         options:MTLPipelineOptionBindingInfo
                                      reflection:&refl
                                           error:&psoErr];
    const double compileMs = std::chrono::duration<double, std::milli>(Clock::now() - c0).count();
    if (!pso) {
      const std::string msg = psoErr ? [[psoErr localizedDescription] UTF8String] : "unknown_pso_error";
      std::cerr << "[" << label << "] COMPILE_FAIL(PSO) " << row.name << ": "
                << sanitizeOneLine(msg, 240) << "\n";
      allResults.push_back(makeFail(RunStatus::CompileFail, compileMs, msg));
      return;
    }

    KernelBuffers kb = allocateAndPopulate(dev, row);
    localPeakMiB = std::max(localPeakMiB, samplePhysFootprint().curMiB);
    if (!kb.errMsg.empty()) {
      allResults.push_back(makeFail(RunStatus::RuntimeFail, compileMs, kb.errMsg));
      return;
    }

    // Guard against shaders expecting buffer slots beyond the manifest contract.
    if (refl) {
      for (id<MTLBinding> b in refl.bindings) {
        if (b.type == MTLBindingTypeBuffer && b.used && b.index > kb.expectedMaxSlot) {
          allResults.push_back(makeFail(
              RunStatus::RuntimeFail, compileMs,
              "unexpected_buffer_slot(" + std::to_string(static_cast<uint64_t>(b.index)) +
              ">max_" + std::to_string(kb.expectedMaxSlot) + ")"));
          return;
        }
      }
    }

    // 1. Always execute & verify at the exact manifest `spec` launch geometry.
    KernelResult specRes = executeVariant(
        dev, queue, pso, row, kb, label, row.name, "spec",
        row.gridX, row.gridY, row.gridZ, row.blockX, row.blockY, row.blockZ,
        compileMs, warmups, runs, before.curMiB, localPeakMiB, "");
    globalPeakMiB = std::max({globalPeakMiB, localPeakMiB, samplePhysFootprint().lifetimePeakMiB});
    allResults.push_back(std::move(specRes));

    // 2. For warp-reduce kernels (`softmax`, `vocab_online`) whose spec gridX < M,
    //    also run a 1-TG/row diagnostic entry so full-GPU bandwidth is measured
    //    alongside the exact spec launch (exposing GpuCommon.idr:675).
    if (row.usesWarp &&
        (row.kind == KernelKind::Softmax || row.kind == KernelKind::VocabOnline) &&
        row.gridX < row.M) {
      KernelResult diagRes = executeVariant(
          dev, queue, pso, row, kb, label, row.name + "__1tg_per_row", "1tg_per_row",
          row.M, 1u, 1u, row.blockX, row.blockY, row.blockZ,
          compileMs, warmups, runs, before.curMiB, localPeakMiB,
          "diag:1tg_per_row(GpuCommon:675)");
      globalPeakMiB = std::max({globalPeakMiB, localPeakMiB, samplePhysFootprint().lifetimePeakMiB});
      allResults.push_back(std::move(diagRes));
    }
  }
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
         "gridX\tgridY\tgridZ\tblockX\tblockY\tblockZ\tsharedBytes\t"
         "usesMma\tusesWarp\ttileM\ttileN\ttileK\tstatus\tcompile_ms\t"
         "p50_ms\tp95_ms\ttflops\tgbps\tmax_abs_err\trel_l2_err\tnan_inf\t"
         "verified_elems\tpeak_phys_mib\tdelta_phys_mib\tnote\n";
  for (const auto &r : results) {
    ofs << r.label << '\t' << r.name << '\t' << r.variant << '\t'
        << kindName(r.kind) << '\t' << dtypeInfo(r.inTy).name << '\t' << dtypeInfo(r.outTy).name << '\t'
        << r.M << '\t' << r.N << '\t' << r.K << '\t'
        << r.gridX << '\t' << r.gridY << '\t' << r.gridZ << '\t'
        << r.blockX << '\t' << r.blockY << '\t' << r.blockZ << '\t'
        << r.sharedBytes << '\t' << (r.usesMma ? 1 : 0) << '\t' << (r.usesWarp ? 1 : 0) << '\t'
        << r.tileM << '\t' << r.tileN << '\t' << r.tileK << '\t'
        << statusName(r.status) << '\t'
        << std::fixed << std::setprecision(3) << r.compileMs << '\t'
        << std::fixed << std::setprecision(4) << r.p50Ms << '\t'
        << std::fixed << std::setprecision(4) << r.p95Ms << '\t'
        << std::fixed << std::setprecision(4) << r.tflops << '\t'
        << std::fixed << std::setprecision(2) << r.gbps << '\t'
        << std::scientific << std::setprecision(3) << r.maxAbsErr << '\t'
        << std::scientific << std::setprecision(3) << r.relL2Err << '\t'
        << r.nanInfCount << '\t' << r.verifiedElems << '\t'
        << std::fixed << std::setprecision(1) << r.peakPhysMiB << '\t'
        << std::fixed << std::setprecision(1) << r.deltaPhysMiB << '\t'
        << sanitizeOneLine(r.note) << '\n';
  }
}

void printTable(const std::string &label, const std::string &gpuName,
                int warmups, int runs, double globalPeakMiB,
                const std::vector<KernelResult> &results) {
  std::cout << "\n=== Metal 3.2 Runner [" << label << "] | GPU: " << gpuName
            << " | warmups=" << warmups << " runs=" << runs << " ===\n";
  std::cout << std::left
            << std::setw(50) << "name"
            << std::setw(20) << "kind"
            << std::setw(12) << "types"
            << std::setw(18) << "MxNxK"
            << std::setw(15) << "grid/blk"
            << std::setw(13) << "status"
            << std::right
            << std::setw(9)  << "p50_ms"
            << std::setw(9)  << "p95_ms"
            << std::setw(11) << "perf"
            << std::setw(11) << "maxAbs"
            << std::setw(11) << "relL2"
            << std::setw(7)  << "nan"
            << std::setw(9)  << "peakMiB"
            << "\n";
  std::cout << std::string(195, '-') << "\n";

  int nPass = 0, nFail = 0, nCompFail = 0, nRtFail = 0, nEmitOnly = 0;
  for (const auto &r : results) {
    switch (r.status) {
      case RunStatus::Pass:         ++nPass; break;
      case RunStatus::Fail:         ++nFail; break;
      case RunStatus::CompileFail:  ++nCompFail; break;
      case RunStatus::RuntimeFail:  ++nRtFail; break;
      case RunStatus::EmitOnlyOk:   ++nEmitOnly; break;
      case RunStatus::EmitOnlyFail: ++nFail; break;
    }
    const std::string types = std::string(dtypeInfo(r.inTy).name) + "->" + dtypeInfo(r.outTy).name;
    const std::string shape = std::to_string(r.M) + "x" + std::to_string(r.N) + "x" + std::to_string(r.K);
    const std::string geom  = std::to_string(r.gridX) + "x" + std::to_string(r.gridY) + "/" +
                              std::to_string(r.blockX) + "x" + std::to_string(r.blockY);
    std::ostringstream perf;
    if (r.status == RunStatus::Pass || r.status == RunStatus::Fail) {
      if (isContractionKind(r.kind)) {
        perf << std::fixed << std::setprecision(2) << r.tflops << " TF";
      } else {
        perf << std::fixed << std::setprecision(1) << r.gbps << " GB";
      }
    } else {
      perf << "-";
    }

    std::cout << std::left
              << std::setw(50) << (r.name.size() > 49 ? r.name.substr(0, 49) : r.name)
              << std::setw(20) << kindName(r.kind)
              << std::setw(12) << types
              << std::setw(18) << shape
              << std::setw(15) << geom
              << std::setw(13) << statusName(r.status)
              << std::right;
    if (r.status == RunStatus::Pass || r.status == RunStatus::Fail) {
      std::cout << std::setw(9)  << std::fixed << std::setprecision(3) << r.p50Ms
                << std::setw(9)  << std::fixed << std::setprecision(3) << r.p95Ms
                << std::setw(11) << perf.str()
                << std::setw(11) << std::scientific << std::setprecision(2) << r.maxAbsErr
                << std::setw(11) << std::scientific << std::setprecision(2) << r.relL2Err
                << std::setw(7)  << r.nanInfCount
                << std::setw(9)  << std::fixed << std::setprecision(1) << r.peakPhysMiB;
    } else {
      std::cout << std::setw(9)  << "-"
                << std::setw(9)  << "-"
                << std::setw(11) << "-"
                << std::setw(11) << "-"
                << std::setw(11) << "-"
                << std::setw(7)  << "-"
                << std::setw(9)  << std::fixed << std::setprecision(1) << r.peakPhysMiB;
    }
    if (!r.note.empty()) {
      std::cout << "  [" << sanitizeOneLine(r.note, 64) << "]";
    }
    std::cout << "\n";
  }

  const PhysMemSample finalMem = samplePhysFootprint();
  const double peak = std::max({globalPeakMiB, finalMem.lifetimePeakMiB, finalMem.curMiB});
  std::cout << std::string(195, '-') << "\n";
  std::cout << "Summary [" << label << "]: PASS=" << nPass << " FAIL=" << nFail
            << " COMPILE_FAIL=" << nCompFail << " RUNTIME_FAIL=" << nRtFail
            << " EMIT_ONLY=" << nEmitOnly
            << " | peak_phys_footprint=" << std::fixed << std::setprecision(1) << peak << " MiB"
            << " (cur=" << finalMem.curMiB << " MiB)\n";
}

} // namespace

int main(int argc, char **argv) {
  if (argc < 3) {
    std::cerr << "Usage: " << argv[0]
              << " <manifest.tsv> <label> [--warmups 10] [--runs 50] [--tsv-out <out.tsv>] [--strict]\n";
    return 2;
  }

  const std::filesystem::path manifestPath(argv[1]);
  const std::string label(argv[2]);
  int warmups = 10;
  int runs = 50;
  std::optional<std::filesystem::path> tsvOut;
  bool strict = false;

  for (int i = 3; i < argc; ++i) {
    const std::string_view arg(argv[i]);
    if (arg == "--warmups" && i + 1 < argc) {
      warmups = std::atoi(argv[++i]);
    } else if (arg == "--runs" && i + 1 < argc) {
      runs = std::atoi(argv[++i]);
    } else if (arg == "--tsv-out" && i + 1 < argc) {
      tsvOut = std::filesystem::path(argv[++i]);
    } else if (arg == "--strict") {
      strict = true;
    } else {
      std::cerr << "runner: unknown argument: " << arg << "\n";
      return 2;
    }
  }
  if (warmups < 0 || runs < 1) {
    std::cerr << "runner: invalid --warmups/--runs\n";
    return 2;
  }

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

  std::vector<KernelResult> results;
  results.reserve(rows.size() + 4);
  double globalPeakMiB = samplePhysFootprint().curMiB;

  for (const auto &row : rows) {
    runManifestRow(dev, queue, row, label, manifestDir, warmups, runs, results, globalPeakMiB);
  }

  printTable(label, gpuName, warmups, runs, globalPeakMiB, results);
  if (tsvOut) {
    writeTsv(*tsvOut, results);
  }

  if (strict) {
    for (const auto &r : results) {
      if (r.status != RunStatus::Pass && r.status != RunStatus::EmitOnlyOk) {
        return 1;
      }
    }
  }
  return 0;
}
