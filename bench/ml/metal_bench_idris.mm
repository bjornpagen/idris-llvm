// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Live Apple Silicon Metal 3.2/4.0 GPU benchmark runner for pure-Idris
// `UOp.Emit.Metal.*` shaders vs Apple MetalPerformanceShaders (MPS).
//
// Reads `.metal` files dumped directly by `DumpMetalBench.idr` with zero
// hand-edited shader overrides, verifies every kernel against an FP64 CPU
// reference oracle before timing, and reports single-dispatch GPU hardware
// time (`GPUEndTime - GPUStartTime`), end-to-end host wall-clock latency, and
// batched multi-dispatch amortized latency.

#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#import <MetalPerformanceShaders/MetalPerformanceShaders.h>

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
#include <numeric>
#include <sstream>
#include <string>
#include <string_view>
#include <tuple>
#include <vector>

namespace {

enum class DType { F16, F32 };
enum class MetricUnit { TFlops, GbPerSec };
enum class MetalLang { Msl32, Msl40 };

size_t dtypeBytes(DType dt) { return dt == DType::F16 ? 2u : 4u; }

MPSDataType toMpsDataType(DType dt) {
  return dt == DType::F16 ? MPSDataTypeFloat16 : MPSDataTypeFloat32;
}

// IEEE-754 exact round-to-nearest-even F32 <-> F16 bit conversion.
uint16_t f32ToF16(float x) {
  const uint32_t b = std::bit_cast<uint32_t>(x);
  const uint32_t sign = (b >> 16u) & 0x8000u;
  const int32_t exp = static_cast<int32_t>((b >> 23u) & 0xFFu) - 127 + 15;
  uint32_t mant = b & 0x7FFFFFu;
  if (exp <= 0) {
    if (exp < -10) return static_cast<uint16_t>(sign);
    mant = (mant | 0x800000u) >> static_cast<uint32_t>(1 - exp);
    return static_cast<uint16_t>(sign | ((mant + 0x1000u) >> 13u));
  }
  if (exp >= 31) return static_cast<uint16_t>(sign | 0x7C00u);
  return static_cast<uint16_t>(sign | (static_cast<uint32_t>(exp) << 10u) | ((mant + 0x1000u) >> 13u));
}

float f16ToF32(uint16_t h) {
  const uint32_t sign = (static_cast<uint32_t>(h) & 0x8000u) << 16u;
  const uint32_t exp = (static_cast<uint32_t>(h) >> 10u) & 0x1Fu;
  const uint32_t mant = static_cast<uint32_t>(h) & 0x3FFu;
  if (exp == 0u) {
    if (mant == 0u) return std::bit_cast<float>(sign);
    const float v = static_cast<float>(mant) * (1.0f / 16777216.0f);
    return sign ? -v : v;
  }
  if (exp == 31u) return std::bit_cast<float>(sign | 0x7F800000u | (mant << 13u));
  return std::bit_cast<float>(sign | ((exp + 112u) << 23u) | (mant << 13u));
}

double percentile(const std::vector<double> &sorted, double q) {
  if (sorted.empty()) return 0.0;
  const double pos = q * static_cast<double>(sorted.size() - 1u);
  const size_t lo = static_cast<size_t>(std::floor(pos));
  const size_t hi = std::min(sorted.size() - 1u, lo + 1u);
  const double frac = pos - static_cast<double>(lo);
  return sorted[lo] * (1.0 - frac) + sorted[hi] * frac;
}

std::string jsonEscape(std::string_view s) {
  std::string out;
  out.reserve(s.size() + 8);
  for (char c : s) {
    switch (c) {
      case '"':  out += "\\\""; break;
      case '\\': out += "\\\\"; break;
      case '\n': out += "\\n";  break;
      case '\r': out += "\\r";  break;
      case '\t': out += "\\t";  break;
      default:   out.push_back(c); break;
    }
  }
  return out;
}

std::string readFileStrict(const std::filesystem::path &path) {
  std::ifstream ifs(path);
  if (!ifs) {
    std::cerr << "FATAL: missing emitted shader file: " << path << "\n";
    std::exit(2);
  }
  std::ostringstream ss;
  ss << ifs.rdbuf();
  return ss.str();
}

struct CompileOut {
  id<MTLComputePipelineState> pso = nil;
  std::string error;
};

CompileOut compileMslFile(id<MTLDevice> dev, const std::filesystem::path &path,
                          const std::string &kernelName, MetalLang lang) {
  @autoreleasepool {
    const std::string src = readFileStrict(path);
    MTLCompileOptions *opts = [[MTLCompileOptions alloc] init];
    if (lang == MetalLang::Msl40) {
#if defined(__MAC_26_0)
      if (@available(macOS 26.0, *)) {
        opts.languageVersion = MTLLanguageVersion4_0;
      } else {
        return {nil, "macOS 26.0+ required for MTLLanguageVersion4_0"};
      }
#else
      return {nil, "SDK lacks MTLLanguageVersion4_0"};
#endif
    } else {
      if (@available(macOS 15.0, *)) opts.languageVersion = MTLLanguageVersion3_2;
      else opts.languageVersion = MTLLanguageVersion3_1;
    }
    NSError *err = nil;
    NSString *nsSrc = [[NSString alloc] initWithBytes:src.data()
                                               length:src.size()
                                             encoding:NSUTF8StringEncoding];
    id<MTLLibrary> lib = [dev newLibraryWithSource:nsSrc options:opts error:&err];
    if (!lib) {
      std::string msg = err ? [[err localizedDescription] UTF8String] : "unknown compile error";
      return {nil, msg};
    }
    id<MTLFunction> fn = [lib newFunctionWithName:[NSString stringWithUTF8String:kernelName.c_str()]];
    if (!fn) return {nil, "kernel function '" + kernelName + "' not found in " + path.string()};
    id<MTLComputePipelineState> pso = [dev newComputePipelineStateWithFunction:fn error:&err];
    if (!pso) {
      std::string msg = err ? [[err localizedDescription] UTF8String] : "unknown PSO error";
      return {nil, msg};
    }
    return {pso, ""};
  }
}

struct DispatchBind {
  std::vector<id<MTLBuffer>> bufs;
  std::vector<std::pair<uint32_t, std::vector<uint8_t>>> scalars;
  MTLSize tgCount;
  MTLSize tgSize;
};

template <class T>
std::pair<uint32_t, std::vector<uint8_t>> scArg(uint32_t idx, T v) {
  std::vector<uint8_t> raw(sizeof(T));
  std::memcpy(raw.data(), &v, sizeof(T));
  return {idx, std::move(raw)};
}

struct TimingResult {
  double gpuP50Us = 0.0;
  double gpuMinUs = 0.0;
  double wallP50Us = 0.0;
  double wallP99Us = 0.0;
  double wallMinUs = 0.0;
  double batchedGpuUs = 0.0;
  double batchedWallUs = 0.0;
  int batchN = 0;
  int iters = 0;
  int warmup = 0;
};

template <class EncodeFn>
TimingResult measureMetal(id<MTLCommandQueue> queue, EncodeFn &&encodeOnce,
                          int warmup, int iters, int defaultBatchN) {
  auto runSingle = [&]() -> std::pair<double, double> {
    @autoreleasepool {
      const auto t0 = std::chrono::steady_clock::now();
      id<MTLCommandBuffer> cb = [queue commandBufferWithUnretainedReferences];
      encodeOnce(cb);
      [cb commit];
      [cb waitUntilCompleted];
      const double wallUs =
          std::chrono::duration<double, std::micro>(std::chrono::steady_clock::now() - t0).count();
      const double g0 = [cb GPUStartTime];
      const double g1 = [cb GPUEndTime];
      const double gpuUs = (g1 > g0) ? ((g1 - g0) * 1e6) : wallUs;
      return {wallUs, gpuUs};
    }
  };

  for (int i = 0; i < warmup; ++i) runSingle();

  std::vector<double> walls, gpus;
  walls.reserve(static_cast<size_t>(iters));
  gpus.reserve(static_cast<size_t>(iters));
  for (int i = 0; i < iters; ++i) {
    auto [w, g] = runSingle();
    walls.push_back(w);
    gpus.push_back(g);
  }
  std::sort(walls.begin(), walls.end());
  std::sort(gpus.begin(), gpus.end());

  TimingResult tr;
  tr.iters = iters;
  tr.warmup = warmup;
  tr.wallMinUs = walls.front();
  tr.wallP50Us = percentile(walls, 0.50);
  tr.wallP99Us = percentile(walls, 0.99);
  tr.gpuMinUs = gpus.front();
  tr.gpuP50Us = percentile(gpus, 0.50);

  // Keep each batched command buffer well under macOS GPU watchdog (~5s).
  const int batchN = (tr.gpuP50Us > 15000.0) ? 16 : (tr.gpuP50Us > 5000.0 ? 40 : defaultBatchN);
  tr.batchN = batchN;

  auto runBatch = [&]() -> std::pair<double, double> {
    @autoreleasepool {
      const auto t0 = std::chrono::steady_clock::now();
      id<MTLCommandBuffer> cb = [queue commandBufferWithUnretainedReferences];
      for (int k = 0; k < batchN; ++k) encodeOnce(cb);
      [cb commit];
      [cb waitUntilCompleted];
      const double wallUs =
          std::chrono::duration<double, std::micro>(std::chrono::steady_clock::now() - t0).count();
      const double g0 = [cb GPUStartTime];
      const double g1 = [cb GPUEndTime];
      const double gpuUs = (g1 > g0) ? ((g1 - g0) * 1e6) : wallUs;
      return {wallUs / static_cast<double>(batchN), gpuUs / static_cast<double>(batchN)};
    }
  };

  runBatch(); // 1 batched warmup
  std::vector<double> bWalls, bGpus;
  constexpr int kBatchReps = 5;
  bWalls.reserve(kBatchReps);
  bGpus.reserve(kBatchReps);
  for (int r = 0; r < kBatchReps; ++r) {
    auto [bw, bg] = runBatch();
    bWalls.push_back(bw);
    bGpus.push_back(bg);
  }
  std::sort(bWalls.begin(), bWalls.end());
  std::sort(bGpus.begin(), bGpus.end());
  tr.batchedWallUs = percentile(bWalls, 0.50);
  tr.batchedGpuUs = percentile(bGpus, 0.50);
  return tr;
}

void encodeCompute(id<MTLCommandBuffer> cb, id<MTLComputePipelineState> pso, const DispatchBind &bind) {
  id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
  [enc setComputePipelineState:pso];
  for (size_t i = 0; i < bind.bufs.size(); ++i) {
    if (bind.bufs[i] != nil) [enc setBuffer:bind.bufs[i] offset:0 atIndex:static_cast<NSUInteger>(i)];
  }
  for (const auto &[idx, raw] : bind.scalars) {
    [enc setBytes:raw.data() length:static_cast<NSUInteger>(raw.size()) atIndex:static_cast<NSUInteger>(idx)];
  }
  [enc dispatchThreadgroups:bind.tgCount threadsPerThreadgroup:bind.tgSize];
  [enc endEncoding];
}

struct BenchRow {
  std::string key;
  std::string backend;      // "idris-llvm" | "idris-llvm-m4" | "idris-llvm-m2" | "apple-mps"
  std::string kernel;       // Human kernel name
  std::string shape;        // Human shape
  std::string dtype;        // Human dtype
  std::string shaderFile;   // Exact .metal filename (or "MPSMatrix*")
  MetricUnit unit = MetricUnit::TFlops;
  double flops = 0.0;
  double bytes = 0.0;
  double maxErr = 0.0;
  bool ok = true;
  std::string statusMsg;
  TimingResult tm;

  double gpuTflops() const { return tm.gpuP50Us > 0.0 ? (flops / (tm.gpuP50Us * 1e6)) : 0.0; }
  double batchedTflops() const { return tm.batchedGpuUs > 0.0 ? (flops / (tm.batchedGpuUs * 1e6)) : 0.0; }
  double gpuGbS() const { return tm.gpuP50Us > 0.0 ? (bytes / (tm.gpuP50Us * 1e3)) : 0.0; }
  double batchedGbS() const { return tm.batchedGpuUs > 0.0 ? (bytes / (tm.batchedGpuUs * 1e3)) : 0.0; }
};

void printRowJson(const BenchRow &r, bool trailingComma) {
  std::cout << "  {"
            << "\"key\":\"" << jsonEscape(r.key) << "\""
            << ",\"backend\":\"" << jsonEscape(r.backend) << "\""
            << ",\"kernel\":\"" << jsonEscape(r.kernel) << "\""
            << ",\"shape\":\"" << jsonEscape(r.shape) << "\""
            << ",\"dtype\":\"" << jsonEscape(r.dtype) << "\""
            << ",\"shader\":\"" << jsonEscape(r.shaderFile) << "\""
            << ",\"unit\":\"" << (r.unit == MetricUnit::TFlops ? "TFLOP/s" : "GB/s") << "\""
            << ",\"ok\":" << (r.ok ? "true" : "false")
            << ",\"status\":\"" << jsonEscape(r.statusMsg) << "\""
            << ",\"flops\":" << std::fixed << std::setprecision(1) << r.flops
            << ",\"bytes\":" << r.bytes
            << ",\"max_err\":" << std::scientific << std::setprecision(3) << r.maxErr
            << ",\"gpu_p50_us\":" << std::fixed << std::setprecision(2) << r.tm.gpuP50Us
            << ",\"gpu_min_us\":" << r.tm.gpuMinUs
            << ",\"wall_p50_us\":" << r.tm.wallP50Us
            << ",\"wall_p99_us\":" << r.tm.wallP99Us
            << ",\"wall_min_us\":" << r.tm.wallMinUs
            << ",\"batched_gpu_us\":" << r.tm.batchedGpuUs
            << ",\"batched_wall_us\":" << r.tm.batchedWallUs
            << ",\"batch_n\":" << r.tm.batchN
            << ",\"iters\":" << r.tm.iters
            << ",\"warmup\":" << r.tm.warmup
            << ",\"gpu_tflops\":" << std::setprecision(3) << r.gpuTflops()
            << ",\"batched_tflops\":" << r.batchedTflops()
            << ",\"gpu_gb_s\":" << std::setprecision(2) << r.gpuGbS()
            << ",\"batched_gb_s\":" << r.batchedGbS()
            << "}" << (trailingComma ? ",\n" : "\n");
}

} // namespace

int main(int argc, char **argv) {
  std::filesystem::path shaderDir = "/tmp/uop_mlbench/bench_shaders";
  int warmup = 20;
  int iters = 100;
  int batchN = 100;
  bool jsonOnly = false;
  bool skipMps = false;

  for (int i = 1; i < argc; ++i) {
    std::string_view a = argv[i];
    if (a == "--shader-dir" && i + 1 < argc) shaderDir = argv[++i];
    else if (a == "--warmup" && i + 1 < argc) warmup = std::atoi(argv[++i]);
    else if (a == "--iters" && i + 1 < argc) iters = std::atoi(argv[++i]);
    else if (a == "--batch" && i + 1 < argc) batchN = std::atoi(argv[++i]);
    else if (a == "--json") jsonOnly = true;
    else if (a == "--no-mps") skipMps = true;
  }

  @autoreleasepool {
    id<MTLDevice> dev = MTLCreateSystemDefaultDevice();
    if (!dev) {
      std::cerr << "FATAL: No Metal device found.\n";
      return 1;
    }
    id<MTLCommandQueue> queue = [dev newCommandQueue];
    const std::string devName = [[dev name] UTF8String];
    const MTLResourceOptions bufOpts = MTLResourceStorageModeShared;

    std::vector<BenchRow> rows;

    // -----------------------------------------------------------------------
    // 1. GEMM (F16->F16, F16->F32, F32->F32, Metal 4 CoopTensor, Bias+ReLU)
    // -----------------------------------------------------------------------
    auto runGemmCase = [&](const std::string &key, const std::string &kernelLabel,
                           const std::string &shaderFile, const std::string &fnName,
                           const std::string &backendTag, MetalLang lang,
                           uint32_t M, uint32_t N, uint32_t K,
                           uint32_t bm, uint32_t bn, uint32_t tgThreads,
                           DType inDt, DType outDt, bool withMps) {
      const size_t nA = size_t(M) * K;
      const size_t nB = size_t(K) * N;
      const size_t nC = size_t(M) * N;
      const std::string shapeStr = std::to_string(M) + "x" + std::to_string(N) + "x" + std::to_string(K);
      const std::string dtypeStr = (inDt == DType::F16 && outDt == DType::F16) ? "F16"
                                 : (inDt == DType::F16 && outDt == DType::F32) ? "F16->F32"
                                 : "F32";
      const double flops = 2.0 * double(M) * double(N) * double(K);
      const double bytes = double(nA + nB) * double(dtypeBytes(inDt)) + double(nC) * double(dtypeBytes(outDt));

      id<MTLBuffer> bA = [dev newBufferWithLength:nA * dtypeBytes(inDt) options:bufOpts];
      id<MTLBuffer> bB = [dev newBufferWithLength:nB * dtypeBytes(inDt) options:bufOpts];
      id<MTLBuffer> bC = [dev newBufferWithLength:nC * dtypeBytes(outDt) options:bufOpts];

      // Uncorrelated zero-mean hashed inputs (standard NN weight variance O(1/sqrt(K)))
      // so dot products stay O(1) across K=1024..4096 without artificial periodic resonance.
      auto hashF = [](uint64_t x) -> float {
        x ^= x >> 30u; x *= 0xbf58476d1ce4e5b9ULL;
        x ^= x >> 27u; x *= 0x94d049bb133111ebULL;
        x ^= x >> 31u;
        return static_cast<float>(int(x & 255u) - 128) * (1.0f / 1024.0f);
      };
      auto aVal = [&](uint32_t r, uint32_t c) { return hashF(0x100000001ULL ^ (uint64_t(r) << 20u) ^ c); };
      auto bVal = [&](uint32_t r, uint32_t c) { return hashF(0x9e3779b97f4a7c15ULL ^ (uint64_t(r) << 20u) ^ c); };
      if (inDt == DType::F16) {
        auto *pA = static_cast<uint16_t *>([bA contents]);
        auto *pB = static_cast<uint16_t *>([bB contents]);
        for (uint32_t r = 0; r < M; ++r)
          for (uint32_t c = 0; c < K; ++c) pA[size_t(r) * K + c] = f32ToF16(aVal(r, c));
        for (uint32_t r = 0; r < K; ++r)
          for (uint32_t c = 0; c < N; ++c) pB[size_t(r) * N + c] = f32ToF16(bVal(r, c));
      } else {
        auto *pA = static_cast<float *>([bA contents]);
        auto *pB = static_cast<float *>([bB contents]);
        for (uint32_t r = 0; r < M; ++r)
          for (uint32_t c = 0; c < K; ++c) pA[size_t(r) * K + c] = aVal(r, c);
        for (uint32_t r = 0; r < K; ++r)
          for (uint32_t c = 0; c < N; ++c) pB[size_t(r) * N + c] = bVal(r, c);
      }

      // Exact FP64 CPU oracle on 64 strided (r, c) coordinates covering edges & interior.
      std::vector<std::tuple<uint32_t, uint32_t, double>> oracle;
      oracle.reserve(64);
      for (uint32_t i = 0; i < 8u; ++i) {
        for (uint32_t j = 0; j < 8u; ++j) {
          const uint32_t r = (i * (M - 1u)) / 7u;
          const uint32_t c = (j * (N - 1u)) / 7u;
          double acc = 0.0;
          for (uint32_t k = 0; k < K; ++k) {
            const double av = (inDt == DType::F16) ? double(f16ToF32(f32ToF16(aVal(r, k)))) : double(aVal(r, k));
            const double bv = (inDt == DType::F16) ? double(f16ToF32(f32ToF16(bVal(k, c)))) : double(bVal(k, c));
            acc += av * bv;
          }
          oracle.emplace_back(r, c, acc);
        }
      }

      auto checkOracle = [&]() -> double {
        double mErr = 0.0;
        for (const auto &[r, c, ref] : oracle) {
          const size_t idx = size_t(r) * N + c;
          const double got = (outDt == DType::F16)
                                 ? double(f16ToF32(static_cast<const uint16_t *>([bC contents])[idx]))
                                 : double(static_cast<const float *>([bC contents])[idx]);
          mErr = std::max(mErr, std::fabs(got - ref));
        }
        return mErr;
      };
      // FP16 accumulation over K=4096 has rounding drift ~O(sqrt(K)*eps_f16); FP32 acc is much tighter.
      const double tol = (outDt == DType::F16) ? 0.15 : (inDt == DType::F16 ? 2e-2 : 1e-3);

      // Run pure-Idris emitted shader (zero macro overrides).
      {
        BenchRow row;
        row.key = key;
        row.backend = backendTag;
        row.kernel = kernelLabel;
        row.shape = shapeStr;
        row.dtype = dtypeStr;
        row.shaderFile = shaderFile;
        row.unit = MetricUnit::TFlops;
        row.flops = flops;
        row.bytes = bytes;

        auto comp = compileMslFile(dev, shaderDir / shaderFile, fnName, lang);
        if (!comp.pso) {
          row.ok = false;
          row.statusMsg = comp.error;
        } else {
          DispatchBind bind;
          bind.bufs = {bA, bB, bC};
          bind.scalars = {scArg<int64_t>(3, M), scArg<int64_t>(4, N), scArg<int64_t>(5, K)};
          bind.tgCount = MTLSizeMake((N + bn - 1u) / bn, (M + bm - 1u) / bm, 1);
          bind.tgSize = MTLSizeMake(tgThreads, 1, 1);

          std::memset([bC contents], 0, nC * dtypeBytes(outDt));
          {
            id<MTLCommandBuffer> cb = [queue commandBufferWithUnretainedReferences];
            encodeCompute(cb, comp.pso, bind);
            [cb commit];
            [cb waitUntilCompleted];
          }
          row.maxErr = checkOracle();
          if (row.maxErr > tol || !std::isfinite(row.maxErr)) {
            row.ok = false;
            row.statusMsg = "FP64 oracle mismatch: maxErr=" + std::to_string(row.maxErr) +
                            " > tol=" + std::to_string(tol);
          } else {
            row.tm = measureMetal(queue, [&](id<MTLCommandBuffer> cb) { encodeCompute(cb, comp.pso, bind); },
                                  warmup, iters, batchN);
          }
        }
        rows.push_back(std::move(row));
      }

      // Apple MPSMatrixMultiplication on the exact same buffers & oracle.
      if (withMps && !skipMps) {
        BenchRow row;
        row.key = key;
        row.backend = "apple-mps";
        row.kernel = kernelLabel;
        row.shape = shapeStr;
        row.dtype = dtypeStr;
        row.shaderFile = "MPSMatrixMultiplication";
        row.unit = MetricUnit::TFlops;
        row.flops = flops;
        row.bytes = bytes;

        MPSMatrixDescriptor *dA = [MPSMatrixDescriptor matrixDescriptorWithRows:M
                                                                        columns:K
                                                                       rowBytes:K * dtypeBytes(inDt)
                                                                       dataType:toMpsDataType(inDt)];
        MPSMatrixDescriptor *dB = [MPSMatrixDescriptor matrixDescriptorWithRows:K
                                                                        columns:N
                                                                       rowBytes:N * dtypeBytes(inDt)
                                                                       dataType:toMpsDataType(inDt)];
        MPSMatrixDescriptor *dC = [MPSMatrixDescriptor matrixDescriptorWithRows:M
                                                                        columns:N
                                                                       rowBytes:N * dtypeBytes(outDt)
                                                                       dataType:toMpsDataType(outDt)];
        MPSMatrix *mA = [[MPSMatrix alloc] initWithBuffer:bA descriptor:dA];
        MPSMatrix *mB = [[MPSMatrix alloc] initWithBuffer:bB descriptor:dB];
        MPSMatrix *mC = [[MPSMatrix alloc] initWithBuffer:bC descriptor:dC];
        MPSMatrixMultiplication *mm =
            [[MPSMatrixMultiplication alloc] initWithDevice:dev
                                              transposeLeft:NO
                                             transposeRight:NO
                                                 resultRows:M
                                              resultColumns:N
                                            interiorColumns:K
                                                      alpha:1.0
                                                       beta:0.0];
        std::memset([bC contents], 0, nC * dtypeBytes(outDt));
        {
          id<MTLCommandBuffer> cb = [queue commandBufferWithUnretainedReferences];
          [mm encodeToCommandBuffer:cb leftMatrix:mA rightMatrix:mB resultMatrix:mC];
          [cb commit];
          [cb waitUntilCompleted];
        }
        row.maxErr = checkOracle();
        if (row.maxErr > tol || !std::isfinite(row.maxErr)) {
          row.ok = false;
          row.statusMsg = "MPS oracle mismatch: maxErr=" + std::to_string(row.maxErr);
        } else {
          row.tm = measureMetal(
              queue,
              [&](id<MTLCommandBuffer> cb) { [mm encodeToCommandBuffer:cb leftMatrix:mA rightMatrix:mB resultMatrix:mC]; },
              warmup, iters, batchN);
        }
        rows.push_back(std::move(row));
      }
    };

    // Primary GEMM F16 (64x128 4x4 WMMA + CuTe Swizzle<3,4,3> + ping-pong + uint4) + Apple MPS
    runGemmCase("gemm_f16_1024", "GEMM F16", "gemm_f16_m6.metal", "gemm_f16_m6",
                "idris-llvm", MetalLang::Msl32, 1024, 1024, 1024, 64, 128, 256, DType::F16, DType::F16, true);
    runGemmCase("gemm_f16_2048", "GEMM F16", "gemm_f16_m6.metal", "gemm_f16_m6",
                "idris-llvm", MetalLang::Msl32, 2048, 2048, 2048, 64, 128, 256, DType::F16, DType::F16, true);
    runGemmCase("gemm_f16_4096", "GEMM F16", "gemm_f16_m6.metal", "gemm_f16_m6",
                "idris-llvm", MetalLang::Msl32, 4096, 4096, 4096, 64, 128, 256, DType::F16, DType::F16, true);

    // Metal 4.0 cooperative tensor (`mpp::tensor_ops::matmul2d`) live on F16 1024 / 2048 / 4096
    runGemmCase("gemm_f16_1024", "GEMM F16 (Metal4 Coop)", "gemm_f16_m4.metal", "gemm_f16_m4",
                "idris-llvm-m4", MetalLang::Msl40, 1024, 1024, 1024, 64, 128, 256, DType::F16, DType::F16, false);
    runGemmCase("gemm_f16_2048", "GEMM F16 (Metal4 Coop)", "gemm_f16_m4.metal", "gemm_f16_m4",
                "idris-llvm-m4", MetalLang::Msl40, 2048, 2048, 2048, 64, 128, 256, DType::F16, DType::F16, false);
    runGemmCase("gemm_f16_4096", "GEMM F16 (Metal4 Coop)", "gemm_f16_m4.metal", "gemm_f16_m4",
                "idris-llvm-m4", MetalLang::Msl40, 4096, 4096, 4096, 64, 128, 256, DType::F16, DType::F16, false);

    // GEMM F16 -> F32 (FP32 accumulators) + Metal 4 Coop + Apple MPS
    runGemmCase("gemm_f16_f32_1024", "GEMM F16->F32", "gemm_f16_f32_m6.metal", "gemm_f16_f32_m6",
                "idris-llvm", MetalLang::Msl32, 1024, 1024, 1024, 64, 128, 256, DType::F16, DType::F32, true);
    runGemmCase("gemm_f16_f32_2048", "GEMM F16->F32", "gemm_f16_f32_m6.metal", "gemm_f16_f32_m6",
                "idris-llvm", MetalLang::Msl32, 2048, 2048, 2048, 64, 128, 256, DType::F16, DType::F32, true);
    runGemmCase("gemm_f16_f32_4096", "GEMM F16->F32", "gemm_f16_f32_m6.metal", "gemm_f16_f32_m6",
                "idris-llvm", MetalLang::Msl32, 4096, 4096, 4096, 64, 128, 256, DType::F16, DType::F32, true);
    runGemmCase("gemm_f16_f32_1024", "GEMM F16->F32 (Metal4 Coop)", "gemm_f16_f32_m4.metal", "gemm_f16_f32_m4",
                "idris-llvm-m4", MetalLang::Msl40, 1024, 1024, 1024, 64, 128, 256, DType::F16, DType::F32, false);
    runGemmCase("gemm_f16_f32_2048", "GEMM F16->F32 (Metal4 Coop)", "gemm_f16_f32_m4.metal", "gemm_f16_f32_m4",
                "idris-llvm-m4", MetalLang::Msl40, 2048, 2048, 2048, 64, 128, 256, DType::F16, DType::F32, false);
    runGemmCase("gemm_f16_f32_4096", "GEMM F16->F32 (Metal4 Coop)", "gemm_f16_f32_m4.metal", "gemm_f16_f32_m4",
                "idris-llvm-m4", MetalLang::Msl40, 4096, 4096, 4096, 64, 128, 256, DType::F16, DType::F32, false);

    // GEMM F32 -> F32 (MSL 3.2 M6 + Metal 4 Coop + Apple MPS)
    runGemmCase("gemm_f32_1024", "GEMM F32", "gemm_f32_m6.metal", "gemm_f32_m6",
                "idris-llvm", MetalLang::Msl32, 1024, 1024, 1024, 64, 64, 128, DType::F32, DType::F32, true);
    runGemmCase("gemm_f32_2048", "GEMM F32", "gemm_f32_m6.metal", "gemm_f32_m6",
                "idris-llvm", MetalLang::Msl32, 2048, 2048, 2048, 64, 64, 128, DType::F32, DType::F32, true);
    runGemmCase("gemm_f32_1024", "GEMM F32 (Metal4 Coop)", "gemm_f32_m4.metal", "gemm_f32_m4",
                "idris-llvm-m4", MetalLang::Msl40, 1024, 1024, 1024, 64, 64, 128, DType::F32, DType::F32, false);
    runGemmCase("gemm_f32_2048", "GEMM F32 (Metal4 Coop)", "gemm_f32_m4.metal", "gemm_f32_m4",
                "idris-llvm-m4", MetalLang::Msl40, 2048, 2048, 2048, 64, 64, 128, DType::F32, DType::F32, false);

    // Fused GEMM + Bias + ReLU F32 1024x1024x1024
    {
      constexpr uint32_t M = 1024, N = 1024, K = 1024;
      const size_t nA = size_t(M) * K, nB = size_t(K) * N, nC = size_t(M) * N;
      id<MTLBuffer> bA = [dev newBufferWithLength:nA * 4u options:bufOpts];
      id<MTLBuffer> bB = [dev newBufferWithLength:nB * 4u options:bufOpts];
      id<MTLBuffer> bC = [dev newBufferWithLength:nC * 4u options:bufOpts];
      id<MTLBuffer> bBi = [dev newBufferWithLength:N * 4u options:bufOpts];
      auto aVal = [](uint32_t r, uint32_t c) { return static_cast<float>(int((r * 13u + c * 7u) % 17u) - 8) * 0.05f; };
      auto bVal = [](uint32_t r, uint32_t c) { return static_cast<float>(int((r * 5u + c * 11u) % 17u) - 8) * 0.05f; };
      auto biVal = [](uint32_t c) { return static_cast<float>(int((c * 3u) % 11u) - 5) * 0.1f; };
      auto *pA = static_cast<float *>([bA contents]);
      auto *pB = static_cast<float *>([bB contents]);
      auto *pBi = static_cast<float *>([bBi contents]);
      for (uint32_t r = 0; r < M; ++r) for (uint32_t c = 0; c < K; ++c) pA[size_t(r) * K + c] = aVal(r, c);
      for (uint32_t r = 0; r < K; ++r) for (uint32_t c = 0; c < N; ++c) pB[size_t(r) * N + c] = bVal(r, c);
      for (uint32_t c = 0; c < N; ++c) pBi[c] = biVal(c);

      // Fused GEMM + Bias + ReLU F32 1024x1024x1024 (MSL 3.2 M6 + Metal 4 CoopTensor register postfix fusion!)
      auto runBiasRelu = [&](const std::string &backendTag, const std::string &label,
                             const std::string &shaderFile, const std::string &fnName, MetalLang lang) {
        BenchRow row;
        row.key = "gemm_bias_relu_f32_1024";
        row.backend = backendTag;
        row.kernel = label;
        row.shape = "1024x1024x1024";
        row.dtype = "F32";
        row.shaderFile = shaderFile;
        row.unit = MetricUnit::TFlops;
        row.flops = 2.0 * M * N * K + 2.0 * M * N;
        row.bytes = (double(nA + nB + nC) + N) * 4.0;

        auto comp = compileMslFile(dev, shaderDir / shaderFile, fnName, lang);
        if (!comp.pso) {
          row.ok = false;
          row.statusMsg = comp.error;
        } else {
          DispatchBind bind;
          bind.bufs = {bA, bB, bC, bBi};
          bind.scalars = {scArg<int64_t>(4, M), scArg<int64_t>(5, N), scArg<int64_t>(6, K)};
          bind.tgCount = MTLSizeMake((N + 63u) / 64u, (M + 63u) / 64u, 1);
          bind.tgSize = MTLSizeMake(128, 1, 1);
          std::memset([bC contents], 0, nC * 4u);
          {
            id<MTLCommandBuffer> cb = [queue commandBufferWithUnretainedReferences];
            encodeCompute(cb, comp.pso, bind);
            [cb commit];
            [cb waitUntilCompleted];
          }
          const float *pC = static_cast<const float *>([bC contents]);
          double mErr = 0.0;
          for (uint32_t i = 0; i < 8u; ++i) {
            for (uint32_t j = 0; j < 8u; ++j) {
              const uint32_t r = (i * (M - 1u)) / 7u, c = (j * (N - 1u)) / 7u;
              double acc = 0.0;
              for (uint32_t k = 0; k < K; ++k) acc += double(aVal(r, k)) * double(bVal(k, c));
              const double ref = std::max(acc + double(biVal(c)), 0.0);
              mErr = std::max(mErr, std::fabs(double(pC[size_t(r) * N + c]) - ref));
            }
          }
          row.maxErr = mErr;
          if (mErr > 1e-3) {
            row.ok = false;
            row.statusMsg = "FP64 oracle mismatch: maxErr=" + std::to_string(mErr);
          } else {
            row.tm = measureMetal(queue, [&](id<MTLCommandBuffer> cb) { encodeCompute(cb, comp.pso, bind); },
                                  warmup, iters, batchN);
          }
        }
        rows.push_back(std::move(row));
      };
      runBiasRelu("idris-llvm", "Fused GEMM+Bias+ReLU", "gemm_bias_relu_f32_m6.metal", "gemm_bias_relu_f32_m6", MetalLang::Msl32);
      runBiasRelu("idris-llvm-m4", "Fused GEMM+Bias+ReLU (M4 Coop)", "gemm_bias_relu_f32_m4.metal", "gemm_bias_relu_f32_m4", MetalLang::Msl40);
    }

    // -----------------------------------------------------------------------
    // 2. GEMV F16 & F32 (Batch=1 LLM Decode: 4096x4096, 4096x14336) + MPS
    // -----------------------------------------------------------------------
    auto runGemvCase = [&](const std::string &key, const std::string &shaderFile, const std::string &fnName,
                           uint32_t M, uint32_t K, DType dt) {
      const size_t nW = size_t(M) * K;
      const size_t eb = dtypeBytes(dt);
      const std::string shapeStr = std::to_string(M) + "x" + std::to_string(K);
      const std::string dtypeStr = (dt == DType::F16) ? "F16" : "F32";
      const double flops = 2.0 * double(M) * double(K);
      const double bytes = double(nW + K + M) * double(eb);

      id<MTLBuffer> bW = [dev newBufferWithLength:nW * eb options:bufOpts];
      id<MTLBuffer> bX = [dev newBufferWithLength:size_t(K) * eb options:bufOpts];
      id<MTLBuffer> bY = [dev newBufferWithLength:size_t(M) * eb options:bufOpts];

      auto wVal = [](uint32_t r, uint32_t c) { return static_cast<float>(int((r * 7u + c * 11u) % 17u) - 8) * 0.03125f; };
      auto xVal = [](uint32_t c) { return static_cast<float>(int((c * 5u) % 13u) - 6) * 0.0625f; };
      if (dt == DType::F16) {
        auto *pW = static_cast<uint16_t *>([bW contents]);
        auto *pX = static_cast<uint16_t *>([bX contents]);
        for (uint32_t r = 0; r < M; ++r)
          for (uint32_t c = 0; c < K; ++c) pW[size_t(r) * K + c] = f32ToF16(wVal(r, c));
        for (uint32_t c = 0; c < K; ++c) pX[c] = f32ToF16(xVal(c));
      } else {
        auto *pW = static_cast<float *>([bW contents]);
        auto *pX = static_cast<float *>([bX contents]);
        for (uint32_t r = 0; r < M; ++r)
          for (uint32_t c = 0; c < K; ++c) pW[size_t(r) * K + c] = wVal(r, c);
        for (uint32_t c = 0; c < K; ++c) pX[c] = xVal(c);
      }

      // FP64 CPU oracle on 128 strided rows covering 0..M-1.
      std::vector<std::pair<uint32_t, double>> oracle;
      oracle.reserve(128);
      for (uint32_t i = 0; i < 128u; ++i) {
        const uint32_t r = (i * (M - 1u)) / 127u;
        double acc = 0.0;
        for (uint32_t c = 0; c < K; ++c) {
          const double wv = (dt == DType::F16) ? double(f16ToF32(f32ToF16(wVal(r, c)))) : double(wVal(r, c));
          const double xv = (dt == DType::F16) ? double(f16ToF32(f32ToF16(xVal(c)))) : double(xVal(c));
          acc += wv * xv;
        }
        oracle.emplace_back(r, acc);
      }

      auto checkOracle = [&]() -> double {
        double mErr = 0.0;
        for (const auto &[r, ref] : oracle) {
          const double got = (dt == DType::F16)
                                 ? double(f16ToF32(static_cast<const uint16_t *>([bY contents])[r]))
                                 : double(static_cast<const float *>([bY contents])[r]);
          mErr = std::max(mErr, std::fabs(got - ref));
        }
        return mErr;
      };
      const double tol = (dt == DType::F16) ? 2e-2 : 1e-3;

      // Pure-Idris GEMV kernel (1 simdgroup / row, blockX = 256 -> 8 rows / TG).
      {
        BenchRow row;
        row.key = key;
        row.backend = "idris-llvm";
        row.kernel = "GEMV (batch=1 decode)";
        row.shape = shapeStr;
        row.dtype = dtypeStr;
        row.shaderFile = shaderFile;
        row.unit = MetricUnit::GbPerSec;
        row.flops = flops;
        row.bytes = bytes;

        auto comp = compileMslFile(dev, shaderDir / shaderFile, fnName, MetalLang::Msl32);
        if (!comp.pso) {
          row.ok = false;
          row.statusMsg = comp.error;
        } else {
          constexpr uint32_t tgX = 256u;
          constexpr uint32_t rowsPerTg = tgX / 32u;
          DispatchBind bind;
          bind.bufs = {bW, bX, bY};
          bind.scalars = {scArg<int64_t>(3, M), scArg<int64_t>(4, K)};
          bind.tgCount = MTLSizeMake((M + rowsPerTg - 1u) / rowsPerTg, 1, 1);
          bind.tgSize = MTLSizeMake(tgX, 1, 1);
          std::memset([bY contents], 0, size_t(M) * eb);
          {
            id<MTLCommandBuffer> cb = [queue commandBufferWithUnretainedReferences];
            encodeCompute(cb, comp.pso, bind);
            [cb commit];
            [cb waitUntilCompleted];
          }
          row.maxErr = checkOracle();
          if (row.maxErr > tol || !std::isfinite(row.maxErr)) {
            row.ok = false;
            row.statusMsg = "FP64 oracle mismatch: maxErr=" + std::to_string(row.maxErr);
          } else {
            row.tm = measureMetal(queue, [&](id<MTLCommandBuffer> cb) { encodeCompute(cb, comp.pso, bind); },
                                  warmup, iters, batchN);
          }
        }
        rows.push_back(std::move(row));
      }

      // Apple MPSMatrixVectorMultiplication
      if (!skipMps) {
        BenchRow row;
        row.key = key;
        row.backend = "apple-mps";
        row.kernel = "GEMV (batch=1 decode)";
        row.shape = shapeStr;
        row.dtype = dtypeStr;
        row.shaderFile = "MPSMatrixVectorMultiplication";
        row.unit = MetricUnit::GbPerSec;
        row.flops = flops;
        row.bytes = bytes;

        MPSMatrixDescriptor *dW = [MPSMatrixDescriptor matrixDescriptorWithRows:M
                                                                        columns:K
                                                                       rowBytes:K * eb
                                                                       dataType:toMpsDataType(dt)];
        MPSVectorDescriptor *dX = [MPSVectorDescriptor vectorDescriptorWithLength:K dataType:toMpsDataType(dt)];
        MPSVectorDescriptor *dY = [MPSVectorDescriptor vectorDescriptorWithLength:M dataType:toMpsDataType(dt)];
        MPSMatrix *mW = [[MPSMatrix alloc] initWithBuffer:bW descriptor:dW];
        MPSVector *vX = [[MPSVector alloc] initWithBuffer:bX descriptor:dX];
        MPSVector *vY = [[MPSVector alloc] initWithBuffer:bY descriptor:dY];
        MPSMatrixVectorMultiplication *mv =
            [[MPSMatrixVectorMultiplication alloc] initWithDevice:dev
                                                        transpose:NO
                                                             rows:M
                                                          columns:K
                                                            alpha:1.0
                                                             beta:0.0];
        std::memset([bY contents], 0, size_t(M) * eb);
        {
          id<MTLCommandBuffer> cb = [queue commandBufferWithUnretainedReferences];
          [mv encodeToCommandBuffer:cb inputMatrix:mW inputVector:vX resultVector:vY];
          [cb commit];
          [cb waitUntilCompleted];
        }
        row.maxErr = checkOracle();
        if (row.maxErr > tol || !std::isfinite(row.maxErr)) {
          row.ok = false;
          row.statusMsg = "MPS oracle mismatch: maxErr=" + std::to_string(row.maxErr);
        } else {
          row.tm = measureMetal(
              queue,
              [&](id<MTLCommandBuffer> cb) { [mv encodeToCommandBuffer:cb inputMatrix:mW inputVector:vX resultVector:vY]; },
              warmup, iters, batchN);
        }
        rows.push_back(std::move(row));
      }
    };

    runGemvCase("gemv_f16_4096x4096", "gemv_f16.metal", "gemv_f16", 4096, 4096, DType::F16);
    runGemvCase("gemv_f16_4096x14336", "gemv_f16.metal", "gemv_f16", 4096, 14336, DType::F16);
    runGemvCase("gemv_f32_4096x4096", "gemv_f32.metal", "gemv_f32", 4096, 4096, DType::F32);
    runGemvCase("gemv_f32_4096x14336", "gemv_f32.metal", "gemv_f32", 4096, 14336, DType::F32);

    // -----------------------------------------------------------------------
    // 3. Fused 1-Pass Online Softmax F32 ([128, 4096] and [32, 8192]) + MPS
    // -----------------------------------------------------------------------
    auto runSoftmaxCase = [&](const std::string &key, uint32_t R, uint32_t C) {
      const size_t elems = size_t(R) * C;
      const std::string shapeStr = "[" + std::to_string(R) + ", " + std::to_string(C) + "]";
      const double flops = 5.0 * double(elems);
      const double bytes = 2.0 * double(elems) * 4.0;

      id<MTLBuffer> bIn = [dev newBufferWithLength:elems * 4u options:bufOpts];
      id<MTLBuffer> bOut = [dev newBufferWithLength:elems * 4u options:bufOpts];
      auto *pIn = static_cast<float *>([bIn contents]);
      // +500.0 offset proves numerical stability (naive exp(x) overflows FP32!).
      for (uint32_t r = 0; r < R; ++r) {
        for (uint32_t c = 0; c < C; ++c) {
          pIn[size_t(r) * C + c] = 500.0f + static_cast<float>(int((r * 7u + c * 13u) % 23u) - 11) * 0.25f;
        }
      }
      std::vector<double> ref(elems);
      for (uint32_t r = 0; r < R; ++r) {
        double mx = -1e30, sm = 0.0;
        for (uint32_t c = 0; c < C; ++c) mx = std::max(mx, double(pIn[size_t(r) * C + c]));
        for (uint32_t c = 0; c < C; ++c) sm += (ref[size_t(r) * C + c] = std::exp(double(pIn[size_t(r) * C + c]) - mx));
        for (uint32_t c = 0; c < C; ++c) ref[size_t(r) * C + c] /= sm;
      }

      auto checkAll = [&]() -> double {
        const float *pOut = static_cast<const float *>([bOut contents]);
        double mErr = 0.0;
        for (size_t i = 0; i < elems; ++i) mErr = std::max(mErr, std::fabs(double(pOut[i]) - ref[i]));
        return mErr;
      };

      // Pure-Idris 1-pass vec4 online softmax (tgSize=256 => 256*32=8192 register-cached!)
      {
        BenchRow row;
        row.key = key;
        row.backend = "idris-llvm";
        row.kernel = "Fused Softmax (1-pass)";
        row.shape = shapeStr;
        row.dtype = "F32";
        row.shaderFile = "softmax_f32.metal";
        row.unit = MetricUnit::GbPerSec;
        row.flops = flops;
        row.bytes = bytes;

        auto comp = compileMslFile(dev, shaderDir / "softmax_f32.metal", "softmax_f32", MetalLang::Msl32);
        if (!comp.pso) {
          row.ok = false;
          row.statusMsg = comp.error;
        } else {
          DispatchBind bind;
          bind.bufs = {bIn, bOut};
          bind.scalars = {scArg<int64_t>(2, R), scArg<int64_t>(3, C)};
          bind.tgCount = MTLSizeMake(R, 1, 1);
          bind.tgSize = MTLSizeMake(256, 1, 1);
          std::memset([bOut contents], 0, elems * 4u);
          {
            id<MTLCommandBuffer> cb = [queue commandBufferWithUnretainedReferences];
            encodeCompute(cb, comp.pso, bind);
            [cb commit];
            [cb waitUntilCompleted];
          }
          row.maxErr = checkAll();
          if (row.maxErr > 1e-4 || !std::isfinite(row.maxErr)) {
            row.ok = false;
            row.statusMsg = "FP64 oracle mismatch: maxErr=" + std::to_string(row.maxErr);
          } else {
            row.tm = measureMetal(queue, [&](id<MTLCommandBuffer> cb) { encodeCompute(cb, comp.pso, bind); },
                                  warmup, iters, batchN);
          }
        }
        rows.push_back(std::move(row));
      }

      // Apple MPSMatrixSoftMax
      if (!skipMps) {
        BenchRow row;
        row.key = key;
        row.backend = "apple-mps";
        row.kernel = "Fused Softmax (1-pass)";
        row.shape = shapeStr;
        row.dtype = "F32";
        row.shaderFile = "MPSMatrixSoftMax";
        row.unit = MetricUnit::GbPerSec;
        row.flops = flops;
        row.bytes = bytes;

        MPSMatrixDescriptor *desc = [MPSMatrixDescriptor matrixDescriptorWithRows:R
                                                                          columns:C
                                                                         rowBytes:C * 4u
                                                                         dataType:MPSDataTypeFloat32];
        MPSMatrix *mIn = [[MPSMatrix alloc] initWithBuffer:bIn descriptor:desc];
        MPSMatrix *mOut = [[MPSMatrix alloc] initWithBuffer:bOut descriptor:desc];
        MPSMatrixSoftMax *sm = [[MPSMatrixSoftMax alloc] initWithDevice:dev];
        std::memset([bOut contents], 0, elems * 4u);
        {
          id<MTLCommandBuffer> cb = [queue commandBufferWithUnretainedReferences];
          [sm encodeToCommandBuffer:cb inputMatrix:mIn resultMatrix:mOut];
          [cb commit];
          [cb waitUntilCompleted];
        }
        row.maxErr = checkAll();
        if (row.maxErr > 1e-4 || !std::isfinite(row.maxErr)) {
          row.ok = false;
          row.statusMsg = "MPS oracle mismatch: maxErr=" + std::to_string(row.maxErr);
        } else {
          row.tm = measureMetal(
              queue,
              [&](id<MTLCommandBuffer> cb) { [sm encodeToCommandBuffer:cb inputMatrix:mIn resultMatrix:mOut]; },
              warmup, iters, batchN);
        }
        rows.push_back(std::move(row));
      }
    };

    runSoftmaxCase("softmax_f32_128x4096", 128, 4096);
    runSoftmaxCase("softmax_f32_32x8192", 32, 8192);

    // -----------------------------------------------------------------------
    // 4. Fused 1-Pass LayerNorm F32 ([128, 4096], both no-affine and affine)
    // -----------------------------------------------------------------------
    auto runLayerNormCase = [&](const std::string &key, const std::string &label,
                                const std::string &shaderFile, const std::string &fnName,
                                uint32_t R, uint32_t C, bool withAffine) {
      const size_t elems = size_t(R) * C;
      const float eps = 1e-5f;
      id<MTLBuffer> bIn = [dev newBufferWithLength:elems * 4u options:bufOpts];
      id<MTLBuffer> bOut = [dev newBufferWithLength:elems * 4u options:bufOpts];
      id<MTLBuffer> bG = withAffine ? [dev newBufferWithLength:C * 4u options:bufOpts] : nil;
      id<MTLBuffer> bB = withAffine ? [dev newBufferWithLength:C * 4u options:bufOpts] : nil;

      auto *pIn = static_cast<float *>([bIn contents]);
      // +1000.0 offset stresses variance cancellation stability!
      for (uint32_t r = 0; r < R; ++r) {
        for (uint32_t c = 0; c < C; ++c) {
          pIn[size_t(r) * C + c] = 1000.0f + static_cast<float>(int((r * 5u + c * 11u) % 19u) - 9) * 0.25f;
        }
      }
      std::vector<float> gamma(C, 1.0f), beta(C, 0.0f);
      if (withAffine) {
        auto *pG = static_cast<float *>([bG contents]);
        auto *pB = static_cast<float *>([bB contents]);
        for (uint32_t c = 0; c < C; ++c) {
          gamma[c] = 0.75f + static_cast<float>(c % 7u) * 0.1f;
          beta[c] = static_cast<float>(int(c % 5u) - 2) * 0.05f;
          pG[c] = gamma[c];
          pB[c] = beta[c];
        }
      }

      std::vector<double> ref(elems);
      for (uint32_t r = 0; r < R; ++r) {
        double mu = 0.0, var = 0.0;
        for (uint32_t c = 0; c < C; ++c) mu += double(pIn[size_t(r) * C + c]);
        mu /= double(C);
        for (uint32_t c = 0; c < C; ++c) {
          const double d = double(pIn[size_t(r) * C + c]) - mu;
          var += d * d;
        }
        const double inv = 1.0 / std::sqrt(var / double(C) + double(eps));
        for (uint32_t c = 0; c < C; ++c) {
          double y = (double(pIn[size_t(r) * C + c]) - mu) * inv;
          if (withAffine) y = y * double(gamma[c]) + double(beta[c]);
          ref[size_t(r) * C + c] = y;
        }
      }

      BenchRow row;
      row.key = key;
      row.backend = "idris-llvm";
      row.kernel = label;
      row.shape = "[" + std::to_string(R) + ", " + std::to_string(C) + "]";
      row.dtype = "F32";
      row.shaderFile = shaderFile;
      row.unit = MetricUnit::GbPerSec;
      row.flops = (withAffine ? 9.0 : 7.0) * double(elems);
      row.bytes = (2.0 * double(elems) + (withAffine ? 2.0 * double(C) : 0.0)) * 4.0;

      auto comp = compileMslFile(dev, shaderDir / shaderFile, fnName, MetalLang::Msl32);
      if (!comp.pso) {
        row.ok = false;
        row.statusMsg = comp.error;
      } else {
        DispatchBind bind;
        if (withAffine) {
          bind.bufs = {bIn, bG, bB, bOut};
          bind.scalars = {scArg<float>(4, eps), scArg<int64_t>(5, R), scArg<int64_t>(6, C)};
        } else {
          bind.bufs = {bIn, bOut};
          bind.scalars = {scArg<float>(2, eps), scArg<int64_t>(3, R), scArg<int64_t>(4, C)};
        }
        bind.tgCount = MTLSizeMake(R, 1, 1);
        bind.tgSize = MTLSizeMake(256, 1, 1);
        std::memset([bOut contents], 0, elems * 4u);
        {
          id<MTLCommandBuffer> cb = [queue commandBufferWithUnretainedReferences];
          encodeCompute(cb, comp.pso, bind);
          [cb commit];
          [cb waitUntilCompleted];
        }
        const float *pOut = static_cast<const float *>([bOut contents]);
        double mErr = 0.0;
        for (size_t i = 0; i < elems; ++i) mErr = std::max(mErr, std::fabs(double(pOut[i]) - ref[i]));
        row.maxErr = mErr;
        if (mErr > 1e-3 || !std::isfinite(mErr)) {
          row.ok = false;
          row.statusMsg = "FP64 oracle mismatch: maxErr=" + std::to_string(mErr);
        } else {
          row.tm = measureMetal(queue, [&](id<MTLCommandBuffer> cb) { encodeCompute(cb, comp.pso, bind); },
                                warmup, iters, batchN);
        }
      }
      rows.push_back(std::move(row));
    };

    runLayerNormCase("layernorm_f32_128x4096", "Fused LayerNorm (1-pass)", "layernorm_f32.metal", "layernorm_f32",
                     128, 4096, false);
    runLayerNormCase("layernorm_affine_f32_128x4096", "Fused LayerNorm+Affine", "layernorm_affine_f32.metal",
                     "layernorm_affine_f32", 128, 4096, true);

    // -----------------------------------------------------------------------
    // 5. Fused 1-Pass FlashAttention / SDPA Tile F16 & F32 ((1, 8, 512, 64))
    // -----------------------------------------------------------------------
    auto runSdpaCase = [&](const std::string &key, const std::string &backendTag, const std::string &label,
                           const std::string &shaderFile, const std::string &fnName,
                           uint32_t H, uint32_t S, uint32_t D, uint32_t br, DType dt) {
      const size_t elems = size_t(H) * S * D;
      const size_t eb = dtypeBytes(dt);
      const float scale = 1.0f / std::sqrt(float(D));
      id<MTLBuffer> bQ = [dev newBufferWithLength:elems * eb options:bufOpts];
      id<MTLBuffer> bK = [dev newBufferWithLength:elems * eb options:bufOpts];
      id<MTLBuffer> bV = [dev newBufferWithLength:elems * eb options:bufOpts];
      id<MTLBuffer> bO = [dev newBufferWithLength:elems * eb options:bufOpts];

      auto qv = [](uint32_t h, uint32_t s, uint32_t d) { return static_cast<float>(int((h * 11u + s * 5u + d * 3u) % 13u) - 6) * 0.1f; };
      auto kv = [](uint32_t h, uint32_t s, uint32_t d) { return static_cast<float>(int((h * 7u + s * 3u + d * 11u) % 11u) - 5) * 0.1f; };
      auto vv = [](uint32_t h, uint32_t s, uint32_t d) { return static_cast<float>(int((h * 3u + s * 7u + d * 5u) % 11u) - 5) * 0.15f; };
      for (uint32_t h = 0; h < H; ++h) {
        for (uint32_t s = 0; s < S; ++s) {
          for (uint32_t d = 0; d < D; ++d) {
            const size_t i = (size_t(h) * S + s) * D + d;
            if (dt == DType::F16) {
              static_cast<uint16_t *>([bQ contents])[i] = f32ToF16(qv(h, s, d));
              static_cast<uint16_t *>([bK contents])[i] = f32ToF16(kv(h, s, d));
              static_cast<uint16_t *>([bV contents])[i] = f32ToF16(vv(h, s, d));
            } else {
              static_cast<float *>([bQ contents])[i] = qv(h, s, d);
              static_cast<float *>([bK contents])[i] = kv(h, s, d);
              static_cast<float *>([bV contents])[i] = vv(h, s, d);
            }
          }
        }
      }

      // FP64 CPU reference on heads 0 & H-1, 16 strided query rows x all D dims (2048 checked values).
      std::vector<std::tuple<uint32_t, uint32_t, uint32_t, double>> oracle;
      for (uint32_t h : {0u, H - 1u}) {
        for (uint32_t qi = 0; qi < S; qi += 32u) {
          std::vector<double> sc(S);
          double mx = -1e30, sm = 0.0;
          for (uint32_t kj = 0; kj < S; ++kj) {
            double dot = 0.0;
            for (uint32_t d = 0; d < D; ++d) {
              const double qa = (dt == DType::F16) ? double(f16ToF32(f32ToF16(qv(h, qi, d)))) : double(qv(h, qi, d));
              const double ka = (dt == DType::F16) ? double(f16ToF32(f32ToF16(kv(h, kj, d)))) : double(kv(h, kj, d));
              dot += qa * ka;
            }
            sc[kj] = dot * double(scale);
            mx = std::max(mx, sc[kj]);
          }
          for (uint32_t kj = 0; kj < S; ++kj) sm += (sc[kj] = std::exp(sc[kj] - mx));
          for (uint32_t d = 0; d < D; ++d) {
            double acc = 0.0;
            for (uint32_t kj = 0; kj < S; ++kj) {
              const double va = (dt == DType::F16) ? double(f16ToF32(f32ToF16(vv(h, kj, d)))) : double(vv(h, kj, d));
              acc += (sc[kj] / sm) * va;
            }
            oracle.emplace_back(h, qi, d, acc);
          }
        }
      }

      BenchRow row;
      row.key = key;
      row.backend = backendTag;
      row.kernel = label;
      row.shape = "(1," + std::to_string(H) + "," + std::to_string(S) + "," + std::to_string(D) + ")";
      row.dtype = (dt == DType::F16) ? "F16" : "F32";
      row.shaderFile = shaderFile;
      row.unit = MetricUnit::TFlops;
      row.flops = 4.0 * double(H) * double(S) * double(S) * double(D) + 6.0 * double(H) * double(S) * double(S);
      row.bytes = 4.0 * double(elems) * double(eb);

      auto comp = compileMslFile(dev, shaderDir / shaderFile, fnName, MetalLang::Msl32);
      if (!comp.pso) {
        row.ok = false;
        row.statusMsg = comp.error;
      } else {
        DispatchBind bind;
        bind.bufs = {bQ, bK, bV, bO};
        bind.scalars = {scArg<int64_t>(4, S), scArg<float>(5, scale)};
        bind.tgCount = MTLSizeMake((S + br - 1u) / br, H, 1);
        bind.tgSize = MTLSizeMake((br / 8u) * 32u, 1, 1);
        std::memset([bO contents], 0, elems * eb);
        {
          id<MTLCommandBuffer> cb = [queue commandBufferWithUnretainedReferences];
          encodeCompute(cb, comp.pso, bind);
          [cb commit];
          [cb waitUntilCompleted];
        }
        double mErr = 0.0;
        for (const auto &[h, qi, d, ref] : oracle) {
          const size_t idx = (size_t(h) * S + qi) * D + d;
          const double got = (dt == DType::F16)
                                 ? double(f16ToF32(static_cast<const uint16_t *>([bO contents])[idx]))
                                 : double(static_cast<const float *>([bO contents])[idx]);
          mErr = std::max(mErr, std::fabs(got - ref));
        }
        const double tol = (dt == DType::F16) ? 1e-2 : 1e-4;
        row.maxErr = mErr;
        if (mErr > tol || !std::isfinite(mErr)) {
          row.ok = false;
          row.statusMsg = "FP64 oracle mismatch: maxErr=" + std::to_string(mErr);
        } else {
          row.tm = measureMetal(queue, [&](id<MTLCommandBuffer> cb) { encodeCompute(cb, comp.pso, bind); },
                                warmup, iters, batchN);
        }
      }
      rows.push_back(std::move(row));
    };

    runSdpaCase("sdpa_f16_1_8_512_64", "idris-llvm", "Fused Attention Tile (BR=32)", "sdpa_f16_m2.metal", "sdpa_f16_m2",
                8, 512, 64, 32, DType::F16);
    runSdpaCase("sdpa_f16_1_8_512_64", "idris-llvm-m6", "Fused Attention Tile (BR=64)", "sdpa_f16_m6.metal", "sdpa_f16_m6",
                8, 512, 64, 64, DType::F16);
    runSdpaCase("sdpa_f32_1_8_512_64", "idris-llvm", "Fused Attention Tile (BR=32)", "sdpa_f32_m2.metal", "sdpa_f32_m2",
                8, 512, 64, 32, DType::F32);

    // -----------------------------------------------------------------------
    // 6. SAXPY F32 (N = 1,048,576)
    // -----------------------------------------------------------------------
    {
      constexpr uint32_t N = 1048576u;
      const float alpha = 0.0005f;
      id<MTLBuffer> bX = [dev newBufferWithLength:size_t(N) * 4u options:bufOpts];
      id<MTLBuffer> bY = [dev newBufferWithLength:size_t(N) * 4u options:bufOpts];
      auto *pX = static_cast<float *>([bX contents]);
      auto *pY = static_cast<float *>([bY contents]);
      std::vector<float> yInit(N);
      for (uint32_t i = 0; i < N; ++i) {
        pX[i] = static_cast<float>(int((i * 13u) % 29u) - 14) * 0.05f;
        yInit[i] = static_cast<float>(int((i * 7u) % 23u) - 11) * 0.05f;
        pY[i] = yInit[i];
      }

      BenchRow row;
      row.key = "saxpy_f32_1m";
      row.backend = "idris-llvm";
      row.kernel = "SAXPY (FMA)";
      row.shape = "N=1,048,576";
      row.dtype = "F32";
      row.shaderFile = "saxpy_f32.metal";
      row.unit = MetricUnit::GbPerSec;
      row.flops = 2.0 * double(N);
      row.bytes = 3.0 * double(N) * 4.0; // read X, read Y, write Y

      auto comp = compileMslFile(dev, shaderDir / "saxpy_f32.metal", "saxpy_f32", MetalLang::Msl32);
      if (!comp.pso) {
        row.ok = false;
        row.statusMsg = comp.error;
      } else {
        DispatchBind bind;
        bind.bufs = {bX, bY};
        bind.scalars = {scArg<float>(2, alpha), scArg<int64_t>(3, N)};
        bind.tgCount = MTLSizeMake((N + 255u) / 256u, 1, 1);
        bind.tgSize = MTLSizeMake(256, 1, 1);
        {
          id<MTLCommandBuffer> cb = [queue commandBufferWithUnretainedReferences];
          encodeCompute(cb, comp.pso, bind);
          [cb commit];
          [cb waitUntilCompleted];
        }
        double mErr = 0.0;
        for (uint32_t i = 0; i < N; ++i) {
          const double ref = double(alpha) * double(pX[i]) + double(yInit[i]);
          mErr = std::max(mErr, std::fabs(double(pY[i]) - ref));
        }
        row.maxErr = mErr;
        if (mErr > 1e-6 || !std::isfinite(mErr)) {
          row.ok = false;
          row.statusMsg = "FP64 oracle mismatch: maxErr=" + std::to_string(mErr);
        } else {
          // Reset Y before timed runs; small alpha keeps Y finite across all warmup/timed/batched dispatches.
          std::memcpy(pY, yInit.data(), size_t(N) * 4u);
          row.tm = measureMetal(queue, [&](id<MTLCommandBuffer> cb) { encodeCompute(cb, comp.pso, bind); },
                                warmup, iters, batchN);
        }
      }
      rows.push_back(std::move(row));
    }

    if (jsonOnly) {
      std::cout << "{\n  \"device\": \"" << jsonEscape(devName) << "\",\n  \"rows\": [\n";
      for (size_t i = 0; i < rows.size(); ++i) printRowJson(rows[i], i + 1u < rows.size());
      std::cout << "  ]\n}\n";
      return 0;
    }

    std::cout << "=== Pure-Idris UOp.Emit.Metal vs Apple MPS Live GPU Benchmark (" << devName << ") ===\n";
    std::cout << "Warmup=" << warmup << ", Timed Iters=" << iters << ", Default Batched=" << batchN << "\n\n";
    std::cout << std::left << std::setw(26) << "Key" << std::setw(15) << "Backend"
              << std::setw(16) << "Shape" << std::setw(9) << "DType"
              << std::right << std::setw(11) << "GPU p50us" << std::setw(11) << "Batch us"
              << std::setw(11) << "Wall p50us" << std::setw(12) << "Rate(GPU)"
              << std::setw(12) << "Rate(Bat)" << std::setw(11) << "maxErr\n";
    for (const auto &r : rows) {
      std::cout << std::left << std::setw(26) << r.key << std::setw(15) << r.backend
                << std::setw(16) << r.shape << std::setw(9) << r.dtype << std::right;
      if (!r.ok) {
        std::cout << "  FAIL: " << r.statusMsg << "\n";
        continue;
      }
      const double rateG = (r.unit == MetricUnit::TFlops) ? r.gpuTflops() : r.gpuGbS();
      const double rateB = (r.unit == MetricUnit::TFlops) ? r.batchedTflops() : r.batchedGbS();
      const char *u = (r.unit == MetricUnit::TFlops) ? "T" : "G";
      std::cout << std::fixed << std::setprecision(1)
                << std::setw(11) << r.tm.gpuP50Us
                << std::setw(11) << r.tm.batchedGpuUs
                << std::setw(11) << r.tm.wallP50Us
                << std::setprecision(2) << std::setw(10) << rateG << " " << u
                << std::setw(10) << rateB << " " << u
                << std::scientific << std::setprecision(2) << std::setw(11) << r.maxErr << "\n";
    }
    return 0;
  }
}
