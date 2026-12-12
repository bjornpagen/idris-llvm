// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Live Apple Silicon Metal differential oracle runner for `tests/fuzz-gpu`.
//
// Persistent `--server` mode keeps one `MTLDevice`, one `MTLCommandQueue`, and
// a hash-keyed `MTLComputePipelineState` cache alive across hundreds of fuzzed
// kernels. Every kernel is compiled live on the host GPU, dispatched TWICE for
// bit-exact determinism (`DET=1`), and verified element-by-element against an
// exact FP64 CPU reference oracle (zero NaN/Inf drift + tight F32/F16 ULPs).

#import <Foundation/Foundation.h>
#import <Metal/Metal.h>

#include <algorithm>
#include <bit>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <string>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>

namespace {

enum class DType { F32, F16, F16ToF32 };

struct CompileRec {
  id<MTLComputePipelineState> pso = nil;
  std::string warning;
  std::string error;
};

static uint64_t fnv1a64(std::string_view s, uint64_t h = 0xcbf29ce484222325ULL) {
  for (unsigned char c : s) {
    h ^= uint64_t(c);
    h *= 0x100000001b3ULL;
  }
  return h;
}

static uint64_t splitmix64(uint64_t x) {
  x += 0x9e3779b97f4a7c15ULL;
  x = (x ^ (x >> 30u)) * 0xbf58476d1ce4e5b9ULL;
  x = (x ^ (x >> 27u)) * 0x94d049bb133111ebULL;
  return x ^ (x >> 31u);
}

// Deterministic bounded input value in [-scale, +scale], exact in F16 & F32.
static float hashInput(uint64_t seed, uint64_t tag, uint64_t idx, float scale) {
  uint64_t h = splitmix64(seed ^ (tag * 0x9e3779b97f4a7c15ULL) ^ (idx * 0x517cc1b727220a95ULL));
  int v = static_cast<int>(h & 255u) - 128; // [-128, 127]
  return static_cast<float>(v) * (scale / 128.0f);
}

// Exact IEEE-754 round-to-nearest-even F32 -> F16.
static uint16_t f32ToF16(float x) {
  const uint32_t b = std::bit_cast<uint32_t>(x);
  const uint32_t sign = (b >> 16u) & 0x8000u;
  const int32_t exp = static_cast<int32_t>((b >> 23u) & 0xFFu) - 127 + 15;
  uint32_t mant = b & 0x7FFFFFu;
  if (exp <= 0) {
    if (exp < -10) return static_cast<uint16_t>(sign);
    mant |= 0x800000u;
    const uint32_t shift = static_cast<uint32_t>(14 - exp);
    const uint32_t roundBit = 1u << (shift - 1u);
    const uint32_t sticky = (mant & (roundBit - 1u)) ? 1u : 0u;
    uint32_t res = mant >> shift;
    if ((mant & roundBit) && ((res & 1u) || sticky)) res += 1u;
    return static_cast<uint16_t>(sign | res);
  }
  if (exp >= 31) {
    if (exp == 143 && mant != 0u) return static_cast<uint16_t>(sign | 0x7E00u);
    return static_cast<uint16_t>(sign | 0x7C00u);
  }
  const uint32_t roundBit = 0x1000u;
  const uint32_t sticky = (mant & 0x0FFFu) ? 1u : 0u;
  uint32_t res = (static_cast<uint32_t>(exp) << 10u) | (mant >> 13u);
  if ((mant & roundBit) && ((res & 1u) || sticky)) res += 1u;
  return static_cast<uint16_t>(sign | res);
}

static float f16ToF32(uint16_t h) {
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

static uint32_t orderedF32(float x) {
  uint32_t u = std::bit_cast<uint32_t>(x);
  return (u & 0x80000000u) ? (~u + 1u) : (u | 0x80000000u);
}

static uint16_t orderedF16(uint16_t h) {
  return (h & 0x8000u) ? static_cast<uint16_t>(~h + 1u) : static_cast<uint16_t>(h | 0x8000u);
}

static uint64_t ulpDistF32(float a, float b) {
  if (!std::isfinite(a) || !std::isfinite(b)) return UINT64_MAX;
  if (a == 0.0f && b == 0.0f) return 0;
  uint32_t oa = orderedF32(a), ob = orderedF32(b);
  return (oa >= ob) ? uint64_t(oa - ob) : uint64_t(ob - oa);
}

static uint64_t ulpDistF16(uint16_t a, uint16_t b) {
  float fa = f16ToF32(a), fb = f16ToF32(b);
  if (!std::isfinite(fa) || !std::isfinite(fb)) return UINT64_MAX;
  if (fa == 0.0f && fb == 0.0f) return 0;
  uint16_t oa = orderedF16(a), ob = orderedF16(b);
  return (oa >= ob) ? uint64_t(oa - ob) : uint64_t(ob - oa);
}

static std::string sanitizeMsg(std::string s) {
  for (char &c : s) {
    if (c == '\n' || c == '\r' || c == '\t') c = ' ';
  }
  if (s.size() > 400) s.resize(400);
  return s;
}

class MetalOracleEngine {
 public:
  MetalOracleEngine() {
    dev_ = MTLCreateSystemDefaultDevice();
    if (!dev_) {
      std::cerr << "FATAL: no Metal GPU device available\n";
      std::exit(2);
    }
    queue_ = [dev_ newCommandQueue];
  }

  CompileRec getOrCompile(const std::string &src, const std::string &fnName, int mslVer) {
    uint64_t key = fnv1a64(src);
    key = fnv1a64(fnName, key ^ uint64_t(mslVer));
    auto it = cache_.find(key);
    if (it != cache_.end()) {
      psoHits_ += 1;
      return it->second;
    }
    psoCompiled_ += 1;

    @autoreleasepool {
      CompileRec rec;
      MTLCompileOptions *opts = [[MTLCompileOptions alloc] init];
      if (mslVer >= 40) {
#if defined(__MAC_26_0)
        if (@available(macOS 26.0, *)) {
          opts.languageVersion = MTLLanguageVersion4_0;
        } else {
          rec.error = "macOS 26+ required for MSL 4.0";
          return rec;
        }
#else
        rec.error = "SDK lacks MSL 4.0";
        return rec;
#endif
      } else {
        if (@available(macOS 15.0, *)) opts.languageVersion = MTLLanguageVersion3_2;
        else opts.languageVersion = MTLLanguageVersion3_1;
      }

      NSString *nsSrc = [[NSString alloc] initWithBytes:src.data()
                                                 length:src.size()
                                               encoding:NSUTF8StringEncoding];
      NSError *err = nil;
      id<MTLLibrary> lib = [dev_ newLibraryWithSource:nsSrc options:opts error:&err];
      if (!lib) {
        rec.error = err ? sanitizeMsg([[err localizedDescription] UTF8String]) : "compile failed";
        return rec;
      }
      if (err) {
        rec.warning = sanitizeMsg([[err localizedDescription] UTF8String]);
      }
      id<MTLFunction> fn = [lib newFunctionWithName:[NSString stringWithUTF8String:fnName.c_str()]];
      if (!fn) {
        rec.error = "kernel function '" + fnName + "' not found";
        return rec;
      }
      NSError *psoErr = nil;
      id<MTLComputePipelineState> pso = [dev_ newComputePipelineStateWithFunction:fn error:&psoErr];
      if (!pso) {
        rec.error = psoErr ? sanitizeMsg([[psoErr localizedDescription] UTF8String]) : "PSO creation failed";
        return rec;
      }
      rec.pso = pso;
      cache_.emplace(key, rec);
      return rec;
    }
  }

  std::string runDecide(const std::string &fnName, uint32_t domainN, uint32_t ptsPerThread,
                        uint32_t tgSize, const std::string &src) {
    @autoreleasepool {
      CompileRec rec = getOrCompile(src, fnName, 32);
      if (!rec.pso) return "ERR compile: " + rec.error;
      if (!rec.warning.empty()) return "ERR warning: " + rec.warning;

      const uint32_t totalThreads = std::max(1u, (domainN + ptsPerThread - 1u) / ptsPerThread);
      const uint32_t safeTg = std::min<uint32_t>(tgSize, static_cast<uint32_t>([rec.pso maxTotalThreadsPerThreadgroup]));
      const uint32_t nGroups = std::max(1u, (totalThreads + safeTg - 1u) / safeTg);

      id<MTLBuffer> bFail1 = [dev_ newBufferWithLength:sizeof(uint32_t) options:MTLResourceStorageModeShared];
      id<MTLBuffer> bFail2 = [dev_ newBufferWithLength:sizeof(uint32_t) options:MTLResourceStorageModeShared];

      auto dispatchOnce = [&](id<MTLBuffer> buf) -> uint32_t {
        *static_cast<uint32_t *>([buf contents]) = 0xFFFFFFFFu;
        id<MTLCommandBuffer> cb = [queue_ commandBuffer];
        id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
        [enc setComputePipelineState:rec.pso];
        [enc setBuffer:buf offset:0 atIndex:0];
        [enc dispatchThreadgroups:MTLSizeMake(nGroups, 1, 1)
            threadsPerThreadgroup:MTLSizeMake(safeTg, 1, 1)];
        [enc endEncoding];
        [cb commit];
        [cb waitUntilCompleted];
        return *static_cast<const uint32_t *>([buf contents]);
      };

      const uint32_t r1 = dispatchOnce(bFail1);
      const uint32_t r2 = dispatchOnce(bFail2);
      const int detOk = (r1 == r2) ? 1 : 0;
      decideRuns_ += 1;
      if (!detOk) detFails_ += 1;
      const uint32_t th = static_cast<uint32_t>([rec.pso maxTotalThreadsPerThreadgroup]);
      const uint32_t tm = static_cast<uint32_t>([rec.pso staticThreadgroupMemoryLength]);
      if (minPsoThreads_ == 0 || th < minPsoThreads_) minPsoThreads_ = th;
      if (tm > maxTgMem_) maxTgMem_ = tm;

      std::ostringstream os;
      os << "OK " << r1 << " " << detOk << " "
         << th << " "
         << [rec.pso threadExecutionWidth] << " "
         << tm;
      return os.str();
    }
  }

  std::string runTensor(const std::string &kind, const std::string &dtStr, const std::string &fnName,
                        uint32_t M, uint32_t N, uint32_t K, uint64_t seed, double auxA, double auxB,
                        const std::string &chain, uint32_t tgX, uint32_t tgY,
                        uint32_t gridX, uint32_t gridY, int mslVer, const std::string &src) {
    @autoreleasepool {
      CompileRec rec = getOrCompile(src, fnName, mslVer);
      if (!rec.pso) return "ERR compile: " + rec.error;
      if (!rec.warning.empty()) return "ERR warning: " + rec.warning;

      DType dt = DType::F32;
      if (dtStr == "F16") dt = DType::F16;
      else if (dtStr == "F16_F32") dt = DType::F16ToF32;

      const bool inF16 = (dt == DType::F16 || dt == DType::F16ToF32);
      const bool outF16 = (dt == DType::F16);
      const size_t inElemB = inF16 ? 2u : 4u;
      const size_t outElemB = outF16 ? 2u : 4u;
      const MTLResourceOptions shared = MTLResourceStorageModeShared;

      auto fillBuf = [&](size_t count, uint64_t tag, float scale, std::vector<double> &refIn) -> id<MTLBuffer> {
        id<MTLBuffer> buf = [dev_ newBufferWithLength:std::max<size_t>(1, count) * inElemB options:shared];
        refIn.resize(count);
        if (inF16) {
          auto *p = static_cast<uint16_t *>([buf contents]);
          for (size_t i = 0; i < count; ++i) {
            uint16_t h = f32ToF16(hashInput(seed, tag, i, scale));
            p[i] = h;
            refIn[i] = static_cast<double>(f16ToF32(h));
          }
        } else {
          auto *p = static_cast<float *>([buf contents]);
          for (size_t i = 0; i < count; ++i) {
            float v = hashInput(seed, tag, i, scale);
            p[i] = v;
            refIn[i] = static_cast<double>(v);
          }
        }
        return buf;
      };

      std::vector<id<MTLBuffer>> bufs;
      std::vector<std::pair<uint32_t, std::vector<uint8_t>>> scalars;
      auto addScalar = [&](uint32_t idx, auto val) {
        std::vector<uint8_t> raw(sizeof(val));
        std::memcpy(raw.data(), &val, sizeof(val));
        scalars.emplace_back(idx, std::move(raw));
      };

      size_t outIdx = 0;
      size_t outCount = 0;
      std::vector<double> refOut;

      if (kind == "ELEM1D") {
        // Buffers: 0=x[N], 1=bias[M], 2=out[N]; scalars: 3=N(i64), 4=M(i64), 5=auxA(f32), 6=auxB(f32)
        const uint32_t bLen = std::max(1u, M);
        std::vector<double> xRef, bRef;
        id<MTLBuffer> bX = fillBuf(N, 1, 2.0f, xRef);
        id<MTLBuffer> bBias = fillBuf(bLen, 2, 0.5f, bRef);
        outCount = N;
        outIdx = 2;
        bufs = {bX, bBias, nil};
        addScalar(3, static_cast<int64_t>(N));
        addScalar(4, static_cast<int64_t>(bLen));
        const float fa = inF16 ? f16ToF32(f32ToF16(static_cast<float>(auxA))) : static_cast<float>(auxA);
        const float fb = inF16 ? f16ToF32(f32ToF16(static_cast<float>(auxB))) : static_cast<float>(auxB);
        if (inF16) {
          addScalar(5, f32ToF16(fa));
          addScalar(6, f32ToF16(fb));
        } else {
          addScalar(5, fa);
          addScalar(6, fb);
        }

        // Parse op chain tokens (e.g. "PADSLICE,AFFINE,BCAST,GELU,EXP2,LOG2,RSQRT")
        std::vector<std::string> ops;
        if (!chain.empty() && chain != "-") {
          std::stringstream ss(chain);
          std::string tok;
          while (std::getline(ss, tok, ',')) {
            if (!tok.empty()) ops.push_back(tok);
          }
        }
        const uint32_t padW = K;
        refOut.resize(N);
        for (uint32_t i = 0; i < N; ++i) {
          double v = xRef[i];
          for (const std::string &op : ops) {
            if (op == "PADSLICE") {
              const bool inWin = (i >= padW) && (i + padW < N);
              const uint32_t srcI = inWin ? (i - padW) : 0u;
              v = inWin ? xRef[srcI] : 0.0;
            } else if (op == "AFFINE") {
              v = static_cast<double>(fa) * v + static_cast<double>(fb);
            } else if (op == "BCAST") {
              v = v + bRef[i % bLen];
            } else if (op == "RELU") {
              v = std::max(v, 0.0);
            } else if (op == "SILU") {
              v = v / (1.0 + std::exp(-v));
            } else if (op == "GELU") {
              const double z = 0.7978845608028654 * (v + 0.044715 * v * v * v);
              v = v / (1.0 + std::exp(-2.0 * z));
            } else if (op == "EXP2") {
              // Clamp input gently only if chain grew huge; generator keeps bounded inputs.
              v = std::exp2(v * 0.25);
            } else if (op == "LOG2") {
              v = std::log2(std::fabs(v) + 1.0);
            } else if (op == "RSQRT") {
              v = 1.0 / std::sqrt(v * v + 0.25);
            }
          }
          refOut[i] = v;
        }
      } else if (kind == "REDUCE_ROW") {
        // Buffers: 0=x[M*N], 1=out[M]; scalars: 2=M(i64), 3=N(i64)
        std::vector<double> xRef;
        id<MTLBuffer> bX = fillBuf(size_t(M) * N, 3, 1.5f, xRef);
        outCount = M;
        outIdx = 1;
        bufs = {bX, nil};
        addScalar(2, static_cast<int64_t>(M));
        addScalar(3, static_cast<int64_t>(N));
        refOut.resize(M);
        for (uint32_t r = 0; r < M; ++r) {
          if (chain == "MAX") {
            double acc = -INFINITY;
            for (uint32_t c = 0; c < N; ++c) acc = std::max(acc, xRef[size_t(r) * N + c]);
            refOut[r] = acc;
          } else if (chain == "MIN") {
            double acc = INFINITY;
            for (uint32_t c = 0; c < N; ++c) acc = std::min(acc, xRef[size_t(r) * N + c]);
            refOut[r] = acc;
          } else {
            double acc = 0.0;
            for (uint32_t c = 0; c < N; ++c) acc += xRef[size_t(r) * N + c];
            refOut[r] = acc;
          }
        }
      } else if (kind == "SOFTMAX") {
        // Buffers: 0=x[M*N], 1=out[M*N]; scalars: 2=M(i64), 3=N(i64)
        std::vector<double> xRef;
        id<MTLBuffer> bX = fillBuf(size_t(M) * N, 4, 3.0f, xRef);
        outCount = size_t(M) * N;
        outIdx = 1;
        bufs = {bX, nil};
        addScalar(2, static_cast<int64_t>(M));
        addScalar(3, static_cast<int64_t>(N));
        refOut.resize(outCount);
        for (uint32_t r = 0; r < M; ++r) {
          double mx = -INFINITY;
          for (uint32_t c = 0; c < N; ++c) mx = std::max(mx, xRef[size_t(r) * N + c]);
          double sum = 0.0;
          for (uint32_t c = 0; c < N; ++c) sum += std::exp(xRef[size_t(r) * N + c] - mx);
          for (uint32_t c = 0; c < N; ++c) refOut[size_t(r) * N + c] = std::exp(xRef[size_t(r) * N + c] - mx) / sum;
        }
      } else if (kind == "LAYERNORM") {
        // Buffers: 0=x[M*N], 1=out[M*N]; scalars: 2=eps(f32), 3=M(i64), 4=N(i64)
        std::vector<double> xRef;
        id<MTLBuffer> bX = fillBuf(size_t(M) * N, 5, 2.0f, xRef);
        const float epsF = static_cast<float>(auxA);
        outCount = size_t(M) * N;
        outIdx = 1;
        bufs = {bX, nil};
        addScalar(2, epsF);
        addScalar(3, static_cast<int64_t>(M));
        addScalar(4, static_cast<int64_t>(N));
        refOut.resize(outCount);
        for (uint32_t r = 0; r < M; ++r) {
          double mean = 0.0;
          for (uint32_t c = 0; c < N; ++c) mean += xRef[size_t(r) * N + c];
          mean /= double(N);
          double var = 0.0;
          for (uint32_t c = 0; c < N; ++c) {
            double d = xRef[size_t(r) * N + c] - mean;
            var += d * d;
          }
          var /= double(N);
          const double invS = 1.0 / std::sqrt(var + double(epsF));
          for (uint32_t c = 0; c < N; ++c) refOut[size_t(r) * N + c] = (xRef[size_t(r) * N + c] - mean) * invS;
        }
      } else if (kind == "LAYERNORM_AFFINE") {
        // Buffers: 0=x[M*N], 1=gamma[N], 2=beta[N], 3=out[M*N]; scalars: 4=eps(f32), 5=M(i64), 6=N(i64)
        std::vector<double> xRef, gRef, bRef;
        id<MTLBuffer> bX = fillBuf(size_t(M) * N, 6, 2.0f, xRef);
        id<MTLBuffer> bG = fillBuf(N, 7, 1.5f, gRef);
        id<MTLBuffer> bB = fillBuf(N, 8, 0.5f, bRef);
        const float epsF = static_cast<float>(auxA);
        outCount = size_t(M) * N;
        outIdx = 3;
        bufs = {bX, bG, bB, nil};
        addScalar(4, epsF);
        addScalar(5, static_cast<int64_t>(M));
        addScalar(6, static_cast<int64_t>(N));
        refOut.resize(outCount);
        for (uint32_t r = 0; r < M; ++r) {
          double mean = 0.0;
          for (uint32_t c = 0; c < N; ++c) mean += xRef[size_t(r) * N + c];
          mean /= double(N);
          double var = 0.0;
          for (uint32_t c = 0; c < N; ++c) {
            double d = xRef[size_t(r) * N + c] - mean;
            var += d * d;
          }
          var /= double(N);
          const double invS = 1.0 / std::sqrt(var + double(epsF));
          for (uint32_t c = 0; c < N; ++c) {
            double norm = (xRef[size_t(r) * N + c] - mean) * invS;
            refOut[size_t(r) * N + c] = norm * gRef[c] + bRef[c];
          }
        }
      } else if (kind == "GEMM") {
        // Buffers: 0=A[M*K], 1=B[K*N], 2=C[M*N]; scalars: 3=M, 4=N, 5=K
        const float scale = 0.5f / std::sqrt(static_cast<float>(std::max(1u, K)));
        std::vector<double> aRef, bRef;
        id<MTLBuffer> bA = fillBuf(size_t(M) * K, 9, scale, aRef);
        id<MTLBuffer> bB = fillBuf(size_t(K) * N, 10, scale, bRef);
        outCount = size_t(M) * N;
        outIdx = 2;
        bufs = {bA, bB, nil};
        addScalar(3, static_cast<int64_t>(M));
        addScalar(4, static_cast<int64_t>(N));
        addScalar(5, static_cast<int64_t>(K));
        refOut.resize(outCount);
        for (uint32_t r = 0; r < M; ++r) {
          for (uint32_t c = 0; c < N; ++c) {
            double acc = 0.0;
            for (uint32_t k = 0; k < K; ++k) acc += aRef[size_t(r) * K + k] * bRef[size_t(k) * N + c];
            refOut[size_t(r) * N + c] = acc;
          }
        }
      } else if (kind == "GEMM_BIAS_RELU") {
        // Buffers: 0=A[M*K], 1=B[K*N], 2=C[M*N], 3=bias[N]; scalars: 4=M, 5=N, 6=K
        const float scale = 0.5f / std::sqrt(static_cast<float>(std::max(1u, K)));
        std::vector<double> aRef, bRef, biRef;
        id<MTLBuffer> bA = fillBuf(size_t(M) * K, 11, scale, aRef);
        id<MTLBuffer> bB = fillBuf(size_t(K) * N, 12, scale, bRef);
        id<MTLBuffer> bBi = fillBuf(N, 13, 0.25f, biRef);
        outCount = size_t(M) * N;
        outIdx = 2;
        bufs = {bA, bB, nil, bBi};
        addScalar(4, static_cast<int64_t>(M));
        addScalar(5, static_cast<int64_t>(N));
        addScalar(6, static_cast<int64_t>(K));
        refOut.resize(outCount);
        for (uint32_t r = 0; r < M; ++r) {
          for (uint32_t c = 0; c < N; ++c) {
            double acc = 0.0;
            for (uint32_t k = 0; k < K; ++k) acc += aRef[size_t(r) * K + k] * bRef[size_t(k) * N + c];
            refOut[size_t(r) * N + c] = std::max(acc + biRef[c], 0.0);
          }
        }
      } else if (kind == "GEMV") {
        // Buffers: 0=W[M*K], 1=x[K], 2=y[M]; scalars: 3=M, 4=K
        const float scale = 0.5f / std::sqrt(static_cast<float>(std::max(1u, K)));
        std::vector<double> wRef, xRef;
        id<MTLBuffer> bW = fillBuf(size_t(M) * K, 14, scale, wRef);
        id<MTLBuffer> bX = fillBuf(K, 15, scale, xRef);
        outCount = M;
        outIdx = 2;
        bufs = {bW, bX, nil};
        addScalar(3, static_cast<int64_t>(M));
        addScalar(4, static_cast<int64_t>(K));
        refOut.resize(M);
        for (uint32_t r = 0; r < M; ++r) {
          double acc = 0.0;
          for (uint32_t k = 0; k < K; ++k) acc += wRef[size_t(r) * K + k] * xRef[k];
          refOut[r] = acc;
        }
      } else {
        return "ERR unknown tensor kind: " + kind;
      }

      const size_t outBytes = std::max<size_t>(1, outCount) * outElemB;
      id<MTLBuffer> bOut1 = [dev_ newBufferWithLength:outBytes options:shared];
      id<MTLBuffer> bOut2 = [dev_ newBufferWithLength:outBytes options:shared];

      auto runOnce = [&](id<MTLBuffer> outBuf) {
        std::memset([outBuf contents], 0xA5, outBytes); // Poison memory so unwritten tail slots fail immediately!
        bufs[outIdx] = outBuf;
        id<MTLCommandBuffer> cb = [queue_ commandBuffer];
        id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
        [enc setComputePipelineState:rec.pso];
        for (size_t i = 0; i < bufs.size(); ++i) {
          [enc setBuffer:bufs[i] offset:0 atIndex:static_cast<NSUInteger>(i)];
        }
        for (const auto &[idx, raw] : scalars) {
          [enc setBytes:raw.data() length:static_cast<NSUInteger>(raw.size()) atIndex:static_cast<NSUInteger>(idx)];
        }
        [enc dispatchThreadgroups:MTLSizeMake(gridX, gridY, 1)
            threadsPerThreadgroup:MTLSizeMake(tgX, tgY, 1)];
        [enc endEncoding];
        [cb commit];
        [cb waitUntilCompleted];
      };

      runOnce(bOut1);
      runOnce(bOut2);
      const int detOk = (std::memcmp([bOut1 contents], [bOut2 contents], outBytes) == 0) ? 1 : 0;

      // Exact element-by-element FP64 CPU reference comparison across ALL outputs.
      uint64_t nanInfCount = 0;
      uint64_t maxUlp = 0;
      double maxAbsErr = 0.0;
      size_t worstIdx = 0;
      double worstGpu = 0.0;
      double worstRef = 0.0;

      for (size_t i = 0; i < outCount; ++i) {
        const double refD = refOut[i];
        double gotD = 0.0;
        uint64_t ulp = 0;
        if (outF16) {
          const uint16_t gotH = static_cast<const uint16_t *>([bOut1 contents])[i];
          const uint16_t refH = f32ToF16(static_cast<float>(refD));
          gotD = static_cast<double>(f16ToF32(gotH));
          ulp = ulpDistF16(gotH, refH);
        } else {
          const float gotF = static_cast<const float *>([bOut1 contents])[i];
          const float refF = static_cast<float>(refD);
          gotD = static_cast<double>(gotF);
          ulp = ulpDistF32(gotF, refF);
        }
        if (!std::isfinite(gotD) || !std::isfinite(refD)) {
          nanInfCount += 1;
          if (nanInfCount == 1) {
            worstIdx = i;
            worstGpu = gotD;
            worstRef = refD;
          }
          continue;
        }
        const double absErr = std::fabs(gotD - refD);
        // For normal magnitudes (|refD| >= nearZero), track exact IEEE-754 ULP
        // distance directly; only near exact-zero cancellation scale by the
        // near-zero floor so catastrophic cancellation around 0 does not
        // produce spurious 10^6-ULP readings when absErr < 1e-6.
        const double nearZero = outF16 ? 0.1 : 0.05;
        const double unitEps  = outF16 ? 9.765625e-4 : 1.1920929e-7;
        const uint64_t effUlp = (std::fabs(refD) < nearZero)
                                    ? static_cast<uint64_t>(std::llround(absErr / (nearZero * unitEps)))
                                    : ulp;
        if (effUlp > maxUlp || (effUlp == maxUlp && absErr > maxAbsErr)) {
          maxUlp = effUlp;
          worstIdx = i;
          worstGpu = gotD;
          worstRef = refD;
        }
        if (absErr > maxAbsErr) {
          maxAbsErr = absErr;
        }
      }

      tensorRuns_ += 1;
      totalElems_ += outCount;
      if (!detOk) detFails_ += 1;
      const uint32_t th = static_cast<uint32_t>([rec.pso maxTotalThreadsPerThreadgroup]);
      const uint32_t tm = static_cast<uint32_t>([rec.pso staticThreadgroupMemoryLength]);
      if (minPsoThreads_ == 0 || th < minPsoThreads_) minPsoThreads_ = th;
      if (tm > maxTgMem_) maxTgMem_ = tm;
      if (nanInfCount == 0) {
        if (outF16) {
          if (maxUlp > maxF16Ulp_) maxF16Ulp_ = maxUlp;
          if (maxAbsErr > maxF16Abs_) maxF16Abs_ = maxAbsErr;
        } else {
          if (maxUlp > maxF32Ulp_) maxF32Ulp_ = maxUlp;
          if (maxAbsErr > maxF32Abs_) maxF32Abs_ = maxAbsErr;
        }
      }

      std::ostringstream os;
      os << "OK " << outCount << " " << detOk << " " << nanInfCount << " " << maxUlp << " "
         << std::setprecision(17) << maxAbsErr << " " << worstIdx << " "
         << worstGpu << " " << worstRef << " "
         << th << " "
         << [rec.pso threadExecutionWidth] << " "
         << tm;
      return os.str();
    }
  }

  std::string statsLine() const {
    std::string devName = dev_ ? std::string([[dev_ name] UTF8String]) : "unknown";
    std::ostringstream os;
    os << "STATS device=\"" << devName << "\""
       << " tensor_runs=" << tensorRuns_
       << " decide_runs=" << decideRuns_
       << " elems_verified=" << totalElems_
       << " pso_compiled=" << psoCompiled_
       << " pso_hits=" << psoHits_
       << " det_fails=" << detFails_
       << " max_f32_ulp=" << maxF32Ulp_
       << " max_f32_abs=" << std::setprecision(6) << maxF32Abs_
       << " max_f16_ulp=" << maxF16Ulp_
       << " max_f16_abs=" << std::setprecision(6) << maxF16Abs_
       << " min_pso_threads=" << minPsoThreads_
       << " max_tg_mem=" << maxTgMem_;
    return os.str();
  }

 private:
  id<MTLDevice> dev_ = nil;
  id<MTLCommandQueue> queue_ = nil;
  std::unordered_map<uint64_t, CompileRec> cache_;
  uint64_t tensorRuns_ = 0;
  uint64_t decideRuns_ = 0;
  uint64_t totalElems_ = 0;
  uint64_t psoCompiled_ = 0;
  uint64_t psoHits_ = 0;
  uint64_t detFails_ = 0;
  uint64_t maxF32Ulp_ = 0;
  double maxF32Abs_ = 0.0;
  uint64_t maxF16Ulp_ = 0;
  double maxF16Abs_ = 0.0;
  uint32_t minPsoThreads_ = 0;
  uint32_t maxTgMem_ = 0;
};

static bool readExactBytes(size_t n, std::string &out) {
  out.resize(n);
  size_t got = 0;
  while (got < n) {
    std::cin.read(out.data() + got, static_cast<std::streamsize>(n - got));
    std::streamsize r = std::cin.gcount();
    if (r <= 0) return false;
    got += static_cast<size_t>(r);
  }
  // Consume optional trailing newline delimiter if present.
  if (std::cin.peek() == '\n') std::cin.get();
  return true;
}

} // namespace

int main(int argc, char **argv) {
  std::ios::sync_with_stdio(false);
  std::cin.tie(nullptr);

  bool serverMode = false;
  for (int i = 1; i < argc; ++i) {
    if (std::string_view(argv[i]) == "--server") serverMode = true;
  }

  MetalOracleEngine engine;
  if (!serverMode) {
    std::cout << "metal_oracle: live Apple Silicon GPU ready (use --server)\n";
    return 0;
  }

  std::string line;
  while (std::getline(std::cin, line)) {
    if (line.empty()) continue;
    std::istringstream iss(line);
    std::string cmd;
    iss >> cmd;
    if (cmd == "QUIT") {
      std::cout << "BYE\n" << std::flush;
      return 0;
    }
    if (cmd == "PING") {
      std::cout << "PONG\n" << std::flush;
      continue;
    }
    if (cmd == "STATS") {
      std::cout << engine.statsLine() << "\n" << std::flush;
      continue;
    }
    if (cmd == "DECIDE") {
      std::string fnName;
      uint32_t domainN = 0, pts = 8, tg = 256;
      size_t srcBytes = 0;
      iss >> fnName >> domainN >> pts >> tg >> srcBytes;
      std::string src;
      if (!readExactBytes(srcBytes, src)) {
        std::cout << "ERR truncated DECIDE shader payload\n" << std::flush;
        return 1;
      }
      std::cout << engine.runDecide(fnName, domainN, pts, tg, src) << "\n" << std::flush;
      continue;
    }
    if (cmd == "TENSOR") {
      std::string kind, dtStr, fnName, chain;
      uint32_t M = 1, N = 1, K = 1, tgX = 1, tgY = 1, gridX = 1, gridY = 1;
      uint64_t seed = 0;
      double auxA = 1.0, auxB = 0.0;
      int mslVer = 32;
      size_t srcBytes = 0;
      iss >> kind >> dtStr >> fnName >> M >> N >> K >> seed >> auxA >> auxB
          >> chain >> tgX >> tgY >> gridX >> gridY >> mslVer >> srcBytes;
      std::string src;
      if (!readExactBytes(srcBytes, src)) {
        std::cout << "ERR truncated TENSOR shader payload\n" << std::flush;
        return 1;
      }
      std::cout << engine.runTensor(kind, dtStr, fnName, M, N, K, seed, auxA, auxB,
                                    chain, tgX, tgY, gridX, gridY, mslVer, src)
                << "\n" << std::flush;
      continue;
    }
    std::cout << "ERR unknown command: " << cmd << "\n" << std::flush;
  }
  return 0;
}
