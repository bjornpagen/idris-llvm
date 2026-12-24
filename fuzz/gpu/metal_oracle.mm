// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Private local test peer. Only the checked emitter and the bounded
// mutation corpus supply sources. This is not a shader-upload interface.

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

static uint16_t f32ToF16(float x) { return std::bit_cast<uint16_t>(static_cast<_Float16>(x)); }
static float f16ToF32(uint16_t h) { return static_cast<float>(std::bit_cast<_Float16>(h)); }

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

static bool fits(id<MTLComputePipelineState> p, uint32_t x, uint32_t y) {
  return x && y && uint64_t(x)*y <= p.maxTotalThreadsPerThreadgroup &&
         p.threadExecutionWidth == 32 && p.staticThreadgroupMemoryLength <= 32768;
}

static bool complete(id<MTLCommandBuffer> cb, id<MTLComputeCommandEncoder> enc) {
  if (!cb || !enc) return false;
  [enc endEncoding];
  [cb commit];
  [cb waitUntilCompleted];
  return cb.status == MTLCommandBufferStatusCompleted && cb.error == nil;
}

class MetalOracleEngine {
 public:
  MetalOracleEngine() {
    dev_ = MTLCreateSystemDefaultDevice();
    queue_ = [dev_ newCommandQueue];
    if (!queue_ || ![dev_.name isEqualToString:@"Apple M2 Max"]) {
      std::cerr << "M2 Max required for this oracle\n";
      std::exit(2);
    }
  }

  CompileRec getOrCompile(const std::string &src, const std::string &fnName, int mslVer) {
    if (mslVer != 40 || !src.starts_with("// metal-m2-max\n") || src.contains('\0') || fnName.contains('\0'))
      return {nil,{}, "wrong target or invalid source"};
    const std::string key = src + '\0' + fnName;
    auto it = cache_.find(key);
    if (it != cache_.end()) {
      psoHits_ += 1;
      return it->second;
    }
    psoCompiled_ += 1;

    @autoreleasepool {
      CompileRec rec;
      MTLCompileOptions *opts = [[MTLCompileOptions alloc] init];
      opts.languageVersion = MTLLanguageVersion4_0;
      opts.mathMode = MTLMathModeSafe;

      NSString *nsSrc = [[NSString alloc] initWithBytes:src.data()
                                                 length:src.size()
                                               encoding:NSUTF8StringEncoding];
      NSString *entry = [NSString stringWithUTF8String:fnName.c_str()];
      if (!nsSrc || !entry || !opts) return {nil,{}, "invalid UTF8 input or missing options"};
      NSError *err = nil;
      id<MTLLibrary> lib = [dev_ newLibraryWithSource:nsSrc options:opts error:&err];
      if (!lib) {
        rec.error = err ? sanitizeMsg([[err localizedDescription] UTF8String]) : "compile failed";
        return rec;
      }
      if (err) {
        rec.warning = sanitizeMsg([[err localizedDescription] UTF8String]);
      }
      id<MTLFunction> fn = [lib newFunctionWithName:entry];
      if (!fn) {
        rec.error = "kernel function '" + fnName + "' not found";
        return rec;
      }
      NSError *psoErr = nil;
      id<MTLComputePipelineState> pso = [dev_ newComputePipelineStateWithFunction:fn error:&psoErr];
      if (!pso || psoErr) {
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
      CompileRec rec = getOrCompile(src, fnName, 40);
      if (!rec.pso) return "ERR compile: " + rec.error;
      if (!rec.warning.empty()) return "ERR warning: " + rec.warning;

      if (!domainN || domainN == UINT32_MAX || ptsPerThread != 1 || !fits(rec.pso,tgSize,1))
        return "ERR invalid reduction dimensions";
      auto dispatchOnce = [&](uint32_t &word) {
        auto buf = [dev_ newBufferWithLength:sizeof(word) options:MTLResourceStorageModeShared];
        if (!buf || !buf.contents) return false;
        *static_cast<uint32_t *>(buf.contents) = word;
        auto cb = [queue_ commandBuffer];
        auto enc = [cb computeCommandEncoder];
        [enc setComputePipelineState:rec.pso];
        [enc setBuffer:buf offset:0 atIndex:0];
        [enc dispatchThreadgroups:MTLSizeMake(1,1,1) threadsPerThreadgroup:MTLSizeMake(tgSize,1,1)];
        if (!complete(cb,enc)) return false;
        word = *static_cast<const uint32_t *>(buf.contents);
        return true;
      };
      uint32_t r1 = domainN, r2 = 0;
      if (!dispatchOnce(r1) || !dispatchOnce(r2)) return "ERR first-failure dispatch";
      const int detOk = r1 == r2 && (r1 == UINT32_MAX || r1 < domainN);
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
                        uint32_t gridX, uint32_t gridY, int mslVer, double floor, const std::string &src) {
    @autoreleasepool {
      CompileRec rec = getOrCompile(src, fnName, mslVer);
      if (!rec.pso) return "ERR compile: " + rec.error;
      if (!rec.warning.empty()) return "ERR warning: " + rec.warning;

      // The generator's largest extent is 257, including odd tails.
      if (!M || !N || std::max({M,N,K}) > 257 || !gridX || !gridY ||
          gridX > 257 || gridY > 257 || !fits(rec.pso,tgX,tgY) ||
          !std::isfinite(auxA) || !std::isfinite(auxB) || !(floor >= 0 && floor <= 0.006) ||
          (kind != "ELEM1D" && !K)) return "ERR invalid tensor dimensions";
      DType dt = DType::F32;
      if (dtStr == "F16") dt = DType::F16;
      else if (dtStr == "F16_F32" && kind == "GEMM") dt = DType::F16ToF32;
      else if (dtStr != "F32") return "ERR invalid tensor dtype";
      if (dt != DType::F32 && (kind == "REDUCE_ROW" || kind == "GEMM_BIAS_RELU" ||
          kind == "LAYERNORM" || kind == "LAYERNORM_AFFINE")) return "ERR wrong storage contract";

      const bool inF16 = (dt == DType::F16 || dt == DType::F16ToF32);
      const bool outF16 = (dt == DType::F16);
      const size_t inElemB = inF16 ? 2u : 4u;
      const size_t outElemB = outF16 ? 2u : 4u;
      const MTLResourceOptions shared = MTLResourceStorageModeShared;

      auto fillBuf = [&](size_t count, uint64_t tag, float scale, std::vector<double> &refIn) -> id<MTLBuffer> {
        id<MTLBuffer> buf = [dev_ newBufferWithLength:std::max<size_t>(1, count) * inElemB options:shared];
        if (!buf || !buf.contents) throw std::bad_alloc{};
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
      size_t outIdx = 0;
      size_t outCount = 0;
      std::vector<double> refOut;

      if (kind == "ELEM1D") {
        const uint32_t bLen = std::max(1u, M);
        std::vector<double> xRef, bRef;
        id<MTLBuffer> bX = fillBuf(N, 1, 2.0f, xRef);
        id<MTLBuffer> bBias = fillBuf(bLen, 2, 0.5f, bRef);
        outCount = N;
        outIdx = 2;
        bufs = {bX, bBias, nil};
        const float fa = inF16 ? f16ToF32(f32ToF16(static_cast<float>(auxA))) : static_cast<float>(auxA);
        const float fb = inF16 ? f16ToF32(f32ToF16(static_cast<float>(auxB))) : static_cast<float>(auxB);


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
            } else return "ERR unknown element operation";
          }
          refOut[i] = v;
        }
      } else if (kind == "REDUCE_ROW") {
        if (chain != "MIN" && chain != "MAX" && chain != "ADD") return "ERR reduction kind";
        std::vector<double> xRef;
        id<MTLBuffer> bX = fillBuf(size_t(M) * N, 3, 1.5f, xRef);
        outCount = M;
        outIdx = 1;
        bufs = {bX, nil};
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
        std::vector<double> xRef;
        id<MTLBuffer> bX = fillBuf(size_t(M) * N, 4, 3.0f, xRef);
        outCount = size_t(M) * N;
        outIdx = 1;
        bufs = {bX, nil};
        refOut.resize(outCount);
        for (uint32_t r = 0; r < M; ++r) {
          double mx = -INFINITY;
          for (uint32_t c = 0; c < N; ++c) mx = std::max(mx, xRef[size_t(r) * N + c]);
          double sum = 0.0;
          for (uint32_t c = 0; c < N; ++c) sum += std::exp(xRef[size_t(r) * N + c] - mx);
          for (uint32_t c = 0; c < N; ++c) refOut[size_t(r) * N + c] = std::exp(xRef[size_t(r) * N + c] - mx) / sum;
        }
      } else if (kind == "LAYERNORM") {
        std::vector<double> xRef;
        id<MTLBuffer> bX = fillBuf(size_t(M) * N, 5, 2.0f, xRef);
        const float epsF = static_cast<float>(auxA);
        outCount = size_t(M) * N;
        outIdx = 1;
        bufs = {bX, nil};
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
        std::vector<double> xRef, gRef, bRef;
        id<MTLBuffer> bX = fillBuf(size_t(M) * N, 6, 2.0f, xRef);
        id<MTLBuffer> bG = fillBuf(N, 7, 1.5f, gRef);
        id<MTLBuffer> bB = fillBuf(N, 8, 0.5f, bRef);
        const float epsF = static_cast<float>(auxA);
        outCount = size_t(M) * N;
        outIdx = 3;
        bufs = {bX, bG, bB, nil};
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
        const float scale = 0.5f / std::sqrt(static_cast<float>(std::max(1u, K)));
        std::vector<double> aRef, bRef;
        id<MTLBuffer> bA = fillBuf(size_t(M) * K, 9, scale, aRef);
        id<MTLBuffer> bB = fillBuf(size_t(K) * N, 10, scale, bRef);
        outCount = size_t(M) * N;
        outIdx = 2;
        bufs = {bA, bB, nil};
        refOut.resize(outCount);
        for (uint32_t r = 0; r < M; ++r) {
          for (uint32_t c = 0; c < N; ++c) {
            double acc = 0.0;
            for (uint32_t k = 0; k < K; ++k) acc += aRef[size_t(r) * K + k] * bRef[size_t(k) * N + c];
            refOut[size_t(r) * N + c] = acc;
          }
        }
      } else if (kind == "GEMM_BIAS_RELU") {
        const float scale = 0.5f / std::sqrt(static_cast<float>(std::max(1u, K)));
        std::vector<double> aRef, bRef, biRef;
        id<MTLBuffer> bA = fillBuf(size_t(M) * K, 11, scale, aRef);
        id<MTLBuffer> bB = fillBuf(size_t(K) * N, 12, scale, bRef);
        id<MTLBuffer> bBi = fillBuf(N, 13, 0.25f, biRef);
        outCount = size_t(M) * N;
        outIdx = 2;
        bufs = {bA, bB, nil, bBi};
        refOut.resize(outCount);
        for (uint32_t r = 0; r < M; ++r) {
          for (uint32_t c = 0; c < N; ++c) {
            double acc = 0.0;
            for (uint32_t k = 0; k < K; ++k) acc += aRef[size_t(r) * K + k] * bRef[size_t(k) * N + c];
            refOut[size_t(r) * N + c] = std::max(acc + biRef[c], 0.0);
          }
        }
      } else if (kind == "GEMV") {
        const float scale = 0.5f / std::sqrt(static_cast<float>(std::max(1u, K)));
        std::vector<double> wRef, xRef;
        id<MTLBuffer> bW = fillBuf(size_t(M) * K, 14, scale, wRef);
        id<MTLBuffer> bX = fillBuf(K, 15, scale, xRef);
        outCount = M;
        outIdx = 2;
        bufs = {bW, bX, nil};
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

      if (!bOut1 || !bOut2 || !bOut1.contents || !bOut2.contents || !outCount ||
          outIdx >= bufs.size() || refOut.size() != outCount) return "ERR tensor output";
      auto runOnce = [&](id<MTLBuffer> outBuf, int fill) {
        std::memset(outBuf.contents, fill, outBytes);
        bufs[outIdx] = outBuf;
        id<MTLCommandBuffer> cb = [queue_ commandBuffer];
        id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
        [enc setComputePipelineState:rec.pso];
        for (size_t i = 0; i < bufs.size(); ++i) {
          [enc setBuffer:bufs[i] offset:0 atIndex:static_cast<NSUInteger>(i)];
        }
        [enc dispatchThreadgroups:MTLSizeMake(gridX, gridY, 1)
            threadsPerThreadgroup:MTLSizeMake(tgX, tgY, 1)];
        return complete(cb,enc);
      };
      if (!runOnce(bOut1,0xff) || !runOnce(bOut2,0x55)) return "ERR tensor dispatch";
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
        if (gotD == 0.0 && refD == 0.0 && std::signbit(gotD) != std::signbit(refD))
          return "ERR zero sign changed at " + std::to_string(i);
        const uint64_t effUlp = absErr <= floor ? 0 : ulp;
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
  std::unordered_map<std::string, CompileRec> cache_;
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
  char chunk[8192];
  while (n != 0) {
    auto take = std::min(n, sizeof(chunk));
    if (!std::cin.read(chunk, static_cast<std::streamsize>(take))) return false;
    out.append(chunk, take);
    n -= take;
  }
  return std::cin.get() == '\n';
}

} // namespace

int main(int argc, char **argv) try {
  // stdin is a request/response pipe. File-sized read-ahead would
  // block a short PING while its producer waits for PONG.
  std::cin.tie(nullptr);

  if (argc != 1 && (argc != 2 || std::string_view(argv[1]) != "--server")) return 2;
  MetalOracleEngine engine;
  if (argc == 1) {
    std::cout << "metal_oracle: live Apple Silicon GPU ready (use --server)\n";
    return 0;
  }

  std::string line;
  while (std::getline(std::cin, line)) {
    if (line.empty()) continue;
    std::istringstream iss(line);
    std::string cmd;
    iss >> cmd;
    if ((cmd == "QUIT" || cmd == "PING" || cmd == "STATS") && !iss.eof()) return 1;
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
      if (!(iss >> fnName >> domainN >> pts >> tg >> srcBytes) || !iss.eof()) return 1;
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
      int mslVer;
      double floor;
      size_t srcBytes;
      if (!(iss >> kind >> dtStr >> fnName >> M >> N >> K >> seed >> auxA >> auxB
            >> chain >> tgX >> tgY >> gridX >> gridY >> mslVer >> floor >> srcBytes) || !iss.eof()) return 1;
      std::string src;
      if (!readExactBytes(srcBytes, src)) {
        std::cout << "ERR truncated TENSOR shader payload\n" << std::flush;
        return 1;
      }
      std::cout << engine.runTensor(kind, dtStr, fnName, M, N, K, seed, auxA, auxB,
                                    chain, tgX, tgY, gridX, gridY, mslVer, floor, src)
                << "\n" << std::flush;
      continue;
    }
    std::cout << "ERR unknown command: " << cmd << "\n" << std::flush;
  }
  return 0;
}
catch (const std::exception &err) { std::cerr << err.what() << "\n"; return 1; }
