// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Unified native CPU (1/2/4/8 persistent shards via `libidris_rt_shard.a`) and
// live Apple M2 Max Metal 3.2 GPU verification & benchmark runner for the
// single-source Idris 2 quantized row-gather + fused projection workload.
//
// ZERO handwritten projection kernels exist in this file:
// - CPU calls the Idris-emitted ARM64 symbols linked from `gemma_gather_cpu.o`
//   (compiled by `idris-llvm --emit=obj` from `gemma_gather_kernels.uirm`,
//   lowered directly from `GemmaGather.idr -> gemma_gather.uirm`).
// - Metal compiles and dispatches `gemma_gather_metal.metal` (emitted by
//   `UOp.Emit.Metal.emitMetal` from that exact same `gemma_gather.uirm`) live
//   on the Apple M2 Max GPU via `Metal.framework` (`MTLLanguageVersion3_2` +
//   `MTLMathModeSafe`).
// - An independent scalar FP64 lookup-table oracle validates every element,
//   signed zero (`+0.0` vs `-0.0`), scale boundary, odd tail, duplicate, empty
//   shard, and fused == unfused bit identity.

#import <Foundation/Foundation.h>
#import <Metal/Metal.h>

#include "Shard.h"

#include <algorithm>
#include <bit>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <malloc/malloc.h>
#include <numeric>
#include <sstream>
#include <string>
#include <vector>

// Symbols emitted directly by `idris-llvm` from `GemmaGather.idr -> gemma_gather.uirm`:
extern "C" {
uint8_t gemma_gather_proj_fused_slice(
    const void *wPackedHdr, const void *wScaleHdr, const void *idxHdr,
    const void *pPackedHdr, const void *pScaleHdr, void *yOutHdr,
    int64_t rowOff, int64_t mCnt, int64_t nDimI, int64_t nDimNat,
    int64_t nWordsI, int64_t nWordsNat);

uint8_t gemma_dequant_gather_slice(
    const void *wPackedHdr, const void *wScaleHdr, const void *idxHdr,
    void *tmpHdr, int64_t rowOff, int64_t mCnt, int64_t nWordsI, int64_t nWordsNat);

uint8_t gemma_project_from_temp_slice(
    const void *tmpHdr, const void *pPackedHdr, const void *pScaleHdr,
    void *yOutHdr, int64_t rowOff, int64_t mCnt, int64_t nDimI, int64_t nDimNat,
    int64_t nWordsI, int64_t nWordsNat);

uint32_t scan_max_u32(
    const void *idxHdr, int64_t startIdx, int64_t count, uint32_t initMax);
}

namespace {

using Clock = std::chrono::steady_clock;

double elapsedUs(Clock::time_point t0, Clock::time_point t1) {
  return std::chrono::duration<double, std::micro>(t1 - t0).count();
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

uint64_t totalHeapBytesInUse() {
  malloc_statistics_t st{};
  malloc_zone_statistics(nullptr, &st);
  return static_cast<uint64_t>(st.size_in_use);
}

uint64_t totalHeapBlocksInUse() {
  malloc_statistics_t st{};
  malloc_zone_statistics(nullptr, &st);
  return static_cast<uint64_t>(st.blocks_in_use);
}

// Unified page-aligned buffer shared zero-copy between CPU (`TLArray 1` 8B header at
// `data() - 8`) and Apple Silicon Metal (`newBufferWithBytesNoCopy` at page-aligned `data()`).
template <typename T>
struct UnifiedArray {
  static constexpr size_t kPage = 16384u;
  void *rawAlloc = nullptr;
  T *elems = nullptr;
  size_t count = 0;
  size_t alignedPayloadBytes = 0;
  id<MTLBuffer> mtlBuf = nil;

  UnifiedArray() = default;
  UnifiedArray(const UnifiedArray &) = delete;
  UnifiedArray &operator=(const UnifiedArray &) = delete;
  UnifiedArray(UnifiedArray &&o) noexcept
      : rawAlloc(o.rawAlloc), elems(o.elems), count(o.count),
        alignedPayloadBytes(o.alignedPayloadBytes), mtlBuf(o.mtlBuf) {
    o.rawAlloc = nullptr;
    o.elems = nullptr;
    o.count = 0;
    o.alignedPayloadBytes = 0;
    o.mtlBuf = nil;
  }

  ~UnifiedArray() {
    mtlBuf = nil;
    if (rawAlloc) std::free(rawAlloc);
  }

  void allocate(id<MTLDevice> dev, size_t n) {
    mtlBuf = nil;
    if (rawAlloc) {
      std::free(rawAlloc);
      rawAlloc = nullptr;
    }
    count = n;
    const size_t rawPayload = std::max<size_t>(n * sizeof(T), sizeof(T));
    alignedPayloadBytes = ((rawPayload + kPage - 1u) / kPage) * kPage;
    const size_t totalBytes = kPage + alignedPayloadBytes;
    if (posix_memalign(&rawAlloc, kPage, totalBytes) != 0 || !rawAlloc) {
      std::cerr << "FATAL: posix_memalign failed for " << totalBytes << " bytes\n";
      std::exit(111);
    }
    std::memset(rawAlloc, 0, totalBytes);
    uint8_t *base = static_cast<uint8_t *>(rawAlloc);
    // Write `TLArray 1` 8-byte header [rc=1, tag=0] immediately before page-aligned payload.
    uint32_t hdr[2] = {1u, 0u};
    std::memcpy(base + kPage - 8u, hdr, 8u);
    elems = reinterpret_cast<T *>(base + kPage);
    if (dev) {
      mtlBuf = [dev newBufferWithBytesNoCopy:elems
                                      length:alignedPayloadBytes
                                     options:MTLResourceStorageModeShared
                                 deallocator:nil];
      if (!mtlBuf) {
        std::cerr << "FATAL: newBufferWithBytesNoCopy failed for " << alignedPayloadBytes << " bytes\n";
        std::exit(2);
      }
    }
  }

  // Pointer passed to Idris-emitted CPU kernels (`TLArray 1` expects 8-byte header).
  void *idrisHdr() { return reinterpret_cast<uint8_t *>(elems) - 8u; }
  const void *idrisHdr() const { return reinterpret_cast<const uint8_t *>(elems) - 8u; }
  T *data() { return elems; }
  const T *data() const { return elems; }
};

// ---------------------------------------------------------------------------
// 1. Completely Independent Scalar FP64 Lookup-Table Reference Oracle
//    (Independent algorithm from the pure-ALU bitwise decoder in Idris/UOp!)
// ---------------------------------------------------------------------------

static constexpr double kE2M1LutF64[16] = {
    +0.0, +0.5, +1.0, +1.5, +2.0, +3.0, +4.0, +6.0,
    -0.0, -0.5, -1.0, -1.5, -2.0, -3.0, -4.0, -6.0,
};

struct OracleOut {
  std::vector<double> f64;
  std::vector<double> sumAbsF64; // Higham dot-product condition numerator: sum_k |w_k * p_k|
  std::vector<float> f32Exact;   // Independent LUT FP32 reference for 0-ULP exact bit + signbit check
};

OracleOut oracleGemmaGatherProj(
    const uint32_t *wPacked, const float *wScale, const uint32_t *idx,
    const uint32_t *pPacked, const float *pScale,
    int64_t M, int64_t N, int64_t nWords) {
  OracleOut out;
  out.f64.resize(static_cast<size_t>(M * N), 0.0);
  out.sumAbsF64.resize(static_cast<size_t>(M * N), 0.0);
  out.f32Exact.resize(static_cast<size_t>(M * N), 0.0f);
  const int64_t nBlks = (nWords + 1) / 2;
  for (int64_t m = 0; m < M; ++m) {
    const uint64_t row = idx[m];
    const uint32_t *wRow = wPacked + row * static_cast<uint64_t>(nWords);
    const float *wsRow = wScale + row * static_cast<uint64_t>(nBlks);
    for (int64_t n = 0; n < N; ++n) {
      const uint32_t *pRow = pPacked + static_cast<uint64_t>(n) * static_cast<uint64_t>(nWords);
      const float *psRow = pScale + static_cast<uint64_t>(n) * static_cast<uint64_t>(nBlks);
      double acc64 = (nWords == 0) ? +0.0 : -0.0;
      double sumAbs = 0.0;
      float acc32 = (nWords == 0) ? +0.0f : -0.0f;
      for (int64_t kw = 0; kw < nWords; ++kw) {
        const int64_t blk = kw / 2;
        const uint32_t ww = wRow[kw];
        const uint32_t pw = pRow[kw];
        const double ws64 = static_cast<double>(wsRow[blk]);
        const double ps64 = static_cast<double>(psRow[blk]);
        const float ws32 = wsRow[blk];
        const float ps32 = psRow[blk];
        double p64[8];
        float p32[8];
        for (int j = 0; j < 8; ++j) {
          const uint32_t wn = (ww >> (4u * j)) & 15u;
          const uint32_t pn = (pw >> (4u * j)) & 15u;
          const double wv64 = kE2M1LutF64[wn] * ws64;
          const double pv64 = kE2M1LutF64[pn] * ps64;
          p64[j] = wv64 * pv64;
          sumAbs += std::abs(p64[j]);
          const float wv32 = static_cast<float>(kE2M1LutF64[wn]) * ws32;
          const float pv32 = static_cast<float>(kE2M1LutF64[pn]) * ps32;
          p32[j] = wv32 * pv32;
        }
        const double wSum64 = ((p64[0] + p64[1]) + (p64[2] + p64[3])) +
                              ((p64[4] + p64[5]) + (p64[6] + p64[7]));
        const float wSum32 = ((p32[0] + p32[1]) + (p32[2] + p32[3])) +
                             ((p32[4] + p32[5]) + (p32[6] + p32[7]));
        acc64 = acc64 + wSum64;
        acc32 = acc32 + wSum32;
      }
      out.f64[static_cast<size_t>(m * N + n)] = acc64;
      out.sumAbsF64[static_cast<size_t>(m * N + n)] = sumAbs;
      out.f32Exact[static_cast<size_t>(m * N + n)] = acc32;
    }
  }
  return out;
}

uint32_t f32UlpDiff(float a, float b) {
  if (std::isnan(a) || std::isnan(b)) return 0xFFFFFFFFu;
  const uint32_t ua = std::bit_cast<uint32_t>(a);
  const uint32_t ub = std::bit_cast<uint32_t>(b);
  if (ua == ub) return 0u;
  auto ordered = [](uint32_t u) -> uint32_t {
    return (u & 0x80000000u) ? ~u : (u | 0x80000000u);
  };
  const uint32_t oa = ordered(ua);
  const uint32_t ob = ordered(ub);
  return oa > ob ? (oa - ob) : (ob - oa);
}

// Validated boundary check calling the Idris-compiled `scan_max_u32`.
bool validateIndicesBoundary(const UnifiedArray<uint32_t> &idx, int64_t M, uint64_t V, uint32_t &maxOut) {
  if (M == 0) {
    maxOut = 0;
    return true;
  }
  maxOut = scan_max_u32(idx.idrisHdr(), 0, M, 0u);
  return (V > 0) && (static_cast<uint64_t>(maxOut) < V);
}

// ---------------------------------------------------------------------------
// 2. Persistent Multi-Shard Dispatch Contexts (Invoking Idris-Compiled Slices)
// ---------------------------------------------------------------------------

struct FusedSliceCtx {
  const void *wPackedHdr;
  const void *wScaleHdr;
  const void *idxHdr;
  const void *pPackedHdr;
  const void *pScaleHdr;
  void *yOutHdr;
  int64_t nDim;
  int64_t nWords;
};

void shardFusedRangeFn(IdrisRtShard * /*self*/, uint64_t begin, uint64_t end, void *vctx) {
  if (begin >= end) return;
  const auto *c = static_cast<const FusedSliceCtx *>(vctx);
  (void)gemma_gather_proj_fused_slice(
      c->wPackedHdr, c->wScaleHdr, c->idxHdr, c->pPackedHdr, c->pScaleHdr, c->yOutHdr,
      static_cast<int64_t>(begin), static_cast<int64_t>(end - begin),
      c->nDim, c->nDim, c->nWords, c->nWords);
}

struct UnfusedSliceCtx {
  const void *wPackedHdr;
  const void *wScaleHdr;
  const void *idxHdr;
  void *tmpHdr;
  const void *pPackedHdr;
  const void *pScaleHdr;
  void *yOutHdr;
  int64_t nDim;
  int64_t nWords;
};

void shardUnfusedRangeFn(IdrisRtShard * /*self*/, uint64_t begin, uint64_t end, void *vctx) {
  if (begin >= end) return;
  const auto *c = static_cast<const UnfusedSliceCtx *>(vctx);
  const int64_t off = static_cast<int64_t>(begin);
  const int64_t cnt = static_cast<int64_t>(end - begin);
  // Phase 1: materialize [cnt, H] dequantized temp slice
  (void)gemma_dequant_gather_slice(
      c->wPackedHdr, c->wScaleHdr, c->idxHdr, c->tmpHdr, off, cnt, c->nWords, c->nWords);
  // Phase 2: project materialized temp slice into Y[off..off+cnt, N]
  (void)gemma_project_from_temp_slice(
      c->tmpHdr, c->pPackedHdr, c->pScaleHdr, c->yOutHdr, off, cnt,
      c->nDim, c->nDim, c->nWords, c->nWords);
}

// ---------------------------------------------------------------------------
// 3. Live Apple M2 Max Metal 3.2 Compilation & Dispatch
// ---------------------------------------------------------------------------

struct MetalKernels {
  id<MTLDevice> dev = nil;
  id<MTLCommandQueue> queue = nil;
  id<MTLComputePipelineState> psoFused = nil;
  id<MTLComputePipelineState> psoDequant = nil;
  id<MTLComputePipelineState> psoProjTemp = nil;
  double compileAndPsoUs = 0.0;
};

MetalKernels compileEmittedMetal(const std::string &metalPath) {
  MetalKernels mk;
  mk.dev = MTLCreateSystemDefaultDevice();
  if (!mk.dev) {
    std::cerr << "FATAL: no Metal GPU device available on this host\n";
    std::exit(2);
  }
  mk.queue = [mk.dev newCommandQueue];
  if (!mk.queue) {
    std::cerr << "FATAL: failed to create MTLCommandQueue\n";
    std::exit(2);
  }

  std::ifstream ifs(metalPath);
  if (!ifs) {
    std::cerr << "FATAL: missing emitted Metal file: " << metalPath << "\n";
    std::exit(2);
  }
  std::ostringstream ss;
  ss << ifs.rdbuf();
  const std::string src = ss.str();

  const auto t0 = Clock::now();
  @autoreleasepool {
    MTLCompileOptions *opts = [[MTLCompileOptions alloc] init];
    if (@available(macOS 15.0, *)) {
      opts.languageVersion = MTLLanguageVersion3_2;
      opts.mathMode = MTLMathModeSafe; // Preserve strict IEEE-754 signed zeros & non-contracted mul+add!
    } else {
      opts.languageVersion = MTLLanguageVersion3_1;
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wdeprecated-declarations"
      opts.fastMathEnabled = NO;
#pragma clang diagnostic pop
    }

    NSError *err = nil;
    NSString *nsSrc = [[NSString alloc] initWithBytes:src.data()
                                               length:src.size()
                                             encoding:NSUTF8StringEncoding];
    id<MTLLibrary> lib = [mk.dev newLibraryWithSource:nsSrc options:opts error:&err];
    if (!lib) {
      std::cerr << "FATAL: Metal.framework compile failed: "
                << (err ? [[err localizedDescription] UTF8String] : "unknown") << "\n";
      std::exit(2);
    }
    if (err) {
      std::cerr << "FATAL: Metal.framework emitted compiler warning: "
                << [[err localizedDescription] UTF8String] << "\n";
      std::exit(2);
    }

    auto makePso = [&](const char *fnName) -> id<MTLComputePipelineState> {
      id<MTLFunction> fn = [lib newFunctionWithName:[NSString stringWithUTF8String:fnName]];
      if (!fn) {
        std::cerr << "FATAL: Metal function '" << fnName << "' not found in " << metalPath << "\n";
        std::exit(2);
      }
      NSError *pErr = nil;
      id<MTLComputePipelineState> pso = [mk.dev newComputePipelineStateWithFunction:fn error:&pErr];
      if (!pso || pErr) {
        std::cerr << "FATAL: PSO build failed for '" << fnName << "': "
                  << (pErr ? [[pErr localizedDescription] UTF8String] : "unknown") << "\n";
        std::exit(2);
      }
      return pso;
    };

    mk.psoFused = makePso("gemma_gather_proj_fused_metal");
    mk.psoDequant = makePso("gemma_dequant_gather_metal");
    mk.psoProjTemp = makePso("gemma_project_from_temp_metal");
  }
  const auto t1 = Clock::now();
  mk.compileAndPsoUs = elapsedUs(t0, t1);
  return mk;
}

struct MetalDispatchTime {
  double gpuUs = 0.0;
  double wallUs = 0.0;
};

MetalDispatchTime dispatchMetalFused(
    const MetalKernels &mk,
    id<MTLBuffer> wPacked, id<MTLBuffer> wScale, id<MTLBuffer> idxBuf,
    id<MTLBuffer> pPacked, id<MTLBuffer> pScale, id<MTLBuffer> yOut,
    int64_t M, int64_t N, int64_t nWords) {
  if (M <= 0 || N <= 0) return {0.0, 0.0};
  MetalDispatchTime out;
  @autoreleasepool {
    const auto w0 = Clock::now();
    id<MTLCommandBuffer> cb = [mk.queue commandBuffer];
    id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
    [enc setComputePipelineState:mk.psoFused];
    [enc setBuffer:wPacked offset:0 atIndex:0];
    [enc setBuffer:wScale  offset:0 atIndex:1];
    [enc setBuffer:idxBuf  offset:0 atIndex:2];
    [enc setBuffer:pPacked offset:0 atIndex:3];
    [enc setBuffer:pScale  offset:0 atIndex:4];
    [enc setBuffer:yOut    offset:0 atIndex:5];
    int64_t rowOff = 0;
    [enc setBytes:&rowOff length:sizeof(int64_t) atIndex:6];
    [enc setBytes:&M      length:sizeof(int64_t) atIndex:7];
    [enc setBytes:&N      length:sizeof(int64_t) atIndex:8];
    [enc setBytes:&N      length:sizeof(int64_t) atIndex:9];
    [enc setBytes:&nWords length:sizeof(int64_t) atIndex:10];
    [enc setBytes:&nWords length:sizeof(int64_t) atIndex:11];
    // 2D grid: gid2.x in [0, N), gid2.y in [0, M). Choose (32, 8) = 256 threads/TG for coalesced N.
    const NSUInteger tgX = std::min<NSUInteger>(32u, static_cast<NSUInteger>(N));
    const NSUInteger tgY = std::min<NSUInteger>(8u, static_cast<NSUInteger>(M));
    const MTLSize tgSize = MTLSizeMake(tgX, tgY, 1u);
    const MTLSize gridSize = MTLSizeMake(static_cast<NSUInteger>(N), static_cast<NSUInteger>(M), 1u);
    [enc dispatchThreads:gridSize threadsPerThreadgroup:tgSize];
    [enc endEncoding];
    [cb commit];
    [cb waitUntilCompleted];
    const auto w1 = Clock::now();
    if (cb.status != MTLCommandBufferStatusCompleted) {
      std::cerr << "FATAL: Metal fused dispatch failed status=" << static_cast<int>(cb.status) << "\n";
      std::exit(2);
    }
    out.gpuUs = (cb.GPUEndTime - cb.GPUStartTime) * 1e6;
    out.wallUs = elapsedUs(w0, w1);
  }
  return out;
}

MetalDispatchTime dispatchMetalUnfused(
    const MetalKernels &mk,
    id<MTLBuffer> wPacked, id<MTLBuffer> wScale, id<MTLBuffer> idxBuf,
    id<MTLBuffer> tmpBuf, id<MTLBuffer> pPacked, id<MTLBuffer> pScale, id<MTLBuffer> yOut,
    int64_t M, int64_t N, int64_t nWords) {
  if (M <= 0 || N <= 0) return {0.0, 0.0};
  MetalDispatchTime out;
  @autoreleasepool {
    const auto w0 = Clock::now();
    id<MTLCommandBuffer> cb = [mk.queue commandBuffer];
    id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
    int64_t rowOff = 0;
    // Pass 1: dequantize gathered rows into materialized [M, H] temp buffer
    if (nWords > 0) {
      [enc setComputePipelineState:mk.psoDequant];
      [enc setBuffer:wPacked offset:0 atIndex:0];
      [enc setBuffer:wScale  offset:0 atIndex:1];
      [enc setBuffer:idxBuf  offset:0 atIndex:2];
      [enc setBuffer:tmpBuf  offset:0 atIndex:3];
      [enc setBytes:&rowOff length:sizeof(int64_t) atIndex:4];
      [enc setBytes:&M      length:sizeof(int64_t) atIndex:5];
      [enc setBytes:&nWords length:sizeof(int64_t) atIndex:6];
      [enc setBytes:&nWords length:sizeof(int64_t) atIndex:7];
      const NSUInteger dTgX = std::min<NSUInteger>(32u, static_cast<NSUInteger>(nWords));
      const NSUInteger dTgY = std::min<NSUInteger>(8u, static_cast<NSUInteger>(M));
      [enc dispatchThreads:MTLSizeMake(static_cast<NSUInteger>(nWords), static_cast<NSUInteger>(M), 1u)
          threadsPerThreadgroup:MTLSizeMake(dTgX, dTgY, 1u)];
      [enc memoryBarrierWithScope:MTLBarrierScopeBuffers];
    }
    // Pass 2: project materialized [M, H] temp buffer into Y[M, N]
    [enc setComputePipelineState:mk.psoProjTemp];
    [enc setBuffer:tmpBuf  offset:0 atIndex:0];
    [enc setBuffer:pPacked offset:0 atIndex:1];
    [enc setBuffer:pScale  offset:0 atIndex:2];
    [enc setBuffer:yOut    offset:0 atIndex:3];
    [enc setBytes:&rowOff length:sizeof(int64_t) atIndex:4];
    [enc setBytes:&M      length:sizeof(int64_t) atIndex:5];
    [enc setBytes:&N      length:sizeof(int64_t) atIndex:6];
    [enc setBytes:&N      length:sizeof(int64_t) atIndex:7];
    [enc setBytes:&nWords length:sizeof(int64_t) atIndex:8];
    [enc setBytes:&nWords length:sizeof(int64_t) atIndex:9];
    const NSUInteger pTgX = std::min<NSUInteger>(32u, static_cast<NSUInteger>(N));
    const NSUInteger pTgY = std::min<NSUInteger>(8u, static_cast<NSUInteger>(M));
    [enc dispatchThreads:MTLSizeMake(static_cast<NSUInteger>(N), static_cast<NSUInteger>(M), 1u)
        threadsPerThreadgroup:MTLSizeMake(pTgX, pTgY, 1u)];
    [enc endEncoding];
    [cb commit];
    [cb waitUntilCompleted];
    const auto w1 = Clock::now();
    if (cb.status != MTLCommandBufferStatusCompleted) {
      std::cerr << "FATAL: Metal unfused dispatch failed status=" << static_cast<int>(cb.status) << "\n";
      std::exit(2);
    }
    out.gpuUs = (cb.GPUEndTime - cb.GPUStartTime) * 1e6;
    out.wallUs = elapsedUs(w0, w1);
  }
  return out;
}

// ---------------------------------------------------------------------------
// 4. Deterministic Test Generators & Exact Verification Helper
// ---------------------------------------------------------------------------

uint32_t splitmix32(uint64_t &state) {
  state += 0x9E3779B97F4A7C15ull;
  uint64_t z = state;
  z = (z ^ (z >> 30u)) * 0xBF58476D1CE4E5B9ull;
  z = (z ^ (z >> 27u)) * 0x94D049BB133111EBull;
  return static_cast<uint32_t>((z ^ (z >> 31u)) & 0xFFFFFFFFull);
}

void assertAllEqualExact(
    const char *caseName, const char *backendName,
    const float *got, const OracleOut &ref, int64_t M, int64_t N,
    int64_t nWords) {
  // Higham IEEE-754 binary32 dot-product bound against independent FP64 oracle:
  // unit roundoff u = 2^-24; allow (6 + sqrt(H)) * u * sum_k |w_k * p_k|.
  const double uF32 = 5.960464477539063e-8; // 2^-24
  const double gamma = (6.0 + std::sqrt(static_cast<double>(std::max<int64_t>(1, nWords * 8)))) * uF32;
  for (int64_t i = 0; i < M * N; ++i) {
    const float g = got[i];
    const float r32 = ref.f32Exact[static_cast<size_t>(i)];
    const uint32_t gBits = std::bit_cast<uint32_t>(g);
    const uint32_t r32Bits = std::bit_cast<uint32_t>(r32);
    if (gBits != r32Bits) {
      std::cerr << "FAIL [" << caseName << " / " << backendName << "] idx=" << i
                << " bit mismatch vs exact FP32 LUT oracle: got=" << g << " (0x" << std::hex << gBits
                << ") expected=" << r32 << " (0x" << r32Bits << std::dec << ")\n";
      std::exit(1);
    }
    const double r64 = ref.f64[static_cast<size_t>(i)];
    const double sAbs = ref.sumAbsF64[static_cast<size_t>(i)];
    if (sAbs == 0.0) {
      if (g != 0.0f || std::signbit(g) != std::signbit(r64)) {
        std::cerr << "FAIL [" << caseName << " / " << backendName << "] idx=" << i
                  << " signed-zero mismatch vs FP64 oracle: got=" << g
                  << " got_sign=" << std::signbit(g) << " ref_sign=" << std::signbit(r64) << "\n";
        std::exit(1);
      }
    } else {
      const double err = std::abs(static_cast<double>(g) - r64);
      const double tol = gamma * sAbs + 1e-37;
      if (err > tol) {
        std::cerr << "FAIL [" << caseName << " / " << backendName << "] idx=" << i
                  << " exceeded FP64 Higham bound (" << err << " > " << tol
                  << "): got=" << g << " f64=" << r64 << " sumAbs=" << sAbs << "\n";
        std::exit(1);
      }
    }
  }
}

void verifyCaseAcrossAllBackends(
    const char *caseName, const MetalKernels &mk,
    IdrisRtShardRuntime *rts[4], const uint32_t shardCounts[4],
    const UnifiedArray<uint32_t> &wPacked, const UnifiedArray<float> &wScale,
    const UnifiedArray<uint32_t> &idx, const UnifiedArray<uint32_t> &pPacked,
    const UnifiedArray<float> &pScale,
    int64_t V, int64_t M, int64_t N, int64_t nWords) {
  uint32_t maxIdx = 0;
  if (!validateIndicesBoundary(idx, M, static_cast<uint64_t>(V), maxIdx)) {
    std::cerr << "FAIL [" << caseName << "] unexpectedly rejected valid indices max=" << maxIdx
              << " V=" << V << "\n";
    std::exit(1);
  }
  const OracleOut oracle = oracleGemmaGatherProj(
      wPacked.data(), wScale.data(), idx.data(), pPacked.data(), pScale.data(), M, N, nWords);

  UnifiedArray<float> yOut, tmpBuf;
  yOut.allocate(mk.dev, static_cast<size_t>(std::max<int64_t>(1, M * N)));
  tmpBuf.allocate(mk.dev, static_cast<size_t>(std::max<int64_t>(1, M * nWords * 8)));

  const float kNaN = std::numeric_limits<float>::quiet_NaN();
  // 1. CPU 1/2/4/8 shards (Fused AND Unfused)
  for (int s = 0; s < 4; ++s) {
    std::fill_n(yOut.data(), static_cast<size_t>(M * N), kNaN);
    FusedSliceCtx fctx{wPacked.idrisHdr(), wScale.idrisHdr(), idx.idrisHdr(),
                       pPacked.idrisHdr(), pScale.idrisHdr(), yOut.idrisHdr(), N, nWords};
    idris_rt_shard_dispatch_range(rts[s], static_cast<uint64_t>(M), shardFusedRangeFn, &fctx);
    std::string lbl = "cpu_fused_" + std::to_string(shardCounts[s]) + "s";
    assertAllEqualExact(caseName, lbl.c_str(), yOut.data(), oracle, M, N, nWords);

    std::fill_n(yOut.data(), static_cast<size_t>(M * N), kNaN);
    std::fill_n(tmpBuf.data(), static_cast<size_t>(M * nWords * 8), kNaN);
    UnfusedSliceCtx uctx{wPacked.idrisHdr(), wScale.idrisHdr(), idx.idrisHdr(), tmpBuf.idrisHdr(),
                         pPacked.idrisHdr(), pScale.idrisHdr(), yOut.idrisHdr(), N, nWords};
    idris_rt_shard_dispatch_range(rts[s], static_cast<uint64_t>(M), shardUnfusedRangeFn, &uctx);
    std::string ulbl = "cpu_unfused_" + std::to_string(shardCounts[s]) + "s";
    assertAllEqualExact(caseName, ulbl.c_str(), yOut.data(), oracle, M, N, nWords);
  }

  // 2. Live Apple M2 Max Metal GPU (Fused AND Unfused)
  std::fill_n(yOut.data(), static_cast<size_t>(M * N), kNaN);
  (void)dispatchMetalFused(mk, wPacked.mtlBuf, wScale.mtlBuf, idx.mtlBuf,
                           pPacked.mtlBuf, pScale.mtlBuf, yOut.mtlBuf, M, N, nWords);
  assertAllEqualExact(caseName, "metal_fused", yOut.data(), oracle, M, N, nWords);

  std::fill_n(yOut.data(), static_cast<size_t>(M * N), kNaN);
  std::fill_n(tmpBuf.data(), static_cast<size_t>(M * nWords * 8), kNaN);
  (void)dispatchMetalUnfused(mk, wPacked.mtlBuf, wScale.mtlBuf, idx.mtlBuf, tmpBuf.mtlBuf,
                             pPacked.mtlBuf, pScale.mtlBuf, yOut.mtlBuf, M, N, nWords);
  assertAllEqualExact(caseName, "metal_unfused", yOut.data(), oracle, M, N, nWords);
}

// ---------------------------------------------------------------------------
// 5. Stage Runners
// ---------------------------------------------------------------------------

void runStage1TwoRowProof(const MetalKernels &mk, IdrisRtShardRuntime *rts[4], const uint32_t shardCounts[4]) {
  std::cout << "\n=== STAGE 1: PRIORITY #1 TWO-ROW SINGLE-SOURCE PROOF (M=2, N=3, H=16, V=4) ===\n";
  const int64_t V = 4, M = 2, N = 3, nWords = 2, nBlks = 1;
  UnifiedArray<uint32_t> wPacked, idx, pPacked;
  UnifiedArray<float> wScale, pScale;
  wPacked.allocate(mk.dev, V * nWords);
  wScale.allocate(mk.dev, V * nBlks);
  idx.allocate(mk.dev, M);
  pPacked.allocate(mk.dev, N * nWords);
  pScale.allocate(mk.dev, N * nBlks);

  for (int i = 0; i < V * nBlks; ++i) wScale.data()[i] = 1.0f;
  // Exact same inputs as GemmaGather.idr main + EvalF32:
  wPacked.data()[2] = 0x76543210u;
  wPacked.data()[3] = 0xFEDCBA98u;
  wScale.data()[1] = 1.5f;
  wPacked.data()[6] = 0x88888888u; // all -0.0
  wPacked.data()[7] = 0x88888888u;
  wScale.data()[3] = 1.0f;

  pPacked.data()[0] = 0x22222222u; pPacked.data()[1] = 0x22222222u; pScale.data()[0] = 1.0f;
  pPacked.data()[2] = 0x97654321u; pPacked.data()[3] = 0x12345678u; pScale.data()[1] = -0.5f;
  pPacked.data()[4] = 0x22222222u; pPacked.data()[5] = 0x22222222u; pScale.data()[2] = 2.0f;

  idx.data()[0] = 1u;
  idx.data()[1] = 3u;

  verifyCaseAcrossAllBackends("two_row_single_source", mk, rts, shardCounts,
                              wPacked, wScale, idx, pPacked, pScale, V, M, N, nWords);
  std::cout << "PASS two_row_single_source: FP64 oracle == CPU(1,2,4,8 shards, fused & unfused)"
            << " == Live Metal M2 Max (fused & unfused), 0 ULP, exact -0.0f signbits!\n";
}

void runStage2EdgeCaseMatrix(const MetalKernels &mk, IdrisRtShardRuntime *rts[4], const uint32_t shardCounts[4]) {
  std::cout << "\n=== STAGE 2: EXHAUSTIVE EDGE-CASE & ADVERSARIAL ORACLE MATRIX ===\n";

  // 2A. All 16x16 E2M1 code pairs (every single 4-bit code 0..15 against every other 0..15!)
  {
    const int64_t V = 16, M = 16, N = 16, nWords = 1, nBlks = 1;
    UnifiedArray<uint32_t> wPacked, idx, pPacked;
    UnifiedArray<float> wScale, pScale;
    wPacked.allocate(mk.dev, V * nWords);
    wScale.allocate(mk.dev, V * nBlks);
    idx.allocate(mk.dev, M);
    pPacked.allocate(mk.dev, N * nWords);
    pScale.allocate(mk.dev, N * nBlks);
    for (uint32_t c = 0; c < 16; ++c) {
      // Put code c in nibble 0, all other nibbles +0.0 or -0.0 so isolated product is tested!
      // Wait: if nibbles 1..7 are -0.0 (8) and P nibbles 1..7 are +1.0 (2), then nibble 0 controls sign!
      uint32_t wWord = c | 0x88888880u; // nibbles 1..7 = -0.0
      uint32_t pWord = c | 0x22222220u; // nibbles 1..7 = +1.0
      wPacked.data()[c] = wWord;
      pPacked.data()[c] = pWord;
      wScale.data()[c] = 1.0f;
      pScale.data()[c] = 1.0f;
      idx.data()[c] = c;
    }
    verifyCaseAcrossAllBackends("all_16x16_e2m1_codes_with_signed_zeros", mk, rts, shardCounts,
                                wPacked, wScale, idx, pPacked, pScale, V, M, N, nWords);
    std::cout << "PASS 2A all 16x16 E2M1 codes (0..15 incl. +0.0 & -0.0 signbit isolation)\n";
  }

  // 2B. Signed-zero & scale boundary matrix (0.0, -0.0, 1e-6, 1.0, -1.75, 64.0) + cross-block k=15->16, 31->32 + odd word tails!
  for (int64_t nWords : {int64_t(0), int64_t(1), int64_t(2), int64_t(3), int64_t(5)}) {
    const int64_t V = 8, M = 6, N = 6;
    const int64_t nBlks = (nWords + 1) / 2;
    const float scales[6] = {+0.0f, -0.0f, 1e-6f, 1.0f, -1.75f, 64.0f};
    UnifiedArray<uint32_t> wPacked, idx, pPacked;
    UnifiedArray<float> wScale, pScale;
    wPacked.allocate(mk.dev, static_cast<size_t>(std::max<int64_t>(1, V * nWords)));
    wScale.allocate(mk.dev, static_cast<size_t>(std::max<int64_t>(1, V * nBlks)));
    idx.allocate(mk.dev, M);
    pPacked.allocate(mk.dev, static_cast<size_t>(std::max<int64_t>(1, N * nWords)));
    pScale.allocate(mk.dev, static_cast<size_t>(std::max<int64_t>(1, N * nBlks)));

    uint64_t rng = 0xCAFEBABE0001ull + static_cast<uint64_t>(nWords);
    for (int64_t r = 0; r < V; ++r) {
      for (int64_t kw = 0; kw < nWords; ++kw) {
        if (r == 0) wPacked.data()[r * nWords + kw] = 0x88888888u; // all -0.0
        else if (r == 1) wPacked.data()[r * nWords + kw] = 0x00000000u; // all +0.0
        else if (r == 2) wPacked.data()[r * nWords + kw] = (kw == nWords - 1) ? 0x08888888u : 0x88888888u; // one +0.0 flips sign!
        else wPacked.data()[r * nWords + kw] = splitmix32(rng);
      }
      for (int64_t b = 0; b < nBlks; ++b) {
        wScale.data()[r * nBlks + b] = scales[(r + b) % 6];
      }
    }
    for (int64_t n = 0; n < N; ++n) {
      for (int64_t kw = 0; kw < nWords; ++kw) {
        if (n == 0) pPacked.data()[n * nWords + kw] = 0x22222222u; // all +1.0
        else if (n == 1) pPacked.data()[n * nWords + kw] = 0xAAAAAAAAu; // all -1.0
        else pPacked.data()[n * nWords + kw] = splitmix32(rng);
      }
      for (int64_t b = 0; b < nBlks; ++b) {
        pScale.data()[n * nBlks + b] = scales[(n * 2 + b) % 6];
      }
    }
    for (int64_t m = 0; m < M; ++m) idx.data()[m] = static_cast<uint32_t>(m);

    std::string nm = "scales_signed_zero_nWords" + std::to_string(nWords);
    verifyCaseAcrossAllBackends(nm.c_str(), mk, rts, shardCounts,
                                wPacked, wScale, idx, pPacked, pScale, V, M, N, nWords);
  }
  std::cout << "PASS 2B signed zeros (+0.0/-0.0), scales {0,-0,1e-6,1,-1.75,64}, cross-block (k=15->16,31->32), odd tails nWords={0,1,2,3,5}\n";

  // 2C. Odd tails (M in {0, 1, 3, 7, 13, 17, 129}, N in {1, 5, 17, 63}), empty shards, duplicates!
  const std::vector<std::pair<int64_t, int64_t>> oddShapes = {
      {0, 17}, {1, 1}, {1, 63}, {3, 5}, {7, 17}, {13, 63}, {17, 5}, {129, 63}
  };
  for (auto [M, N] : oddShapes) {
    const int64_t V = 32, nWords = 5, nBlks = 3; // H = 40 (odd packed word tail!)
    UnifiedArray<uint32_t> wPacked, idx, pPacked;
    UnifiedArray<float> wScale, pScale;
    wPacked.allocate(mk.dev, V * nWords);
    wScale.allocate(mk.dev, V * nBlks);
    idx.allocate(mk.dev, static_cast<size_t>(std::max<int64_t>(1, M)));
    pPacked.allocate(mk.dev, N * nWords);
    pScale.allocate(mk.dev, N * nBlks);
    uint64_t rng = 0x123456789ABCull + static_cast<uint64_t>(M * 997 + N);
    for (int64_t i = 0; i < V * nWords; ++i) wPacked.data()[i] = splitmix32(rng);
    for (int64_t i = 0; i < V * nBlks; ++i) wScale.data()[i] = (static_cast<int>(splitmix32(rng) % 13) - 6) * 0.25f;
    for (int64_t i = 0; i < N * nWords; ++i) pPacked.data()[i] = splitmix32(rng);
    for (int64_t i = 0; i < N * nBlks; ++i) pScale.data()[i] = (static_cast<int>(splitmix32(rng) % 13) - 6) * 0.25f;
    for (int64_t m = 0; m < M; ++m) idx.data()[m] = splitmix32(rng) % static_cast<uint32_t>(V);

    std::string nm = "odd_M" + std::to_string(M) + "_N" + std::to_string(N);
    verifyCaseAcrossAllBackends(nm.c_str(), mk, rts, shardCounts,
                                wPacked, wScale, idx, pPacked, pScale, V, M, N, nWords);
  }
  std::cout << "PASS 2C odd tails M in {0,1,3,7,13,17,129} x N in {1,5,17,63} incl. empty shards (M=0,1,3 on 8 shards)\n";

  // 2D. Duplicate indices (idx = [5, 5, ..., 5], M = 65) concurrent read-only gather across all shards
  {
    const int64_t V = 16, M = 65, N = 37, nWords = 6, nBlks = 3;
    UnifiedArray<uint32_t> wPacked, idx, pPacked;
    UnifiedArray<float> wScale, pScale;
    wPacked.allocate(mk.dev, V * nWords);
    wScale.allocate(mk.dev, V * nBlks);
    idx.allocate(mk.dev, M);
    pPacked.allocate(mk.dev, N * nWords);
    pScale.allocate(mk.dev, N * nBlks);
    uint64_t rng = 0xD00D0001ull;
    for (int64_t i = 0; i < V * nWords; ++i) wPacked.data()[i] = splitmix32(rng);
    for (int64_t i = 0; i < V * nBlks; ++i) wScale.data()[i] = 0.5f + static_cast<float>(i % 5) * 0.25f;
    for (int64_t i = 0; i < N * nWords; ++i) pPacked.data()[i] = splitmix32(rng);
    for (int64_t i = 0; i < N * nBlks; ++i) pScale.data()[i] = -1.0f + static_cast<float>(i % 7) * 0.5f;
    for (int64_t m = 0; m < M; ++m) idx.data()[m] = 5u;

    verifyCaseAcrossAllBackends("duplicate_indices_all_5", mk, rts, shardCounts,
                                wPacked, wScale, idx, pPacked, pScale, V, M, N, nWords);
    std::cout << "PASS 2D duplicate indices idx=[5,5,...] (M=65) concurrent across 1/2/4/8 shards & Metal\n";
  }

  // 2E. Out-of-range inputs (V, V+1, 0xFFFFFFFF) cleanly rejected BEFORE dispatch!
  {
    const uint64_t V = 16;
    const uint32_t badVals[3] = {16u, 17u, 0xFFFFFFFFu};
    UnifiedArray<uint32_t> idx;
    idx.allocate(mk.dev, 8);
    for (int k = 0; k < 3; ++k) {
      for (int i = 0; i < 8; ++i) idx.data()[i] = static_cast<uint32_t>(i);
      idx.data()[5] = badVals[k];
      uint32_t maxSeen = 0;
      const bool ok = validateIndicesBoundary(idx, 8, V, maxSeen);
      if (ok || maxSeen != badVals[k]) {
        std::cerr << "FAIL 2E OOB index " << badVals[k] << " was not rejected (ok=" << ok
                  << " maxSeen=" << maxSeen << ")\n";
        std::exit(1);
      }
    }
    std::cout << "PASS 2E OOB inputs {V, V+1, 0xFFFFFFFF} rejected at boundary via Idris scan_max_u32 (0 kernel dispatches, 0 OOB accesses)\n";
  }
}

void runStage3PersistentShardLifecycle() {
  std::cout << "\n=== STAGE 3: PERSISTENT SHARD LIFECYCLE (2 DISPATCHES + 10,000 DISPATCHES, 8 SHARDS) ===\n";
  const int64_t V = 32, M = 16, N = 16, nWords = 4, nBlks = 2;
  UnifiedArray<uint32_t> wPacked, idx, pPacked;
  UnifiedArray<float> wScale, pScale, yOut;
  wPacked.allocate(nil, V * nWords);
  wScale.allocate(nil, V * nBlks);
  idx.allocate(nil, M);
  pPacked.allocate(nil, N * nWords);
  pScale.allocate(nil, N * nBlks);
  yOut.allocate(nil, M * N);
  uint64_t rng = 0x51A2D001ull;
  for (int64_t i = 0; i < V * nWords; ++i) wPacked.data()[i] = splitmix32(rng);
  for (int64_t i = 0; i < V * nBlks; ++i) wScale.data()[i] = 1.0f;
  for (int64_t i = 0; i < N * nWords; ++i) pPacked.data()[i] = splitmix32(rng);
  for (int64_t i = 0; i < N * nBlks; ++i) pScale.data()[i] = 1.0f;
  for (int64_t m = 0; m < M; ++m) idx.data()[m] = static_cast<uint32_t>(m % V);

  IdrisRtShardHooks hooks{};
  hooks.scratch_bytes = 65536u;
  const auto tOpen0 = Clock::now();
  IdrisRtShardRuntime *rt = idris_rt_shard_open(8u, &hooks);
  const auto tOpen1 = Clock::now();
  if (!rt) {
    std::cerr << "FATAL: idris_rt_shard_open(8) failed\n";
    std::exit(1);
  }

  FusedSliceCtx fctx{wPacked.idrisHdr(), wScale.idrisHdr(), idx.idrisHdr(),
                     pPacked.idrisHdr(), pScale.idrisHdr(), yOut.idrisHdr(), N, nWords};

  // Part A: 2 consecutive dispatches on the exact same persistent workers
  idris_rt_shard_dispatch_range(rt, static_cast<uint64_t>(M), shardFusedRangeFn, &fctx);
  idris_rt_shard_dispatch_range(rt, static_cast<uint64_t>(M), shardFusedRangeFn, &fctx);
  IdrisRtShardStats st2{};
  idris_rt_shard_stats(rt, &st2);
  std::cout << "after_2_dispatches: open_us=" << std::fixed << std::setprecision(1) << elapsedUs(tOpen0, tOpen1)
            << " worker_starts=" << st2.worker_starts
            << " dispatches=" << st2.dispatches
            << " scratch_allocs=" << st2.scratch_allocs
            << " scratch_peak_bytes=" << st2.scratch_peak_bytes
            << " shutdowns=" << st2.shutdowns << "\n";
  if (st2.worker_starts != 7u || st2.dispatches != 2u || st2.scratch_allocs != 0u ||
      st2.scratch_peak_bytes != 0u || st2.shutdowns != 0u) {
    std::cerr << "FAIL: unexpected stats after 2 dispatches\n";
    std::exit(1);
  }

  // Part B: 10,000 consecutive dispatches on those EXACT SAME persistent workers (0 allocs!)
  const uint64_t blocksBefore = totalHeapBlocksInUse();
  const uint64_t bytesBefore = totalHeapBytesInUse();
  const auto t10k0 = Clock::now();
  for (int it = 0; it < 10000; ++it) {
    idris_rt_shard_dispatch_range(rt, static_cast<uint64_t>(M), shardFusedRangeFn, &fctx);
  }
  const auto t10k1 = Clock::now();
  const uint64_t blocksAfter = totalHeapBlocksInUse();
  const uint64_t bytesAfter = totalHeapBytesInUse();

  IdrisRtShardStats st10k{};
  idris_rt_shard_stats(rt, &st10k);
  const double usPerDispatch = elapsedUs(t10k0, t10k1) / 10000.0;
  std::cout << "after_10002_dispatches: avg_us=" << std::fixed << std::setprecision(2) << usPerDispatch
            << " worker_starts=" << st10k.worker_starts
            << " dispatches=" << st10k.dispatches
            << " scratch_allocs=" << st10k.scratch_allocs
            << " scratch_peak_bytes=" << st10k.scratch_peak_bytes
            << " shutdowns=" << st10k.shutdowns
            << " heap_block_delta=" << static_cast<int64_t>(blocksAfter - blocksBefore)
            << " heap_byte_delta=" << static_cast<int64_t>(bytesAfter - bytesBefore) << "\n";
  if (st10k.worker_starts != 7u || st10k.dispatches != 10002u || st10k.scratch_allocs != 0u ||
      st10k.scratch_peak_bytes != 0u || blocksAfter != blocksBefore) {
    std::cerr << "FAIL: lifecycle invariant violated across 10,000 dispatches\n";
    std::exit(1);
  }

  IdrisRtShardStats finalSt{};
  idris_rt_shard_shutdown_with_stats(rt, nullptr, nullptr, &finalSt);
  std::cout << "after_shutdown: worker_starts=" << finalSt.worker_starts
            << " dispatches=" << finalSt.dispatches
            << " scratch_allocs=" << finalSt.scratch_allocs
            << " scratch_peak_bytes=" << finalSt.scratch_peak_bytes
            << " shutdowns=" << finalSt.shutdowns << "\n";
  if (finalSt.shutdowns != 1u || finalSt.worker_starts != 7u || finalSt.dispatches != 10002u) {
    std::cerr << "FAIL: shutdown stats mismatch\n";
    std::exit(1);
  }
  std::cout << "PASS Stage 3 persistent shard lifecycle (zero respawns, zero hot-path heap allocs)\n";
}

void runStage4DiffusionGemmaBenchmarks(
    const MetalKernels &mk, IdrisRtShardRuntime *rts[4], const uint32_t shardCounts[4]) {
  std::cout << "\n=== STAGE 4: REAL DIFFUSIONGEMMA-26B-A4B-IT BENCHMARKS (STARTUP vs STEADY STATE) ===\n";
  // Real model dims: hidden_size=2816 (352 u32 words, 176 B_blk=16 scale blocks),
  // moe_intermediate_size=704, canvas_length=256 (plus M in {1, 16, 64, 256}),
  // V=16384 DRAM-resident table (34.6 MiB > L2/SLC).
  const int64_t V = 16384;
  const int64_t H = 2816;
  const int64_t nWords = H / 8;  // 352
  const int64_t nBlks = H / 16;  // 176
  const int64_t N = 704;
  const int64_t maxM = 256;

  const auto tAlloc0 = Clock::now();
  UnifiedArray<uint32_t> wPacked, idx, pPacked;
  UnifiedArray<float> wScale, pScale, yOut, tmpBuf;
  wPacked.allocate(mk.dev, V * nWords); // 23.07 MiB
  wScale.allocate(mk.dev, V * nBlks);   // 11.53 MiB
  idx.allocate(mk.dev, maxM);
  pPacked.allocate(mk.dev, N * nWords); // 0.99 MiB
  pScale.allocate(mk.dev, N * nBlks);   // 0.50 MiB
  yOut.allocate(mk.dev, maxM * N);
  tmpBuf.allocate(mk.dev, maxM * H);    // 2.88 MiB FP32 temp (unfused baseline ONLY!)

  uint64_t rng = 0x26BA4B2026ull;
  for (int64_t i = 0; i < V * nWords; ++i) wPacked.data()[i] = splitmix32(rng);
  for (int64_t i = 0; i < V * nBlks; ++i) {
    wScale.data()[i] = (static_cast<int>(splitmix32(rng) % 15) - 7) * 0.0625f;
  }
  for (int64_t i = 0; i < N * nWords; ++i) pPacked.data()[i] = splitmix32(rng);
  for (int64_t i = 0; i < N * nBlks; ++i) {
    pScale.data()[i] = (static_cast<int>(splitmix32(rng) % 15) - 7) * 0.0625f;
  }
  // Spread row indices across full 34.6 MiB table with realistic token repetition (~10%)
  for (int64_t m = 0; m < maxM; ++m) {
    idx.data()[m] = (m % 10 == 9) ? idx.data()[m - 1] : (splitmix32(rng) % static_cast<uint32_t>(V));
  }
  const auto tAlloc1 = Clock::now();
  std::cout << "startup_buffer_alloc_and_init_ms=" << std::fixed << std::setprecision(2)
            << (elapsedUs(tAlloc0, tAlloc1) / 1000.0)
            << " table_bytes=" << (V * nWords * 4 + V * nBlks * 4)
            << " (" << std::setprecision(2) << (static_cast<double>(V * nWords * 4 + V * nBlks * 4) / (1024.0 * 1024.0)) << " MiB)"
            << " proj_bytes=" << (N * nWords * 4 + N * nBlks * 4)
            << " (" << std::setprecision(2) << (static_cast<double>(N * nWords * 4 + N * nBlks * 4) / (1024.0 * 1024.0)) << " MiB)\n";

  // Verify exact numerical correctness on full real canvas M=256, H=2816, N=704 BEFORE timing!
  {
    uint32_t maxIdx = 0;
    if (!validateIndicesBoundary(idx, maxM, static_cast<uint64_t>(V), maxIdx)) {
      std::cerr << "FAIL: Stage 4 valid indices rejected\n";
      std::exit(1);
    }
    const OracleOut oracle = oracleGemmaGatherProj(
        wPacked.data(), wScale.data(), idx.data(), pPacked.data(), pScale.data(), maxM, N, nWords);

    FusedSliceCtx fctx{wPacked.idrisHdr(), wScale.idrisHdr(), idx.idrisHdr(),
                       pPacked.idrisHdr(), pScale.idrisHdr(), yOut.idrisHdr(), N, nWords};
    idris_rt_shard_dispatch_range(rts[3], static_cast<uint64_t>(maxM), shardFusedRangeFn, &fctx);
    assertAllEqualExact("diffusiongemma_256x704x2816", "cpu_fused_8s", yOut.data(), oracle, maxM, N, nWords);

    UnfusedSliceCtx uctx{wPacked.idrisHdr(), wScale.idrisHdr(), idx.idrisHdr(), tmpBuf.idrisHdr(),
                         pPacked.idrisHdr(), pScale.idrisHdr(), yOut.idrisHdr(), N, nWords};
    idris_rt_shard_dispatch_range(rts[3], static_cast<uint64_t>(maxM), shardUnfusedRangeFn, &uctx);
    assertAllEqualExact("diffusiongemma_256x704x2816", "cpu_unfused_8s", yOut.data(), oracle, maxM, N, nWords);

    (void)dispatchMetalFused(mk, wPacked.mtlBuf, wScale.mtlBuf, idx.mtlBuf,
                             pPacked.mtlBuf, pScale.mtlBuf, yOut.mtlBuf, maxM, N, nWords);
    assertAllEqualExact("diffusiongemma_256x704x2816", "metal_fused", yOut.data(), oracle, maxM, N, nWords);

    (void)dispatchMetalUnfused(mk, wPacked.mtlBuf, wScale.mtlBuf, idx.mtlBuf, tmpBuf.mtlBuf,
                               pPacked.mtlBuf, pScale.mtlBuf, yOut.mtlBuf, maxM, N, nWords);
    assertAllEqualExact("diffusiongemma_256x704x2816", "metal_unfused", yOut.data(), oracle, maxM, N, nWords);

    std::cout << "PASS full-scale numerical check (M=256, N=704, H=2816, 180224 outputs): "
              << "0 ULP exact bit-identity across CPU 8s Fused == CPU 8s Unfused == Live Metal Fused == Live Metal Unfused (within FP64 Higham bound)\n";
  }

  // Steady-state benchmark sweep across M in {1, 16, 64, 256}
  for (int64_t M : {int64_t(1), int64_t(16), int64_t(64), int64_t(256)}) {
    const int warmup = (M <= 16) ? 10 : 5;
    const int iters = (M == 1) ? 100 : (M == 16 ? 40 : (M == 64 ? 25 : 15));

    const uint64_t bytesFused =
        static_cast<uint64_t>(M) * 4u +
        static_cast<uint64_t>(M) * static_cast<uint64_t>(nWords) * 4u +
        static_cast<uint64_t>(M) * static_cast<uint64_t>(nBlks) * 4u +
        static_cast<uint64_t>(N) * static_cast<uint64_t>(nWords) * 4u +
        static_cast<uint64_t>(N) * static_cast<uint64_t>(nBlks) * 4u +
        static_cast<uint64_t>(M) * static_cast<uint64_t>(N) * 4u;
    const uint64_t tmpBytesF32RoundTrip = 2ull * static_cast<uint64_t>(M) * static_cast<uint64_t>(H) * 4u;
    const uint64_t tmpBytesF16RoundTrip = 2ull * static_cast<uint64_t>(M) * static_cast<uint64_t>(H) * 2u;
    const uint64_t bytesUnfused = bytesFused + tmpBytesF32RoundTrip;
    const double flops = 2.0 * static_cast<double>(M) * static_cast<double>(N) * static_cast<double>(H);

    std::cout << "\n--- SHAPE M=" << M << " N=" << N << " H=" << H << " (V=" << V << ", iters=" << iters << ") ---\n";
    std::cout << "bytes_moved: fused=" << bytesFused
              << " B, unfused_f32_tmp=" << bytesUnfused
              << " B (+tmp_f32_rw=" << tmpBytesF32RoundTrip
              << " B, +tmp_f16_rw_equiv=" << tmpBytesF16RoundTrip
              << " B), fused_temp_materialized=0 B, flops=" << std::fixed << std::setprecision(3) << (flops / 1e6) << " MFLOP\n";

    FusedSliceCtx fctx{wPacked.idrisHdr(), wScale.idrisHdr(), idx.idrisHdr(),
                       pPacked.idrisHdr(), pScale.idrisHdr(), yOut.idrisHdr(), N, nWords};
    UnfusedSliceCtx uctx{wPacked.idrisHdr(), wScale.idrisHdr(), idx.idrisHdr(), tmpBuf.idrisHdr(),
                         pPacked.idrisHdr(), pScale.idrisHdr(), yOut.idrisHdr(), N, nWords};

    std::vector<double> fSamples(static_cast<size_t>(iters));
    std::vector<double> uSamples(static_cast<size_t>(iters));
    double cpu1FusedP50 = 0.0;
    for (int s = 0; s < 4; ++s) {
      for (int w = 0; w < warmup; ++w) {
        idris_rt_shard_dispatch_range(rts[s], static_cast<uint64_t>(M), shardFusedRangeFn, &fctx);
      }
      const uint64_t hb0 = totalHeapBlocksInUse();
      for (int it = 0; it < iters; ++it) {
        const auto t0 = Clock::now();
        idris_rt_shard_dispatch_range(rts[s], static_cast<uint64_t>(M), shardFusedRangeFn, &fctx);
        const auto t1 = Clock::now();
        fSamples[static_cast<size_t>(it)] = elapsedUs(t0, t1);
      }
      const uint64_t hb1 = totalHeapBlocksInUse();
      if (hb1 > hb0) {
        std::cerr << "FAIL: non-zero heap allocations in steady-state CPU fused loop (+"
                  << (hb1 - hb0) << " blocks)\n";
        std::exit(1);
      }
      const double fP50 = percentile(fSamples, 0.50);
      const double fP99 = percentile(fSamples, 0.99);
      if (s == 0) cpu1FusedP50 = fP50;
      const double fGbs = (static_cast<double>(bytesFused) / 1e9) / (fP50 / 1e6);
      const double fGflops = (flops / 1e9) / (fP50 / 1e6);
      const double scale = cpu1FusedP50 / fP50;

      for (int w = 0; w < warmup; ++w) {
        idris_rt_shard_dispatch_range(rts[s], static_cast<uint64_t>(M), shardUnfusedRangeFn, &uctx);
      }
      const uint64_t uhb0 = totalHeapBlocksInUse();
      for (int it = 0; it < iters; ++it) {
        const auto t0 = Clock::now();
        idris_rt_shard_dispatch_range(rts[s], static_cast<uint64_t>(M), shardUnfusedRangeFn, &uctx);
        const auto t1 = Clock::now();
        uSamples[static_cast<size_t>(it)] = elapsedUs(t0, t1);
      }
      const uint64_t uhb1 = totalHeapBlocksInUse();
      if (uhb1 > uhb0) {
        std::cerr << "FAIL: non-zero heap allocations in steady-state CPU unfused loop (+"
                  << (uhb1 - uhb0) << " blocks)\n";
        std::exit(1);
      }
      const double uP50 = percentile(uSamples, 0.50);
      const double uP99 = percentile(uSamples, 0.99);
      const double uGbs = (static_cast<double>(bytesUnfused) / 1e9) / (uP50 / 1e6);
      const double uGflops = (flops / 1e9) / (uP50 / 1e6);

      std::cout << "  cpu_" << shardCounts[s] << "s_fused:   p50=" << std::setw(8) << std::setprecision(1) << fP50
                << " us  p99=" << std::setw(8) << fP99 << " us  scale=" << std::setprecision(2) << scale
                << "x  eff_GBs=" << std::setprecision(2) << fGbs
                << "  GFLOPs=" << std::setprecision(2) << fGflops << "  hot_allocs=0\n";
      std::cout << "  cpu_" << shardCounts[s] << "s_unfused: p50=" << std::setw(8) << std::setprecision(1) << uP50
                << " us  p99=" << std::setw(8) << uP99 << " us  fused_vs_unfused=" << std::setprecision(2) << (uP50 / fP50)
                << "x  eff_GBs=" << std::setprecision(2) << uGbs
                << "  GFLOPs=" << std::setprecision(2) << uGflops << "  hot_allocs=0\n";
    }

    // Live Apple M2 Max Metal GPU (Fused AND Unfused)
    for (int w = 0; w < warmup; ++w) {
      (void)dispatchMetalFused(mk, wPacked.mtlBuf, wScale.mtlBuf, idx.mtlBuf,
                               pPacked.mtlBuf, pScale.mtlBuf, yOut.mtlBuf, M, N, nWords);
    }
    std::vector<double> mgFusedGpu, mgFusedWall;
    mgFusedGpu.reserve(iters);
    mgFusedWall.reserve(iters);
    for (int it = 0; it < iters; ++it) {
      auto t = dispatchMetalFused(mk, wPacked.mtlBuf, wScale.mtlBuf, idx.mtlBuf,
                                  pPacked.mtlBuf, pScale.mtlBuf, yOut.mtlBuf, M, N, nWords);
      mgFusedGpu.push_back(t.gpuUs);
      mgFusedWall.push_back(t.wallUs);
    }
    const double mfGpuP50 = percentile(mgFusedGpu, 0.50);
    const double mfGpuP99 = percentile(mgFusedGpu, 0.99);
    const double mfWallP50 = percentile(mgFusedWall, 0.50);
    const double mfWallP99 = percentile(mgFusedWall, 0.99);
    const double mfGbs = (static_cast<double>(bytesFused) / 1e9) / (mfGpuP50 / 1e6);
    const double mfGflops = (flops / 1e9) / (mfGpuP50 / 1e6);

    for (int w = 0; w < warmup; ++w) {
      (void)dispatchMetalUnfused(mk, wPacked.mtlBuf, wScale.mtlBuf, idx.mtlBuf, tmpBuf.mtlBuf,
                                 pPacked.mtlBuf, pScale.mtlBuf, yOut.mtlBuf, M, N, nWords);
    }
    std::vector<double> mgUnfGpu, mgUnfWall;
    mgUnfGpu.reserve(iters);
    mgUnfWall.reserve(iters);
    for (int it = 0; it < iters; ++it) {
      auto t = dispatchMetalUnfused(mk, wPacked.mtlBuf, wScale.mtlBuf, idx.mtlBuf, tmpBuf.mtlBuf,
                                    pPacked.mtlBuf, pScale.mtlBuf, yOut.mtlBuf, M, N, nWords);
      mgUnfGpu.push_back(t.gpuUs);
      mgUnfWall.push_back(t.wallUs);
    }
    const double muGpuP50 = percentile(mgUnfGpu, 0.50);
    const double muGpuP99 = percentile(mgUnfGpu, 0.99);
    const double muWallP50 = percentile(mgUnfWall, 0.50);
    const double muWallP99 = percentile(mgUnfWall, 0.99);
    const double muGbs = (static_cast<double>(bytesUnfused) / 1e9) / (muGpuP50 / 1e6);
    const double muGflops = (flops / 1e9) / (muGpuP50 / 1e6);

    std::cout << "  metal_fused:     gpu_p50=" << std::setw(7) << std::setprecision(1) << mfGpuP50
              << " us  gpu_p99=" << std::setw(7) << mfGpuP99
              << " us  wall_p50=" << std::setw(7) << mfWallP50
              << " us  wall_p99=" << std::setw(7) << mfWallP99
              << " us  eff_GBs=" << std::setprecision(2) << mfGbs
              << "  GFLOPs=" << std::setprecision(2) << mfGflops << "\n";
    std::cout << "  metal_unfused:   gpu_p50=" << std::setw(7) << std::setprecision(1) << muGpuP50
              << " us  gpu_p99=" << std::setw(7) << muGpuP99
              << " us  wall_p50=" << std::setw(7) << muWallP50
              << " us  wall_p99=" << std::setw(7) << muWallP99
              << " us  fused_vs_unfused_gpu=" << std::setprecision(2) << (muGpuP50 / mfGpuP50)
              << "x  eff_GBs=" << std::setprecision(2) << muGbs
              << "  GFLOPs=" << std::setprecision(2) << muGflops << "\n";
  }
}

} // namespace

int main(int argc, char **argv) {
  const std::string metalPath =
      (argc >= 2) ? argv[1] : "workloads/gemma_gather/build/gemma_gather_metal.metal";

  // Run pure-CPU 10,000-dispatch persistent shard lifecycle check BEFORE Metal.framework
  // initializes background GCD/XPC threads so `malloc_zone_statistics` measures our CPU
  // shard pool and Idris kernel with zero framework noise.
  runStage3PersistentShardLifecycle();

  std::cout << "\n=== STARTUP: LIVE METAL 3.2 COMPILE + PERSISTENT SHARD POOL OPEN ===\n";
  MetalKernels mk = compileEmittedMetal(metalPath);
  std::cout << "metal_device=\"" << [[mk.dev name] UTF8String] << "\""
            << " compile_and_pso_ms=" << std::fixed << std::setprecision(2) << (mk.compileAndPsoUs / 1000.0)
            << " fused_simd_width=" << mk.psoFused.threadExecutionWidth
            << " fused_max_tg_threads=" << mk.psoFused.maxTotalThreadsPerThreadgroup
            << " fused_static_tg_mem_bytes=" << mk.psoFused.staticThreadgroupMemoryLength
            << " dequant_max_tg_threads=" << mk.psoDequant.maxTotalThreadsPerThreadgroup
            << " proj_max_tg_threads=" << mk.psoProjTemp.maxTotalThreadsPerThreadgroup << "\n";

  const uint32_t shardCounts[4] = {1u, 2u, 4u, 8u};
  IdrisRtShardRuntime *rts[4] = {nullptr, nullptr, nullptr, nullptr};
  IdrisRtShardHooks hooks{};
  hooks.scratch_bytes = 65536u;
  for (int s = 0; s < 4; ++s) {
    const auto t0 = Clock::now();
    rts[s] = idris_rt_shard_open(shardCounts[s], &hooks);
    const auto t1 = Clock::now();
    if (!rts[s]) {
      std::cerr << "FATAL: idris_rt_shard_open(" << shardCounts[s] << ") failed\n";
      return 1;
    }
    IdrisRtShardStats st{};
    idris_rt_shard_stats(rts[s], &st);
    std::cout << "shard_open[" << shardCounts[s] << "]: startup_us=" << std::fixed << std::setprecision(1)
              << elapsedUs(t0, t1) << " worker_starts=" << st.worker_starts << "\n";
  }

  runStage1TwoRowProof(mk, rts, shardCounts);
  runStage2EdgeCaseMatrix(mk, rts, shardCounts);
  runStage4DiffusionGemmaBenchmarks(mk, rts, shardCounts);

  std::cout << "\n=== SHUTDOWN PERSISTENT SHARD POOLS ===\n";
  for (int s = 0; s < 4; ++s) {
    IdrisRtShardStats fin{};
    idris_rt_shard_shutdown_with_stats(rts[s], nullptr, nullptr, &fin);
    std::cout << "shard_shutdown[" << shardCounts[s] << "]: worker_starts=" << fin.worker_starts
              << " dispatches=" << fin.dispatches
              << " scratch_allocs=" << fin.scratch_allocs
              << " scratch_peak_bytes=" << fin.scratch_peak_bytes
              << " shutdowns=" << fin.shutdowns << "\n";
  }
  std::cout << "\nALL STAGES PASSED.\n";
  return 0;
}
