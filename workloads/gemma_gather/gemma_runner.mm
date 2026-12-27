// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Compare strict binary32 GPU graphs against a scalar binary64 oracle and
// explicitly requested sharded CPU references. The Idris application is a
// standalone native executable. Its arrays never cross a foreign ABI.

#include "../../packages/device-hosts/Ml/MetalSession.h"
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
#include <string>
#include <vector>

namespace {

namespace ml = idris::ml;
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

template <typename T>
struct UnifiedArray {
  size_t count = 0;
  id<MTLBuffer> mtlBuf = nil;
  std::vector<T> cpu;
  void allocate(id<MTLDevice> dev, size_t n) {
    count = n;
    const size_t slots = std::max<size_t>(n, 1);
    if (!dev) { cpu.resize(slots); return; }
    mtlBuf = [dev newBufferWithLength:std::max<size_t>(16, slots * sizeof(T)) options:MTLResourceStorageModeShared];
    if (!mtlBuf) { std::cerr << "Metal shared allocation failed\n"; std::exit(111); }
  }
  T *data() { return mtlBuf ? static_cast<T *>(mtlBuf.contents) : cpu.data(); }
  const T *data() const { return mtlBuf ? static_cast<const T *>(mtlBuf.contents) : cpu.data(); }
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

bool validateIndicesBoundary(const UnifiedArray<uint32_t> &idx, int64_t M, uint64_t V, uint32_t &maxOut) {
  if (M < 0 || static_cast<size_t>(M) > idx.count) return false;
  maxOut = M ? *std::max_element(idx.data(), idx.data() + M) : 0;
  return M == 0 || (maxOut < V && maxOut <= INT32_MAX);
}

// These callbacks exercise the runtime and FP32 order independently of
// the native Idris main. Only the materialized case writes scratch rows.
struct Slice {
  const uint32_t *w;
  const float *ws;
  const uint32_t *idx;
  const uint32_t *p;
  const float *ps;
  float *y;
  int64_t n, words;
  float *tmp = nullptr;
};

static inline float lane(uint32_t w, int j, float scale) {
  return static_cast<float>(kE2M1LutF64[(w >> (4*j)) & 15u]) * scale;
}

template <bool materialize>
void shardRange(IdrisRtShard *, uint64_t begin, uint64_t end, void *vctx) {
  const auto &c = *static_cast<const Slice *>(vctx);
  const int64_t blocks = (c.words + 1) / 2;
  for (uint64_t m = begin; m < end; ++m) {
    const uint32_t *w = c.w + c.idx[m] * c.words;
    const float *ws = c.ws + c.idx[m] * blocks;
    if constexpr (materialize) {
      for (int64_t q = 0; q < c.words; ++q)
        for (int j = 0; j < 8; ++j)
          c.tmp[(m*c.words+q)*8+j] = lane(w[q],j,ws[q/2]);
    }
    for (int64_t n = 0; n < c.n; ++n) {
      float y = c.words == 0 ? +0.0f : -0.0f;
      for (int64_t q = 0; q < c.words; ++q) {
        float a[8];
        for (int j = 0; j < 8; ++j) {
          float x = materialize ? c.tmp[(m*c.words+q)*8+j] : lane(w[q],j,ws[q/2]);
          a[j] = x * lane(c.p[n*c.words+q],j,c.ps[n*blocks+q/2]);
        }
        y += ((a[0]+a[1])+(a[2]+a[3])) + ((a[4]+a[5])+(a[6]+a[7]));
      }
      c.y[m*c.n+n] = y;
    }
  }
}

struct MetalInputs {
  id<MTLDevice> dev;
  id<MTLCommandQueue> queue;
  std::filesystem::path plans;
  std::ifstream &pins;
};

struct MetalKernels {
  id<MTLCommandQueue> queue;
  ml::MetalSession fused, project;
  std::optional<ml::MetalSession> dequant;
};

[[noreturn]] void metalFailure(const std::string &message) {
  std::cerr << "FATAL: " << message << "\n";
  std::exit(2);
}

MetalKernels prepareMetal(const MetalInputs &mk, const UnifiedArray<uint32_t> &idx,
                          int64_t V, int64_t M, int64_t N, int64_t nWords) {
  const auto shape = std::to_string(V) + "_" + std::to_string(M) + "_" +
                     std::to_string(N) + "_" + std::to_string(nWords);
  double ms = 0;
  auto prepare = [&](const std::string &entry, const UnifiedArray<uint32_t> *indices) {
    const auto key = shape + "_" + entry;
    std::string name, expected;
    if (!(mk.pins >> name >> expected) || name != key) metalFailure("missing pin for " + key);
    auto plan = ml::readPlan(mk.plans / (key + ".gpup"), expected);
    if (!plan) metalFailure(ml::formatError(plan.error()));
    if (plan->profile() != ml::Profile::M2Max || plan->kernels().size() != 1)
      metalFailure("expected one M2 Max kernel for " + key);
    const auto &kernel = plan->kernels().front();
    if (plan->program(kernel).entry != entry || plan->program(kernel).numeric != 0)
      metalFailure("expected strict binary32 for " + entry);
    if (indices) {
      const auto *arg = kernel.bindings.size() > 2 ?
          std::get_if<ml::BufferArg>(&kernel.bindings[2].payload) : nullptr;
      if (!arg) metalFailure("missing index argument");
      const auto &view = plan->views()[arg->view_idx];
      if (view.dtype != ml::DType::I32 || !plan->hasIndexLaw(view.alloc_idx) ||
          !plan->validPayload(view.alloc_idx, {reinterpret_cast<const uint8_t *>(indices->data()),
                                               indices->count * sizeof(uint32_t)}))
        metalFailure("invalid or unproved I32 gather indices for " + key);
    }
    auto session = ml::MetalSession::create(std::move(*plan));
    if (!session) metalFailure(ml::formatError(session.error()));
    if (session->deviceInfo().registry_id != mk.dev.registryID) metalFailure("device mismatch");
    auto ready = session->prepare();
    if (!ready) metalFailure(ml::formatError(ready.error()));
    auto info = session->pipelineInfo(0);
    if (!info || info->max_total_threads_per_threadgroup < 256) metalFailure("invalid pipeline: " + entry);
    if (!info->compiler_warnings.empty()) metalFailure(entry + ": " + info->compiler_warnings);
    ms += ready->compile_ms;
    return std::move(*session);
  };
  MetalKernels ops{mk.queue, prepare("gemma_gather_proj_fused", &idx),
                   prepare("gemma_project_from_temp", nullptr), std::nullopt};
  if (nWords) ops.dequant.emplace(prepare("gemma_dequant_gather", &idx));
  const auto fused = ops.fused.pipelineInfo(0);
  std::cout << "shape=" << shape << " compile_and_pso_ms=" << std::fixed << std::setprecision(2) << ms
            << " fused_simd_width=" << fused->thread_execution_width
            << " fused_max_tg_threads=" << fused->max_total_threads_per_threadgroup
            << " fused_static_tg_mem_bytes=" << fused->static_threadgroup_memory_length
            << " proj_max_tg_threads=" << ops.project.pipelineInfo(0)->max_total_threads_per_threadgroup;
  if (ops.dequant) std::cout << " dequant_max_tg_threads=" << ops.dequant->pipelineInfo(0)->max_total_threads_per_threadgroup;
  std::cout << "\n";
  return ops;
}

struct MetalDispatchTime {
  double gpuUs = 0.0;
  double wallUs = 0.0;
};

MetalDispatchTime dispatchProjection(
    const MetalKernels &mk,
    id<MTLBuffer> wPacked, id<MTLBuffer> wScale, id<MTLBuffer> idxBuf,
    id<MTLBuffer> tmpBuf, id<MTLBuffer> pPacked, id<MTLBuffer> pScale, id<MTLBuffer> yOut,
    int64_t M, int64_t N, int64_t nWords) {
  if (!M || !N) return {0.0, 0.0};
  int64_t blocks = (nWords + 1) / 2;
  auto need = [](id<MTLBuffer> buffer, size_t words) {
    if (!buffer || words > buffer.length / 4) {
      std::cerr << "invalid projection backing\n";
      std::exit(1);
    }
  };
  need(idxBuf, M);
  need(yOut, M * N);
  need(pPacked, N * nWords);
  need(pScale, N * blocks);
  const auto *rows = static_cast<const int32_t *>(idxBuf.contents);
  auto [lo,hi] = std::minmax_element(rows,rows+M);
  if (*lo < 0) { std::cerr << "negative index\n"; std::exit(1); }
  size_t extent = static_cast<size_t>(*hi) + 1;
  need(wPacked, extent * nWords);
  need(wScale, extent * blocks);
  if (tmpBuf) need(tmpBuf,M * nWords * 8);
  @autoreleasepool {
    const auto w0 = Clock::now();
    id<MTLCommandBuffer> cb = [mk.queue commandBuffer];
    id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
    if (!enc) metalFailure("cannot create command encoder");
    auto encode = [&](const ml::MetalSession &session,
                      std::initializer_list<id<MTLBuffer>> args, int64_t width) {
      const auto i = static_cast<uint32_t>(args.size());
      const ml::ResolvedScalarArg scalars[] = {{i,M},{i+1,width},{i+2,nWords},{i+3,blocks}};
      auto launch = session.encodeChecked(enc, 0, std::span(args.begin(), args.size()), std::span(scalars),
          MTLSizeMake((width+15)/16,(M+15)/16,1), MTLSizeMake(16,16,1));
      if (!launch) metalFailure(ml::formatError(launch.error()));
    };
    if (tmpBuf) {
      if (nWords) {
        encode(*mk.dequant,{wPacked,wScale,idxBuf,tmpBuf},nWords*8);
        [enc memoryBarrierWithScope:MTLBarrierScopeBuffers];
      }
      encode(mk.project,{tmpBuf,pPacked,pScale,yOut},N);
    } else {
      encode(mk.fused,{wPacked,wScale,idxBuf,pPacked,pScale,yOut},N);
    }
    [enc endEncoding];
    [cb commit];
    [cb waitUntilCompleted];
    if (cb.status != MTLCommandBufferStatusCompleted) {
      std::cerr << "dispatch failed: " << (cb.error.localizedDescription.UTF8String ?: "unknown") << "\n";
      std::exit(2);
    }
    MetalDispatchTime out;
    if (!(cb.GPUStartTime > 0 && cb.GPUEndTime > cb.GPUStartTime)) metalFailure("invalid GPU timestamps");
    out.gpuUs = (cb.GPUEndTime - cb.GPUStartTime) * 1e6;
    out.wallUs = elapsedUs(w0, Clock::now());
    return out;
  }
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
  // Secondary FP64 error budget. The binary32 result must match bit for bit.
  const double uF32 = 5.960464477539063e-8; // 2^-24
  const double gamma = (6.0 + std::sqrt(static_cast<double>(std::max<int64_t>(1, nWords * 8)))) * uF32;
  for (int64_t i = 0; i < M * N; ++i) {
    const float g = got[i];
    const float r32 = ref.f32Exact[static_cast<size_t>(i)];
    const uint32_t gBits = std::bit_cast<uint32_t>(g);
    const uint32_t r32Bits = std::bit_cast<uint32_t>(r32);
    if (gBits != r32Bits || !std::isfinite(g)) {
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
                  << " exceeded FP64 error budget (" << err << " > " << tol
                  << "): got=" << g << " f64=" << r64 << " sumAbs=" << sAbs << "\n";
        std::exit(1);
      }
    }
  }
}

struct VerifiedProjection {
  UnifiedArray<float> result, scratch;
  std::optional<MetalKernels> kernels;
};

VerifiedProjection verifyCaseAcrossAllBackends(
    const char *caseName, const MetalInputs &mk,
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

  VerifiedProjection buffers;
  auto &[yOut, tmpBuf, kernels] = buffers;
  yOut.allocate(mk.dev, M * N);
  tmpBuf.allocate(mk.dev, M * nWords * 8);
  // A missing store must never inherit the correct bits from the previous run.
  auto check = [&](const std::string &label, auto run) {
    for (auto *buf : {&yOut, &tmpBuf})
      std::fill_n(buf->data(), buf->count, std::numeric_limits<float>::quiet_NaN());
    run();
    assertAllEqualExact(caseName, label.c_str(), yOut.data(), oracle, M, N, nWords);
  };
  Slice input{wPacked.data(), wScale.data(), idx.data(), pPacked.data(), pScale.data(),
              yOut.data(), N, nWords, tmpBuf.data()};
  for (int s = 0; s < 4; ++s) {
    auto width = std::to_string(shardCounts[s]) + "s";
    check("cpu_reference_fused_" + width, [&] {
      idris_rt_shard_dispatch_range(rts[s], M, shardRange<false>, &input);
    });
    check("cpu_reference_unfused_" + width, [&] {
      idris_rt_shard_dispatch_range(rts[s], M, shardRange<true>, &input);
    });
  }
  if (M && N) kernels.emplace(prepareMetal(mk, idx, V, M, N, nWords));
  for (bool materialize : {false, true})
    check(materialize ? "metal_unfused" : "metal_fused", [&] {
      if (kernels) dispatchProjection(*kernels, wPacked.mtlBuf, wScale.mtlBuf, idx.mtlBuf,
                         materialize ? tmpBuf.mtlBuf : nil, pPacked.mtlBuf,
                         pScale.mtlBuf, yOut.mtlBuf, M, N, nWords);
    });
  return buffers;
}

// ---------------------------------------------------------------------------
// 5. Stage Runners
// ---------------------------------------------------------------------------

void runStage1TwoRowProof(const MetalInputs &mk, IdrisRtShardRuntime *rts[4], const uint32_t shardCounts[4]) {
  std::cout << "\n=== STAGE 1: TWO-ROW NUMERICAL CHECK (M=2, N=3, H=16, V=4) ===\n";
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

  verifyCaseAcrossAllBackends("two_row", mk, rts, shardCounts,
                              wPacked, wScale, idx, pPacked, pScale, V, M, N, nWords);
  std::cout << "PASS two_row: FP64 oracle == CPU reference(1,2,4,8 shards, fused & unfused)"
            << " == Live Metal M2 Max (fused & unfused), 0 ULP, exact -0.0f signbits!\n";
}

void runStage2EdgeCaseMatrix(const MetalInputs &mk, IdrisRtShardRuntime *rts[4], const uint32_t shardCounts[4]) {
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
    std::cout << "PASS 2E OOB inputs {V, V+1, 0xFFFFFFFF} rejected at boundary (0 kernel dispatches, 0 OOB accesses)\n";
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

  Slice fctx{wPacked.data(), wScale.data(), idx.data(),
                     pPacked.data(), pScale.data(), yOut.data(), N, nWords};

  // Part A: 2 consecutive dispatches on the exact same persistent workers
  idris_rt_shard_dispatch_range(rt, static_cast<uint64_t>(M), shardRange<false>, &fctx);
  idris_rt_shard_dispatch_range(rt, static_cast<uint64_t>(M), shardRange<false>, &fctx);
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

  // Part B: 10,000 consecutive dispatches on those EXACT SAME persistent workers
  const uint64_t blocksBefore = totalHeapBlocksInUse();
  const uint64_t bytesBefore = totalHeapBytesInUse();
  const auto t10k0 = Clock::now();
  for (int it = 0; it < 10000; ++it) {
    idris_rt_shard_dispatch_range(rt, static_cast<uint64_t>(M), shardRange<false>, &fctx);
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
      st10k.scratch_peak_bytes != 0u || blocksAfter != blocksBefore || bytesAfter != bytesBefore) {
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
  std::cout << "PASS Stage 3 persistent shard lifecycle (zero respawns, zero net heap growth)\n";
}

void runStage4DiffusionGemmaBenchmarks(
    const MetalInputs &mk, IdrisRtShardRuntime *rts[4], const uint32_t shardCounts[4]) {
  std::cout << "\n=== STAGE 4: DIFFUSIONGEMMA SHAPE, SYNTHETIC DATA (STARTUP vs STEADY STATE) ===\n";
  // Real model dims: hidden_size=2816 (352 u32 words, 176 B_blk=16 scale blocks),
  // moe_intermediate_size=704, canvas_length=256 (plus M in {1, 16, 64, 256}),
  // V=16384 DRAM-resident table (33 MiB).
  const int64_t V = 16384;
  const int64_t H = 2816;
  const int64_t nWords = H / 8;  // 352
  const int64_t nBlks = H / 16;  // 176
  const int64_t N = 704;
  const int64_t maxM = 256;

  const auto tAlloc0 = Clock::now();
  UnifiedArray<uint32_t> wPacked, idx, pPacked;
  UnifiedArray<float> wScale, pScale;
  wPacked.allocate(mk.dev, V * nWords); // 23.07 MiB
  wScale.allocate(mk.dev, V * nBlks);   // 11.53 MiB
  idx.allocate(mk.dev, maxM);
  pPacked.allocate(mk.dev, N * nWords); // 0.99 MiB
  pScale.allocate(mk.dev, N * nBlks);   // 0.50 MiB

  uint64_t rng = 0x26BA4B2026ull;
  for (int64_t i = 0; i < V * nWords; ++i) wPacked.data()[i] = splitmix32(rng);
  for (int64_t i = 0; i < V * nBlks; ++i) {
    wScale.data()[i] = (static_cast<int>(splitmix32(rng) % 15) - 7) * 0.0625f;
  }
  for (int64_t i = 0; i < N * nWords; ++i) pPacked.data()[i] = splitmix32(rng);
  for (int64_t i = 0; i < N * nBlks; ++i) {
    pScale.data()[i] = (static_cast<int>(splitmix32(rng) % 15) - 7) * 0.0625f;
  }
  // Spread row indices across full 33 MiB table with realistic token repetition (~10%)
  for (int64_t m = 0; m < maxM; ++m) {
    idx.data()[m] = (m % 10 == 9) ? idx.data()[m - 1] : (splitmix32(rng) % static_cast<uint32_t>(V));
  }
  const auto tAlloc1 = Clock::now();
  std::cout << "startup_input_alloc_and_init_ms=" << std::fixed << std::setprecision(2)
            << (elapsedUs(tAlloc0, tAlloc1) / 1000.0)
            << " table_bytes=" << (V * nWords * 4 + V * nBlks * 4)
            << " (" << std::setprecision(2) << (static_cast<double>(V * nWords * 4 + V * nBlks * 4) / (1024.0 * 1024.0)) << " MiB)"
            << " proj_bytes=" << (N * nWords * 4 + N * nBlks * 4)
            << " (" << std::setprecision(2) << (static_cast<double>(N * nWords * 4 + N * nBlks * 4) / (1024.0 * 1024.0)) << " MiB)\n";

  for (int64_t M : {int64_t(1), int64_t(16), int64_t(64), int64_t(256)}) {
    auto [yOut, tmpBuf, kernels] = verifyCaseAcrossAllBackends("diffusiongemma", mk, rts, shardCounts,
        wPacked, wScale, idx, pPacked, pScale, V, M, N, nWords);
    std::cout << "PASS M=" << M << " N=" << N << " H=" << H << " outputs=" << M*N
              << " exact FP32 and FP64 budget, CPU 1/2/4/8 and Metal fused/unfused\n";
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
    std::cout << "logical_bytes: fused=" << bytesFused
              << " B, unfused_f32_tmp=" << bytesUnfused
              << " B (+tmp_f32_rw=" << tmpBytesF32RoundTrip
              << " B, +tmp_f16_rw_equiv=" << tmpBytesF16RoundTrip
              << " B), fused_temp_materialized=0 B, flops=" << std::fixed << std::setprecision(3) << (flops / 1e6) << " MFLOP\n";

    Slice fctx{wPacked.data(), wScale.data(), idx.data(),
                       pPacked.data(), pScale.data(), yOut.data(), N, nWords};
    Slice uctx{wPacked.data(), wScale.data(), idx.data(),
                         pPacked.data(), pScale.data(), yOut.data(), N, nWords, tmpBuf.data()};

    std::vector<double> fSamples(static_cast<size_t>(iters));
    std::vector<double> uSamples(static_cast<size_t>(iters));
    double cpu1FusedP50 = 0.0;
    for (int s = 0; s < 4; ++s) {
      for (int w = 0; w < warmup; ++w) {
        idris_rt_shard_dispatch_range(rts[s], static_cast<uint64_t>(M), shardRange<false>, &fctx);
      }
      const uint64_t hb0 = totalHeapBlocksInUse();
      for (int it = 0; it < iters; ++it) {
        const auto t0 = Clock::now();
        idris_rt_shard_dispatch_range(rts[s], static_cast<uint64_t>(M), shardRange<false>, &fctx);
        const auto t1 = Clock::now();
        fSamples[static_cast<size_t>(it)] = elapsedUs(t0, t1);
      }
      const uint64_t hb1 = totalHeapBlocksInUse();
      if (hb1 > hb0) {
        std::cerr << "FAIL: non-zero heap allocations in steady-state CPU reference fused loop (+"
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
        idris_rt_shard_dispatch_range(rts[s], static_cast<uint64_t>(M), shardRange<true>, &uctx);
      }
      const uint64_t uhb0 = totalHeapBlocksInUse();
      for (int it = 0; it < iters; ++it) {
        const auto t0 = Clock::now();
        idris_rt_shard_dispatch_range(rts[s], static_cast<uint64_t>(M), shardRange<true>, &uctx);
        const auto t1 = Clock::now();
        uSamples[static_cast<size_t>(it)] = elapsedUs(t0, t1);
      }
      const uint64_t uhb1 = totalHeapBlocksInUse();
      if (uhb1 > uhb0) {
        std::cerr << "FAIL: non-zero heap allocations in steady-state CPU reference unfused loop (+"
                  << (uhb1 - uhb0) << " blocks)\n";
        std::exit(1);
      }
      const double uP50 = percentile(uSamples, 0.50);
      const double uP99 = percentile(uSamples, 0.99);
      const double uGbs = (static_cast<double>(bytesUnfused) / 1e9) / (uP50 / 1e6);
      const double uGflops = (flops / 1e9) / (uP50 / 1e6);

      std::cout << "  cpu_reference_" << shardCounts[s] << "s_fused:   p50=" << std::setw(8) << std::setprecision(1) << fP50
                << " us  p99=" << std::setw(8) << fP99 << " us  scale=" << std::setprecision(2) << scale
                << "x  eff_GBs=" << std::setprecision(2) << fGbs
                << "  GFLOPs=" << std::setprecision(2) << fGflops << "  net_heap_blocks=0\n";
      std::cout << "  cpu_reference_" << shardCounts[s] << "s_unfused: p50=" << std::setw(8) << std::setprecision(1) << uP50
                << " us  p99=" << std::setw(8) << uP99 << " us  fused_vs_unfused=" << std::setprecision(2) << (uP50 / fP50)
                << "x  eff_GBs=" << std::setprecision(2) << uGbs
                << "  GFLOPs=" << std::setprecision(2) << uGflops << "  net_heap_blocks=0\n";
    }

    // Live Apple M2 Max Metal GPU (Fused AND Unfused)
    for (int w = 0; w < warmup; ++w) {
      (void)dispatchProjection(*kernels, wPacked.mtlBuf, wScale.mtlBuf, idx.mtlBuf, nil,
                               pPacked.mtlBuf, pScale.mtlBuf, yOut.mtlBuf, M, N, nWords);
    }
    std::vector<double> mgFusedGpu, mgFusedWall;
    mgFusedGpu.reserve(iters);
    mgFusedWall.reserve(iters);
    for (int it = 0; it < iters; ++it) {
      auto t = dispatchProjection(*kernels, wPacked.mtlBuf, wScale.mtlBuf, idx.mtlBuf, nil,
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
      (void)dispatchProjection(*kernels, wPacked.mtlBuf, wScale.mtlBuf, idx.mtlBuf, tmpBuf.mtlBuf,
                                 pPacked.mtlBuf, pScale.mtlBuf, yOut.mtlBuf, M, N, nWords);
    }
    std::vector<double> mgUnfGpu, mgUnfWall;
    mgUnfGpu.reserve(iters);
    mgUnfWall.reserve(iters);
    for (int it = 0; it < iters; ++it) {
      auto t = dispatchProjection(*kernels, wPacked.mtlBuf, wScale.mtlBuf, idx.mtlBuf, tmpBuf.mtlBuf,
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
  if (argc != 3) return 2;

  // Run pure-CPU 10,000-dispatch persistent shard lifecycle check BEFORE Metal.framework
  // initializes background GCD/XPC threads so `malloc_zone_statistics` measures our CPU
  // shard pool and reference with zero framework noise.
  runStage3PersistentShardLifecycle();

  std::cout << "\n=== STARTUP: LIVE METAL 4.0 COMPILE + PERSISTENT SHARD POOL OPEN ===\n";
  id<MTLDevice> dev = MTLCreateSystemDefaultDevice();
  const char *target = dev ? idrisMetalFacts(dev).target : nullptr;
  if (!target || std::strcmp(target, "metal-m2-max"))
    metalFailure("M2 Max qualification requires that exact GPU");
  std::ifstream pins(argv[2]);
  MetalInputs mk{dev, [dev newCommandQueue], argv[1], pins};
  if (!mk.queue || !pins) metalFailure("missing command queue or independent expectations");
  std::cout << "metal_device=\"" << [[mk.dev name] UTF8String] << "\"\n";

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
  std::string extra;
  if (pins >> extra || pins.bad()) metalFailure("unmatched or unreadable plan expectations");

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
  std::cout << "\nPASS M2 Max device and sharded references\n";
  return 0;
}
