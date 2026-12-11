// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Hardware backend contract tests: live Apple Metal GPU execution, NVIDIA PTX
// Ampere sm_86 emission, and AMD Zen 3 AVX2/FMA assembly verification.

#include "tests/TestHarness.h"

#include "Arrays.h"
#include "EmitLLVM.h"
#include "EmitMetal.h"
#include "EmitPTX.h"
#include "Layout.h"
#include "RuntimeMetal.h"
#include "Target/HwTarget.h"

#include <algorithm>
#include <bit>
#include <cmath>
#include <iostream>
#include <vector>

namespace idr::tst {

void testMetalGpuLive() {
  std::cout << "[4/7] Arrays/Rangeify + LIVE Apple Metal GPU tests...\n";
  const HwTarget metalTarget = hwTargetFor(TargetId::MetalM6);

  {
    UIRModule mod = buildSaxpyModule();
    ArraysResult ar = runArraysAndRangeify(mod, metalTarget);
    CHECK(ar.gpuKernelsExtracted == 1, "SAXPY must extract 1 GPU kernel");
    auto mRes = emitMetal(mod, ar.gpuKernels, metalTarget);
    CHECK(mRes.has_value(), "emitMetal(SAXPY) must succeed");
    if (mRes) {
      CHECK(mRes->mslSource.find("fma(") != std::string::npos, "SAXPY MSL must use fma()");
      if (isMetalAvailable()) {
        constexpr size_t N = 4096;
        const float alpha = 2.75f;
        std::vector<float> x(N), y(N), ref(N);
        for (size_t i = 0; i < N; ++i) {
          x[i] = static_cast<float>(i % 101) * 0.125f - 3.0f;
          y[i] = static_cast<float>(i % 73) * 0.25f + 1.0f;
          ref[i] = std::fma(alpha, x[i], y[i]);
        }
        uint64_t aBits = static_cast<uint64_t>(std::bit_cast<uint32_t>(alpha));
        uint64_t nBits = static_cast<uint64_t>(N);
        std::vector<MetalBufferArg> args = {
            {x.data(), x.size() * sizeof(float), false, 0, 0},
            {y.data(), y.size() * sizeof(float), false, 0, 0},
            {nullptr, 0, true, aBits, sizeof(float)},
            {nullptr, 0, true, nBits, sizeof(int64_t)},
        };
        auto run = runMetalKernel(mRes->mslSource, mRes->kernelNames[0], args, N, 1, 1, 256, 1, 1);
        CHECK(run.has_value(), "live Metal SAXPY must execute cleanly: " + (run ? "" : run.error()));
        if (run) {
          float maxErr = 0.0f;
          for (size_t i = 0; i < N; ++i) maxErr = std::max(maxErr, std::fabs(y[i] - ref[i]));
          CHECK(maxErr < 1e-5f, "live Metal SAXPY maxErr < 1e-5 (got " + std::to_string(maxErr) + ")");
          std::cout << "      Metal SAXPY (" << run->deviceName << "): " << run->gpuExecMs
                    << "ms, maxErr=" << maxErr << "\n";
        }
      }
    }
  }

  {
    UIRModule mod = buildReduceModule();
    ArraysResult ar = runArraysAndRangeify(mod, metalTarget);
    CHECK(ar.gpuKernelsExtracted == 1, "Reduce must extract 1 GPU kernel");
    auto mRes = emitMetal(mod, ar.gpuKernels, metalTarget);
    CHECK(mRes.has_value(), "emitMetal(Reduce) must succeed");
    if (mRes) {
      CHECK(mRes->mslSource.find("simd_sum(") != std::string::npos, "Reduce MSL must use simd_sum()");
      if (isMetalAvailable()) {
        constexpr size_t N = 4096;
        std::vector<float> x(N);
        float expected = 0.0f;
        for (size_t i = 0; i < N; ++i) {
          x[i] = static_cast<float>((i % 32) + 1) * 0.25f;
          expected += x[i];
        }
        std::vector<float> out(1, 0.0f);
        uint64_t nBits = static_cast<uint64_t>(N);
        std::vector<MetalBufferArg> args = {
            {x.data(), x.size() * sizeof(float), false, 0, 0},
            {out.data(), out.size() * sizeof(float), false, 0, 0},
            {nullptr, 0, true, nBits, sizeof(int64_t)},
        };
        auto run = runMetalKernel(mRes->mslSource, mRes->kernelNames[0], args, 256, 1, 1, 256, 1, 1);
        CHECK(run.has_value(), "live Metal Reduce must execute cleanly: " + (run ? "" : run.error()));
        if (run) {
          float err = std::fabs(out[0] - expected);
          CHECK(err < 1e-2f, "live Metal Reduce error < 1e-2 (got " + std::to_string(out[0]) +
                                 " vs " + std::to_string(expected) + ")");
          std::cout << "      Metal simd_sum (" << run->deviceName << "): " << run->gpuExecMs
                    << "ms, sum=" << out[0] << " (expected " << expected << ")\n";
        }
      }
    }
  }

  {
    UIRModule mod = buildGemmModule();
    ArraysResult ar = runArraysAndRangeify(mod, metalTarget);
    CHECK(ar.gpuKernelsExtracted == 1 && ar.gpuKernels[0].usesTensorMma,
          "GEMM must extract 1 tensor MMA GPU kernel");
    auto mRes = emitMetal(mod, ar.gpuKernels, metalTarget);
    CHECK(mRes.has_value(), "emitMetal(GEMM) must succeed");
    if (mRes) {
      CHECK(mRes->mslSource.find("simdgroup_float8x8") != std::string::npos,
            "GEMM MSL must use simdgroup_float8x8");
      CHECK(mRes->mslSource.find("simdgroup_multiply_accumulate") != std::string::npos,
            "GEMM MSL must use simdgroup_multiply_accumulate");
      if (isMetalAvailable()) {
        constexpr uint32_t M = 64, N = 64, K = 64;
        std::vector<float> A(static_cast<size_t>(M) * K);
        std::vector<float> B(static_cast<size_t>(K) * N);
        std::vector<float> C(static_cast<size_t>(M) * N, 0.0f);
        std::vector<float> ref(static_cast<size_t>(M) * N, 0.0f);
        for (uint32_t i = 0; i < M; ++i)
          for (uint32_t k = 0; k < K; ++k)
            A[i * K + k] = static_cast<float>((i * 5 + k) % 11) * 0.25f - 1.0f;
        for (uint32_t k = 0; k < K; ++k)
          for (uint32_t j = 0; j < N; ++j)
            B[k * N + j] = static_cast<float>((k * 3 + j * 7) % 9) * 0.25f - 0.5f;
        for (uint32_t i = 0; i < M; ++i) {
          for (uint32_t j = 0; j < N; ++j) {
            float acc = 0.0f;
            for (uint32_t k = 0; k < K; ++k) acc += A[i * K + k] * B[k * N + j];
            ref[i * N + j] = acc;
          }
        }
        std::vector<MetalBufferArg> args = {
            {A.data(), A.size() * sizeof(float), false, 0, 0},
            {B.data(), B.size() * sizeof(float), false, 0, 0},
            {C.data(), C.size() * sizeof(float), false, 0, 0},
            {nullptr, 0, true, M, sizeof(int64_t)},
            {nullptr, 0, true, N, sizeof(int64_t)},
            {nullptr, 0, true, K, sizeof(int64_t)},
        };
        const uint32_t numTgX = (N + 7u) / 8u, numTgY = (M + 7u) / 8u;
        auto run = runMetalKernel(mRes->mslSource, mRes->kernelNames[0], args,
                                  numTgX * 32u, numTgY, 1, 32, 1, 1);
        CHECK(run.has_value(), "live Metal GEMM must execute cleanly: " + (run ? "" : run.error()));
        if (run) {
          float maxErr = 0.0f;
          for (size_t idx = 0; idx < C.size(); ++idx)
            maxErr = std::max(maxErr, std::fabs(C[idx] - ref[idx]));
          CHECK(maxErr < 1e-3f,
                "live Metal 64x64 GEMM maxErr < 1e-3 (got " + std::to_string(maxErr) + ")");
          std::cout << "      Metal 64x64 GEMM (" << run->deviceName << "): " << run->gpuExecMs
                    << "ms, maxErr=" << maxErr << "\n";
        }
      }
    }
  }
}

void testNvidiaPtxAmpere() {
  std::cout << "[5/7] NVIDIA PTX Ampere sm_86 codegen contracts...\n";
  const HwTarget ptxTarget = hwTargetFor(TargetId::PtxSm86);

  {
    UIRModule mod = buildSaxpyModule();
    ArraysResult ar = runArraysAndRangeify(mod, ptxTarget);
    auto pRes = emitPTX(mod, ar.gpuKernels, ptxTarget);
    CHECK(pRes.has_value(), "emitPTX(SAXPY) must succeed");
    if (pRes) {
      CHECK(pRes->ptxSource.find(".version 8.0") != std::string::npos, "PTX version 8.0");
      CHECK(pRes->ptxSource.find(".target sm_86") != std::string::npos, "PTX target sm_86");
      CHECK(pRes->ptxSource.find("fma.rn.f32") != std::string::npos, "SAXPY PTX uses fma.rn.f32");
    }
  }
  {
    UIRModule mod = buildReduceModule();
    ArraysResult ar = runArraysAndRangeify(mod, ptxTarget);
    auto pRes = emitPTX(mod, ar.gpuKernels, ptxTarget);
    CHECK(pRes.has_value(), "emitPTX(Reduce) must succeed");
    if (pRes) {
      CHECK(pRes->ptxSource.find("shfl.sync.bfly.b32") != std::string::npos,
            "Reduce PTX must use shfl.sync.bfly.b32 warp butterfly");
      CHECK(pRes->ptxSource.find("bar.sync") != std::string::npos,
            "Reduce PTX must synchronize shared memory with bar.sync");
    }
  }
  {
    UIRModule mod = buildGemmModule();
    ArraysResult ar = runArraysAndRangeify(mod, ptxTarget);
    auto pRes = emitPTX(mod, ar.gpuKernels, ptxTarget);
    CHECK(pRes.has_value(), "emitPTX(GEMM) must succeed");
    if (pRes) {
      CHECK(pRes->ptxSource.find("cp.async.ca.shared.global") != std::string::npos,
            "GEMM PTX must use cp.async.ca.shared.global");
      CHECK(pRes->ptxSource.find("mma.sync.aligned.m16n8k16") != std::string::npos,
            "GEMM PTX must use Tensor Core mma.sync.aligned.m16n8k16");
    }
  }
}

void testAmdZen3Codegen() {
  std::cout << "[6/7] AMD Zen 3 x86-64 AVX2/FMA (zero AVX-512 zmm) contracts...\n";
  const HwTarget zen3 = hwTargetFor(TargetId::Zen3);
  UIRModule mod = buildSaxpyModule();
  runArraysAndRangeify(mod, zen3);
  LayoutTable lt = computeLayouts(mod, zen3);

  LlvmEmitOptions opts;
  opts.target = zen3;
  opts.optimize = true;
  opts.emitAsm = true;
  opts.emitObject = false;
  opts.programName = "zen3_saxpy";

  auto res = emitLLVM(mod, lt, opts);
  CHECK(res.has_value(), "emitLLVM(Zen3) must succeed: " + (res ? "" : res.error()));
  if (res) {
    CHECK(res->llvmIr.find("znver3") != std::string::npos, "Zen 3 IR must target znver3");
    CHECK(res->llvmIr.find("\"prefer-vector-width\"=\"256\"") != std::string::npos,
          "Zen 3 IR must set prefer-vector-width=256");
    CHECK(res->llvmIr.find("x86_64-unknown-linux-gnu") != std::string::npos,
          "Zen 3 IR must carry x86_64-unknown-linux-gnu triple");
    const bool hasYmmOrFma = (res->asmText.find("%ymm") != std::string::npos) ||
                             (res->asmText.find("vfmadd") != std::string::npos);
    CHECK(hasYmmOrFma, "Zen 3 assembly must emit AVX2 ymm / vfmadd instructions");
    CHECK(res->asmText.find("%zmm") == std::string::npos,
          "Zen 3 assembly must contain ZERO AVX-512 zmm registers");
  }
}

} // namespace idr::tst
