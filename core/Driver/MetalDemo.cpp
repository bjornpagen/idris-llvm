// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Live Apple Metal GPU execution harnesses for driver --run-metal demos.

#include "Driver/Cli.h"
#include "RuntimeMetal.h"

#include <algorithm>
#include <bit>
#include <cmath>
#include <iostream>
#include <vector>

namespace idr::drv {

namespace {

MetalBufferArg bufArg(std::vector<float> &v) { return {v.data(), v.size() * sizeof(float), false, 0, 0}; }
MetalBufferArg scalarArg(uint64_t bits, uint32_t bytes) { return {nullptr, 0, true, bits, bytes}; }

Result<void> runAndCheck(const MetalEmitResult &metalRes, const std::string &kname,
                         std::span<const MetalBufferArg> args, uint32_t gx, uint32_t gy, uint32_t tgx,
                         const std::vector<float> &got, const std::vector<float> &ref, float tol, const char *msg) {
  auto m = runMetalKernel(metalRes.mslSource, kname, args, gx, gy, 1u, tgx, 1u, 1u);
  if (!m) return std::unexpected(m.error());
  float maxErr = 0.0f;
  for (size_t i = 0; i < got.size(); ++i) maxErr = std::max(maxErr, std::fabs(got[i] - ref[i]));
  std::cerr << "[metal] device=" << m->deviceName << " kernel=" << kname
            << " compile=" << m->compileMs << "ms exec=" << m->gpuExecMs << "ms maxErr=" << maxErr << "\n";
  return (maxErr > tol) ? std::unexpected(msg) : Result<void>{};
}

} // namespace

Result<void> runLiveMetalDemo(DemoKind demo, const MetalEmitResult &metalRes) {
  if (!isMetalAvailable()) return std::unexpected("Metal GPU is not available on this machine");
  if (metalRes.kernelNames.empty()) return std::unexpected("no Metal kernels were emitted");
  const std::string &kname = metalRes.kernelNames[0];
  if (demo == DemoKind::GpuSaxpy) {
    constexpr uint32_t N = 4096;
    const float alpha = 2.5f;
    std::vector<float> x(N), y(N), ref(N);
    for (uint32_t i = 0; i < N; ++i) {
      x[i] = static_cast<float>(i % 97u) * 0.25f; y[i] = static_cast<float>(i % 53u) * 0.5f;
      ref[i] = std::fma(alpha, x[i], y[i]);
    }
    MetalBufferArg args[] = {bufArg(x), bufArg(y), scalarArg(std::bit_cast<uint32_t>(alpha), 4u), scalarArg(N, 8u)};
    return runAndCheck(metalRes, kname, args, N, 1u, 256u, y, ref, 1e-5f, "SAXPY Metal verification exceeded tolerance");
  }
  if (demo == DemoKind::GpuReduce) {
    constexpr uint32_t N = 4096;
    std::vector<float> x(N), out(1, 0.0f), ref(1, 0.0f);
    for (uint32_t i = 0; i < N; ++i) ref[0] += (x[i] = static_cast<float>((i % 16u) + 1u) * 0.25f);
    MetalBufferArg args[] = {bufArg(x), bufArg(out), scalarArg(N, 8u)};
    return runAndCheck(metalRes, kname, args, 256u, 1u, 256u, out, ref, 1e-2f, "Reduce Metal verification exceeded tolerance");
  }
  if (demo == DemoKind::GpuGemm) {
    constexpr uint32_t M = 64, N = 64, K = 64;
    std::vector<float> A(static_cast<size_t>(M) * K), B(static_cast<size_t>(K) * N);
    std::vector<float> C(static_cast<size_t>(M) * N, 0.0f), ref(static_cast<size_t>(M) * N, 0.0f);
    for (uint32_t i = 0; i < M; ++i)
      for (uint32_t k = 0; k < K; ++k) A[i * K + k] = static_cast<float>((i + k) % 7u) * 0.25f;
    for (uint32_t k = 0; k < K; ++k)
      for (uint32_t j = 0; j < N; ++j) B[k * N + j] = static_cast<float>((k * 3u + j) % 5u) * 0.5f;
    for (uint32_t i = 0; i < M; ++i)
      for (uint32_t j = 0; j < N; ++j)
        for (uint32_t k = 0; k < K; ++k) ref[i * N + j] += A[i * K + k] * B[k * N + j];
    MetalBufferArg args[] = {bufArg(A), bufArg(B), bufArg(C), scalarArg(M, 8u), scalarArg(N, 8u), scalarArg(K, 8u)};
    return runAndCheck(metalRes, kname, args, ((N + 7u) / 8u) * 32u, (M + 7u) / 8u, 32u, C, ref, 1e-3f,
                       "GEMM Metal verification exceeded tolerance");
  }
  return std::unexpected("--run-metal requires --demo=gpu_saxpy|gpu_reduce|gpu_gemm");
}

} // namespace idr::drv
