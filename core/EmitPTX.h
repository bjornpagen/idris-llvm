// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Direct NVIDIA PTX Ampere sm_86 (RTX 3090) backend for Rangeify UOp kernels:
// .version 8.0, .target sm_86, 32-thread warps, .shared .align 16, bar.sync 0,
// shfl.sync.bfly.b32, fma.rn, cp.async.ca.shared.global, and Tensor Core
// mma.sync.aligned.m16n8k16.
#ifndef IDR_EMIT_PTX_H
#define IDR_EMIT_PTX_H

#include "Arrays.h"
#include "Target/HwTarget.h"
#include "UOp.h"

#include <string>
#include <vector>

namespace idr {

struct PtxEmitResult {
  std::string ptxSource;
  std::vector<std::string> kernelNames;
};

Result<PtxEmitResult> emitPTX(const UIRModule &mod,
                              const std::vector<GpuKernelSpec> &kernels,
                              const HwTarget &target);

} // namespace idr

#endif // IDR_EMIT_PTX_H
