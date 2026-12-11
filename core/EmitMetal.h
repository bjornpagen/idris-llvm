// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Direct Apple Metal Shading Language (MSL 3.2) backend for Rangeify UOp
// kernels: 32-wide SIMDgroups, simd_sum/simd_max, threadgroup SRAM,
// threadgroup_barrier, fma, and simdgroup_float8x8/half8x8 matrix multiply.
#ifndef IDR_EMIT_METAL_H
#define IDR_EMIT_METAL_H

#include "Arrays.h"
#include "Target/HwTarget.h"
#include "UOp.h"

#include <string>
#include <vector>

namespace idr {

struct MetalEmitResult {
  std::string mslSource;
  std::vector<std::string> kernelNames;
};

Result<MetalEmitResult> emitMetal(const UIRModule &mod,
                                  const std::vector<GpuKernelSpec> &kernels,
                                  const HwTarget &target);

} // namespace idr

#endif // IDR_EMIT_METAL_H
