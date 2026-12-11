// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// LArray move algebra verification and 10-411 Rangeify tiling, fusion, and
// GPU kernel extraction over the closed 45-op UOp IR.
#ifndef IDR_ARRAYS_H
#define IDR_ARRAYS_H

#include "Target/HwTarget.h"
#include "UOp.h"

#include <cstdint>
#include <string>
#include <vector>

namespace idr {

struct GpuKernelParam {
  std::string name;
  Ty ty;
  bool isOutput = false;
  bool isReadOnly = false;
};

struct GpuKernelSpec {
  std::string name;
  std::string hostFnName;
  uint32_t gridX = 1;
  uint32_t gridY = 1;
  uint32_t gridZ = 1;
  uint32_t blockX = 32;
  uint32_t blockY = 1;
  uint32_t blockZ = 1;
  uint32_t sharedMemBytes = 0;
  bool usesTensorMma = false;
  bool usesAsyncCopy = false;
  bool usesWarpReduce = false;
  AcOp reduceOp = AcOp::Add;
  uint32_t mmaM = 0;
  uint32_t mmaN = 0;
  uint32_t mmaK = 0;
  std::vector<GpuKernelParam> params;
  FnGraph body;
};

struct ArraysResult {
  uint32_t arrayBuildsLowered = 0;
  uint32_t rangeLoopsTiled = 0;
  uint32_t gpuKernelsExtracted = 0;
  uint32_t larrayMovesVerified = 0;
  std::vector<GpuKernelSpec> gpuKernels;
};

// Verify GPU kernel admissibility matching UOp.TargetProofs.gpuOpAllowed +
// UOp.TargetProofs.isGpuParamTy.
bool isFnGpuAdmissible(const FnGraph &fg);

// Lower pull-arrays (Op::ArrayBuild), verify linear LArray move algebra,
// tile Op::Range/Op::Reduce loops for the active HwTarget, and extract
// GPU-admissible kernels for Metal M6 and NVIDIA Ampere sm_86.
ArraysResult runArraysAndRangeify(UIRModule &mod, const HwTarget &target);

} // namespace idr

#endif // IDR_ARRAYS_H
