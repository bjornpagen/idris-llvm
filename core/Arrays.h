// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Read-only GPU kernel specification and admissibility extraction over UOp IR.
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

// Verify GPU kernel admissibility matching UOp.TargetProofs.gpuOpAllowed +
// UOp.TargetProofs.isGpuParamTy.
bool isFnGpuAdmissible(const FnGraph &fg);

// Read-only extraction of GPU-admissible kernels for Metal M6 and PTX sm_86.
std::vector<GpuKernelSpec> extractGpuKernels(const UIRModule &mod, const HwTarget &target);

} // namespace idr

#endif // IDR_ARRAYS_H
