// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Live Apple Metal GPU execution bridge using MTLResourceStorageModeShared
// zero-copy unified memory on Apple Silicon Macs.
#ifndef IDR_RUNTIME_METAL_H
#define IDR_RUNTIME_METAL_H

#include "UOp.h"

#include <cstddef>
#include <cstdint>
#include <span>
#include <string>
#include <string_view>

namespace idr {

struct MetalBufferArg {
  void *hostPtr = nullptr; // non-null for StorageModeShared device buffers
  size_t numBytes = 0;
  bool isScalar = false;
  uint64_t scalarBits = 0; // raw scalar payload bytes when isScalar == true
  uint32_t scalarBytes = 0;
};

struct MetalRunMetrics {
  double compileMs = 0.0;
  double gpuExecMs = 0.0;
  std::string deviceName;
  bool unifiedMemory = false;
};

bool isMetalAvailable();

// Compile MSL source via the system Metal driver, bind zero-copy unified
// buffers, dispatch (gridX,gridY,gridZ) threads with (tgX,tgY,tgZ) threadgroup
// geometry, wait for completion, and copy back/sync results in place.
Result<MetalRunMetrics> runMetalKernel(std::string_view mslSource,
                                       std::string_view kernelName,
                                       std::span<const MetalBufferArg> args,
                                       uint32_t gridX, uint32_t gridY, uint32_t gridZ,
                                       uint32_t tgX, uint32_t tgY, uint32_t tgZ);

} // namespace idr

#endif // IDR_RUNTIME_METAL_H
