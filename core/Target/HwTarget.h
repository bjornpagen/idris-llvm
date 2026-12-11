// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Hardware microarchitecture descriptors mirroring UOp.TargetProofs.
// Drives DMP pointer-first cell layout, cache-line alignment, SIMD width,
// Metal 3.x SIMDgroup/tensor emission, and NVIDIA Ampere sm_86 PTX emission.
#ifndef IDR_TARGET_HWTARGET_H
#define IDR_TARGET_HWTARGET_H

#include <cstdint>
#include <optional>
#include <string>
#include <string_view>

namespace idr {

enum class BackendKind : uint8_t {
  LLVM = 0,
  Metal = 1,
  PTX = 2,
};

enum class TargetId : uint8_t {
  Host = 0,
  AppleM6 = 1,
  Zen3 = 2,
  MetalM6 = 3,
  PtxSm86 = 4,
  Arm64Linux16K = 5,
  Arm64Linux4K = 6,
};

struct HwTarget {
  TargetId id = TargetId::Host;
  std::string_view name;
  BackendKind backend = BackendKind::LLVM;
  std::string_view triple;
  std::string_view cpu;
  std::string_view features;
  std::string_view dataLayout;
  uint32_t pageBytes = 16384;
  uint32_t cacheLineBytes = 128;
  uint32_t vectorBits = 128;
  uint32_t warpWidth = 1;
  uint32_t sharedMemBytes = 0;
  uint32_t mmaM = 0;
  uint32_t mmaN = 0;
  uint32_t mmaK = 0;
  uint32_t redZoneBytes = 128;
  bool hasDmp = false;
  bool hasFastBmi2 = false;
  bool hasFma = true;
  bool hasUnifiedMemory = false;
  bool hasAsyncCopy = false;
  bool isDarwin = false;
  bool prefer256BitVec = false;
};

// Return the canonical microarchitecture descriptor for a known TargetId.
HwTarget hwTargetFor(TargetId id);

// Parse a CLI target name ("host", "apple-host", "apple-m6", "zen3",
// "metal-m6", "metal", "ptx-sm86", "ptx", "rtx3090", "aarch64-linux-16k",
// "aarch64-linux-4k").
std::optional<TargetId> parseTargetId(std::string_view name);

// Canonical host target for the machine running the compiler (Apple Silicon
// M-series host with DMP pointer-first + 128B lines + 16K pages on macOS arm64).
HwTarget hostHwTarget();

// Human-readable multi-line microarchitecture summary.
std::string describeHwTarget(const HwTarget &t);

} // namespace idr

#endif // IDR_TARGET_HWTARGET_H
