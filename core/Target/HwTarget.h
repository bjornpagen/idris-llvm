// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Hardware microarchitecture descriptors mirroring UOp.TargetProofs.
#ifndef IDR_TARGET_HWTARGET_H
#define IDR_TARGET_HWTARGET_H

#include <cstdint>
#include <optional>
#include <string>
#include <string_view>

namespace idr {

enum class BackendKind : uint8_t { LLVM = 0, Metal = 1, PTX = 2 };

enum class TargetId : uint8_t {
  Host = 0, AppleM6 = 1, Zen3 = 2, MetalM6 = 3, PtxSm86 = 4, Arm64Linux16K = 5, Arm64Linux4K = 6,
};

struct HwTarget {
  TargetId id = TargetId::Host;
  std::string_view name;
  BackendKind backend = BackendKind::LLVM;
  std::string_view triple, cpu, features, dataLayout;
  uint32_t pageBytes = 16384, cacheLineBytes = 128, vectorBits = 128, warpWidth = 1;
  uint32_t sharedMemBytes = 0, mmaM = 0, mmaN = 0, mmaK = 0, redZoneBytes = 128;
  bool hasDmp = false, hasFastBmi2 = false, hasFma = true, hasUnifiedMemory = false;
  bool hasAsyncCopy = false, isDarwin = false, prefer256BitVec = false;
};

HwTarget hwTargetFor(TargetId id);
std::optional<TargetId> parseTargetId(std::string_view name);
HwTarget hostHwTarget();
std::string describeHwTarget(const HwTarget &t);

} // namespace idr

#endif // IDR_TARGET_HWTARGET_H
