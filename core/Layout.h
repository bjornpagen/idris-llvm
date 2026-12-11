// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Target-aware physical ADT layouts: zero-word atoms, niche-compressed sums,
// Apple Silicon DMP pointer-first field ordering, and cache-line alignment.
#ifndef IDR_LAYOUT_H
#define IDR_LAYOUT_H

#include "Target/HwTarget.h"
#include "UOp.h"

#include <cstdint>
#include <vector>

namespace idr {

enum class SumLayoutKind : uint8_t {
  ZeroWord = 0, // single empty constructor
  Single = 1,   // single constructor with fields (untagged)
  Niched = 2,   // 1 payload ctor + atom ctors encoded in pointer/word niches
  Tagged = 3,   // general tagged sum cell
};

struct FieldSlot {
  uint32_t logicalIdx = 0;
  uint32_t byteOffset = 0;
  uint32_t byteSize = 8;
  uint32_t align = 8;
  bool isDmpPtr = false;
  Ty ty;
};

struct CtorLayout {
  uint32_t ctorId = 0;
  uint32_t totalBytes = 8; // includes 8-byte idris_rt_header when heap-allocated
  uint32_t align = 8;
  uint32_t ptrFieldCount = 0;
  bool isAtom = false;
  std::vector<FieldSlot> fields; // in physical memory order (DMP pointers first)

  const FieldSlot *findLogicalField(uint32_t logicalIdx) const;
};

struct SumLayoutInfo {
  uint32_t sumId = 0;
  SumLayoutKind kind = SumLayoutKind::Tagged;
  Width tagWidth = Width::W32;
  uint32_t untaggedCtor = 0;
  uint32_t firstNiche = 0;
  uint32_t nicheCount = 0;
  uint32_t maxCellBytes = 8;
  std::vector<CtorLayout> ctors;

  const CtorLayout *findCtor(uint32_t ctorId) const;
};

struct LayoutTable {
  HwTarget target;
  std::vector<SumLayoutInfo> sums;

  const SumLayoutInfo *findSum(uint32_t sumId) const;
  uint32_t tySize(const Ty &t) const;
  uint32_t tyAlign(const Ty &t) const;
};

LayoutTable computeLayouts(const UIRModule &mod, const HwTarget &target);

} // namespace idr

#endif // IDR_LAYOUT_H
