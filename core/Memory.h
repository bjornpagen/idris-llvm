// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// 4-layer Perceus memory pass:
//   1. Borrow inference (parameter ownership promotion where non-escaping)
//   2. Perceus last-use analysis (exact DUP/DROP placement)
//   3. Uniqueness & FBIP reuse pairing (RESET + REUSE with unchangedMask)
//   4. Static .rodata promotion for pure non-promised constant cells
#ifndef IDR_MEMORY_H
#define IDR_MEMORY_H

#include "Layout.h"
#include "UOp.h"

#include <cstdint>
#include <string>

namespace idr {

struct MemoryStats {
  uint32_t borrowParams = 0;
  uint32_t dupsInserted = 0;
  uint32_t dropsInserted = 0;
  uint32_t resetsInserted = 0;
  uint32_t reusesPaired = 0;
  uint32_t staticPromoted = 0;
  std::string refusalError;
};

MemoryStats runMemoryPass(UIRModule &mod, const LayoutTable &layouts);

} // namespace idr

#endif // IDR_MEMORY_H
