// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Tail call marking (tailcc/musttail), TRMC destination-passing hole loop
// recognition, and non-tail call-cycle LIFO frame-stack planning.
#ifndef IDR_TAIL_H
#define IDR_TAIL_H

#include "Layout.h"
#include "UOp.h"

#include <cstdint>

namespace idr {

struct TailStats {
  uint32_t tailCallsMarked = 0;
  uint32_t trmcLoopsLowered = 0;
  uint32_t frameCyclesFound = 0;
  uint32_t frameOpsMarked = 0;
};

TailStats runTailAndFramePass(UIRModule &mod, const LayoutTable &layouts);

} // namespace idr

#endif // IDR_TAIL_H
