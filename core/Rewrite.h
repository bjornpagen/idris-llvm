// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Scoped pure hash-consing CSE, algebraic simplification, constant folding,
// Miné difference-bound zone (DBM) guard elimination, switch folding, and
// effect-gated DCE over the closed 45-op UOp IR.
#ifndef IDR_REWRITE_H
#define IDR_REWRITE_H

#include "UOp.h"

#include <cstdint>

namespace idr {

struct RewriteStats {
  uint32_t folded = 0;
  uint32_t csed = 0;
  uint32_t guardsEliminated = 0;
  uint32_t switchesFolded = 0;
  uint32_t dced = 0;
};

RewriteStats rewriteFn(FnGraph &fg, const UIRModule *mod = nullptr);
RewriteStats rewriteModule(UIRModule &mod);

} // namespace idr

#endif // IDR_REWRITE_H
