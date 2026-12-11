// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Closure defunctionalization: lowers Op::Lambda and Op::Apply into closed
// sum types and direct first-order dispatch functions (PhPreDefunc -> PhPostDefunc).
#ifndef IDR_DEFUNC_H
#define IDR_DEFUNC_H

#include "UOp.h"

#include <cstdint>

namespace idr {

struct DefuncStats {
  uint32_t lambdasLowered = 0;
  uint32_t appliesDispatched = 0;
  uint32_t sumsCreated = 0;
  uint32_t dispatchFnsCreated = 0;
};

DefuncStats defunctionalizeModule(UIRModule &mod);

} // namespace idr

#endif // IDR_DEFUNC_H
