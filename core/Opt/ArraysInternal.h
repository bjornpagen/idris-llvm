// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Internal helpers shared between Opt/ArraysFuse.cpp and Opt/Rangeify.cpp.
#ifndef IDR_OPT_ARRAYS_INTERNAL_H
#define IDR_OPT_ARRAYS_INTERNAL_H

#include "Arrays.h"
#include "Opt/GraphUtil.h"

namespace idr::arr {

using namespace idr::gu;

uint32_t rangeNestingDepth(const FnGraph &fg, const UOpNode &nd);
std::optional<int64_t> constInt64(const FnGraph &fg, UOpId id);
bool fuseOnePullArray(FnGraph &fg, ArraysResult &res);
bool lowerOneArrayBuild(FnGraph &fg, ArraysResult &res);
void verifyLinearMoves(const FnGraph &fg, ArraysResult &res);

} // namespace idr::arr

#endif // IDR_OPT_ARRAYS_INTERNAL_H
