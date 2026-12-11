// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Internal declarations shared between Opt/PropsTypes.cpp and Opt/PropsEffects.cpp.
#ifndef IDR_OPT_PROPS_INTERNAL_H
#define IDR_OPT_PROPS_INTERNAL_H

#include "Opt/GraphUtil.h"
#include "Props.h"

namespace idr::detail {

enum class TyPropKind : uint8_t { HasDrop, IsSend, CoveredPromise };

Interval widthInterval(Width w, Signedness s);
Interval defaultTyInterval(const Ty &t);
Interval joinIntervals(const Interval &a, const Interval &b);
Interval intersectIntervals(const Interval &a, const Interval &b);
Interval evalAluInterval(AluOp op, const Ty &resTy, std::span<const Interval> in);
bool evalTyProp(TyPropKind kind, const UIRModule &mod, const std::vector<bool> &sumVals, const Ty &root);
void runSumFixpoint(TyPropKind kind, const UIRModule &mod, std::vector<bool> &vals);

} // namespace idr::detail

#endif // IDR_OPT_PROPS_INTERNAL_H
