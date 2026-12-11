// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Internal declarations shared between Opt/PropsTypes.cpp and Opt/PropsEffects.cpp.
#ifndef IDR_OPT_PROPS_INTERNAL_H
#define IDR_OPT_PROPS_INTERNAL_H

#include "Props.h"

#include <span>
#include <vector>

namespace idr::detail {

enum class TyPropKind : uint8_t { HasDrop, IsSend, CoveredPromise };

constexpr uint64_t propsWidthMask(Width w) {
  return w == Width::W8 ? 0xFFu : w == Width::W16 ? 0xFFFFu : w == Width::W32 ? 0xFFFFFFFFu : ~uint64_t{0};
}
constexpr int64_t propsToSignedI64(Width w, uint64_t raw) {
  const uint64_t u = raw & propsWidthMask(w);
  return w == Width::W8 ? static_cast<int8_t>(u) : w == Width::W16 ? static_cast<int16_t>(u)
       : w == Width::W32 ? static_cast<int32_t>(u) : static_cast<int64_t>(u);
}

Interval widthInterval(Width w, Signedness s);
Interval defaultTyInterval(const Ty &t);
Interval joinIntervals(const Interval &a, const Interval &b);
Interval intersectIntervals(const Interval &a, const Interval &b);
Interval evalAluInterval(AluOp op, const Ty &resTy, std::span<const Interval> in);
bool evalTyProp(TyPropKind kind, const UIRModule &mod, const std::vector<bool> &sumVals, const Ty &root);
void runSumFixpoint(TyPropKind kind, const UIRModule &mod, std::vector<bool> &vals);

} // namespace idr::detail

#endif // IDR_OPT_PROPS_INTERNAL_H
