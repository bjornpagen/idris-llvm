// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Knaster-Tarski type-DAG fixpoints and flow-insensitive interval transfer functions.

#include "Opt/PropsInternal.h"

#include <algorithm>
#include <limits>
#include <optional>
#include <vector>

namespace idr {

namespace detail {

namespace {

std::optional<size_t> findSumIndex(const UIRModule &mod, uint32_t sumId) {
  if (sumId < mod.sums.size() && mod.sums[sumId].sumId == sumId) return sumId;
  for (size_t i = 0; i < mod.sums.size(); ++i) if (mod.sums[i].sumId == sumId) return i;
  return std::nullopt;
}
const ForeignMeta *findForeignMeta(const UIRModule &mod, uint32_t fid) {
  for (const auto &f : mod.foreigns) if (f.foreignId == fid) return &f;
  return nullptr;
}
Interval clampToTy(const Interval &iv, const Ty &t) {
  if (!iv.known || t.tag != TyTag::TInt) return Interval::top();
  const Interval dom = widthInterval(t.width, t.sign);
  return (!dom.known || iv.lo < dom.lo || iv.hi > dom.hi) ? dom : iv;
}

} // namespace

Interval widthInterval(Width w, Signedness s) {
  static const Interval kSigned[4] = {
      Interval::range(-128, 127), Interval::range(-32768, 32767),
      Interval::range(-2147483648LL, 2147483647LL),
      Interval::range(std::numeric_limits<int64_t>::min(), std::numeric_limits<int64_t>::max())};
  static const Interval kUnsigned[4] = {
      Interval::range(0, 255), Interval::range(0, 65535), Interval::range(0, 4294967295LL), Interval::top()};
  const auto i = static_cast<size_t>(w);
  return i < 4 ? (s == Signedness::Signed ? kSigned[i] : kUnsigned[i]) : Interval::top();
}

Interval defaultTyInterval(const Ty &t) {
  return t.tag == TyTag::TBool ? Interval::range(0, 1)
       : t.tag == TyTag::TChar ? Interval::range(0, 0x10FFFF)
       : t.tag == TyTag::TInt ? widthInterval(t.width, t.sign) : Interval::top();
}
Interval joinIntervals(const Interval &a, const Interval &b) {
  return (a.known && b.known) ? Interval::range(std::min(a.lo, b.lo), std::max(a.hi, b.hi)) : Interval::top();
}
Interval intersectIntervals(const Interval &a, const Interval &b) {
  if (!a.known) return b;
  if (!b.known) return a;
  const int64_t lo = std::max(a.lo, b.lo), hi = std::min(a.hi, b.hi);
  return lo <= hi ? Interval::range(lo, hi) : a;
}

Interval evalAluInterval(AluOp op, const Ty &resTy, std::span<const Interval> in) {
  const Interval dom = defaultTyInterval(resTy);
  if (in.empty()) return dom;
  if (op == AluOp::Neg && in[0].known && in[0].lo != std::numeric_limits<int64_t>::min())
    return clampToTy(Interval::range(-in[0].hi, -in[0].lo), resTy);
  if (in.size() != 2 || !in[0].known || !in[1].known) return dom;
  int64_t lo = 0, hi = 0;
  switch (op) {
  case AluOp::Add: return (!__builtin_add_overflow(in[0].lo, in[1].lo, &lo) && !__builtin_add_overflow(in[0].hi, in[1].hi, &hi)) ? clampToTy(Interval::range(lo, hi), resTy) : dom;
  case AluOp::Sub: return (!__builtin_sub_overflow(in[0].lo, in[1].hi, &lo) && !__builtin_sub_overflow(in[0].hi, in[1].lo, &hi)) ? clampToTy(Interval::range(lo, hi), resTy) : dom;
  case AluOp::Mul: {
    int64_t p0 = 0, p1 = 0, p2 = 0, p3 = 0;
    return (!__builtin_mul_overflow(in[0].lo, in[1].lo, &p0) && !__builtin_mul_overflow(in[0].lo, in[1].hi, &p1) &&
            !__builtin_mul_overflow(in[0].hi, in[1].lo, &p2) && !__builtin_mul_overflow(in[0].hi, in[1].hi, &p3))
               ? clampToTy(Interval::range(std::min({p0, p1, p2, p3}), std::max({p0, p1, p2, p3})), resTy) : dom;
  }
  case AluOp::Min: return Interval::range(std::min(in[0].lo, in[1].lo), std::min(in[0].hi, in[1].hi));
  case AluOp::Max: return Interval::range(std::max(in[0].lo, in[1].lo), std::max(in[0].hi, in[1].hi));
  case AluOp::And: return (in[0].lo >= 0 && in[1].lo >= 0) ? Interval::range(0, std::min(in[0].hi, in[1].hi)) : dom;
  case AluOp::EuclidMod: case AluOp::URem: return (in[1].lo == in[1].hi && in[1].lo > 0) ? Interval::range(0, in[1].lo - 1) : dom;
  default: return dom;
  }
}

bool evalTyProp(TyPropKind kind, const UIRModule &mod, const std::vector<bool> &sumVals, const Ty &root) {
  const bool wantAny = (kind != TyPropKind::IsSend);
  std::vector<const Ty *> stack{&root};
  while (!stack.empty()) {
    const Ty *t = stack.back(); stack.pop_back();
    switch (t->tag) {
    case TyTag::TForeign: {
      const ForeignMeta *fm = findForeignMeta(mod, t->meta);
      if (kind == TyPropKind::HasDrop && (!fm || fm->hasDrop)) return true;
      if (kind == TyPropKind::IsSend && (!fm || !fm->isSend)) return false;
      break;
    }
    case TyTag::TSum: {
      auto idx = findSumIndex(mod, t->meta);
      const bool v = (idx && *idx < sumVals.size()) ? sumVals[*idx] : wantAny;
      if (wantAny ? v : !v) return wantAny;
      break;
    }
    case TyTag::TBuffer: case TyTag::THolePtr: case TyTag::TReuseTok: case TyTag::THandle:
      if (kind == TyPropKind::IsSend) return false; break;
    case TyTag::TIORef: case TyTag::TIOArray:
      if (kind == TyPropKind::IsSend) return false;
      if (kind == TyPropKind::HasDrop && !t->elems.empty()) stack.push_back(&t->elems[0]); break;
    case TyTag::TLArray:
      if (kind == TyPropKind::CoveredPromise) return true;
      if (!t->elems.empty()) stack.push_back(&t->elems[0]); break;
    case TyTag::TArray: case TyTag::TMemo: if (!t->elems.empty()) stack.push_back(&t->elems[0]); break;
    case TyTag::TProd: for (const auto &el : t->elems) stack.push_back(&el); break;
    default: break;
    }
  }
  return !wantAny;
}

void runSumFixpoint(TyPropKind kind, const UIRModule &mod, std::vector<bool> &vals) {
  const size_t n = mod.sums.size(); const bool isGfp = (kind == TyPropKind::IsSend);
  vals.assign(n, isGfp);
  if (kind == TyPropKind::CoveredPromise) for (size_t i = 0; i < n; ++i) vals[i] = mod.sums[i].hasInPlacePromise;
  for (bool changed = true; changed;) {
    changed = false;
    for (size_t i = 0; i < n; ++i) {
      if (isGfp ? !vals[i] : vals[i]) continue;
      bool hit = false;
      for (const auto &ctor : mod.sums[i].ctors) {
        for (const auto &ft : ctor) { const bool r = evalTyProp(kind, mod, vals, ft); if (isGfp ? !r : r) { hit = true; break; } }
        if (hit) break;
      }
      if (hit) { vals[i] = !isGfp; changed = true; }
    }
  }
}

} // namespace detail

bool ModuleProps::tyHasEffectfulDrop(const UIRModule &mod, const Ty &t) const { return detail::evalTyProp(detail::TyPropKind::HasDrop, mod, sumHasDrop, t); }
bool ModuleProps::tyIsSend(const UIRModule &mod, const Ty &t) const { return detail::evalTyProp(detail::TyPropKind::IsSend, mod, sumIsSend, t); }
bool ModuleProps::tyCoveredPromise(const UIRModule &mod, const Ty &t) const { return detail::evalTyProp(detail::TyPropKind::CoveredPromise, mod, sumCoveredPromise, t); }

} // namespace idr
