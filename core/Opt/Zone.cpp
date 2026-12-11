// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Miné Difference-Bound Matrix (DBM) zone abstract domain over integers
// (variable 0 represents the constant 0).

#include "Opt/RewriteInternal.h"

namespace idr::rw {

namespace {
int64_t satAdd(int64_t a, int64_t b) {
  int64_t s = 0;
  return (a >= ZoneState::kInf || b >= ZoneState::kInf || __builtin_add_overflow(a, b, &s) || s >= ZoneState::kInf) ? ZoneState::kInf : s;
}
constexpr bool inBoundRange(int64_t c) { return c < ZoneState::kInf / 2 && c > -(ZoneState::kInf / 2); }
} // namespace

std::optional<size_t> ZoneState::lookup(UOpId u) const { auto it = slot.find(u); return it == slot.end() ? std::nullopt : std::optional(it->second); }
std::optional<size_t> ZoneState::intern(UOpId u) {
  if (auto it = slot.find(u); it != slot.end()) return it->second;
  if (dim >= kMaxVars) return std::nullopt;
  const size_t n = dim + 1;
  std::vector<int64_t> next(n * n, kInf);
  for (size_t i = 0; i < dim; ++i) for (size_t j = 0; j < dim; ++j) next[i * n + j] = mat[i * dim + j];
  next[dim * n + dim] = 0; slot.emplace(u, dim); dim = n; mat = std::move(next);
  return dim - 1;
}
void ZoneState::addDiff(size_t u, size_t v, int64_t c) {
  if (infeasible || c >= kInf || c >= at(u, v)) return;
  at(u, v) = c;
  for (size_t i = 0; i < dim; ++i) {
    const int64_t iuc = satAdd(at(i, u), c);
    if (iuc >= kInf) continue;
    for (size_t j = 0; j < dim; ++j) if (const int64_t cand = satAdd(iuc, at(v, j)); cand < at(i, j)) at(i, j) = cand;
  }
  for (size_t i = 0; i < dim; ++i) if (at(i, i) < 0) { infeasible = true; return; }
}
void ZoneState::addLeConst(UOpId x, int64_t hi) { if (inBoundRange(hi)) if (auto ix = intern(x)) addDiff(*ix, 0, hi); }
void ZoneState::addGeConst(UOpId x, int64_t lo) { if (inBoundRange(lo)) if (auto ix = intern(x)) addDiff(0, *ix, -lo); }
void ZoneState::addEqConst(UOpId x, int64_t c) { addLeConst(x, c); addGeConst(x, c); if (c != 0) nonZero.insert(x); }
void ZoneState::addVarDiff(UOpId x, UOpId y, int64_t c) { if (inBoundRange(c)) if (auto ix = intern(x), iy = intern(y); ix && iy) addDiff(*ix, *iy, c); }
void ZoneState::addAlias(UOpId x, UOpId y) {
  addVarDiff(x, y, 0); addVarDiff(y, x, 0);
  if (nonZero.contains(y)) nonZero.insert(x); if (nonZero.contains(x)) nonZero.insert(y);
}
bool ZoneState::impliesNonZero(UOpId x) const {
  if (infeasible) return false;
  if (nonZero.contains(x)) return true;
  auto ix = lookup(x); return ix && (at(*ix, 0) <= -1 || at(0, *ix) <= -1);
}
bool ZoneState::impliesInBounds(UOpId idx, UOpId len) const {
  auto ii = infeasible ? std::nullopt : lookup(idx), il = infeasible ? std::nullopt : lookup(len);
  return ii && il && at(0, *ii) <= 0 && at(*ii, *il) <= -1;
}
bool ZoneState::impliesFitsByte(UOpId x) const {
  auto ix = infeasible ? std::nullopt : lookup(x);
  return ix && at(0, *ix) <= 0 && at(*ix, 0) <= 255;
}
bool ZoneState::impliesInRange(UOpId off, UOpId cnt, UOpId sz) const {
  if (infeasible) return false;
  auto io = lookup(off), ic = lookup(cnt), is = lookup(sz);
  if (!io || !ic || !is || at(0, *io) > 0 || at(0, *ic) > 0 || at(*io, *is) > 0) return false;
  if (at(*ic, 0) <= 0 || (at(*io, 0) <= 0 && at(*ic, *is) <= 0)) return true;
  const int64_t oh = at(*io, 0), ch = at(*ic, 0), sln = at(0, *is);
  int64_t sum = 0;
  return oh < kInf && ch < kInf && sln < kInf && !__builtin_add_overflow(oh, ch, &sum) && sum <= -sln;
}

} // namespace idr::rw
