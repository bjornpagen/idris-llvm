// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Internal helpers shared across Opt/{ConstFold,Zone,Inline,Dce,RewriteAlu,Rewrite,StrWriter}.cpp.
#ifndef IDR_OPT_REWRITE_INTERNAL_H
#define IDR_OPT_REWRITE_INTERNAL_H

#include "Props.h"
#include "Rewrite.h"

#include <algorithm>
#include <cstddef>
#include <limits>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace idr::rw {

constexpr uint64_t widthMask(Width w) { return w == Width::W8 ? 0xFFu : w == Width::W16 ? 0xFFFFu : w == Width::W32 ? 0xFFFFFFFFu : ~uint64_t{0}; }
constexpr int64_t widthMinSigned(Width w) { return w == Width::W8 ? -128 : w == Width::W16 ? -32768 : w == Width::W32 ? -2147483648LL : std::numeric_limits<int64_t>::min(); }
constexpr int64_t widthMaxSigned(Width w) { return w == Width::W8 ? 127 : w == Width::W16 ? 32767 : w == Width::W32 ? 2147483647LL : std::numeric_limits<int64_t>::max(); }
constexpr uint64_t maskBits(Width w, uint64_t x) { return x & widthMask(w); }
constexpr int64_t toSigned(Width w, uint64_t raw) {
  const uint64_t u = maskBits(w, raw);
  return w == Width::W8 ? static_cast<int8_t>(u) : w == Width::W16 ? static_cast<int16_t>(u) : w == Width::W32 ? static_cast<int32_t>(u) : static_cast<int64_t>(u);
}
inline ConstVal canonicalBits(Width w, Signedness s, uint64_t raw) {
  const uint64_t u = maskBits(w, raw);
  return s == Signedness::Signed ? ConstVal::bits(w, s, toSigned(w, u)) : ConstVal::bitsU(w, u);
}
constexpr uint64_t rawBitsOf(const ConstVal &c) { return maskBits(c.width, c.intVal.toUInt64()); }
constexpr bool isFiniteF64Bits(uint64_t b) { return (b & 0x7FF0000000000000uLL) != 0x7FF0000000000000uLL; }
constexpr bool isHeapReadOp(Op op) { return op == Op::Field || op == Op::Tag || op == Op::ArrayIndex; }
constexpr bool isIsolatedRegionKind(RegionKind rk) { return rk == RegionKind::UpdateBody || rk == RegionKind::Lambda || rk == RegionKind::Memo; }
inline void killNode(FnGraph &fg, UOpId u, RegionId home) {
  fg.nodes[u] = UOpNode{u, Op::Const, 0, Ty::unit(), home, {}, ArgPayload::makeConst(ConstVal::unit())};
}

struct ZoneState {
  static constexpr int64_t kInf = std::numeric_limits<int64_t>::max() / 4;
  static constexpr size_t kMaxVars = 48;
  size_t dim = 1;
  std::vector<int64_t> mat = {0};
  std::unordered_map<UOpId, size_t> slot;
  std::unordered_set<UOpId> nonZero;
  bool infeasible = false;
  int64_t at(size_t i, size_t j) const { return mat[i * dim + j]; }
  int64_t &at(size_t i, size_t j) { return mat[i * dim + j]; }
  std::optional<size_t> lookup(UOpId u) const;
  std::optional<size_t> intern(UOpId u);
  void addDiff(size_t u, size_t v, int64_t c);
  void addLeConst(UOpId x, int64_t hi);
  void addGeConst(UOpId x, int64_t lo);
  void addEqConst(UOpId x, int64_t c);
  void addVarDiff(UOpId x, UOpId y, int64_t c);
  void addAlias(UOpId x, UOpId y);
  bool impliesNonZero(UOpId x) const;
  bool impliesInBounds(UOpId idx, UOpId len) const;
  bool impliesFitsByte(UOpId x) const;
  bool impliesInRange(UOpId off, UOpId cnt, UOpId sz) const;
};

struct CseEntry { Op op; Ty ty; std::vector<UOpId> src; ArgPayload arg; UOpId id; };
struct ConInfo { uint32_t sumId = 0, ctorId = 0; uint64_t holeMask = 0; std::vector<UOpId> fields; };

struct ScopeStack {
  std::vector<RegionId> rgns;
  std::vector<std::vector<CseEntry>> layers;
  std::vector<std::unordered_map<UOpId, ConInfo>> conLayers;
  void push(RegionId r) { rgns.push_back(r); layers.emplace_back(); conLayers.emplace_back(); }
  void barrierHeapReads() {
    for (auto &l : layers) std::erase_if(l, [](const CseEntry &e) { return isHeapReadOp(e.op); });
    for (auto &cl : conLayers) cl.clear();
  }
  std::optional<UOpId> lookupCse(const FnGraph &fg, Op op, const Ty &ty, const std::vector<UOpId> &src, const ArgPayload &arg) const {
    for (size_t d = layers.size(); d > 0; --d) {
      for (const auto &e : layers[d - 1]) if (e.op == op && e.ty == ty && e.src == src && e.arg == arg) return e.id;
      if (const RegionNode *rn = fg.findRegion(rgns[d - 1]); rn && isIsolatedRegionKind(rn->kind)) break;
    }
    return std::nullopt;
  }
  const ConInfo *lookupCon(const FnGraph &fg, UOpId cell) const {
    for (size_t d = conLayers.size(); d > 0; --d) {
      if (auto it = conLayers[d - 1].find(cell); it != conLayers[d - 1].end()) return &it->second;
      if (const RegionNode *rn = fg.findRegion(rgns[d - 1]); rn && isIsolatedRegionKind(rn->kind)) break;
    }
    return nullptr;
  }
};

struct RewriteCtx {
  FnGraph &fg; std::vector<UOpId> &alias; std::vector<uint8_t> &pureDone, &isStmt; RewriteStats &stats;
  UOpId resolve(UOpId u) const { while (u < alias.size() && alias[u] != u) u = alias[u]; return u; }
  const ConstVal *getConst(UOpId u) const {
    u = resolve(u); return (u < fg.nodes.size() && fg.nodes[u].op == Op::Const && fg.nodes[u].arg.tag == ArgTag::Const) ? &fg.nodes[u].arg.constVal : nullptr;
  }
  UOpId emitConstIn(RegionId home, ScopeStack &sc, const Ty &ty, ConstVal cv) const {
    const ArgPayload arg = ArgPayload::makeConst(std::move(cv)); static const std::vector<UOpId> kNoSrc;
    if (auto hit = sc.lookupCse(fg, Op::Const, ty, kNoSrc, arg)) return *hit;
    const auto id = static_cast<UOpId>(fg.nodes.size());
    fg.nodes.push_back(UOpNode{id, Op::Const, 0, ty, home, {}, arg});
    alias.push_back(id); pureDone.push_back(1); isStmt.push_back(0);
    sc.layers.back().push_back(CseEntry{Op::Const, ty, {}, arg, id}); return id;
  }
};

template <class F>
void mapArgRegions(ArgPayload &arg, F &&mapR) {
  switch (arg.tag) {
  case ArgTag::Region: case ArgTag::Jump: case ArgTag::Lambda: case ArgTag::MemoDelay:
  case ArgTag::ArrayBuild: case ArgTag::Range: case ArgTag::Reduce: case ArgTag::ArrayUpdate: arg.b = mapR(arg.b); break;
  case ArgTag::Switch: arg.b = mapR(arg.b); for (auto &arm : arg.switchArms) arm.target = mapR(arm.target); break;
  case ArgTag::Wait: arg.b = mapR(arg.b); arg.c = mapR(arg.c); break;
  default: break;
  }
}

bool fnWritesCallerMemory(const FnGraph &fg);
std::optional<ConstVal> evalAluConst(AluOp op, const Ty &resTy, std::span<const ConstVal> args);
std::optional<ConstVal> evalCastConst(CastOp op, const Ty &dstTy, const Ty &srcTy, const ConstVal &src);
void recordScalarFacts(const RewriteCtx &ctx, UOpId id, ZoneState &z);
std::optional<UOpId> trySimplifyPure(const RewriteCtx &ctx, UOpId pid, RegionId curR, ScopeStack &sc);
bool checkGuardRedundant(const RewriteCtx &ctx, const UOpNode &nd, const ZoneState &z);
void recordGuardFacts(const UOpNode &nd, ZoneState &z);
void refineBool(const RewriteCtx &ctx, UOpId scrut, bool val, ZoneState &z);
void collectChildRegions(const UOpNode &nd, std::vector<RegionId> &out);
std::vector<RegionId> collectSubtreeRegions(const FnGraph &fg, RegionId entryR);
bool normalizeDenseIds(FnGraph &fg);
void inlineSingleUseTailCalls(UIRModule &mod);
void inlineNonEscapingMemos(FnGraph &fg);
void lowerStringWriters(UIRModule &mod);
uint32_t dceAndCompactFn(FnGraph &fg, const UIRModule *mod, const std::unordered_set<std::string_view> *pureCallees,
                         const ModuleProps *mp = nullptr, const std::unordered_map<std::string_view, uint8_t> *effMap = nullptr);

} // namespace idr::rw

#endif // IDR_OPT_REWRITE_INTERNAL_H
