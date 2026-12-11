// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Internal helpers shared across Opt/{ConstFold,Zone,Inline,Dce,RewriteAlu,Rewrite,StrWriter}.cpp.
#ifndef IDR_OPT_REWRITE_INTERNAL_H
#define IDR_OPT_REWRITE_INTERNAL_H

#include "Opt/GraphUtil.h"
#include "Props.h"
#include "Rewrite.h"

#include <cstddef>
#include <unordered_set>

namespace idr::rw {

using namespace idr::gu;

inline ConstVal canonicalBits(Width w, Signedness s, uint64_t raw) {
  const uint64_t u = maskBits(w, raw);
  return s == Signedness::Signed ? ConstVal::bits(w, s, toSigned(w, u)) : ConstVal::bitsU(w, u);
}
constexpr uint64_t rawBitsOf(const ConstVal &c) { return maskBits(c.width, c.intVal.toUInt64()); }
constexpr bool isFiniteF64Bits(uint64_t b) { return (b & 0x7FF0000000000000uLL) != 0x7FF0000000000000uLL; }
constexpr bool isHeapReadOp(Op op) { return op == Op::Field || op == Op::Tag || op == Op::ArrayIndex; }
inline void killNode(FnGraph &fg, UOpId u, RegionId home) {
  fg.nodes[u] = UOpNode{u, Op::Const, 0, Ty::unit(), home, {}, ArgPayload::makeConst(ConstVal::unit())};
}
inline void reparentRegion(FnGraph &fg, RegionId fromR, RegionId toR) {
  for (UOpNode &nd : fg.nodes) if (nd.home == fromR) nd.home = toR;
  for (RegionNode &rn : fg.regions) if (rn.parent == fromR) rn.parent = toR;
}
template <class T, class R>
void spliceReplace(std::vector<T> &v, size_t pos, const R &repl) {
  v.erase(v.begin() + static_cast<std::ptrdiff_t>(pos));
  v.insert(v.begin() + static_cast<std::ptrdiff_t>(pos), repl.begin(), repl.end());
}
inline void demoteTailCall(FnGraph &fg, UOpId tid, RegionId h, const Ty &retTy, Op newTermOp, ArgPayload newTermArg) {
  fg.nodes[tid].op = Op::Call; fg.nodes[tid].ty = retTy;
  fg.nodes[tid].flags &= static_cast<uint16_t>(~NF_MUST_TAIL);
  fg.regions[h].stmts.push_back(tid);
  fg.regions[h].term = addDenseNode(fg, newTermOp, Ty::unit(), h, {tid}, std::move(newTermArg));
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
  void barrierHeapReads(bool dropImmutableCons = false) {
    for (auto &l : layers) std::erase_if(l, [](const CseEntry &e) { return isHeapReadOp(e.op); });
    for (auto &cl : conLayers) {
      if (dropImmutableCons) cl.clear();
      else std::erase_if(cl, [](const auto &kv) { return kv.second.holeMask != 0u; });
    }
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
    const UOpId id = addDenseNode(fg, Op::Const, ty, home, {}, arg);
    alias.push_back(id); pureDone.push_back(1); isStmt.push_back(0);
    sc.layers.back().push_back(CseEntry{Op::Const, ty, {}, arg, id}); return id;
  }
};

struct ModuleEffSummary {
  ModuleProps props;
  std::unordered_set<std::string_view> pureCallees;
  std::unordered_map<std::string_view, uint8_t> effMap;
};
ModuleEffSummary summarizeModuleEffects(const UIRModule &mod);

bool fnWritesCallerMemory(const FnGraph &fg);
std::optional<ConstVal> evalAluConst(AluOp op, const Ty &resTy, std::span<const ConstVal> args);
std::optional<ConstVal> evalCastConst(CastOp op, const Ty &dstTy, const Ty &srcTy, const ConstVal &src);
std::optional<ConstVal> evalExtCallConst(uint32_t symId, const Ty &resTy, std::span<const ConstVal> args);
void recordScalarFacts(const RewriteCtx &ctx, UOpId id, ZoneState &z);
std::optional<UOpId> trySimplifyPure(const RewriteCtx &ctx, UOpId pid, RegionId curR, ScopeStack &sc);
bool checkGuardRedundant(const RewriteCtx &ctx, const UOpNode &nd, const ZoneState &z);
void recordGuardFacts(const UOpNode &nd, ZoneState &z);
void refineBool(const RewriteCtx &ctx, UOpId scrut, bool val, ZoneState &z);
bool normalizeDenseIds(FnGraph &fg);
void inlineSingleUseTailCalls(UIRModule &mod);
void inlineNonEscapingMemos(FnGraph &fg);
void memoizePureCafs(UIRModule &mod, const ModuleProps &props);
void lowerStringWriters(UIRModule &mod);
uint32_t dceAndCompactFn(FnGraph &fg, const UIRModule *mod, const std::unordered_set<std::string_view> *pureCallees,
                         const ModuleProps *mp = nullptr, const std::unordered_map<std::string_view, uint8_t> *effMap = nullptr);

} // namespace idr::rw

#endif // IDR_OPT_REWRITE_INTERNAL_H
