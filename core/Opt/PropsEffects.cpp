// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Iterative Tarjan SCC interprocedural 5-bit effects, cost table, reverse
// use-def lists, and per-function property analysis.

#include "Opt/PropsInternal.h"

#include <algorithm>
#include <array>
#include <cstddef>
#include <limits>
#include <unordered_map>
#include <utility>

namespace idr {

namespace {

constexpr std::array<uint8_t, kNumOps> kOpCost = {{
    0, 0, 1, 1, 1, 1, 10, 1, 1, 1, 10, 10, 2, 1, 1, 10, 4, 2, 1, 10, 10, 10, 10,
    10, 2, 2, 10, 10, 1, 4, 2, 2, 4, 4, 10, 10, 10, 2, 2, 2, 2, 4, 2, 2, 10,
}};

void initSumProps(const UIRModule &mod, ModuleProps &mp) {
  detail::runSumFixpoint(detail::TyPropKind::HasDrop, mod, mp.sumHasDrop);
  detail::runSumFixpoint(detail::TyPropKind::IsSend, mod, mp.sumIsSend);
  detail::runSumFixpoint(detail::TyPropKind::CoveredPromise, mod, mp.sumCoveredPromise);
}

uint8_t localNonCallEffect(const UIRModule &mod, const ModuleProps &mp, const FnGraph &fg, const UOpNode &nd) {
  switch (nd.op) {
  case Op::Guard: case Op::Crash: return EFF_CRASH;
  case Op::Loop: return EFF_DIVERGE;
  case Op::Wait: return EFF_WAIT;
  case Op::MemoForce: return static_cast<uint8_t>(EFF_CRASH | EFF_DIVERGE);
  case Op::Apply: return static_cast<uint8_t>(EFF_IO | EFF_CRASH | EFF_DIVERGE);
  case Op::Drop: {
    const Ty *dt = &nd.ty;
    if (nd.src.size() == 1) if (const UOpNode *v = fg.findNode(nd.src[0])) dt = &v->ty;
    return mp.tyHasEffectfulDrop(mod, *dt) ? EFF_IO : EFF_NONE;
  }
  case Op::ExtCall:
    if (const ExtSym *sym = nd.arg.tag == ArgTag::ExtSym ? resolveExtSym(nd.arg) : nullptr) return sym->effects;
    return 0x1Fu;
  default: return EFF_NONE;
  }
}

std::vector<uint8_t> computeModuleFnEffects(const UIRModule &mod, const ModuleProps &mp) {
  const size_t n = mod.fns.size();
  std::unordered_map<std::string_view, size_t> fnByName; fnByName.reserve(n);
  for (size_t i = 0; i < n; ++i) fnByName.emplace(mod.fns[i].fnName, i);
  std::vector<uint8_t> localEff(n, EFF_NONE); std::vector<std::vector<size_t>> adj(n);
  for (size_t i = 0; i < n; ++i) {
    uint8_t eff = EFF_NONE;
    for (const auto &nd : mod.fns[i].nodes) {
      if (nd.op == Op::Call || nd.op == Op::TailCall) {
        if (nd.arg.tag == ArgTag::Call) { if (auto it = fnByName.find(nd.arg.name); it != fnByName.end()) adj[i].push_back(it->second); else eff |= EFF_IO; }
        else eff |= EFF_IO;
      } else eff |= localNonCallEffect(mod, mp, mod.fns[i], nd);
    }
    localEff[i] = eff;
  }
  constexpr uint32_t kUnvis = std::numeric_limits<uint32_t>::max();
  std::vector<uint32_t> idx(n, kUnvis), low(n, 0);
  std::vector<uint8_t> onStk(n, 0), fnEff(n, EFF_NONE);
  std::vector<size_t> tStk; std::vector<std::pair<size_t, size_t>> cStk;
  uint32_t nextIdx = 0;
  for (size_t s = 0; s < n; ++s) {
    if (idx[s] != kUnvis) continue;
    idx[s] = low[s] = nextIdx++; tStk.push_back(s); onStk[s] = 1; cStk.push_back({s, 0});
    while (!cStk.empty()) {
      auto &[u, ei] = cStk.back();
      if (ei < adj[u].size()) {
        const size_t v = adj[u][ei++];
        if (idx[v] == kUnvis) { idx[v] = low[v] = nextIdx++; tStk.push_back(v); onStk[v] = 1; cStk.push_back({v, 0}); }
        else if (onStk[v]) low[u] = std::min(low[u], idx[v]);
      } else {
        cStk.pop_back();
        if (!cStk.empty()) low[cStk.back().first] = std::min(low[cStk.back().first], low[u]);
        if (low[u] == idx[u]) {
          std::vector<size_t> scc;
          while (true) { const size_t w = tStk.back(); tStk.pop_back(); onStk[w] = 0; scc.push_back(w); if (w == u) break; }
          uint8_t sccEff = EFF_NONE;
          for (size_t w : scc) { sccEff |= localEff[w]; for (size_t v : adj[w]) sccEff |= fnEff[v]; }
          for (size_t w : scc) fnEff[w] = sccEff;
        }
      }
    }
  }
  return fnEff;
}

FnProps analyzeFnImpl(const FnGraph &fg, const UIRModule &mod, const ModuleProps &mp,
                      const std::unordered_map<std::string_view, uint8_t> &fnEffMap) {
  FnProps fp; size_t maxId = 0;
  for (const auto &nd : fg.nodes) maxId = std::max<size_t>(maxId, nd.nodeId + 1);
  fp.nodes.resize(maxId); fp.uses.resize(maxId);
  std::unordered_map<UOpId, size_t> posMap; posMap.reserve(fg.nodes.size());
  for (size_t i = 0; i < fg.nodes.size(); ++i) posMap.emplace(fg.nodes[i].nodeId, i);
  for (const auto &nd : fg.nodes) for (UOpId s : nd.src) if (s < fp.uses.size()) fp.uses[s].push_back(nd.nodeId);

  std::vector<uint8_t> vis(fg.nodes.size(), 0);
  std::vector<size_t> order; order.reserve(fg.nodes.size());
  std::vector<std::pair<size_t, size_t>> stk;
  for (size_t i = 0; i < fg.nodes.size(); ++i) {
    if (vis[i] != 0) continue;
    vis[i] = 1; stk.push_back({i, 0});
    while (!stk.empty()) {
      auto &[u, si] = stk.back();
      if (si < fg.nodes[u].src.size()) {
        if (auto it = posMap.find(fg.nodes[u].src[si++]); it != posMap.end() && vis[it->second] == 0) { vis[it->second] = 1; stk.push_back({it->second, 0}); }
      } else { vis[u] = 2; order.push_back(u); stk.pop_back(); }
    }
  }

  uint8_t totalEff = EFF_NONE; std::vector<Interval> srcIvs;
  for (size_t idx : order) {
    const auto &nd = fg.nodes[idx]; NodeProps np;
    np.hasEffectfulDrop = mp.tyHasEffectfulDrop(mod, nd.ty);
    np.isSend = mp.tyIsSend(mod, nd.ty);
    np.coveredPromise = mp.tyCoveredPromise(mod, nd.ty);
    np.cost = static_cast<size_t>(nd.op) < kOpCost.size() ? kOpCost[static_cast<size_t>(nd.op)] : 1u;
    if (nd.op == Op::Call || nd.op == Op::TailCall) {
      auto it = (nd.arg.tag == ArgTag::Call) ? fnEffMap.find(nd.arg.name) : fnEffMap.end();
      np.effects = (it != fnEffMap.end()) ? it->second : EFF_IO;
    } else np.effects = localNonCallEffect(mod, mp, fg, nd);
    totalEff |= np.effects;
    srcIvs.clear();
    for (UOpId s : nd.src) srcIvs.push_back(s < fp.nodes.size() ? fp.nodes[s].interval : Interval::top());
    switch (nd.op) {
    case Op::Const:
      if (nd.arg.tag == ArgTag::Const) {
        const auto &cv = nd.arg.constVal;
        if (cv.tag == ConstTag::Bits) {
          const uint64_t raw = cv.intVal.toUInt64() & detail::propsWidthMask(cv.width);
          if (cv.sign == Signedness::Signed) np.interval = Interval::point(detail::propsToSignedI64(cv.width, raw));
          else if (raw <= static_cast<uint64_t>(std::numeric_limits<int64_t>::max())) np.interval = Interval::point(static_cast<int64_t>(raw));
        } else if (cv.tag == ConstTag::Bool) np.interval = Interval::point(cv.boolVal ? 1 : 0);
        else if (cv.tag == ConstTag::Char) np.interval = Interval::point(static_cast<int64_t>(cv.charVal));
        else if (cv.tag == ConstTag::Big && cv.intVal.fitsInt64()) np.interval = Interval::point(cv.intVal.toInt64());
      }
      break;
    case Op::Alu: np.interval = nd.arg.tag == ArgTag::Alu ? detail::evalAluInterval(static_cast<AluOp>(nd.arg.sub), nd.ty, srcIvs) : detail::defaultTyInterval(nd.ty); break;
    case Op::Cast:
      if (nd.arg.tag == ArgTag::Cast && srcIvs.size() == 1) {
        const auto cop = static_cast<CastOp>(nd.arg.sub); const UOpNode *sn = fg.findNode(nd.src[0]);
        if (cop == CastOp::ZExt && sn && sn->ty.tag == TyTag::TInt)
          np.interval = (srcIvs[0].known && srcIvs[0].lo >= 0) ? srcIvs[0] : detail::widthInterval(sn->ty.width, Signedness::Unsigned);
        else if (cop == CastOp::SExt && sn && sn->ty.tag == TyTag::TInt && sn->ty.sign == Signedness::Signed && srcIvs[0].known) np.interval = srcIvs[0];
        else np.interval = detail::defaultTyInterval(nd.ty);
      }
      break;
    case Op::Where: np.interval = srcIvs.size() == 3 ? detail::joinIntervals(srcIvs[1], srcIvs[2]) : detail::defaultTyInterval(nd.ty); break;
    case Op::Guard:
      if (nd.arg.tag == ArgTag::Guard && !srcIvs.empty()) {
        np.interval = srcIvs[0]; const auto gk = static_cast<GuardKind>(nd.arg.sub);
        if (gk == GuardKind::InBounds) np.interval = detail::intersectIntervals(np.interval, Interval::range(0, (srcIvs.size() >= 2 && srcIvs[1].known && srcIvs[1].hi > 0) ? (srcIvs[1].hi - 1) : std::numeric_limits<int64_t>::max()));
        else if (gk == GuardKind::InRange) np.interval = detail::intersectIntervals(np.interval, Interval::range(0, (srcIvs.size() >= 3 && srcIvs[2].known && srcIvs[2].hi >= 0) ? srcIvs[2].hi : std::numeric_limits<int64_t>::max()));
        else if (gk == GuardKind::FitsByte) np.interval = detail::intersectIntervals(np.interval, Interval::range(0, 255));
      }
      break;
    default: np.interval = detail::defaultTyInterval(nd.ty); break;
    }
    fp.nodes[nd.nodeId] = np;
  }
  fp.fnEffects = totalEff; return fp;
}

} // namespace

ModuleProps analyzeModule(const UIRModule &mod) {
  ModuleProps mp; initSumProps(mod, mp);
  const auto fnEffs = computeModuleFnEffects(mod, mp);
  std::unordered_map<std::string_view, uint8_t> effMap; effMap.reserve(mod.fns.size());
  for (size_t i = 0; i < mod.fns.size(); ++i) effMap.emplace(mod.fns[i].fnName, fnEffs[i]);
  mp.fns.reserve(mod.fns.size());
  for (size_t i = 0; i < mod.fns.size(); ++i) { FnProps fp = analyzeFnImpl(mod.fns[i], mod, mp, effMap); fp.fnEffects = fnEffs[i]; mp.fns.push_back(std::move(fp)); }
  return mp;
}

FnProps analyzeFnWithProps(const FnGraph &fg, const UIRModule &mod, const ModuleProps &mp,
                           const std::unordered_map<std::string_view, uint8_t> &effMap) { return analyzeFnImpl(fg, mod, mp, effMap); }

FnProps analyzeFn(const FnGraph &fg, const UIRModule *mod) {
  static const UIRModule kEmpty; const UIRModule &m = mod ? *mod : kEmpty;
  ModuleProps mp; initSumProps(m, mp);
  std::unordered_map<std::string_view, uint8_t> effMap;
  if (mod) { const auto e = computeModuleFnEffects(*mod, mp); for (size_t i = 0; i < mod->fns.size(); ++i) effMap.emplace(mod->fns[i].fnName, e[i]); }
  return analyzeFnImpl(fg, m, mp, effMap);
}

} // namespace idr
