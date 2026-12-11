// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Heap-read anchoring, operand borrow/consume classification, field-ownership
// promotion, and backward liveness fixpoint for Perceus.

#include "Mem/MemoryInternal.h"

namespace idr::mem {

namespace {

void collectFloatingPureDeps(const FnGraph &fg, const LayoutTable &layouts, const std::vector<uint8_t> &isScheduled,
                             UOpId rootVal, std::vector<UOpId> &outBorrowed) {
  for (std::vector<UOpId> work{rootVal}, seen; !work.empty();) {
    const UOpId cur = work.back(); work.pop_back();
    if (containsId(seen, cur)) continue;
    seen.push_back(cur);
    const UOpNode *nd = fg.findNode(cur);
    if (!nd || nd->op == Op::Param || (cur < isScheduled.size() && isScheduled[cur] != 0u) || opRole(nd->op) != OpRole::RolePure) continue;
    for (UOpId s : nd->src) {
      if (const UOpNode *sn = fg.findNode(s); sn && isTrackedLayoutTy(sn->ty, layouts) && sn->op != Op::Const) outBorrowed.push_back(s);
      work.push_back(s);
    }
  }
}

} // namespace

void anchorFloatingHeapReads(FnGraph &fg, const LayoutTable &layouts) {
  if (fg.nodes.empty()) return;
  const uint32_t nCap = maxNodeId(fg) + 1u, rCap = maxRegionId(fg) + 1u;
  std::vector<uint8_t> inStmts(nCap, 0u);
  for (const RegionNode &rn : fg.regions) for (UOpId s : rn.stmts) if (s < nCap) inStmts[s] = 1u;
  std::vector<std::vector<UOpId>> floating(rCap);
  for (const UOpNode &nd : fg.nodes) {
    if (nd.home >= rCap || inStmts[nd.nodeId] != 0u) continue;
    const bool anchor = nd.op == Op::Field || nd.op == Op::Tag || nd.op == Op::ArrayIndex || (nd.op == Op::Cast && nd.ty.tag == TyTag::TBig) ||
                        (opRole(nd.op) == OpRole::RolePure && nd.op != Op::Const &&
                         std::any_of(nd.src.begin(), nd.src.end(), [&](UOpId s) { const UOpNode *sn = fg.findNode(s); return sn && isTrackedLayoutTy(sn->ty, layouts); }));
    if (anchor) floating[nd.home].push_back(nd.nodeId);
  }
  for (RegionNode &rn : fg.regions) {
    auto &flt = floating[rn.rgnId]; std::sort(flt.begin(), flt.end());
    for (UOpId fid : flt) {
      const UOpNode *fnd = fg.findNode(fid); if (!fnd) continue;
      size_t pos = 0u; std::vector<uint8_t> vis(nCap, 0u);
      for (std::vector<UOpId> work(fnd->src.begin(), fnd->src.end()); !work.empty();) {
        const UOpId s = work.back(); work.pop_back();
        if (s >= nCap || vis[s] != 0u) continue;
        vis[s] = 1u;
        if (auto p = findStmtIndex(rn, s)) pos = std::max(pos, *p + 1u);
        else if (const UOpNode *sn = fg.findNode(s); sn && opRole(sn->op) == OpRole::RolePure) work.insert(work.end(), sn->src.begin(), sn->src.end());
      }
      rn.stmts.insert(rn.stmts.begin() + static_cast<std::ptrdiff_t>(pos), fid); inStmts[fid] = 1u;
    }
  }
}

OperandRoles classifyNodeOperands(const UIRModule &mod, const FnGraph &fg, const LayoutTable &layouts,
                                  const FnNameMap &fnByName, const std::vector<uint8_t> &isScheduled, const UOpNode &nd) {
  OperandRoles roles;
  auto addRole = [&](UOpId id, bool borrow) {
    if (const UOpNode *sn = fg.findNode(id); sn && isTrackedLayoutTy(sn->ty, layouts) && sn->op != Op::Const)
      (borrow ? roles.borrowed : roles.consumed).push_back(id);
    collectFloatingPureDeps(fg, layouts, isScheduled, id, roles.borrowed);
  };
  auto addByParams = [&](const std::vector<FnParam> *ps) {
    for (size_t i = 0u; i < nd.src.size(); ++i) addRole(nd.src[i], ps && i < ps->size() && (*ps)[i].mode == OwnershipMode::Borrow);
  };
  switch (nd.op) {
  case Op::Con: case Op::MemoDelay: for (UOpId s : nd.src) addRole(s, false); break;
  case Op::Reuse: for (size_t i = 1u; i < nd.src.size(); ++i) addRole(nd.src[i], false); break;
  case Op::Reset: case Op::Drop: case Op::Return: if (!nd.src.empty()) addRole(nd.src[0], false); break;
  case Op::MemoForce: if (!nd.src.empty()) addRole(nd.src[0], static_cast<MemoMode>(nd.arg.sub) != MemoMode::Consume); break;
  case Op::Hole:
    if (static_cast<HoleKind>(nd.arg.sub) == HoleKind::Fill) { if (nd.src.size() >= 2u) addRole(nd.src[1], false); }
    else for (UOpId s : nd.src) addRole(s, true);
    break;
  case Op::Exchange: for (size_t i = 0u; i < std::min<size_t>(nd.src.size(), 3u); ++i) addRole(nd.src[i], i < 2u); break;
  case Op::StrWrite: for (size_t i = 0u; i < nd.src.size(); ++i) addRole(nd.src[i], i != 0u); break;
  case Op::Call: case Op::TailCall: { auto it = fnByName.find(nd.arg.name); addByParams(it != fnByName.end() ? &mod.fns[it->second].params : nullptr); break; }
  case Op::ExtCall: { const ExtSym *sym = resolveExtSym(nd.arg); addByParams(sym ? &sym->params : nullptr); break; }
  case Op::Jump: {
    const RegionNode *trn = fg.findRegion(nd.arg.b);
    for (size_t i = 0u; i < nd.src.size(); ++i) {
      const UOpNode *tp = (trn && i < trn->params.size()) ? fg.findNode(trn->params[i]) : nullptr;
      addRole(nd.src[i], tp && static_cast<OwnershipMode>(tp->arg.sub) == OwnershipMode::Borrow);
    }
    break;
  }
  case Op::Loop: break;
  default: for (UOpId s : nd.src) addRole(s, true); break;
  }
  return roles;
}

void PerceusScope::markLive(std::vector<uint8_t> &live, UOpId rootVal) const {
  for (std::vector<UOpId> work{rootVal}; !work.empty();) {
    const UOpId cur = work.back(); work.pop_back();
    if (cur >= origNodeCap || ownKind[cur] == ValOwnKind::Unmanaged || live[cur] != 0u) continue;
    live[cur] = 1u; work.insert(work.end(), viewContainers[cur].begin(), viewContainers[cur].end());
  }
}
void PerceusScope::markRoles(std::vector<uint8_t> &live, const OperandRoles &roles) const {
  for (UOpId u : roles.consumed) markLive(live, u);
  for (UOpId u : roles.borrowed) markLive(live, u);
}
void PerceusScope::unionChildMinusParams(const FnGraph &fg, std::vector<uint8_t> &live, RegionId childR) const {
  if (childR >= rgnCap || inScope[childR] == 0u) return;
  unionMask(live, liveIn[childR]);
  if (const RegionNode *crn = fg.findRegion(childR)) for (UOpId p : crn->params) if (p < origNodeCap) live[p] = 0u;
}
void PerceusScope::stepBackwardStmt(const UIRModule &mod, const FnGraph &fg, const LayoutTable &layouts,
                                    const FnNameMap &fnByName, std::vector<uint8_t> &live, UOpId sid) const {
  if (sid < origNodeCap) live[sid] = 0u;
  const UOpNode *sn = fg.findNode(sid); if (!sn) return;
  if (sn->op == Op::ArrayBuild || sn->op == Op::Range || sn->op == Op::Reduce) unionChildMinusParams(fg, live, sn->arg.b);
  markRoles(live, classifyNodeOperands(mod, fg, layouts, fnByName, isScheduled, *sn));
}
std::vector<uint8_t> PerceusScope::computeTermLive(const UIRModule &mod, const FnGraph &fg, const LayoutTable &layouts,
                                                   const FnNameMap &fnByName, const RegionNode &rn) const {
  std::vector<uint8_t> live(origNodeCap, 0u);
  const UOpNode *tn = fg.findNode(rn.term); if (!tn) return live;
  if (tn->op == Op::Switch || tn->op == Op::Wait)
    forEachArgRegion(tn->arg, [&](RegionId r) { if (r < rgnCap && inScope[r] != 0u) unionMask(live, liveIn[r]); }, false);
  else if (tn->op == Op::Jump) unionChildMinusParams(fg, live, tn->arg.b);
  markRoles(live, classifyNodeOperands(mod, fg, layouts, fnByName, isScheduled, *tn));
  return live;
}

PerceusScope analyzePerceusScope(const UIRModule &mod, const FnGraph &fg, const LayoutTable &layouts,
                                 RegionId scopeRoot, const FnNameMap &fnByName) {
  PerceusScope sc;
  sc.origNodeCap = maxNodeId(fg) + 1u; sc.rgnCap = maxRegionId(fg) + 1u;
  sc.inScope.assign(sc.rgnCap, 0u);
  sc.scopeRgns = collectSubtreeRegions(fg, scopeRoot, true);
  for (RegionId r : sc.scopeRgns) sc.inScope[r] = 1u;

  sc.ownKind.assign(sc.origNodeCap, ValOwnKind::Unmanaged);
  sc.viewContainers.resize(sc.origNodeCap);
  sc.promotedFieldOwned.assign(sc.origNodeCap, 0u);
  sc.isScheduled.assign(sc.origNodeCap, 0u);
  for (RegionId r : sc.scopeRgns) if (const RegionNode *rn = fg.findRegion(r)) for (UOpId s : rn->stmts) if (s < sc.origNodeCap) sc.isScheduled[s] = 1u;
  for (const UOpNode &nd : fg.nodes) {
    sc.ownKind[nd.nodeId] = classifyValue(nd, layouts);
    if (nd.op == Op::Load && isTrackedLayoutTy(nd.ty, layouts) && !isStrictlyLinearTy(nd.ty)) {
      // Take an owned reference immediately so later mutable slot overwrites cannot drop it live.
      sc.promotedFieldOwned[nd.nodeId] = 1u; sc.ownKind[nd.nodeId] = ValOwnKind::Owned; continue;
    }
    if (sc.ownKind[nd.nodeId] != ValOwnKind::BorrowedView) continue;
    if ((nd.op == Op::Field || nd.op == Op::ArrayIndex || nd.op == Op::ArrayView || nd.op == Op::Guard || nd.op == Op::Cast) && !nd.src.empty())
      sc.viewContainers[nd.nodeId] = {nd.src[0]};
    else if (nd.op == Op::Where && nd.src.size() >= 3u) sc.viewContainers[nd.nodeId] = {nd.src[1], nd.src[2]};
  }

  // Promote extracted fields of an owned container to Owned when a same-sum Con
  // or Call follows (in this region or descendant SwitchArms) after the container's
  // last use, enabling FBIP Reset+Reuse and RC == 1 across calls.
  std::vector<std::vector<const UOpNode *>> nodesByRgn(sc.rgnCap);
  for (const UOpNode &nd : fg.nodes) if (nd.home < sc.rgnCap && sc.inScope[nd.home] != 0u) nodesByRgn[nd.home].push_back(&nd);
  auto isReusableCon = [](const UOpNode &nd, uint32_t sumId) {
    return sumId != UINT32_MAX && nd.op == Op::Con && nd.arg.a == sumId && nd.arg.mask == 0u && (nd.flags & NF_STATIC_CELL) == 0u;
  };
  for (RegionId r : sc.scopeRgns) {
    const RegionNode *rn = fg.findRegion(r);
    if (!rn || rn->stmts.empty() || std::none_of(rn->stmts.begin(), rn->stmts.end(), [&](UOpId s) {
          const UOpNode *sn = fg.findNode(s); return sn && sn->op == Op::Field && s < sc.origNodeCap && sc.ownKind[s] == ValOwnKind::BorrowedView;
        })) continue;

    std::vector<RegionId> descRgns, forwardRgns, backLoops;
    std::vector<uint8_t> inFwd(sc.rgnCap, 0u);
    auto addFwd = [&](RegionId tgt) {
      if (tgt >= sc.rgnCap || sc.inScope[tgt] == 0u || tgt == r || inFwd[tgt] != 0u) return;
      const RegionNode *trn = fg.findRegion(tgt); if (!trn) return;
      if (trn->kind == RegionKind::Loop && anyRegionAnc(fg, r, true, [&](const RegionNode &a) { return a.rgnId == tgt; })) {
        if (!containsId(backLoops, tgt)) backLoops.push_back(tgt);
        return;
      }
      inFwd[tgt] = 1u; forwardRgns.push_back(tgt);
    };
    for (RegionId cr : sc.scopeRgns)
      if (cr != r && anyRegionAnc(fg, cr, true, [&](const RegionNode &a) { return a.parent == r; })) {
        descRgns.push_back(cr); inFwd[cr] = 1u; forwardRgns.push_back(cr);
      }
    auto scanTargets = [&](const RegionNode *reg) {
      if (!reg) return;
      for (UOpId s : reg->stmts)
        if (const UOpNode *sn = fg.findNode(s); sn && (sn->op == Op::ArrayBuild || sn->op == Op::Range || sn->op == Op::Reduce)) addFwd(sn->arg.b);
      if (const UOpNode *tn = fg.findNode(reg->term)) forEachArgRegion(tn->arg, addFwd);
    };
    scanTargets(rn);
    for (size_t fi = 0u; fi < forwardRgns.size(); ++fi) scanTargets(fg.findRegion(forwardRgns[fi]));

    auto descMatches = [&](auto pred) {
      for (RegionId cr : descRgns) for (const UOpNode *nd : nodesByRgn[cr]) if (pred(*nd)) return true;
      return false;
    };
    const bool descHasCall = descMatches([](const UOpNode &nd) { return nd.op == Op::Call; });
    auto usedAtOrAfter = [&](size_t startIdx, UOpId val) {
      for (size_t j = startIdx; j < rn->stmts.size(); ++j)
        if (const UOpNode *jn = fg.findNode(rn->stmts[j]); jn && containsId(jn->src, val)) return true;
      if (const UOpNode *tn = fg.findNode(rn->term); tn && containsId(tn->src, val)) return true;
      for (RegionId cr : forwardRgns) for (const UOpNode *nd : nodesByRgn[cr]) if (containsId(nd->src, val)) return true;
      if (!backLoops.empty()) {
        const UOpNode *vnd = fg.findNode(val);
        for (RegionId lp : backLoops) {
          if (vnd && anyRegionAnc(fg, vnd->home, true, [&](const RegionNode &a) { return a.rgnId == lp; })) continue;
          for (RegionId cr : sc.scopeRgns)
            if (anyRegionAnc(fg, cr, true, [&](const RegionNode &a) { return a.rgnId == lp; }))
              for (const UOpNode *nd : nodesByRgn[cr]) if (containsId(nd->src, val)) return true;
        }
      }
      return false;
    };

    for (size_t i = 0u; i < rn->stmts.size(); ++i) {
      const UOpId fid = rn->stmts[i];
      if (fid >= sc.origNodeCap || sc.ownKind[fid] != ValOwnKind::BorrowedView) continue;
      const UOpNode *fnd = fg.findNode(fid);
      if (!fnd || fnd->op != Op::Field || fnd->src.empty() || isStrictlyLinearTy(fnd->ty)) continue;
      const UOpId cid = fnd->src[0];
      if (cid >= sc.origNodeCap || sc.ownKind[cid] != ValOwnKind::Owned) continue;
      const UOpNode *cnd = fg.findNode(cid);
      const uint32_t cSum = (cnd && cnd->ty.tag == TyTag::TSum) ? cnd->ty.meta : UINT32_MAX;
      size_t firstCon = rn->stmts.size(), firstCall = rn->stmts.size();
      for (size_t j = i + 1u; j < rn->stmts.size(); ++j) {
        const UOpNode *jn = fg.findNode(rn->stmts[j]); if (!jn) continue;
        if (firstCon == rn->stmts.size() && isReusableCon(*jn, cSum)) firstCon = j;
        if (firstCall == rn->stmts.size() && jn->op == Op::Call) firstCall = j;
      }
      auto survivesPastContainer = [&](size_t at) { return usedAtOrAfter(at, fid) && !usedAtOrAfter(at, cid); };
      bool promote = (firstCon < rn->stmts.size() && survivesPastContainer(firstCon)) ||
                     (firstCall < rn->stmts.size() && (survivesPastContainer(firstCall) || survivesPastContainer(firstCall + 1u))) ||
                     ((descHasCall || descMatches([&](const UOpNode &nd) { return isReusableCon(nd, cSum); })) && survivesPastContainer(rn->stmts.size()));
      if (promote) { sc.promotedFieldOwned[fid] = 1u; sc.ownKind[fid] = ValOwnKind::Owned; sc.viewContainers[fid].clear(); }
    }
  }

  sc.liveIn.assign(sc.rgnCap, std::vector<uint8_t>(sc.origNodeCap, 0u));
  for (bool changed = true; changed;) {
    changed = false;
    for (RegionId r : sc.scopeRgns) {
      const RegionNode *rn = fg.findRegion(r); if (!rn) continue;
      std::vector<uint8_t> live = sc.computeTermLive(mod, fg, layouts, fnByName, *rn);
      for (size_t i = rn->stmts.size(); i > 0u; --i) sc.stepBackwardStmt(mod, fg, layouts, fnByName, live, rn->stmts[i - 1u]);
      for (UOpId p : rn->params) if (p < sc.origNodeCap) live[p] = 0u;
      if (live != sc.liveIn[r]) { sc.liveIn[r] = std::move(live); changed = true; }
    }
  }
  return sc;
}

} // namespace idr::mem
