// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Heap-read anchoring, operand borrow/consume classification, field-ownership
// promotion, and backward liveness fixpoint for Perceus.

#include "Mem/MemoryInternal.h"

#include <algorithm>
#include <utility>
#include <vector>

namespace idr::mem {

namespace {

void collectFloatingPureDeps(const FnGraph &fg, const std::vector<uint8_t> &isScheduled,
                             UOpId rootVal, std::vector<UOpId> &outBorrowed) {
  std::vector<UOpId> work{rootVal}, seen;
  while (!work.empty()) {
    const UOpId cur = work.back();
    work.pop_back();
    if (containsId(seen, cur)) continue;
    seen.push_back(cur);
    const UOpNode *nd = fg.findNode(cur);
    if (!nd || nd->op == Op::Param || (cur < isScheduled.size() && isScheduled[cur] != 0u) ||
        opRole(nd->op) != OpRole::RolePure) {
      continue;
    }
    for (UOpId s : nd->src) {
      if (const UOpNode *sn = fg.findNode(s); sn && isPerceusTrackedTy(sn->ty) && sn->op != Op::Const) {
        outBorrowed.push_back(s);
      }
      work.push_back(s);
    }
  }
}

} // namespace

void anchorFloatingHeapReads(FnGraph &fg) {
  if (fg.nodes.empty()) return;
  const uint32_t nCap = maxNodeId(fg) + 1u, rCap = maxRegionId(fg) + 1u;
  std::vector<uint8_t> inStmts(nCap, 0u);
  for (const RegionNode &rn : fg.regions) for (UOpId s : rn.stmts) if (s < nCap) inStmts[s] = 1u;
  std::vector<std::vector<UOpId>> floating(rCap);
  for (const UOpNode &nd : fg.nodes) {
    if (nd.home >= rCap || inStmts[nd.nodeId] != 0u) continue;
    bool anchor = nd.op == Op::Field || nd.op == Op::Tag || nd.op == Op::ArrayIndex ||
                  (nd.op == Op::Cast && nd.ty.tag == TyTag::TBig) ||
                  (opRole(nd.op) == OpRole::RolePure && nd.op != Op::Const &&
                   std::any_of(nd.src.begin(), nd.src.end(), [&](UOpId s) {
                     const UOpNode *sn = fg.findNode(s);
                     return sn && isPerceusTrackedTy(sn->ty);
                   }));
    if (anchor) floating[nd.home].push_back(nd.nodeId);
  }
  for (RegionNode &rn : fg.regions) {
    auto &flt = floating[rn.rgnId];
    std::sort(flt.begin(), flt.end());
    for (UOpId fid : flt) {
      const UOpNode *fnd = fg.findNode(fid);
      if (!fnd) continue;
      size_t pos = 0u;
      std::vector<UOpId> work(fnd->src.begin(), fnd->src.end());
      std::vector<uint8_t> vis(nCap, 0u);
      while (!work.empty()) {
        const UOpId s = work.back();
        work.pop_back();
        if (s >= nCap || vis[s] != 0u) continue;
        vis[s] = 1u;
        if (auto it = std::find(rn.stmts.begin(), rn.stmts.end(), s); it != rn.stmts.end()) {
          pos = std::max(pos, static_cast<size_t>(it - rn.stmts.begin()) + 1u);
        } else if (const UOpNode *sn = fg.findNode(s); sn && opRole(sn->op) == OpRole::RolePure) {
          work.insert(work.end(), sn->src.begin(), sn->src.end());
        }
      }
      rn.stmts.insert(rn.stmts.begin() + static_cast<std::ptrdiff_t>(pos), fid);
      inStmts[fid] = 1u;
    }
  }
}

OperandRoles classifyNodeOperands(const UIRModule &mod, const FnGraph &fg, const FnNameMap &fnByName,
                                  const std::vector<uint8_t> &isScheduled, const UOpNode &nd) {
  OperandRoles roles;
  auto addRole = [&](UOpId id, bool borrow) {
    if (const UOpNode *sn = fg.findNode(id); sn && isPerceusTrackedTy(sn->ty) && sn->op != Op::Const) {
      (borrow ? roles.borrowed : roles.consumed).push_back(id);
    }
    collectFloatingPureDeps(fg, isScheduled, id, roles.borrowed);
  };
  auto addByParams = [&](const std::vector<FnParam> *ps) {
    for (size_t i = 0u; i < nd.src.size(); ++i) {
      addRole(nd.src[i], ps && i < ps->size() && (*ps)[i].mode == OwnershipMode::Borrow);
    }
  };

  switch (nd.op) {
  case Op::Con: case Op::MemoDelay: for (UOpId s : nd.src) addRole(s, false); break;
  case Op::Reuse: for (size_t i = 1u; i < nd.src.size(); ++i) addRole(nd.src[i], false); break;
  case Op::Reset: case Op::Drop: case Op::Return: if (!nd.src.empty()) addRole(nd.src[0], false); break;
  case Op::MemoForce:
    if (!nd.src.empty()) addRole(nd.src[0], static_cast<MemoMode>(nd.arg.sub) != MemoMode::Consume);
    break;
  case Op::Hole:
    if (static_cast<HoleKind>(nd.arg.sub) == HoleKind::Fill) {
      if (nd.src.size() >= 2u) addRole(nd.src[1], false);
    } else {
      for (UOpId s : nd.src) addRole(s, true);
    }
    break;
  case Op::Exchange:
    for (size_t i = 0u; i < std::min<size_t>(nd.src.size(), 3u); ++i) addRole(nd.src[i], i < 2u);
    break;
  case Op::StrWrite: for (size_t i = 0u; i < nd.src.size(); ++i) addRole(nd.src[i], i != 0u); break;
  case Op::Call: case Op::TailCall: {
    auto it = fnByName.find(nd.arg.name);
    addByParams(it != fnByName.end() ? &mod.fns[it->second].params : nullptr);
    break;
  }
  case Op::ExtCall: {
    const ExtSym *sym = resolveExtSym(nd.arg);
    addByParams(sym ? &sym->params : nullptr);
    break;
  }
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
  std::vector<UOpId> work{rootVal};
  while (!work.empty()) {
    const UOpId cur = work.back();
    work.pop_back();
    if (cur >= origNodeCap || ownKind[cur] == ValOwnKind::Unmanaged || live[cur] != 0u) continue;
    live[cur] = 1u;
    work.insert(work.end(), viewContainers[cur].begin(), viewContainers[cur].end());
  }
}

void PerceusScope::markRoles(std::vector<uint8_t> &live, const OperandRoles &roles) const {
  for (UOpId u : roles.consumed) markLive(live, u);
  for (UOpId u : roles.borrowed) markLive(live, u);
}

void PerceusScope::unionChildMinusParams(const FnGraph &fg, std::vector<uint8_t> &live,
                                         RegionId childR) const {
  if (childR >= rgnCap || inScope[childR] == 0u) return;
  unionMask(live, liveIn[childR]);
  if (const RegionNode *crn = fg.findRegion(childR)) {
    for (UOpId p : crn->params) if (p < origNodeCap) live[p] = 0u;
  }
}

void PerceusScope::stepBackwardStmt(const UIRModule &mod, const FnGraph &fg, const FnNameMap &fnByName,
                                    std::vector<uint8_t> &live, UOpId sid) const {
  if (sid < origNodeCap) live[sid] = 0u;
  const UOpNode *sn = fg.findNode(sid);
  if (!sn) return;
  if (sn->op == Op::ArrayBuild || sn->op == Op::Range || sn->op == Op::Reduce) {
    unionChildMinusParams(fg, live, sn->arg.b);
  }
  markRoles(live, classifyNodeOperands(mod, fg, fnByName, isScheduled, *sn));
}

std::vector<uint8_t> PerceusScope::computeTermLive(const UIRModule &mod, const FnGraph &fg,
                                                   const FnNameMap &fnByName,
                                                   const RegionNode &rn) const {
  std::vector<uint8_t> live(origNodeCap, 0u);
  const UOpNode *tn = fg.findNode(rn.term);
  if (!tn) return live;
  auto unionR = [&](RegionId r) { if (r < rgnCap && inScope[r] != 0u) unionMask(live, liveIn[r]); };
  if (tn->op == Op::Switch) {
    for (const SwitchArm &arm : tn->arg.switchArms) unionR(arm.target);
    unionR(tn->arg.b);
  } else if (tn->op == Op::Wait) {
    unionR(tn->arg.b); unionR(tn->arg.c);
  } else if (tn->op == Op::Jump) {
    unionChildMinusParams(fg, live, tn->arg.b);
  }
  markRoles(live, classifyNodeOperands(mod, fg, fnByName, isScheduled, *tn));
  return live;
}

PerceusScope analyzePerceusScope(const UIRModule &mod, const FnGraph &fg, RegionId scopeRoot,
                                 const FnNameMap &fnByName) {
  PerceusScope sc;
  sc.origNodeCap = maxNodeId(fg) + 1u;
  sc.rgnCap = maxRegionId(fg) + 1u;
  sc.inScope.assign(sc.rgnCap, 0u);
  sc.inScope[scopeRoot] = 1u;
  for (std::vector<RegionId> work{scopeRoot}; !work.empty();) {
    const RegionId r = work.back();
    work.pop_back();
    sc.scopeRgns.push_back(r);
    for (const RegionNode &c : fg.regions) {
      if (c.parent == r && !isIsolatedRegionKind(c.kind) && sc.inScope[c.rgnId] == 0u) {
        sc.inScope[c.rgnId] = 1u;
        work.push_back(c.rgnId);
      }
    }
  }

  sc.ownKind.assign(sc.origNodeCap, ValOwnKind::Unmanaged);
  sc.viewContainers.resize(sc.origNodeCap);
  sc.promotedFieldOwned.assign(sc.origNodeCap, 0u);
  sc.isScheduled.assign(sc.origNodeCap, 0u);
  for (RegionId r : sc.scopeRgns) {
    if (const RegionNode *rn = fg.findRegion(r)) {
      for (UOpId s : rn->stmts) if (s < sc.origNodeCap) sc.isScheduled[s] = 1u;
    }
  }
  for (const UOpNode &nd : fg.nodes) {
    sc.ownKind[nd.nodeId] = classifyValue(nd);
    if (nd.op == Op::Load && isPerceusTrackedTy(nd.ty) && !isStrictlyLinearTy(nd.ty)) {
      // Mutable container slots (IORef/IOArray/LArray) may be overwritten by a
      // later Store or IO call before the loaded value's last use; take an
      // owned reference immediately so the slot overwrite cannot drop it live.
      sc.promotedFieldOwned[nd.nodeId] = 1u;
      sc.ownKind[nd.nodeId] = ValOwnKind::Owned;
      continue;
    }
    if (sc.ownKind[nd.nodeId] != ValOwnKind::BorrowedView) continue;
    if ((nd.op == Op::Field || nd.op == Op::ArrayIndex ||
         nd.op == Op::ArrayView || nd.op == Op::Guard || nd.op == Op::Cast) && !nd.src.empty()) {
      sc.viewContainers[nd.nodeId] = {nd.src[0]};
    } else if (nd.op == Op::Where && nd.src.size() >= 3u) {
      sc.viewContainers[nd.nodeId] = {nd.src[1], nd.src[2]};
    }
  }

  // Promote extracted fields of an owned container to Owned when a same-sum Con
  // or Call follows after the container's last use (enabling FBIP Reset+Reuse
  // and RC == 1 preservation across monadic loops).
  for (RegionId r : sc.scopeRgns) {
    const RegionNode *rn = fg.findRegion(r);
    if (!rn || rn->stmts.size() < 2u) continue;
    auto usedAtOrAfter = [&](size_t startIdx, UOpId val) {
      for (size_t j = startIdx; j < rn->stmts.size(); ++j) {
        if (const UOpNode *jn = fg.findNode(rn->stmts[j]); jn && containsId(jn->src, val)) return true;
      }
      if (const UOpNode *tn = fg.findNode(rn->term); tn && containsId(tn->src, val)) return true;
      for (RegionId cr : sc.scopeRgns) {
        if (cr == r || !anyScopeAncestor(fg, cr, true, [&](const RegionNode &a) { return a.parent == r; })) {
          continue;
        }
        for (const UOpNode &nd : fg.nodes) if (nd.home == cr && containsId(nd.src, val)) return true;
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
        const UOpNode *jn = fg.findNode(rn->stmts[j]);
        if (!jn) continue;
        if (firstCon == rn->stmts.size() && jn->op == Op::Con && jn->arg.a == cSum &&
            jn->arg.mask == 0u && (jn->flags & NF_STATIC_CELL) == 0u) firstCon = j;
        if (firstCall == rn->stmts.size() && jn->op == Op::Call) firstCall = j;
      }
      const bool promote =
          firstCon < rn->stmts.size()
              ? (usedAtOrAfter(firstCon, fid) && !usedAtOrAfter(firstCon, cid))
              : (firstCall < rn->stmts.size() && usedAtOrAfter(firstCall + 1u, fid) &&
                 !usedAtOrAfter(firstCall + 1u, cid));
      if (promote) {
        sc.promotedFieldOwned[fid] = 1u;
        sc.ownKind[fid] = ValOwnKind::Owned;
        sc.viewContainers[fid].clear();
      }
    }
  }

  sc.liveIn.assign(sc.rgnCap, std::vector<uint8_t>(sc.origNodeCap, 0u));
  for (bool changed = true; changed;) {
    changed = false;
    for (RegionId r : sc.scopeRgns) {
      const RegionNode *rn = fg.findRegion(r);
      if (!rn) continue;
      std::vector<uint8_t> live = sc.computeTermLive(mod, fg, fnByName, *rn);
      for (size_t i = rn->stmts.size(); i > 0u; --i) sc.stepBackwardStmt(mod, fg, fnByName, live, rn->stmts[i - 1u]);
      for (UOpId p : rn->params) if (p < sc.origNodeCap) live[p] = 0u;
      if (live != sc.liveIn[r]) { sc.liveIn[r] = std::move(live); changed = true; }
    }
  }
  return sc;
}

} // namespace idr::mem
