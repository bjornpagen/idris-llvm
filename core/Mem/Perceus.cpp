// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Exact Perceus DUP/DROP insertion, O(|N|) dead-parameter stripping, and
// top-level runMemoryPass orchestration.

#include "Mem/MemoryInternal.h"

#include <utility>
#include <vector>

namespace idr {

namespace {

using namespace idr::mem;

std::vector<std::pair<UOpId, uint32_t>> countMultiplicities(const std::vector<UOpId> &ids) {
  std::vector<std::pair<UOpId, uint32_t>> out;
  for (UOpId u : ids) {
    auto it = std::find_if(out.begin(), out.end(), [&](const auto &p) { return p.first == u; });
    if (it != out.end()) ++it->second;
    else out.emplace_back(u, 1u);
  }
  return out;
}

void runPerceusForScope(const UIRModule &mod, FnGraph &fg, RegionId scopeRoot,
                        const FnNameMap &fnByName, MemoryStats &stats) {
  if (fg.nodes.empty() || fg.regions.empty()) return;
  const PerceusScope sc = analyzePerceusScope(mod, fg, scopeRoot, fnByName);
  const uint32_t nCap = sc.origNodeCap, rCap = sc.rgnCap;

  std::vector<std::vector<uint8_t>> ownedAtEntry(rCap, std::vector<uint8_t>(nCap, 0u));
  std::vector<uint8_t> hasEntry(rCap, 0u), queued(rCap, 0u);
  hasEntry[scopeRoot] = queued[scopeRoot] = 1u;
  std::vector<RegionId> order{scopeRoot};

  auto enqueueChild = [&](RegionId childR, const std::vector<uint8_t> &ownedOut, bool maskLive) {
    if (childR >= rCap || sc.inScope[childR] == 0u) return;
    if (hasEntry[childR] == 0u) {
      ownedAtEntry[childR] = ownedOut;
      if (maskLive) for (uint32_t i = 0u; i < nCap; ++i) ownedAtEntry[childR][i] &= sc.liveIn[childR][i];
      hasEntry[childR] = 1u;
    }
    if (queued[childR] == 0u) { queued[childR] = 1u; order.push_back(childR); }
  };
  auto emitDup = [&](RegionId home, UOpId val, std::vector<UOpId> &out) {
    if (const UOpNode *vn = fg.findNode(val); !vn || isStrictlyLinearTy(vn->ty)) return;
    out.push_back(appendNode(fg, Op::Dup, NF_NONE, Ty::unit(), home, {val}, ArgPayload::none()));
    ++stats.dupsInserted;
  };
  auto emitDrop = [&](RegionId home, UOpId val, std::vector<UOpId> &out) {
    if (const UOpNode *vn = fg.findNode(val)) {
      out.push_back(appendNode(fg, Op::Drop, NF_NONE, Ty::unit(), home, {val},
                               ArgPayload::makeDrop(dropKindForTy(vn->ty))));
      ++stats.dropsInserted;
    }
  };
  auto dropDead = [&](RegionId home, std::vector<uint8_t> &owned,
                      const std::vector<uint8_t> *kA, const std::vector<uint8_t> *kB,
                      std::vector<UOpId> &out) {
    for (uint32_t v = 0u; v < nCap; ++v) {
      if (owned[v] != 0u && (!kA || (*kA)[v] == 0u) && (!kB || (*kB)[v] == 0u)) {
        emitDrop(home, v, out);
        owned[v] = 0u;
      }
    }
  };
  auto consumeOperands = [&](RegionId home, const OperandRoles &roles,
                             const std::vector<uint8_t> &keepMask, std::vector<uint8_t> &owned,
                             std::vector<UOpId> &out) {
    for (const auto &[u, cnt] : countMultiplicities(roles.consumed)) {
      if (u >= nCap) continue;
      if (sc.ownKind[u] == ValOwnKind::Owned && owned[u] != 0u) {
        const bool keep = (keepMask[u] != 0u) || containsId(roles.borrowed, u);
        for (uint32_t d = 0u, dups = keep ? cnt : (cnt - 1u); d < dups; ++d) emitDup(home, u, out);
        if (!keep) owned[u] = 0u;
      } else if (sc.ownKind[u] == ValOwnKind::Borrowed || sc.ownKind[u] == ValOwnKind::BorrowedView) {
        for (uint32_t d = 0u; d < cnt; ++d) emitDup(home, u, out);
      }
    }
  };

  const std::vector<uint8_t> emptyMask(nCap, 0u);
  for (size_t qi = 0u; qi < order.size(); ++qi) {
    const RegionId r = order[qi];
    const RegionNode *rnConst = fg.findRegion(r);
    if (!rnConst) continue;
    const std::vector<UOpId> origParams = rnConst->params, origStmts = rnConst->stmts;
    const UOpId origTerm = rnConst->term;
    const RegionKind rKind = rnConst->kind;

    std::vector<std::vector<uint8_t>> liveAfterStmt(origStmts.size());
    std::vector<uint8_t> liveAtStart = sc.computeTermLive(mod, fg, fnByName, *rnConst);
    for (size_t i = origStmts.size(); i > 0u; --i) {
      liveAfterStmt[i - 1u] = liveAtStart;
      sc.stepBackwardStmt(mod, fg, fnByName, liveAtStart, origStmts[i - 1u]);
    }

    std::vector<uint8_t> owned = ownedAtEntry[r];
    std::vector<UOpId> newStmts;
    newStmts.reserve(origStmts.size() + 8u);

    if (rKind == RegionKind::SwitchArm || rKind == RegionKind::WaitResume ||
        rKind == RegionKind::WaitCancel) {
      dropDead(r, owned, &sc.liveIn[r], nullptr, newStmts);
    }
    for (UOpId p : origParams) {
      if (p < nCap && sc.ownKind[p] == ValOwnKind::Owned) {
        if (liveAtStart[p] == 0u) emitDrop(r, p, newStmts);
        else owned[p] = 1u;
      }
    }

    for (size_t i = 0u; i < origStmts.size(); ++i) {
      const UOpId sid = origStmts[i];
      const UOpNode sCopy = *fg.findNode(sid);
      const auto &liveAfter = liveAfterStmt[i];
      const bool hasChildBody =
          sCopy.op == Op::ArrayBuild || sCopy.op == Op::Range || sCopy.op == Op::Reduce;
      if (hasChildBody) enqueueChild(sCopy.arg.b, emptyMask, false);

      const OperandRoles roles = classifyNodeOperands(mod, fg, fnByName, sc.isScheduled, sCopy);
      std::vector<uint8_t> needDuring(nCap, 0u);
      if (hasChildBody) sc.unionChildMinusParams(fg, needDuring, sCopy.arg.b);
      for (UOpId b : roles.borrowed) sc.markLive(needDuring, b);
      for (UOpId c : roles.consumed) if (c < nCap) needDuring[c] = 1u;

      consumeOperands(r, roles, liveAfter, owned, newStmts);
      dropDead(r, owned, &liveAfter, &needDuring, newStmts);
      newStmts.push_back(sid);
      if (sid < nCap && sc.ownKind[sid] == ValOwnKind::Owned) {
        if (sc.promotedFieldOwned[sid] != 0u) {
          if (liveAfter[sid] != 0u) { emitDup(r, sid, newStmts); owned[sid] = 1u; }
        } else if (liveAfter[sid] == 0u) emitDrop(r, sid, newStmts);
        else owned[sid] = 1u;
      }
      dropDead(r, owned, &liveAfter, nullptr, newStmts);
    }

    UOpId finalTerm = origTerm;
    const UOpNode termCopy = *fg.findNode(origTerm);
    const OperandRoles termRoles = classifyNodeOperands(mod, fg, fnByName, sc.isScheduled, termCopy);
    if (termCopy.op == Op::Return) {
      consumeOperands(r, termRoles, emptyMask, owned, newStmts);
      dropDead(r, owned, nullptr, nullptr, newStmts);
    } else if (termCopy.op == Op::TailCall) {
      std::vector<uint8_t> borAtTail(nCap, 0u);
      for (UOpId b : termRoles.borrowed) sc.markLive(borAtTail, b);
      bool demote = false;
      for (uint32_t v = 0u; v < nCap; ++v) if (owned[v] != 0u && borAtTail[v] != 0u) { demote = true; break; }
      consumeOperands(r, termRoles, borAtTail, owned, newStmts);
      if (demote) {
        dropDead(r, owned, &borAtTail, nullptr, newStmts);
        UOpNode *tn = fg.findNode(origTerm); tn->op = Op::Call; tn->ty = fg.retTy;
        newStmts.push_back(origTerm);
        finalTerm = appendNode(fg, Op::Return, NF_NONE, Ty::unit(), r, {origTerm}, ArgPayload::none());
      }
      dropDead(r, owned, nullptr, nullptr, newStmts);
    } else if (termCopy.op == Op::Switch || termCopy.op == Op::Wait) {
      std::vector<RegionId> children{termCopy.arg.b};
      if (termCopy.op == Op::Switch) {
        for (const SwitchArm &arm : termCopy.arg.switchArms) children.push_back(arm.target);
      } else children.push_back(termCopy.arg.c);
      std::vector<uint8_t> liveAny(nCap, 0u);
      for (RegionId cr : children) if (cr < rCap && sc.inScope[cr] != 0u) unionMask(liveAny, sc.liveIn[cr]);
      dropDead(r, owned, &liveAny, nullptr, newStmts);
      for (RegionId cr : children) enqueueChild(cr, owned, false);
    } else if (termCopy.op == Op::Jump) {
      std::vector<uint8_t> keepAcross(nCap, 0u);
      sc.unionChildMinusParams(fg, keepAcross, termCopy.arg.b);
      consumeOperands(r, termRoles, keepAcross, owned, newStmts);
      dropDead(r, owned, &keepAcross, nullptr, newStmts);
      enqueueChild(termCopy.arg.b, owned, true);
    }
    if (RegionNode *rnMut = fg.findRegion(r)) { rnMut->stmts = std::move(newStmts); rnMut->term = finalTerm; }
  }
}

// Strip unused parameters from internally-called functions using an O(|N|)
// callee->callSite index, eliminating false liveness before BorrowInfer/Perceus.
void eliminateDeadParams(UIRModule &mod, const FnNameMap &fnByName) {
  std::vector<std::vector<std::pair<size_t, size_t>>> callSites(mod.fns.size());
  for (size_t ci = 0u; ci < mod.fns.size(); ++ci) {
    const auto &nodes = mod.fns[ci].nodes;
    for (size_t ni = 0u; ni < nodes.size(); ++ni) {
      if (nodes[ni].op == Op::Call || nodes[ni].op == Op::TailCall) {
        if (auto it = fnByName.find(nodes[ni].arg.name); it != fnByName.end()) callSites[it->second].push_back({ci, ni});
      }
    }
  }
  for (bool changed = true; changed;) {
    changed = false;
    for (size_t fi = 0u; fi < mod.fns.size(); ++fi) {
      FnGraph &fg = mod.fns[fi];
      if (callSites[fi].empty() || fg.fnName == "idris_main" || fg.params.empty()) continue;
      RegionNode *root = fg.findRegion(fg.root);
      if (!root || root->params.size() != fg.params.size()) continue;
      std::vector<uint8_t> keep(fg.params.size(), 0u);
      for (const UOpNode &nd : fg.nodes)
        for (UOpId s : nd.src) for (size_t pi = 0u; pi < root->params.size(); ++pi) if (root->params[pi] == s) keep[pi] = 1u;
      if (std::all_of(keep.begin(), keep.end(), [](uint8_t k) { return k != 0u; })) continue;
      changed = true;
      std::vector<FnParam> newParams; std::vector<UOpId> newRootParams;
      uint32_t nextIdx = 0u;
      for (size_t pi = 0u; pi < fg.params.size(); ++pi) {
        if (keep[pi] == 0u) continue;
        newParams.push_back(fg.params[pi]); newRootParams.push_back(root->params[pi]);
        if (UOpNode *pn = fg.findNode(root->params[pi])) pn->arg.a = nextIdx;
        ++nextIdx;
      }
      fg.params = std::move(newParams); root->params = std::move(newRootParams);
      for (auto [ci, ni] : callSites[fi]) {
        UOpNode &nd = mod.fns[ci].nodes[ni];
        if (nd.src.size() != keep.size()) continue;
        std::vector<UOpId> filtered; filtered.reserve(nextIdx);
        for (size_t pi = 0u; pi < keep.size(); ++pi) if (keep[pi] != 0u) filtered.push_back(nd.src[pi]);
        nd.src = std::move(filtered);
      }
    }
  }
}

} // namespace

MemoryStats runMemoryPass(UIRModule &mod, const LayoutTable &layouts) {
  MemoryStats stats;
  const ModuleProps props = analyzeModule(mod);
  mem::runStaticPromotion(mod, props, stats);

  mem::FnNameMap fnByName;
  fnByName.reserve(mod.fns.size());
  for (size_t i = 0u; i < mod.fns.size(); ++i) fnByName.emplace(mod.fns[i].fnName, i);

  eliminateDeadParams(mod, fnByName);
  mem::runBorrowInference(mod, layouts, fnByName, stats);
  for (FnGraph &fg : mod.fns) {
    mem::anchorFloatingHeapReads(fg);
    std::vector<RegionId> scopeRoots{fg.root};
    for (const RegionNode &rn : fg.regions) {
      if (rn.rgnId != fg.root && mem::isIsolatedRegionKind(rn.kind)) scopeRoots.push_back(rn.rgnId);
    }
    for (RegionId rootR : scopeRoots) runPerceusForScope(mod, fg, rootR, fnByName, stats);
  }
  for (FnGraph &fg : mod.fns) mem::runReusePairing(fg, layouts, stats);
  mem::checkUniquenessPromises(mod, fnByName, stats);
  return stats;
}

} // namespace idr
