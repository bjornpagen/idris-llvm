// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// FBIP uniqueness & reuse pairing: transforms Drop(Full, x) + compatible Con
// into Reset(x) + Reuse with unchangedMask and sibling Drop(MaybeToken).

#include "Mem/MemoryInternal.h"

#include <bit>

namespace idr::mem {

namespace {

std::optional<uint32_t> findKnownCtorId(const FnGraph &fg, RegionId walk, UOpId valId, const LayoutTable &layouts) {
  const UOpNode *vnd = fg.findNode(valId);
  if (!vnd || vnd->ty.tag != TyTag::TSum) return std::nullopt;
  if (vnd->op == Op::Con || vnd->op == Op::Reuse) return vnd->arg.b;
  if (const SumLayoutInfo *si = layouts.findSum(vnd->ty.meta); si && si->kind == SumLayoutKind::Single) return 0u;
  std::optional<uint32_t> found;
  anyRegionAnc(fg, walk, false, [&](const RegionNode &rn) {
    const RegionNode *p = rn.parent ? fg.findRegion(*rn.parent) : nullptr;
    const UOpNode *pt = p ? fg.findNode(p->term) : nullptr;
    const UOpNode *sc = (pt && pt->op == Op::Switch && pt->src.size() == 1u) ? fg.findNode(pt->src[0]) : nullptr;
    if (!sc || sc->op != Op::Tag || sc->src.size() != 1u || sc->src[0] != valId) return false;
    for (const SwitchArm &arm : pt->arg.switchArms)
      if (arm.target == rn.rgnId && !arm.key.negative) { found = static_cast<uint32_t>(arm.key.toUInt64()); return true; }
    return false;
  });
  return found;
}

bool canReuseCell(const FnGraph &fg, RegionId rgnId, UOpId deadId, const UOpNode &conNd, const LayoutTable &layouts) {
  const UOpNode *xNd = fg.findNode(deadId);
  if (!xNd || xNd->ty.tag != TyTag::TSum || xNd->op == Op::Const || (xNd->flags & NF_STATIC_CELL) != 0u ||
      conNd.op != Op::Con || conNd.arg.mask != 0u || (conNd.flags & NF_STATIC_CELL) != 0u) return false;
  const SumLayoutInfo *xSum = layouts.findSum(xNd->ty.meta), *cSum = layouts.findSum(conNd.arg.a);
  const CtorLayout *cCtor = cSum ? cSum->findCtor(conNd.arg.b) : nullptr;
  if (!xSum || !cCtor || xSum->maxCellBytes == 0u || cCtor->isAtom || cCtor->totalBytes < 8u) return false;
  if (auto knownCid = findKnownCtorId(fg, rgnId, deadId, layouts)) {
    const CtorLayout *xCtor = xSum->findCtor(*knownCid);
    return xCtor && !xCtor->isAtom && xCtor->totalBytes == cCtor->totalBytes;
  }
  bool hasNonAtom = false;
  for (const CtorLayout &cl : xSum->ctors) { if (cl.isAtom) continue; hasNonAtom = true; if (cl.totalBytes != cCtor->totalBytes) return false; }
  return hasNonAtom;
}

bool isFullDrop(const UOpNode *nd) { return nd && nd->op == Op::Drop && static_cast<DropKind>(nd->arg.sub) == DropKind::Full && nd->src.size() == 1u; }
void turnDropToReset(UOpNode &dropNd, MemoryStats &stats) {
  dropNd.op = Op::Reset; dropNd.ty = Ty::reuseTok(); dropNd.arg = ArgPayload::none();
  if (stats.dropsInserted > 0u) --stats.dropsInserted;
  ++stats.resetsInserted;
}
uint64_t reuseUnchangedMask(const FnGraph &fg, UOpId deadId, const UOpNode &conNd) {
  uint64_t mask = 0u;
  for (size_t i = 0u, lim = std::min<size_t>(conNd.src.size(), 64u); i < lim; ++i)
    if (const UOpNode *fn = fg.findNode(conNd.src[i]); fn && fn->op == Op::Field && fn->src.size() == 1u &&
        fn->src[0] == deadId && fn->arg.a == conNd.arg.a && fn->arg.b == conNd.arg.b && fn->arg.c == static_cast<uint32_t>(i))
      mask |= (uint64_t{1} << i);
  return mask;
}
void rewriteConToReuse(const FnGraph &fg, UOpId deadId, UOpId tokId, UOpNode &conNd) {
  const uint64_t mask = reuseUnchangedMask(fg, deadId, conNd);
  conNd.op = Op::Reuse; conNd.src.insert(conNd.src.begin(), tokId); conNd.arg = ArgPayload::makeReuse(conNd.arg.a, conNd.arg.b, mask);
}
UOpId findBestConInRegion(const FnGraph &fg, RegionId rgnId, UOpId xId, const LayoutTable &layouts, size_t startIdx) {
  const RegionNode *rn = fg.findRegion(rgnId);
  if (!rn) return kNoUOp;
  UOpId best = kNoUOp; int bestScore = -1;
  for (size_t j = startIdx; j < rn->stmts.size(); ++j) {
    const UOpNode *c = fg.findNode(rn->stmts[j]);
    if (!c || !canReuseCell(fg, rgnId, xId, *c, layouts)) continue;
    if (const int sc = std::popcount(reuseUnchangedMask(fg, xId, *c)); sc > bestScore) { best = c->nodeId; bestScore = sc; }
  }
  return best;
}
std::vector<RegionId> switchArmTargets(const FnGraph &fg, RegionId rgnId) {
  std::vector<RegionId> arms;
  const RegionNode *rn = fg.findRegion(rgnId);
  const UOpNode *tn = rn ? fg.findNode(rn->term) : nullptr;
  if (tn && tn->op == Op::Switch) forEachArgRegion(tn->arg, [&](RegionId ar) { if (!containsId(arms, ar)) arms.push_back(ar); }, false);
  return arms;
}
std::string demangleIdrisFn(std::string_view raw) {
  if (raw.starts_with("idr_")) raw.remove_prefix(4u);
  if (const size_t pos = raw.rfind("__f"); pos != std::string_view::npos) raw = raw.substr(0u, pos);
  std::string out(raw); for (char &c : out) if (c == '_') c = '.'; return out;
}
std::string makeUniqRefusal(const std::string &what, const std::string &guidance) {
  return "unsupported (uniqueness): " + what + "\n  where: <module>:0:0\n  why: uniqueness\n  guidance: " + guidance;
}
bool hasPrecedingDup(const FnGraph &fg, const RegionNode &rn, size_t stopIdx, UOpId val) {
  for (size_t i = stopIdx; i > 0u; --i) {
    const UOpNode *nd = fg.findNode(rn.stmts[i - 1u]);
    if (!nd || nd->op != Op::Dup) break;
    if (!nd->src.empty() && nd->src[0] == val) return true;
  }
  return false;
}
std::optional<size_t> findParamSlot(const RegionNode *root, UOpId val) {
  if (!root) return std::nullopt;
  for (size_t pi = 0u; pi < root->params.size(); ++pi) if (root->params[pi] == val) return pi;
  return std::nullopt;
}
template <class F>
bool forEachReqArg(const UOpNode &cnd, const FnNameMap &fnByName, const std::vector<std::vector<uint8_t>> &reqUniq, F &&fn) {
  auto it = fnByName.find(cnd.arg.name); if (it == fnByName.end()) return true;
  const auto &rq = reqUniq[it->second];
  for (size_t ai = 0u; ai < cnd.src.size() && ai < rq.size(); ++ai) if (rq[ai] != 0u && !fn(cnd.src[ai])) return false;
  return true;
}
template <class F>
bool forEachCallInRegion(const FnGraph &fg, const RegionNode &rn, F &&fn) {
  for (size_t si = 0u; si < rn.stmts.size(); ++si) if (const UOpNode *nd = fg.findNode(rn.stmts[si]); nd && nd->op == Op::Call && !fn(si, *nd)) return false;
  if (const UOpNode *tn = fg.findNode(rn.term); tn && tn->op == Op::TailCall && !fn(rn.stmts.size(), *tn)) return false;
  return true;
}
bool memoCaptureRequiresUniq(const FnGraph &fg, RegionId memoR, UOpId capParam, const FnNameMap &fnByName, const std::vector<std::vector<uint8_t>> &reqUniq) {
  for (const RegionNode &rn : fg.regions) {
    if (!anyRegionAnc(fg, rn.rgnId, true, [&](const RegionNode &a) { return a.rgnId == memoR; })) continue;
    if (!forEachCallInRegion(fg, rn, [&](size_t stopIdx, const UOpNode &cnd) {
          return forEachReqArg(cnd, fnByName, reqUniq, [&](UOpId arg) { return !(arg == capParam && !hasPrecedingDup(fg, rn, stopIdx, capParam)); });
        })) return true;
  }
  return false;
}

} // namespace

void runReusePairing(FnGraph &fg, const LayoutTable &layouts, MemoryStats &stats) {
  for (const RegionNode &rn : fg.regions) {
    for (size_t i = 0u; i < rn.stmts.size(); ++i) {
      UOpNode *dropNd = fg.findNode(rn.stmts[i]);
      if (!isFullDrop(dropNd)) continue;
      const UOpId xId = dropNd->src[0], best = findBestConInRegion(fg, rn.rgnId, xId, layouts, i + 1u);
      if (best == kNoUOp) continue;
      turnDropToReset(*dropNd, stats); rewriteConToReuse(fg, xId, dropNd->nodeId, *fg.findNode(best)); ++stats.reusesPaired;
    }
  }
  const uint32_t rCap = fg.regions.empty() ? 0u : (maxRegionId(fg) + 1u);
  for (size_t ri = 0u, numRgns = fg.regions.size(); ri < numRgns; ++ri) {
    const std::vector<RegionId> rootArms = switchArmTargets(fg, fg.regions[ri].rgnId);
    if (rootArms.empty()) continue;
    for (UOpId stmtId : std::vector<UOpId>(fg.regions[ri].stmts)) {
      UOpNode *dropNd = fg.findNode(stmtId);
      if (!isFullDrop(dropNd)) continue;
      const UOpId xId = dropNd->src[0];
      std::vector<UOpId> directCon(rCap, kNoUOp); std::vector<uint8_t> hasReuse(rCap, 0u);
      std::vector<RegionId> bfs = rootArms;
      for (size_t bi = 0u; bi < bfs.size(); ++bi) {
        const RegionId cr = bfs[bi]; if (cr >= rCap) continue;
        directCon[cr] = findBestConInRegion(fg, cr, xId, layouts, 0u);
        if (directCon[cr] != kNoUOp) { hasReuse[cr] = 1u; continue; }
        for (RegionId ar : switchArmTargets(fg, cr)) bfs.push_back(ar);
      }
      for (size_t bi = bfs.size(); bi > 0u; --bi) {
        const RegionId cr = bfs[bi - 1u]; if (cr >= rCap || hasReuse[cr] != 0u) continue;
        for (RegionId ar : switchArmTargets(fg, cr)) if (ar < rCap && hasReuse[ar] != 0u) { hasReuse[cr] = 1u; break; }
      }
      if (std::none_of(rootArms.begin(), rootArms.end(), [&](RegionId ar) { return ar < rCap && hasReuse[ar] != 0u; })) continue;
      const UOpId tokId = dropNd->nodeId; turnDropToReset(*dropNd, stats);
      for (std::vector<RegionId> work = rootArms; !work.empty();) {
        const RegionId cr = work.back(); work.pop_back(); if (cr >= rCap) continue;
        if (directCon[cr] != kNoUOp) {
          if (UOpNode *c = fg.findNode(directCon[cr])) { rewriteConToReuse(fg, xId, tokId, *c); ++stats.reusesPaired; }
        } else if (hasReuse[cr] != 0u) {
          for (RegionId ar : switchArmTargets(fg, cr)) work.push_back(ar);
        } else {
          const UOpId dropTok = addDenseNode(fg, Op::Drop, Ty::unit(), cr, {tokId}, ArgPayload::makeDrop(DropKind::MaybeToken));
          if (RegionNode *crn = fg.findRegion(cr)) crn->stmts.insert(crn->stmts.begin(), dropTok);
          ++stats.dropsInserted;
        }
      }
    }
  }
}

void checkUniquenessPromises(const UIRModule &mod, const FnNameMap &fnByName, MemoryStats &stats) {
  const size_t nFns = mod.fns.size();
  std::vector<std::vector<uint8_t>> reqUniq(nFns);
  for (size_t fi = 0u; fi < nFns; ++fi) {
    const FnGraph &fg = mod.fns[fi]; reqUniq[fi].assign(fg.params.size(), 0u);
    const RegionNode *root = fg.findRegion(fg.root); if (!root) continue;
    for (size_t pi = 0u; pi < fg.params.size() && pi < root->params.size(); ++pi) {
      if (fg.params[pi].mode != OwnershipMode::Unique || fg.params[pi].ty.tag != TyTag::TSum) continue;
      const UOpId pId = root->params[pi];
      if (std::any_of(fg.nodes.begin(), fg.nodes.end(), [&](const UOpNode &nd) { return nd.op == Op::Reset && !nd.src.empty() && nd.src[0] == pId; }))
        reqUniq[fi][pi] = 1u;
    }
  }
  for (bool changed = true; changed;) {
    changed = false;
    for (size_t fi = 0u; fi < nFns; ++fi) {
      const FnGraph &fg = mod.fns[fi]; const RegionNode *root = fg.findRegion(fg.root); if (!root) continue;
      for (const RegionNode &rn : fg.regions)
        forEachCallInRegion(fg, rn, [&](size_t stopIdx, const UOpNode &cnd) {
          return forEachReqArg(cnd, fnByName, reqUniq, [&](UOpId rootSrc) {
            for (size_t step = 0u; step < 8u; ++step) {
              const UOpNode *nd = fg.findNode(rootSrc); if (!nd || nd->op != Op::Field || nd->src.empty()) break;
              rootSrc = nd->src[0];
            }
            if (!hasPrecedingDup(fg, rn, stopIdx, rootSrc))
              if (auto pi = findParamSlot(root, rootSrc); pi && reqUniq[fi][*pi] == 0u) { reqUniq[fi][*pi] = 1u; changed = true; }
            return true;
          });
        });
    }
  }
  for (size_t fi = 0u; fi < nFns; ++fi) {
    const FnGraph &fg = mod.fns[fi]; const RegionNode *root = fg.findRegion(fg.root);
    auto isExclusivelyUnpacked = [&](RegionId rgnId, UOpId cur) {
      for (size_t step = 0u; step < 32u; ++step) {
        const UOpNode *nd = fg.findNode(cur); if (!nd || nd->op != Op::Field || nd->src.empty()) break;
        const UOpId parent = nd->src[0]; uint32_t reads = 0u;
        for (const UOpNode &u : fg.nodes)
          if (u.op == Op::Field && !u.src.empty() && u.src[0] == parent && u.arg.b == nd->arg.b && u.arg.c == nd->arg.c) ++reads;
        if (reads > 1u) return false;
        cur = parent; const UOpNode *pnd = fg.findNode(cur); const auto pi = findParamSlot(root, cur);
        const bool uniqP = pi && (fg.params[*pi].mode == OwnershipMode::Unique || reqUniq[fi][*pi] != 0u);
        const bool anyDup = std::any_of(fg.nodes.begin(), fg.nodes.end(), [&](const UOpNode &u) { return u.op == Op::Dup && !u.src.empty() && u.src[0] == cur; });
        if (pnd && (pnd->op == Op::Call || pnd->op == Op::Con || uniqP) && !anyDup) return true;
        if (pi && reqUniq[fi][*pi] != 0u && anyRegionAnc(fg, rgnId, true, [&](const RegionNode &a) {
              return std::any_of(a.stmts.begin(), a.stmts.end(), [&](UOpId sid) {
                const UOpNode *s = fg.findNode(sid); return s && s->op == Op::Reset && !s->src.empty() && s->src[0] == cur;
              });
            })) return true;
      }
      return false;
    };
    auto checkCall = [&](const RegionNode &rn, size_t stopIdx, const UOpNode &cnd) {
      return forEachReqArg(cnd, fnByName, reqUniq, [&](UOpId arg) {
        if (!hasPrecedingDup(fg, rn, stopIdx, arg) || isExclusivelyUnpacked(rn.rgnId, arg)) return true;
        const std::string callee = demangleIdrisFn(cnd.arg.name);
        stats.refusalError = makeUniqRefusal("shared argument passed to in-place parameter of " + callee, "pass an unshared linear value to " + callee);
        return false;
      });
    };
    for (const RegionNode &rn : fg.regions) {
      for (size_t si = 0u; si < rn.stmts.size(); ++si) {
        const UOpNode *nd = fg.findNode(rn.stmts[si]); if (!nd) continue;
        if (nd->op == Op::Call && !checkCall(rn, si, *nd)) return;
        if (nd->op == Op::MemoDelay) {
          const RegionNode *mr = fg.findRegion(nd->arg.b); if (!mr) continue;
          for (size_t ci = 0u; ci < nd->src.size() && ci < mr->params.size(); ++ci)
            if (hasPrecedingDup(fg, rn, si, nd->src[ci]) && memoCaptureRequiresUniq(fg, mr->rgnId, mr->params[ci], fnByName, reqUniq)) {
              stats.refusalError = makeUniqRefusal("shared value captured into a suspension that rebuilds it in place",
                                                   "finish reading the value before capturing it into a suspension");
              return;
            }
        }
      }
      if (const UOpNode *tn = fg.findNode(rn.term); tn && tn->op == Op::TailCall && !checkCall(rn, rn.stmts.size(), *tn)) return;
    }
  }
}

} // namespace idr::mem
