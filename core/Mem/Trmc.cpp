// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Tail Recursion Modulo Cons (TRMC): rewrites self-recursive constructor-chain
// functions into destination-passing Op::Hole + Op::Loop (NF_TRMC_LOOP) loops.

#include "Mem/TailInternal.h"

#include <algorithm>
#include <utility>
#include <vector>

namespace idr::tail {

namespace {

bool isTrmcCtorNode(const UIRModule &mod, const LayoutTable &layouts, const UOpNode &nd) {
  if (nd.op == Op::Con) {
    if (nd.arg.mask != 0u || (nd.flags & NF_STATIC_CELL) != 0u) return false;
  } else if (nd.op != Op::Reuse || nd.src.empty()) {
    return false;
  }
  const SumDecl *sumDecl = mod.findSum(nd.arg.a);
  const SumLayoutInfo *sl = layouts.findSum(nd.arg.a);
  const CtorLayout *cl = sl ? sl->findCtor(nd.arg.b) : nullptr;
  return sumDecl && nd.arg.b < sumDecl->ctors.size() &&
         (!sl || sl->kind != SumLayoutKind::ZeroWord) && (!cl || !cl->isAtom);
}

struct TrmcArm {
  RegionId rgnId = kNoRegion;
  UOpId callId = kNoUOp, topId = kNoUOp, botId = kNoUOp;
  uint32_t holeFieldIdx = 0u;
  bool botIsReuse = false;
};

} // namespace

bool lowerTrmcInFn(const UIRModule &mod, FnGraph &fg, const LayoutTable &layouts) {
  if (fg.retTy.tag != TyTag::TSum || fg.nodes.empty() || fg.regions.empty() || hasLoopBlockingOps(fg)) {
    return false;
  }

  const std::vector<uint32_t> useCounts = computeUseCounts(fg);
  std::vector<TrmcArm> trmcArms;

  for (const RegionNode &rn : fg.regions) {
    if (!isFnReturningRegion(fg, rn.rgnId) || rn.stmts.size() < 2u) continue;
    const UOpNode *term = fg.findNode(rn.term);
    if (!term || term->op != Op::Return || term->src.size() != 1u) continue;

    const UOpId topId = term->src[0];
    const UOpNode *topNd = fg.findNode(topId);
    if (!topNd || topNd->home != rn.rgnId || topNd->ty != fg.retTy ||
        topId >= useCounts.size() || useCounts[topId] != 1u ||
        !findStmtIndex(rn, topId).has_value() || !isTrmcCtorNode(mod, layouts, *topNd)) {
      continue;
    }

    std::vector<UOpId> chain{topId};
    UOpId curId = topId, foundBotId = kNoUOp, foundCallId = kNoUOp;
    size_t foundCallIdx = 0u;
    uint32_t foundHoleIdx = 0u;
    bool foundBotReuse = false;

    for (size_t depth = 0u; depth < 8u; ++depth) {
      const UOpNode *curNd = fg.findNode(curId);
      if (!curNd) break;
      const SumDecl *sumDecl = mod.findSum(curNd->arg.a);
      if (!sumDecl || curNd->arg.b >= sumDecl->ctors.size()) break;
      const bool isReuse = (curNd->op == Op::Reuse);
      const size_t fOff = isReuse ? 1u : 0u;

      bool hasSelf = false;
      size_t bestCallIdx = 0u;
      uint32_t bestHoleIdx = 0u;
      UOpId bestCallId = kNoUOp;
      for (size_t si = fOff; si < curNd->src.size(); ++si) {
        const uint32_t fi = static_cast<uint32_t>(si - fOff);
        if (fi >= 64u || fi >= sumDecl->ctors[curNd->arg.b].size() ||
            sumDecl->ctors[curNd->arg.b][fi] != fg.retTy) continue;
        const UOpId fid = curNd->src[si];
        const UOpNode *fNd = fg.findNode(fid);
        if (!fNd || fNd->op != Op::Call || fNd->arg.name != fg.fnName ||
            fNd->src.size() != fg.params.size() || fNd->home != rn.rgnId ||
            fid >= useCounts.size() || useCounts[fid] != 1u) continue;
        if (auto cIdx = findStmtIndex(rn, fid); cIdx && (!hasSelf || *cIdx > bestCallIdx)) {
          hasSelf = true; bestCallIdx = *cIdx; bestHoleIdx = fi; bestCallId = fid;
        }
      }
      if (hasSelf) {
        foundBotId = curId; foundCallId = bestCallId; foundCallIdx = bestCallIdx;
        foundHoleIdx = bestHoleIdx; foundBotReuse = isReuse;
        break;
      }

      const auto curStmtIdx = findStmtIndex(rn, curId);
      if (!curStmtIdx) break;
      bool stepped = false;
      size_t bestNextIdx = 0u;
      UOpId bestNextId = kNoUOp;
      for (size_t si = fOff; si < curNd->src.size(); ++si) {
        const UOpId fid = curNd->src[si];
        if (std::find(chain.begin(), chain.end(), fid) != chain.end()) continue;
        const UOpNode *fNd = fg.findNode(fid);
        if (!fNd || fNd->home != rn.rgnId || fid >= useCounts.size() || useCounts[fid] != 1u ||
            !isTrmcCtorNode(mod, layouts, *fNd)) continue;
        if (auto nIdx = findStmtIndex(rn, fid); nIdx && *nIdx < *curStmtIdx &&
            (!stepped || *nIdx > bestNextIdx)) {
          stepped = true; bestNextIdx = *nIdx; bestNextId = fid;
        }
      }
      if (!stepped) break;
      chain.push_back(bestNextId);
      curId = bestNextId;
    }

    if (foundCallId == kNoUOp) continue;
    if (hasCleanTrailingGap(fg, rn, foundCallIdx, foundCallId,
                            [&](UOpId sid) { return std::find(chain.begin(), chain.end(), sid) != chain.end(); })) {
      trmcArms.push_back({rn.rgnId, foundCallId, topId, foundBotId, foundHoleIdx, foundBotReuse});
    }
  }
  if (trmcArms.empty()) return false;
  // A function lowered to a stack-allocated hole.root must have no remaining
  // non-tail self-calls, or FrameCycles would later split it across musttail
  // and invalidate the stack slot holding hole.root.
  for (const UOpNode &nd : fg.nodes) {
    if (nd.op == Op::Call && nd.arg.name == fg.fnName && isFnReturningRegion(fg, nd.home) &&
        std::none_of(trmcArms.begin(), trmcArms.end(), [&](const TrmcArm &a) { return a.callId == nd.nodeId; })) {
      return false;
    }
  }

  const Ty holeTy = Ty::holePtr(fg.retTy);
  const StateLoopInfo lp = wrapFnBodyInStateLoop(
      fg, holeTy, OwnershipMode::Owned, Op::Hole, ArgPayload::makeHole(HoleKind::Root), true);
  std::vector<uint8_t> removedNodes(static_cast<size_t>(maxNodeId(fg)) + 16u, 0u);

  for (const TrmcArm &arm : trmcArms) {
    std::vector<UOpId> callArgs;
    if (const UOpNode *c = fg.findNode(arm.callId)) callArgs = c->src;
    if (arm.callId >= removedNodes.size()) removedNodes.resize(arm.callId + 1u, 0u);
    removedNodes[arm.callId] = 1u;
    if (arm.botIsReuse) {
      const UOpId placeholderId = appendNode(fg, Op::Const, NF_NONE, fg.retTy, arm.rgnId, {},
                                             ArgPayload::makeConst(ConstVal::atom(fg.retTy.meta, 0u)));
      if (UOpNode *botNd = fg.findNode(arm.botId)) {
        botNd->src[1u + static_cast<size_t>(arm.holeFieldIdx)] = placeholderId;
        botNd->arg = ArgPayload::makeReuse(botNd->arg.a, botNd->arg.b, botNd->arg.mask & ~(uint64_t{1} << arm.holeFieldIdx));
      }
    } else if (UOpNode *botNd = fg.findNode(arm.botId)) {
      botNd->src.erase(botNd->src.begin() + static_cast<std::ptrdiff_t>(arm.holeFieldIdx));
      botNd->arg = ArgPayload::makeCon(botNd->arg.a, botNd->arg.b, uint64_t{1} << arm.holeFieldIdx);
    }
    const UOpId fillId = appendNode(fg, Op::Hole, NF_NONE, Ty::unit(), arm.rgnId, {lp.loopStateId, arm.topId}, ArgPayload::makeHole(HoleKind::Fill));
    const UOpId nextHoleId = appendNode(fg, Op::Hole, NF_NONE, holeTy, arm.rgnId, {arm.botId}, ArgPayload::makeHole(HoleKind::Field, arm.holeFieldIdx));
    if (RegionNode *arn = fg.findRegion(arm.rgnId)) {
      if (auto cPos = findStmtIndex(*arn, arm.callId)) arn->stmts.erase(arn->stmts.begin() + static_cast<std::ptrdiff_t>(*cPos));
      arn->stmts.push_back(fillId); arn->stmts.push_back(nextHoleId);
      rewriteTermToJump(fg, arn->term, nextHoleId, callArgs, lp.loopR);
    }
  }

  rewriteStateLoopExits(
      fg, lp,
      [&](RegionId rid) { return std::any_of(trmcArms.begin(), trmcArms.end(), [&](const TrmcArm &a) { return a.rgnId == rid; }); },
      [&](size_t ri, RegionId rid, UOpId val, bool) {
        fg.regions[ri].stmts.push_back(appendNode(fg, Op::Hole, NF_NONE, Ty::unit(), rid, {lp.loopStateId, val}, ArgPayload::makeHole(HoleKind::Fill)));
        const UOpId takeId = appendNode(fg, Op::Hole, NF_NONE, fg.retTy, rid, {lp.initStateId}, ArgPayload::makeHole(HoleKind::Take));
        fg.regions[ri].stmts.push_back(takeId);
        return takeId;
      });
  compactFnGraph(fg, removedNodes);
  return true;
}

} // namespace idr::tail
