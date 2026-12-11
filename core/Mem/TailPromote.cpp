// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Shared tail-pass graph/loop helpers, Call+Return -> TailCall promotion with
// NF_MUST_TAIL marking, and top-level runTailAndFramePass orchestration.

#include "Mem/TailInternal.h"

#include <algorithm>
#include <string_view>
#include <unordered_map>
#include <utility>

namespace idr {

namespace tail {

void remapArgRegions(ArgPayload &arg, const std::vector<RegionId> &rgnMap) {
  forEachArgRegion(arg, [&](RegionId &r) { if (r < rgnMap.size() && rgnMap[r] != kNoRegion) r = rgnMap[r]; });
}

bool isFnReturningRegion(const FnGraph &fg, RegionId cur) {
  for (size_t s = 0u, lim = fg.regions.size() + 1u; s < lim; ++s) {
    const RegionNode *rn = fg.findRegion(cur);
    if (!rn || isValueSubRegion(rn->kind)) return false;
    if (cur == fg.root) return true;
    if (!rn->parent) return false;
    cur = *rn->parent;
  }
  return false;
}

std::vector<uint32_t> computeUseCounts(const FnGraph &fg) {
  std::vector<uint32_t> counts(fg.nodes.empty() ? 0u : maxNodeId(fg) + 1u, 0u);
  for (const UOpNode &nd : fg.nodes) for (UOpId s : nd.src) if (s < counts.size()) ++counts[s];
  return counts;
}

void compactFnGraph(FnGraph &fg, const std::vector<uint8_t> &removedNodes) {
  std::vector<RegionId> rgnMap(fg.regions.empty() ? 0u : maxRegionId(fg) + 1u, kNoRegion);
  std::vector<RegionNode> newRgns;
  newRgns.reserve(fg.regions.size());
  auto pushRgn = [&](const RegionNode &rn) {
    const RegionId nid = static_cast<RegionId>(newRgns.size());
    rgnMap[rn.rgnId] = nid; newRgns.push_back(rn); newRgns.back().rgnId = nid;
  };
  if (const RegionNode *rootRn = fg.findRegion(fg.root)) pushRgn(*rootRn);
  for (const RegionNode &rn : fg.regions) if (rn.rgnId != fg.root) pushRgn(rn);

  std::vector<UOpId> nodeMap(fg.nodes.empty() ? 0u : maxNodeId(fg) + 1u, kNoUOp);
  std::vector<UOpNode> newNodes;
  newNodes.reserve(fg.nodes.size());
  for (const UOpNode &nd : fg.nodes) {
    if (nd.nodeId < removedNodes.size() && removedNodes[nd.nodeId] != 0u) continue;
    const UOpId nid = static_cast<UOpId>(newNodes.size());
    nodeMap[nd.nodeId] = nid; newNodes.push_back(nd); newNodes.back().nodeId = nid;
  }

  for (UOpNode &nd : newNodes) {
    nd.home = rgnMap[nd.home];
    for (UOpId &s : nd.src) s = nodeMap[s];
    remapArgRegions(nd.arg, rgnMap);
  }
  for (RegionNode &rn : newRgns) {
    if (rn.parent) rn.parent = rgnMap[*rn.parent];
    for (UOpId &p : rn.params) p = nodeMap[p];
    for (UOpId &s : rn.stmts) s = nodeMap[s];
    if (rn.term != kNoUOp) rn.term = nodeMap[rn.term];
  }
  fg.root = rgnMap[fg.root]; fg.nodes = std::move(newNodes); fg.regions = std::move(newRgns);
}

std::vector<UOpId> collectUnsafeDropTargets(const FnGraph &fg, const UOpNode &callNd) {
  std::vector<UOpId> unsafe, work;
  auto mark = [&](UOpId id, bool trace) {
    if (std::find(unsafe.begin(), unsafe.end(), id) == unsafe.end()) {
      unsafe.push_back(id);
      if (trace) work.push_back(id);
    }
  };
  for (size_t i = 0u; i < callNd.src.size(); ++i)
    mark(callNd.src[i], i < fg.params.size() && fg.params[i].mode == OwnershipMode::Borrow);
  while (!work.empty()) {
    const UOpNode *nd = fg.findNode(work.back()); work.pop_back();
    if (!nd) continue;
    if ((nd->op == Op::Field || nd->op == Op::Load || nd->op == Op::ArrayIndex ||
         nd->op == Op::ArrayView || nd->op == Op::Guard) && !nd->src.empty()) mark(nd->src[0], true);
    else if (nd->op == Op::Where && nd->src.size() >= 3u) { mark(nd->src[1], true); mark(nd->src[2], true); }
  }
  return unsafe;
}

bool isSafeReorderedStmt(const UOpNode *mid, const std::vector<UOpId> &unsafeDrops) {
  if (!mid) return false;
  if (!opMayHaveEffect(mid->op) || mid->op == Op::Dup || mid->op == Op::Con || mid->op == Op::Reuse) return true;
  return (mid->op == Op::Drop || mid->op == Op::Reset) && mid->src.size() == 1u &&
         std::find(unsafeDrops.begin(), unsafeDrops.end(), mid->src[0]) == unsafeDrops.end();
}

bool hasLoopBlockingOps(const FnGraph &fg) {
  return std::any_of(fg.nodes.begin(), fg.nodes.end(), [](const UOpNode &nd) {
    return (nd.flags & NF_TRMC_LOOP) != 0u || nd.op == Op::Loop || nd.op == Op::Join || nd.op == Op::Wait || nd.op == Op::Hole;
  });
}

StateLoopInfo wrapFnBodyInStateLoop(FnGraph &fg, const Ty &stateTy, OwnershipMode stateMode,
                                    Op initOp, ArgPayload initArg, bool addInitStmt) {
  const RegionId loopR = fg.root, newRootR = maxRegionId(fg) + 1u;
  RegionNode entryRn{newRootR, std::nullopt, RegionKind::FnBody, {}, {}, kNoUOp};
  std::vector<UOpId> initArgs;
  initArgs.reserve(fg.params.size() + 1u);
  const UOpId initStateId = appendNode(fg, initOp, NF_NONE, stateTy, newRootR, {}, std::move(initArg));
  initArgs.push_back(initStateId);
  for (size_t i = 0u; i < fg.params.size(); ++i) {
    const UOpId p = appendNode(fg, Op::Param, NF_NONE, fg.params[i].ty, newRootR, {},
                               ArgPayload::makeParamSlot(static_cast<uint32_t>(i), fg.params[i].mode));
    entryRn.params.push_back(p); initArgs.push_back(p);
  }
  if (addInitStmt) entryRn.stmts.push_back(initStateId);
  entryRn.stmts.push_back(appendNode(fg, Op::Loop, NF_TRMC_LOOP, Ty::unit(), newRootR, initArgs, ArgPayload::makeRegion(loopR)));
  entryRn.term = appendNode(fg, Op::Jump, NF_NONE, Ty::unit(), newRootR, std::move(initArgs), ArgPayload::makeJump(loopR));

  const UOpId loopStateId = appendNode(fg, Op::Param, NF_NONE, stateTy, loopR, {}, ArgPayload::makeParamSlot(0u, stateMode));
  if (RegionNode *loopRn = fg.findRegion(loopR)) {
    loopRn->parent = newRootR; loopRn->kind = RegionKind::Loop;
    for (size_t i = 0u; i < loopRn->params.size(); ++i) {
      if (UOpNode *pn = fg.findNode(loopRn->params[i]))
        pn->arg = ArgPayload::makeParamSlot(static_cast<uint32_t>(i + 1u), static_cast<OwnershipMode>(pn->arg.sub));
    }
    loopRn->params.insert(loopRn->params.begin(), loopStateId);
  }
  fg.regions.push_back(std::move(entryRn)); fg.root = newRootR;
  return {newRootR, loopR, initStateId, loopStateId};
}

void rewriteTermToJump(FnGraph &fg, UOpId termId, UOpId stateVal, const std::vector<UOpId> &args, RegionId loopR) {
  std::vector<UOpId> backArgs{stateVal};
  backArgs.insert(backArgs.end(), args.begin(), args.end());
  if (UOpNode *tn = fg.findNode(termId)) {
    tn->op = Op::Jump; tn->ty = Ty::unit(); tn->flags = NF_NONE;
    tn->src = std::move(backArgs); tn->arg = ArgPayload::makeJump(loopR);
  }
}

} // namespace tail

namespace {

void runTailCallMarking(UIRModule &mod, TailStats &stats) {
  std::unordered_map<std::string_view, size_t> fnByName;
  fnByName.reserve(mod.fns.size());
  for (size_t i = 0u; i < mod.fns.size(); ++i) fnByName.emplace(mod.fns[i].fnName, i);

  for (FnGraph &fg : mod.fns) {
    if (fg.nodes.empty()) continue;
    const std::vector<uint32_t> useCounts = tail::computeUseCounts(fg);
    std::vector<uint8_t> removedNodes(useCounts.size(), 0u);
    bool anyRemoved = false;
    auto calleeOk = [&](const UOpNode &call) {
      auto it = fnByName.find(call.arg.name);
      return it != fnByName.end() && mod.fns[it->second].retTy == fg.retTy &&
             call.src.size() == mod.fns[it->second].params.size();
    };
    for (RegionNode &rn : fg.regions) {
      if (!tail::isFnReturningRegion(fg, rn.rgnId)) continue;
      UOpNode *term = fg.findNode(rn.term);
      if (!term) continue;
      if (term->op == Op::Return && term->src.size() == 1u && !rn.stmts.empty() && rn.stmts.back() == term->src[0]) {
        const UOpId callId = term->src[0];
        const UOpNode *callNd = fg.findNode(callId);
        if (callNd && callNd->op == Op::Call && callId < useCounts.size() && useCounts[callId] == 1u && calleeOk(*callNd)) {
          term->op = Op::TailCall; term->ty = Ty::unit(); term->src = callNd->src;
          term->arg = callNd->arg; term->flags |= NF_MUST_TAIL;
          rn.stmts.pop_back(); removedNodes[callId] = 1u; anyRemoved = true; ++stats.tailCallsMarked;
          continue;
        }
      }
      if (term->op == Op::TailCall && (term->flags & NF_MUST_TAIL) == 0u && calleeOk(*term)) {
        term->flags |= NF_MUST_TAIL; ++stats.tailCallsMarked;
      }
    }
    if (anyRemoved) tail::compactFnGraph(fg, removedNodes);
  }
}

} // namespace

TailStats runTailAndFramePass(UIRModule &mod, const LayoutTable &layouts) {
  TailStats stats;
  runTailCallMarking(mod, stats);
  const std::vector<uint8_t> inMultiScc = tail::computeMultiFnSccMask(mod);
  for (size_t i = 0u; i < mod.fns.size(); ++i) {
    FnGraph &fg = mod.fns[i];
    if ((!inMultiScc[i] && tail::lowerTrmcInFn(mod, fg, layouts)) || tail::lowerAccumInFn(fg)) {
      ++stats.trmcLoopsLowered;
    }
  }
  tail::runFrameCyclePlanning(mod, layouts, stats);
  return stats;
}

} // namespace idr
