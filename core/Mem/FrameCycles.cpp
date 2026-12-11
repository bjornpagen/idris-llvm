// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Tarjan SCC detection for non-tail recursive call cycles, entry wrappers,
// return dispatchers, and cyclic SCC orchestration.

#include "Mem/TailInternal.h"

namespace idr::tail {

namespace {

bool isGpuKernelFn(const FnGraph &fg) {
  return std::any_of(fg.nodes.begin(), fg.nodes.end(), [](const UOpNode &nd) { return (nd.flags & NF_GPU_KERNEL) != 0u; });
}
std::string retDispName(uint32_t sccId, size_t rtIdx) { return "__idr_ret_s" + std::to_string(sccId) + "_r" + std::to_string(rtIdx); }

FnGraph buildEntryWrapper(const SccMember &m, const LayoutTable &layouts) {
  FnGraph wrap = makeFrameFn(m.origName, m.origRetTy);
  std::vector<UOpId> pIds; pIds.reserve(m.origParams.size() + (m.loopInit ? 1u : 0u));
  if (m.loopInit) pIds.push_back(appendFreshNode(wrap, Op::Const, m.loopInit->first, 0u, {}, ArgPayload::makeConst(m.loopInit->second)));
  for (const FnParam &fp : m.origParams) pIds.push_back(addFrameFnParam(wrap, fp.ty, fp.mode));

  const uint32_t retSz = layouts.tySize(m.origRetTy), slotBytes = retSz > 0u ? alignUp(std::max(retSz, kWordBytes), kWordBytes) : 0u, sentBytes = slotBytes + kWordBytes;
  auto &stmts = wrap.regions[0].stmts;
  const UOpId sfp = emitFrameOp(wrap, 0u, Ty::i64(), FrameKind::Push, sentBytes, {}, &stmts);
  const UOpId c0 = emitConstI64(wrap, 0u, 0);
  emitFrameOp(wrap, 0u, Ty::unit(), FrameKind::FieldStore, slotBytes, {sfp, c0}, &stmts);
  stmts.push_back(appendFreshNode(wrap, Op::Call, Ty::unit(), 0u, std::move(pIds), ArgPayload::makeCall(0u, m.frName), NF_FRAME_STACK));
  const UOpId retVal = retSz > 0u ? emitFrameOp(wrap, 0u, m.origRetTy, FrameKind::FieldLoad, 0u, {sfp}, &stmts) : emitConstUnit(wrap, 0u);
  emitFrameOp(wrap, 0u, Ty::unit(), FrameKind::Pop, sentBytes, {}, &stmts);
  wrap.regions[0].term = appendFreshNode(wrap, Op::Return, Ty::unit(), 0u, {retVal}, ArgPayload::none());
  return wrap;
}

bool tryInlinePureCont(FnGraph &dfg, RegionId rArm, const std::vector<UOpId> &contArgs, const FnGraph &cfg) {
  if (cfg.regions.size() != 1u || !cfg.regions[0].stmts.empty() || cfg.regions[0].params.size() != contArgs.size()) return false;
  const UOpNode *ct = cfg.findNode(cfg.regions[0].term);
  if (!ct || ct->op != Op::TailCall) return false;
  for (const UOpNode &nd : cfg.nodes) if (nd.nodeId != ct->nodeId && nd.op != Op::Param && opRole(nd.op) != OpRole::RolePure) return false;
  const uint32_t nCap = cfg.nodes.empty() ? 0u : (maxNodeId(cfg) + 1u);
  std::vector<UOpId> nodeMap(nCap, kNoUOp);
  for (size_t i = 0u; i < contArgs.size(); ++i) nodeMap[cfg.regions[0].params[i]] = contArgs[i];
  const size_t cloneStart = dfg.nodes.size();
  for (const UOpNode &nd : cfg.nodes) if (nd.op != Op::Param) nodeMap[nd.nodeId] = appendFreshNode(dfg, nd.op, nd.ty, rArm, nd.src, nd.arg, nd.flags);
  for (size_t ni = cloneStart; ni < dfg.nodes.size(); ++ni) for (UOpId &s : dfg.nodes[ni].src) if (s < nCap && nodeMap[s] != kNoUOp) s = nodeMap[s];
  dfg.regions[rArm].term = nodeMap[ct->nodeId];
  return true;
}

FnGraph buildRetDispatcher(uint32_t sccId, size_t rtIdx, const Ty &retTy, const UIRModule &mod,
                           const std::vector<ContRec> &conts, const LayoutTable &layouts, std::vector<size_t> &inlinedContFns) {
  FnGraph dfg = makeFrameFn(retDispName(sccId, rtIdx), Ty::unit());
  const UOpId vVal = addFrameFnParam(dfg, retTy, OwnershipMode::Owned);
  auto &rootStmts = dfg.regions[0].stmts;
  const UOpId top = emitFrameOp(dfg, 0u, Ty::i64(), FrameKind::Top, 0u, {}, &rootStmts);
  const UOpId tag = emitFrameOp(dfg, 0u, Ty::i64(), FrameKind::FieldLoad, 0u, {emitSubI64(dfg, 0u, top, kWordBytes)}, &rootStmts);
  std::vector<SwitchArm> arms;
  auto newArm = [&]() { const auto r = static_cast<RegionId>(dfg.regions.size()); dfg.regions.push_back(RegionNode{r, 0u, RegionKind::SwitchArm, {}, {}, kNoUOp}); return r; };

  // Arm 0: external caller sentinel frame.
  const RegionId rSent = newArm();
  if (const uint32_t retSz = layouts.tySize(retTy); retSz > 0u)
    emitFrameOp(dfg, rSent, Ty::unit(), FrameKind::FieldStore, 0u, {emitSubI64(dfg, rSent, top, alignUp(std::max(retSz, kWordBytes), kWordBytes) + kWordBytes), vVal}, &dfg.regions[rSent].stmts);
  dfg.regions[rSent].term = appendFreshNode(dfg, Op::Return, Ty::unit(), rSent, {emitConstUnit(dfg, rSent)}, ArgPayload::none());
  arms.push_back({BigIntVal::fromInt64(0), rSent});

  for (const ContRec &cr : conts) {
    if (cr.retTy != retTy) continue;
    const RegionId rArm = newArm(); const UOpId base = emitSubI64(dfg, rArm, top, cr.frameBytes);
    std::vector<UOpId> contArgs; contArgs.reserve(cr.fields.size() + 1u);
    for (const auto &[off, fTy] : cr.fields) contArgs.push_back(emitFrameOp(dfg, rArm, fTy, FrameKind::FieldLoad, off, {base}, &dfg.regions[rArm].stmts));
    emitFrameOp(dfg, rArm, Ty::unit(), FrameKind::Pop, cr.frameBytes, {}, &dfg.regions[rArm].stmts);
    contArgs.push_back(vVal);
    if (cr.contFnIdx < mod.fns.size() && tryInlinePureCont(dfg, rArm, contArgs, mod.fns[cr.contFnIdx])) inlinedContFns.push_back(cr.contFnIdx);
    else dfg.regions[rArm].term = emitFrameTailCall(dfg, rArm, std::move(contArgs), cr.contName);
    arms.push_back({BigIntVal::fromInt64(static_cast<int64_t>(cr.tag)), rArm});
  }
  const RegionId rDef = newArm();
  dfg.regions[rDef].term = appendFreshNode(dfg, Op::Unreachable, Ty::unit(), rDef, {}, ArgPayload::makeUnreachable(true));
  dfg.regions[0].term = appendFreshNode(dfg, Op::Switch, Ty::unit(), 0u, {tag}, ArgPayload::makeSwitch(std::move(arms), rDef));
  return dfg;
}

// Peel an AccumLoop wrapper (root -> single closed RegionKind::Loop taking a
// constant initial accumulator + original params) directly into frFg itself so
// recursive calls become direct self-musttail loops with O(1) native stack.
bool peelAccumLoopInPlace(FnGraph &frFg, std::optional<std::pair<Ty, ConstVal>> &outInit) {
  if (std::any_of(frFg.nodes.begin(), frFg.nodes.end(), [](const UOpNode &nd) { return nd.op == Op::Hole; })) return false;
  const RegionNode *rootRn = frFg.findRegion(frFg.root);
  if (!rootRn || rootRn->stmts.size() != 1u) return false;
  const UOpNode *lpStmt = frFg.findNode(rootRn->stmts[0]), *jmpTerm = frFg.findNode(rootRn->term);
  if (!lpStmt || lpStmt->op != Op::Loop || !jmpTerm || jmpTerm->op != Op::Jump || jmpTerm->arg.b != lpStmt->arg.b) return false;
  const RegionId loopR = lpStmt->arg.b; const RegionNode *loopRn = frFg.findRegion(loopR);
  if (!loopRn || loopRn->kind != RegionKind::Loop || loopRn->parent != frFg.root ||
      jmpTerm->src.size() != rootRn->params.size() + 1u || loopRn->params.size() != jmpTerm->src.size()) return false;
  const UOpNode *initNd = frFg.findNode(jmpTerm->src[0]);
  if (!initNd || initNd->op != Op::Const) return false;
  for (size_t i = 0u; i < rootRn->params.size(); ++i) if (jmpTerm->src[i + 1u] != rootRn->params[i]) return false;

  const uint32_t rCap = maxRegionId(frFg) + 1u, nCap = maxNodeId(frFg) + 1u;
  std::vector<uint8_t> inLoopRgn(rCap, 0u), inLoopNode(nCap, 0u);
  for (const RegionNode &rn : frFg.regions) if (isDescendantOf(frFg, rn.rgnId, loopR)) inLoopRgn[rn.rgnId] = 1u;
  for (const UOpNode &nd : frFg.nodes) if (nd.home < rCap && inLoopRgn[nd.home] != 0u) inLoopNode[nd.nodeId] = 1u;
  for (const UOpNode &nd : frFg.nodes) {
    if (inLoopNode[nd.nodeId] == 0u) continue;
    for (UOpId s : nd.src) if (s >= nCap || inLoopNode[s] == 0u) return false;
    bool escapes = false;
    forEachArgRegion(nd.arg, [&](RegionId t) { if (t >= rCap || inLoopRgn[t] == 0u) escapes = true; });
    if (escapes) return false;
  }

  outInit = {initNd->ty, initNd->arg.constVal};
  std::vector<FnParam> newParams; newParams.reserve(loopRn->params.size());
  for (UOpId p : loopRn->params) { const UOpNode *pn = frFg.findNode(p); newParams.push_back({pn->ty, static_cast<OwnershipMode>(pn->arg.sub)}); }
  for (UOpNode &nd : frFg.nodes)
    if (inLoopNode[nd.nodeId] != 0u && nd.op == Op::Jump && nd.arg.b == loopR) {
      nd.op = Op::TailCall; nd.flags = NF_MUST_TAIL | NF_FRAME_STACK; nd.ty = Ty::unit(); nd.arg = ArgPayload::makeCall(0u, frFg.fnName);
    }
  std::vector<uint8_t> removedNodes(nCap, 0u);
  for (const UOpNode &nd : frFg.nodes) if (inLoopNode[nd.nodeId] == 0u) removedNodes[nd.nodeId] = 1u;
  std::erase_if(frFg.regions, [&](const RegionNode &rn) { return rn.rgnId >= rCap || inLoopRgn[rn.rgnId] == 0u; });
  if (RegionNode *nr = frFg.findRegion(loopR)) { nr->parent = std::nullopt; nr->kind = RegionKind::FnBody; }
  frFg.root = loopR; frFg.params = std::move(newParams); compactFnGraph(frFg, removedNodes);
  return true;
}

bool lowerCyclicScc(UIRModule &mod, uint32_t sccId, const std::vector<uint32_t> &memberIdxs, const LayoutTable &layouts, TailStats &stats) {
  std::vector<SccMember> members; members.reserve(memberIdxs.size());
  std::unordered_map<std::string, size_t> memberByName;
  for (uint32_t fi : memberIdxs) {
    const FnGraph &fg = mod.fns[fi];
    memberByName.emplace(fg.fnName, members.size());
    members.push_back({fi, fg.fnName, fg.fnName + "__fr", fg.params, fg.retTy, std::nullopt});
  }
  std::vector<Ty> retTys;
  auto getRetDispatcher = [&](const Ty &ty) {
    for (size_t i = 0u; i < retTys.size(); ++i) if (retTys[i] == ty) return retDispName(sccId, i);
    retTys.push_back(ty); return retDispName(sccId, retTys.size() - 1u);
  };

  std::vector<FnGraph> memberFrs; memberFrs.reserve(members.size());
  for (SccMember &m : members) {
    FnGraph frFg = mod.fns[m.fnIdx]; frFg.fnName = m.frName; frFg.retTy = Ty::unit();
    peelAccumLoopInPlace(frFg, m.loopInit); memberFrs.push_back(std::move(frFg));
  }
  const size_t baseFns = mod.fns.size();
  std::vector<size_t> worklist; worklist.reserve(members.size() * 2u);
  for (size_t mi = 0u; mi < members.size(); ++mi) {
    const SccMember &m = members[mi]; FnGraph &frFg = memberFrs[mi];
    const std::string retDisp = getRetDispatcher(m.origRetTy);
    for (size_t ri = 0u; ri < frFg.regions.size(); ++ri) {
      const RegionId rgnId = frFg.regions[ri].rgnId;
      if (!isFnReturningRegion(frFg, rgnId)) continue;
      const UOpId termId = frFg.regions[ri].term; UOpNode *tn = frFg.findNode(termId);
      if (!tn) continue;
      if (tn->op == Op::Return) {
        const UOpId retArg = !tn->src.empty() ? tn->src[0] : emitConstUnit(frFg, rgnId);
        *frFg.findNode(termId) = UOpNode{termId, Op::TailCall, NF_MUST_TAIL | NF_FRAME_STACK, Ty::unit(), rgnId, {retArg}, ArgPayload::makeCall(0u, retDisp)};
      } else if (tn->op == Op::TailCall) {
        if (auto it = memberByName.find(tn->arg.name); it != memberByName.end()) {
          const SccMember &callee = members[it->second];
          if (callee.loopInit) {
            const UOpId ic = appendFreshNode(frFg, Op::Const, callee.loopInit->first, rgnId, {}, ArgPayload::makeConst(callee.loopInit->second));
            tn = frFg.findNode(termId); tn->src.insert(tn->src.begin(), ic);
          }
          tn->arg.name = callee.frName; tn->flags |= NF_MUST_TAIL | NF_FRAME_STACK;
        } else if (tn->arg.name != m.frName) {
          tn->op = Op::Call; tn->ty = m.origRetTy; tn->flags &= ~NF_MUST_TAIL;
          frFg.regions[ri].stmts.push_back(termId); frFg.regions[ri].term = emitFrameTailCall(frFg, rgnId, {termId}, retDisp);
        }
      }
    }
    worklist.push_back(mod.fns.size()); mod.fns.push_back(std::move(frFg));
  }

  std::vector<ContRec> conts; uint32_t nextTag = 1u;
  while (!worklist.empty()) {
    const size_t fIdx = worklist.back(); worklist.pop_back();
    splitCyclicCallSite(mod, fIdx, sccId, members, memberByName, layouts, retTys, conts, nextTag, worklist, stats);
  }
  if (conts.empty()) { mod.fns.resize(baseFns); return false; }
  for (const SccMember &m : members) mod.fns[m.fnIdx] = buildEntryWrapper(m, layouts);
  std::vector<size_t> inlinedContFns; std::vector<FnGraph> disps; disps.reserve(retTys.size());
  for (size_t rtIdx = 0u; rtIdx < retTys.size(); ++rtIdx) disps.push_back(buildRetDispatcher(sccId, rtIdx, retTys[rtIdx], mod, conts, layouts, inlinedContFns));
  std::sort(inlinedContFns.rbegin(), inlinedContFns.rend());
  inlinedContFns.erase(std::unique(inlinedContFns.begin(), inlinedContFns.end()), inlinedContFns.end());
  for (size_t idx : inlinedContFns) mod.fns.erase(mod.fns.begin() + static_cast<std::ptrdiff_t>(idx));
  for (FnGraph &dfg : disps) mod.fns.push_back(std::move(dfg));
  return true;
}

struct CallSccInfo { std::vector<std::vector<uint32_t>> adj, nonTailAdj, sccs; std::vector<uint32_t> sccOf; };

CallSccInfo computeCallSccs(const UIRModule &mod) {
  const size_t nFns = mod.fns.size();
  CallSccInfo info; info.adj.resize(nFns); info.nonTailAdj.resize(nFns); info.sccOf.assign(nFns, 0u);
  if (nFns == 0u) return info;
  const auto fnByName = buildFnNameMap<uint32_t>(mod);
  auto addEdge = [](std::vector<uint32_t> &vec, uint32_t v) { if (!containsId(vec, v)) vec.push_back(v); };
  for (size_t u = 0u; u < nFns; ++u) {
    const FnGraph &fg = mod.fns[u];
    if (fg.fnName == "idris_main" || isGpuKernelFn(fg)) continue;
    for (const UOpNode &nd : fg.nodes)
      if ((nd.op == Op::Call || nd.op == Op::TailCall) && isFnReturningRegion(fg, nd.home))
        if (auto it = fnByName.find(nd.arg.name); it != fnByName.end()) {
          addEdge(info.adj[u], it->second);
          if (nd.op == Op::Call) addEdge(info.nonTailAdj[u], it->second);
        }
  }
  info.sccs = computeTarjanSccs(info.adj);
  for (uint32_t cid = 0u; cid < static_cast<uint32_t>(info.sccs.size()); ++cid)
    for (uint32_t m : info.sccs[cid]) info.sccOf[m] = cid;
  return info;
}

bool sccHasIntraNonTail(const CallSccInfo &info, size_t c) {
  return std::any_of(info.sccs[c].begin(), info.sccs[c].end(), [&](uint32_t u) {
    return std::any_of(info.nonTailAdj[u].begin(), info.nonTailAdj[u].end(), [&](uint32_t v) { return info.sccOf[v] == c; });
  });
}

} // namespace

std::vector<uint8_t> computeMultiFnSccMask(const UIRModule &mod) {
  const CallSccInfo info = computeCallSccs(mod);
  std::vector<uint8_t> mask(mod.fns.size(), 0u);
  for (size_t c = 0u; c < info.sccs.size(); ++c)
    if (info.sccs[c].size() > 1u && sccHasIntraNonTail(info, c)) for (uint32_t u : info.sccs[c]) mask[u] = 1u;
  return mask;
}

void runFrameCyclePlanning(UIRModule &mod, const LayoutTable &layouts, TailStats &stats) {
  const CallSccInfo info = computeCallSccs(mod);
  uint32_t loweredSccId = 0u;
  for (size_t c = 0u; c < info.sccs.size(); ++c)
    if (sccHasIntraNonTail(info, c) && lowerCyclicScc(mod, loweredSccId, info.sccs[c], layouts, stats)) { ++loweredSccId; ++stats.frameCyclesFound; }
}

} // namespace idr::tail
