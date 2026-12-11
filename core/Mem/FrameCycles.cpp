// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Iterative Tarjan SCC detection for non-tail recursive call cycles, entry
// wrappers, return dispatchers, and cyclic SCC orchestration.

#include "Mem/TailInternal.h"

#include <algorithm>
#include <string>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>

namespace idr::tail {

namespace {

bool isGpuKernelFn(const FnGraph &fg) {
  return std::any_of(fg.nodes.begin(), fg.nodes.end(), [](const UOpNode &nd) { return (nd.flags & NF_GPU_KERNEL) != 0u; });
}
std::string retDispName(uint32_t sccId, size_t rtIdx) { return "__idr_ret_s" + std::to_string(sccId) + "_r" + std::to_string(rtIdx); }

FnGraph buildEntryWrapper(const SccMember &m, const LayoutTable &layouts) {
  FnGraph wrap = makeFrameFn(m.origName, m.origRetTy);
  std::vector<UOpId> pIds;
  pIds.reserve(m.origParams.size());
  for (const FnParam &fp : m.origParams) pIds.push_back(addFrameFnParam(wrap, fp.ty, fp.mode));

  const uint32_t retSz = layouts.tySize(m.origRetTy);
  const uint32_t slotBytes = retSz > 0u ? alignUp(std::max(retSz, kWordBytes), kWordBytes) : 0u;
  const uint32_t sentBytes = slotBytes + kWordBytes;
  auto &stmts = wrap.regions[0].stmts;

  const UOpId sfp = emitFrameOp(wrap, 0u, Ty::i64(), FrameKind::Push, sentBytes, {}, &stmts);
  const UOpId c0 = emitConstI64(wrap, 0u, 0);
  emitFrameOp(wrap, 0u, Ty::unit(), FrameKind::FieldStore, slotBytes, {sfp, c0}, &stmts);
  stmts.push_back(appendNode(wrap, Op::Call, NF_FRAME_STACK, Ty::unit(), 0u, std::move(pIds), ArgPayload::makeCall(0u, m.frName)));
  const UOpId retVal = retSz > 0u ? emitFrameOp(wrap, 0u, m.origRetTy, FrameKind::FieldLoad, 0u, {sfp}, &stmts) : emitConstUnit(wrap, 0u);
  emitFrameOp(wrap, 0u, Ty::unit(), FrameKind::Pop, sentBytes, {}, &stmts);
  wrap.regions[0].term = appendNode(wrap, Op::Return, NF_NONE, Ty::unit(), 0u, {retVal}, ArgPayload::none());
  return wrap;
}

FnGraph buildRetDispatcher(uint32_t sccId, size_t rtIdx, const Ty &retTy,
                           const std::vector<ContRec> &conts, const LayoutTable &layouts) {
  FnGraph dfg = makeFrameFn(retDispName(sccId, rtIdx), Ty::unit());
  const UOpId vVal = addFrameFnParam(dfg, retTy, OwnershipMode::Owned);
  auto &rootStmts = dfg.regions[0].stmts;
  const UOpId top = emitFrameOp(dfg, 0u, Ty::i64(), FrameKind::Top, 0u, {}, &rootStmts);
  const UOpId tag = emitFrameOp(dfg, 0u, Ty::i64(), FrameKind::FieldLoad, 0u, {emitSubI64(dfg, 0u, top, kWordBytes)}, &rootStmts);

  std::vector<SwitchArm> arms;
  auto newArm = [&]() -> RegionId {
    const RegionId r = static_cast<RegionId>(dfg.regions.size());
    dfg.regions.push_back(RegionNode{r, 0u, RegionKind::SwitchArm, {}, {}, kNoUOp});
    return r;
  };

  // Arm 0: external caller sentinel frame.
  const RegionId rSent = newArm();
  if (const uint32_t retSz = layouts.tySize(retTy); retSz > 0u) {
    const uint32_t slotBytes = alignUp(std::max(retSz, kWordBytes), kWordBytes);
    emitFrameOp(dfg, rSent, Ty::unit(), FrameKind::FieldStore, 0u,
                {emitSubI64(dfg, rSent, top, slotBytes + kWordBytes), vVal}, &dfg.regions[rSent].stmts);
  }
  const UOpId cUnit = emitConstUnit(dfg, rSent);
  dfg.regions[rSent].term = appendNode(dfg, Op::Return, NF_NONE, Ty::unit(), rSent, {cUnit}, ArgPayload::none());
  arms.push_back({BigIntVal::fromInt64(0), rSent});

  for (const ContRec &cr : conts) {
    if (cr.retTy != retTy) continue;
    const RegionId rArm = newArm();
    const UOpId base = emitSubI64(dfg, rArm, top, cr.frameBytes);
    std::vector<UOpId> contArgs;
    contArgs.reserve(cr.fields.size() + 1u);
    for (const auto &[off, fTy] : cr.fields)
      contArgs.push_back(emitFrameOp(dfg, rArm, fTy, FrameKind::FieldLoad, off, {base}, &dfg.regions[rArm].stmts));
    emitFrameOp(dfg, rArm, Ty::unit(), FrameKind::Pop, cr.frameBytes, {}, &dfg.regions[rArm].stmts);
    contArgs.push_back(vVal);
    dfg.regions[rArm].term = emitFrameTailCall(dfg, rArm, std::move(contArgs), cr.contName);
    arms.push_back({BigIntVal::fromInt64(static_cast<int64_t>(cr.tag)), rArm});
  }

  const RegionId rDef = newArm();
  dfg.regions[rDef].term = appendNode(dfg, Op::Unreachable, NF_NONE, Ty::unit(), rDef, {}, ArgPayload::makeUnreachable(true));
  dfg.regions[0].term = appendNode(dfg, Op::Switch, NF_NONE, Ty::unit(), 0u, {tag}, ArgPayload::makeSwitch(std::move(arms), rDef));
  return dfg;
}

void lowerCyclicScc(UIRModule &mod, uint32_t sccId, const std::vector<uint32_t> &memberIdxs,
                    const LayoutTable &layouts, TailStats &stats) {
  std::vector<SccMember> members;
  members.reserve(memberIdxs.size());
  std::unordered_map<std::string, size_t> memberByName;
  for (uint32_t fi : memberIdxs) {
    const FnGraph &fg = mod.fns[fi];
    memberByName.emplace(fg.fnName, members.size());
    members.push_back({fi, fg.fnName, fg.fnName + "__fr", fg.params, fg.retTy});
  }
  std::vector<Ty> retTys;
  auto getRetDispatcher = [&](const Ty &ty) -> std::string {
    for (size_t i = 0u; i < retTys.size(); ++i) if (retTys[i] == ty) return retDispName(sccId, i);
    retTys.push_back(ty);
    return retDispName(sccId, retTys.size() - 1u);
  };

  std::vector<size_t> worklist;
  worklist.reserve(members.size() * 2u);
  for (const SccMember &m : members) {
    FnGraph frFg = mod.fns[m.fnIdx];
    frFg.fnName = m.frName; frFg.retTy = Ty::unit();
    const std::string retDisp = getRetDispatcher(m.origRetTy);
    for (size_t ri = 0u; ri < frFg.regions.size(); ++ri) {
      const RegionId rgnId = frFg.regions[ri].rgnId;
      if (!isFnReturningRegion(frFg, rgnId)) continue;
      const UOpId termId = frFg.regions[ri].term;
      UOpNode *tn = frFg.findNode(termId);
      if (!tn) continue;
      if (tn->op == Op::Return) {
        const UOpId retArg = !tn->src.empty() ? tn->src[0] : emitConstUnit(frFg, rgnId);
        tn = frFg.findNode(termId);
        tn->op = Op::TailCall; tn->flags = NF_MUST_TAIL | NF_FRAME_STACK; tn->ty = Ty::unit();
        tn->src = {retArg}; tn->arg = ArgPayload::makeCall(0u, retDisp);
      } else if (tn->op == Op::TailCall) {
        if (auto it = memberByName.find(tn->arg.name); it != memberByName.end()) {
          tn->arg.name = members[it->second].frName; tn->flags |= NF_MUST_TAIL | NF_FRAME_STACK;
        } else {
          tn->op = Op::Call; tn->ty = m.origRetTy; tn->flags &= ~NF_MUST_TAIL;
          frFg.regions[ri].stmts.push_back(termId);
          frFg.regions[ri].term = emitFrameTailCall(frFg, rgnId, {termId}, retDisp);
        }
      }
    }
    mod.fns[m.fnIdx] = buildEntryWrapper(m, layouts);
    worklist.push_back(mod.fns.size());
    mod.fns.push_back(std::move(frFg));
  }

  std::vector<ContRec> conts;
  uint32_t nextTag = 1u;
  while (!worklist.empty()) {
    const size_t fIdx = worklist.back(); worklist.pop_back();
    splitCyclicCallSite(mod, fIdx, sccId, members, memberByName, layouts, retTys, conts, nextTag, worklist, stats);
  }
  for (size_t rtIdx = 0u; rtIdx < retTys.size(); ++rtIdx) {
    mod.fns.push_back(buildRetDispatcher(sccId, rtIdx, retTys[rtIdx], conts, layouts));
  }
}

} // namespace

void runFrameCyclePlanning(UIRModule &mod, const LayoutTable &layouts, TailStats &stats) {
  const size_t nFns = mod.fns.size();
  if (nFns == 0u) return;
  std::unordered_map<std::string_view, uint32_t> fnByName;
  fnByName.reserve(nFns);
  for (size_t i = 0u; i < nFns; ++i) fnByName.emplace(mod.fns[i].fnName, static_cast<uint32_t>(i));

  std::vector<std::vector<uint32_t>> adj(nFns), nonTailAdj(nFns);
  auto addEdge = [](std::vector<uint32_t> &vec, uint32_t v) {
    if (std::find(vec.begin(), vec.end(), v) == vec.end()) vec.push_back(v);
  };
  for (size_t u = 0u; u < nFns; ++u) {
    const FnGraph &fg = mod.fns[u];
    if (fg.fnName == "idris_main" || isGpuKernelFn(fg)) continue;
    for (const UOpNode &nd : fg.nodes) {
      if ((nd.op != Op::Call && nd.op != Op::TailCall) || !isFnReturningRegion(fg, nd.home)) continue;
      if (auto it = fnByName.find(nd.arg.name); it != fnByName.end()) {
        addEdge(adj[u], it->second);
        if (nd.op == Op::Call && !isInsideLoop(fg, nd.home)) addEdge(nonTailAdj[u], it->second);
      }
    }
  }

  std::vector<int32_t> index(nFns, -1), lowlink(nFns, -1);
  std::vector<uint8_t> onStack(nFns, 0u);
  std::vector<uint32_t> tarjanStack, sccOf(nFns, 0u);
  std::vector<std::vector<uint32_t>> sccs;
  int32_t nextIdx = 0;

  struct DfsFrame { uint32_t v; size_t edgeIdx; };
  std::vector<DfsFrame> dfs;
  for (size_t start = 0u; start < nFns; ++start) {
    if (index[start] != -1) continue;
    const uint32_t s = static_cast<uint32_t>(start);
    index[s] = lowlink[s] = nextIdx++; tarjanStack.push_back(s); onStack[s] = 1u; dfs.push_back({s, 0u});
    while (!dfs.empty()) {
      DfsFrame &top = dfs.back();
      const uint32_t v = top.v;
      if (top.edgeIdx < adj[v].size()) {
        const uint32_t w = adj[v][top.edgeIdx++];
        if (index[w] == -1) { index[w] = lowlink[w] = nextIdx++; tarjanStack.push_back(w); onStack[w] = 1u; dfs.push_back({w, 0u}); }
        else if (onStack[w] != 0u) lowlink[v] = std::min(lowlink[v], index[w]);
      } else {
        dfs.pop_back();
        if (!dfs.empty()) lowlink[dfs.back().v] = std::min(lowlink[dfs.back().v], lowlink[v]);
        if (lowlink[v] == index[v]) {
          const uint32_t sccId = static_cast<uint32_t>(sccs.size());
          std::vector<uint32_t> members;
          while (!tarjanStack.empty()) {
            const uint32_t m = tarjanStack.back(); tarjanStack.pop_back();
            onStack[m] = 0u; sccOf[m] = sccId; members.push_back(m);
            if (m == v) break;
          }
          sccs.push_back(std::move(members));
        }
      }
    }
  }

  uint32_t loweredSccId = 0u;
  for (size_t c = 0u; c < sccs.size(); ++c) {
    const bool hasIntraNonTail = std::any_of(sccs[c].begin(), sccs[c].end(), [&](uint32_t u) {
      return std::any_of(nonTailAdj[u].begin(), nonTailAdj[u].end(), [&](uint32_t v) { return sccOf[v] == c; });
    });
    if (!hasIntraNonTail) continue;
    ++stats.frameCyclesFound;
    lowerCyclicScc(mod, loweredSccId++, sccs[c], layouts, stats);
  }
}

} // namespace idr::tail
