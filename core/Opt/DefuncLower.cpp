// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Defunctionalization lowering: deepest-first lambda lifting, direct or tag-switch
// dispatch synthesis, tail-position Apply promotion, and TClosure rewriting.

#include "Opt/DefuncInternal.h"

namespace idr {

namespace {

using namespace idr::defunc;

void pruneDeadCaptures(UIRModule &mod) {
  for (FnGraph &fg : mod.fns) {
    if (fg.nodes.empty()) continue;
    for (bool changed = true; changed;) {
      changed = false;
      const auto uses = countUses(fg);
      for (UOpNode &nd : fg.nodes) {
        if ((nd.op != Op::Lambda && nd.op != Op::MemoDelay) || nd.src.empty()) continue;
        RegionNode *br = fg.findRegion(nd.arg.b);
        if (!br || br->params.size() < nd.src.size()) continue;
        const size_t capOff = br->params.size() - nd.src.size();
        if (nd.op == Op::MemoDelay && capOff != 0u) continue;
        bool anyDead = false;
        for (size_t j = 0u; j < nd.src.size() && !anyDead; ++j) if (br->params[capOff + j] < uses.size() && uses[br->params[capOff + j]] == 0u) anyDead = true;
        if (!anyDead) continue;
        std::vector<UOpId> newSrc, newP(br->params.begin(), br->params.begin() + static_cast<std::ptrdiff_t>(capOff));
        for (size_t j = 0u; j < nd.src.size(); ++j)
          if (const UOpId pid = br->params[capOff + j]; pid < uses.size() && uses[pid] != 0u) { newSrc.push_back(nd.src[j]); newP.push_back(pid); }
        for (size_t pi = 0u; pi < newP.size(); ++pi) if (UOpNode *pn = fg.findNode(newP[pi])) pn->arg.a = static_cast<uint32_t>(pi);
        nd.src = std::move(newSrc); br->params = std::move(newP);
        if (nd.op == Op::MemoDelay && nd.src.empty()) nd.arg.flag = true;
        changed = true;
      }
    }
  }
}

} // namespace

DefuncStats defunctionalizeModule(UIRModule &mod) {
  pruneDeadCaptures(mod);
  DefuncStats stats;
  DefuncPlan plan = collectAndAllocateClosureSums(mod, stats);
  if (plan.allLambdas.empty() && !plan.hasAnyApply) return stats;

  std::vector<size_t> liftOrder(plan.allLambdas.size());
  for (size_t i = 0u; i < liftOrder.size(); ++i) liftOrder[i] = i;
  std::sort(liftOrder.begin(), liftOrder.end(), [&](size_t a, size_t b) {
    const auto &la = plan.allLambdas[a], &lb = plan.allLambdas[b];
    return la.depth != lb.depth ? la.depth > lb.depth : (la.fnIdx != lb.fnIdx ? la.fnIdx < lb.fnIdx : la.lamNodeId < lb.lamNodeId);
  });

  std::vector<std::vector<bool>> rmN(plan.origFnCount), rmR(plan.origFnCount);
  std::vector<bool> fnMod(plan.origFnCount, false);
  for (size_t i = 0u; i < plan.origFnCount; ++i) {
    rmN[i].assign(mod.fns[i].nodes.empty() ? 0u : maxNodeId(mod.fns[i]) + 1u, false);
    rmR[i].assign(mod.fns[i].regions.empty() ? 0u : maxRegionId(mod.fns[i]) + 1u, false);
  }
  for (size_t idx : liftOrder) {
    LambdaSite &site = plan.allLambdas[idx]; const ClosFamily &fam = plan.familiesById.at(site.closId);
    const size_t fnIdx = site.fnIdx;
    std::vector<RegionId> subR{site.bodyRgn}, rMap(rmR[fnIdx].size(), kNoRegion); rMap[site.bodyRgn] = 0u;
    std::vector<UOpId> subN, nMap(rmN[fnIdx].size(), kNoUOp);
    FnGraph lifted{site.liftedName, {}, site.hasRetTy ? site.retTy : fam.retTy, 0u, {}, {}};
    {
      const FnGraph &orig = mod.fns[fnIdx];
      for (const RegionNode &rn : orig.regions)
        if (rn.rgnId != site.bodyRgn && !rmR[fnIdx][rn.rgnId] && isDescendantOf(orig, rn.rgnId, site.bodyRgn)) { rMap[rn.rgnId] = static_cast<RegionId>(subR.size()); subR.push_back(rn.rgnId); }
      for (const UOpNode &nd : orig.nodes)
        if (!rmN[fnIdx][nd.nodeId] && nd.home < rMap.size() && rMap[nd.home] != kNoRegion) { nMap[nd.nodeId] = static_cast<UOpId>(subN.size()); subN.push_back(nd.nodeId); }
      if (const RegionNode *br = orig.findRegion(site.bodyRgn))
        for (UOpId pid : br->params) { const UOpNode *pn = orig.findNode(pid); lifted.params.push_back(FnParam{pn ? pn->ty : Ty::unit(), pn ? static_cast<OwnershipMode>(pn->arg.sub) : OwnershipMode::Owned}); }
      for (RegionId oldR : subR) if (const RegionNode *rn = orig.findRegion(oldR)) {
        RegionNode cp = *rn; cp.rgnId = rMap[oldR];
        if (oldR == site.bodyRgn) { cp.parent = std::nullopt; cp.kind = RegionKind::FnBody; } else if (cp.parent) cp.parent = rMap[*cp.parent];
        for (UOpId &p : cp.params) p = nMap[p]; for (UOpId &s : cp.stmts) s = nMap[s]; if (cp.term != kNoUOp) cp.term = nMap[cp.term];
        lifted.regions.push_back(std::move(cp));
      }
      for (UOpId oldU : subN) if (const UOpNode *nd = orig.findNode(oldU)) {
        UOpNode cp = *nd; cp.nodeId = nMap[oldU]; cp.home = rMap[cp.home];
        for (UOpId &s : cp.src) s = nMap[s]; remapArgRegions(cp.arg, rMap); lifted.nodes.push_back(std::move(cp));
      }
    }
    site.liftedFnIdx = static_cast<uint32_t>(mod.fns.size()); mod.fns.push_back(std::move(lifted));
    for (RegionId r : subR) rmR[fnIdx][r] = true; for (UOpId u : subN) rmN[fnIdx][u] = true; fnMod[fnIdx] = true;
    if (UOpNode *lamNd = mod.fns[fnIdx].findNode(site.lamNodeId)) { lamNd->op = Op::Con; lamNd->arg = ArgPayload::makeCon(fam.sumId, site.ctorId, 0u); }
    ++stats.lambdasLowered;
  }
  for (size_t i = 0u; i < plan.origFnCount; ++i)
    if (fnMod[i]) compactFnGraphPred(mod.fns[i], [&](UOpId id) { return !(id < rmN[i].size() && rmN[i][id]); },
                                     [&](RegionId r) { return !(r < rmR[i].size() && rmR[i][r]); });

  for (uint32_t closId : plan.sortedClosIds) {
    ClosFamily &fam = plan.familiesById.at(closId);
    FnGraph disp{fam.dispatchName, {{Ty::sum(fam.sumId), OwnershipMode::Owned}}, fam.retTy, 0u, {}, {}};
    for (const Ty &at : fam.argTys) disp.params.push_back(FnParam{at, OwnershipMode::Owned});
    RegionNode rootRn{0u, std::nullopt, RegionKind::FnBody, {}, {}, kNoUOp};
    std::vector<UOpId> argPs;
    for (size_t i = 0u; i < disp.params.size(); ++i) {
      const UOpId p = addDenseNode(disp, Op::Param, disp.params[i].ty, 0u, {}, ArgPayload::makeParamSlot(static_cast<uint32_t>(i), OwnershipMode::Owned));
      rootRn.params.push_back(p);
      if (i > 0u) argPs.push_back(p);
    }
    const UOpId closP = rootRn.params[0];
    auto emitArm = [&](RegionNode &dst, const LambdaSite &site) {
      std::vector<UOpId> args = argPs;
      for (size_t fi = 0u; fi < site.capTys.size(); ++fi) {
        const UOpId fld = addDenseNode(disp, Op::Field, site.capTys[fi], dst.rgnId, {closP}, ArgPayload::makeField(fam.sumId, site.ctorId, static_cast<uint32_t>(fi)));
        dst.stmts.push_back(fld); args.push_back(fld);
      }
      dst.term = addDenseNode(disp, Op::TailCall, Ty::unit(), dst.rgnId, std::move(args), ArgPayload::makeCall(site.liftedFnIdx, site.liftedName));
    };
    if (fam.lambdaIndices.empty()) {
      rootRn.term = addDenseNode(disp, Op::Crash, Ty::unit(), 0u, {}, ArgPayload::makeCrash(CrashCause::NoClauseMatched));
      disp.regions.push_back(std::move(rootRn));
    } else if (fam.lambdaIndices.size() == 1u) {
      emitArm(rootRn, plan.allLambdas[fam.lambdaIndices[0]]); disp.regions.push_back(std::move(rootRn));
    } else {
      const UOpId tagId = addDenseNode(disp, Op::Tag, Ty::u32(), 0u, {closP}, ArgPayload::none());
      rootRn.stmts.push_back(tagId); disp.regions.push_back(std::move(rootRn));
      std::vector<SwitchArm> arms;
      for (size_t idx : fam.lambdaIndices) {
        const auto armId = static_cast<RegionId>(disp.regions.size());
        RegionNode armRn{armId, 0u, RegionKind::SwitchArm, {}, {}, kNoUOp};
        emitArm(armRn, plan.allLambdas[idx]);
        arms.push_back(SwitchArm{BigIntVal::fromUInt64(plan.allLambdas[idx].ctorId), armId});
        disp.regions.push_back(std::move(armRn));
      }
      const auto defId = static_cast<RegionId>(disp.regions.size());
      disp.regions.push_back(RegionNode{defId, 0u, RegionKind::SwitchArm, {}, {}, addDenseNode(disp, Op::Unreachable, Ty::unit(), defId, {}, ArgPayload::makeUnreachable(true))});
      disp.regions[0].term = addDenseNode(disp, Op::Switch, Ty::unit(), 0u, {tagId}, ArgPayload::makeSwitch(std::move(arms), defId));
    }
    fam.dispatchFnIdx = static_cast<uint32_t>(mod.fns.size()); mod.fns.push_back(std::move(disp)); ++stats.dispatchFnsCreated;
  }

  std::vector<std::vector<UOpId>> dispatched(mod.fns.size());
  for (size_t fi = 0u; fi < mod.fns.size(); ++fi) {
    FnGraph &fg = mod.fns[fi];
    for (UOpNode &nd : fg.nodes) {
      if (nd.op != Op::Apply || nd.src.empty()) continue;
      const UOpNode *cn = fg.findNode(nd.src[0]);
      if (!cn || cn->ty.tag != TyTag::TClosure) continue;
      if (auto it = plan.familiesById.find(cn->ty.meta); it != plan.familiesById.end()) {
        nd.op = Op::Call; nd.arg = ArgPayload::makeCall(it->second.dispatchFnIdx, it->second.dispatchName);
        dispatched[fi].push_back(nd.nodeId); ++stats.appliesDispatched;
      }
    }
  }
  for (SumDecl &sd : mod.sums) for (auto &ctor : sd.ctors) for (Ty &ft : ctor) ft = rewriteClosureTy(ft, plan.closToSum);
  for (FnGraph &fg : mod.fns) {
    fg.retTy = rewriteClosureTy(fg.retTy, plan.closToSum);
    for (FnParam &fp : fg.params) fp.ty = rewriteClosureTy(fp.ty, plan.closToSum);
    for (UOpNode &nd : fg.nodes) nd.ty = rewriteClosureTy(nd.ty, plan.closToSum);
  }
  for (size_t fi = 0u; fi < mod.fns.size(); ++fi) {
    if (dispatched[fi].empty()) continue;
    FnGraph &fg = mod.fns[fi]; const auto uses = countUses(fg);
    std::vector<uint8_t> rmNodes(uses.size(), 0u); bool promoted = false;
    for (RegionNode &rn : fg.regions) {
      if (!isFnReturningRegion(fg, rn.rgnId) || rn.stmts.empty()) continue;
      UOpNode *term = fg.findNode(rn.term);
      if (!term || term->op != Op::Return || term->src.size() != 1u) continue;
      const UOpId cid = term->src[0];
      if (rn.stmts.back() != cid || cid >= uses.size() || uses[cid] != 1u || !containsId(dispatched[fi], cid)) continue;
      const UOpNode *cnd = fg.findNode(cid);
      if (!cnd || cnd->op != Op::Call || cnd->arg.a >= mod.fns.size()) continue;
      const FnGraph &disp = mod.fns[cnd->arg.a];
      if (disp.retTy != fg.retTy || cnd->src.size() != disp.params.size()) continue;
      term->op = Op::TailCall; term->ty = Ty::unit(); term->src = cnd->src; term->arg = cnd->arg;
      rn.stmts.pop_back(); rmNodes[cid] = 1u; promoted = true;
    }
    if (promoted) compactFnGraphPred(fg, [&](UOpId id) { return !(id < rmNodes.size() && rmNodes[id]); }, [](RegionId) { return true; });
  }
  return stats;
}

} // namespace idr
