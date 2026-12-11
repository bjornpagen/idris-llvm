// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Defunctionalization lowering: deepest-first lambda lifting, direct or tag-switch
// dispatch synthesis, tail-position Apply promotion, and TClosure rewriting.

#include "Opt/DefuncInternal.h"

#include <utility>

namespace idr {

namespace {

void pruneDeadCaptures(UIRModule &mod) {
  for (FnGraph &fg : mod.fns) {
    if (fg.nodes.empty()) continue;
    const uint32_t cap = defunc::maxNodeId(fg) + 1u;
    for (bool changed = true; changed;) {
      changed = false;
      std::vector<uint8_t> used(cap, 0u);
      for (const UOpNode &nd : fg.nodes) for (UOpId s : nd.src) if (s < cap) used[s] = 1u;
      for (UOpNode &nd : fg.nodes) {
        if ((nd.op != Op::Lambda && nd.op != Op::MemoDelay) || nd.src.empty()) continue;
        RegionNode *br = fg.findRegion(nd.arg.b);
        if (!br || br->params.size() < nd.src.size()) continue;
        const size_t capOff = br->params.size() - nd.src.size();
        if (nd.op == Op::MemoDelay && capOff != 0u) continue;
        bool anyDead = false;
        for (size_t j = 0u; j < nd.src.size() && !anyDead; ++j) if (br->params[capOff + j] < cap && !used[br->params[capOff + j]]) anyDead = true;
        if (!anyDead) continue;
        std::vector<UOpId> newSrc, newP(br->params.begin(), br->params.begin() + static_cast<std::ptrdiff_t>(capOff));
        for (size_t j = 0u; j < nd.src.size(); ++j)
          if (const UOpId pid = br->params[capOff + j]; pid < cap && used[pid]) { newSrc.push_back(nd.src[j]); newP.push_back(pid); }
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
  using namespace idr::defunc;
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
        if (rn.rgnId != site.bodyRgn && !rmR[fnIdx][rn.rgnId] && isInSubtree(orig, rn.rgnId, site.bodyRgn)) { rMap[rn.rgnId] = static_cast<RegionId>(subR.size()); subR.push_back(rn.rgnId); }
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
  for (size_t i = 0u; i < plan.origFnCount; ++i) if (fnMod[i]) compactFnGraph(mod.fns[i], rmN[i], rmR[i]);

  for (uint32_t closId : plan.sortedClosIds) {
    ClosFamily &fam = plan.familiesById.at(closId);
    FnGraph disp{fam.dispatchName, {{Ty::sum(fam.sumId), OwnershipMode::Owned}}, fam.retTy, 0u, {}, {}};
    for (const Ty &at : fam.argTys) disp.params.push_back(FnParam{at, OwnershipMode::Owned});
    auto add = [&](Op op, Ty ty, RegionId home, std::vector<UOpId> src, ArgPayload arg) {
      const UOpId id = static_cast<UOpId>(disp.nodes.size());
      disp.nodes.push_back(UOpNode{id, op, NF_NONE, std::move(ty), home, std::move(src), std::move(arg)}); return id;
    };
    RegionNode rootRn{0u, std::nullopt, RegionKind::FnBody, {}, {}, kNoUOp};
    const UOpId closP = add(Op::Param, Ty::sum(fam.sumId), 0u, {}, ArgPayload::makeParamSlot(0u, OwnershipMode::Owned));
    rootRn.params.push_back(closP);
    std::vector<UOpId> argPs;
    for (size_t i = 0u; i < fam.argTys.size(); ++i) {
      const UOpId p = add(Op::Param, fam.argTys[i], 0u, {}, ArgPayload::makeParamSlot(static_cast<uint32_t>(i + 1u), OwnershipMode::Owned));
      rootRn.params.push_back(p); argPs.push_back(p);
    }
    auto emitArm = [&](RegionNode &dst, const LambdaSite &site) {
      std::vector<UOpId> args = argPs;
      for (size_t fi = 0u; fi < site.capTys.size(); ++fi) {
        const UOpId fld = add(Op::Field, site.capTys[fi], dst.rgnId, {closP}, ArgPayload::makeField(fam.sumId, site.ctorId, static_cast<uint32_t>(fi)));
        dst.stmts.push_back(fld); args.push_back(fld);
      }
      dst.term = add(Op::TailCall, Ty::unit(), dst.rgnId, std::move(args), ArgPayload::makeCall(site.liftedFnIdx, site.liftedName));
    };
    if (fam.lambdaIndices.empty()) {
      rootRn.term = add(Op::Crash, Ty::unit(), 0u, {}, ArgPayload::makeCrash(CrashCause::NoClauseMatched));
      disp.regions.push_back(std::move(rootRn));
    } else if (fam.lambdaIndices.size() == 1u) {
      emitArm(rootRn, plan.allLambdas[fam.lambdaIndices[0]]); disp.regions.push_back(std::move(rootRn));
    } else {
      const UOpId tagId = add(Op::Tag, Ty::u32(), 0u, {closP}, ArgPayload::none());
      rootRn.stmts.push_back(tagId); disp.regions.push_back(std::move(rootRn));
      std::vector<SwitchArm> arms;
      for (size_t idx : fam.lambdaIndices) {
        const RegionId armId = static_cast<RegionId>(disp.regions.size());
        RegionNode armRn{armId, 0u, RegionKind::SwitchArm, {}, {}, kNoUOp};
        emitArm(armRn, plan.allLambdas[idx]);
        arms.push_back(SwitchArm{BigIntVal::fromUInt64(plan.allLambdas[idx].ctorId), armId});
        disp.regions.push_back(std::move(armRn));
      }
      const RegionId defId = static_cast<RegionId>(disp.regions.size());
      RegionNode defRn{defId, 0u, RegionKind::SwitchArm, {}, {}, add(Op::Unreachable, Ty::unit(), defId, {}, ArgPayload::makeUnreachable(true))};
      disp.regions.push_back(std::move(defRn));
      disp.regions[0].term = add(Op::Switch, Ty::unit(), 0u, {tagId}, ArgPayload::makeSwitch(std::move(arms), defId));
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
    FnGraph &fg = mod.fns[fi];
    std::vector<uint32_t> uses(fg.nodes.empty() ? 0u : maxNodeId(fg) + 1u, 0u);
    for (const UOpNode &nd : fg.nodes) for (UOpId s : nd.src) if (s < uses.size()) ++uses[s];
    std::vector<bool> rmNodes(uses.size(), false);
    const std::vector<bool> rmRgns(fg.regions.empty() ? 0u : maxRegionId(fg) + 1u, false);
    bool promoted = false;
    for (RegionNode &rn : fg.regions) {
      if (!isFnReturningRegion(fg, rn.rgnId) || rn.stmts.empty()) continue;
      UOpNode *term = fg.findNode(rn.term);
      if (!term || term->op != Op::Return || term->src.size() != 1u) continue;
      const UOpId cid = term->src[0];
      if (rn.stmts.back() != cid || cid >= uses.size() || uses[cid] != 1u ||
          std::find(dispatched[fi].begin(), dispatched[fi].end(), cid) == dispatched[fi].end()) continue;
      const UOpNode *cnd = fg.findNode(cid);
      if (!cnd || cnd->op != Op::Call || cnd->arg.a >= mod.fns.size()) continue;
      const FnGraph &disp = mod.fns[cnd->arg.a];
      if (disp.retTy != fg.retTy || cnd->src.size() != disp.params.size()) continue;
      term->op = Op::TailCall; term->ty = Ty::unit(); term->src = cnd->src; term->arg = cnd->arg;
      rn.stmts.pop_back(); rmNodes[cid] = true; promoted = true;
    }
    if (promoted) compactFnGraph(fg, rmNodes, rmRgns);
  }
  return stats;
}

} // namespace idr
