// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Dense graph normalization, single-use/leaf/switch inlining, known-constructor
// peeling, dispatch fusion, invariant ctor specialization, memo inlining, and CAF memoization.

#include "Opt/RewriteInternal.h"

namespace idr::rw {

namespace {

bool isNoClauseCrash(const UOpNode &nd) { return nd.op == Op::Crash && static_cast<CrashCause>(nd.arg.sub2) == CrashCause::NoClauseMatched; }
bool isBlockOp(Op op) {
  switch (op) {
  case Op::Loop: case Op::Range: case Op::Reduce: case Op::Alloc: case Op::ArrayBuild: case Op::ArrayUpdate:
  case Op::Wait: case Op::Lambda: case Op::Apply: case Op::MemoDelay: case Op::Hole: case Op::FrameOp:
  case Op::Dup: case Op::Drop: case Op::Reset: case Op::Reuse: case Op::IsUnique: return true;
  default: return false;
  }
}
bool isHelperName(std::string_view n) {
  return n.starts_with("__idris_lam_") || n.starts_with("__idris_apply_clos_") ||
         n.find("_case_block_in_") != std::string_view::npos || n.find("_with_block_in_") != std::string_view::npos;
}
bool matchConOrAtom(const UOpNode &nd, uint32_t &sid, uint32_t &cid) {
  if (nd.op == Op::Con && nd.arg.tag == ArgTag::Con && nd.arg.mask == 0u) { sid = nd.arg.a; cid = nd.arg.b; return true; }
  if (nd.op == Op::Const && nd.arg.tag == ArgTag::Const && nd.arg.constVal.tag == ConstTag::Atom) { sid = nd.arg.constVal.sumId; cid = nd.arg.constVal.ctorId; return true; }
  return false;
}

struct FnInlineInfo {
  bool hasSingleUseBlock = false, isLeafTiny1Rgn = false, isLeafTinySwitch = false,
       isSingleUse1Rgn = false, isSingleUseSwitch = false,
       isTinyLam1Rgn = false, isTinyDelay = false, isConDispatch = false,
       hasMemoForce = false, hasExitVal = false;
  int32_t switchParamIdx = -1;
};

bool uniqueParamAlwaysLiveAtExit(const FnGraph &fg, UOpId pId) {
  bool anyRet = false;
  for (const RegionNode &rn : fg.regions) {
    if (rn.term >= fg.nodes.size()) continue;
    const UOpNode &tn = fg.nodes[rn.term];
    if (tn.op == Op::Crash || tn.op == Op::Unreachable || tn.op == Op::Switch || tn.op == Op::Jump) continue;
    if (tn.op != Op::Return || tn.src.size() != 1u || tn.src[0] >= fg.nodes.size()) return false;
    anyRet = true;
    const UOpId rv = tn.src[0];
    if (rv == pId) continue;
    const UOpNode &rnd = fg.nodes[rv];
    if (rnd.op == Op::Con && rnd.arg.tag == ArgTag::Con && rnd.arg.a != fg.nodes[pId].ty.meta && containsId(rnd.src, pId)) continue;
    return false;
  }
  return anyRet;
}

FnInlineInfo classifyFn(const FnGraph &fg) {
  FnInlineInfo info;
  if (fg.regions.empty() || fg.root >= fg.regions.size()) return info;
  bool leafOk = true, anyBlock = false, hasJoin = false, delayOther = false;
  uint32_t nonCafDelays = 0u;
  for (const UOpNode &nd : fg.nodes) {
    if (nd.op == Op::Dup || nd.op == Op::Drop || nd.op == Op::Reset || nd.op == Op::Reuse || isNoClauseCrash(nd)) info.hasSingleUseBlock = true;
    if (nd.op == Op::MemoForce) info.hasMemoForce = true;
    if (nd.op == Op::Return || nd.op == Op::TailCall) info.hasExitVal = true;
    if (nd.op == Op::Join || nd.op == Op::Jump) hasJoin = true;
    if (isBlockOp(nd.op)) anyBlock = true;
    const bool nonLeaf = isBlockOp(nd.op) || nd.op == Op::Call || nd.op == Op::TailCall ||
                         (nd.op == Op::Crash && static_cast<CrashCause>(nd.arg.sub2) != CrashCause::PremiseFalse);
    if (nonLeaf) leafOk = false;
    if (nd.op == Op::MemoDelay && nd.arg.tag == ArgTag::MemoDelay && !nd.arg.flag) ++nonCafDelays;
    else if (nonLeaf) delayOther = true;
  }
  const RegionNode &root = fg.regions[fg.root];
  const bool helper = isHelperName(fg.fnName);
  bool rebuildsUnique = false;
  for (size_t pi = 0; pi < fg.params.size(); ++pi) {
    const FnParam &p = fg.params[pi];
    if (p.mode != OwnershipMode::Unique || p.ty.tag != TyTag::TSum) continue;
    const bool liveSumLeaf = leafOk && pi < root.params.size() && uniqueParamAlwaysLiveAtExit(fg, root.params[pi]);
    if (!liveSumLeaf) {
      rebuildsUnique = true;
      if (!(helper && fg.regions.size() <= 12u && fg.nodes.size() <= 120u))
        info.hasSingleUseBlock = true;
    }
  }
  const UOpNode *rt = root.term < fg.nodes.size() ? &fg.nodes[root.term] : nullptr;
  const bool ret1 = rt && rt->op == Op::Return && rt->src.size() == 1u;
  const bool tail1 = rt && rt->op == Op::TailCall && rt->arg.tag == ArgTag::Call;
  const UOpNode *rv0 = (ret1 && rt->src[0] < fg.nodes.size()) ? &fg.nodes[rt->src[0]] : nullptr;
  const bool ok1Rgn = !info.hasSingleUseBlock && !anyBlock && fg.regions.size() == 1u;
  info.isLeafTiny1Rgn = leafOk && !rebuildsUnique && fg.regions.size() == 1u && root.stmts.size() <= (rv0 && rv0->op == Op::Con ? 48u : 24u) && fg.nodes.size() <= 80u && ret1;
  info.isSingleUse1Rgn = ok1Rgn && (ret1 || tail1) && (leafOk || helper);
  info.isTinyLam1Rgn = ok1Rgn && ret1 && fg.fnName.starts_with("__idris_lam_") && root.stmts.size() <= 4u;
  info.isTinyDelay = !info.hasSingleUseBlock && !delayOther && nonCafDelays == 1u && fg.regions.size() == 2u && fg.nodes.size() <= 12u && rv0 && rv0->op == Op::MemoDelay;
  bool noNonRootParams = !hasJoin;
  for (size_t i = 0; i < fg.regions.size() && noNonRootParams; ++i) if (i != fg.root && !fg.regions[i].params.empty()) noNonRootParams = false;
  info.isLeafTinySwitch = leafOk && !rebuildsUnique && noNonRootParams && fg.regions.size() >= 2u && fg.regions.size() <= 8u && fg.nodes.size() <= 40u;
  info.isSingleUseSwitch = !info.hasSingleUseBlock && !anyBlock && noNonRootParams && info.hasExitVal && fg.regions.size() >= 2u && fg.regions.size() <= 16u && fg.nodes.size() <= 80u && (leafOk || helper);
  if (rt && rt->op == Op::Switch && rt->arg.tag == ArgTag::Switch && rt->src.size() == 1u) {
    const UOpId sc = rt->src[0];
    const bool pureSt = std::all_of(root.stmts.begin(), root.stmts.end(), [&](UOpId s) { return s < fg.nodes.size() && opRole(fg.nodes[s].op) == OpRole::RolePure; });
    if (pureSt && sc < fg.nodes.size() && fg.nodes[sc].op == Op::Tag && fg.nodes[sc].src.size() == 1u)
      for (size_t pi = 0; pi < root.params.size(); ++pi)
        if (fg.nodes[sc].src[0] == root.params[pi]) { info.switchParamIdx = static_cast<int32_t>(pi); break; }
  }
  if (info.switchParamIdx == 0 && !info.hasSingleUseBlock && fg.regions.size() >= 2u && fg.regions.size() <= 32u) {
    bool allCon = true, anyCon = false;
    for (size_t ri = 0; ri < fg.regions.size() && allCon; ++ri) {
      if (ri == fg.root) continue;
      const RegionNode &rn = fg.regions[ri];
      if (!rn.params.empty() || rn.term >= fg.nodes.size()) { allCon = false; break; }
      const UOpNode &tn = fg.nodes[rn.term];
      if (tn.op == Op::Unreachable || tn.op == Op::Crash) continue;
      if (tn.op != Op::Return || tn.src.size() != 1u || tn.src[0] >= fg.nodes.size()) { allCon = false; break; }
      const UOpNode &rv = fg.nodes[tn.src[0]]; uint32_t dSid = 0u, dCid = 0u;
      if (rv.home != ri || !matchConOrAtom(rv, dSid, dCid)) { allCon = false; break; }
      anyCon = true;
      for (UOpId s : rn.stmts) if (s >= fg.nodes.size() || (s != tn.src[0] && fg.nodes[s].op != Op::Field && fg.nodes[s].op != Op::Const)) { allCon = false; break; }
      for (UOpId s : rv.src) if (s >= fg.nodes.size() || (fg.nodes[s].home != fg.root && fg.nodes[s].home != ri)) { allCon = false; break; }
    }
    info.isConDispatch = allCon && anyCon;
  }
  return info;
}

bool findKnownCon(const FnGraph &caller, RegionId curR, UOpId val, uint32_t &sid, uint32_t &cid, std::vector<UOpId> &fields) {
  if (val >= caller.nodes.size() || !isDescendantOf(caller, curR, caller.nodes[val].home) || !matchConOrAtom(caller.nodes[val], sid, cid)) return false;
  if (caller.nodes[val].op == Op::Con) fields = caller.nodes[val].src; else fields.clear();
  return true;
}

bool canPeelArm(const FnGraph &callee, RegionId armR, uint32_t swParamIdx, uint32_t sid, uint32_t cid,
                const std::vector<UOpId> &fields, bool isCall, std::unordered_map<UOpId, UOpId> &fieldSubst, bool forbidP0Use = false) {
  fieldSubst.clear();
  if (armR >= callee.regions.size()) return false;
  const auto subRgns = collectSubtreeRegions(callee, armR);
  if (subRgns.size() > (isCall ? 8u : 12u)) return false;
  std::vector<uint8_t> inSub(callee.regions.size(), 0u), isRootP(callee.nodes.size(), 0u);
  for (RegionId r : subRgns) inSub[r] = 1u;
  const RegionNode &cRoot = callee.regions[callee.root];
  if (swParamIdx >= cRoot.params.size()) return false;
  for (UOpId p : cRoot.params) if (p < isRootP.size()) isRootP[p] = 1u;
  if (isCall) {
    bool anyExit = false;
    for (RegionId sr : subRgns) {
      const UOpId tid = callee.regions[sr].term;
      if (tid >= callee.nodes.size()) return false;
      const auto &tn = callee.nodes[tid];
      if ((tn.op == Op::Return && tn.src.size() == 1u) || (tn.op == Op::TailCall && tn.arg.tag == ArgTag::Call)) anyExit = true;
    }
    if (!anyExit) return false;
  }
  uint32_t nodeCnt = 0u;
  const UOpId p0 = cRoot.params[swParamIdx];
  for (const UOpNode &nd : callee.nodes) {
    if (nd.home >= inSub.size() || !inSub[nd.home]) continue;
    if (++nodeCnt > (isCall ? 40u : 48u) || isBlockOp(nd.op) || isNoClauseCrash(nd)) return false;
    if (nd.op == Op::Field && nd.arg.tag == ArgTag::Field && nd.src.size() == 1u &&
        nd.src[0] == p0 && nd.arg.a == sid && nd.arg.b == cid && nd.arg.c < fields.size()) {
      fieldSubst.emplace(nd.nodeId, fields[nd.arg.c]); continue;
    }
    for (UOpId s : nd.src)
      if (s >= callee.nodes.size() || (forbidP0Use && s == p0) ||
          (!inSub[callee.nodes[s].home] && !isRootP[s] && !(callee.nodes[s].home == callee.root && callee.nodes[s].op == Op::Const))) return false;
  }
  return true;
}

void spliceSubgraph(FnGraph &caller, const FnGraph &callee, RegionId curR, RegionId entryR,
                    const std::vector<UOpId> &args, const std::unordered_map<UOpId, UOpId> &fieldSubst,
                    bool isCall, size_t stmtPos, const std::unordered_map<std::string_view, size_t> &fnByName,
                    std::vector<uint32_t> &callCount, bool countCloned) {
  const RegionNode &cRoot = callee.regions[callee.root];
  std::vector<RegionId> rMap(callee.regions.size(), kNoRegion); rMap[entryR] = curR;
  const size_t rgnBase = caller.regions.size();
  for (RegionId cr : collectSubtreeRegions(callee, entryR)) if (cr != entryR) { rMap[cr] = static_cast<RegionId>(caller.regions.size()); caller.regions.push_back(callee.regions[cr]); }
  auto mapR = [&](RegionId r) { return (r < rMap.size() && rMap[r] != kNoRegion) ? rMap[r] : r; };

  std::vector<UOpId> nMap(callee.nodes.size(), kNoUOp);
  for (size_t pi = 0; pi < cRoot.params.size() && pi < args.size(); ++pi) nMap[cRoot.params[pi]] = args[pi];
  for (const auto &[o, r] : fieldSubst) if (o < nMap.size()) nMap[o] = r;
  std::vector<uint8_t> cloneC(callee.nodes.size(), 0u);
  if (entryR != callee.root)
    for (const UOpNode &nd : callee.nodes)
      if (nd.home < rMap.size() && rMap[nd.home] != kNoRegion && nMap[nd.nodeId] == kNoUOp)
        for (UOpId s : nd.src) if (s < callee.nodes.size() && nMap[s] == kNoUOp && callee.nodes[s].home == callee.root && callee.nodes[s].op == Op::Const) cloneC[s] = 1u;

  const UOpId entryTermId = callee.regions[entryR].term, callId = isCall ? caller.regions[curR].stmts[stmtPos] : kNoUOp;
  const bool dropRet = isCall && entryTermId < callee.nodes.size() && callee.nodes[entryTermId].op == Op::Return;
  const Ty callTy = isCall ? caller.nodes[callId].ty : Ty::unit();
  const size_t nodeBase = caller.nodes.size();
  for (size_t cn = 0; cn < callee.nodes.size(); ++cn) {
    if (nMap[cn] != kNoUOp || (dropRet && cn == entryTermId) || callee.nodes[cn].home >= rMap.size() || (rMap[callee.nodes[cn].home] == kNoRegion && !cloneC[cn])) continue;
    const auto newId = static_cast<UOpId>(caller.nodes.size()); nMap[cn] = newId;
    UOpNode cp = callee.nodes[cn]; cp.nodeId = newId; cp.home = cloneC[cn] ? curR : mapR(cp.home); remapArgRegions(cp.arg, rMap);
    if (isCall && cn == entryTermId && cp.op == Op::TailCall) { cp.op = Op::Call; cp.ty = callTy; cp.flags &= static_cast<uint16_t>(~NF_MUST_TAIL); }
    caller.nodes.push_back(std::move(cp));
  }
  auto mapN = [&](UOpId u) { return (u < nMap.size() && nMap[u] != kNoUOp) ? nMap[u] : u; };
  for (size_t ni = nodeBase; ni < caller.nodes.size(); ++ni) {
    for (UOpId &s : caller.nodes[ni].src) s = mapN(s);
    if (countCloned && isCallNode(caller.nodes[ni])) if (auto it = fnByName.find(caller.nodes[ni].arg.name); it != fnByName.end()) ++callCount[it->second];
  }
  for (size_t nr = rgnBase; nr < caller.regions.size(); ++nr) {
    auto &rn = caller.regions[nr]; rn.rgnId = static_cast<RegionId>(nr);
    if (rn.parent) rn.parent = mapR(*rn.parent);
    for (UOpId &p : rn.params) p = mapN(p);
    std::vector<UOpId> cst; for (UOpId s : rn.stmts) if (!fieldSubst.contains(s)) cst.push_back(mapN(s));
    rn.stmts = std::move(cst); rn.term = mapN(rn.term);
  }
  std::vector<UOpId> est; for (UOpId s : callee.regions[entryR].stmts) if (!fieldSubst.contains(s)) est.push_back(mapN(s));
  auto &st = caller.regions[curR].stmts;
  if (!isCall) {
    const UOpId oldTermId = caller.regions[curR].term;
    st.insert(st.end(), est.begin(), est.end()); caller.regions[curR].term = mapN(entryTermId);
    if (oldTermId < caller.nodes.size()) killNode(caller, oldTermId, curR);
  } else {
    const UOpId mappedRet = dropRet ? mapN(callee.nodes[entryTermId].src[0]) : mapN(entryTermId);
    if (!dropRet) est.push_back(mappedRet);
    spliceReplace(st, stmtPos, est); replaceAllUses(caller, callId, mappedRet); killNode(caller, callId, curR);
  }
}

void spliceCallWithJoin(FnGraph &caller, const FnGraph &callee, RegionId curR, size_t stmtPos,
                        const std::vector<UOpId> &args, const std::unordered_map<std::string_view, size_t> &fnByName,
                        std::vector<uint32_t> &callCount, bool countCloned,
                        RegionId entryR = kNoRegion, const std::unordered_map<UOpId, UOpId> *fieldSubstPtr = nullptr) {
  if (entryR == kNoRegion) entryR = callee.root;
  const UOpId callId = caller.regions[curR].stmts[stmtPos]; const Ty callTy = caller.nodes[callId].ty;
  const auto joinR = static_cast<RegionId>(caller.regions.size());
  caller.regions.push_back(RegionNode{joinR, curR, RegionKind::Join, {}, {}, kNoUOp});
  const UOpId jParam = addDenseNode(caller, Op::Param, callTy, joinR, {}, ArgPayload::makeParamSlot(0u, OwnershipMode::Owned));
  caller.regions[joinR].params.push_back(jParam);
  {
    auto &st = caller.regions[curR].stmts;
    caller.regions[joinR].stmts.assign(st.begin() + static_cast<std::ptrdiff_t>(stmtPos + 1u), st.end());
    st.resize(stmtPos); caller.regions[joinR].term = caller.regions[curR].term; caller.regions[curR].term = kNoUOp;
  }
  replaceAllUses(caller, callId, jParam); killNode(caller, callId, curR);
  std::vector<uint8_t> moved(caller.nodes.size(), 0u); moved[jParam] = 1u;
  for (UOpId s : caller.regions[joinR].stmts) if (s < moved.size()) moved[s] = 1u;
  if (caller.regions[joinR].term < moved.size()) moved[caller.regions[joinR].term] = 1u;
  for (bool mprog = true; mprog;) {
    mprog = false;
    for (const UOpNode &nd : caller.nodes) {
      if (nd.home != curR || moved[nd.nodeId]) continue;
      for (UOpId s : nd.src) if (s < moved.size() && moved[s]) { moved[nd.nodeId] = 1u; mprog = true; break; }
    }
  }
  for (UOpId u = 0; u < moved.size(); ++u) {
    if (!moved[u]) continue;
    caller.nodes[u].home = joinR;
    forEachArgRegion(caller.nodes[u].arg, [&](RegionId cr) { if (cr < caller.regions.size() && caller.regions[cr].parent == curR) caller.regions[cr].parent = joinR; }, false);
  }
  caller.regions[curR].stmts.push_back(addDenseNode(caller, Op::Join, Ty::unit(), curR, {}, ArgPayload::makeRegion(joinR)));
  const std::unordered_map<UOpId, UOpId> kNoSubst; const size_t spliceBase = caller.nodes.size();
  spliceSubgraph(caller, callee, curR, entryR, args, fieldSubstPtr ? *fieldSubstPtr : kNoSubst, false, 0u, fnByName, callCount, countCloned);
  for (size_t ni = spliceBase, nEnd = caller.nodes.size(); ni < nEnd; ++ni) {
    if (caller.nodes[ni].op == Op::Return && caller.nodes[ni].src.size() == 1u) {
      caller.nodes[ni].op = Op::Jump; caller.nodes[ni].ty = Ty::unit(); caller.nodes[ni].flags = 0u; caller.nodes[ni].arg = ArgPayload::makeJump(joinR);
    } else if (caller.nodes[ni].op == Op::TailCall && caller.nodes[ni].arg.tag == ArgTag::Call)
      demoteTailCall(caller, static_cast<UOpId>(ni), caller.nodes[ni].home, callTy, Op::Jump, ArgPayload::makeJump(joinR));
  }
}

std::optional<FnGraph> buildFusedDispatch(const FnGraph &calA, const FnGraph &calB, std::string name) {
  const RegionNode &rA = calA.regions[calA.root], &rB = calB.regions[calB.root];
  const UOpNode &swA = calA.nodes[rA.term], &swB = calB.nodes[rB.term];
  if (rA.params.empty() || rB.params.empty() || swA.op != Op::Switch || swB.op != Op::Switch) return std::nullopt;
  FnGraph out{std::move(name), calA.params, calB.retTy, 0u, {}, {RegionNode{0u, std::nullopt, RegionKind::FnBody, {}, {}, kNoUOp}}};
  out.params.insert(out.params.end(), calB.params.begin() + 1, calB.params.end());
  std::vector<UOpId> pMapA(calA.nodes.size(), kNoUOp), extraBParams;
  for (size_t i = 0; i < out.params.size(); ++i) {
    const UOpId id = addDenseNode(out, Op::Param, out.params[i].ty, 0u, {}, ArgPayload::makeParamSlot(static_cast<uint32_t>(i), out.params[i].mode));
    out.regions[0].params.push_back(id);
    if (i < rA.params.size()) pMapA[rA.params[i]] = id; else extraBParams.push_back(id);
  }
  const UOpId tagId = addDenseNode(out, Op::Tag, Ty::u32(), 0u, {pMapA[rA.params[0]]}, ArgPayload::none());
  out.regions[0].stmts.push_back(tagId);

  std::unordered_map<RegionId, RegionId> armMapA;
  const std::unordered_map<std::string_view, size_t> noMap; std::vector<uint32_t> noCnt;
  auto emitArmA = [&](RegionId srcArm) -> std::optional<RegionId> {
    if (auto it = armMapA.find(srcArm); it != armMapA.end()) return it->second;
    const RegionNode &rnA = calA.regions[srcArm];
    const auto dstArm = static_cast<RegionId>(out.regions.size());
    out.regions.push_back(RegionNode{dstArm, 0u, RegionKind::SwitchArm, {}, {}, kNoUOp});
    armMapA.emplace(srcArm, dstArm);
    const UOpNode &tnA = calA.nodes[rnA.term];
    if (tnA.op == Op::Unreachable || tnA.op == Op::Crash) {
      out.regions[dstArm].term = addDenseNode(out, tnA.op, tnA.ty, dstArm, {}, tnA.arg, tnA.flags); return dstArm;
    }
    std::vector<UOpId> localMapA = pMapA;
    const UOpId retValA = tnA.src[0]; const UOpNode &rv = calA.nodes[retValA];
    for (UOpId s : rnA.stmts) {
      if (s == retValA) continue;
      UOpNode cp = calA.nodes[s];
      for (UOpId &x : cp.src) { if (x >= localMapA.size() || localMapA[x] == kNoUOp) return std::nullopt; x = localMapA[x]; }
      const UOpId nid = addDenseNode(out, cp.op, std::move(cp.ty), dstArm, std::move(cp.src), std::move(cp.arg), cp.flags);
      out.regions[dstArm].stmts.push_back(nid); localMapA[s] = nid;
    }
    uint32_t sid = 0u, cid = 0u; std::vector<UOpId> mappedFields;
    if (!matchConOrAtom(rv, sid, cid)) return std::nullopt;
    if (rv.op == Op::Con) {
      for (UOpId f : rv.src) {
        if (f < localMapA.size() && localMapA[f] != kNoUOp) mappedFields.push_back(localMapA[f]);
        else if (f < calA.nodes.size() && calA.nodes[f].op == Op::Const) {
          const auto &cf = calA.nodes[f];
          localMapA[f] = addDenseNode(out, cf.op, cf.ty, dstArm, cf.src, cf.arg, cf.flags); mappedFields.push_back(localMapA[f]);
        } else return std::nullopt;
      }
    }
    const RegionId armB = switchArmFor(swB, static_cast<int64_t>(cid));
    std::unordered_map<UOpId, UOpId> fSubst;
    if (!canPeelArm(calB, armB, 0u, sid, cid, mappedFields, false, fSubst, true)) return std::nullopt;
    std::vector<UOpId> argsB{kNoUOp}; argsB.insert(argsB.end(), extraBParams.begin(), extraBParams.end());
    spliceSubgraph(out, calB, dstArm, armB, argsB, fSubst, false, 0u, noMap, noCnt, false);
    return dstArm;
  };
  std::vector<SwitchArm> newArms;
  for (const SwitchArm &a : swA.arg.switchArms) { auto r = emitArmA(a.target); if (!r) return std::nullopt; newArms.push_back(SwitchArm{a.key, *r}); }
  auto defR = emitArmA(swA.arg.b); if (!defR) return std::nullopt;
  out.regions[0].term = addDenseNode(out, Op::Switch, Ty::unit(), 0u, {tagId}, ArgPayload::makeSwitch(std::move(newArms), *defR));
  return out;
}

bool collapseBoolSwitches(FnGraph &fg) {
  bool any = false;
  for (size_t ri = 0; ri < fg.regions.size(); ++ri) {
    const UOpId tid = fg.regions[ri].term;
    if (tid >= fg.nodes.size()) continue;
    const UOpNode &sw = fg.nodes[tid];
    if (sw.op != Op::Switch || sw.arg.tag != ArgTag::Switch || sw.src.size() != 1u || sw.src[0] >= fg.nodes.size()) continue;
    auto pureBoolRet = [&](RegionId ar) -> std::optional<bool> {
      if (ar >= fg.regions.size() || !fg.regions[ar].params.empty() || !fg.regions[ar].stmts.empty()) return std::nullopt;
      const UOpId at = fg.regions[ar].term;
      if (at >= fg.nodes.size() || fg.nodes[at].op != Op::Return || fg.nodes[at].src.size() != 1u) return std::nullopt;
      const UOpId rv = fg.nodes[at].src[0];
      return (rv < fg.nodes.size() && fg.nodes[rv].op == Op::Const && fg.nodes[rv].arg.constVal.tag == ConstTag::Bool)
                 ? std::optional(fg.nodes[rv].arg.constVal.boolVal) : std::nullopt;
    };
    const auto r = static_cast<RegionId>(ri);
    auto mkBool = [&](bool b) { return addDenseNode(fg, Op::Const, Ty::boolean(), r, {}, ArgPayload::makeConst(ConstVal::boolean(b))); };
    auto constBool = [&](UOpId u) -> std::optional<bool> {
      return (u < fg.nodes.size() && fg.nodes[u].op == Op::Const && fg.nodes[u].arg.constVal.tag == ConstTag::Bool)
                 ? std::optional(fg.nodes[u].arg.constVal.boolVal) : std::nullopt;
    };
    auto combineWhere = [&](UOpId cond, UOpId vt, UOpId vf) -> UOpId {
      if (vt == vf) return vt;
      if (auto bt = constBool(vt), bf = constBool(vf); bt && bf) {
        if (*bt == *bf) return mkBool(*bt);
        return *bt ? cond : addDenseNode(fg, Op::Alu, Ty::boolean(), r, {cond}, ArgPayload::makeAlu(AluOp::Not));
      }
      return addDenseNode(fg, Op::Where, Ty::boolean(), r, {cond, vt, vf}, ArgPayload::none());
    };
    auto armBool = [&](int64_t k) -> std::optional<bool> { return pureBoolRet(switchArmFor(fg.nodes[tid], k)); };
    auto evalTag = [&](auto &self, UOpId u, int d) -> std::optional<UOpId> {
      if (d > 4 || u >= fg.nodes.size()) return std::nullopt;
      uint32_t sid = 0u, cid = 0u;
      if (matchConOrAtom(fg.nodes[u], sid, cid)) { auto b = armBool(static_cast<int64_t>(cid)); return b ? std::optional(mkBool(*b)) : std::nullopt; }
      if (fg.nodes[u].op == Op::Where && fg.nodes[u].src.size() == 3u && fg.nodes[u].src[0] < fg.nodes.size() && fg.nodes[fg.nodes[u].src[0]].ty.tag == TyTag::TBool) {
        const UOpId c = fg.nodes[u].src[0], a = fg.nodes[u].src[1], b = fg.nodes[u].src[2];
        auto va = self(self, a, d + 1), vb = self(self, b, d + 1);
        if (va && vb) return combineWhere(c, *va, *vb);
      }
      return std::nullopt;
    };
    auto evalInt = [&](auto &self, UOpId u, int d) -> std::optional<UOpId> {
      if (d > 4 || u >= fg.nodes.size()) return std::nullopt;
      const UOpNode &un = fg.nodes[u];
      if (un.op == Op::Const && un.arg.constVal.tag == ConstTag::Bits) {
        auto b = armBool(toSigned(un.arg.constVal.width, rawBitsOf(un.arg.constVal)));
        return b ? std::optional(mkBool(*b)) : std::nullopt;
      }
      if (un.ty.tag == TyTag::TBool) {
        auto bT = armBool(1), bF = armBool(0);
        if (bT && bF) return combineWhere(u, mkBool(*bT), mkBool(*bF));
      }
      if (un.op == Op::Where && un.src.size() == 3u && un.src[0] < fg.nodes.size() && fg.nodes[un.src[0]].ty.tag == TyTag::TBool) {
        const UOpId c = un.src[0], a = un.src[1], b = un.src[2];
        auto va = self(self, a, d + 1), vb = self(self, b, d + 1);
        if (va && vb) return combineWhere(c, *va, *vb);
      }
      if (un.op == Op::Tag && un.src.size() == 1u) return evalTag(evalTag, un.src[0], d);
      return std::nullopt;
    };
    if (auto res = evalInt(evalInt, sw.src[0], 0)) {
      fg.nodes[tid] = UOpNode{tid, Op::Return, 0, Ty::unit(), r, {*res}, ArgPayload::none()};
      any = true;
    }
  }
  return any;
}

bool simplifyJoins(FnGraph &fg) {
  for (const UOpNode &nd : fg.nodes) if (nd.op == Op::Dup || nd.op == Op::Drop || nd.op == Op::Reset || nd.op == Op::Reuse || nd.op == Op::Hole) return false;
  bool any = false;
  for (bool progress = true; progress;) {
    progress = false;
    std::vector<uint8_t> reach; const auto rq = collectReachableRegions(fg, reach);
    // 1. Uniform-jump switch collapse (all non-unreachable arms jump identically to one join).
    for (RegionId r : rq) {
      const UOpId tid = fg.regions[r].term;
      if (tid >= fg.nodes.size() || fg.nodes[tid].op != Op::Switch || fg.nodes[tid].arg.tag != ArgTag::Switch) continue;
      RegionId tgt = kNoRegion; std::vector<UOpId> args; bool ok = true, anyJ = false;
      auto chk = [&](RegionId ar) {
        if (ar >= fg.regions.size() || !fg.regions[ar].params.empty() || !fg.regions[ar].stmts.empty() || fg.regions[ar].term >= fg.nodes.size()) { ok = false; return; }
        const UOpNode &at = fg.nodes[fg.regions[ar].term];
        if (at.op == Op::Unreachable) return;
        if (at.op != Op::Jump || at.arg.tag != ArgTag::Jump) { ok = false; return; }
        if (!anyJ) { tgt = at.arg.b; args = at.src; anyJ = true; }
        else if (tgt != at.arg.b || args != at.src) ok = false;
      };
      for (const SwitchArm &a : fg.nodes[tid].arg.switchArms) if (ok) chk(a.target);
      if (ok) chk(fg.nodes[tid].arg.b);
      if (ok && anyJ) {
        fg.nodes[tid] = UOpNode{tid, Op::Jump, 0, Ty::unit(), r, std::move(args), ArgPayload::makeJump(tgt)};
        any = progress = true;
      }
    }
    if (progress) continue;
    // Collect live jumps per join target.
    std::vector<std::vector<RegionId>> jumpsTo(fg.regions.size());
    for (RegionId r : rq)
      if (const UOpId t = fg.regions[r].term; t < fg.nodes.size() && fg.nodes[t].op == Op::Jump && fg.nodes[t].arg.tag == ArgTag::Jump && fg.nodes[t].arg.b < jumpsTo.size())
        jumpsTo[fg.nodes[t].arg.b].push_back(r);
    for (RegionId ownerR : rq) {
      for (size_t si = 0; si < fg.regions[ownerR].stmts.size(); ++si) {
        const UOpId jStmt = fg.regions[ownerR].stmts[si];
        if (jStmt >= fg.nodes.size() || fg.nodes[jStmt].op != Op::Join || fg.nodes[jStmt].arg.tag != ArgTag::Region) continue;
        const RegionId jr = fg.nodes[jStmt].arg.b;
        if (jr >= fg.regions.size()) continue;
        const auto &jrs = jumpsTo[jr];
        // 2. Single-predecessor join inlining.
        if (jrs.size() == 1u) {
          const RegionId jmpR = jrs[0]; const UOpId jmpId = fg.regions[jmpR].term;
          if (!isDescendantOf(fg, jmpR, jr) && fg.nodes[jmpId].src.size() == fg.regions[jr].params.size()) {
            const std::vector<UOpId> jArgs = fg.nodes[jmpId].src;
            for (size_t k = 0; k < jArgs.size(); ++k) { replaceAllUses(fg, fg.regions[jr].params[k], jArgs[k]); killNode(fg, fg.regions[jr].params[k], jr); }
            reparentRegion(fg, jr, jmpR);
            fg.regions[jmpR].stmts.insert(fg.regions[jmpR].stmts.end(), fg.regions[jr].stmts.begin(), fg.regions[jr].stmts.end());
            fg.regions[jmpR].term = fg.regions[jr].term;
            killNode(fg, jmpId, jmpR);
            fg.regions[ownerR].stmts.erase(fg.regions[ownerR].stmts.begin() + static_cast<std::ptrdiff_t>(si));
            killNode(fg, jStmt, ownerR);
            fg.regions[jr] = RegionNode{jr, std::nullopt, RegionKind::Join, {}, {}, kNoUOp};
            any = progress = true; break;
          }
        }
        // 3. Known-Con join threading (injective onto arms -> zero duplication).
        if (jrs.size() >= 2u && fg.regions[jr].params.size() == 1u && fg.regions[jr].term < fg.nodes.size()) {
          const UOpId p0 = fg.regions[jr].params[0], swId = fg.regions[jr].term;
          const UOpNode &sw = fg.nodes[swId];
          const UOpId tagId = (sw.op == Op::Switch && sw.arg.tag == ArgTag::Switch && sw.src.size() == 1u) ? sw.src[0] : kNoUOp;
          bool canThread = fg.nodes[p0].ty.tag == TyTag::TSum && tagId < fg.nodes.size() &&
                           fg.nodes[tagId].op == Op::Tag && fg.nodes[tagId].src.size() == 1u && fg.nodes[tagId].src[0] == p0;
          for (UOpId s : fg.regions[jr].stmts) if (s != tagId) canThread = false;
          if (canThread)
            for (const UOpNode &nd : fg.nodes) if (nd.nodeId != swId && containsId(nd.src, tagId)) { canThread = false; break; }
          struct JMatch { RegionId jmpR, armR; uint32_t sid, cid; std::vector<UOpId> flds; };
          std::vector<JMatch> matches; std::unordered_set<RegionId> usedArms;
          if (canThread) {
            for (RegionId jmpR : jrs) {
              const UOpId jmpId = fg.regions[jmpR].term;
              if (isDescendantOf(fg, jmpR, jr) || fg.nodes[jmpId].src.size() != 1u) { canThread = false; break; }
              uint32_t sid = 0u, cid = 0u; std::vector<UOpId> flds;
              if (!findKnownCon(fg, jmpR, fg.nodes[jmpId].src[0], sid, cid, flds)) { canThread = false; break; }
              const RegionId armR = switchArmFor(sw, static_cast<int64_t>(cid));
              if (armR >= fg.regions.size() || !fg.regions[armR].params.empty() || !usedArms.insert(armR).second) { canThread = false; break; }
              matches.push_back(JMatch{jmpR, armR, sid, cid, std::move(flds)});
            }
          }
          std::vector<std::pair<UOpId, UOpId>> fieldReps;
          if (canThread) {
            std::vector<int32_t> ownerMatch(fg.regions.size(), -1);
            for (size_t mi = 0; mi < matches.size(); ++mi)
              for (RegionId sr : collectSubtreeRegions(fg, matches[mi].armR)) ownerMatch[sr] = static_cast<int32_t>(mi);
            for (const UOpNode &nd : fg.nodes) {
              if (nd.nodeId == tagId || nd.home >= reach.size() || !reach[nd.home] || !containsId(nd.src, p0)) continue;
              const int32_t mi = ownerMatch[nd.home];
              if (mi < 0 || nd.op != Op::Field || nd.arg.tag != ArgTag::Field || nd.src.size() != 1u) { canThread = false; break; }
              const JMatch &jm = matches[static_cast<size_t>(mi)];
              if (nd.arg.a != jm.sid || nd.arg.b != jm.cid || nd.arg.c >= jm.flds.size()) { canThread = false; break; }
              fieldReps.push_back({nd.nodeId, jm.flds[nd.arg.c]});
            }
          }
          if (canThread) {
            for (auto [fid, rep] : fieldReps) {
              replaceAllUses(fg, fid, rep); killNode(fg, fid, fg.nodes[fid].home);
              for (RegionNode &rn : fg.regions) std::erase(rn.stmts, fid);
            }
            for (const JMatch &m : matches) {
              const UOpId jmpId = fg.regions[m.jmpR].term;
              reparentRegion(fg, m.armR, m.jmpR);
              fg.regions[m.jmpR].stmts.insert(fg.regions[m.jmpR].stmts.end(), fg.regions[m.armR].stmts.begin(), fg.regions[m.armR].stmts.end());
              fg.regions[m.jmpR].term = fg.regions[m.armR].term;
              killNode(fg, jmpId, m.jmpR);
              fg.regions[m.armR] = RegionNode{m.armR, std::nullopt, RegionKind::SwitchArm, {}, {}, kNoUOp};
            }
            fg.regions[ownerR].stmts.erase(fg.regions[ownerR].stmts.begin() + static_cast<std::ptrdiff_t>(si));
            killNode(fg, jStmt, ownerR); killNode(fg, p0, jr); killNode(fg, tagId, jr); killNode(fg, swId, jr);
            fg.regions[jr] = RegionNode{jr, std::nullopt, RegionKind::Join, {}, {}, kNoUOp};
            any = progress = true; break;
          }
        }
        // 4. Uniform-arg & Product-Con join unboxing (eliminates Res/tuple boxing across joins).
        if (jrs.size() >= 2u && !fg.regions[jr].params.empty()) {
          bool unboxed = false;
          for (size_t pk = 0; pk < fg.regions[jr].params.size() && !unboxed; ++pk) {
            const UOpId pId = fg.regions[jr].params[pk];
            // 4a. Every jump passes the exact same dominating value -> drop redundant join param.
            UOpId sameV = kNoUOp; bool allSame = true;
            for (RegionId jmpR : jrs) {
              const UOpNode &jn = fg.nodes[fg.regions[jmpR].term];
              if (pk >= jn.src.size()) { allSame = false; break; }
              if (sameV == kNoUOp) sameV = jn.src[pk]; else if (sameV != jn.src[pk]) { allSame = false; break; }
            }
            if (allSame && sameV < fg.nodes.size() && isDescendantOf(fg, jr, fg.nodes[sameV].home)) {
              replaceAllUses(fg, pId, sameV); killNode(fg, pId, jr);
              fg.regions[jr].params.erase(fg.regions[jr].params.begin() + static_cast<std::ptrdiff_t>(pk));
              for (size_t q = 0; q < fg.regions[jr].params.size(); ++q) fg.nodes[fg.regions[jr].params[q]].arg.a = static_cast<uint32_t>(q);
              for (RegionId jmpR : jrs) { auto &js = fg.nodes[fg.regions[jmpR].term].src; js.erase(js.begin() + static_cast<std::ptrdiff_t>(pk)); }
              any = progress = unboxed = true; break;
            }
            // 4b. Every jump passes a known Con of the SAME (sumId, ctorId) & pId only read via Field/Tag.
            if (fg.nodes[pId].ty.tag != TyTag::TSum) continue;
            uint32_t cSid = 0u, cCid = 0u; size_t arity = 0u; bool sameCtor = true;
            std::vector<std::vector<UOpId>> jFlds;
            for (size_t ji = 0; ji < jrs.size() && sameCtor; ++ji) {
              const UOpNode &jn = fg.nodes[fg.regions[jrs[ji]].term];
              uint32_t s = 0u, c = 0u; std::vector<UOpId> fs;
              if (pk >= jn.src.size() || !findKnownCon(fg, jrs[ji], jn.src[pk], s, c, fs)) { sameCtor = false; break; }
              if (ji == 0u) { cSid = s; cCid = c; arity = fs.size(); }
              else if (s != cSid || c != cCid || fs.size() != arity) { sameCtor = false; break; }
              jFlds.push_back(std::move(fs));
            }
            if (!sameCtor || arity == 0u || arity > 4u || fg.regions[jr].params.size() + arity - 1u > 8u) continue;
            std::vector<UOpId> fieldNodes, tagNodes; bool onlyUnpack = true;
            for (const UOpNode &nd : fg.nodes) {
              if (nd.home >= reach.size() || !reach[nd.home] || !containsId(nd.src, pId)) continue;
              if (nd.op == Op::Field && nd.arg.tag == ArgTag::Field && nd.src.size() == 1u &&
                  nd.arg.a == cSid && nd.arg.b == cCid && nd.arg.c < arity) { fieldNodes.push_back(nd.nodeId); continue; }
              if (nd.op == Op::Tag && nd.src.size() == 1u) { tagNodes.push_back(nd.nodeId); continue; }
              onlyUnpack = false; break;
            }
            if (!onlyUnpack || (fieldNodes.empty() && tagNodes.empty())) continue;
            std::vector<UOpId> newPs;
            for (size_t fi = 0; fi < arity; ++fi)
              newPs.push_back(addDenseNode(fg, Op::Param, fg.nodes[jFlds[0][fi]].ty, jr, {}, ArgPayload::makeParamSlot(0u, OwnershipMode::Owned)));
            for (UOpId fid : fieldNodes) {
              replaceAllUses(fg, fid, newPs[fg.nodes[fid].arg.c]); killNode(fg, fid, fg.nodes[fid].home);
              for (RegionNode &rn : fg.regions) std::erase(rn.stmts, fid);
            }
            for (UOpId tid2 : tagNodes) {
              fg.nodes[tid2] = UOpNode{tid2, Op::Const, 0, Ty::u32(), fg.nodes[tid2].home, {}, ArgPayload::makeConst(ConstVal::bitsU(Width::W32, cCid))};
              for (RegionNode &rn : fg.regions) std::erase(rn.stmts, tid2);
            }
            killNode(fg, pId, jr);
            spliceReplace(fg.regions[jr].params, pk, newPs);
            for (size_t q = 0; q < fg.regions[jr].params.size(); ++q) fg.nodes[fg.regions[jr].params[q]].arg.a = static_cast<uint32_t>(q);
            for (size_t ji = 0; ji < jrs.size(); ++ji) spliceReplace(fg.nodes[fg.regions[jrs[ji]].term].src, pk, jFlds[ji]);
            any = progress = unboxed = true; break;
          }
          if (unboxed) break;
        }
      }
      if (progress) break;
    }
  }
  return any;
}

void foldLocalConFields(FnGraph &fg, const UIRModule &mod) {
  for (const UOpNode &nd : fg.nodes) if (nd.op == Op::Reset || nd.op == Op::Reuse || nd.op == Op::Hole) return;
  for (bool progress = true; progress;) {
    progress = false;
    for (size_t i = 0; i < fg.nodes.size(); ++i) {
      const UOpNode &nd = fg.nodes[i];
      if (nd.op == Op::Con && nd.arg.tag == ArgTag::Con && nd.arg.mask == 0u && nd.flags == 0u && !nd.src.empty()) {
        const SumDecl *sd = mod.findSum(nd.arg.a);
        if (sd && nd.arg.b < sd->ctors.size() && sd->ctors[nd.arg.b].size() == nd.src.size()) {
          UOpId base = kNoUOp; bool etaOk = true;
          for (size_t fi = 0; fi < nd.src.size(); ++fi) {
            const UOpId fv = nd.src[fi];
            if (fv >= fg.nodes.size() || fg.nodes[fv].op != Op::Field || fg.nodes[fv].arg.tag != ArgTag::Field ||
                fg.nodes[fv].src.size() != 1u || fg.nodes[fv].arg.a != nd.arg.a || fg.nodes[fv].arg.b != nd.arg.b ||
                fg.nodes[fv].arg.c != static_cast<uint32_t>(fi)) { etaOk = false; break; }
            if (fi == 0u) base = fg.nodes[fv].src[0]; else if (fg.nodes[fv].src[0] != base) { etaOk = false; break; }
          }
          if (etaOk && base < fg.nodes.size() && fg.nodes[base].ty == nd.ty && isDescendantOf(fg, nd.home, fg.nodes[base].home) &&
              !(fg.nodes[base].op == Op::Con && fg.nodes[base].arg.mask != 0u)) {
            replaceAllUses(fg, nd.nodeId, base); killNode(fg, nd.nodeId, nd.home);
            for (RegionNode &rn : fg.regions) std::erase(rn.stmts, nd.nodeId);
            progress = true; continue;
          }
        }
      }
      if ((nd.op != Op::Field && nd.op != Op::Tag) || nd.src.size() != 1u) continue;
      uint32_t sid = 0u, cid = 0u; std::vector<UOpId> flds;
      if (!findKnownCon(fg, nd.home, nd.src[0], sid, cid, flds)) continue;
      if (nd.op == Op::Field) {
        if (nd.arg.tag != ArgTag::Field || sid != nd.arg.a || cid != nd.arg.b || nd.arg.c >= flds.size()) continue;
        replaceAllUses(fg, nd.nodeId, flds[nd.arg.c]); killNode(fg, nd.nodeId, nd.home);
      } else fg.nodes[i] = UOpNode{nd.nodeId, Op::Const, 0, Ty::u32(), nd.home, {}, ArgPayload::makeConst(ConstVal::bitsU(Width::W32, cid))};
      for (RegionNode &rn : fg.regions) std::erase(rn.stmts, nd.nodeId);
      progress = true;
    }
  }
}

bool foldConstSwitches(FnGraph &fg) {
  bool any = false;
  for (bool progress = true; progress;) {
    progress = false;
    for (size_t ri = 0; ri < fg.regions.size(); ++ri) {
      const UOpId tid = fg.regions[ri].term;
      if (tid >= fg.nodes.size()) continue;
      const UOpNode &sw = fg.nodes[tid];
      if (sw.op != Op::Switch || sw.arg.tag != ArgTag::Switch || sw.src.size() != 1u || sw.src[0] >= fg.nodes.size()) continue;
      const UOpNode &sc = fg.nodes[sw.src[0]];
      if (sc.op != Op::Const || sc.arg.tag != ArgTag::Const) continue;
      std::optional<int64_t> kv;
      if (sc.arg.constVal.tag == ConstTag::Bits) kv = toSigned(sc.arg.constVal.width, rawBitsOf(sc.arg.constVal));
      else if (sc.arg.constVal.tag == ConstTag::Bool) kv = sc.arg.constVal.boolVal ? 1 : 0;
      if (!kv) continue;
      const RegionId chosen = switchArmFor(sw, *kv);
      if (chosen >= fg.regions.size() || chosen == ri || !fg.regions[chosen].params.empty()) continue;
      reparentRegion(fg, chosen, static_cast<RegionId>(ri));
      fg.regions[ri].stmts.insert(fg.regions[ri].stmts.end(), fg.regions[chosen].stmts.begin(), fg.regions[chosen].stmts.end());
      fg.regions[ri].term = fg.regions[chosen].term;
      killNode(fg, tid, static_cast<RegionId>(ri));
      fg.regions[chosen] = RegionNode{chosen, std::nullopt, RegionKind::SwitchArm, {}, {}, kNoUOp};
      any = progress = true;
    }
  }
  return any;
}

FnGraph buildSpecializedClone(const UIRModule &mod, const FnGraph &cal, uint32_t k, uint32_t sumId, uint32_t ctorId,
                              const std::vector<Ty> &fieldTys, uint32_t newFnIdx, std::string newName) {
  FnGraph g = cal; const std::string origName = cal.fnName; g.fnName = std::move(newName);
  const UOpId oldPk = g.regions[g.root].params[k];
  std::vector<FnParam> newFPs; std::vector<UOpId> newPs;
  for (const Ty &ft : fieldTys) {
    newFPs.push_back(FnParam{ft, OwnershipMode::Owned});
    newPs.push_back(addDenseNode(g, Op::Param, ft, g.root, {}, ArgPayload::makeParamSlot(0u, OwnershipMode::Owned)));
  }
  spliceReplace(g.params, k, newFPs); spliceReplace(g.regions[g.root].params, k, newPs);
  for (size_t pi = 0; pi < g.regions[g.root].params.size(); ++pi) g.nodes[g.regions[g.root].params[pi]].arg.a = static_cast<uint32_t>(pi);
  const UOpId synId = newPs.empty()
                          ? addDenseNode(g, Op::Const, Ty::sum(sumId), g.root, {}, ArgPayload::makeConst(ConstVal::atom(sumId, ctorId)))
                          : addDenseNode(g, Op::Con, Ty::sum(sumId), g.root, newPs, ArgPayload::makeCon(sumId, ctorId, 0u));
  if (!newPs.empty()) g.regions[g.root].stmts.insert(g.regions[g.root].stmts.begin(), synId);
  for (UOpNode &nd : g.nodes) {
    if (isCallNode(nd) && nd.arg.name == origName) { spliceReplace(nd.src, k, newPs); nd.arg = ArgPayload::makeCall(newFnIdx, g.fnName); }
    else for (UOpId &s : nd.src) if (s == oldPk) s = synId;
  }
  killNode(g, oldPk, g.root); foldLocalConFields(g, mod); foldConstSwitches(g); simplifyJoins(g); foldLocalConFields(g, mod); collapseBoolSwitches(g); dceAndCompactFn(g, nullptr, nullptr);
  return g;
}

bool isPureCafRetTy(const UIRModule &mod, const Ty &rootTy) {
  std::vector<Ty> wl{rootTy}; std::unordered_set<uint32_t> seen;
  while (!wl.empty()) {
    Ty t = std::move(wl.back()); wl.pop_back();
    if (t.tag == TyTag::TSum) {
      const SumDecl *sd = mod.findSum(t.meta);
      if (!sd || sd->hasInPlacePromise) return false;
      if (seen.insert(t.meta).second) for (const auto &c : sd->ctors) wl.insert(wl.end(), c.begin(), c.end());
    } else if (t.tag == TyTag::TProd || t.tag == TyTag::TMemo) wl.insert(wl.end(), t.elems.begin(), t.elems.end());
    else if (t.tag != TyTag::TBool && t.tag != TyTag::TInt && !isFloatTy(t) && t.tag != TyTag::TChar && t.tag != TyTag::TBig && t.tag != TyTag::TStr && t.tag != TyTag::TUnit) return false;
  }
  return true;
}

} // namespace

bool normalizeDenseIds(FnGraph &fg) {
  bool dense = fg.root < fg.regions.size();
  for (size_t i = 0; dense && i < fg.nodes.size(); ++i) dense = (fg.nodes[i].nodeId == i);
  for (size_t i = 0; dense && i < fg.regions.size(); ++i) dense = (fg.regions[i].rgnId == i);
  if (dense) return true;
  if (!fg.findRegion(fg.root)) return false;
  compactFnGraphPred(fg, [](UOpId) { return true; }, [](RegionId) { return true; });
  return true;
}

void inlineSingleUseTailCalls(UIRModule &mod) {
  if (mod.fns.size() < 2u) return;
  for (auto &fg : mod.fns) { normalizeDenseIds(fg); foldLocalConFields(fg, mod); simplifyJoins(fg); collapseBoolSwitches(fg); dceAndCompactFn(fg, nullptr, nullptr); }
  std::vector<uint8_t> dead(mod.fns.size(), 0u);
  std::unordered_map<std::string_view, size_t> fnByName;
  std::vector<uint32_t> callCount; std::vector<FnInlineInfo> info;
  auto rebuildIndex = [&]() {
    const size_t n = mod.fns.size();
    dead.resize(n, 0u); fnByName.clear(); fnByName.reserve(n); callCount.assign(n, 0u); info.assign(n, {});
    for (size_t i = 0; i < n; ++i) if (!dead[i]) { fnByName.emplace(mod.fns[i].fnName, i); info[i] = classifyFn(mod.fns[i]); }
    for (size_t i = 0; i < n; ++i) if (!dead[i]) {
      if (mod.fns[i].fnName == mod.entryName) callCount[i] += 2u;
      for (const auto &nd : mod.fns[i].nodes) if (isCallNode(nd)) if (auto it = fnByName.find(nd.arg.name); it != fnByName.end()) ++callCount[it->second];
    }
  };
  rebuildIndex();
  std::unordered_map<uint64_t, uint32_t> peelCounts;
  const std::unordered_map<UOpId, UOpId> kNoSubst;
  bool anyRemoved = false, anyAdded = false;
  auto retireCallee = [&](size_t idx, bool dropFn) {
    if (dropFn) { dead[idx] = 1u; callCount[idx] = 0u; mod.fns[idx].nodes.clear(); mod.fns[idx].regions.clear(); anyRemoved = true; }
    else if (callCount[idx] > 0u) --callCount[idx];
  };
  auto findTarget = [&](size_t callerIdx, UOpId siteId, Op expectOp, const Ty &expRet) -> std::optional<size_t> {
    const FnGraph &caller = mod.fns[callerIdx];
    if (siteId >= caller.nodes.size() || caller.nodes[siteId].op != expectOp || caller.nodes[siteId].arg.tag != ArgTag::Call) return std::nullopt;
    auto it = fnByName.find(caller.nodes[siteId].arg.name);
    if (it == fnByName.end() || it->second == callerIdx || dead[it->second]) return std::nullopt;
    const FnGraph &cal = mod.fns[it->second];
    return (!cal.regions.empty() && cal.retTy == expRet && cal.regions[cal.root].params.size() == caller.nodes[siteId].src.size()) ? std::optional(it->second) : std::nullopt;
  };
  auto tryPeel = [&](size_t callerIdx, size_t calleeIdx, RegionId curR, UOpId siteId, bool isCall, size_t si, bool &usedJoin) {
    usedJoin = false;
    FnGraph &caller = mod.fns[callerIdx]; const FnGraph &callee = mod.fns[calleeIdx];
    const uint64_t pKey = (static_cast<uint64_t>(callerIdx) << 32) | calleeIdx;
    const int32_t swIdx = info[calleeIdx].switchParamIdx;
    uint32_t sid = 0u, cid = 0u; std::vector<UOpId> flds;
    if (swIdx < 0 || peelCounts[pKey] >= 8u || static_cast<size_t>(swIdx) >= caller.nodes[siteId].src.size() ||
        !findKnownCon(caller, curR, caller.nodes[siteId].src[static_cast<size_t>(swIdx)], sid, cid, flds)) return false;
    const RegionId armR = switchArmFor(callee.nodes[callee.regions[callee.root].term], static_cast<int64_t>(cid));
    std::unordered_map<UOpId, UOpId> fSubst;
    if (!canPeelArm(callee, armR, static_cast<uint32_t>(swIdx), sid, cid, flds, isCall, fSubst)) return false;
    const std::vector<UOpId> args = caller.nodes[siteId].src;
    if (isCall && collectSubtreeRegions(callee, armR).size() > 1u) {
      spliceCallWithJoin(caller, callee, curR, si, args, fnByName, callCount, true, armR, &fSubst);
      usedJoin = true;
    } else spliceSubgraph(caller, callee, curR, armR, args, fSubst, isCall, si, fnByName, callCount, true);
    retireCallee(calleeIdx, false); ++peelCounts[pKey]; return true;
  };
  auto runInlinePeel = [&]() {
    const size_t nFns = mod.fns.size();
    for (bool progress = true; progress;) {
      progress = false;
      for (size_t callerIdx = 0; callerIdx < nFns; ++callerIdx) {
        if (dead[callerIdx]) continue;
        FnGraph &caller = mod.fns[callerIdx]; bool changed = false;
        for (size_t ri = 0; ri < caller.regions.size(); ++ri) {
          const auto curR = static_cast<RegionId>(ri);
          for (size_t si = 0; si < caller.regions[ri].stmts.size(); ++si) {
            const UOpId sid = caller.regions[ri].stmts[si];
            auto calOpt = sid < caller.nodes.size() ? findTarget(callerIdx, sid, Op::Call, caller.nodes[sid].ty) : std::nullopt;
            if (!calOpt) continue;
            const size_t ci = *calOpt; const auto &inf = info[ci];
            const bool s1 = (callCount[ci] == 1u && inf.isSingleUse1Rgn);
            const bool t1 = inf.isLeafTiny1Rgn && (mod.fns[ci].regions[mod.fns[ci].root].stmts.size() <= 16u || callCount[ci] <= 16u);
            const bool sSw = (callCount[ci] == 1u && inf.isSingleUseSwitch);
            const bool tSw = inf.isLeafTinySwitch && inf.hasExitVal && (inf.hasMemoForce || callCount[ci] <= 16u || mod.fns[ci].nodes.size() <= 32u);
            if (s1 || t1 || inf.isTinyDelay) {
              const std::vector<UOpId> args = caller.nodes[sid].src;
              spliceSubgraph(caller, mod.fns[ci], curR, mod.fns[ci].root, args, kNoSubst, true, si, fnByName, callCount, !s1);
              retireCallee(ci, s1); changed = progress = true; si = static_cast<size_t>(-1);
            } else if (sSw || tSw) {
              const std::vector<UOpId> args = caller.nodes[sid].src;
              spliceCallWithJoin(caller, mod.fns[ci], curR, si, args, fnByName, callCount, !sSw);
              retireCallee(ci, sSw); changed = progress = true; break;
            } else {
              bool usedJoin = false;
              if (tryPeel(callerIdx, ci, curR, sid, true, si, usedJoin)) {
                changed = progress = true;
                if (usedJoin) break; else si = static_cast<size_t>(-1);
              }
            }
          }
          const UOpId tid = caller.regions[ri].term;
          auto calOpt = findTarget(callerIdx, tid, Op::TailCall, caller.retTy);
          if (!calOpt) continue;
          const size_t ci = *calOpt; const bool singleUse = (callCount[ci] == 1u && !info[ci].hasSingleUseBlock);
          bool dummyJoin = false;
          if (singleUse || info[ci].isLeafTiny1Rgn || info[ci].isLeafTinySwitch || info[ci].isTinyLam1Rgn) {
            const std::vector<UOpId> args = caller.nodes[tid].src;
            spliceSubgraph(caller, mod.fns[ci], curR, mod.fns[ci].root, args, kNoSubst, false, 0u, fnByName, callCount, !singleUse);
            retireCallee(ci, singleUse); changed = progress = true; --ri;
          } else if (tryPeel(callerIdx, ci, curR, tid, false, 0u, dummyJoin)) { changed = progress = true; --ri; }
        }
        if (changed) {
          inlineNonEscapingMemos(caller); simplifyJoins(caller); foldLocalConFields(caller, mod);
          foldConstSwitches(caller); simplifyJoins(caller); collapseBoolSwitches(caller);
          dceAndCompactFn(caller, nullptr, nullptr); info[callerIdx] = classifyFn(caller);
        }
      }
    }
  };
  runInlinePeel();
  // Fuse chained Con-returning dispatches to fixpoint across original and newly fused functions.
  std::unordered_map<uint64_t, std::pair<size_t, std::string>> fusedCache;
  for (size_t scanFrom = 0; scanFrom < mod.fns.size();) {
    const size_t base = mod.fns.size(); std::vector<FnGraph> newFused;
    for (size_t callerIdx = scanFrom; callerIdx < base; ++callerIdx) {
      if (dead[callerIdx]) continue;
      FnGraph &caller = mod.fns[callerIdx]; const auto uses = countUses(caller);
      for (size_t ri = 0; ri < caller.regions.size(); ++ri) {
        auto &stmts = caller.regions[ri].stmts;
        for (size_t si = 0; si < stmts.size(); ++si) {
          const UOpId s1 = stmts[si];
          if (s1 >= uses.size() || uses[s1] != 1u || caller.nodes[s1].op != Op::Call || caller.nodes[s1].arg.tag != ArgTag::Call) continue;
          auto itA = fnByName.find(caller.nodes[s1].arg.name);
          if (itA == fnByName.end() || dead[itA->second] || !info[itA->second].isConDispatch) continue;
          const size_t calA = itA->second; UOpId s2 = kNoUOp;
          for (size_t sj = si + 1; sj < stmts.size(); ++sj)
            if (const UOpId u = stmts[sj]; u < caller.nodes.size() && caller.nodes[u].op == Op::Call && !caller.nodes[u].src.empty() && caller.nodes[u].src[0] == s1) { s2 = u; break; }
          if (s2 == kNoUOp) if (const UOpId tid = caller.regions[ri].term; tid < caller.nodes.size() && caller.nodes[tid].op == Op::TailCall && !caller.nodes[tid].src.empty() && caller.nodes[tid].src[0] == s1) s2 = tid;
          if (s2 == kNoUOp || caller.nodes[s2].arg.tag != ArgTag::Call) continue;
          auto itB = fnByName.find(caller.nodes[s2].arg.name);
          if (itB == fnByName.end() || dead[itB->second] || info[itB->second].switchParamIdx != 0) continue;
          const size_t calB = itB->second;
          if (mod.fns[calA].params.size() != caller.nodes[s1].src.size() || mod.fns[calB].params.size() != caller.nodes[s2].src.size()) continue;
          const uint64_t fKey = (static_cast<uint64_t>(calA) << 32) | calB;
          auto fc = fusedCache.find(fKey);
          if (fc == fusedCache.end()) {
            std::string fnm = "__idris_fused_" + std::to_string(calA) + "_" + std::to_string(calB);
            auto fgOpt = buildFusedDispatch(mod.fns[calA], mod.fns[calB], fnm);
            if (!fgOpt) continue;
            fc = fusedCache.emplace(fKey, std::pair{base + newFused.size(), std::move(fnm)}).first;
            newFused.push_back(std::move(*fgOpt));
          }
          std::vector<UOpId> newSrc = caller.nodes[s1].src;
          newSrc.insert(newSrc.end(), caller.nodes[s2].src.begin() + 1, caller.nodes[s2].src.end());
          caller.nodes[s2].src = std::move(newSrc); caller.nodes[s2].arg = ArgPayload::makeCall(static_cast<uint32_t>(fc->second.first), fc->second.second);
          stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(si)); killNode(caller, s1, static_cast<RegionId>(ri)); --si;
        }
      }
    }
    scanFrom = base;
    if (newFused.empty()) break;
    anyAdded = true; for (auto &nf : newFused) mod.fns.push_back(std::move(nf));
    rebuildIndex();
  }
  // Specialize invariant known-constructor (0-capture atom or 1..2-capture Con) parameters.
  struct SpecKey { size_t fnIdx; uint32_t paramIdx, sumId, ctorId; bool operator==(const SpecKey &) const = default; };
  struct SpecHash { size_t operator()(const SpecKey &k) const noexcept { return (k.fnIdx * 1315423911u) ^ (size_t{k.paramIdx} << 24) ^ (size_t{k.sumId} << 12) ^ k.ctorId; } };
  std::unordered_map<SpecKey, std::pair<size_t, std::string>, SpecHash> specCache;
  uint32_t totalSpecs = 0u;
  for (uint32_t round = 0; round < 8u && totalSpecs < 128u; ++round) {
    rebuildIndex(); const size_t base = mod.fns.size(); std::vector<FnGraph> newSpecs; bool anyRewritten = false;
    for (size_t callerIdx = 0; callerIdx < base; ++callerIdx) {
      if (dead[callerIdx]) continue;
      FnGraph &caller = mod.fns[callerIdx];
      for (size_t ri = 0; ri < caller.regions.size(); ++ri) {
        const auto curR = static_cast<RegionId>(ri);
        auto trySite = [&](UOpId siteId) {
          if (siteId >= caller.nodes.size() || !isCallNode(caller.nodes[siteId])) return;
          auto it = fnByName.find(caller.nodes[siteId].arg.name);
          if (it == fnByName.end() || it->second == callerIdx || dead[it->second]) return;
          const size_t calleeIdx = it->second; const FnGraph &cal = mod.fns[calleeIdx];
          if (cal.fnName == mod.entryName || cal.regions.empty() || cal.nodes.size() > 144u || cal.regions.size() > 16u ||
              info[calleeIdx].hasSingleUseBlock || cal.params.size() != caller.nodes[siteId].src.size() || cal.regions[cal.root].params.size() != cal.params.size()) return;
          for (uint32_t k = 0; k < cal.params.size(); ++k) {
            if ((static_cast<int32_t>(k) == info[calleeIdx].switchParamIdx) || cal.params[k].mode == OwnershipMode::Unique) continue;
            uint32_t sid = 0u, cid = 0u; std::vector<UOpId> flds;
            if (!findKnownCon(caller, curR, caller.nodes[siteId].src[k], sid, cid, flds) || cal.params[k].ty != Ty::sum(sid) || flds.size() > 4u || cal.params.size() + flds.size() - 1u > 12u) continue;
            const SumDecl *sd = mod.findSum(sid);
            if (!sd || cid >= sd->ctors.size() || sd->ctors[cid].size() != flds.size()) continue;
            const SpecKey key{calleeIdx, k, sid, cid}; auto sc = specCache.find(key);
            if (sc == specCache.end() || (sc->second.first < dead.size() && dead[sc->second.first])) {
              if (totalSpecs >= 96u) continue;
              const UOpId pk = cal.regions[cal.root].params[k];
              bool ok = true, useful = false, hasSelf = false; std::unordered_map<size_t, uint32_t> tgtCnt;
              for (const UOpNode &nd : cal.nodes) {
                if (nd.op == Op::FrameOp || nd.op == Op::Lambda || nd.op == Op::Apply) { ok = false; break; }
                if (isCallNode(nd) && nd.arg.name == cal.fnName) {
                  hasSelf = true;
                  if (nd.src.size() != cal.params.size() || nd.src[k] != pk || std::count(nd.src.begin(), nd.src.end(), pk) != 1) { ok = false; break; }
                  continue;
                }
                if (!containsId(nd.src, pk)) continue;
                if (nd.op == Op::Tag && nd.src.size() == 1u) { useful = true; continue; }
                if (nd.op == Op::Field && nd.arg.tag == ArgTag::Field && nd.src.size() == 1u && nd.arg.a == sid) {
                  if (nd.arg.b == cid && nd.arg.c < flds.size()) useful = true;
                  continue;
                }
                if (isCallNode(nd) && std::count(nd.src.begin(), nd.src.end(), pk) == 1) {
                  if (auto ti = fnByName.find(nd.arg.name); ti != fnByName.end() && !dead[ti->second]) {
                    if (info[ti->second].switchParamIdx >= 0) {
                      const uint32_t tsw = static_cast<uint32_t>(info[ti->second].switchParamIdx);
                      if (tsw < nd.src.size() && nd.src[tsw] == pk) {
                        if (flds.empty()) { useful = true; continue; }
                        const FnGraph &tcal = mod.fns[ti->second]; std::unordered_map<UOpId, UOpId> fs; std::vector<UOpId> dummy(flds.size(), 0u);
                        if (canPeelArm(tcal, switchArmFor(tcal.nodes[tcal.regions[tcal.root].term], static_cast<int64_t>(cid)), tsw, sid, cid, dummy, nd.op == Op::Call, fs, true) && ++tgtCnt[ti->second] <= 8u) { useful = true; continue; }
                      }
                    } else if (!hasSelf && mod.fns[ti->second].nodes.size() <= 144u && mod.fns[ti->second].regions.size() <= 16u && !info[ti->second].hasSingleUseBlock) {
                      useful = true; continue;
                    }
                  }
                }
                if (!flds.empty()) { ok = false; break; }
              }
              if (!ok || !useful || (!hasSelf && cal.nodes.size() > 128u)) continue;
              const size_t specIdx = base + newSpecs.size(); std::string specName = cal.fnName + "__sp" + std::to_string(totalSpecs++);
              newSpecs.push_back(buildSpecializedClone(mod, cal, k, sid, cid, sd->ctors[cid], static_cast<uint32_t>(specIdx), specName));
              sc = specCache.insert_or_assign(key, std::pair{specIdx, std::move(specName)}).first;
            }
            spliceReplace(caller.nodes[siteId].src, k, flds);
            caller.nodes[siteId].arg = ArgPayload::makeCall(static_cast<uint32_t>(sc->second.first), sc->second.second);
            anyRewritten = true; return;
          }
        };
        for (UOpId sid : caller.regions[ri].stmts) trySite(sid);
        trySite(caller.regions[ri].term);
      }
    }
    if (!anyRewritten && newSpecs.empty()) break;
    if (anyRewritten) for (size_t i = 0; i < base; ++i) if (!dead[i]) dceAndCompactFn(mod.fns[i], nullptr, nullptr);
    if (!newSpecs.empty()) { anyAdded = true; for (auto &ns : newSpecs) mod.fns.push_back(std::move(ns)); }
    rebuildIndex(); runInlinePeel();
  }
  if (!anyRemoved && !anyAdded) return;
  std::vector<FnGraph> liveFns; liveFns.reserve(mod.fns.size());
  for (size_t i = 0; i < mod.fns.size(); ++i) if (!dead[i]) liveFns.push_back(std::move(mod.fns[i]));
  mod.fns = std::move(liveFns);
  const auto newIdx = buildFnNameMap<uint32_t>(mod);
  for (auto &fg : mod.fns) for (auto &nd : fg.nodes) if (isCallNode(nd)) if (auto it = newIdx.find(nd.arg.name); it != newIdx.end()) nd.arg.a = it->second;
}

void inlineNonEscapingMemos(FnGraph &fg) {
  if (fg.regions.empty() || !normalizeDenseIds(fg)) return;
  for (bool changed = true; changed;) {
    changed = false;
    std::vector<uint8_t> rgnReach; const auto rq = collectReachableRegions(fg, rgnReach);
    std::vector<uint32_t> uses(fg.nodes.size(), 0u); std::vector<UOpId> lastUser(fg.nodes.size(), kNoUOp);
    for (const UOpNode &nd : fg.nodes) if (nd.home < rgnReach.size() && rgnReach[nd.home])
      for (UOpId s : nd.src) if (s < uses.size()) { ++uses[s]; lastUser[s] = nd.nodeId; }
    for (RegionId mR : rq) {
      for (size_t si = 0; si < fg.regions[mR].stmts.size(); ++si) {
        const UOpId mId = fg.regions[mR].stmts[si];
        if (mId >= fg.nodes.size() || uses[mId] != 1u) continue;
        const UOpNode &m = fg.nodes[mId];
        if (m.op != Op::MemoDelay || m.arg.tag != ArgTag::MemoDelay || m.arg.flag) continue;
        const UOpId fId = lastUser[mId];
        if (fId >= fg.nodes.size() || fg.nodes[fId].op != Op::MemoForce || fg.nodes[fId].src.size() != 1u || fg.nodes[fId].src[0] != mId) continue;
        const RegionId memoR = m.arg.b, fR = fg.nodes[fId].home;
        if (memoR >= fg.regions.size() || fR >= fg.regions.size() || memoR == fR || memoR == mR || fg.regions[memoR].params.size() != m.src.size()) continue;
        const auto &fStmts = fg.regions[fR].stmts;
        const auto fiOpt = findStmtIndex(fg.regions[fR], fId);
        if (!fiOpt || (fR == mR && *fiOpt <= si)) continue;
        const size_t fi = *fiOpt;
        // Never sink a MemoDelay past intervening uses of a managed capture in the same region:
        // that would hide shared suspension captures from Memory.cpp's uniqueness checker.
        if (fR == mR && fi > si + 1u) {
          bool sharedCap = false;
          for (UOpId cap : m.src)
            if (cap < fg.nodes.size() && isManagedTy(fg.nodes[cap].ty))
              for (size_t k = si + 1u; k < fi && !sharedCap; ++k) if (containsId(fg.nodes[fStmts[k]].src, cap)) sharedCap = true;
          if (sharedCap) continue;
        }
        RegionId cur = fR;
        for (size_t s = 0; cur != mR && s <= fg.regions.size() && cur < fg.regions.size() && fg.regions[cur].parent &&
                           (fg.regions[cur].kind == RegionKind::SwitchArm || fg.regions[cur].kind == RegionKind::Join); ++s) cur = *fg.regions[cur].parent;
        if (cur != mR) continue;
        const auto subRgns = collectSubtreeRegions(fg, memoR);
        std::vector<uint8_t> inSub(fg.regions.size(), 0u); for (RegionId r : subRgns) inSub[r] = 1u;
        if (std::any_of(fg.nodes.begin(), fg.nodes.end(), [&](const UOpNode &nd) { return nd.home < inSub.size() && inSub[nd.home] && nd.op == Op::TailCall; })) continue;
        const UOpId fTerm = fg.regions[fR].term, mTerm = fg.regions[memoR].term;
        const bool termTakesF = (fi + 1u == fStmts.size()) && fTerm < fg.nodes.size() && fg.nodes[fTerm].src.size() == 1u && fg.nodes[fTerm].src[0] == fId && uses[fId] == 1u;
        const bool isTailForce = termTakesF && fg.nodes[fTerm].op == Op::Return, isJumpForce = termTakesF && fg.nodes[fTerm].op == Op::Jump;
        const bool isSingleRgnMemo = (subRgns.size() == 1u) && mTerm < fg.nodes.size() && fg.nodes[mTerm].op == Op::Return && fg.nodes[mTerm].src.size() == 1u;
        if (!isTailForce && !isJumpForce && !isSingleRgnMemo) continue;
        std::vector<uint8_t> inRetScope(fg.regions.size(), 0u);
        if (isJumpForce && !isSingleRgnMemo) for (RegionId r : collectSubtreeRegions(fg, memoR, true)) inRetScope[r] = 1u;
        std::unordered_map<UOpId, UOpId> pSub; const std::vector<UOpId> caps = m.src;
        for (size_t k = 0; k < caps.size(); ++k) pSub.emplace(fg.regions[memoR].params[k], caps[k]);
        const RegionId jumpTgt = isJumpForce ? fg.nodes[fTerm].arg.b : kNoRegion;
        for (UOpNode &nd : fg.nodes) if (nd.home < inSub.size() && inSub[nd.home]) {
          for (UOpId &s : nd.src) if (auto it = pSub.find(s); it != pSub.end()) s = it->second;
          if (isJumpForce && !isSingleRgnMemo && nd.home < inRetScope.size() && inRetScope[nd.home] && nd.op == Op::Return && nd.src.size() == 1u) {
            nd.op = Op::Jump; nd.ty = Ty::unit(); nd.flags = 0u; nd.arg = ArgPayload::makeJump(jumpTgt);
          }
          if (nd.home == memoR && !pSub.contains(nd.nodeId)) nd.home = fR;
        }
        for (RegionNode &rn : fg.regions) if (rn.parent == memoR) rn.parent = fR;
        const std::vector<UOpId> mStmts = fg.regions[memoR].stmts;
        spliceReplace(fg.regions[fR].stmts, fi, mStmts);
        if (isTailForce || (isJumpForce && !isSingleRgnMemo)) { fg.regions[fR].term = mTerm; killNode(fg, fTerm, fR); }
        else { replaceAllUses(fg, fId, fg.nodes[mTerm].src[0]); killNode(fg, mTerm, memoR); }
        killNode(fg, fId, fR);
        for (UOpId p : fg.regions[memoR].params) killNode(fg, p, memoR);
        fg.regions[memoR] = RegionNode{memoR, std::nullopt, fg.regions[memoR].kind, {}, {}, kNoUOp};
        fg.regions[mR].stmts.erase(fg.regions[mR].stmts.begin() + static_cast<std::ptrdiff_t>(si));
        killNode(fg, mId, mR); changed = true; break;
      }
      if (changed) break;
    }
  }
}

void memoizePureCafs(UIRModule &mod, const ModuleProps &props) {
  const size_t nFns = mod.fns.size();
  if (nFns == 0u || props.fns.size() != nFns) return;
  const auto fnByName = buildFnNameMap<uint32_t>(mod);
  std::vector<Ty> uniqueParamTys;
  for (const FnGraph &fg : mod.fns) {
    for (const FnParam &p : fg.params) if (p.mode == OwnershipMode::Unique) uniqueParamTys.push_back(p.ty);
    for (const UOpNode &nd : fg.nodes)
      if (nd.op == Op::Wait || (nd.op == Op::ExtCall && nd.arg.tag == ArgTag::ExtSym && resolveExtSym(nd.arg) && resolveExtSym(nd.arg)->isFork)) return;
  }
  std::vector<std::vector<uint32_t>> adj(nFns);
  std::vector<uint32_t> callSites(nFns, 0u);
  std::vector<uint8_t> inLoopCall(nFns, 0u), inCycle(nFns, 0u), mayMulti(nFns, 0u);
  for (size_t u = 0; u < nFns; ++u) {
    const FnGraph &fg = mod.fns[u]; std::vector<uint8_t> inLoopRgn(fg.regions.size(), 0u);
    for (size_t r = 0; r < fg.regions.size(); ++r)
      inLoopRgn[r] = anyRegionAnc(fg, static_cast<RegionId>(r), false, [](const RegionNode &rn) {
        return rn.kind == RegionKind::Loop || rn.kind == RegionKind::RangeBody || rn.kind == RegionKind::ReduceBody || rn.kind == RegionKind::ArrayBody;
      }) ? 1u : 0u;
    for (const UOpNode &nd : fg.nodes)
      if (isCallNode(nd)) if (auto it = fnByName.find(nd.arg.name); it != fnByName.end()) {
        adj[u].push_back(it->second); ++callSites[it->second];
        if (nd.home < inLoopRgn.size() && inLoopRgn[nd.home]) inLoopCall[it->second] = 1u;
      }
  }
  for (const auto &scc : computeTarjanSccs(adj))
    if (scc.size() > 1u || (scc.size() == 1u && containsId(adj[scc[0]], scc[0]))) for (uint32_t u : scc) inCycle[u] = 1u;
  std::vector<uint32_t> mq;
  for (uint32_t u = 0; u < nFns; ++u) if (inCycle[u] || callSites[u] >= 2u || inLoopCall[u]) { mayMulti[u] = 1u; mq.push_back(u); }
  for (size_t qi = 0; qi < mq.size(); ++qi) for (uint32_t v : adj[mq[qi]]) if (!mayMulti[v]) { mayMulti[v] = 1u; mq.push_back(v); }
  for (size_t fi = 0; fi < nFns; ++fi) {
    FnGraph &fg = mod.fns[fi];
    if (!fg.params.empty() || fg.fnName == mod.entryName || fg.retTy.tag == TyTag::TUnit || fg.regions.empty() || fg.root >= fg.regions.size()) continue;
    if (inCycle[fi] || !mayMulti[fi] || (props.fns[fi].fnEffects & (EFF_IO | EFF_EXIT | EFF_WAIT)) != 0u) continue;
    if (props.tyHasEffectfulDrop(mod, fg.retTy) || !isPureCafRetTy(mod, fg.retTy) || std::find(uniqueParamTys.begin(), uniqueParamTys.end(), fg.retTy) != uniqueParamTys.end()) continue;
    const auto &rSt = fg.regions[fg.root].stmts;
    if (rSt.size() == 2u && rSt[0] < fg.nodes.size() && rSt[1] < fg.nodes.size() && fg.nodes[rSt[0]].op == Op::MemoDelay && fg.nodes[rSt[0]].arg.flag && fg.nodes[rSt[1]].op == Op::MemoForce) continue;
    bool ok = true, doesWork = false;
    for (const UOpNode &nd : fg.nodes) {
      if ((nd.flags & NF_GPU_KERNEL) != 0u || (isBlockOp(nd.op) && nd.op != Op::MemoDelay && nd.op != Op::Loop) ||
          nd.op == Op::Load || nd.op == Op::Store || nd.op == Op::Exchange || nd.op == Op::Swap || nd.op == Op::Barrier) { ok = false; break; }
      if (nd.op == Op::Call || nd.op == Op::TailCall || nd.op == Op::Loop || nd.op == Op::StrConcat || nd.op == Op::ExtCall) doesWork = true;
    }
    if (!ok || !doesWork || !normalizeDenseIds(fg)) continue;
    const RegionId oldRoot = fg.root;
    for (RegionId r : collectSubtreeRegions(fg, oldRoot, true))
      if (const UOpId tid = fg.regions[r].term; tid < fg.nodes.size() && fg.nodes[tid].op == Op::TailCall && fg.nodes[tid].arg.tag == ArgTag::Call)
        demoteTailCall(fg, tid, r, fg.retTy, Op::Return, ArgPayload::none());
    const auto newRoot = static_cast<RegionId>(fg.regions.size());
    fg.regions[oldRoot].kind = RegionKind::Memo; fg.regions[oldRoot].parent = newRoot;
    const UOpId mId = addDenseNode(fg, Op::MemoDelay, Ty::memo(fg.retTy), newRoot, {}, ArgPayload::makeMemoDelay(true, oldRoot));
    const UOpId fId = addDenseNode(fg, Op::MemoForce, fg.retTy, newRoot, {mId}, ArgPayload::makeMemoForce(MemoMode::Shared));
    const UOpId rId = addDenseNode(fg, Op::Return, Ty::unit(), newRoot, {fId}, ArgPayload::none());
    fg.regions.push_back(RegionNode{newRoot, std::nullopt, RegionKind::FnBody, {}, {mId, fId}, rId});
    fg.root = newRoot;
  }
}

} // namespace idr::rw
