// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Dense graph normalization, single-use tail-call inlining, tiny leaf wrapper
// inlining, and known-constructor 1-step peeling before per-function rewriting.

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

struct FnInlineInfo { bool hasSingleUseBlock = false, isLeafTiny1Rgn = false, isLeafTinySwitch = false, isParam0TagSwitch = false; };

FnInlineInfo classifyFn(const FnGraph &fg) {
  FnInlineInfo info;
  if (fg.regions.empty() || fg.root >= fg.regions.size()) return info;
  bool leafOk = true;
  for (const UOpNode &nd : fg.nodes) {
    if (nd.op == Op::Dup || nd.op == Op::Drop || nd.op == Op::Reset || nd.op == Op::Reuse || isNoClauseCrash(nd)) info.hasSingleUseBlock = true;
    if (isBlockOp(nd.op) || nd.op == Op::Call || nd.op == Op::TailCall || nd.op == Op::Guard ||
        (nd.op == Op::Crash && static_cast<CrashCause>(nd.arg.sub2) != CrashCause::PremiseFalse)) leafOk = false;
  }
  const RegionNode &root = fg.regions[fg.root];
  info.isLeafTiny1Rgn = leafOk && fg.regions.size() == 1u && fg.nodes.size() <= 40u && root.term < fg.nodes.size() &&
                        fg.nodes[root.term].op == Op::Return && fg.nodes[root.term].src.size() == 1u;
  if (leafOk && fg.regions.size() >= 2u && fg.regions.size() <= 4u && fg.nodes.size() <= 32u) {
    info.isLeafTinySwitch = true;
    for (size_t i = 0; i < fg.regions.size(); ++i) if (i != fg.root && !fg.regions[i].params.empty()) info.isLeafTinySwitch = false;
  }
  if (!root.params.empty() && root.term < fg.nodes.size() && fg.nodes[root.term].op == Op::Switch &&
      fg.nodes[root.term].arg.tag == ArgTag::Switch && fg.nodes[root.term].src.size() == 1u) {
    const UOpId sc = fg.nodes[root.term].src[0];
    const bool pureSt = std::all_of(root.stmts.begin(), root.stmts.end(), [&](UOpId s) { return s < fg.nodes.size() && opRole(fg.nodes[s].op) == OpRole::RolePure; });
    info.isParam0TagSwitch = pureSt && sc < fg.nodes.size() && fg.nodes[sc].op == Op::Tag && fg.nodes[sc].src.size() == 1u && fg.nodes[sc].src[0] == root.params[0];
  }
  return info;
}

bool findKnownCon(const FnGraph &caller, RegionId curR, UOpId val, uint32_t &sid, uint32_t &cid, std::vector<UOpId> &fields) {
  if (val >= caller.nodes.size()) return false;
  const UOpNode &nd = caller.nodes[val];
  bool dom = false;
  for (RegionId c = curR, s = 0; s <= caller.regions.size() && c < caller.regions.size(); ++s) {
    if (c == nd.home) { dom = true; break; }
    if (!caller.regions[c].parent) break;
    c = *caller.regions[c].parent;
  }
  if (!dom) return false;
  if (nd.op == Op::Con && nd.arg.tag == ArgTag::Con && nd.arg.mask == 0u) { sid = nd.arg.a; cid = nd.arg.b; fields = nd.src; return true; }
  if (nd.op == Op::Const && nd.arg.tag == ArgTag::Const && nd.arg.constVal.tag == ConstTag::Atom) { sid = nd.arg.constVal.sumId; cid = nd.arg.constVal.ctorId; fields.clear(); return true; }
  return false;
}

bool canPeelArm(const FnGraph &callee, RegionId armR, uint32_t sid, uint32_t cid,
                const std::vector<UOpId> &fields, bool isCall, std::unordered_map<UOpId, UOpId> &fieldSubst) {
  fieldSubst.clear();
  if (armR >= callee.regions.size()) return false;
  const auto subRgns = collectSubtreeRegions(callee, armR);
  if (isCall ? (subRgns.size() != 1u) : (subRgns.size() > 4u)) return false;
  std::vector<uint8_t> inSub(callee.regions.size(), 0u), isRootP(callee.nodes.size(), 0u);
  for (RegionId r : subRgns) inSub[r] = 1u;
  const RegionNode &cRoot = callee.regions[callee.root];
  for (UOpId p : cRoot.params) if (p < isRootP.size()) isRootP[p] = 1u;
  if (isCall) {
    const UOpId tid = callee.regions[armR].term;
    if (tid >= callee.nodes.size()) return false;
    const auto &tn = callee.nodes[tid];
    if (!((tn.op == Op::Return && tn.src.size() == 1u) || (tn.op == Op::TailCall && tn.arg.tag == ArgTag::Call))) return false;
  }
  uint32_t nodeCnt = 0u;
  for (const UOpNode &nd : callee.nodes) {
    if (nd.home >= inSub.size() || !inSub[nd.home]) continue;
    if (++nodeCnt > (isCall ? 16u : 24u) || isBlockOp(nd.op) || isNoClauseCrash(nd)) return false;
    if (nd.op == Op::Field && nd.arg.tag == ArgTag::Field && nd.src.size() == 1u &&
        nd.src[0] == cRoot.params[0] && nd.arg.a == sid && nd.arg.b == cid && nd.arg.c < fields.size()) {
      fieldSubst.emplace(nd.nodeId, fields[nd.arg.c]); continue;
    }
    for (UOpId s : nd.src)
      if (s >= callee.nodes.size() || (!inSub[callee.nodes[s].home] && !isRootP[s] && !(callee.nodes[s].home == callee.root && callee.nodes[s].op == Op::Const))) return false;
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
    const UOpId newId = static_cast<UOpId>(caller.nodes.size()); nMap[cn] = newId;
    UOpNode cp = callee.nodes[cn]; cp.nodeId = newId; cp.home = cloneC[cn] ? curR : mapR(cp.home); mapArgRegions(cp.arg, mapR);
    if (isCall && cn == entryTermId && cp.op == Op::TailCall) { cp.op = Op::Call; cp.ty = callTy; cp.flags &= static_cast<uint16_t>(~NF_MUST_TAIL); }
    caller.nodes.push_back(std::move(cp));
  }
  auto mapN = [&](UOpId u) { return (u < nMap.size() && nMap[u] != kNoUOp) ? nMap[u] : u; };
  for (size_t ni = nodeBase; ni < caller.nodes.size(); ++ni) {
    for (UOpId &s : caller.nodes[ni].src) s = mapN(s);
    if (countCloned && (caller.nodes[ni].op == Op::Call || caller.nodes[ni].op == Op::TailCall) && caller.nodes[ni].arg.tag == ArgTag::Call)
      if (auto it = fnByName.find(caller.nodes[ni].arg.name); it != fnByName.end()) ++callCount[it->second];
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
    st.erase(st.begin() + static_cast<std::ptrdiff_t>(stmtPos));
    st.insert(st.begin() + static_cast<std::ptrdiff_t>(stmtPos), est.begin(), est.end());
    for (UOpNode &nd : caller.nodes) for (UOpId &s : nd.src) if (s == callId) s = mappedRet;
    killNode(caller, callId, curR);
  }
}

} // namespace

void collectChildRegions(const UOpNode &nd, std::vector<RegionId> &out) {
  switch (nd.arg.tag) {
  case ArgTag::Region: case ArgTag::Lambda: case ArgTag::MemoDelay: case ArgTag::ArrayBuild:
  case ArgTag::Range: case ArgTag::Reduce: case ArgTag::ArrayUpdate: out.push_back(nd.arg.b); break;
  case ArgTag::Switch: for (const auto &a : nd.arg.switchArms) out.push_back(a.target); out.push_back(nd.arg.b); break;
  case ArgTag::Wait: out.push_back(nd.arg.b); out.push_back(nd.arg.c); break;
  default: break;
  }
}

std::vector<RegionId> collectSubtreeRegions(const FnGraph &fg, RegionId entryR) {
  std::vector<RegionId> out{entryR}; std::vector<uint8_t> seen(fg.regions.size(), 0u); seen[entryR] = 1u;
  for (size_t qi = 0; qi < out.size(); ++qi)
    for (size_t r = 0; r < fg.regions.size(); ++r)
      if (!seen[r] && fg.regions[r].parent && *fg.regions[r].parent == out[qi]) { seen[r] = 1u; out.push_back(static_cast<RegionId>(r)); }
  return out;
}

bool normalizeDenseIds(FnGraph &fg) {
  bool dense = fg.root < fg.regions.size();
  for (size_t i = 0; dense && i < fg.nodes.size(); ++i) dense = (fg.nodes[i].nodeId == i);
  for (size_t i = 0; dense && i < fg.regions.size(); ++i) dense = (fg.regions[i].rgnId == i);
  if (dense) return true;
  std::unordered_map<UOpId, UOpId> nMap; std::unordered_map<RegionId, RegionId> rMap;
  for (size_t i = 0; i < fg.nodes.size(); ++i) { nMap[fg.nodes[i].nodeId] = static_cast<UOpId>(i); fg.nodes[i].nodeId = static_cast<UOpId>(i); }
  for (size_t i = 0; i < fg.regions.size(); ++i) { rMap[fg.regions[i].rgnId] = static_cast<RegionId>(i); fg.regions[i].rgnId = static_cast<RegionId>(i); }
  if (!rMap.contains(fg.root)) return false;
  auto mapN = [&](UOpId u) { auto it = nMap.find(u); return it != nMap.end() ? it->second : u; };
  auto mapR = [&](RegionId r) { auto it = rMap.find(r); return it != rMap.end() ? it->second : r; };
  fg.root = mapR(fg.root);
  for (auto &nd : fg.nodes) { nd.home = mapR(nd.home); for (UOpId &s : nd.src) s = mapN(s); mapArgRegions(nd.arg, mapR); }
  for (auto &rn : fg.regions) {
    if (rn.parent) rn.parent = mapR(*rn.parent);
    for (UOpId &p : rn.params) p = mapN(p); for (UOpId &s : rn.stmts) s = mapN(s); rn.term = mapN(rn.term);
  }
  return true;
}

void inlineSingleUseTailCalls(UIRModule &mod) {
  const size_t nFns = mod.fns.size();
  if (nFns < 2) return;
  std::unordered_map<std::string_view, size_t> fnByName; fnByName.reserve(nFns);
  std::vector<uint32_t> callCount(nFns, 0); std::vector<FnInlineInfo> info(nFns);
  for (size_t i = 0; i < nFns; ++i) { normalizeDenseIds(mod.fns[i]); fnByName.emplace(mod.fns[i].fnName, i); info[i] = classifyFn(mod.fns[i]); }
  for (size_t fi = 0; fi < nFns; ++fi) {
    if (mod.fns[fi].fnName == mod.entryName) callCount[fi] += 2u;
    for (const auto &nd : mod.fns[fi].nodes)
      if ((nd.op == Op::Call || nd.op == Op::TailCall) && nd.arg.tag == ArgTag::Call)
        if (auto it = fnByName.find(nd.arg.name); it != fnByName.end()) ++callCount[it->second];
  }
  std::vector<uint8_t> dead(nFns, 0); std::unordered_map<uint64_t, uint32_t> peelCounts;
  const std::unordered_map<UOpId, UOpId> kNoSubst; bool anyRemoved = false;
  auto findTarget = [&](size_t callerIdx, UOpId siteId, Op expectOp, const Ty &expRet) -> std::optional<size_t> {
    const FnGraph &caller = mod.fns[callerIdx];
    if (siteId >= caller.nodes.size() || caller.nodes[siteId].op != expectOp || caller.nodes[siteId].arg.tag != ArgTag::Call) return std::nullopt;
    auto it = fnByName.find(caller.nodes[siteId].arg.name);
    if (it == fnByName.end() || it->second == callerIdx || dead[it->second]) return std::nullopt;
    const FnGraph &cal = mod.fns[it->second];
    return (!cal.regions.empty() && cal.retTy == expRet && cal.regions[cal.root].params.size() == caller.nodes[siteId].src.size()) ? std::optional(it->second) : std::nullopt;
  };
  auto tryPeel = [&](size_t callerIdx, size_t calleeIdx, RegionId curR, UOpId siteId, bool isCall, size_t si) {
    FnGraph &caller = mod.fns[callerIdx]; const FnGraph &callee = mod.fns[calleeIdx];
    const uint64_t pKey = (static_cast<uint64_t>(callerIdx) << 32) | calleeIdx;
    uint32_t sid = 0, cid = 0; std::vector<UOpId> flds;
    if (!info[calleeIdx].isParam0TagSwitch || peelCounts[pKey] >= 8u || caller.nodes[siteId].src.empty() || !findKnownCon(caller, curR, caller.nodes[siteId].src[0], sid, cid, flds)) return false;
    const UOpNode &sw = callee.nodes[callee.regions[callee.root].term]; RegionId armR = sw.arg.b;
    for (const SwitchArm &a : sw.arg.switchArms) if (a.key.fitsInt64() && a.key.toInt64() == static_cast<int64_t>(cid)) { armR = a.target; break; }
    std::unordered_map<UOpId, UOpId> fSubst;
    if (!canPeelArm(callee, armR, sid, cid, flds, isCall, fSubst)) return false;
    const std::vector<UOpId> args = caller.nodes[siteId].src;
    spliceSubgraph(caller, callee, curR, armR, args, fSubst, isCall, si, fnByName, callCount, true);
    if (callCount[calleeIdx] > 0u) --callCount[calleeIdx];
    ++peelCounts[pKey]; return true;
  };
  for (bool progress = true; progress;) {
    progress = false;
    for (size_t callerIdx = 0; callerIdx < nFns; ++callerIdx) {
      if (dead[callerIdx]) continue;
      FnGraph &caller = mod.fns[callerIdx]; bool changed = false;
      for (size_t ri = 0; ri < caller.regions.size(); ++ri) {
        const RegionId curR = static_cast<RegionId>(ri);
        for (size_t si = 0; si < caller.regions[ri].stmts.size(); ++si) {
          const UOpId sid = caller.regions[ri].stmts[si];
          auto calOpt = sid < caller.nodes.size() ? findTarget(callerIdx, sid, Op::Call, caller.nodes[sid].ty) : std::nullopt;
          if (!calOpt) continue;
          const size_t calleeIdx = *calOpt;
          if (info[calleeIdx].isLeafTiny1Rgn) {
            const std::vector<UOpId> args = caller.nodes[sid].src;
            spliceSubgraph(caller, mod.fns[calleeIdx], curR, mod.fns[calleeIdx].root, args, kNoSubst, true, si, fnByName, callCount, false);
            if (callCount[calleeIdx] > 0u) --callCount[calleeIdx];
            changed = progress = true; si = static_cast<size_t>(-1);
          } else if (tryPeel(callerIdx, calleeIdx, curR, sid, true, si)) { changed = progress = true; si = static_cast<size_t>(-1); }
        }
        const UOpId tid = caller.regions[ri].term;
        auto calOpt = findTarget(callerIdx, tid, Op::TailCall, caller.retTy);
        if (!calOpt) continue;
        const size_t calleeIdx = *calOpt;
        const bool singleUse = (callCount[calleeIdx] == 1u && !info[calleeIdx].hasSingleUseBlock);
        if (singleUse || info[calleeIdx].isLeafTiny1Rgn || info[calleeIdx].isLeafTinySwitch) {
          const std::vector<UOpId> args = caller.nodes[tid].src;
          spliceSubgraph(caller, mod.fns[calleeIdx], curR, mod.fns[calleeIdx].root, args, kNoSubst, false, 0u, fnByName, callCount, false);
          if (singleUse) { dead[calleeIdx] = 1; callCount[calleeIdx] = 0; mod.fns[calleeIdx].nodes.clear(); mod.fns[calleeIdx].regions.clear(); anyRemoved = true; }
          else if (callCount[calleeIdx] > 0u) --callCount[calleeIdx];
          changed = progress = true; --ri;
        } else if (tryPeel(callerIdx, calleeIdx, curR, tid, false, 0u)) { changed = progress = true; --ri; }
      }
      if (changed) info[callerIdx] = classifyFn(caller);
    }
  }
  if (!anyRemoved) return;
  std::vector<FnGraph> liveFns; liveFns.reserve(nFns);
  for (size_t i = 0; i < nFns; ++i) if (!dead[i]) liveFns.push_back(std::move(mod.fns[i]));
  mod.fns = std::move(liveFns);
  std::unordered_map<std::string_view, uint32_t> newIdx; newIdx.reserve(mod.fns.size());
  for (size_t i = 0; i < mod.fns.size(); ++i) newIdx.emplace(mod.fns[i].fnName, static_cast<uint32_t>(i));
  for (auto &fg : mod.fns) for (auto &nd : fg.nodes)
    if ((nd.op == Op::Call || nd.op == Op::TailCall) && nd.arg.tag == ArgTag::Call)
      if (auto it = newIdx.find(nd.arg.name); it != newIdx.end()) nd.arg.a = it->second;
}

void inlineNonEscapingMemos(FnGraph &fg) {
  if (fg.regions.empty() || !normalizeDenseIds(fg)) return;
  for (bool changed = true; changed;) {
    changed = false;
    std::vector<uint8_t> rgnReach(fg.regions.size(), 0u);
    std::vector<RegionId> rq{fg.root}, cbuf; rgnReach[fg.root] = 1u;
    for (size_t qi = 0; qi < rq.size(); ++qi) {
      const auto &rn = fg.regions[rq[qi]]; cbuf.clear();
      for (UOpId s : rn.stmts) if (s < fg.nodes.size()) collectChildRegions(fg.nodes[s], cbuf);
      if (rn.term < fg.nodes.size()) collectChildRegions(fg.nodes[rn.term], cbuf);
      for (RegionId cr : cbuf) if (cr < rgnReach.size() && !rgnReach[cr]) { rgnReach[cr] = 1u; rq.push_back(cr); }
    }
    std::vector<uint32_t> uses(fg.nodes.size(), 0u);
    std::vector<UOpId> lastUser(fg.nodes.size(), kNoUOp);
    for (const UOpNode &nd : fg.nodes) {
      if (nd.home >= rgnReach.size() || !rgnReach[nd.home]) continue;
      for (UOpId s : nd.src) if (s < uses.size()) { ++uses[s]; lastUser[s] = nd.nodeId; }
    }
    for (RegionId mR : rq) {
      for (size_t si = 0; si < fg.regions[mR].stmts.size(); ++si) {
        const UOpId mId = fg.regions[mR].stmts[si];
        if (mId >= fg.nodes.size()) continue;
        const UOpNode &m = fg.nodes[mId];
        if (m.op != Op::MemoDelay || m.arg.tag != ArgTag::MemoDelay || m.arg.flag) continue;
        if (uses[mId] != 1u) continue;
        const UOpId fId = lastUser[mId];
        if (fId >= fg.nodes.size() || fg.nodes[fId].op != Op::MemoForce ||
            fg.nodes[fId].src.size() != 1u || fg.nodes[fId].src[0] != mId) continue;
        const RegionId memoR = m.arg.b, fR = fg.nodes[fId].home;
        if (memoR >= fg.regions.size() || fR >= fg.regions.size() || memoR == fR || memoR == mR) continue;
        if (fg.regions[memoR].params.size() != m.src.size()) continue;
        const auto &fStmts = fg.regions[fR].stmts;
        auto fIt = std::find(fStmts.begin(), fStmts.end(), fId);
        if (fIt == fStmts.end()) continue;
        const size_t fi = static_cast<size_t>(fIt - fStmts.begin());
        if (fR == mR && fi <= si) continue;
        // Verify fR is reachable from mR via at-most-once control regions only.
        bool onceDom = (fR == mR);
        if (!onceDom) {
          RegionId cur = fR;
          for (size_t s = 0; s <= fg.regions.size() && cur < fg.regions.size(); ++s) {
            if (cur == mR) { onceDom = true; break; }
            const RegionKind k = fg.regions[cur].kind;
            if ((k != RegionKind::SwitchArm && k != RegionKind::Join) || !fg.regions[cur].parent) break;
            cur = *fg.regions[cur].parent;
          }
        }
        if (!onceDom) continue;
        const auto subRgns = collectSubtreeRegions(fg, memoR);
        std::vector<uint8_t> inSub(fg.regions.size(), 0u);
        for (RegionId r : subRgns) inSub[r] = 1u;
        bool hasTailCall = false;
        for (const UOpNode &nd : fg.nodes)
          if (nd.home < inSub.size() && inSub[nd.home] && nd.op == Op::TailCall) { hasTailCall = true; break; }
        if (hasTailCall) continue;
        const UOpId fTerm = fg.regions[fR].term, mTerm = fg.regions[memoR].term;
        const bool isTailForce = (fi + 1u == fStmts.size()) && fTerm < fg.nodes.size() &&
                                 fg.nodes[fTerm].op == Op::Return && fg.nodes[fTerm].src.size() == 1u &&
                                 fg.nodes[fTerm].src[0] == fId && uses[fId] == 1u;
        const bool isSingleRgnMemo = (subRgns.size() == 1u) && mTerm < fg.nodes.size() &&
                                     fg.nodes[mTerm].op == Op::Return && fg.nodes[mTerm].src.size() == 1u;
        if (!isTailForce && !isSingleRgnMemo) continue;

        // Substitute memoR params with captured values and move memoR into fR.
        std::unordered_map<UOpId, UOpId> pSub;
        std::unordered_set<UOpId> pSet;
        const std::vector<UOpId> caps = m.src;
        for (size_t k = 0; k < caps.size(); ++k) {
          pSub.emplace(fg.regions[memoR].params[k], caps[k]);
          pSet.insert(fg.regions[memoR].params[k]);
        }
        for (UOpNode &nd : fg.nodes) {
          if (nd.home < inSub.size() && inSub[nd.home]) {
            for (UOpId &s : nd.src) if (auto it = pSub.find(s); it != pSub.end()) s = it->second;
            if (nd.home == memoR && !pSet.contains(nd.nodeId)) nd.home = fR;
          }
        }
        for (RegionNode &rn : fg.regions) if (rn.parent && *rn.parent == memoR) rn.parent = fR;
        const std::vector<UOpId> mStmts = fg.regions[memoR].stmts;
        auto &dstStmts = fg.regions[fR].stmts;
        dstStmts.erase(dstStmts.begin() + static_cast<std::ptrdiff_t>(fi));
        dstStmts.insert(dstStmts.begin() + static_cast<std::ptrdiff_t>(fi), mStmts.begin(), mStmts.end());
        if (isTailForce) {
          fg.regions[fR].term = mTerm;
          killNode(fg, fTerm, fR);
          killNode(fg, fId, fR);
        } else {
          const UOpId retVal = fg.nodes[mTerm].src[0];
          for (UOpNode &nd : fg.nodes) for (UOpId &s : nd.src) if (s == fId) s = retVal;
          killNode(fg, mTerm, memoR);
          killNode(fg, fId, fR);
        }
        for (UOpId p : fg.regions[memoR].params) killNode(fg, p, memoR);
        fg.regions[memoR].params.clear();
        fg.regions[memoR].stmts.clear();
        fg.regions[memoR].term = kNoUOp;
        fg.regions[memoR].parent = std::nullopt;
        fg.regions[mR].stmts.erase(fg.regions[mR].stmts.begin() + static_cast<std::ptrdiff_t>(si));
        killNode(fg, mId, mR);
        changed = true;
        break;
      }
      if (changed) break;
    }
  }
}

} // namespace idr::rw
