// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// String-writer lowering: transforms tail-recursive String accumulators and
// self-recursive StrConcat builders into linear Op::StrWrite + Ty::builder()
// helpers with O(n) amortized writes and tail-call promotion.

#include "Opt/RewriteInternal.h"

#include <utility>

namespace idr::rw {

namespace {

bool isEmptyStr(const FnGraph &fg, UOpId id) {
  return id < fg.nodes.size() && fg.nodes[id].op == Op::Const && fg.nodes[id].arg.tag == ArgTag::Const &&
         fg.nodes[id].arg.constVal.tag == ConstTag::Str && fg.nodes[id].arg.constVal.strVal.empty();
}
bool isNamedCall(const UOpNode &nd, Op op, std::string_view name) {
  return nd.op == op && nd.arg.tag == ArgTag::Call && nd.arg.name == name;
}
UOpId addNode(FnGraph &fg, Op op, Ty ty, RegionId home, std::vector<UOpId> src, ArgPayload arg) {
  const UOpId id = static_cast<UOpId>(fg.nodes.size());
  fg.nodes.push_back(UOpNode{id, op, NF_NONE, std::move(ty), home, std::move(src), std::move(arg)});
  return id;
}
void toStrWrite(FnGraph &fg, UOpId id, UOpId bIn, std::span<const UOpId> parts) {
  std::vector<UOpId> ns{bIn};
  for (UOpId p : parts) if (!isEmptyStr(fg, p)) ns.push_back(p);
  fg.nodes[id].op = Op::StrWrite; fg.nodes[id].ty = Ty::builder();
  fg.nodes[id].src = std::move(ns); fg.nodes[id].arg = ArgPayload::none();
}
std::vector<uint32_t> countUses(const FnGraph &fg) {
  std::vector<uint32_t> uc(fg.nodes.size(), 0u);
  for (const UOpNode &nd : fg.nodes) for (UOpId s : nd.src) if (s < uc.size()) ++uc[s];
  return uc;
}
std::string uniqueName(const UIRModule &mod, std::string base) {
  auto has = [&](std::string_view n) { return std::any_of(mod.fns.begin(), mod.fns.end(), [&](const auto &f) { return f.fnName == n; }); };
  if (!has(base)) return base;
  for (uint32_t k = 1u;; ++k) if (std::string c = base + "_" + std::to_string(k); !has(c)) return c;
}
bool isSimpleSwitchTree(FnGraph &fg) {
  if (fg.retTy != Ty::str() || fg.regions.empty() || !normalizeDenseIds(fg)) return false;
  for (size_t r = 0; r < fg.regions.size(); ++r)
    if ((fg.regions[r].kind != RegionKind::FnBody && fg.regions[r].kind != RegionKind::SwitchArm) || (r != fg.root && !fg.regions[r].params.empty())) return false;
  for (const UOpNode &nd : fg.nodes) switch (nd.op) {
    case Op::Const: case Op::Param: case Op::Alu: case Op::Cast: case Op::Where: case Op::Switch: case Op::Return:
    case Op::Call: case Op::TailCall: case Op::Guard: case Op::Crash: case Op::Unreachable: case Op::Con:
    case Op::Field: case Op::Tag: case Op::StrConcat: case Op::ExtCall: case Op::MemoForce: case Op::ArrayIndex: case Op::ArrayView: break;
    default: return false;
  }
  return true;
}
bool isSafeToHoist(const FnGraph &fg, UOpId u, const std::unordered_set<std::string> &pureCallees) {
  const UOpNode &nd = fg.nodes[u];
  switch (nd.op) {
  case Op::Const: case Op::Param: case Op::Alu: case Op::Cast: case Op::Where: case Op::Field:
  case Op::Tag: case Op::ArrayIndex: case Op::ArrayView: case Op::Con: case Op::StrConcat: return true;
  case Op::Call: return nd.arg.tag == ArgTag::Call && pureCallees.contains(nd.arg.name);
  case Op::ExtCall:
    if (const ExtSym *sym = nd.arg.tag == ArgTag::ExtSym ? resolveExtSym(nd.arg) : nullptr)
      return effectsCanEliminate(sym->effects) && (sym->mem != MemEffect::MemWrite || sym->foldable) && !sym->writesRc && !sym->isFork;
    return false;
  default: return false;
  }
}

FnGraph buildWrapper(const std::string &origName, const std::vector<FnParam> &origParams,
                     uint32_t swIdx, const std::string &swName, std::optional<size_t> accIdx) {
  FnGraph w{origName, origParams, Ty::str(), 0u, {}, {RegionNode{0u, std::nullopt, RegionKind::FnBody, {}, {}, kNoUOp}}};
  std::vector<UOpId> pIds, args;
  for (size_t i = 0; i < origParams.size(); ++i) {
    const UOpId p = addNode(w, Op::Param, origParams[i].ty, 0u, {}, ArgPayload::makeParamSlot(static_cast<uint32_t>(i), origParams[i].mode));
    pIds.push_back(p); w.regions[0].params.push_back(p);
  }
  const UOpId b0 = addNode(w, Op::Const, Ty::builder(), 0u, {}, ArgPayload::makeConst(ConstVal::emptyBuilder()));
  if (accIdx) {
    const UOpId b1 = addNode(w, Op::StrWrite, Ty::builder(), 0u, {b0, pIds[*accIdx]}, ArgPayload::none());
    w.regions[0].stmts.push_back(b1); args = pIds; args[*accIdx] = b1;
  } else { args.push_back(b0); args.insert(args.end(), pIds.begin(), pIds.end()); }
  const UOpId bOut = addNode(w, Op::Call, Ty::builder(), 0u, std::move(args), ArgPayload::makeCall(swIdx, swName));
  const UOpId s = addNode(w, Op::ExtCall, Ty::str(), 0u, {bOut}, ArgPayload::makeExtSym(7u, "idris_rt_str_freeze"));
  w.regions[0].stmts.insert(w.regions[0].stmts.end(), {bOut, s});
  w.regions[0].term = addNode(w, Op::Return, Ty::unit(), 0u, {s}, ArgPayload::none());
  return w;
}

bool tryLowerTailAcc(UIRModule &mod, size_t fnIdx) {
  const FnGraph &fg = mod.fns[fnIdx];
  const RegionNode &root = fg.regions[fg.root];
  bool hasSelfTail = false;
  for (const UOpNode &nd : fg.nodes) {
    if (isNamedCall(nd, Op::Call, fg.fnName)) return false;
    if (isNamedCall(nd, Op::TailCall, fg.fnName)) hasSelfTail = true;
  }
  if (!hasSelfTail) return false;
  std::vector<uint8_t> inSt(fg.nodes.size(), 0u);
  for (const RegionNode &rn : fg.regions) { for (UOpId s : rn.stmts) inSt[s] = 1u; inSt[rn.term] = 1u; }

  for (size_t accIdx = 0; accIdx < fg.params.size() && accIdx < root.params.size(); ++accIdx) {
    if (fg.params[accIdx].ty != Ty::str()) continue;
    const UOpId accId = root.params[accIdx];
    std::vector<uint8_t> isChain(fg.nodes.size(), 0u), isCat(fg.nodes.size(), 0u);
    isChain[accId] = 1u; uint32_t cats = 0u; bool ok = true;
    std::vector<std::pair<RegionId, UOpId>> stk{{fg.root, accId}};
    while (!stk.empty() && ok) {
      auto [r, curB] = stk.back(); stk.pop_back();
      for (UOpId sid : fg.regions[r].stmts) {
        const UOpNode &nd = fg.nodes[sid];
        if (nd.op == Op::StrConcat && !nd.src.empty() && nd.src[0] == curB) {
          for (size_t k = 1; k < nd.src.size(); ++k) if (isChain[nd.src[k]]) ok = false;
          isChain[sid] = isCat[sid] = 1u; curB = sid; ++cats;
        } else for (UOpId s : nd.src) if (isChain[s]) ok = false;
        if (!ok) break;
      }
      if (!ok) break;
      const UOpNode &tn = fg.nodes[fg.regions[r].term];
      if (tn.op == Op::Return) ok = (tn.src.size() == 1u && tn.src[0] == curB);
      else if (tn.op == Op::TailCall) {
        ok = (isNamedCall(tn, Op::TailCall, fg.fnName) && tn.src.size() == fg.params.size() && tn.src[accIdx] == curB);
        for (size_t k = 0; ok && k < tn.src.size(); ++k) if (k != accIdx && isChain[tn.src[k]]) ok = false;
      } else if (tn.op == Op::Switch && tn.arg.tag == ArgTag::Switch && tn.src.size() == 1u && !isChain[tn.src[0]]) {
        stk.push_back({tn.arg.b, curB}); for (const SwitchArm &a : tn.arg.switchArms) stk.push_back({a.target, curB});
      } else if (tn.op == Op::Crash || tn.op == Op::Unreachable) { for (UOpId s : tn.src) if (isChain[s]) ok = false; }
      else ok = false;
    }
    if (!ok || cats == 0u) continue;
    for (const UOpNode &nd : fg.nodes) if (!inSt[nd.nodeId]) for (UOpId s : nd.src) if (isChain[s]) ok = false;
    if (!ok) continue;
    const std::string origName = fg.fnName; const std::vector<FnParam> origParams = fg.params;
    const uint32_t swIdx = static_cast<uint32_t>(mod.fns.size());
    FnGraph sw = fg; sw.fnName = uniqueName(mod, origName + "__sw");
    sw.params[accIdx] = FnParam{Ty::builder(), OwnershipMode::Owned}; sw.retTy = Ty::builder();
    sw.nodes[accId].ty = Ty::builder(); sw.nodes[accId].arg = ArgPayload::makeParamSlot(static_cast<uint32_t>(accIdx), OwnershipMode::Owned);
    for (size_t u = 0; u < sw.nodes.size(); ++u) {
      if (isCat[u]) { const std::vector<UOpId> parts(sw.nodes[u].src.begin() + 1, sw.nodes[u].src.end()); toStrWrite(sw, static_cast<UOpId>(u), sw.nodes[u].src[0], parts); }
      else if (isNamedCall(sw.nodes[u], Op::TailCall, origName)) sw.nodes[u].arg = ArgPayload::makeCall(swIdx, sw.fnName);
    }
    const std::string swName = sw.fnName; mod.fns.push_back(std::move(sw));
    mod.fns[fnIdx] = buildWrapper(origName, origParams, swIdx, swName, accIdx); return true;
  }
  return false;
}

void sinkSelfCallsIntoSwitches(FnGraph &work, std::string_view origName, const std::unordered_set<std::string> &pureCallees) {
  for (bool sunk = true; sunk;) {
    sunk = false;
    for (size_t r = 0; r < work.regions.size(); ++r) {
      const UOpId tid = work.regions[r].term;
      if (tid >= work.nodes.size() || work.nodes[tid].op != Op::Switch || work.nodes[tid].arg.tag != ArgTag::Switch) continue;
      const auto &stmts = work.regions[r].stmts;
      size_t ci = stmts.size();
      for (size_t i = 0; i < stmts.size(); ++i) if (isNamedCall(work.nodes[stmts[i]], Op::Call, origName)) { ci = i; break; }
      if (ci == stmts.size()) continue;
      std::vector<UOpId> suffix{stmts[ci]}, stay;
      std::unordered_map<UOpId, size_t> sufPos{{stmts[ci], 0u}};
      bool partOk = true;
      for (size_t i = ci + 1; i < stmts.size() && partOk; ++i) {
        const UOpId u = stmts[i]; const auto &un = work.nodes[u];
        if (std::any_of(un.src.begin(), un.src.end(), [&](UOpId s) { return sufPos.contains(s); })) {
          if (un.op != Op::StrConcat) partOk = false; else { sufPos.emplace(u, suffix.size()); suffix.push_back(u); }
        } else if (isNamedCall(un, Op::Call, origName) || !isSafeToHoist(work, u, pureCallees)) partOk = false;
        else stay.push_back(u);
      }
      if (!partOk) continue;

      std::vector<RegionId> arms;
      for (const SwitchArm &a : work.nodes[tid].arg.switchArms) arms.push_back(a.target);
      arms.push_back(work.nodes[tid].arg.b);
      std::vector<size_t> armOf(work.regions.size(), SIZE_MAX);
      for (size_t ai = 0; ai < arms.size(); ++ai) for (RegionId sr : collectSubtreeRegions(work, arms[ai])) armOf[sr] = ai;
      std::vector<std::vector<uint8_t>> armNeeds(arms.size(), std::vector<uint8_t>(suffix.size(), 0u));
      bool bad = false, anyUses = false;
      for (const UOpNode &nd : work.nodes) {
        if (nd.home == r && !sufPos.contains(nd.nodeId)) { for (UOpId s : nd.src) if (sufPos.contains(s)) bad = true; }
        else if (nd.home < armOf.size() && armOf[nd.home] != SIZE_MAX)
          for (UOpId s : nd.src) if (auto it = sufPos.find(s); it != sufPos.end()) armNeeds[armOf[nd.home]][it->second] = 1u;
      }
      for (size_t ai = 0; !bad && ai < arms.size(); ++ai) {
        if (std::any_of(armNeeds[ai].begin(), armNeeds[ai].end(), [](uint8_t v) { return v != 0u; })) {
          anyUses = true;
          for (size_t k = suffix.size(); k > 0; --k) if (armNeeds[ai][k - 1])
            for (UOpId s : work.nodes[suffix[k - 1]].src) if (auto it = sufPos.find(s); it != sufPos.end() && it->second < k - 1) armNeeds[ai][it->second] = 1u;
        } else if (const auto &at = work.nodes[work.regions[arms[ai]].term];
                   !(work.regions[arms[ai]].stmts.empty() && (at.op == Op::Unreachable || (at.op == Op::Crash && static_cast<CrashCause>(at.arg.sub2) == CrashCause::PremiseFalse)))) bad = true;
      }
      if (bad || !anyUses) continue;
      for (size_t ai = 0; ai < arms.size(); ++ai) {
        std::unordered_map<UOpId, UOpId> sMap; std::vector<UOpId> cloned;
        for (size_t k = 0; k < suffix.size(); ++k) if (armNeeds[ai][k]) {
          UOpNode cp = work.nodes[suffix[k]]; cp.nodeId = static_cast<UOpId>(work.nodes.size()); cp.home = arms[ai];
          for (UOpId &s : cp.src) if (auto it = sMap.find(s); it != sMap.end()) s = it->second;
          sMap.emplace(suffix[k], cp.nodeId); cloned.push_back(cp.nodeId); work.nodes.push_back(std::move(cp));
        }
        if (cloned.empty()) continue;
        for (UOpNode &nd : work.nodes) if (nd.home < armOf.size() && armOf[nd.home] == ai)
          for (UOpId &s : nd.src) if (auto it = sMap.find(s); it != sMap.end()) s = it->second;
        work.regions[arms[ai]].stmts.insert(work.regions[arms[ai]].stmts.begin(), cloned.begin(), cloned.end());
      }
      work.regions[r].stmts.resize(ci);
      work.regions[r].stmts.insert(work.regions[r].stmts.end(), stay.begin(), stay.end());
      for (UOpId u : suffix) killNode(work, u, static_cast<RegionId>(r));
      sunk = true; break;
    }
  }
}

bool tryLowerSelfRec(UIRModule &mod, size_t fnIdx, const std::unordered_set<std::string> &pureCallees) {
  const std::string origName = mod.fns[fnIdx].fnName;
  const std::vector<FnParam> origParams = mod.fns[fnIdx].params;
  if (!std::any_of(mod.fns[fnIdx].nodes.begin(), mod.fns[fnIdx].nodes.end(),
                   [&](const UOpNode &nd) { return isNamedCall(nd, Op::Call, origName) && nd.src.size() == origParams.size(); })) return false;

  FnGraph work = mod.fns[fnIdx];
  sinkSelfCallsIntoSwitches(work, origName, pureCallees);
  const auto uses = countUses(work);
  const uint32_t swIdx = static_cast<uint32_t>(mod.fns.size());
  work.fnName = uniqueName(mod, origName + "__sw"); work.retTy = Ty::builder();
  work.params.insert(work.params.begin(), FnParam{Ty::builder(), OwnershipMode::Owned});
  for (UOpId p : work.regions[work.root].params) ++work.nodes[p].arg.a;
  const UOpId bParam = addNode(work, Op::Param, Ty::builder(), work.root, {}, ArgPayload::makeParamSlot(0u, OwnershipMode::Owned));
  work.regions[work.root].params.insert(work.regions[work.root].params.begin(), bParam);

  bool anyRecConcat = false;
  for (size_t r = 0; r < work.regions.size(); ++r) {
    const RegionId rid = static_cast<RegionId>(r);
    const std::vector<UOpId> oldSt = work.regions[r].stmts;
    const UOpId termId = work.regions[r].term;
    std::vector<size_t> selfPos;
    for (size_t i = 0; i < oldSt.size(); ++i)
      if (isNamedCall(work.nodes[oldSt[i]], Op::Call, origName)) { if (work.nodes[oldSt[i]].src.size() != origParams.size()) return false; selfPos.push_back(i); }
    const Op termOp = work.nodes[termId].op;
    if (termOp == Op::Switch || termOp == Op::Crash || termOp == Op::Unreachable) { if (!selfPos.empty()) return false; continue; }
    if (termOp == Op::TailCall) {
      if (!selfPos.empty() || work.nodes[termId].arg.tag != ArgTag::Call) return false;
      if (work.nodes[termId].arg.name == origName) {
        if (work.nodes[termId].src.size() != origParams.size()) return false;
        work.nodes[termId].src.insert(work.nodes[termId].src.begin(), bParam); work.nodes[termId].arg = ArgPayload::makeCall(swIdx, work.fnName);
      } else {
        const UOpId cId = addNode(work, Op::Call, Ty::str(), rid, work.nodes[termId].src, work.nodes[termId].arg);
        const UOpId bw = addNode(work, Op::StrWrite, Ty::builder(), rid, {bParam, cId}, ArgPayload::none());
        work.regions[r].stmts.insert(work.regions[r].stmts.end(), {cId, bw});
        work.nodes[termId] = UOpNode{termId, Op::Return, NF_NONE, Ty::unit(), rid, {bw}, ArgPayload::none()};
      }
      continue;
    }
    if (termOp != Op::Return || work.nodes[termId].src.size() != 1u || selfPos.size() > 1u) return false;
    const UOpId retV = work.nodes[termId].src[0];
    if (selfPos.empty()) {
      if (isEmptyStr(work, retV)) work.nodes[termId].src = {bParam};
      else if (retV < uses.size() && work.nodes[retV].op == Op::StrConcat && work.nodes[retV].home == rid && uses[retV] == 1u) {
        const std::vector<UOpId> parts = work.nodes[retV].src; toStrWrite(work, retV, bParam, parts);
      } else { const UOpId bw = addNode(work, Op::StrWrite, Ty::builder(), rid, {bParam, retV}, ArgPayload::none()); work.regions[r].stmts.push_back(bw); work.nodes[termId].src = {bw}; }
      continue;
    }

    const size_t sp = selfPos[0]; const UOpId selfId = oldSt[sp];
    if (uses[selfId] != 1u) return false;
    size_t catPos = sp; std::vector<UOpId> pre, post;
    if (retV != selfId) {
      if (retV >= uses.size() || work.nodes[retV].op != Op::StrConcat || work.nodes[retV].home != rid || uses[retV] != 1u) return false;
      catPos = oldSt.size(); for (size_t i = sp + 1; i < oldSt.size(); ++i) if (oldSt[i] == retV) { catPos = i; break; }
      if (catPos == oldSt.size()) return false;
      const auto &srcs = work.nodes[retV].src; size_t at = srcs.size();
      for (size_t k = 0; k < srcs.size(); ++k) if (srcs[k] == selfId) { if (at != srcs.size()) return false; at = k; }
      if (at == srcs.size()) return false;
      for (size_t k = 0; k < at; ++k) if (!isEmptyStr(work, srcs[k])) pre.push_back(srcs[k]);
      for (size_t k = at + 1; k < srcs.size(); ++k) if (!isEmptyStr(work, srcs[k])) post.push_back(srcs[k]);
      if (!pre.empty() || !post.empty()) anyRecConcat = true;
    }
    std::unordered_map<UOpId, size_t> sIdx; for (size_t i = 0; i < oldSt.size(); ++i) sIdx.emplace(oldSt[i], i);
    std::vector<uint8_t> hoist(oldSt.size(), 0u), vis(work.nodes.size(), 0u);
    for (std::vector<UOpId> wl(pre.begin(), pre.end()); !wl.empty();) {
      const UOpId u = wl.back(); wl.pop_back();
      if (u >= work.nodes.size() || vis[u]) continue;
      vis[u] = 1u; const UOpNode &un = work.nodes[u];
      if (un.home != rid || un.op == Op::Param || un.op == Op::Const) continue;
      if (auto it = sIdx.find(u); it != sIdx.end()) {
        if (it->second < sp) continue;
        if (it->second == sp || it->second >= catPos || !isSafeToHoist(work, u, pureCallees)) return false;
        hoist[it->second] = 1u;
      }
      for (UOpId s : un.src) wl.push_back(s);
    }
    std::vector<UOpId> newSt(oldSt.begin(), oldSt.begin() + static_cast<std::ptrdiff_t>(sp));
    for (size_t i = sp + 1; i < oldSt.size(); ++i) if (hoist[i]) newSt.push_back(oldSt[i]);
    UOpId bIn = bParam;
    if (!pre.empty()) { std::vector<UOpId> wSrc{bParam}; wSrc.insert(wSrc.end(), pre.begin(), pre.end()); bIn = addNode(work, Op::StrWrite, Ty::builder(), rid, std::move(wSrc), ArgPayload::none()); newSt.push_back(bIn); }
    bool hasTrailing = false; for (size_t i = sp + 1; i < oldSt.size(); ++i) if (!hoist[i] && oldSt[i] != retV) hasTrailing = true;
    if (post.empty() && !hasTrailing) {
      std::vector<UOpId> tc{bIn}; tc.insert(tc.end(), work.nodes[selfId].src.begin(), work.nodes[selfId].src.end());
      killNode(work, selfId, rid); if (retV != selfId) killNode(work, retV, rid);
      work.nodes[termId] = UOpNode{termId, Op::TailCall, NF_NONE, Ty::unit(), rid, std::move(tc), ArgPayload::makeCall(swIdx, work.fnName)};
    } else {
      work.nodes[selfId].ty = Ty::builder(); work.nodes[selfId].src.insert(work.nodes[selfId].src.begin(), bIn);
      work.nodes[selfId].arg = ArgPayload::makeCall(swIdx, work.fnName); newSt.push_back(selfId);
      for (size_t i = sp + 1; i < oldSt.size(); ++i) if (!hoist[i]) {
        const UOpId sid = oldSt[i];
        if (sid == retV && retV != selfId) {
          if (!post.empty()) { toStrWrite(work, sid, selfId, post); newSt.push_back(sid); }
          else { killNode(work, sid, rid); work.nodes[termId].src = {selfId}; }
        } else newSt.push_back(sid);
      }
    }
    work.regions[r].stmts = std::move(newSt);
  }
  if (!anyRecConcat) return false;
  const std::string swName = work.fnName; mod.fns.push_back(std::move(work));
  dceAndCompactFn(mod.fns[swIdx], &mod, nullptr);
  mod.fns[fnIdx] = buildWrapper(origName, origParams, swIdx, swName, std::nullopt);
  return true;
}

} // namespace

void lowerStringWriters(UIRModule &mod) {
  const size_t origCount = mod.fns.size();
  const ModuleProps mp = analyzeModule(mod);
  std::unordered_set<std::string> pureCallees;
  for (size_t i = 0; i < origCount; ++i)
    if (effectsCanEliminate(mp.fns[i].fnEffects) && !fnWritesCallerMemory(mod.fns[i])) pureCallees.insert(mod.fns[i].fnName);
  for (size_t fi = 0; fi < origCount; ++fi)
    if (isSimpleSwitchTree(mod.fns[fi]) && !tryLowerTailAcc(mod, fi)) (void)tryLowerSelfRec(mod, fi, pureCallees);
}

} // namespace idr::rw
