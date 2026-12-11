// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Frame-stack IR builder helpers and per-call-site continuation splitting for
// non-tail recursive call cycles.

#include "Mem/TailInternal.h"

#include <algorithm>
#include <tuple>
#include <utility>

namespace idr::tail {

FnGraph makeFrameFn(std::string name, Ty retTy) {
  FnGraph fg; fg.fnName = std::move(name); fg.retTy = std::move(retTy); fg.root = 0u;
  fg.regions.push_back(RegionNode{0u, std::nullopt, RegionKind::FnBody, {}, {}, kNoUOp});
  return fg;
}

UOpId addFrameFnParam(FnGraph &fg, const Ty &ty, OwnershipMode mode) {
  const uint32_t slot = static_cast<uint32_t>(fg.params.size());
  fg.params.push_back({ty, mode});
  const UOpId pid = appendNode(fg, Op::Param, NF_NONE, ty, 0u, {}, ArgPayload::makeParamSlot(slot, mode));
  fg.regions[0].params.push_back(pid);
  return pid;
}

UOpId emitConstI64(FnGraph &fg, RegionId r, int64_t val) {
  return appendNode(fg, Op::Const, NF_NONE, Ty::i64(), r, {}, ArgPayload::makeConst(ConstVal::bits(Width::W64, Signedness::Signed, val)));
}
UOpId emitConstUnit(FnGraph &fg, RegionId r) {
  return appendNode(fg, Op::Const, NF_NONE, Ty::unit(), r, {}, ArgPayload::makeConst(ConstVal::unit()));
}
UOpId emitFrameOp(FnGraph &fg, RegionId r, Ty ty, FrameKind fk, uint32_t arg, std::vector<UOpId> src, std::vector<UOpId> *stmts) {
  const UOpId id = appendNode(fg, Op::FrameOp, NF_FRAME_STACK, std::move(ty), r, std::move(src), ArgPayload::makeFrame(fk, arg));
  if (stmts) stmts->push_back(id);
  return id;
}
UOpId emitSubI64(FnGraph &fg, RegionId r, UOpId lhs, uint32_t imm) {
  const UOpId c = emitConstI64(fg, r, static_cast<int64_t>(imm));
  return appendNode(fg, Op::Alu, NF_NONE, Ty::i64(), r, {lhs, c}, ArgPayload::makeAlu(AluOp::Sub));
}
UOpId emitFrameTailCall(FnGraph &fg, RegionId r, std::vector<UOpId> args, const std::string &callee) {
  return appendNode(fg, Op::TailCall, NF_MUST_TAIL | NF_FRAME_STACK, Ty::unit(), r, std::move(args), ArgPayload::makeCall(0u, callee));
}

bool splitCyclicCallSite(UIRModule &mod, size_t fIdx, uint32_t sccId, const std::vector<SccMember> &members,
                         const std::unordered_map<std::string, size_t> &memberByName, const LayoutTable &layouts,
                         std::vector<Ty> &retTys, std::vector<ContRec> &conts, uint32_t &nextTag,
                         std::vector<size_t> &worklist, TailStats &stats) {
  size_t foundRi = SIZE_MAX, foundSi = SIZE_MAX, calleeMember = SIZE_MAX;
  {
    const FnGraph &fg = mod.fns[fIdx];
    const uint32_t rCapScan = maxRegionId(fg) + 1u;
    for (size_t ri = 0u; ri < fg.regions.size() && foundRi == SIZE_MAX; ++ri) {
      const RegionId rgnId = fg.regions[ri].rgnId;
      if (!isFnReturningRegion(fg, rgnId)) continue;
      std::vector<uint8_t> ancLoop(rCapScan, 0u);
      bool inLoop = false;
      anyRegionAnc(fg, rgnId, [&](const RegionNode &arn) {
        if (arn.kind == RegionKind::Loop && arn.rgnId < rCapScan) { ancLoop[arn.rgnId] = 1u; inLoop = true; }
        return false;
      });
      for (size_t si = 0u; si < fg.regions[ri].stmts.size(); ++si) {
        const UOpNode *nd = fg.findNode(fg.regions[ri].stmts[si]);
        if (!nd || nd->op != Op::Call) continue;
        auto it = memberByName.find(nd->arg.name);
        if (it == memberByName.end()) continue;
        if (inLoop) {
          // Only split calls inside a Loop when the continuation exits the loop
          // (no Jump in the continuation targets any enclosing Loop header).
          std::vector<uint8_t> seen(rCapScan, 0u);
          std::vector<RegionId> q;
          bool backToLoop = false;
          auto visit = [&](const UOpNode *un) {
            if (!un) return;
            if (un->op == Op::Jump && un->arg.b < rCapScan && ancLoop[un->arg.b] != 0u) backToLoop = true;
            forEachArgRegion(un->arg, [&](RegionId t) {
              if (t < rCapScan && t != rgnId && !seen[t] && !ancLoop[t]) { seen[t] = 1u; q.push_back(t); }
            });
          };
          for (size_t sj = si + 1u; sj < fg.regions[ri].stmts.size() && !backToLoop; ++sj)
            visit(fg.findNode(fg.regions[ri].stmts[sj]));
          visit(fg.findNode(fg.regions[ri].term));
          for (size_t qi = 0u; qi < q.size() && !backToLoop; ++qi)
            if (const RegionNode *trn = fg.findRegion(q[qi])) {
              for (UOpId s : trn->stmts) visit(fg.findNode(s));
              visit(fg.findNode(trn->term));
            }
          if (backToLoop) continue;
        }
        foundRi = ri; foundSi = si; calleeMember = it->second; break;
      }
    }
  }
  if (foundRi == SIZE_MAX) return false;

  const FnGraph &fg = mod.fns[fIdx];
  const RegionNode &rn = fg.regions[foundRi];
  const RegionId rgnId = rn.rgnId;
  const UOpId callId = rn.stmts[foundSi];
  const UOpNode *callNd = fg.findNode(callId);
  const std::vector<UOpId> callArgs = callNd->src;
  const Ty callRetTy = callNd->ty;
  const std::string calleeFrName = members[calleeMember].frName;
  if (std::find(retTys.begin(), retTys.end(), callRetTy) == retTys.end()) retTys.push_back(callRetTy);

  const uint32_t nCap = maxNodeId(fg) + 1u, rCap = maxRegionId(fg) + 1u;
  std::vector<uint8_t> isStrictDesc(rCap, 0u), isTailRgn(rCap, 0u), isClonedJoin(rCap, 0u);
  std::vector<RegionId> tailRgns;
  auto scanNode = [&](const UOpNode *nd) {
    if (!nd) return;
    forEachArgRegion(nd->arg, [&](RegionId tgt) {
      if (tgt >= rCap || tgt == rgnId || isTailRgn[tgt] != 0u) return;
      const RegionNode *trn = fg.findRegion(tgt);
      if (!trn) return;
      isTailRgn[tgt] = 1u;
      if (isDescendantOf(fg, tgt, rgnId)) isStrictDesc[tgt] = 1u;
      else if (trn->kind == RegionKind::Join) isClonedJoin[tgt] = 1u;
      tailRgns.push_back(tgt);
    });
  };
  for (size_t si = foundSi + 1u; si < rn.stmts.size(); ++si) scanNode(fg.findNode(rn.stmts[si]));
  scanNode(fg.findNode(rn.term));
  for (size_t ti = 0u; ti < tailRgns.size(); ++ti) {
    if (const RegionNode *trn = fg.findRegion(tailRgns[ti])) {
      for (UOpId s : trn->stmts) scanNode(fg.findNode(s));
      scanNode(fg.findNode(trn->term));
    }
  }

  std::vector<uint8_t> preStmtOrParam(nCap, 0u), tailDef(nCap, 0u);
  for (size_t si = 0u; si < foundSi; ++si) preStmtOrParam[rn.stmts[si]] = 1u;
  for (UOpId p : rn.params) preStmtOrParam[p] = 1u;
  if (rn.parent) {
    anyRegionAnc(fg, *rn.parent, [&](const RegionNode &arn) {
      for (UOpId p : arn.params) preStmtOrParam[p] = 1u;
      for (UOpId st : arn.stmts) preStmtOrParam[st] = 1u;
      return false;
    });
  }

  tailDef[callId] = 1u;
  for (size_t si = foundSi + 1u; si < rn.stmts.size(); ++si) tailDef[rn.stmts[si]] = 1u;
  if (rn.term != kNoUOp) tailDef[rn.term] = 1u;
  for (const UOpNode &nd : fg.nodes) if (nd.home < rCap && isTailRgn[nd.home] != 0u) tailDef[nd.nodeId] = 1u;
  for (bool prop = true; prop;) {
    prop = false;
    for (const UOpNode &nd : fg.nodes) {
      if (tailDef[nd.nodeId] != 0u || preStmtOrParam[nd.nodeId] != 0u ||
          opRole(nd.op) != OpRole::RolePure || nd.op == Op::Param || nd.op == Op::Const) continue;
      for (UOpId s : nd.src) if (s < nCap && tailDef[s] != 0u) { tailDef[nd.nodeId] = 1u; prop = true; break; }
    }
  }

  std::vector<uint8_t> constNeeded(nCap, 0u), capSeen(nCap, 0u);
  std::vector<UOpId> captures, unitCaps;
  for (const UOpNode &nd : fg.nodes) {
    if (tailDef[nd.nodeId] == 0u || nd.nodeId == callId) continue;
    for (UOpId s : nd.src) {
      if (s >= nCap || tailDef[s] != 0u) continue;
      const UOpNode *sn = fg.findNode(s);
      if (!sn) continue;
      if (sn->op == Op::Const) constNeeded[s] = 1u;
      else if (capSeen[s] == 0u) { capSeen[s] = 1u; captures.push_back(s); }
    }
  }

  std::vector<std::tuple<UOpId, uint32_t, Ty>> storedCaps;
  uint32_t off = 0u;
  for (UOpId u : captures) {
    const UOpNode *un = fg.findNode(u);
    const uint32_t sz = layouts.tySize(un->ty);
    if (sz == 0u) { unitCaps.push_back(u); continue; }
    off = alignUp(off, layouts.tyAlign(un->ty));
    storedCaps.emplace_back(u, off, un->ty); off += sz;
  }
  const uint32_t tagOff = alignUp(off, kWordBytes), frameBytes = tagOff + kWordBytes, tag = nextTag++;
  const std::string contName = "__idr_cont_s" + std::to_string(sccId) + "_k" + std::to_string(tag);

  FnGraph contFg = makeFrameFn(contName, Ty::unit());
  std::vector<UOpId> nodeMap(nCap, kNoUOp);
  std::vector<RegionId> rgnMap(rCap, kNoRegion);
  rgnMap[rgnId] = 0u;

  for (const auto &[origU, fieldOff, fieldTy] : storedCaps) { (void)fieldOff; nodeMap[origU] = addFrameFnParam(contFg, fieldTy, OwnershipMode::Owned); }
  nodeMap[callId] = addFrameFnParam(contFg, callRetTy, OwnershipMode::Owned);
  for (UOpId u : unitCaps) nodeMap[u] = emitConstUnit(contFg, 0u);
  for (RegionId cr : tailRgns) {
    const RegionId newR = static_cast<RegionId>(contFg.regions.size());
    rgnMap[cr] = newR;
    contFg.regions.push_back(RegionNode{newR, std::nullopt, fg.findRegion(cr)->kind, {}, {}, kNoUOp});
  }
  for (RegionId cr : tailRgns) {
    const RegionNode *origR = fg.findRegion(cr);
    const bool mappedPar = isClonedJoin[cr] == 0u && origR->parent && *origR->parent < rCap && rgnMap[*origR->parent] != kNoRegion;
    contFg.regions[rgnMap[cr]].parent = mappedPar ? rgnMap[*origR->parent] : 0u;
  }

  const size_t cloneStart = contFg.nodes.size();
  for (const UOpNode &nd : fg.nodes) {
    if (nd.nodeId == callId || (tailDef[nd.nodeId] == 0u && constNeeded[nd.nodeId] == 0u)) continue;
    const RegionId home = (nd.home < rCap && rgnMap[nd.home] != kNoRegion) ? rgnMap[nd.home] : 0u;
    nodeMap[nd.nodeId] = appendNode(contFg, nd.op, nd.flags, nd.ty, home, nd.src, nd.arg);
  }
  for (size_t ni = cloneStart; ni < contFg.nodes.size(); ++ni) {
    UOpNode &nd = contFg.nodes[ni];
    for (UOpId &s : nd.src) if (s < nCap && nodeMap[s] != kNoUOp) s = nodeMap[s];
    remapArgRegions(nd.arg, rgnMap);
  }
  for (RegionId cr : tailRgns) {
    if (isClonedJoin[cr] != 0u)
      contFg.regions[0].stmts.push_back(appendNode(contFg, Op::Join, NF_NONE, Ty::unit(), 0u, {}, ArgPayload::makeRegion(rgnMap[cr])));
  }
  for (size_t si = foundSi + 1u; si < rn.stmts.size(); ++si) contFg.regions[0].stmts.push_back(nodeMap[rn.stmts[si]]);
  contFg.regions[0].term = nodeMap[rn.term];
  for (RegionId cr : tailRgns) {
    const RegionNode *origR = fg.findRegion(cr);
    RegionNode &dstR = contFg.regions[rgnMap[cr]];
    for (UOpId p : origR->params) dstR.params.push_back(nodeMap[p]);
    for (UOpId s : origR->stmts) dstR.stmts.push_back(nodeMap[s]);
    dstR.term = origR->term != kNoUOp ? nodeMap[origR->term] : kNoUOp;
  }

  ContRec rec{tag, callRetTy, frameBytes, {}, contName};
  for (const auto &[origU, fieldOff, fieldTy] : storedCaps) { (void)origU; rec.fields.emplace_back(fieldOff, fieldTy); }
  conts.push_back(std::move(rec));
  worklist.push_back(mod.fns.size());
  mod.fns.push_back(std::move(contFg));

  FnGraph &fgMut = mod.fns[fIdx];
  std::vector<UOpId> kept;
  kept.reserve(foundSi + storedCaps.size() + 3u);
  for (size_t si = 0u; si < foundSi; ++si) {
    const UOpId sid = fgMut.regions[foundRi].stmts[si];
    if (const UOpNode *sn = fgMut.findNode(sid); sn && sn->op == Op::Join && sn->arg.b < rCap && isStrictDesc[sn->arg.b] != 0u) continue;
    kept.push_back(sid);
  }
  const UOpId fp = emitFrameOp(fgMut, rgnId, Ty::i64(), FrameKind::Push, frameBytes, {}, &kept);
  for (const auto &[origU, fieldOff, fieldTy] : storedCaps) {
    (void)fieldTy; emitFrameOp(fgMut, rgnId, Ty::unit(), FrameKind::FieldStore, fieldOff, {fp, origU}, &kept);
  }
  const UOpId cTag = emitConstI64(fgMut, rgnId, static_cast<int64_t>(tag));
  emitFrameOp(fgMut, rgnId, Ty::unit(), FrameKind::FieldStore, tagOff, {fp, cTag}, &kept);
  fgMut.regions[foundRi].stmts = std::move(kept);
  fgMut.regions[foundRi].term = emitFrameTailCall(fgMut, rgnId, callArgs, calleeFrName);
  std::erase_if(fgMut.regions, [&](const RegionNode &c) { return c.rgnId < rCap && isStrictDesc[c.rgnId] != 0u; });
  std::erase_if(fgMut.nodes, [&](const UOpNode &c) {
    return c.nodeId < nCap && tailDef[c.nodeId] != 0u &&
           !(c.home < rCap && isTailRgn[c.home] != 0u && isStrictDesc[c.home] == 0u);
  });
  ++stats.frameOpsMarked;
  worklist.push_back(fIdx);
  return true;
}

} // namespace idr::tail
