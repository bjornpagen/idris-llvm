// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Pull-array fusion, ArrayBuild materialization into Range loops, and linear
// LArray move algebra verification.

#include "Opt/ArraysInternal.h"

#include <algorithm>
#include <span>
#include <utility>
#include <vector>

namespace idr::arr {

namespace {

bool stmtUsesPureTransitively(const FnGraph &fg, RegionId rgnId, UOpId startId, UOpId targetId) {
  std::vector<UOpId> work{startId};
  std::vector<bool> seen(static_cast<size_t>(maxNodeId(fg)) + 1u, false);
  while (!work.empty()) {
    const UOpId u = work.back(); work.pop_back();
    if (u == targetId) return true;
    if (u >= seen.size() || seen[u]) continue;
    seen[u] = true;
    const UOpNode *nd = fg.findNode(u);
    if (!nd || nd->home != rgnId) continue;
    for (UOpId s : nd->src) {
      if (s == targetId) return true;
      if (const UOpNode *sn = fg.findNode(s); sn && sn->home == rgnId && opRole(sn->op) == OpRole::RolePure) work.push_back(s);
    }
  }
  return false;
}

void insertStmtsBeforeUse(const FnGraph &fg, RegionNode &rgn, UOpId anchorId, const std::vector<UOpId> &extra) {
  if (extra.empty()) return;
  auto it = std::find(rgn.stmts.begin(), rgn.stmts.end(), anchorId);
  if (it == rgn.stmts.end())
    for (auto cur = rgn.stmts.begin(); cur != rgn.stmts.end(); ++cur)
      if (stmtUsesPureTransitively(fg, rgn.rgnId, *cur, anchorId)) { it = cur; break; }
  rgn.stmts.insert(it, extra.begin(), extra.end());
}

void rehomeBodyAndPrune(FnGraph &fg, const RegionNode &oldBody, RegionId newHome,
                        std::span<const std::pair<UOpId, UOpId>> substs, std::span<const UOpId> extraDead) {
  for (UOpNode &nd : fg.nodes) {
    if (nd.home == oldBody.rgnId && nd.nodeId != oldBody.term &&
        std::find(oldBody.params.begin(), oldBody.params.end(), nd.nodeId) == oldBody.params.end()) nd.home = newHome;
    for (UOpId &s : nd.src) for (const auto &[f, t] : substs) if (s == f) { s = t; break; }
  }
  for (RegionNode &rn : fg.regions) if (rn.parent && *rn.parent == oldBody.rgnId) rn.parent = newHome;
  std::vector<bool> deadN(static_cast<size_t>(maxNodeId(fg)) + 1u, false);
  deadN[oldBody.term] = true;
  for (UOpId p : oldBody.params) deadN[p] = true;
  for (UOpId u : extraDead) if (u < deadN.size()) deadN[u] = true;
  auto isDead = [&](UOpId id) { return id < deadN.size() && deadN[id]; };
  for (RegionNode &rn : fg.regions) if (rn.rgnId != oldBody.rgnId) { std::erase_if(rn.params, isDead); std::erase_if(rn.stmts, isDead); }
  std::erase_if(fg.nodes, [&](const UOpNode &n) { return isDead(n.nodeId); });
  std::erase_if(fg.regions, [&](const RegionNode &r) { return r.rgnId == oldBody.rgnId; });
}

UOpId emitFlatIndex(FnGraph &fg, RegionId home, const std::vector<UOpId> &idxs, const std::vector<UOpId> &exts) {
  if (idxs.empty()) return addNode(fg, Op::Const, Ty::i64(), home, {}, ArgPayload::makeConst(ConstVal::bits(Width::W64, Signedness::Signed, 0)));
  UOpId flat = idxs[0];
  for (size_t d = 1; d < idxs.size() && d < exts.size(); ++d) {
    const UOpId mul = addNode(fg, Op::Alu, Ty::i64(), home, {flat, exts[d]}, ArgPayload::makeAlu(AluOp::Mul));
    flat = addNode(fg, Op::Alu, Ty::i64(), home, {mul, idxs[d]}, ArgPayload::makeAlu(AluOp::Add));
  }
  return flat;
}

UOpId emitUnitRet(FnGraph &fg, RegionId r) {
  const UOpId uc = addNode(fg, Op::Const, Ty::unit(), r, {}, ArgPayload::makeConst(ConstVal::unit()));
  return addNode(fg, Op::Return, Ty::unit(), r, {uc}, ArgPayload::none());
}

} // namespace

uint32_t maxNodeId(const FnGraph &fg) { uint32_t m = 0; for (const UOpNode &n : fg.nodes) m = std::max(m, n.nodeId); return m; }
UOpId addNode(FnGraph &fg, Op op, Ty ty, RegionId home, std::vector<UOpId> src, ArgPayload arg, uint16_t flags) {
  const UOpId id = fg.nodes.empty() ? 0u : (maxNodeId(fg) + 1u);
  fg.nodes.push_back(UOpNode{id, op, flags, std::move(ty), home, std::move(src), std::move(arg)}); return id;
}
RegionId freshRegionId(const FnGraph &fg) { RegionId m = 0; for (const RegionNode &r : fg.regions) m = std::max(m, r.rgnId); return fg.regions.empty() ? 0u : (m + 1u); }
bool regionHasAncestor(const FnGraph &fg, RegionId cur, RegionId anc) {
  for (size_t s = 0; s <= fg.regions.size(); ++s) {
    if (cur == anc) return true;
    const RegionNode *rn = fg.findRegion(cur);
    if (!rn || !rn->parent) return false;
    cur = *rn->parent;
  }
  return false;
}
uint32_t rangeNestingDepth(const FnGraph &fg, const UOpNode &nd) {
  uint32_t d = 0; RegionId cur = nd.home;
  for (size_t s = 0; s <= fg.regions.size(); ++s) {
    const RegionNode *rn = fg.findRegion(cur);
    if (!rn) break;
    if (rn->kind == RegionKind::RangeBody) ++d;
    if (!rn->parent) break;
    cur = *rn->parent;
  }
  return d;
}
std::optional<int64_t> constInt64(const FnGraph &fg, UOpId id) {
  const UOpNode *n = fg.findNode(id);
  return (n && n->op == Op::Const && n->arg.tag == ArgTag::Const && n->arg.constVal.tag == ConstTag::Bits && n->arg.constVal.intVal.fitsInt64())
             ? std::optional<int64_t>(n->arg.constVal.intVal.toInt64()) : std::nullopt;
}

bool fuseOnePullArray(FnGraph &fg, ArraysResult &res) {
  if (fg.nodes.empty()) return false;
  std::vector<uint32_t> uses(static_cast<size_t>(maxNodeId(fg)) + 1u, 0u);
  for (const UOpNode &n : fg.nodes) for (UOpId s : n.src) if (s < uses.size()) ++uses[s];
  UOpId idxId = kNoUOp, bldId = kNoUOp;
  for (const UOpNode &n : fg.nodes) {
    if (n.op != Op::ArrayIndex || n.src.empty()) continue;
    const UOpNode *prod = fg.findNode(n.src[0]);
    if (!prod || prod->op != Op::ArrayBuild || uses[prod->nodeId] != 1u) continue;
    const RegionNode *body = fg.findRegion(prod->arg.b);
    if (!body || body->params.size() != prod->arg.a || n.src.size() != static_cast<size_t>(prod->arg.a) + 1u) continue;
    const UOpNode *term = fg.findNode(body->term);
    if (!term || term->op != Op::Return || term->src.size() != 1u) continue;
    idxId = n.nodeId; bldId = prod->nodeId; break;
  }
  if (idxId == kNoUOp) return false;
  const UOpNode idxC = *fg.findNode(idxId), bldC = *fg.findNode(bldId);
  const RegionNode bodyC = *fg.findRegion(bldC.arg.b);
  UOpId retVal = fg.findNode(bodyC.term)->src[0];
  std::vector<std::pair<UOpId, UOpId>> substs;
  for (size_t k = 0; k < bodyC.params.size(); ++k) {
    substs.emplace_back(bodyC.params[k], idxC.src[1u + k]);
    if (retVal == bodyC.params[k]) retVal = idxC.src[1u + k];
  }
  if (RegionNode *h = fg.findRegion(idxC.home)) insertStmtsBeforeUse(fg, *h, idxId, bodyC.stmts);
  for (UOpNode &nd : fg.nodes) for (UOpId &s : nd.src) if (s == idxId) s = retVal;
  const UOpId dead[2] = {idxId, bldId};
  rehomeBodyAndPrune(fg, bodyC, idxC.home, substs, dead);
  ++res.arrayBuildsLowered; return true;
}

bool lowerOneArrayBuild(FnGraph &fg, ArraysResult &res) {
  UOpId bldId = kNoUOp;
  for (const UOpNode &n : fg.nodes) if (n.op == Op::ArrayBuild) { bldId = n.nodeId; break; }
  if (bldId == kNoUOp) return false;
  const UOpNode bldC = *fg.findNode(bldId);
  const RegionNode *bodyP = fg.findRegion(bldC.arg.b);
  if (!bodyP) return false;
  const RegionNode bodyC = *bodyP;
  const UOpNode *termP = fg.findNode(bodyC.term);
  if (!termP || termP->src.empty()) return false;
  const RegionId home = bldC.home; const std::vector<UOpId> exts = bldC.src;
  const Ty elemTy = bldC.ty.elems.empty() ? Ty::f64() : bldC.ty.elems[0];
  bool escapes = false;
  for (const UOpNode &n : fg.nodes) for (size_t i = 0; i < n.src.size(); ++i) if (n.src[i] == bldId && !(n.op == Op::ArrayIndex && i == 0u)) escapes = true;
  UOpId total = exts.empty() ? addNode(fg, Op::Const, Ty::i64(), home, {}, ArgPayload::makeConst(ConstVal::bits(Width::W64, Signedness::Signed, 1))) : exts[0];
  for (size_t d = 1; d < exts.size(); ++d) total = addNode(fg, Op::Alu, Ty::i64(), home, {total, exts[d]}, ArgPayload::makeAlu(AluOp::Mul));
  UOpNode *allocNd = fg.findNode(bldId);
  allocNd->op = Op::Alloc; allocNd->arg = ArgPayload::makeAlloc(AllocKind::HeapUncounted); allocNd->src = {total};
  if (!escapes) allocNd->ty = Ty::larray(1u, elemTy);

  UOpId elemVal = termP->src[0], outerRange = kNoUOp;
  std::vector<std::pair<UOpId, UOpId>> substs; std::vector<UOpId> loopIdxs;
  RegionId dstRgn = home;
  for (size_t d = 0; d < exts.size(); ++d) {
    const RegionId rId = freshRegionId(fg);
    const UOpId pId = addNode(fg, Op::Param, Ty::i64(), rId, {}, ArgPayload::makeParamSlot(0u, OwnershipMode::Borrow));
    fg.regions.push_back(RegionNode{rId, dstRgn, RegionKind::RangeBody, {pId}, {}, kNoUOp});
    const UOpId rngId = addNode(fg, Op::Range, Ty::unit(), dstRgn, {exts[d]}, ArgPayload::makeRange(AxisKind::Loop, rId));
    if (d == 0u) outerRange = rngId;
    else { RegionNode *prev = fg.findRegion(dstRgn); prev->stmts.push_back(rngId); prev->term = emitUnitRet(fg, dstRgn); }
    loopIdxs.push_back(pId); dstRgn = rId;
  }
  for (size_t d = 0; d < std::min(bodyC.params.size(), loopIdxs.size()); ++d) {
    substs.emplace_back(bodyC.params[d], loopIdxs[d]);
    if (elemVal == bodyC.params[d]) elemVal = loopIdxs[d];
  }
  const UOpId stId = addNode(fg, Op::Store, Ty::unit(), dstRgn, {bldId, emitFlatIndex(fg, dstRgn, loopIdxs, exts), elemVal}, ArgPayload::makeStore(StoreMode::Raw));
  std::vector<UOpId> toInsert;
  if (exts.empty()) { toInsert = bodyC.stmts; toInsert.push_back(stId); }
  else {
    RegionNode *ir = fg.findRegion(dstRgn);
    ir->stmts.insert(ir->stmts.end(), bodyC.stmts.begin(), bodyC.stmts.end());
    ir->stmts.push_back(stId); ir->term = emitUnitRet(fg, dstRgn); toInsert.push_back(outerRange);
  }
  if (RegionNode *hr = fg.findRegion(home)) {
    auto it = std::find(hr->stmts.begin(), hr->stmts.end(), bldId);
    hr->stmts.insert(it != hr->stmts.end() ? it + 1 : it, toInsert.begin(), toInsert.end());
  }
  rehomeBodyAndPrune(fg, bodyC, dstRgn, substs, {});
  if (!escapes) {
    std::vector<UOpId> idxUsers;
    for (const UOpNode &n : fg.nodes) if (n.op == Op::ArrayIndex && !n.src.empty() && n.src[0] == bldId) idxUsers.push_back(n.nodeId);
    for (UOpId uid : idxUsers) {
      const UOpNode snap = *fg.findNode(uid);
      const UOpId lf = emitFlatIndex(fg, snap.home, std::vector<UOpId>(snap.src.begin() + 1, snap.src.end()), exts);
      UOpNode *nd = fg.findNode(uid); nd->op = Op::Load; nd->arg = ArgPayload::makeLoad(LoadMode::Borrow); nd->src = {bldId, lf};
      if (RegionNode *rn = fg.findRegion(snap.home))
        if (std::find(rn->stmts.begin(), rn->stmts.end(), uid) == rn->stmts.end()) insertStmtsBeforeUse(fg, *rn, uid, {uid});
    }
  }
  ++res.arrayBuildsLowered; return true;
}

void verifyLinearMoves(const FnGraph &fg, ArraysResult &res) {
  std::vector<bool> duped(fg.nodes.empty() ? 1u : (static_cast<size_t>(maxNodeId(fg)) + 1u), false);
  for (const UOpNode &n : fg.nodes) if (n.op == Op::Dup && !n.src.empty() && n.src[0] < duped.size()) duped[n.src[0]] = true;
  for (const UOpNode &n : fg.nodes) {
    if ((n.op != Op::Exchange && n.op != Op::Swap && n.op != Op::ArrayUpdate) || n.src.empty()) continue;
    const UOpId bufId = n.src[0]; const UOpNode *bufNd = fg.findNode(bufId);
    if (!bufNd || bufNd->ty.tag != TyTag::TLArray || (bufId < duped.size() && duped[bufId])) continue;
    if (std::find(n.src.begin() + 1, n.src.end(), bufId) != n.src.end()) continue;
    if (n.op == Op::ArrayUpdate && std::any_of(fg.nodes.begin(), fg.nodes.end(), [&](const UOpNode &in) {
          return in.home == n.arg.b && std::find(in.src.begin(), in.src.end(), bufId) != in.src.end();
        })) continue;
    ++res.larrayMovesVerified;
  }
}

} // namespace idr::arr
