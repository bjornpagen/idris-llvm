// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Associative + commutative accumulator loop lowering for self-recursive
// integer and arbitrary-precision BigInt functions.

#include "Mem/TailInternal.h"

#include <algorithm>
#include <array>
#include <string_view>
#include <utility>
#include <vector>

namespace idr::tail {

namespace {

struct AccumDesc {
  bool isBig;
  AluOp aluOp;
  uint32_t extId;
  std::string_view extName;
  int64_t ident;
};

constexpr std::array<AccumDesc, 7> kAccumOps = {{
    {false, AluOp::Add, 0u, "", 0},
    {false, AluOp::Mul, 0u, "", 1},
    {false, AluOp::And, 0u, "", -1},
    {false, AluOp::Or, 0u, "", 0},
    {false, AluOp::Xor, 0u, "", 0},
    {true, AluOp::Add, 8u, "idris_rt_big_add", 0},
    {true, AluOp::Mul, 17u, "idris_rt_big_mul", 1},
}};

std::optional<size_t> classifyAccumComb(const UOpNode &nd, const Ty &retTy) {
  if (nd.ty != retTy || nd.src.size() != 2u) return std::nullopt;
  for (size_t i = 0u; i < kAccumOps.size(); ++i) {
    const AccumDesc &d = kAccumOps[i];
    if (!d.isBig && retTy.tag == TyTag::TInt && nd.op == Op::Alu &&
        static_cast<AluOp>(nd.arg.sub) == d.aluOp) return i;
    if (d.isBig && retTy.tag == TyTag::TBig && nd.op == Op::ExtCall &&
        (nd.arg.name == d.extName || (nd.arg.name.empty() && nd.arg.a == d.extId))) return i;
  }
  return std::nullopt;
}

ConstVal accumIdentityConst(const AccumDesc &d, const Ty &retTy) {
  return d.isBig ? ConstVal::big(BigIntVal::fromInt64(d.ident))
                 : ConstVal::bits(retTy.width, retTy.sign, d.ident);
}

UOpId emitAccumCombine(FnGraph &fg, const AccumDesc &d, const Ty &retTy, RegionId rgnId,
                       UOpId lhs, UOpId rhs) {
  return d.isBig ? appendNode(fg, Op::ExtCall, NF_NONE, retTy, rgnId, {lhs, rhs},
                              ArgPayload::makeExtSym(d.extId, std::string(d.extName)))
                 : appendNode(fg, Op::Alu, NF_NONE, retTy, rgnId, {lhs, rhs},
                              ArgPayload::makeAlu(d.aluOp));
}

struct AccumArm {
  RegionId rgnId = kNoRegion;
  UOpId callId = kNoUOp, combId = kNoUOp, stepId = kNoUOp, dropCallId = kNoUOp;
};

} // namespace

bool lowerAccumInFn(FnGraph &fg) {
  if ((fg.retTy.tag != TyTag::TInt && fg.retTy.tag != TyTag::TBig) || fg.nodes.empty() ||
      fg.regions.empty() || hasLoopBlockingOps(fg)) {
    return false;
  }

  const std::vector<uint32_t> useCounts = computeUseCounts(fg);
  std::optional<size_t> fnKind;
  std::vector<AccumArm> arms;

  for (const RegionNode &rn : fg.regions) {
    if (!isFnReturningRegion(fg, rn.rgnId) || rn.stmts.empty()) continue;
    const UOpNode *term = fg.findNode(rn.term);
    if (!term || term->op != Op::Return || term->src.size() != 1u) continue;

    const UOpId combId = term->src[0];
    const UOpNode *combNd = fg.findNode(combId);
    if (!combNd || combNd->home != rn.rgnId || combId >= useCounts.size() || useCounts[combId] != 1u) continue;
    const auto kindOpt = classifyAccumComb(*combNd, fg.retTy);
    if (!kindOpt) continue;
    const bool big = kAccumOps[*kindOpt].isBig;

    auto selfCallIdx = [&](UOpId candId) -> std::optional<size_t> {
      const UOpNode *cn = fg.findNode(candId);
      if (!cn || cn->op != Op::Call || cn->arg.name != fg.fnName ||
          cn->src.size() != fg.params.size() || cn->home != rn.rgnId) return std::nullopt;
      return findStmtIndex(rn, candId);
    };
    const UOpId lhs = combNd->src[0], rhs = combNd->src[1];
    if (lhs == rhs) continue;
    const auto lIdx = selfCallIdx(lhs), rIdx = selfCallIdx(rhs);
    if (!lIdx && !rIdx) continue;

    const bool takeL = lIdx && (!rIdx || *lIdx > *rIdx);
    const UOpId callId = takeL ? lhs : rhs, stepId = takeL ? rhs : lhs;
    const size_t callStmtIdx = takeL ? *lIdx : *rIdx;

    UOpId dropCallId = kNoUOp;
    if (!big) {
      if (callId >= useCounts.size() || useCounts[callId] != 1u) continue;
    } else {
      const auto combStmtIdx = findStmtIndex(rn, combId);
      if (!combStmtIdx || *combStmtIdx <= callStmtIdx || callId >= useCounts.size()) continue;
      if (useCounts[callId] == 2u) {
        for (size_t si = *combStmtIdx + 1u; si < rn.stmts.size(); ++si) {
          if (const UOpNode *dn = fg.findNode(rn.stmts[si]);
              dn && dn->op == Op::Drop && dn->src.size() == 1u && dn->src[0] == callId) {
            dropCallId = dn->nodeId; break;
          }
        }
        if (dropCallId == kNoUOp) continue;
      } else if (useCounts[callId] != 1u) {
        continue;
      }
    }

    if (!hasCleanTrailingGap(fg, rn, callStmtIdx, callId,
                             [&](UOpId sid) { return sid == combId || sid == dropCallId; })) continue;
    if (fnKind && *fnKind != *kindOpt) return false;
    fnKind = *kindOpt;
    arms.push_back(AccumArm{rn.rgnId, callId, combId, stepId, dropCallId});
  }
  if (arms.empty() || !fnKind) return false;

  const AccumDesc &desc = kAccumOps[*fnKind];
  const bool big = desc.isBig;
  const StateLoopInfo lp = wrapFnBodyInStateLoop(
      fg, fg.retTy, big ? OwnershipMode::Owned : OwnershipMode::Borrow, Op::Const,
      ArgPayload::makeConst(accumIdentityConst(desc, fg.retTy)), false);
  std::vector<uint8_t> removedNodes(static_cast<size_t>(maxNodeId(fg)) + 16u, 0u);

  for (const AccumArm &arm : arms) {
    std::vector<UOpId> callArgs;
    if (const UOpNode *c = fg.findNode(arm.callId)) callArgs = c->src;
    if (arm.callId >= removedNodes.size()) removedNodes.resize(arm.callId + 1u, 0u);
    removedNodes[arm.callId] = 1u;
    if (UOpNode *combNd = fg.findNode(arm.combId)) combNd->src = {lp.loopStateId, arm.stepId};
    if (big) {
      if (arm.dropCallId != kNoUOp) {
        if (UOpNode *dn = fg.findNode(arm.dropCallId)) dn->src = {lp.loopStateId};
      } else {
        const UOpId dropAcc = appendNode(fg, Op::Drop, NF_NONE, Ty::unit(), arm.rgnId,
                                         {lp.loopStateId}, ArgPayload::makeDrop(DropKind::Full));
        if (RegionNode *arn = fg.findRegion(arm.rgnId)) {
          if (auto cPos = findStmtIndex(*arn, arm.combId))
            arn->stmts.insert(arn->stmts.begin() + static_cast<std::ptrdiff_t>(*cPos + 1u), dropAcc);
          else arn->stmts.push_back(dropAcc);
        }
      }
    }
    if (RegionNode *arn = fg.findRegion(arm.rgnId)) {
      if (auto pos = findStmtIndex(*arn, arm.callId)) arn->stmts.erase(arn->stmts.begin() + static_cast<std::ptrdiff_t>(*pos));
      rewriteTermToJump(fg, arn->term, arm.combId, callArgs, lp.loopR);
    }
  }

  rewriteStateLoopExits(
      fg, lp,
      [&](RegionId rid) { return std::any_of(arms.begin(), arms.end(), [&](const AccumArm &a) { return a.rgnId == rid; }); },
      [&](size_t ri, RegionId rid, UOpId val, bool fromCall) {
        const UOpId finalId = emitAccumCombine(fg, desc, fg.retTy, rid, lp.loopStateId, val);
        if (big) {
          fg.regions[ri].stmts.push_back(finalId);
          fg.regions[ri].stmts.push_back(appendNode(fg, Op::Drop, NF_NONE, Ty::unit(), rid, {lp.loopStateId}, ArgPayload::makeDrop(DropKind::Full)));
          if (fromCall || (fg.findNode(val) != nullptr && fg.findNode(val)->op != Op::Const)) {
            fg.regions[ri].stmts.push_back(appendNode(fg, Op::Drop, NF_NONE, Ty::unit(), rid, {val}, ArgPayload::makeDrop(DropKind::Full)));
          }
        }
        return finalId;
      });
  compactFnGraph(fg, removedNodes);
  return true;
}

} // namespace idr::tail
