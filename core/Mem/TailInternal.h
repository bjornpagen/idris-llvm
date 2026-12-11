// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Internal graph, loop-wrapping, and frame-cycle helpers shared across
// Mem/{TailPromote,Trmc,AccumLoop,FrameCycles,FrameTransform}.cpp.
#ifndef IDR_MEM_TAIL_INTERNAL_H
#define IDR_MEM_TAIL_INTERNAL_H

#include "Opt/GraphUtil.h"
#include "Tail.h"

#include <string>

namespace idr::tail {

using namespace idr::gu;

constexpr uint32_t kWordBytes = 8u;
inline bool isInsideLoop(const FnGraph &fg, RegionId r) {
  return anyRegionAnc(fg, r, false, [](const RegionNode &rn) { return rn.kind == RegionKind::Loop; });
}
inline void compactFnGraph(FnGraph &fg, const std::vector<uint8_t> &removedNodes) {
  compactFnGraphPred(fg, [&](UOpId id) { return !(id < removedNodes.size() && removedNodes[id] != 0u); }, [](RegionId) { return true; }, true);
}

struct StateLoopInfo { RegionId newRootR = kNoRegion, loopR = kNoRegion; UOpId initStateId = kNoUOp, loopStateId = kNoUOp; };
struct SccMember {
  size_t fnIdx = 0u;
  std::string origName, frName;
  std::vector<FnParam> origParams;
  Ty origRetTy;
  std::optional<std::pair<Ty, ConstVal>> loopInit;
};
struct ContRec {
  uint32_t tag = 0u;
  Ty retTy;
  uint32_t frameBytes = 0u;
  std::vector<std::pair<uint32_t, Ty>> fields;
  std::string contName;
  size_t contFnIdx = SIZE_MAX;
};

std::vector<UOpId> collectUnsafeDropTargets(const FnGraph &fg, const UOpNode &callNd);
bool isSafeReorderedStmt(const UOpNode *mid, const std::vector<UOpId> &unsafeDrops);
template <class SkipFn>
bool hasCleanTrailingGap(const FnGraph &fg, const RegionNode &rn, size_t callStmtIdx, UOpId callId, SkipFn &&skip) {
  const UOpNode *callNd = fg.findNode(callId);
  if (!callNd) return false;
  const std::vector<UOpId> unsafe = collectUnsafeDropTargets(fg, *callNd);
  for (size_t si = callStmtIdx + 1u; si < rn.stmts.size(); ++si)
    if (!skip(rn.stmts[si]) && !isSafeReorderedStmt(fg.findNode(rn.stmts[si]), unsafe)) return false;
  return true;
}
bool hasLoopBlockingOps(const FnGraph &fg);
StateLoopInfo wrapFnBodyInStateLoop(FnGraph &fg, const Ty &stateTy, OwnershipMode stateMode, Op initOp, ArgPayload initArg, bool addInitStmt);
void rewriteTermToJump(FnGraph &fg, UOpId termId, UOpId stateVal, const std::vector<UOpId> &args, RegionId loopR);

template <class SkipFn, class FinishFn>
void rewriteStateLoopExits(FnGraph &fg, const StateLoopInfo &lp, SkipFn &&skipRgn, FinishFn &&finishVal) {
  for (size_t ri = 0u, totalRgns = fg.regions.size(); ri < totalRgns; ++ri) {
    const RegionId rid = fg.regions[ri].rgnId;
    if (rid == lp.newRootR || skipRgn(rid) || !isFnReturningRegion(fg, rid)) continue;
    const UOpId termId = fg.regions[ri].term; const UOpNode *tc = fg.findNode(termId);
    if (!tc) continue;
    if (tc->op == Op::Return && tc->src.size() == 1u) {
      const UOpId res = finishVal(ri, rid, tc->src[0], false);
      if (UOpNode *tn = fg.findNode(termId)) tn->src = {res};
    } else if (tc->op == Op::TailCall) {
      const std::vector<UOpId> tcSrc = tc->src; const ArgPayload tcArg = tc->arg;
      if (tcArg.name == fg.fnName && tcSrc.size() == fg.params.size()) rewriteTermToJump(fg, termId, lp.loopStateId, tcSrc, lp.loopR);
      else {
        const UOpId callId = appendFreshNode(fg, Op::Call, fg.retTy, rid, tcSrc, tcArg);
        fg.regions[ri].stmts.push_back(callId);
        const UOpId res = finishVal(ri, rid, callId, true);
        if (UOpNode *tn = fg.findNode(termId)) *tn = UOpNode{termId, Op::Return, NF_NONE, Ty::unit(), rid, {res}, ArgPayload::none()};
      }
    }
  }
}

FnGraph makeFrameFn(std::string name, Ty retTy);
UOpId addFrameFnParam(FnGraph &fg, const Ty &ty, OwnershipMode mode);
UOpId emitConstI64(FnGraph &fg, RegionId r, int64_t val);
UOpId emitConstUnit(FnGraph &fg, RegionId r);
UOpId emitFrameOp(FnGraph &fg, RegionId r, Ty ty, FrameKind fk, uint32_t arg, std::vector<UOpId> src, std::vector<UOpId> *stmts = nullptr);
UOpId emitSubI64(FnGraph &fg, RegionId r, UOpId lhs, uint32_t imm);
UOpId emitFrameTailCall(FnGraph &fg, RegionId r, std::vector<UOpId> args, const std::string &callee);
bool splitCyclicCallSite(UIRModule &mod, size_t fIdx, uint32_t sccId, const std::vector<SccMember> &members,
                         const std::unordered_map<std::string, size_t> &memberByName, const LayoutTable &layouts,
                         std::vector<Ty> &retTys, std::vector<ContRec> &conts, uint32_t &nextTag,
                         std::vector<size_t> &worklist, TailStats &stats);

std::vector<uint8_t> computeMultiFnSccMask(const UIRModule &mod);
bool lowerTrmcInFn(const UIRModule &mod, FnGraph &fg, const LayoutTable &layouts);
bool lowerAccumInFn(FnGraph &fg);
void runFrameCyclePlanning(UIRModule &mod, const LayoutTable &layouts, TailStats &stats);

} // namespace idr::tail

#endif // IDR_MEM_TAIL_INTERNAL_H
