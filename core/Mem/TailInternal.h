// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Internal graph, loop-wrapping, and frame-cycle helpers shared across
// Mem/{TailPromote,Trmc,AccumLoop,FrameCycles,FrameTransform}.cpp.
#ifndef IDR_MEM_TAIL_INTERNAL_H
#define IDR_MEM_TAIL_INTERNAL_H

#include "Tail.h"

#include <algorithm>
#include <cstdint>
#include <optional>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

namespace idr::tail {

constexpr uint32_t kWordBytes = 8u;
constexpr uint32_t alignUp(uint32_t v, uint32_t a) { return (a <= 1u || v % a == 0u) ? v : (v + (a - (v % a))); }
inline uint32_t maxNodeId(const FnGraph &fg) { uint32_t m = 0u; for (const auto &n : fg.nodes) m = std::max(m, n.nodeId); return m; }
inline uint32_t maxRegionId(const FnGraph &fg) { uint32_t m = 0u; for (const auto &r : fg.regions) m = std::max(m, r.rgnId); return m; }
constexpr bool isValueSubRegion(RegionKind rk) {
  return rk == RegionKind::Lambda || rk == RegionKind::Memo || rk == RegionKind::ArrayBody ||
         rk == RegionKind::RangeBody || rk == RegionKind::ReduceBody || rk == RegionKind::UpdateBody;
}
inline std::optional<size_t> findStmtIndex(const RegionNode &rn, UOpId id) {
  for (size_t i = 0u; i < rn.stmts.size(); ++i) if (rn.stmts[i] == id) return i;
  return std::nullopt;
}
inline UOpId appendNode(FnGraph &fg, Op op, uint16_t flags, Ty ty, RegionId home,
                        std::vector<UOpId> src, ArgPayload arg) {
  const UOpId id = fg.nodes.empty() ? 0u : (maxNodeId(fg) + 1u);
  fg.nodes.push_back({id, op, flags, std::move(ty), home, std::move(src), std::move(arg)});
  return id;
}

template <class Arg, class F>
void forEachArgRegion(Arg &arg, F &&fn) {
  switch (arg.tag) {
  case ArgTag::Region: case ArgTag::Jump: case ArgTag::Lambda: case ArgTag::MemoDelay:
  case ArgTag::ArrayBuild: case ArgTag::Range: case ArgTag::Reduce: case ArgTag::ArrayUpdate: fn(arg.b); break;
  case ArgTag::Wait: fn(arg.b); fn(arg.c); break;
  case ArgTag::Switch: for (auto &arm : arg.switchArms) fn(arm.target); fn(arg.b); break;
  default: break;
  }
}

template <class F>
bool anyRegionAnc(const FnGraph &fg, RegionId cur, F &&pred) {
  for (size_t s = 0u, lim = fg.regions.size() + 1u; s < lim; ++s) {
    const RegionNode *rn = fg.findRegion(cur);
    if (!rn) return false;
    if (pred(*rn)) return true;
    if (!rn->parent) return false;
    cur = *rn->parent;
  }
  return false;
}
inline bool isDescendantOf(const FnGraph &fg, RegionId r, RegionId anc) {
  return anyRegionAnc(fg, r, [&](const RegionNode &rn) { return rn.rgnId == anc; });
}
inline bool isInsideLoop(const FnGraph &fg, RegionId r) {
  return anyRegionAnc(fg, r, [&](const RegionNode &rn) { return rn.kind == RegionKind::Loop; });
}

struct StateLoopInfo { RegionId newRootR = kNoRegion, loopR = kNoRegion; UOpId initStateId = kNoUOp, loopStateId = kNoUOp; };
struct SccMember { size_t fnIdx = 0u; std::string origName, frName; std::vector<FnParam> origParams; Ty origRetTy; };
struct ContRec { uint32_t tag = 0u; Ty retTy; uint32_t frameBytes = 0u; std::vector<std::pair<uint32_t, Ty>> fields; std::string contName; };

void remapArgRegions(ArgPayload &arg, const std::vector<RegionId> &rgnMap);
bool isFnReturningRegion(const FnGraph &fg, RegionId r);
std::vector<uint32_t> computeUseCounts(const FnGraph &fg);
void compactFnGraph(FnGraph &fg, const std::vector<uint8_t> &removedNodes);
std::vector<UOpId> collectUnsafeDropTargets(const FnGraph &fg, const UOpNode &callNd);
bool isSafeReorderedStmt(const UOpNode *mid, const std::vector<UOpId> &unsafeDrops);
template <class SkipFn>
bool hasCleanTrailingGap(const FnGraph &fg, const RegionNode &rn, size_t callStmtIdx, UOpId callId, SkipFn &&skip) {
  const UOpNode *callNd = fg.findNode(callId);
  if (!callNd) return false;
  const std::vector<UOpId> unsafe = collectUnsafeDropTargets(fg, *callNd);
  for (size_t si = callStmtIdx + 1u; si < rn.stmts.size(); ++si) {
    if (!skip(rn.stmts[si]) && !isSafeReorderedStmt(fg.findNode(rn.stmts[si]), unsafe)) return false;
  }
  return true;
}
bool hasLoopBlockingOps(const FnGraph &fg);
StateLoopInfo wrapFnBodyInStateLoop(FnGraph &fg, const Ty &stateTy, OwnershipMode stateMode,
                                    Op initOp, ArgPayload initArg, bool addInitStmt);
void rewriteTermToJump(FnGraph &fg, UOpId termId, UOpId stateVal, const std::vector<UOpId> &args, RegionId loopR);

template <class SkipFn, class FinishFn>
void rewriteStateLoopExits(FnGraph &fg, const StateLoopInfo &lp, SkipFn &&skipRgn, FinishFn &&finishVal) {
  for (size_t ri = 0u, totalRgns = fg.regions.size(); ri < totalRgns; ++ri) {
    const RegionId rid = fg.regions[ri].rgnId;
    if (rid == lp.newRootR || skipRgn(rid) || !isFnReturningRegion(fg, rid)) continue;
    const UOpId termId = fg.regions[ri].term;
    const UOpNode *tc = fg.findNode(termId);
    if (!tc) continue;
    if (tc->op == Op::Return && tc->src.size() == 1u) {
      const UOpId res = finishVal(ri, rid, tc->src[0], false);
      if (UOpNode *tn = fg.findNode(termId)) tn->src = {res};
    } else if (tc->op == Op::TailCall) {
      const std::vector<UOpId> tcSrc = tc->src;
      const ArgPayload tcArg = tc->arg;
      if (tcArg.name == fg.fnName && tcSrc.size() == fg.params.size()) {
        rewriteTermToJump(fg, termId, lp.loopStateId, tcSrc, lp.loopR);
      } else {
        const UOpId callId = appendNode(fg, Op::Call, NF_NONE, fg.retTy, rid, tcSrc, tcArg);
        fg.regions[ri].stmts.push_back(callId);
        const UOpId res = finishVal(ri, rid, callId, true);
        if (UOpNode *tn = fg.findNode(termId)) {
          tn->op = Op::Return; tn->ty = Ty::unit(); tn->flags = NF_NONE; tn->src = {res}; tn->arg = ArgPayload::none();
        }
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
