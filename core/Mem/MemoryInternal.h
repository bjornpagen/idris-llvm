// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Internal ownership classification and helpers shared across Mem/{StaticPromote,BorrowInfer,PerceusLive,Perceus,Reuse}.cpp.
#ifndef IDR_MEM_MEMORY_INTERNAL_H
#define IDR_MEM_MEMORY_INTERNAL_H

#include "Memory.h"
#include "Opt/GraphUtil.h"
#include "Props.h"

namespace idr::mem {

using namespace idr::gu;
using FnNameMap = std::unordered_map<std::string_view, size_t>;

constexpr bool isStrictlyLinearTy(const Ty &t) { return t.tag == TyTag::TReuseTok || t.tag == TyTag::THolePtr || t.tag == TyTag::TBuilder; }
constexpr bool isPerceusTrackedTy(const Ty &t) { return isManagedTy(t) && t.tag != TyTag::THolePtr && t.tag != TyTag::TReuseTok; }
constexpr DropKind dropKindForTy(const Ty &t) { return t.tag == TyTag::TReuseTok ? DropKind::MaybeToken : DropKind::Full; }

enum class ValOwnKind : uint8_t { Unmanaged = 0, Owned = 1, Borrowed = 2, BorrowedView = 3 };

inline bool isTrackedLayoutTy(const Ty &t, const LayoutTable &layouts) {
  if (!isPerceusTrackedTy(t)) return false;
  if (t.tag == TyTag::TSum) { const SumLayoutInfo *si = layouts.findSum(t.meta); return !si || si->maxCellBytes > 0u; }
  if (t.tag == TyTag::TProd) return std::any_of(t.elems.begin(), t.elems.end(), [&](const Ty &e) { return isTrackedLayoutTy(e, layouts); });
  return true;
}

inline ValOwnKind classifyValue(const UOpNode &nd, const LayoutTable &layouts) {
  if (!isTrackedLayoutTy(nd.ty, layouts) || nd.op == Op::Const) return ValOwnKind::Unmanaged;
  switch (nd.op) {
  case Op::Param: return static_cast<OwnershipMode>(nd.arg.sub) == OwnershipMode::Borrow ? ValOwnKind::Borrowed : ValOwnKind::Owned;
  case Op::Con: case Op::Reuse: case Op::Reset: case Op::Alloc: case Op::ArrayBuild:
  case Op::MemoDelay: case Op::MemoForce: case Op::Exchange: case Op::StrConcat:
  case Op::StrWrite: case Op::Call: case Op::ExtCall: case Op::Apply: case Op::Lambda: return ValOwnKind::Owned;
  case Op::Hole: return static_cast<HoleKind>(nd.arg.sub) == HoleKind::Take ? ValOwnKind::Owned : ValOwnKind::Unmanaged;
  case Op::Cast: return nd.ty.tag == TyTag::TBig ? ValOwnKind::Owned : ValOwnKind::BorrowedView;
  case Op::Field: case Op::Load: case Op::ArrayIndex: case Op::ArrayView: case Op::Where:
  case Op::Guard: case Op::Reduce: case Op::FrameOp: return ValOwnKind::BorrowedView;
  default: return ValOwnKind::Unmanaged;
  }
}

inline void unionMask(std::vector<uint8_t> &dst, const std::vector<uint8_t> &src) {
  for (size_t i = 0u, n = std::min(dst.size(), src.size()); i < n; ++i) dst[i] |= src[i];
}

struct OperandRoles { std::vector<UOpId> consumed, borrowed; };

struct PerceusScope {
  uint32_t origNodeCap = 0u, rgnCap = 0u;
  std::vector<RegionId> scopeRgns;
  std::vector<uint8_t> inScope, promotedFieldOwned, isScheduled;
  std::vector<ValOwnKind> ownKind;
  std::vector<std::vector<UOpId>> viewContainers;
  std::vector<std::vector<uint8_t>> liveIn;

  void markLive(std::vector<uint8_t> &live, UOpId rootVal) const;
  void markRoles(std::vector<uint8_t> &live, const OperandRoles &roles) const;
  void unionChildMinusParams(const FnGraph &fg, std::vector<uint8_t> &live, RegionId childR) const;
  void stepBackwardStmt(const UIRModule &mod, const FnGraph &fg, const LayoutTable &layouts,
                        const FnNameMap &fnByName, std::vector<uint8_t> &live, UOpId sid) const;
  std::vector<uint8_t> computeTermLive(const UIRModule &mod, const FnGraph &fg, const LayoutTable &layouts,
                                       const FnNameMap &fnByName, const RegionNode &rn) const;
};

void anchorFloatingHeapReads(FnGraph &fg, const LayoutTable &layouts);
OperandRoles classifyNodeOperands(const UIRModule &mod, const FnGraph &fg, const LayoutTable &layouts,
                                  const FnNameMap &fnByName, const std::vector<uint8_t> &isScheduled, const UOpNode &nd);
PerceusScope analyzePerceusScope(const UIRModule &mod, const FnGraph &fg, const LayoutTable &layouts,
                                 RegionId scopeRoot, const FnNameMap &fnByName);
void runStaticPromotion(UIRModule &mod, const ModuleProps &props, MemoryStats &stats);
void runBorrowInference(UIRModule &mod, const LayoutTable &layouts, const FnNameMap &fnByName, MemoryStats &stats);
void runReusePairing(FnGraph &fg, const LayoutTable &layouts, MemoryStats &stats);
void checkUniquenessPromises(const UIRModule &mod, const FnNameMap &fnByName, MemoryStats &stats);

} // namespace idr::mem

#endif // IDR_MEM_MEMORY_INTERNAL_H
