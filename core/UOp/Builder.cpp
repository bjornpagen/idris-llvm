// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Scoped pure hash-consing builder with causal heap-read anchoring and barrier eviction.

#include "UOp/Builder.h"
#include "UOp/Internal.h"

#include <utility>

namespace idr {

FnBuilder::FnBuilder(std::string fnName, std::vector<FnParam> params, Ty retTy) {
  fn.fnName = std::move(fnName); fn.params = std::move(params); fn.retTy = std::move(retTy);
  fn.root = 0; curRgn = 0;
  fn.regions.push_back(RegionNode{0, std::nullopt, RegionKind::FnBody, {}, {}, kNoUOp});
  rgnStack.push_back(0); pureScopes.emplace_back();
  for (uint32_t i = 0; i < static_cast<uint32_t>(fn.params.size()); ++i) {
    const UOpId pid = allocRaw(Op::Param, 0, fn.params[i].ty, 0, {}, ArgPayload::makeParamSlot(i, fn.params[i].mode));
    fn.regions[0].params.push_back(pid);
    rootParamIds.push_back(pid);
  }
}

UOpId FnBuilder::allocRaw(Op op, uint16_t flags, Ty ty, RegionId home, std::vector<UOpId> src, ArgPayload arg) {
  const auto id = static_cast<UOpId>(fn.nodes.size());
  fn.nodes.push_back({id, op, flags, std::move(ty), home, std::move(src), std::move(arg)});
  return id;
}

RegionId FnBuilder::enterSubRegion(RegionKind kind, std::span<const FnParam> params, std::vector<UOpId> *outParamIds) {
  const auto rid = static_cast<RegionId>(fn.regions.size());
  fn.regions.push_back(RegionNode{rid, curRgn, kind, {}, {}, kNoUOp});
  rgnStack.push_back(rid); pureScopes.emplace_back(); curRgn = rid;
  if (outParamIds) outParamIds->clear();
  for (uint32_t i = 0; i < static_cast<uint32_t>(params.size()); ++i) {
    const UOpId pid = allocRaw(Op::Param, 0, params[i].ty, rid, {}, ArgPayload::makeParamSlot(i, params[i].mode));
    fn.regions[rid].params.push_back(pid);
    if (outParamIds) outParamIds->push_back(pid);
  }
  return rid;
}

void FnBuilder::finishSubRegion(UOpId terminator) {
  fn.regions[curRgn].term = terminator;
  if (rgnStack.size() > 1) { rgnStack.pop_back(); pureScopes.pop_back(); curRgn = rgnStack.back(); }
}

UOpId FnBuilder::emitPure(Op op, Ty ty, std::vector<UOpId> src, ArgPayload arg, uint16_t flags) {
  bool hashable = opCanHashCons(op);
  if (!hashable && op == Op::ExtCall && arg.tag == ArgTag::ExtSym) {
    if (const ExtSym *sym = resolveExtSym(arg)) hashable = sym->canHashCons();
  }
  if (!hashable) return emitStmt(op, std::move(ty), std::move(src), std::move(arg), flags);
  if (flags == 0) {
    for (size_t d = pureScopes.size(); d > 0; --d) {
      for (const auto &e : pureScopes[d - 1]) if (e.op == op && e.ty == ty && e.src == src && e.arg == arg) return e.id;
      if (detail::isIsolatedRegionKind(fn.regions[rgnStack[d - 1]].kind)) break;
    }
  }
  const UOpId id = allocRaw(op, flags, ty, curRgn, src, arg);
  if (flags == 0) pureScopes.back().push_back({op, std::move(ty), std::move(src), std::move(arg), id});
  if (detail::isHeapReadOp(op)) fn.regions[curRgn].stmts.push_back(id);
  return id;
}

UOpId FnBuilder::emitConst(ConstVal cv, std::optional<Ty> explicitTy) {
  Ty t = explicitTy ? std::move(*explicitTy) : cv.typeOf();
  return emitPure(Op::Const, std::move(t), {}, ArgPayload::makeConst(std::move(cv)));
}
UOpId FnBuilder::emitAlu(AluOp op, Ty resTy, std::vector<UOpId> src) { return emitPure(Op::Alu, std::move(resTy), std::move(src), ArgPayload::makeAlu(op)); }
UOpId FnBuilder::emitCast(CastOp op, Ty dstTy, UOpId src) { return emitPure(Op::Cast, std::move(dstTy), {src}, ArgPayload::makeCast(op)); }
UOpId FnBuilder::emitWhere(Ty ty, UOpId cond, UOpId tVal, UOpId fVal) { return emitPure(Op::Where, std::move(ty), {cond, tVal, fVal}, ArgPayload::none()); }
UOpId FnBuilder::emitField(uint32_t sumId, uint32_t ctorId, uint32_t fieldIdx, Ty fTy, UOpId cell) {
  return emitPure(Op::Field, std::move(fTy), {cell}, ArgPayload::makeField(sumId, ctorId, fieldIdx));
}
UOpId FnBuilder::emitTag(UOpId cell) { return emitPure(Op::Tag, Ty::u32(), {cell}, ArgPayload::none()); }

void FnBuilder::barrierHeapReads() {
  for (auto &layer : pureScopes) std::erase_if(layer, [](const ScopeEntry &e) { return detail::isHeapReadOp(e.op); });
}

UOpId FnBuilder::emitStmt(Op op, Ty ty, std::vector<UOpId> src, ArgPayload arg, uint16_t flags) {
  bool barrier = opWritesMemory(op) || op == Op::Apply;
  if (op == Op::ExtCall && arg.tag == ArgTag::ExtSym) {
    if (const ExtSym *sym = resolveExtSym(arg)) barrier = (sym->mem == MemEffect::MemWrite || sym->writesRc);
  } else if (op == Op::Hole && arg.tag == ArgTag::Hole) {
    barrier = (static_cast<HoleKind>(arg.sub) == HoleKind::Fill);
  }
  if (barrier) barrierHeapReads();
  const UOpId id = allocRaw(op, flags, std::move(ty), curRgn, std::move(src), std::move(arg));
  fn.regions[curRgn].stmts.push_back(id);
  return id;
}

UOpId FnBuilder::emitTerm(Op op, std::vector<UOpId> src, ArgPayload arg, uint16_t flags) {
  return allocRaw(op, flags, Ty::unit(), curRgn, std::move(src), std::move(arg));
}
FnGraph FnBuilder::finish(UOpId rootTerm) { fn.regions[fn.root].term = rootTerm; return std::move(fn); }

} // namespace idr
