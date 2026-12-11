// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Scoped pure hash-consing builder with causal heap-read anchoring and barrier eviction.

#include "UOp/Builder.h"
#include "UOp/Internal.h"

#include <utility>

namespace idr {

FnBuilder::FnBuilder(std::string fnName, std::vector<FnParam> params, Ty retTy) {
  fn.fnName = std::move(fnName); fn.params = std::move(params); fn.retTy = std::move(retTy);
  fn.root = pushRegion(std::nullopt, RegionKind::FnBody, fn.params, &rootParamIds);
}

UOpId FnBuilder::allocRaw(Op op, uint16_t flags, Ty ty, RegionId home, std::vector<UOpId> src, ArgPayload arg) {
  const auto id = static_cast<UOpId>(fn.nodes.size());
  fn.nodes.push_back({id, op, flags, std::move(ty), home, std::move(src), std::move(arg)});
  return id;
}

RegionId FnBuilder::pushRegion(std::optional<RegionId> parent, RegionKind kind, std::span<const FnParam> params,
                               std::vector<UOpId> *outParamIds) {
  const auto rid = static_cast<RegionId>(fn.regions.size());
  fn.regions.push_back(RegionNode{rid, parent, kind, {}, {}, kNoUOp});
  rgnStack.push_back(rid); pureScopes.emplace_back(); curRgn = rid;
  if (outParamIds) outParamIds->clear();
  for (uint32_t i = 0; i < static_cast<uint32_t>(params.size()); ++i) {
    const UOpId pid = allocRaw(Op::Param, 0, params[i].ty, rid, {}, ArgPayload::makeParamSlot(i, params[i].mode));
    fn.regions[rid].params.push_back(pid);
    if (outParamIds) outParamIds->push_back(pid);
  }
  return rid;
}

RegionId FnBuilder::enterSubRegion(RegionKind kind, std::span<const FnParam> params, std::vector<UOpId> *outParamIds) {
  return pushRegion(curRgn, kind, params, outParamIds);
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

} // namespace idr
