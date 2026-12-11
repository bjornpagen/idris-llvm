// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Scoped pure hash-consing builder with causal heap-read anchoring.
#ifndef IDR_UOP_BUILDER_H
#define IDR_UOP_BUILDER_H

#include "UOp/Graph.h"

#include <optional>
#include <span>
#include <string>
#include <vector>

namespace idr {

class FnBuilder {
public:
  explicit FnBuilder(std::string fnName, std::vector<FnParam> params, Ty retTy);

  RegionId rootRegion() const { return fn.root; }
  RegionId currentRegion() const { return curRgn; }

  RegionId enterSubRegion(RegionKind kind, std::span<const FnParam> params,
                          std::vector<UOpId> *outParamIds = nullptr);
  void finishSubRegion(UOpId terminator);

  UOpId emitPure(Op op, Ty ty, std::vector<UOpId> src, ArgPayload arg, uint16_t flags = 0);
  UOpId emitConst(ConstVal cv, std::optional<Ty> explicitTy = std::nullopt) {
    Ty t = explicitTy ? std::move(*explicitTy) : cv.typeOf();
    return emitPure(Op::Const, std::move(t), {}, ArgPayload::makeConst(std::move(cv)));
  }
  UOpId emitAlu(AluOp op, Ty resTy, std::vector<UOpId> src) { return emitPure(Op::Alu, std::move(resTy), std::move(src), ArgPayload::makeAlu(op)); }
  UOpId emitCast(CastOp op, Ty dstTy, UOpId src) { return emitPure(Op::Cast, std::move(dstTy), {src}, ArgPayload::makeCast(op)); }
  UOpId emitWhere(Ty ty, UOpId cond, UOpId tVal, UOpId fVal) { return emitPure(Op::Where, std::move(ty), {cond, tVal, fVal}, ArgPayload::none()); }
  UOpId emitField(uint32_t sumId, uint32_t ctorId, uint32_t fieldIdx, Ty fTy, UOpId cell) {
    return emitPure(Op::Field, std::move(fTy), {cell}, ArgPayload::makeField(sumId, ctorId, fieldIdx));
  }
  UOpId emitTag(UOpId cell) { return emitPure(Op::Tag, Ty::u32(), {cell}, ArgPayload::none()); }

  UOpId emitStmt(Op op, Ty ty, std::vector<UOpId> src, ArgPayload arg, uint16_t flags = 0);
  UOpId emitTerm(Op op, std::vector<UOpId> src, ArgPayload arg, uint16_t flags = 0) {
    return allocRaw(op, flags, Ty::unit(), curRgn, std::move(src), std::move(arg));
  }

  void barrierHeapReads();
  FnGraph finish(UOpId rootTerm) { fn.regions[fn.root].term = rootTerm; return std::move(fn); }

  const std::vector<UOpId> &rootParams() const { return rootParamIds; }
  FnGraph &graph() { return fn; }
  const FnGraph &graph() const { return fn; }

private:
  struct ScopeEntry {
    Op op;
    Ty ty;
    std::vector<UOpId> src;
    ArgPayload arg;
    UOpId id;
  };
  FnGraph fn;
  RegionId curRgn = 0;
  std::vector<RegionId> rgnStack;
  std::vector<std::vector<ScopeEntry>> pureScopes;
  std::vector<UOpId> rootParamIds;

  UOpId allocRaw(Op op, uint16_t flags, Ty ty, RegionId home, std::vector<UOpId> src,
                 ArgPayload arg);
  RegionId pushRegion(std::optional<RegionId> parent, RegionKind kind,
                      std::span<const FnParam> params, std::vector<UOpId> *outParamIds);
};

} // namespace idr

#endif // IDR_UOP_BUILDER_H
