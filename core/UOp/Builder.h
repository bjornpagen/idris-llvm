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
  UOpId emitConst(ConstVal cv, std::optional<Ty> explicitTy = std::nullopt);
  UOpId emitAlu(AluOp op, Ty resTy, std::vector<UOpId> src);
  UOpId emitCast(CastOp op, Ty dstTy, UOpId src);
  UOpId emitWhere(Ty ty, UOpId cond, UOpId tVal, UOpId fVal);
  UOpId emitField(uint32_t sumId, uint32_t ctorId, uint32_t fieldIdx, Ty fTy, UOpId cell);
  UOpId emitTag(UOpId cell);

  UOpId emitStmt(Op op, Ty ty, std::vector<UOpId> src, ArgPayload arg, uint16_t flags = 0);
  UOpId emitTerm(Op op, std::vector<UOpId> src, ArgPayload arg, uint16_t flags = 0);

  void barrierHeapReads();
  FnGraph finish(UOpId rootTerm);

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
};

} // namespace idr

#endif // IDR_UOP_BUILDER_H
