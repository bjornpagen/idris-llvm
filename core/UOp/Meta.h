// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Single-source op/enum metadata queries and typing predicates.
#ifndef IDR_UOP_META_H
#define IDR_UOP_META_H

#include "UOp/Graph.h"

#include <span>
#include <string_view>

namespace idr {

std::string_view opName(Op op);
std::string_view aluOpName(AluOp op);
std::string_view castOpName(CastOp op);
std::string_view guardKindName(GuardKind gk);
std::string_view crashCauseName(CrashCause cc);
std::string_view axisKindName(AxisKind ax);
std::string_view acOpName(AcOp ac);
std::string_view regionKindName(RegionKind rk);
std::string_view ownershipName(OwnershipMode m);
std::string_view memoModeName(MemoMode m);
std::string_view allocKindName(AllocKind ak);
std::string_view loadModeName(LoadMode lm);
std::string_view storeModeName(StoreMode sm);
std::string_view dropKindName(DropKind dk);
std::string_view frameKindName(FrameKind fk);

OpRole opRole(Op op);
ArgTag opExpectedArg(Op op);
bool opCanHashCons(Op op);
bool opAllocates(Op op);
bool opReadsMutable(Op op);
bool opWritesMemory(Op op);
bool opMayHaveEffect(Op op);
bool gpuOpAllowed(Op op);
bool allowedInPhase(Phase ph, Op op);
uint32_t aluArity(AluOp op);
bool aluRequiresNonZero(AluOp op);
bool aluTypesOk(AluOp op, std::span<const Ty> srcTys, const Ty &retTy);
bool castTypesOk(CastOp op, const Ty &srcTy, const Ty &dstTy);
bool guardTypesOk(GuardKind gk, std::span<const Ty> srcTys, const Ty &retTy);
std::vector<std::vector<uint32_t>> computeTarjanSccs(const std::vector<std::vector<uint32_t>> &adj);

} // namespace idr

#endif // IDR_UOP_META_H
