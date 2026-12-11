// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Single-source op/enum metadata queries and typing predicates.
#ifndef IDR_UOP_META_H
#define IDR_UOP_META_H

#include "UOp/Graph.h"

#include <string_view>

namespace idr {

std::string_view opName(Op op);
OpRole opRole(Op op);
ArgTag opExpectedArg(Op op);
bool opWritesMemory(Op op);
bool gpuOpAllowed(Op op);
bool allowedInPhase(Phase ph, Op op);

inline bool opCanHashCons(Op op) { return opRole(op) == OpRole::RolePure; }
inline bool opMayHaveEffect(Op op) {
  return static_cast<uint8_t>(opRole(op)) >= static_cast<uint8_t>(OpRole::RoleStmt);
}

std::vector<std::vector<uint32_t>> computeTarjanSccs(const std::vector<std::vector<uint32_t>> &adj);

} // namespace idr

#endif // IDR_UOP_META_H
