// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Internal structures and helpers shared between Opt/DefuncCollect.cpp and Opt/DefuncLower.cpp.
#ifndef IDR_OPT_DEFUNC_INTERNAL_H
#define IDR_OPT_DEFUNC_INTERNAL_H

#include "Defunc.h"
#include "Opt/GraphUtil.h"

#include <string>

namespace idr::defunc {

using namespace idr::gu;

struct LambdaSite {
  uint32_t fnIdx = 0u, closId = 0u, depth = 0u, ctorId = 0u, liftedFnIdx = 0u;
  UOpId lamNodeId = 0u;
  RegionId bodyRgn = kNoRegion;
  std::string liftedName;
  std::vector<Ty> argTys, capTys;
  Ty retTy = Ty::unit();
  bool hasRetTy = false;
};

struct ClosFamily {
  uint32_t closId = 0u, sumId = 0u, dispatchFnIdx = 0u;
  std::string dispatchName;
  std::vector<Ty> argTys;
  Ty retTy = Ty::unit();
  bool hasArgTys = false, hasRetTy = false;
  std::vector<size_t> lambdaIndices;
};

struct DefuncPlan {
  size_t origFnCount = 0u;
  bool hasAnyApply = false;
  std::vector<LambdaSite> allLambdas;
  std::unordered_map<uint32_t, ClosFamily> familiesById;
  std::vector<uint32_t> sortedClosIds;
  std::unordered_map<uint32_t, uint32_t> closToSum;
};

Ty rewriteClosureTy(const Ty &root, const std::unordered_map<uint32_t, uint32_t> &closToSum);
DefuncPlan collectAndAllocateClosureSums(UIRModule &mod, DefuncStats &stats);

} // namespace idr::defunc

#endif // IDR_OPT_DEFUNC_INTERNAL_H
