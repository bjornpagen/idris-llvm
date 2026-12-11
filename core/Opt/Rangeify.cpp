// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Rangeify axis scheduling, CPU vector upcast promotion, GPU admissibility,
// and Metal/PTX kernel extraction over the closed UOp IR.

#include "Opt/ArraysInternal.h"

#include <algorithm>
#include <cctype>
#include <string>
#include <utility>
#include <vector>

namespace idr {

namespace {

using namespace idr::arr;

uint32_t scalarElemBytes(const Ty &t) {
  switch (t.tag) {
  case TyTag::TBool: return 1u;
  case TyTag::TInt: return widthBytes(t.width);
  case TyTag::TF16: case TyTag::TBF16: return 2u;
  case TyTag::TF32: case TyTag::TChar: return 4u;
  case TyTag::TArray: case TyTag::TLArray: return t.elems.empty() ? 4u : scalarElemBytes(t.elems[0]);
  default: return 8u;
  }
}
std::string sanitizeKernelName(std::string_view raw) {
  std::string out; out.reserve(raw.size() + 2u);
  for (size_t i = 0; i < raw.size(); ++i) {
    const unsigned char c = static_cast<unsigned char>(raw[i]);
    if (std::isalnum(c) != 0 || c == '_') { if (i == 0 && std::isdigit(c) != 0) out.push_back('k'); out.push_back(static_cast<char>(c)); }
    else out.push_back('_');
  }
  return out.empty() ? "idris_kernel" : out;
}
std::optional<uint32_t> traceRootParamSlot(const FnGraph &fg, UOpId cur) {
  for (size_t s = 0; s <= fg.nodes.size(); ++s) {
    const UOpNode *nd = fg.findNode(cur);
    if (!nd) return std::nullopt;
    if (nd->op == Op::Param && nd->home == fg.root && nd->arg.tag == ArgTag::ParamSlot) return nd->arg.a;
    if (nd->op == Op::ArrayView && !nd->src.empty()) cur = nd->src[0]; else return std::nullopt;
  }
  return std::nullopt;
}
bool hasInnerRange(const FnGraph &fg, RegionId rgnId) {
  return std::any_of(fg.nodes.begin(), fg.nodes.end(), [&](const UOpNode &n) { return n.op == Op::Range && n.home == rgnId; });
}
bool hasUnitStrideAccess(const FnGraph &fg, const UOpNode &rangeNd) {
  const RegionNode *body = fg.findRegion(rangeNd.arg.b);
  if (!body || body->params.empty()) return false;
  const UOpId idx = body->params[0];
  auto isUnit = [&](UOpId e) {
    if (e == idx) return true;
    const UOpNode *en = fg.findNode(e);
    return en && en->op == Op::Alu && static_cast<AluOp>(en->arg.sub) == AluOp::Add && en->src.size() == 2u && (en->src[0] == idx || en->src[1] == idx);
  };
  for (const UOpNode &n : fg.nodes)
    if (regionHasAncestor(fg, n.home, rangeNd.arg.b) &&
        (((n.op == Op::Load || n.op == Op::Store) && n.src.size() >= 2u && isUnit(n.src[1])) ||
         (n.op == Op::ArrayIndex && !n.src.empty() && isUnit(n.src.back())))) return true;
  return false;
}
bool isGemmReducePattern(const FnGraph &fg, const UOpNode &redNd) {
  if (redNd.op != Op::Reduce || static_cast<AcOp>(redNd.arg.sub) != AcOp::Add) return false;
  if ((redNd.flags & NF_TENSOR_MMA) != 0u) return true;
  if (rangeNestingDepth(fg, redNd) < 2u) return false;
  bool hasMul = false; uint32_t loads = 0;
  for (const UOpNode &n : fg.nodes) {
    if (!regionHasAncestor(fg, n.home, redNd.arg.b)) continue;
    if (n.op == Op::Alu) { const auto op = static_cast<AluOp>(n.arg.sub); if (op == AluOp::FMul || op == AluOp::Fma || op == AluOp::Mul) hasMul = true; }
    else if (n.op == Op::Load || n.op == Op::ArrayIndex) ++loads;
  }
  return hasMul && loads >= 2u;
}

void scheduleRangeifyAxes(FnGraph &fg, const HwTarget &target, ArraysResult &res) {
  if ((target.backend == BackendKind::Metal || target.backend == BackendKind::PTX) && isFnGpuAdmissible(fg)) {
    bool hasLocal = false, hasGemm = false; std::vector<RegionId> gemmHomes;
    for (const UOpNode &n : fg.nodes) {
      if (n.op == Op::Alloc && static_cast<AllocKind>(n.arg.sub) == AllocKind::Local) hasLocal = true;
      if ((n.flags & NF_TENSOR_MMA) != 0u || (n.op == Op::Range && static_cast<AxisKind>(n.arg.sub) == AxisKind::Tensor)) hasGemm = true;
      if (isGemmReducePattern(fg, n)) { hasGemm = true; gemmHomes.push_back(n.home); }
    }
    const bool canMma = hasGemm && target.mmaM > 0u && target.mmaN > 0u && target.mmaK > 0u;
    for (UOpNode &n : fg.nodes) {
      if (n.op == Op::Reduce) {
        n.flags = static_cast<uint16_t>(n.flags | NF_GPU_KERNEL);
        if (canMma && isGemmReducePattern(fg, n)) n.flags = static_cast<uint16_t>(n.flags | NF_TENSOR_MMA | (target.hasAsyncCopy ? NF_ASYNC_COPY : NF_NONE));
        ++res.rangeLoopsTiled;
      } else if (n.op == Op::Range) {
        const auto ax = static_cast<AxisKind>(n.arg.sub); const uint32_t d = rangeNestingDepth(fg, n);
        n.flags = static_cast<uint16_t>(n.flags | NF_GPU_KERNEL);
        if (canMma && std::any_of(gemmHomes.begin(), gemmHomes.end(), [&](RegionId r) { return regionHasAncestor(fg, r, n.arg.b); })) {
          if (ax == AxisKind::Loop) n.arg.sub = static_cast<uint8_t>(d == 0u ? AxisKind::Global : AxisKind::Tensor);
          n.flags = static_cast<uint16_t>(n.flags | NF_TENSOR_MMA);
        } else if (ax == AxisKind::Loop) {
          const auto ext = n.src.empty() ? std::nullopt : constInt64(fg, n.src[0]);
          const bool wf = d > 0u && ext && *ext > 0 && static_cast<uint64_t>(*ext) <= target.warpWidth && !hasInnerRange(fg, n.arg.b);
          n.arg.sub = static_cast<uint8_t>(d == 0u ? AxisKind::Global : (wf ? AxisKind::Warp : AxisKind::Local));
        }
        ++res.rangeLoopsTiled;
      } else if (target.hasAsyncCopy && (hasLocal || canMma) &&
                 (n.op == Op::Load || n.op == Op::ArrayIndex || (n.op == Op::Alloc && static_cast<AllocKind>(n.arg.sub) == AllocKind::Local)))
        n.flags = static_cast<uint16_t>(n.flags | NF_ASYNC_COPY);
    }
    return;
  }
  for (UOpNode &n : fg.nodes) {
    if (n.op == Op::Range) {
      const auto ax = static_cast<AxisKind>(n.arg.sub);
      if (ax == AxisKind::Loop && !hasInnerRange(fg, n.arg.b) && hasUnitStrideAccess(fg, n)) { n.arg.sub = static_cast<uint8_t>(AxisKind::Upcast); ++res.rangeLoopsTiled; }
      else if (ax == AxisKind::Upcast || ax == AxisKind::Unroll) ++res.rangeLoopsTiled;
    } else if (n.op == Op::Reduce) ++res.rangeLoopsTiled;
  }
}

void extractGpuKernel(const FnGraph &fg, const HwTarget &target, ArraysResult &res) {
  if (!isFnGpuAdmissible(fg)) return;
  GpuKernelSpec spec;
  bool hasKernelOp = false, hasReduce = false, hasAsyncOrLocal = false;
  uint32_t maxDepth = 0u, localBytes = 0u;
  std::optional<int64_t> ext0, ext1;
  std::vector<bool> paramWritten(fg.params.size(), false);
  for (const UOpNode &n : fg.nodes) {
    if ((n.flags & NF_GPU_KERNEL) != 0u) hasKernelOp = true;
    if ((n.flags & NF_TENSOR_MMA) != 0u) spec.usesTensorMma = true;
    if ((n.flags & NF_ASYNC_COPY) != 0u) hasAsyncOrLocal = true;
    if (n.op == Op::Range) {
      hasKernelOp = true; const auto ax = static_cast<AxisKind>(n.arg.sub);
      if (ax == AxisKind::Warp) spec.usesWarpReduce = true;
      if (ax == AxisKind::Tensor) spec.usesTensorMma = true;
      const uint32_t d = rangeNestingDepth(fg, n); maxDepth = std::max(maxDepth, d + 1u);
      if (d == 0u && !ext0 && !n.src.empty()) ext0 = constInt64(fg, n.src[0]);
      if (d == 1u && !ext1 && !n.src.empty()) ext1 = constInt64(fg, n.src[0]);
    } else if (n.op == Op::Reduce) {
      if (!hasReduce) spec.reduceOp = static_cast<AcOp>(n.arg.sub);
      hasKernelOp = hasReduce = spec.usesWarpReduce = true;
      if (isGemmReducePattern(fg, n)) spec.usesTensorMma = true;
    } else if (n.op == Op::Alloc && static_cast<AllocKind>(n.arg.sub) == AllocKind::Local) {
      hasAsyncOrLocal = true; int64_t cnt = 256;
      if (!n.src.empty()) if (auto c = constInt64(fg, n.src[0]); c && *c > 0) cnt = *c;
      const uint64_t b = static_cast<uint64_t>(cnt) * static_cast<uint64_t>(scalarElemBytes(n.ty));
      localBytes += b > 65536u ? 65536u : static_cast<uint32_t>(b);
    } else if (n.op == Op::Store && !n.src.empty()) {
      if (auto slot = traceRootParamSlot(fg, n.src[0]); slot && *slot < paramWritten.size()) paramWritten[*slot] = true;
    }
  }
  if (!hasKernelOp) return;
  spec.name = sanitizeKernelName(fg.fnName); spec.hostFnName = fg.fnName;
  spec.usesAsyncCopy = target.hasAsyncCopy && (hasAsyncOrLocal || spec.usesTensorMma);
  if (spec.usesTensorMma) {
    spec.mmaM = target.mmaM > 0u ? target.mmaM : (target.backend == BackendKind::PTX ? 16u : 8u);
    spec.mmaN = target.mmaN > 0u ? target.mmaN : 8u;
    spec.mmaK = target.mmaK > 0u ? target.mmaK : (target.backend == BackendKind::PTX ? 16u : 8u);
  }
  spec.sharedMemBytes = localBytes > 0u ? localBytes : ((spec.usesTensorMma || spec.usesWarpReduce) ? 4096u : 0u);
  if (target.sharedMemBytes > 0u && spec.sharedMemBytes > target.sharedMemBytes) spec.sharedMemBytes = target.sharedMemBytes;
  const uint32_t warp = target.warpWidth >= 32u ? target.warpWidth : 32u;
  if (spec.usesTensorMma) { spec.blockX = warp; spec.blockY = 1u; }
  else if (maxDepth >= 2u && !spec.usesWarpReduce) { spec.blockX = 16u; spec.blockY = 16u; }
  else { spec.blockX = warp * 8u; spec.blockY = 1u; }
  spec.blockZ = 1u;
  auto ceilDiv = [](int64_t n, uint32_t d) { return static_cast<uint32_t>((static_cast<uint64_t>(n) + d - 1u) / d); };
  if (spec.usesTensorMma) {
    if (ext0 && *ext0 > 0) spec.gridY = ceilDiv(*ext0, spec.mmaM > 0u ? spec.mmaM : 8u);
    if (ext1 && *ext1 > 0) spec.gridX = ceilDiv(*ext1, spec.mmaN > 0u ? spec.mmaN : 8u);
  } else {
    if (ext0 && *ext0 > 0) spec.gridX = ceilDiv(*ext0, spec.blockX);
    if (ext1 && *ext1 > 0) spec.gridY = ceilDiv(*ext1, spec.blockY);
  }
  for (size_t i = 0; i < fg.params.size(); ++i) {
    const bool isOut = (fg.params[i].ty.tag == TyTag::TArray || fg.params[i].ty.tag == TyTag::TLArray) && paramWritten[i];
    spec.params.push_back(GpuKernelParam{"p" + std::to_string(i), fg.params[i].ty, isOut, !isOut});
  }
  spec.body = fg; res.gpuKernels.push_back(std::move(spec)); ++res.gpuKernelsExtracted;
}

} // namespace

bool isFnGpuAdmissible(const FnGraph &fg) {
  if (fg.nodes.empty() || fg.regions.empty() || !isGpuParamTy(fg.retTy)) return false;
  for (const FnParam &p : fg.params) if (!isGpuParamTy(p.ty)) return false;
  for (const UOpNode &n : fg.nodes)
    if (!gpuOpAllowed(n.op) || !isGpuParamTy(n.ty) || (n.op == Op::Const && !isGpuScalarTy(n.ty)) ||
        (n.op == Op::Alloc && static_cast<AllocKind>(n.arg.sub) != AllocKind::Local)) return false;
  return true;
}

ArraysResult runArraysAndRangeify(UIRModule &mod, const HwTarget &target) {
  ArraysResult res;
  for (FnGraph &fg : mod.fns) {
    while (arr::fuseOnePullArray(fg, res)) {}
    while (arr::lowerOneArrayBuild(fg, res)) {}
    arr::verifyLinearMoves(fg, res);
    scheduleRangeifyAxes(fg, target, res);
    extractGpuKernel(fg, target, res);
  }
  return res;
}

} // namespace idr
