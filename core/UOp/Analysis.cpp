// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Read-only backend analyses over canonical UIRM graphs: target-aware physical
// ADT layouts (zero-word, niche, DMP pointer-first) and GPU kernel extraction.

#include "Arrays.h"
#include "Layout.h"

#include <algorithm>
#include <cctype>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace idr {

namespace {

constexpr uint32_t kCellHeaderBytes = 8u, kWordBytes = 8u, kBuilderBytes = 32u, kMaxCellPointerNiches = 256u;
struct SizeAlign { uint32_t size = 0u, align = 1u; };

constexpr uint32_t alignUp(uint32_t v, uint32_t a) { return (a <= 1u || v % a == 0u) ? v : (v + (a - (v % a))); }

constexpr SizeAlign scalarSizeAlign(const Ty &t) {
  switch (t.tag) {
  case TyTag::TUnit: return {0u, 1u};
  case TyTag::TBool: return {1u, 1u};
  case TyTag::TInt: { const uint32_t b = widthBytes(t.width); return {b, b}; }
  case TyTag::TF16: case TyTag::TBF16: return {2u, 2u};
  case TyTag::TF32: case TyTag::TChar: return {4u, 4u};
  case TyTag::TBuilder: return {kBuilderBytes, kWordBytes};
  default: return {kWordBytes, kWordBytes};
  }
}

SizeAlign computeTySizeAlign(const Ty &root, const LayoutTable *tbl) {
  struct Frame { const Ty *ty; size_t childIdx; uint32_t offset, maxAlign; };
  std::vector<Frame> stack{{&root, 0u, 0u, 1u}};
  SizeAlign last{0u, 1u};
  while (!stack.empty()) {
    Frame &top = stack.back(); const Ty &t = *top.ty;
    if (t.tag == TyTag::TProd) {
      if (top.childIdx > 0u) { top.maxAlign = std::max(top.maxAlign, last.align); top.offset = alignUp(top.offset, last.align) + last.size; }
      if (top.childIdx < t.elems.size()) { stack.push_back({&t.elems[top.childIdx++], 0u, 0u, 1u}); continue; }
      last = {alignUp(top.offset, top.maxAlign), top.maxAlign};
    } else if (t.tag == TyTag::TSum && tbl) {
      if (const SumLayoutInfo *si = tbl->findSum(t.meta); si && si->maxCellBytes == 0u)
        last = si->kind == SumLayoutKind::ZeroWord ? SizeAlign{0u, 1u} : (si->nicheCount <= 256u ? SizeAlign{1u, 1u} : SizeAlign{2u, 2u});
      else last = {kWordBytes, kWordBytes};
    } else last = scalarSizeAlign(t);
    stack.pop_back();
  }
  return last;
}

template <class Vec, class MemPtr>
const auto *findIndexed(const Vec &v, uint32_t id, MemPtr field) {
  if (id < v.size() && v[id].*field == id) return &v[id];
  for (const auto &el : v) if (el.*field == id) return &el;
  return static_cast<const typename Vec::value_type *>(nullptr);
}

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
    const auto c = static_cast<unsigned char>(raw[i]);
    if (std::isalnum(c) != 0 || c == '_') { if (i == 0u && std::isdigit(c) != 0) out.push_back('k'); out.push_back(static_cast<char>(c)); }
    else out.push_back('_');
  }
  return out.empty() ? "idris_kernel" : out;
}

bool isDescendantOf(const FnGraph &fg, RegionId cur, RegionId anc) {
  for (size_t s = 0u, lim = fg.regions.size() + 1u; s < lim; ++s) {
    if (cur == anc) return true;
    const RegionNode *rn = fg.findRegion(cur);
    if (!rn || !rn->parent) return false;
    cur = *rn->parent;
  }
  return false;
}

uint32_t rangeNestingDepth(const FnGraph &fg, const UOpNode &nd) {
  uint32_t d = 0u;
  RegionId cur = nd.home;
  for (size_t s = 0u, lim = fg.regions.size() + 1u; s < lim; ++s) {
    const RegionNode *rn = fg.findRegion(cur);
    if (!rn) break;
    if (rn->kind == RegionKind::RangeBody) ++d;
    if (!rn->parent) break;
    cur = *rn->parent;
  }
  return d;
}

std::optional<int64_t> constInt64(const FnGraph &fg, UOpId id) {
  const UOpNode *n = fg.findNode(id);
  return (n && n->op == Op::Const && n->arg.tag == ArgTag::Const &&
          n->arg.constVal.tag == ConstTag::Bits && n->arg.constVal.intVal.fitsInt64())
             ? std::optional<int64_t>(n->arg.constVal.intVal.toInt64()) : std::nullopt;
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

bool isGemmReducePattern(const FnGraph &fg, const UOpNode &redNd) {
  if (redNd.op != Op::Reduce || static_cast<AcOp>(redNd.arg.sub) != AcOp::Add) return false;
  if ((redNd.flags & NF_TENSOR_MMA) != 0u) return true;
  if (rangeNestingDepth(fg, redNd) < 2u) return false;
  bool hasMul = false; uint32_t loads = 0u;
  for (const UOpNode &n : fg.nodes) {
    if (!isDescendantOf(fg, n.home, redNd.arg.b)) continue;
    if (n.op == Op::Alu) { const auto op = static_cast<AluOp>(n.arg.sub); if (op == AluOp::FMul || op == AluOp::Fma || op == AluOp::Mul) hasMul = true; }
    else if (n.op == Op::Load || n.op == Op::ArrayIndex) ++loads;
  }
  return hasMul && loads >= 2u;
}

} // namespace

const FieldSlot *CtorLayout::findLogicalField(uint32_t logicalIdx) const {
  for (const FieldSlot &s : fields) if (s.logicalIdx == logicalIdx) return &s;
  return nullptr;
}
const CtorLayout *SumLayoutInfo::findCtor(uint32_t ctorId) const { return findIndexed(ctors, ctorId, &CtorLayout::ctorId); }
const SumLayoutInfo *LayoutTable::findSum(uint32_t sumId) const { return findIndexed(sums, sumId, &SumLayoutInfo::sumId); }
uint32_t LayoutTable::tySize(const Ty &t) const { return computeTySizeAlign(t, this).size; }
uint32_t LayoutTable::tyAlign(const Ty &t) const { return computeTySizeAlign(t, this).align; }

LayoutTable computeLayouts(const UIRModule &mod, const HwTarget &target) {
  LayoutTable table; table.target = target; table.sums.reserve(mod.sums.size());
  for (const SumDecl &decl : mod.sums) {
    SumLayoutInfo info; info.sumId = decl.sumId; info.tagWidth = Width::W8; info.maxCellBytes = kCellHeaderBytes;
    const size_t numCtors = decl.ctors.size();
    uint32_t payloadCtors = 0u, atomCtors = 0u, solePayload = 0u;
    for (size_t i = 0u; i < numCtors; ++i) { if (decl.ctors[i].empty()) ++atomCtors; else { ++payloadCtors; solePayload = static_cast<uint32_t>(i); } }
    if (numCtors == 0u || (numCtors == 1u && atomCtors == 1u)) { info.kind = SumLayoutKind::ZeroWord; info.maxCellBytes = 0u; }
    else if (payloadCtors == 0u && atomCtors <= 4095u) { info.kind = SumLayoutKind::Niched; info.firstNiche = 0u; info.nicheCount = atomCtors; info.maxCellBytes = 0u; }
    else if (numCtors == 1u) info.kind = SumLayoutKind::Single;
    else if (payloadCtors == 1u && atomCtors >= 1u && atomCtors <= kMaxCellPointerNiches) {
      info.kind = SumLayoutKind::Niched; info.untaggedCtor = solePayload; info.firstNiche = 0u; info.nicheCount = atomCtors;
    } else {
      info.kind = SumLayoutKind::Tagged;
      info.tagWidth = numCtors <= 256u ? Width::W8 : (numCtors <= 65536u ? Width::W16 : Width::W32);
    }
    table.sums.push_back(std::move(info));
  }

  auto isHeapDmpPtr = [&](const Ty &t) {
    if (!isDmpPtrTy(t)) return false;
    if (t.tag == TyTag::TSum) { const SumLayoutInfo *si = table.findSum(t.meta); return !si || si->maxCellBytes > 0u; }
    return true;
  };

  for (size_t si = 0u; si < mod.sums.size(); ++si) {
    const SumDecl &decl = mod.sums[si]; SumLayoutInfo &info = table.sums[si];
    info.ctors.reserve(decl.ctors.size());
    for (size_t cid = 0u; cid < decl.ctors.size(); ++cid) {
      const std::vector<Ty> &logical = decl.ctors[cid];
      CtorLayout cl; cl.ctorId = static_cast<uint32_t>(cid);
      if (logical.empty()) {
        cl.isAtom = true;
        cl.totalBytes = (info.kind == SumLayoutKind::ZeroWord || info.kind == SumLayoutKind::Niched) ? 0u : kCellHeaderBytes;
        cl.align = (info.kind == SumLayoutKind::ZeroWord) ? 1u : kWordBytes;
        info.maxCellBytes = std::max(info.maxCellBytes, cl.totalBytes);
        info.ctors.push_back(std::move(cl)); continue;
      }
      std::vector<uint32_t> order; order.reserve(logical.size());
      for (uint32_t i = 0u; i < static_cast<uint32_t>(logical.size()); ++i) if (isHeapDmpPtr(logical[i])) order.push_back(i);
      cl.ptrFieldCount = static_cast<uint32_t>(order.size());
      for (uint32_t i = 0u; i < static_cast<uint32_t>(logical.size()); ++i) if (!isHeapDmpPtr(logical[i])) order.push_back(i);
      std::stable_sort(order.begin() + static_cast<std::ptrdiff_t>(cl.ptrFieldCount), order.end(),
                       [&](uint32_t a, uint32_t b) { return computeTySizeAlign(logical[a], &table).align > computeTySizeAlign(logical[b], &table).align; });
      uint32_t off = kCellHeaderBytes, maxAl = kWordBytes; cl.fields.reserve(order.size());
      for (uint32_t li : order) {
        const SizeAlign sa = computeTySizeAlign(logical[li], &table);
        off = alignUp(off, sa.align);
        cl.fields.push_back({li, off, sa.size, sa.align, isHeapDmpPtr(logical[li]), logical[li]});
        off += sa.size; maxAl = std::max(maxAl, sa.align);
      }
      cl.align = maxAl; cl.totalBytes = alignUp(off, kWordBytes);
      info.maxCellBytes = std::max(info.maxCellBytes, cl.totalBytes);
      info.ctors.push_back(std::move(cl));
    }
  }
  return table;
}

bool isFnGpuAdmissible(const FnGraph &fg) {
  if (fg.nodes.empty() || fg.regions.empty() || !isGpuParamTy(fg.retTy)) return false;
  for (const FnParam &p : fg.params) if (!isGpuParamTy(p.ty)) return false;
  for (const UOpNode &n : fg.nodes)
    if (!gpuOpAllowed(n.op) || !isGpuParamTy(n.ty) || (n.op == Op::Const && !isGpuScalarTy(n.ty)) ||
        (n.op == Op::Alloc && static_cast<AllocKind>(n.arg.sub) != AllocKind::Local)) return false;
  return true;
}

std::vector<GpuKernelSpec> extractGpuKernels(const UIRModule &mod, const HwTarget &target) {
  std::vector<GpuKernelSpec> out;
  for (const FnGraph &fg : mod.fns) {
    if (!isFnGpuAdmissible(fg)) continue;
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
    if (!hasKernelOp) continue;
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
    spec.body = fg; out.push_back(std::move(spec));
  }
  return out;
}

} // namespace idr
