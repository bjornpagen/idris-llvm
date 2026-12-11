// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Target-aware physical ADT layouts: zero-word atoms, pointer-niche sums,
// DMP pointer-first field ordering, and 8-byte word-aligned heap cells.

#include "Layout.h"

#include <algorithm>
#include <utility>
#include <vector>

namespace idr {

namespace {

constexpr uint32_t kCellHeaderBytes = 8u, kWordBytes = 8u, kBuilderBytes = 32u, kMaxCellPointerNiches = 256u;
constexpr uint32_t alignUp(uint32_t v, uint32_t a) { return (a <= 1u || v % a == 0u) ? v : (v + (a - (v % a))); }
struct SizeAlign { uint32_t size = 0u, align = 1u; };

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

// Iterative size/alignment calculation handling arbitrarily nested TProd.
SizeAlign computeTySizeAlign(const Ty &root) {
  struct Frame { const Ty *ty; size_t childIdx; uint32_t offset, maxAlign; };
  std::vector<Frame> stack{{&root, 0u, 0u, 1u}};
  SizeAlign last{0u, 1u};
  while (!stack.empty()) {
    Frame &top = stack.back();
    const Ty &t = *top.ty;
    if (t.tag == TyTag::TProd) {
      if (top.childIdx > 0u) { top.maxAlign = std::max(top.maxAlign, last.align); top.offset = alignUp(top.offset, last.align) + last.size; }
      if (top.childIdx < t.elems.size()) { stack.push_back({&t.elems[top.childIdx++], 0u, 0u, 1u}); continue; }
      last = {alignUp(top.offset, top.maxAlign), top.maxAlign};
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

} // namespace

const FieldSlot *CtorLayout::findLogicalField(uint32_t logicalIdx) const {
  for (const FieldSlot &s : fields) if (s.logicalIdx == logicalIdx) return &s;
  return nullptr;
}
const CtorLayout *SumLayoutInfo::findCtor(uint32_t ctorId) const { return findIndexed(ctors, ctorId, &CtorLayout::ctorId); }
const SumLayoutInfo *LayoutTable::findSum(uint32_t sumId) const { return findIndexed(sums, sumId, &SumLayoutInfo::sumId); }
uint32_t LayoutTable::tySize(const Ty &t) const { return computeTySizeAlign(t).size; }
uint32_t LayoutTable::tyAlign(const Ty &t) const { return computeTySizeAlign(t).align; }

LayoutTable computeLayouts(const UIRModule &mod, const HwTarget &target) {
  LayoutTable table; table.target = target; table.sums.reserve(mod.sums.size());
  for (const SumDecl &decl : mod.sums) {
    SumLayoutInfo info; info.sumId = decl.sumId; info.tagWidth = Width::W8; info.maxCellBytes = kCellHeaderBytes;
    const size_t numCtors = decl.ctors.size();
    uint32_t payloadCtors = 0u, atomCtors = 0u, solePayload = 0u;
    for (size_t i = 0u; i < numCtors; ++i) {
      if (decl.ctors[i].empty()) ++atomCtors;
      else { ++payloadCtors; solePayload = static_cast<uint32_t>(i); }
    }
    if (numCtors == 0u || (numCtors == 1u && atomCtors == 1u)) { info.kind = SumLayoutKind::ZeroWord; info.maxCellBytes = 0u; }
    else if (payloadCtors == 0u && atomCtors <= 4095u) {
      // Pure-atom enums (Ordering, Visibility, ...) live as unboxed tag words
      // 0..atomCtors-1 in the unmapped null guard page: zero heap cells, zero RC.
      info.kind = SumLayoutKind::Niched; info.firstNiche = 0u; info.nicheCount = atomCtors; info.maxCellBytes = 0u;
    } else if (numCtors == 1u) info.kind = SumLayoutKind::Single;
    else if (payloadCtors == 1u && atomCtors >= 1u && atomCtors <= kMaxCellPointerNiches) {
      // Cell pointers never take sentinel words 0 or 1, so 1..2 atoms live in pointer niches.
      info.kind = SumLayoutKind::Niched; info.untaggedCtor = solePayload; info.firstNiche = 0u; info.nicheCount = atomCtors;
    } else {
      info.kind = SumLayoutKind::Tagged;
      info.tagWidth = numCtors <= 256u ? Width::W8 : (numCtors <= 65536u ? Width::W16 : Width::W32);
    }

    info.ctors.reserve(numCtors);
    for (size_t cid = 0u; cid < numCtors; ++cid) {
      const std::vector<Ty> &logical = decl.ctors[cid];
      CtorLayout cl; cl.ctorId = static_cast<uint32_t>(cid);
      if (logical.empty()) {
        cl.isAtom = true;
        cl.totalBytes = (info.kind == SumLayoutKind::ZeroWord || info.kind == SumLayoutKind::Niched) ? 0u : kCellHeaderBytes;
        cl.align = (info.kind == SumLayoutKind::ZeroWord) ? 1u : kWordBytes;
        info.maxCellBytes = std::max(info.maxCellBytes, cl.totalBytes);
        info.ctors.push_back(std::move(cl));
        continue;
      }
      // Uniform DMP pointer-first permutation preserving logicalIdx.
      std::vector<uint32_t> order; order.reserve(logical.size());
      for (uint32_t i = 0u; i < static_cast<uint32_t>(logical.size()); ++i) if (isDmpPtrTy(logical[i])) order.push_back(i);
      cl.ptrFieldCount = static_cast<uint32_t>(order.size());
      for (uint32_t i = 0u; i < static_cast<uint32_t>(logical.size()); ++i) if (!isDmpPtrTy(logical[i])) order.push_back(i);

      uint32_t off = kCellHeaderBytes, maxAl = kWordBytes;
      cl.fields.reserve(order.size());
      for (uint32_t li : order) {
        const SizeAlign sa = computeTySizeAlign(logical[li]);
        off = alignUp(off, sa.align);
        cl.fields.push_back({li, off, sa.size, sa.align, isDmpPtrTy(logical[li]), logical[li]});
        off += sa.size; maxAl = std::max(maxAl, sa.align);
      }
      cl.align = maxAl; cl.totalBytes = alignUp(off, kWordBytes);
      info.maxCellBytes = std::max(info.maxCellBytes, cl.totalBytes);
      info.ctors.push_back(std::move(cl));
    }
    table.sums.push_back(std::move(info));
  }
  return table;
}

} // namespace idr
