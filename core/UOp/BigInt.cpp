// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// BigIntVal arithmetic/formatting, Ty helpers, ConstVal builders, and graph lookups.

#include "UOp/Graph.h"
#include "UOp/Internal.h"

#include <algorithm>
#include <limits>
#include <utility>

namespace idr {

namespace {
uint64_t packMagU64(const std::vector<uint8_t> &mag, size_t n) {
  uint64_t v = 0; for (size_t i = 0; i < n; ++i) v |= static_cast<uint64_t>(mag[i]) << (i * 8u); return v;
}
template <class Vec, class Id, class MemPtr> auto *findById(Vec &vec, Id id, MemPtr field) {
  if (id < vec.size() && vec[id].*field == id) return &vec[id];
  for (auto &el : vec) if (el.*field == id) return &el;
  return static_cast<decltype(&vec[0])>(nullptr);
}
template <class Vec> auto *findFnByName(Vec &fns, std::string_view name) {
  for (auto &f : fns) if (f.fnName == name) return &f;
  return static_cast<decltype(&fns[0])>(nullptr);
}
} // namespace

namespace detail {

size_t trimmedMagLen(const std::vector<uint8_t> &mag) {
  size_t len = mag.size();
  while (len > 0 && mag[len - 1] == 0) --len;
  return len;
}

void normalizeBig(BigIntVal &v) {
  v.magLE.resize(trimmedMagLen(v.magLE));
  if (v.magLE.empty()) v.negative = false;
}

int compareBig(const BigIntVal &a, const BigIntVal &b) {
  const size_t la = trimmedMagLen(a.magLE), lb = trimmedMagLen(b.magLE);
  const bool na = la > 0 && a.negative, nb = lb > 0 && b.negative;
  if (na != nb) return na ? -1 : 1;
  auto cmp = [&](size_t x, size_t y) { return na ? (x < y ? 1 : -1) : (x < y ? -1 : 1); };
  if (la != lb) return cmp(la, lb);
  for (size_t i = la; i > 0; --i) if (a.magLE[i - 1] != b.magLE[i - 1]) return cmp(a.magLE[i - 1], b.magLE[i - 1]);
  return 0;
}

} // namespace detail

BigIntVal BigIntVal::fromUInt64(uint64_t v) {
  BigIntVal r; for (; v != 0; v >>= 8) r.magLE.push_back(static_cast<uint8_t>(v & 0xFFu)); return r;
}
BigIntVal BigIntVal::fromInt64(int64_t v) {
  if (v == 0) return {};
  BigIntVal r = fromUInt64(v < 0 ? (static_cast<uint64_t>(-(v + 1)) + 1u) : static_cast<uint64_t>(v));
  r.negative = v < 0; return r;
}
uint64_t BigIntVal::toUInt64() const {
  const uint64_t mag = packMagU64(magLE, std::min<size_t>(magLE.size(), 8));
  return negative ? (0u - mag) : mag;
}
int64_t BigIntVal::toInt64() const { return static_cast<int64_t>(toUInt64()); }
bool BigIntVal::fitsInt64() const {
  const size_t len = detail::trimmedMagLen(magLE);
  if (len == 0) return true;
  if (len > 8) return false;
  constexpr uint64_t kMaxPos = static_cast<uint64_t>(std::numeric_limits<int64_t>::max());
  const uint64_t mag = packMagU64(magLE, len);
  return negative ? (mag <= kMaxPos + 1u) : (mag <= kMaxPos);
}
std::string BigIntVal::toDecimal() const {
  const size_t len = detail::trimmedMagLen(magLE);
  if (len == 0) return "0";
  std::vector<uint8_t> work(magLE.begin(), magLE.begin() + static_cast<std::ptrdiff_t>(len));
  std::string digits;
  while (!work.empty()) {
    uint32_t rem = 0;
    for (size_t i = work.size(); i > 0; --i) {
      const uint32_t cur = (rem << 8) | work[i - 1];
      work[i - 1] = static_cast<uint8_t>(cur / 10u); rem = cur % 10u;
    }
    digits.push_back(static_cast<char>('0' + rem));
    while (!work.empty() && work.back() == 0) work.pop_back();
  }
  if (negative) digits.push_back('-');
  std::reverse(digits.begin(), digits.end());
  return digits;
}

bool canBitcastTy(const Ty &a, const Ty &b) {
  auto intFloat = [](const Ty &x, const Ty &y) {
    return x.tag == TyTag::TInt &&
           ((x.width == Width::W64 && y.tag == TyTag::TF64) || (x.width == Width::W32 && y.tag == TyTag::TF32) ||
            (x.width == Width::W16 && (y.tag == TyTag::TF16 || y.tag == TyTag::TBF16)));
  };
  if (a.tag == TyTag::TInt && b.tag == TyTag::TInt) return a.width == b.width;
  if (intFloat(a, b) || intFloat(b, a)) return true;
  const Ty u32 = Ty::u32();
  return (a == u32 && b.tag == TyTag::TChar) || (b == u32 && a.tag == TyTag::TChar);
}

std::string showTy(const Ty &root) {
  struct Task { const Ty *ty = nullptr; std::string_view lit; };
  std::string out;
  for (std::vector<Task> st{{&root, {}}}; !st.empty();) {
    Task cur = st.back(); st.pop_back();
    if (!cur.ty) { out += cur.lit; continue; }
    const Ty &t = *cur.ty;
    const auto &d = detail::kTyDesc[static_cast<size_t>(t.tag)];
    switch (d.kind) {
    case detail::TyKind::Leaf: out += d.name; break;
    case detail::TyKind::Int: out += (t.sign == Signedness::Signed ? "i" : "u") + std::to_string(widthBits(t.width)); break;
    case detail::TyKind::Meta: out += d.name; out += std::to_string(t.meta); break;
    case detail::TyKind::MetaUnary: case detail::TyKind::Unary:
      out += d.name;
      if (d.kind == detail::TyKind::MetaUnary) { out += std::to_string(t.meta); out.push_back(','); }
      st.push_back({nullptr, ">"}); if (!t.elems.empty()) st.push_back({&t.elems[0], {}});
      break;
    case detail::TyKind::Prod:
      out += "prod("; st.push_back({nullptr, ")"});
      for (size_t i = t.elems.size(); i > 0; --i) {
        st.push_back({&t.elems[i - 1], {}}); if (i > 1) st.push_back({nullptr, ","});
      }
      break;
    }
  }
  return out;
}

ConstVal ConstVal::bits(Width w, Signedness s, int64_t v) {
  BigIntVal iv = (s == Signedness::Unsigned)
                     ? BigIntVal::fromUInt64(static_cast<uint64_t>(v) & detail::widthMaskU64(w))
                     : BigIntVal::fromInt64(w == Width::W8 ? static_cast<int8_t>(v)
                                            : w == Width::W16 ? static_cast<int16_t>(v)
                                            : w == Width::W32 ? static_cast<int32_t>(v) : v);
  return {.tag = ConstTag::Bits, .width = w, .sign = s, .intVal = std::move(iv)};
}
ConstVal ConstVal::big(BigIntVal v) {
  detail::normalizeBig(v);
  return {.tag = ConstTag::Big, .intVal = std::move(v)};
}

Ty ConstVal::typeOf() const {
  switch (tag) {
  case ConstTag::Unit: return Ty::unit(); case ConstTag::Bool: return Ty::boolean();
  case ConstTag::Bits: return Ty::integer(width, sign); case ConstTag::F64: return Ty::f64();
  case ConstTag::Char: return Ty::ch(); case ConstTag::Big: return Ty::big();
  case ConstTag::Str: return Ty::str(); case ConstTag::Atom: return Ty::sum(sumId);
  case ConstTag::EmptyBuilder: return Ty::builder(); case ConstTag::NullToken: return Ty::reuseTok();
  }
  return Ty::unit();
}

const UOpNode *FnGraph::findNode(UOpId id) const { return findById(nodes, id, &UOpNode::nodeId); }
UOpNode *FnGraph::findNode(UOpId id) { return findById(nodes, id, &UOpNode::nodeId); }
const RegionNode *FnGraph::findRegion(RegionId id) const { return findById(regions, id, &RegionNode::rgnId); }
RegionNode *FnGraph::findRegion(RegionId id) { return findById(regions, id, &RegionNode::rgnId); }
const SumDecl *UIRModule::findSum(uint32_t sumId) const { return findById(sums, sumId, &SumDecl::sumId); }
const FnGraph *UIRModule::findFn(std::string_view name) const { return findFnByName(fns, name); }
FnGraph *UIRModule::findFn(std::string_view name) { return findFnByName(fns, name); }

} // namespace idr
