// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// BigIntVal arithmetic/formatting, Ty helpers, ConstVal/ArgPayload builders, and graph lookups.

#include "UOp/Graph.h"
#include "UOp/Internal.h"

#include <algorithm>
#include <bit>
#include <limits>
#include <sstream>
#include <utility>

namespace idr {

namespace {
size_t trimmedMagLen(const std::vector<uint8_t> &mag) {
  size_t len = mag.size(); while (len > 0 && mag[len - 1] == 0) --len; return len;
}
uint64_t packMagU64(const std::vector<uint8_t> &mag, size_t n) {
  uint64_t v = 0; for (size_t i = 0; i < n; ++i) v |= static_cast<uint64_t>(mag[i]) << (i * 8u); return v;
}
template <class Vec, class Id, class MemPtr> auto *findById(Vec &vec, Id id, MemPtr field) {
  if (id < vec.size() && vec[id].*field == id) return &vec[id];
  for (auto &el : vec) if (el.*field == id) return &el;
  return static_cast<decltype(&vec[0])>(nullptr);
}
ArgPayload makeArg(ArgTag t, uint32_t a = 0, uint32_t b = 0, uint32_t c = 0, uint8_t s = 0, uint64_t m = 0) {
  ArgPayload p; p.tag = t; p.a = a; p.b = b; p.c = c; p.sub = s; p.mask = m; return p;
}
} // namespace

namespace detail {

void normalizeBig(BigIntVal &v) {
  while (!v.magLE.empty() && v.magLE.back() == 0) v.magLE.pop_back();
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

void utf8ToCodePoints(std::string_view s, std::vector<uint32_t> &out) {
  out.clear();
  for (size_t i = 0, n = s.size(); i < n;) {
    const auto b0 = static_cast<uint8_t>(s[i]);
    const uint32_t len = (b0 < 0x80u) ? 1u : ((b0 & 0xE0u) == 0xC0u) ? 2u : ((b0 & 0xF0u) == 0xE0u) ? 3u : ((b0 & 0xF8u) == 0xF0u) ? 4u : 0u;
    if (len <= 1u || i + len > n) { out.push_back(b0); ++i; continue; }
    uint32_t cp = b0 & ((1u << (7u - len)) - 1u);
    for (uint32_t k = 1u; k < len; ++k) cp = (cp << 6u) | (static_cast<uint8_t>(s[i + k]) & 0x3Fu);
    out.push_back(cp); i += len;
  }
}

bool appendCodePointUtf8(uint32_t cp, std::string &out) {
  if (cp <= 0x7Fu) { out.push_back(static_cast<char>(cp)); return true; }
  if (cp > 0x10FFFFu) return false;
  const uint32_t n = cp <= 0x7FFu ? 2u : (cp <= 0xFFFFu ? 3u : 4u), lead = (n - 1u) * 6u;
  out.push_back(static_cast<char>((0xFFu << (8u - n)) | (cp >> lead)));
  for (uint32_t s = lead; s > 0u; s -= 6u) out.push_back(static_cast<char>(0x80u | ((cp >> (s - 6u)) & 0x3Fu)));
  return true;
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
  const size_t len = trimmedMagLen(magLE);
  if (len == 0) return true;
  if (len > 8) return false;
  constexpr uint64_t kMaxPos = static_cast<uint64_t>(std::numeric_limits<int64_t>::max());
  const uint64_t mag = packMagU64(magLE, len);
  return negative ? (mag <= kMaxPos + 1u) : (mag <= kMaxPos);
}
std::string BigIntVal::toDecimal() const {
  const size_t len = trimmedMagLen(magLE);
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
  std::ostringstream os;
  for (std::vector<Task> st{{&root, {}}}; !st.empty();) {
    Task cur = st.back(); st.pop_back();
    if (!cur.ty) { os << cur.lit; continue; }
    const Ty &t = *cur.ty;
    const auto &d = detail::kTyDesc[static_cast<size_t>(t.tag)];
    switch (d.kind) {
    case detail::TyKind::Leaf: os << d.name; break;
    case detail::TyKind::Int: os << (t.sign == Signedness::Signed ? "i" : "u") << widthBits(t.width); break;
    case detail::TyKind::Meta: os << d.name << t.meta; break;
    case detail::TyKind::MetaUnary: case detail::TyKind::Unary:
      os << d.name; if (d.kind == detail::TyKind::MetaUnary) os << t.meta << ",";
      st.push_back({nullptr, ">"}); if (!t.elems.empty()) st.push_back({&t.elems[0], {}});
      break;
    case detail::TyKind::Prod:
      os << "prod("; st.push_back({nullptr, ")"});
      for (size_t i = t.elems.size(); i > 0; --i) {
        st.push_back({&t.elems[i - 1], {}}); if (i > 1) st.push_back({nullptr, ","});
      }
      break;
    }
  }
  return os.str();
}

ConstVal ConstVal::unit() { return {}; }
ConstVal ConstVal::boolean(bool b) { ConstVal c; c.tag = ConstTag::Bool; c.boolVal = b; return c; }
ConstVal ConstVal::bits(Width w, Signedness s, int64_t v) {
  ConstVal c; c.tag = ConstTag::Bits; c.width = w; c.sign = s;
  c.intVal = (s == Signedness::Unsigned)
                 ? BigIntVal::fromUInt64(static_cast<uint64_t>(v) & detail::widthMaskU64(w))
                 : BigIntVal::fromInt64(w == Width::W8 ? static_cast<int8_t>(v) : w == Width::W16 ? static_cast<int16_t>(v)
                                        : w == Width::W32 ? static_cast<int32_t>(v) : v);
  return c;
}
ConstVal ConstVal::bitsU(Width w, uint64_t v) {
  ConstVal c; c.tag = ConstTag::Bits; c.width = w; c.sign = Signedness::Unsigned;
  c.intVal = BigIntVal::fromUInt64(v & detail::widthMaskU64(w)); return c;
}
ConstVal ConstVal::f64FromBits(uint64_t b) { ConstVal c; c.tag = ConstTag::F64; c.f64Bits = b; return c; }
ConstVal ConstVal::f64(double d) { return f64FromBits(std::bit_cast<uint64_t>(d)); }
ConstVal ConstVal::ch(uint32_t cp) { ConstVal c; c.tag = ConstTag::Char; c.charVal = cp; return c; }
ConstVal ConstVal::big(BigIntVal v) { detail::normalizeBig(v); ConstVal c; c.tag = ConstTag::Big; c.intVal = std::move(v); return c; }
ConstVal ConstVal::str(std::string s) { ConstVal c; c.tag = ConstTag::Str; c.strVal = std::move(s); return c; }
ConstVal ConstVal::atom(uint32_t sid, uint32_t cid) { ConstVal c; c.tag = ConstTag::Atom; c.sumId = sid; c.ctorId = cid; return c; }
ConstVal ConstVal::emptyBuilder() { ConstVal c; c.tag = ConstTag::EmptyBuilder; return c; }
ConstVal ConstVal::nullToken() { ConstVal c; c.tag = ConstTag::NullToken; return c; }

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

ArgPayload ArgPayload::makeConst(ConstVal cv) { ArgPayload p; p.tag = ArgTag::Const; p.constVal = std::move(cv); return p; }
ArgPayload ArgPayload::makeParamSlot(uint32_t slot, OwnershipMode m) { return makeArg(ArgTag::ParamSlot, slot, 0, 0, static_cast<uint8_t>(m)); }
ArgPayload ArgPayload::makeAlu(AluOp op) { return makeArg(ArgTag::Alu, 0, 0, 0, static_cast<uint8_t>(op)); }
ArgPayload ArgPayload::makeCast(CastOp op) { return makeArg(ArgTag::Cast, 0, 0, 0, static_cast<uint8_t>(op)); }
ArgPayload ArgPayload::makeGuard(GuardKind gk, CrashCause cc, Loc l) { ArgPayload p = makeArg(ArgTag::Guard, 0, 0, 0, static_cast<uint8_t>(gk)); p.sub2 = static_cast<uint8_t>(cc); p.loc = std::move(l); return p; }
ArgPayload ArgPayload::makeCrash(CrashCause cc, Loc l) { ArgPayload p = makeArg(ArgTag::Crash); p.sub2 = static_cast<uint8_t>(cc); p.loc = std::move(l); return p; }
ArgPayload ArgPayload::makeUnreachable(bool tr) { ArgPayload p = makeArg(ArgTag::Unreachable); p.flag = tr; return p; }
ArgPayload ArgPayload::makeCall(uint32_t idx, std::string nm) { ArgPayload p = makeArg(ArgTag::Call, idx); p.name = std::move(nm); return p; }
ArgPayload ArgPayload::makeExtSym(uint32_t id, std::string nm) { ArgPayload p = makeArg(ArgTag::ExtSym, id); p.name = std::move(nm); return p; }
ArgPayload ArgPayload::makeRegion(RegionId r) { return makeArg(ArgTag::Region, 0, r); }
ArgPayload ArgPayload::makeJump(RegionId r) { return makeArg(ArgTag::Jump, 0, r); }
ArgPayload ArgPayload::makeSwitch(std::vector<SwitchArm> arms, RegionId defR) { ArgPayload p = makeArg(ArgTag::Switch, 0, defR); p.switchArms = std::move(arms); return p; }
ArgPayload ArgPayload::makeWait(RegionId resR, RegionId canR) { return makeArg(ArgTag::Wait, 0, resR, canR); }
ArgPayload ArgPayload::makeCon(uint32_t sid, uint32_t cid, uint64_t hm) { return makeArg(ArgTag::Con, sid, cid, 0, 0, hm); }
ArgPayload ArgPayload::makeField(uint32_t sid, uint32_t cid, uint32_t fi) { return makeArg(ArgTag::Field, sid, cid, fi); }
ArgPayload ArgPayload::makeLambda(uint32_t cid, RegionId r) { return makeArg(ArgTag::Lambda, cid, r); }
ArgPayload ArgPayload::makeMemoDelay(bool caf, RegionId r) { ArgPayload p = makeArg(ArgTag::MemoDelay, 0, r); p.flag = caf; return p; }
ArgPayload ArgPayload::makeMemoForce(MemoMode m, Loc loc) { ArgPayload p = makeArg(ArgTag::MemoForce, 0, 0, 0, static_cast<uint8_t>(m)); p.loc = std::move(loc); return p; }
ArgPayload ArgPayload::makeArrayBuild(uint32_t rk, RegionId r) { return makeArg(ArgTag::ArrayBuild, rk, r); }
ArgPayload ArgPayload::makeArrayView(uint32_t rk) { return makeArg(ArgTag::ArrayView, rk); }
ArgPayload ArgPayload::makeRange(AxisKind ax, RegionId r) { return makeArg(ArgTag::Range, 0, r, 0, static_cast<uint8_t>(ax)); }
ArgPayload ArgPayload::makeReduce(AcOp ac, RegionId r) { return makeArg(ArgTag::Reduce, 0, r, 0, static_cast<uint8_t>(ac)); }
ArgPayload ArgPayload::makeAlloc(AllocKind ak) { return makeArg(ArgTag::Alloc, 0, 0, 0, static_cast<uint8_t>(ak)); }
ArgPayload ArgPayload::makeLoad(LoadMode lm) { return makeArg(ArgTag::Load, 0, 0, 0, static_cast<uint8_t>(lm)); }
ArgPayload ArgPayload::makeStore(StoreMode sm) { return makeArg(ArgTag::Store, 0, 0, 0, static_cast<uint8_t>(sm)); }
ArgPayload ArgPayload::makeArrayUpdate(RegionId r) { return makeArg(ArgTag::ArrayUpdate, 0, r); }
ArgPayload ArgPayload::makeDrop(DropKind dk) { return makeArg(ArgTag::Drop, 0, 0, 0, static_cast<uint8_t>(dk)); }
ArgPayload ArgPayload::makeReuse(uint32_t sid, uint32_t cid, uint64_t um) { return makeArg(ArgTag::Reuse, sid, cid, 0, 0, um); }
ArgPayload ArgPayload::makeHole(HoleKind hk, uint32_t fi) { return makeArg(ArgTag::Hole, fi, 0, 0, static_cast<uint8_t>(hk)); }
ArgPayload ArgPayload::makeFrame(FrameKind fk, uint32_t n) { return makeArg(ArgTag::Frame, n, 0, 0, static_cast<uint8_t>(fk)); }

const UOpNode *FnGraph::findNode(UOpId id) const { return findById(nodes, id, &UOpNode::nodeId); }
UOpNode *FnGraph::findNode(UOpId id) { return findById(nodes, id, &UOpNode::nodeId); }
const RegionNode *FnGraph::findRegion(RegionId id) const { return findById(regions, id, &RegionNode::rgnId); }
RegionNode *FnGraph::findRegion(RegionId id) { return findById(regions, id, &RegionNode::rgnId); }
const SumDecl *UIRModule::findSum(uint32_t sumId) const { return findById(sums, sumId, &SumDecl::sumId); }
const FnGraph *UIRModule::findFn(std::string_view name) const { for (const auto &f : fns) if (f.fnName == name) return &f; return nullptr; }
FnGraph *UIRModule::findFn(std::string_view name) { for (auto &f : fns) if (f.fnName == name) return &f; return nullptr; }

} // namespace idr
