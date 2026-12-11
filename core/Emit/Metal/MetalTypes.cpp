// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// MSL scalar type mapping, reduction identities, literal formatting, and
// kernel graph utility helpers.

#include "Emit/Metal/MetalInternal.h"

#include <algorithm>
#include <bit>
#include <cmath>
#include <cstdio>
#include <limits>

namespace idr::mtl {

MslTyInfo mslTyInfo(const Ty &t) {
  static constexpr MslTyInfo kInt[4][2] = {
      {{"uchar", "uchar(0)", 8u, false, true, false, true}, {"char", "char(0)", 8u, false, true, true, true}},
      {{"ushort", "ushort(0)", 16u, false, true, false, true}, {"short", "short(0)", 16u, false, true, true, true}},
      {{"uint", "0u", 32u, false, true, false, true}, {"int", "0", 32u, false, true, true, true}},
      {{"ulong", "0ul", 64u, false, true, false, false}, {"long", "0l", 64u, false, true, true, false}},
  };
  switch (t.tag) {
  case TyTag::TBool: return {"bool", "false", 8u, false, false, false, false};
  case TyTag::TF16: return {"half", "half(0.0h)", 16u, true, false, true, true};
  case TyTag::TBF16: return {"bfloat", "bfloat(0.0f)", 16u, true, false, true, false};
  case TyTag::TF32: case TyTag::TF64: return {"float", "0.0f", 32u, true, false, true, true};
  case TyTag::TInt: return kInt[static_cast<size_t>(t.width) & 3u][t.sign == Signedness::Signed ? 1 : 0];
  case TyTag::TArray: case TyTag::TLArray:
    return t.elems.empty() ? MslTyInfo{"float", "0.0f", 32u, true, false, true, true} : mslTyInfo(t.elems[0]);
  default: return {"uint", "0u", 32u, false, true, false, true};
  }
}

std::string mslIdentity(AcOp ac, const Ty &t) {
  static constexpr std::string_view kSMax[4] = {"char(127)", "short(32767)", "2147483647", "9223372036854775807l"};
  static constexpr std::string_view kSMin[4] = {"char(-128)", "short(-32768)", "(-2147483647 - 1)", "(-9223372036854775807l - 1l)"};
  const MslTyInfo i = mslTyInfo(t);
  const std::string nm(i.name);
  const size_t wi = i.bitWidth == 8u ? 0u : i.bitWidth == 16u ? 1u : i.bitWidth == 32u ? 2u : 3u;
  switch (ac) {
  case AcOp::Mul: return i.isFloat ? (nm + "(1.0f)") : (nm + "(1)");
  case AcOp::And: return i.isInt ? ("~" + nm + "(0)") : std::string(i.zeroLit);
  case AcOp::Min: return i.isFloat ? (nm + "(INFINITY)") : (!i.isSigned ? ("~" + nm + "(0)") : std::string(kSMax[wi]));
  case AcOp::Max: return i.isFloat ? (nm + "(-INFINITY)") : (!i.isSigned ? std::string(i.zeroLit) : std::string(kSMin[wi]));
  default: return std::string(i.zeroLit);
  }
}

std::string mslCombine(AcOp ac, std::string_view a, std::string_view b) {
  static constexpr std::string_view kOp[7] = {"+", "*", "min", "max", "&", "|", "^"};
  const auto idx = static_cast<size_t>(ac);
  const std::string_view sym = idx < 7u ? kOp[idx] : "+";
  return (ac == AcOp::Min || ac == AcOp::Max) ? (std::string(sym) + "(" + std::string(a) + ", " + std::string(b) + ")")
                                              : ("(" + std::string(a) + " " + std::string(sym) + " " + std::string(b) + ")");
}

std::string_view mslSimdFn(AcOp ac) {
  static constexpr std::string_view kFns[7] = {"simd_sum", "simd_product", "simd_min", "simd_max", "simd_and", "simd_or", "simd_xor"};
  const auto idx = static_cast<size_t>(ac);
  return idx < 7u ? kFns[idx] : "simd_sum";
}

std::string formatFloatLit(double d, const Ty &t) {
  const std::string nm(mslTyInfo(t).name);
  if (std::isnan(d)) return nm + "(NAN)";
  if (std::isinf(d)) return nm + (d < 0.0 ? "(-INFINITY)" : "(INFINITY)");
  char buf[64];
  std::snprintf(buf, sizeof(buf), "%.9g", d);
  std::string s(buf);
  if (s.find_first_of(".eE") == std::string::npos) s += ".0";
  if (t.tag == TyTag::TF16) return "half(" + s + "f)";
  if (t.tag == TyTag::TBF16) return "bfloat(" + s + "f)";
  return s + "f";
}

std::string formatConstLit(const ConstVal &cv, const Ty &ty) {
  if (cv.tag == ConstTag::Bool) return cv.boolVal ? "true" : "false";
  if (cv.tag == ConstTag::F64) return formatFloatLit(std::bit_cast<double>(cv.f64Bits), ty);
  if (cv.tag != ConstTag::Bits) return "0u";
  const MslTyInfo i = mslTyInfo(ty);
  if (i.isSigned) {
    const int64_t v = cv.intVal.toInt64();
    if (i.bitWidth == 64u) return v == std::numeric_limits<int64_t>::min() ? "(-9223372036854775807l - 1l)" : (std::to_string(v) + "l");
    if (i.bitWidth == 32u) return v == std::numeric_limits<int32_t>::min() ? "(-2147483647 - 1)" : std::to_string(v);
    return std::string(i.name) + "(" + std::to_string(v) + ")";
  }
  const uint64_t uv = cv.intVal.toUInt64();
  return i.bitWidth == 64u ? (std::to_string(uv) + "ul") : i.bitWidth == 32u ? (std::to_string(uv) + "u") : (std::string(i.name) + "(" + std::to_string(uv) + "u)");
}

uint32_t maxNodeId(const FnGraph &fg) { uint32_t m = 0; for (const UOpNode &n : fg.nodes) m = std::max(m, n.nodeId); return m; }
std::optional<int64_t> constInt64(const FnGraph &fg, UOpId id) {
  const UOpNode *n = fg.findNode(id);
  return (n && n->op == Op::Const && n->arg.tag == ArgTag::Const && n->arg.constVal.tag == ConstTag::Bits && n->arg.constVal.intVal.fitsInt64())
             ? std::optional<int64_t>(n->arg.constVal.intVal.toInt64()) : std::nullopt;
}
uint32_t rangeDepth(const FnGraph &fg, RegionId cur) {
  uint32_t d = 0;
  for (size_t s = 0; s <= fg.regions.size(); ++s) {
    const RegionNode *rn = fg.findRegion(cur);
    if (!rn) break;
    if (rn->kind == RegionKind::RangeBody) ++d;
    if (!rn->parent) break;
    cur = *rn->parent;
  }
  return d;
}
bool fnUsesF64(const FnGraph &fg) {
  if (fg.retTy.tag == TyTag::TF64) return true;
  for (const FnParam &p : fg.params) if (p.ty.tag == TyTag::TF64 || (!p.ty.elems.empty() && p.ty.elems[0].tag == TyTag::TF64)) return true;
  return std::any_of(fg.nodes.begin(), fg.nodes.end(), [](const UOpNode &n) { return n.ty.tag == TyTag::TF64; });
}

} // namespace idr::mtl
