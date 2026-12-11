// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Exact fixed-width integer and IEEE-754 constant folding for Alu, Cast, and ExtCall ops.

#include "Opt/RewriteInternal.h"

#include <bit>
#include <cmath>
#include <type_traits>
#include <utility>

namespace idr::rw {

namespace {

constexpr uint64_t bitNeg(Width w, uint64_t a) { return maskBits(w, 0u - maskBits(w, a)); }
constexpr uint64_t movedLeft(Width w, uint64_t a, uint64_t pl) {
  const uint64_t p = maskBits(w, pl); return p >= widthBits(w) ? 0u : maskBits(w, maskBits(w, a) << p);
}
constexpr uint64_t movedRight(Width w, Signedness s, uint64_t a, uint64_t pl) {
  const uint64_t p = maskBits(w, pl);
  if (s == Signedness::Unsigned) return p >= widthBits(w) ? 0u : maskBits(w, maskBits(w, a) >> p);
  const int64_t sa = toSigned(w, a);
  return p >= widthBits(w) ? (sa < 0 ? widthMask(w) : 0u) : maskBits(w, static_cast<uint64_t>(sa >> p));
}
constexpr uint64_t bitShift(Width w, Signedness s, uint64_t a, uint64_t amt, bool left) {
  const bool neg = s == Signedness::Signed && toSigned(w, amt) < 0;
  const uint64_t p = neg ? bitNeg(w, amt) : amt;
  return (left != neg) ? movedLeft(w, a, p) : movedRight(w, neg ? Signedness::Signed : s, a, p);
}
std::optional<std::pair<uint64_t, uint64_t>> euclidDivMod(Width w, uint64_t a, uint64_t b) {
  const int64_t sa = toSigned(w, a), sb = toSigned(w, b), minV = widthMinSigned(w);
  if (sb == 0) return std::nullopt;
  if (sa == minV && sb == -1) return std::pair{maskBits(w, static_cast<uint64_t>(minV)), uint64_t{0}};
  int64_t q = sa / sb, r = sa % sb;
  if (r < 0) { if (sb > 0) { --q; r += sb; } else { ++q; r -= sb; } }
  return std::pair{maskBits(w, static_cast<uint64_t>(q)), maskBits(w, static_cast<uint64_t>(r))};
}
constexpr uint32_t intToCharCode(Width w, Signedness s, uint64_t raw) {
  const uint64_t wide = s == Signedness::Signed ? static_cast<uint64_t>(toSigned(w, raw)) : maskBits(w, raw);
  return (wide <= 0xD7FFu || (wide >= 0xE000u && wide <= 0x10FFFFu)) ? static_cast<uint32_t>(wide) : 0u;
}
template <class T>
std::optional<ConstVal> evalFloatAlu(AluOp op, std::span<const ConstVal> args) {
  constexpr bool is64 = std::is_same_v<T, double>;
  auto pack = [](T v) { return is64 ? ConstVal::f64(static_cast<double>(v)) : ConstVal::f64FromBits(std::bit_cast<uint32_t>(static_cast<float>(v))); };
  auto load = [&](size_t i) -> T {
    if constexpr (is64) return std::bit_cast<double>(args[i].f64Bits);
    else return std::bit_cast<float>(static_cast<uint32_t>(args[i].f64Bits));
  };
  for (const ConstVal &a : args) if (a.tag != ConstTag::F64) return std::nullopt;
  if (args.size() == 1u) {
    const T x = load(0);
    switch (op) {
    case AluOp::FNeg: return ConstVal::f64FromBits(is64 ? (args[0].f64Bits ^ 0x8000000000000000uLL) : (static_cast<uint32_t>(args[0].f64Bits) ^ 0x80000000u));
    case AluOp::Sqrt: return pack(std::sqrt(x)); case AluOp::Floor: return pack(std::floor(x));
    case AluOp::Ceil: return pack(std::ceil(x)); case AluOp::Recip: return pack(T{1} / x);
    default: break;
    }
    if constexpr (is64) {
      const uint64_t b0 = args[0].f64Bits;
      switch (op) {
      case AluOp::MinusLeadsF: return ConstVal::boolean(((b0 & 0x8000000000000000uLL) != 0) && ((b0 & 0x7FFFFFFFFFFFFFFFuLL) <= 0x7FF0000000000000uLL));
      case AluOp::Sin: return pack(std::sin(x));   case AluOp::Cos: return pack(std::cos(x));
      case AluOp::Tan: return pack(std::tan(x));   case AluOp::ASin: return pack(std::asin(x));
      case AluOp::ACos: return pack(std::acos(x)); case AluOp::ATan: return pack(std::atan(x));
      case AluOp::Exp: return pack(std::exp(x));   case AluOp::Log: return pack(std::log(x));
      default: break;
      }
    }
    return std::nullopt;
  }
  if (args.size() == 2u) {
    const T a = load(0), b = load(1);
    switch (op) {
    case AluOp::FAdd: return pack(a + b); case AluOp::FSub: return pack(a - b);
    case AluOp::FMul: return pack(a * b); case AluOp::FDiv: return pack(a / b);
    default: break;
    }
    if constexpr (is64) switch (op) {
      case AluOp::FPow: return pack(std::pow(a, b));
      case AluOp::FEq: return ConstVal::boolean(a == b); case AluOp::FNe: return ConstVal::boolean(a != b);
      case AluOp::FLt: return ConstVal::boolean(a < b);  case AluOp::FLe: return ConstVal::boolean(a <= b);
      case AluOp::Min: return (!std::isnan(a) && !std::isnan(b)) ? std::optional(pack(a <= b ? a : b)) : std::nullopt;
      case AluOp::Max: return (!std::isnan(a) && !std::isnan(b)) ? std::optional(pack(a >= b ? a : b)) : std::nullopt;
      default: break;
    }
    return std::nullopt;
  }
  return (op == AluOp::Fma && args.size() == 3u) ? std::optional(pack(std::fma(load(0), load(1), load(2)))) : std::nullopt;
}
template <class T>
std::optional<ConstVal> evalEqNe(AluOp op, T a, T b) {
  return op == AluOp::Eq ? std::optional(ConstVal::boolean(a == b)) : op == AluOp::Ne ? std::optional(ConstVal::boolean(a != b)) : std::nullopt;
}
template <class T>
std::optional<ConstVal> intToFp(const Ty &dstTy, T v) {
  return dstTy.tag == TyTag::TF64 ? std::optional(ConstVal::f64(static_cast<double>(v)))
       : dstTy.tag == TyTag::TF32 ? std::optional(ConstVal::f64FromBits(std::bit_cast<uint32_t>(static_cast<float>(v)))) : std::nullopt;
}

} // namespace

std::optional<ConstVal> evalAluConst(AluOp op, const Ty &resTy, std::span<const ConstVal> args) {
  const bool isF64 = resTy.tag == TyTag::TF64 ||
                     (!args.empty() && args[0].tag == ConstTag::F64 && resTy.tag == TyTag::TBool &&
                      (op == AluOp::FEq || op == AluOp::FNe || op == AluOp::FLt || op == AluOp::FLe || op == AluOp::MinusLeadsF));
  if (isF64) return evalFloatAlu<double>(op, args);
  if (resTy.tag == TyTag::TF32) return evalFloatAlu<float>(op, args);
  if (args.size() == 1u) {
    if (op == AluOp::Not && args[0].tag == ConstTag::Bool) return ConstVal::boolean(!args[0].boolVal);
    if (args[0].tag != ConstTag::Bits) return std::nullopt;
    const Width w = args[0].width; const Signedness s = args[0].sign; const uint64_t a = rawBitsOf(args[0]);
    switch (op) {
    case AluOp::Neg: return canonicalBits(w, s, bitNeg(w, a));
    case AluOp::BitNot: return canonicalBits(w, s, maskBits(w, ~a));
    case AluOp::ToCharS: return ConstVal::ch(intToCharCode(w, Signedness::Signed, a));
    case AluOp::ToCharU: return ConstVal::ch(intToCharCode(w, Signedness::Unsigned, a));
    case AluOp::MinusLeadsS: return ConstVal::boolean(s == Signedness::Signed && toSigned(w, a) < 0);
    default: return std::nullopt;
    }
  }
  if (args.size() == 2u) {
    if (args[0].tag == ConstTag::Bool && args[1].tag == ConstTag::Bool) return evalEqNe(op, args[0].boolVal, args[1].boolVal);
    if (args[0].tag == ConstTag::Char && args[1].tag == ConstTag::Char) return evalEqNe(op, args[0].charVal, args[1].charVal);
    if (args[0].tag != ConstTag::Bits || args[1].tag != ConstTag::Bits) return std::nullopt;
    const Width w = args[0].width; const Signedness s = args[0].sign; const uint64_t a = rawBitsOf(args[0]), b = rawBitsOf(args[1]);
    switch (op) {
    case AluOp::Add: return canonicalBits(w, s, a + b); case AluOp::Sub: return canonicalBits(w, s, a - b);
    case AluOp::Mul: return canonicalBits(w, s, a * b); case AluOp::And: return canonicalBits(w, s, a & b);
    case AluOp::Or: return canonicalBits(w, s, a | b);  case AluOp::Xor: return canonicalBits(w, s, a ^ b);
    case AluOp::ShlS: return canonicalBits(w, Signedness::Signed, bitShift(w, Signedness::Signed, a, b, true));
    case AluOp::ShlU: return canonicalBits(w, Signedness::Unsigned, bitShift(w, Signedness::Unsigned, a, b, true));
    case AluOp::ShrS: return canonicalBits(w, Signedness::Signed, bitShift(w, Signedness::Signed, a, b, false));
    case AluOp::ShrU: return canonicalBits(w, Signedness::Unsigned, bitShift(w, Signedness::Unsigned, a, b, false));
    case AluOp::UDiv: return b == 0 ? std::nullopt : std::optional(canonicalBits(w, Signedness::Unsigned, a / b));
    case AluOp::URem: return b == 0 ? std::nullopt : std::optional(canonicalBits(w, Signedness::Unsigned, a % b));
    case AluOp::EuclidDiv: { auto qr = euclidDivMod(w, a, b); return qr ? std::optional(canonicalBits(w, Signedness::Signed, qr->first)) : std::nullopt; }
    case AluOp::EuclidMod: { auto qr = euclidDivMod(w, a, b); return qr ? std::optional(canonicalBits(w, Signedness::Signed, qr->second)) : std::nullopt; }
    case AluOp::Eq: return ConstVal::boolean(a == b); case AluOp::Ne: return ConstVal::boolean(a != b);
    case AluOp::SLt: return ConstVal::boolean(toSigned(w, a) < toSigned(w, b));
    case AluOp::SLe: return ConstVal::boolean(toSigned(w, a) <= toSigned(w, b));
    case AluOp::ULt: return ConstVal::boolean(a < b); case AluOp::ULe: return ConstVal::boolean(a <= b);
    case AluOp::Min: return canonicalBits(w, s, (s == Signedness::Signed ? toSigned(w, a) <= toSigned(w, b) : a <= b) ? a : b);
    case AluOp::Max: return canonicalBits(w, s, (s == Signedness::Signed ? toSigned(w, a) >= toSigned(w, b) : a >= b) ? a : b);
    default: return std::nullopt;
    }
  }
  return std::nullopt;
}

std::optional<ConstVal> evalCastConst(CastOp op, const Ty &dstTy, const Ty &srcTy, const ConstVal &src) {
  switch (op) {
  case CastOp::ZExt: case CastOp::Trunc:
    return (src.tag == ConstTag::Bits && dstTy.tag == TyTag::TInt) ? std::optional(canonicalBits(dstTy.width, dstTy.sign, rawBitsOf(src))) : std::nullopt;
  case CastOp::SExt:
    return (src.tag == ConstTag::Bits && dstTy.tag == TyTag::TInt)
               ? std::optional(canonicalBits(dstTy.width, dstTy.sign, static_cast<uint64_t>(toSigned(src.width, rawBitsOf(src))))) : std::nullopt;
  case CastOp::SIToFP: return src.tag == ConstTag::Bits ? intToFp(dstTy, toSigned(src.width, rawBitsOf(src))) : std::nullopt;
  case CastOp::UIToFP: return src.tag == ConstTag::Bits ? intToFp(dstTy, rawBitsOf(src)) : std::nullopt;
  case CastOp::FPToSI: case CastOp::FPToUI:
    if (src.tag == ConstTag::F64 && srcTy.tag == TyTag::TF64 && dstTy.tag == TyTag::TInt) {
      const double d = std::bit_cast<double>(src.f64Bits);
      if (!std::isfinite(d)) return std::nullopt;
      if (op == CastOp::FPToSI && d >= static_cast<double>(widthMinSigned(dstTy.width)) && d < static_cast<double>(widthMaxSigned(dstTy.width)))
        return ConstVal::bits(dstTy.width, Signedness::Signed, static_cast<int64_t>(d));
      if (op == CastOp::FPToUI && d >= 0.0 && (dstTy.width == Width::W64 ? d < 18446744073709551616.0 : d <= static_cast<double>(widthMask(dstTy.width))))
        return ConstVal::bitsU(dstTy.width, static_cast<uint64_t>(d));
    }
    return std::nullopt;
  case CastOp::Bitcast:
    if (src.tag == ConstTag::Bits && dstTy.tag == TyTag::TInt && src.width == dstTy.width) return canonicalBits(dstTy.width, dstTy.sign, rawBitsOf(src));
    if (src.tag == ConstTag::Bits && src.width == Width::W64 && dstTy.tag == TyTag::TF64) return ConstVal::f64FromBits(rawBitsOf(src));
    if (src.tag == ConstTag::F64 && srcTy.tag == TyTag::TF64 && dstTy.tag == TyTag::TInt && dstTy.width == Width::W64) return canonicalBits(Width::W64, dstTy.sign, src.f64Bits);
    if (src.tag == ConstTag::Bits && src.width == Width::W32 && dstTy.tag == TyTag::TChar) return ConstVal::ch(static_cast<uint32_t>(rawBitsOf(src)));
    if (src.tag == ConstTag::Char && dstTy.tag == TyTag::TInt && dstTy.width == Width::W32) return ConstVal::bitsU(Width::W32, src.charVal);
    return std::nullopt;
  case CastOp::NumWiden:
    if (src.tag == ConstTag::Bits && dstTy.tag == TyTag::TBig)
      return ConstVal::big(src.sign == Signedness::Signed ? BigIntVal::fromInt64(toSigned(src.width, rawBitsOf(src))) : BigIntVal::fromUInt64(rawBitsOf(src)));
    if (src.tag == ConstTag::F64 && srcTy.tag == TyTag::TF32 && dstTy.tag == TyTag::TF64)
      return ConstVal::f64(static_cast<double>(std::bit_cast<float>(static_cast<uint32_t>(src.f64Bits))));
    return std::nullopt;
  case CastOp::NumNarrow:
    if (src.tag == ConstTag::Big && dstTy.tag == TyTag::TInt) return canonicalBits(dstTy.width, dstTy.sign, src.intVal.toUInt64());
    if (src.tag == ConstTag::F64 && srcTy.tag == TyTag::TF64 && dstTy.tag == TyTag::TF32)
      return ConstVal::f64FromBits(std::bit_cast<uint32_t>(static_cast<float>(std::bit_cast<double>(src.f64Bits))));
    return std::nullopt;
  }
  return std::nullopt;
}

std::optional<ConstVal> evalExtCallConst(uint32_t symId, const Ty &resTy, std::span<const ConstVal> args) {
  auto fitI64 = [](__int128 v) -> std::optional<ConstVal> {
    return (v >= std::numeric_limits<int64_t>::min() && v <= std::numeric_limits<int64_t>::max()) ? std::optional(ConstVal::big(BigIntVal::fromInt64(static_cast<int64_t>(v)))) : std::nullopt;
  };
  const auto sym = static_cast<BuiltinSym>(symId);
  if (args.size() == 1u) {
    switch (sym) {
    case BuiltinSym::NatFromBig: return args[0].tag == ConstTag::Big ? std::optional(ConstVal::big(args[0].intVal.negative ? BigIntVal::fromInt64(0) : args[0].intVal)) : std::nullopt;
    case BuiltinSym::BigPred: return (args[0].tag == ConstTag::Big && args[0].intVal.fitsInt64()) ? fitI64(static_cast<__int128>(args[0].intVal.toInt64()) - 1) : std::nullopt;
    case BuiltinSym::BigFromIntS: return args[0].tag == ConstTag::Bits ? std::optional(ConstVal::big(BigIntVal::fromInt64(toSigned(args[0].width, rawBitsOf(args[0]))))) : std::nullopt;
    case BuiltinSym::BigFromIntU: return args[0].tag == ConstTag::Bits ? std::optional(ConstVal::big(BigIntVal::fromUInt64(rawBitsOf(args[0])))) : std::nullopt;
    case BuiltinSym::BigToInt: return (args[0].tag == ConstTag::Big && resTy.tag == TyTag::TInt) ? std::optional(canonicalBits(resTy.width, resTy.sign, args[0].intVal.toUInt64())) : std::nullopt;
    case BuiltinSym::StrBytesLen: return args[0].tag == ConstTag::Str ? std::optional(ConstVal::bits(Width::W64, Signedness::Signed, static_cast<int64_t>(args[0].strVal.size()))) : std::nullopt;
    default: return std::nullopt;
    }
  }
  if (args.size() == 2u && args[0].tag == ConstTag::Big && args[1].tag == ConstTag::Big && args[0].intVal.fitsInt64() && args[1].intVal.fitsInt64()) {
    const __int128 a = args[0].intVal.toInt64(), b = args[1].intVal.toInt64();
    if (sym == BuiltinSym::BigAdd) return fitI64(a + b);
    if (sym == BuiltinSym::BigCmp) return ConstVal::bits(Width::W32, Signedness::Signed, a < b ? -1 : (a > b ? 1 : 0));
  }
  return std::nullopt;
}

} // namespace idr::rw
