// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Exact fixed-width integer and IEEE-754 constant folding for Alu and Cast ops.

#include "Opt/RewriteInternal.h"

#include <bit>
#include <cmath>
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
constexpr uint64_t bitShl(Width w, Signedness s, uint64_t a, uint64_t amt) {
  return (s == Signedness::Signed && toSigned(w, amt) < 0) ? movedRight(w, Signedness::Signed, a, bitNeg(w, amt)) : movedLeft(w, a, amt);
}
constexpr uint64_t bitShr(Width w, Signedness s, uint64_t a, uint64_t amt) {
  return (s == Signedness::Signed && toSigned(w, amt) < 0) ? movedLeft(w, a, bitNeg(w, amt)) : movedRight(w, s, a, amt);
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
constexpr bool minusLeadsF64Bits(uint64_t b) {
  return ((b & 0x8000000000000000uLL) != 0) && ((b & 0x7FFFFFFFFFFFFFFFuLL) <= 0x7FF0000000000000uLL);
}

} // namespace

std::optional<ConstVal> evalAluConst(AluOp op, const Ty &resTy, std::span<const ConstVal> args) {
  const bool isF64 = resTy.tag == TyTag::TF64 ||
                     (!args.empty() && args[0].tag == ConstTag::F64 && resTy.tag == TyTag::TBool &&
                      (op == AluOp::FEq || op == AluOp::FNe || op == AluOp::FLt || op == AluOp::FLe || op == AluOp::MinusLeadsF));
  if (isF64) {
    if (args.size() == 1 && args[0].tag == ConstTag::F64) {
      const uint64_t b0 = args[0].f64Bits; const double x = std::bit_cast<double>(b0);
      switch (op) {
      case AluOp::FNeg: return ConstVal::f64FromBits(b0 ^ 0x8000000000000000uLL);
      case AluOp::MinusLeadsF: return ConstVal::boolean(minusLeadsF64Bits(b0));
      case AluOp::Sqrt: return ConstVal::f64(std::sqrt(x)); case AluOp::Sin: return ConstVal::f64(std::sin(x));
      case AluOp::Cos: return ConstVal::f64(std::cos(x));   case AluOp::Tan: return ConstVal::f64(std::tan(x));
      case AluOp::ASin: return ConstVal::f64(std::asin(x)); case AluOp::ACos: return ConstVal::f64(std::acos(x));
      case AluOp::ATan: return ConstVal::f64(std::atan(x)); case AluOp::Exp: return ConstVal::f64(std::exp(x));
      case AluOp::Log: return ConstVal::f64(std::log(x));   case AluOp::Floor: return ConstVal::f64(std::floor(x));
      case AluOp::Ceil: return ConstVal::f64(std::ceil(x)); case AluOp::Recip: return ConstVal::f64(1.0 / x);
      default: return std::nullopt;
      }
    }
    if (args.size() == 2 && args[0].tag == ConstTag::F64 && args[1].tag == ConstTag::F64) {
      const double a = std::bit_cast<double>(args[0].f64Bits), b = std::bit_cast<double>(args[1].f64Bits);
      switch (op) {
      case AluOp::FAdd: return ConstVal::f64(a + b); case AluOp::FSub: return ConstVal::f64(a - b);
      case AluOp::FMul: return ConstVal::f64(a * b); case AluOp::FDiv: return ConstVal::f64(a / b);
      case AluOp::FPow: return ConstVal::f64(std::pow(a, b));
      case AluOp::FEq: return ConstVal::boolean(a == b); case AluOp::FNe: return ConstVal::boolean(a != b);
      case AluOp::FLt: return ConstVal::boolean(a < b);  case AluOp::FLe: return ConstVal::boolean(a <= b);
      case AluOp::Min: return (!std::isnan(a) && !std::isnan(b)) ? std::optional(ConstVal::f64(a <= b ? a : b)) : std::nullopt;
      case AluOp::Max: return (!std::isnan(a) && !std::isnan(b)) ? std::optional(ConstVal::f64(a >= b ? a : b)) : std::nullopt;
      default: return std::nullopt;
      }
    }
    return (op == AluOp::Fma && args.size() == 3 && args[0].tag == ConstTag::F64 && args[1].tag == ConstTag::F64 && args[2].tag == ConstTag::F64)
               ? std::optional(ConstVal::f64(std::fma(std::bit_cast<double>(args[0].f64Bits), std::bit_cast<double>(args[1].f64Bits), std::bit_cast<double>(args[2].f64Bits))))
               : std::nullopt;
  }
  if (resTy.tag == TyTag::TF32) {
    auto f32c = [](float v) { return ConstVal::f64FromBits(std::bit_cast<uint32_t>(v)); };
    auto asF = [&](size_t i) { return std::bit_cast<float>(static_cast<uint32_t>(args[i].f64Bits)); };
    if (args.size() == 1 && args[0].tag == ConstTag::F64) switch (op) {
      case AluOp::FNeg: return ConstVal::f64FromBits(static_cast<uint32_t>(args[0].f64Bits) ^ 0x80000000u);
      case AluOp::Sqrt: return f32c(std::sqrt(asF(0))); case AluOp::Floor: return f32c(std::floor(asF(0)));
      case AluOp::Ceil: return f32c(std::ceil(asF(0))); case AluOp::Recip: return f32c(1.0f / asF(0));
      default: return std::nullopt;
    }
    if (args.size() == 2 && args[0].tag == ConstTag::F64 && args[1].tag == ConstTag::F64) switch (op) {
      case AluOp::FAdd: return f32c(asF(0) + asF(1)); case AluOp::FSub: return f32c(asF(0) - asF(1));
      case AluOp::FMul: return f32c(asF(0) * asF(1)); case AluOp::FDiv: return f32c(asF(0) / asF(1));
      default: return std::nullopt;
    }
    return (op == AluOp::Fma && args.size() == 3 && args[0].tag == ConstTag::F64 && args[1].tag == ConstTag::F64 && args[2].tag == ConstTag::F64)
               ? std::optional(f32c(std::fma(asF(0), asF(1), asF(2)))) : std::nullopt;
  }
  if (args.size() == 1) {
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
  if (args.size() == 2) {
    if (args[0].tag == ConstTag::Bool && args[1].tag == ConstTag::Bool)
      return op == AluOp::Eq ? std::optional(ConstVal::boolean(args[0].boolVal == args[1].boolVal))
           : op == AluOp::Ne ? std::optional(ConstVal::boolean(args[0].boolVal != args[1].boolVal)) : std::nullopt;
    if (args[0].tag == ConstTag::Char && args[1].tag == ConstTag::Char)
      return op == AluOp::Eq ? std::optional(ConstVal::boolean(args[0].charVal == args[1].charVal))
           : op == AluOp::Ne ? std::optional(ConstVal::boolean(args[0].charVal != args[1].charVal)) : std::nullopt;
    if (args[0].tag != ConstTag::Bits || args[1].tag != ConstTag::Bits) return std::nullopt;
    const Width w = args[0].width; const Signedness s = args[0].sign; const uint64_t a = rawBitsOf(args[0]), b = rawBitsOf(args[1]);
    switch (op) {
    case AluOp::Add: return canonicalBits(w, s, a + b); case AluOp::Sub: return canonicalBits(w, s, a - b);
    case AluOp::Mul: return canonicalBits(w, s, a * b); case AluOp::And: return canonicalBits(w, s, a & b);
    case AluOp::Or: return canonicalBits(w, s, a | b);  case AluOp::Xor: return canonicalBits(w, s, a ^ b);
    case AluOp::ShlS: return canonicalBits(w, Signedness::Signed, bitShl(w, Signedness::Signed, a, b));
    case AluOp::ShlU: return canonicalBits(w, Signedness::Unsigned, bitShl(w, Signedness::Unsigned, a, b));
    case AluOp::ShrS: return canonicalBits(w, Signedness::Signed, bitShr(w, Signedness::Signed, a, b));
    case AluOp::ShrU: return canonicalBits(w, Signedness::Unsigned, bitShr(w, Signedness::Unsigned, a, b));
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
  case CastOp::SIToFP:
    if (src.tag != ConstTag::Bits) return std::nullopt;
    return dstTy.tag == TyTag::TF64 ? std::optional(ConstVal::f64(static_cast<double>(toSigned(src.width, rawBitsOf(src)))))
         : dstTy.tag == TyTag::TF32 ? std::optional(ConstVal::f64FromBits(std::bit_cast<uint32_t>(static_cast<float>(toSigned(src.width, rawBitsOf(src)))))) : std::nullopt;
  case CastOp::UIToFP:
    if (src.tag != ConstTag::Bits) return std::nullopt;
    return dstTy.tag == TyTag::TF64 ? std::optional(ConstVal::f64(static_cast<double>(rawBitsOf(src))))
         : dstTy.tag == TyTag::TF32 ? std::optional(ConstVal::f64FromBits(std::bit_cast<uint32_t>(static_cast<float>(rawBitsOf(src))))) : std::nullopt;
  case CastOp::FPToSI:
    if (src.tag == ConstTag::F64 && srcTy.tag == TyTag::TF64 && dstTy.tag == TyTag::TInt) {
      const double d = std::bit_cast<double>(src.f64Bits);
      if (std::isfinite(d) && d >= static_cast<double>(widthMinSigned(dstTy.width)) && d < static_cast<double>(widthMaxSigned(dstTy.width)))
        return ConstVal::bits(dstTy.width, Signedness::Signed, static_cast<int64_t>(d));
    }
    return std::nullopt;
  case CastOp::FPToUI:
    if (src.tag == ConstTag::F64 && srcTy.tag == TyTag::TF64 && dstTy.tag == TyTag::TInt) {
      const double d = std::bit_cast<double>(src.f64Bits);
      if (std::isfinite(d) && d >= 0.0 && (dstTy.width == Width::W64 ? d < 18446744073709551616.0 : d <= static_cast<double>(widthMask(dstTy.width))))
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

} // namespace idr::rw
