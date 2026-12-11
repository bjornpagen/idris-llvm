// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Internal helpers, Ty/Arg wire schemas, and verifier hooks shared among core/UOp/*.cpp.
#ifndef IDR_UOP_INTERNAL_H
#define IDR_UOP_INTERNAL_H

#include "UOp/ExtSym.h"
#include "UOp/Meta.h"

#include <array>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <vector>

namespace idr::detail {

inline constexpr std::array<uint8_t, 4> kUirMagic = {{0x55, 0x49, 0x52, 0x01}};
inline constexpr std::array<uint8_t, 5> kUirModMagic = {{0x55, 0x49, 0x52, 0x4D, 0x01}};

enum class TyKind : uint8_t { Leaf = 0, Int = 1, Meta = 2, Unary = 3, MetaUnary = 4, Prod = 5 };
struct TyDesc { std::string_view name; TyKind kind; Width width; Signedness sign; };

// Indexed by TyTag (0..23): single source for showTy, encodeTy, and decodeTy.
inline constexpr std::array<TyDesc, 24> kTyDesc = {{
    {"unit", TyKind::Leaf, Width::W64, Signedness::Signed},       {"bool", TyKind::Leaf, Width::W8, Signedness::Unsigned},
    {"", TyKind::Int, Width::W64, Signedness::Signed},            {"f64", TyKind::Leaf, Width::W64, Signedness::Signed},
    {"char", TyKind::Leaf, Width::W32, Signedness::Unsigned},     {"big", TyKind::Leaf, Width::W64, Signedness::Signed},
    {"str", TyKind::Leaf, Width::W64, Signedness::Signed},        {"builder", TyKind::Leaf, Width::W64, Signedness::Signed},
    {"handle", TyKind::Leaf, Width::W64, Signedness::Signed},     {"sum#", TyKind::Meta, Width::W64, Signedness::Signed},
    {"prod", TyKind::Prod, Width::W64, Signedness::Signed},       {"arr<", TyKind::MetaUnary, Width::W64, Signedness::Signed},
    {"larr<", TyKind::MetaUnary, Width::W64, Signedness::Signed}, {"buf", TyKind::Leaf, Width::W64, Signedness::Signed},
    {"ioref<", TyKind::Unary, Width::W64, Signedness::Signed},    {"ioarr<", TyKind::Unary, Width::W64, Signedness::Signed},
    {"clos#", TyKind::Meta, Width::W64, Signedness::Signed},      {"memo<", TyKind::Unary, Width::W64, Signedness::Signed},
    {"hole<", TyKind::Unary, Width::W64, Signedness::Signed},     {"reuse_tok", TyKind::Leaf, Width::W64, Signedness::Signed},
    {"foreign#", TyKind::Meta, Width::W64, Signedness::Signed},   {"f32", TyKind::Leaf, Width::W32, Signedness::Signed},
    {"f16", TyKind::Leaf, Width::W16, Signedness::Signed},        {"bf16", TyKind::Leaf, Width::W16, Signedness::Signed},
}};

// Indexed by ArgTag (0..30): single source for encodeArg and decodeArg wire layout.
struct ArgWireSpec { const char *fmt; uint8_t subMax; const char *subLabel; };
inline constexpr std::array<ArgWireSpec, 31> kArgWire = {{
    {"", 0, ""}, {"C", 0, ""}, {"as", 2, "ownership"}, {"s", 51, "alu"}, {"s", 9, "cast"},
    {"s2L", 7, "guard"}, {"2L", 0, ""}, {"f", 0, ""}, {"aN", 0, ""}, {"aN", 0, ""},
    {"b", 0, ""}, {"b", 0, ""}, {"W", 0, ""}, {"bc", 0, ""}, {"abM", 0, ""},
    {"abc", 0, ""}, {"ab", 0, ""}, {"fb", 0, ""}, {"sL", 1, "memo"}, {"ab", 0, ""},
    {"a", 0, ""}, {"sb", 7, "axis"}, {"sb", 6, "acop"}, {"s", 6, "alloc"}, {"s", 2, "load"},
    {"s", 1, "store"}, {"b", 0, ""}, {"s", 4, "drop"}, {"abM", 0, ""}, {"H", 3, "hole"},
    {"sa", 4, "frame"},
}};

constexpr bool isHeapReadOp(Op op) { return op == Op::Field || op == Op::Tag || op == Op::ArrayIndex; }
constexpr bool isIsolatedRegionKind(RegionKind rk) {
  return rk == RegionKind::UpdateBody || rk == RegionKind::Lambda || rk == RegionKind::Memo;
}
constexpr bool isStrictlyLinearTy(const Ty &t) {
  return t.tag == TyTag::TReuseTok || t.tag == TyTag::THolePtr || t.tag == TyTag::TBuilder;
}
constexpr uint64_t widthMaskU64(Width w) {
  const uint32_t bits = widthBits(w);
  return bits >= 64u ? ~uint64_t{0} : ((uint64_t{1} << bits) - 1u);
}

void normalizeBig(BigIntVal &v);
int compareBig(const BigIntVal &a, const BigIntVal &b);
void utf8ToCodePoints(std::string_view s, std::vector<uint32_t> &out);
bool appendCodePointUtf8(uint32_t cp, std::string &out);

using ChildCheckFn = std::optional<std::string> (*)(const void *ctx, RegionId par, RegionKind rk, RegionId ch);
std::optional<std::string> verifyNodeTyping(const FnGraph &fg, const UIRModule *mod,
                                            const UOpNode &nd, std::span<const Ty> tys,
                                            const ExtSym *extSym, ChildCheckFn checkChild,
                                            const void *checkCtx);

} // namespace idr::detail

#endif // IDR_UOP_INTERNAL_H
