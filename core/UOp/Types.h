// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Primitive types, 5-bit effects, BigIntVal, Ty (24 tags), and closed 45-op enums.
#ifndef IDR_UOP_TYPES_H
#define IDR_UOP_TYPES_H

#include <array>
#include <cstdint>
#include <expected>
#include <limits>
#include <string>
#include <vector>

namespace idr {

template <class T>
using Result = std::expected<T, std::string>;

using UOpId = uint32_t;
using RegionId = uint32_t;

inline constexpr UOpId kNoUOp = std::numeric_limits<UOpId>::max();
inline constexpr RegionId kNoRegion = std::numeric_limits<RegionId>::max();

enum class Width : uint8_t { W8 = 0, W16 = 1, W32 = 2, W64 = 3 };
enum class Signedness : uint8_t { Signed = 0, Unsigned = 1 };
enum class OwnershipMode : uint8_t { Borrow = 0, Owned = 1, Unique = 2 };
enum class MemEffect : uint8_t { MemNone = 0, MemRead = 1, MemArgMemRead = 2, MemWrite = 3 };

constexpr uint32_t widthBits(Width w) {
  const auto i = static_cast<uint32_t>(w);
  return i <= 3u ? (8u << i) : 64u;
}

constexpr uint32_t widthBytes(Width w) { return widthBits(w) / 8; }

enum EffectBit : uint8_t {
  EFF_NONE = 0,
  EFF_IO = 1 << 0,
  EFF_CRASH = 1 << 1,
  EFF_DIVERGE = 1 << 2,
  EFF_EXIT = 1 << 3,
  EFF_WAIT = 1 << 4,
};

constexpr bool effectsCanEliminate(uint8_t eff) { return (eff & 0x1Fu) == 0u; }

struct BigIntVal {
  bool negative = false;
  std::vector<uint8_t> magLE;

  static BigIntVal fromInt64(int64_t v);
  static BigIntVal fromUInt64(uint64_t v);
  int64_t toInt64() const;
  uint64_t toUInt64() const;
  bool fitsInt64() const;
  bool isZero() const { return magLE.empty(); }
  std::string toDecimal() const;
  bool operator==(const BigIntVal &o) const = default;
};

enum class TyTag : uint8_t {
  TUnit = 0, TBool = 1, TInt = 2, TF64 = 3, TChar = 4, TBig = 5,
  TStr = 6, TBuilder = 7, THandle = 8, TSum = 9, TProd = 10,
  TArray = 11, TLArray = 12, TBuffer = 13, TIORef = 14, TIOArray = 15,
  TClosure = 16, TMemo = 17, THolePtr = 18, TReuseTok = 19, TForeign = 20,
  TF32 = 21, TF16 = 22, TBF16 = 23,
};

struct Ty {
  TyTag tag = TyTag::TUnit;
  Width width = Width::W64;
  Signedness sign = Signedness::Signed;
  uint32_t meta = 0;
  std::vector<Ty> elems;

  bool operator==(const Ty &o) const = default;

  static Ty unit() { return Ty{TyTag::TUnit, Width::W64, Signedness::Signed, 0, {}}; }
  static Ty boolean() { return Ty{TyTag::TBool, Width::W8, Signedness::Unsigned, 0, {}}; }
  static Ty integer(Width w, Signedness s) { return Ty{TyTag::TInt, w, s, 0, {}}; }
  static Ty i8() { return integer(Width::W8, Signedness::Signed); }
  static Ty u8() { return integer(Width::W8, Signedness::Unsigned); }
  static Ty i16() { return integer(Width::W16, Signedness::Signed); }
  static Ty u16() { return integer(Width::W16, Signedness::Unsigned); }
  static Ty i32() { return integer(Width::W32, Signedness::Signed); }
  static Ty u32() { return integer(Width::W32, Signedness::Unsigned); }
  static Ty i64() { return integer(Width::W64, Signedness::Signed); }
  static Ty u64() { return integer(Width::W64, Signedness::Unsigned); }
  static Ty f64() { return Ty{TyTag::TF64, Width::W64, Signedness::Signed, 0, {}}; }
  static Ty f32() { return Ty{TyTag::TF32, Width::W32, Signedness::Signed, 0, {}}; }
  static Ty f16() { return Ty{TyTag::TF16, Width::W16, Signedness::Signed, 0, {}}; }
  static Ty bf16() { return Ty{TyTag::TBF16, Width::W16, Signedness::Signed, 0, {}}; }
  static Ty ch() { return Ty{TyTag::TChar, Width::W32, Signedness::Unsigned, 0, {}}; }
  static Ty big() { return Ty{TyTag::TBig, Width::W64, Signedness::Signed, 0, {}}; }
  static Ty str() { return Ty{TyTag::TStr, Width::W64, Signedness::Signed, 0, {}}; }
  static Ty builder() { return Ty{TyTag::TBuilder, Width::W64, Signedness::Signed, 0, {}}; }
  static Ty handle() { return Ty{TyTag::THandle, Width::W64, Signedness::Signed, 0, {}}; }
  static Ty sum(uint32_t id) { return Ty{TyTag::TSum, Width::W64, Signedness::Signed, id, {}}; }
  static Ty prod(std::vector<Ty> fs) { return Ty{TyTag::TProd, Width::W64, Signedness::Signed, 0, std::move(fs)}; }
  static Ty array(uint32_t rank, Ty el) { return Ty{TyTag::TArray, Width::W64, Signedness::Signed, rank, {std::move(el)}}; }
  static Ty larray(uint32_t rank, Ty el) { return Ty{TyTag::TLArray, Width::W64, Signedness::Signed, rank, {std::move(el)}}; }
  static Ty buffer() { return Ty{TyTag::TBuffer, Width::W64, Signedness::Signed, 0, {}}; }
  static Ty ioref(Ty el) { return Ty{TyTag::TIORef, Width::W64, Signedness::Signed, 0, {std::move(el)}}; }
  static Ty ioarray(Ty el) { return Ty{TyTag::TIOArray, Width::W64, Signedness::Signed, 0, {std::move(el)}}; }
  static Ty closure(uint32_t id) { return Ty{TyTag::TClosure, Width::W64, Signedness::Signed, id, {}}; }
  static Ty memo(Ty el) { return Ty{TyTag::TMemo, Width::W64, Signedness::Signed, 0, {std::move(el)}}; }
  static Ty holePtr(Ty el) { return Ty{TyTag::THolePtr, Width::W64, Signedness::Signed, 0, {std::move(el)}}; }
  static Ty reuseTok() { return Ty{TyTag::TReuseTok, Width::W64, Signedness::Signed, 0, {}}; }
  static Ty foreign(uint32_t id) { return Ty{TyTag::TForeign, Width::W64, Signedness::Signed, id, {}}; }
};

namespace detail {
enum TyFlag : uint8_t {
  kTyScrut = 1u << 2, kTyUnbox = 1u << 3, kTyManaged = 1u << 4, kTyGpu = 1u << 5, kTyDmp = 1u << 6,
};
// Indexed by TyTag (0..23): low 2 bits = floatRank (0..3), upper bits = TyFlag.
inline constexpr std::array<uint8_t, 24> kTyFlags = {{
    kTyUnbox | kTyGpu,              kTyScrut | kTyUnbox | kTyGpu,   kTyScrut | kTyUnbox | kTyGpu,
    3u | kTyUnbox | kTyGpu,         kTyScrut | kTyUnbox,            kTyManaged | kTyDmp,
    kTyManaged | kTyDmp,            kTyManaged,                     kTyUnbox,
    kTyManaged | kTyDmp,            kTyManaged,                     kTyManaged | kTyDmp,
    kTyManaged | kTyDmp,            kTyManaged | kTyDmp,            kTyManaged | kTyDmp,
    kTyManaged | kTyDmp,            kTyManaged | kTyDmp,            kTyManaged | kTyDmp,
    kTyUnbox | kTyManaged,          kTyUnbox | kTyManaged,          kTyManaged,
    2u | kTyUnbox | kTyGpu,         1u | kTyUnbox | kTyGpu,         1u | kTyUnbox | kTyGpu,
}};
static_assert(static_cast<size_t>(TyTag::TBF16) + 1 == kTyFlags.size(), "TyTag flag table sync");
constexpr uint8_t tyFlags(const Ty &t) {
  const auto i = static_cast<size_t>(t.tag);
  return i < kTyFlags.size() ? kTyFlags[i] : kTyManaged;
}
} // namespace detail

constexpr uint32_t floatRank(const Ty &t) { return detail::tyFlags(t) & 3u; }
constexpr bool isFloatTy(const Ty &t) { return floatRank(t) != 0u; }
constexpr bool isScrutTy(const Ty &t) { return (detail::tyFlags(t) & detail::kTyScrut) != 0u; }
constexpr bool isUnboxedScalar(const Ty &t) { return (detail::tyFlags(t) & detail::kTyUnbox) != 0u; }
constexpr bool isManagedTy(const Ty &t) { return (detail::tyFlags(t) & detail::kTyManaged) != 0u; }
constexpr bool isGpuScalarTy(const Ty &t) { return (detail::tyFlags(t) & detail::kTyGpu) != 0u; }
inline bool isGpuParamTy(const Ty &t) {
  return ((t.tag == TyTag::TArray || t.tag == TyTag::TLArray) && !t.elems.empty())
             ? isGpuScalarTy(t.elems[0]) : isGpuScalarTy(t);
}
constexpr bool isDmpPtrTy(const Ty &t) { return (detail::tyFlags(t) & detail::kTyDmp) != 0u; }

bool canBitcastTy(const Ty &a, const Ty &b);
std::string showTy(const Ty &t);

enum class Op : uint8_t {
  Const = 0, Param = 1, Alu = 2, Cast = 3, Where = 4,
  Join = 5, Loop = 6, Jump = 7, Switch = 8, Return = 9,
  Call = 10, TailCall = 11, Guard = 12, Crash = 13, Unreachable = 14,
  Wait = 15, Con = 16, Field = 17, Tag = 18, Lambda = 19,
  Apply = 20, MemoDelay = 21, MemoForce = 22, ArrayBuild = 23, ArrayIndex = 24,
  ArrayView = 25, Range = 26, Reduce = 27, Barrier = 28, Alloc = 29,
  Load = 30, Store = 31, Exchange = 32, Swap = 33, ArrayUpdate = 34,
  StrConcat = 35, StrWrite = 36, Dup = 37, Drop = 38, IsUnique = 39,
  Reset = 40, Reuse = 41, Hole = 42, FrameOp = 43, ExtCall = 44,
};

inline constexpr uint8_t kNumOps = 45;
static_assert(static_cast<uint8_t>(Op::ExtCall) + 1 == kNumOps, "closed 45-op algebra");

enum class AluOp : uint8_t {
  Neg = 0, BitNot = 1, Not = 2, FNeg = 3,
  Sqrt = 4, Sin = 5, Cos = 6, Tan = 7, ASin = 8, ACos = 9, ATan = 10,
  Exp = 11, Log = 12, Floor = 13, Ceil = 14, Recip = 15,
  ToCharS = 16, ToCharU = 17, MinusLeadsS = 18, MinusLeadsF = 19,
  Add = 20, Sub = 21, Mul = 22, UDiv = 23, URem = 24, EuclidDiv = 25, EuclidMod = 26,
  FAdd = 27, FSub = 28, FMul = 29, FDiv = 30, FPow = 31,
  And = 32, Or = 33, Xor = 34, ShlS = 35, ShlU = 36, ShrS = 37, ShrU = 38,
  Eq = 39, Ne = 40, SLt = 41, SLe = 42, ULt = 43, ULe = 44,
  FEq = 45, FNe = 46, FLt = 47, FLe = 48, Min = 49, Max = 50, Fma = 51,
};

enum class CastOp : uint8_t {
  ZExt = 0, SExt = 1, Trunc = 2, SIToFP = 3, UIToFP = 4,
  FPToSI = 5, FPToUI = 6, Bitcast = 7, NumWiden = 8, NumNarrow = 9,
};

enum class GuardKind : uint8_t {
  NonZero = 0, InBounds = 1, InRange = 2, NonEmpty = 3,
  Finite = 4, FitsByte = 5, HoldsString = 6, DistinctBuf = 7,
};

enum class CrashCause : uint8_t {
  DivisionByZero = 0, IndexOutOfBounds = 1, StringIndexOutOfRange = 2,
  HeadOfEmptyString = 3, TailOfEmptyString = 4, ByteRangeOutsideBuffer = 5,
  NonFiniteCast = 6, NotAString = 7, NoClauseMatched = 8,
  SuspensionForcedItself = 9, ExitStatusOutOfRange = 10, PremiseFalse = 11, UserMessage = 12,
};

enum class MemoMode : uint8_t { Shared = 0, Consume = 1 };
enum class AxisKind : uint8_t { Loop = 0, Unroll = 1, Upcast = 2, Thread = 3, Global = 4, Local = 5, Warp = 6, Tensor = 7 };
enum class AcOp : uint8_t { Add = 0, Mul = 1, Min = 2, Max = 3, And = 4, Or = 5, Xor = 6 };
enum class AllocKind : uint8_t { HeapUncounted = 0, HeapObject = 1, Buffer = 2, IORef = 3, IOArray = 4, Arena = 5, Local = 6 };
enum class LoadMode : uint8_t { Borrow = 0, MaybeCell = 1, UnalignedBytes = 2 };
enum class StoreMode : uint8_t { Raw = 0, UnalignedBytes = 1 };
enum class DropKind : uint8_t { Full = 0, UniqueDeep = 1, Unshare = 2, Token = 3, MaybeToken = 4 };
enum class HoleKind : uint8_t { Root = 0, Field = 1, Fill = 2, Take = 3 };
enum class FrameKind : uint8_t { Push = 0, Top = 1, Pop = 2, FieldLoad = 3, FieldStore = 4 };
enum class RegionKind : uint8_t {
  FnBody = 0, Join = 1, Loop = 2, SwitchArm = 3, Lambda = 4, Memo = 5,
  ArrayBody = 6, RangeBody = 7, ReduceBody = 8, UpdateBody = 9, WaitResume = 10, WaitCancel = 11,
};
enum class Phase : uint8_t { PreDefunc = 0, PostDefunc = 1, PostArrays = 2, PostTRMC = 3, PostMemory = 4, PostFrames = 5 };
enum class OpRole : uint8_t { RoleParam = 0, RolePure = 1, RoleStmt = 2, RoleTerm = 3 };

enum NodeFlag : uint16_t {
  NF_NONE = 0,
  NF_STATIC_CELL = 1u << 0,
  NF_MUST_TAIL = 1u << 1,
  NF_GPU_KERNEL = 1u << 2,
  NF_TRMC_LOOP = 1u << 3,
  NF_INVARIANT_LOAD = 1u << 4,
  NF_NOALIAS = 1u << 5,
  NF_ASYNC_COPY = 1u << 6,
  NF_TENSOR_MMA = 1u << 7,
  NF_FRAME_STACK = 1u << 8,
};

} // namespace idr

#endif // IDR_UOP_TYPES_H
