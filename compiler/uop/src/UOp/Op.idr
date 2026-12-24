-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Closed 38-op Scoped-Region UOp opcode algebra, single-source sub-enum codecs
||| with converse canonicality, data-driven ALU/Cast/Guard/Drop typing rules,
||| and unified zero-wildcard `OpSpec` role/memory/phase/effect tables.
|||
||| Scalar families require a defined operand at admission before interning.
||| `OpHole` handles TRMC destinations. Only `OpReset` mints `TReuseTok`.
module UOp.Op

import Data.Bits
import Data.List
import Data.Maybe
import Decidable.Equality
import UOp.Bits
import UOp.Effects
import UOp.Types

%default total

-- Single-source wire-code table decoding and universal converse canonicality

public export
decodeCodeTable : (a -> Bits8) -> List a -> Bits8 -> Maybe a
decodeCodeTable _    []        _ = Nothing
decodeCodeTable code (x :: xs) b =
  case decEq (code x) b of
    Yes _ => Just x
    No  _ => decodeCodeTable code xs b

public export
0 decodeCodeTableCanon : (code : a -> Bits8) -> (xs : List a) -> (b : Bits8) -> (x : a) ->
                         decodeCodeTable code xs b = Just x -> code x = b
decodeCodeTableCanon _    []        _ _ prf = absurd prf
decodeCodeTableCanon code (y :: ys) b x prf with (decEq (code y) b)
  _ | Yes eq = case prf of Refl => eq
  _ | No  _  = decodeCodeTableCanon code ys b x prf

-- Closed 38-op opcode set (hard cap <= 45)

public export
data Op
  -- Group 1: Values & Pure Scalar (4)
  = OpConst
  | OpAlu
  | OpCast
  | OpWhere
  -- Group 2: Structured Regions, Control & Guards (7)
  | OpJump
  | OpSwitch
  | OpReturn
  | OpCall
  | OpTailCall
  | OpGuard
  | OpCrash
  -- Group 3: ADTs, Closures & Suspensions (7)
  | OpCon
  | OpField
  | OpTag
  | OpLambda
  | OpApply
  | OpMemoDelay
  | OpMemoForce
  -- Group 4: Pull-Arrays, Rangeify Kernels, Linear Mutable Memory & Hardware Primitives (12)
  | OpArrayBuild
  | OpArrayIndex
  | OpArrayView
  | OpRange
  | OpReduce
  | OpSync
  | OpAlloc
  | OpLoad
  | OpStore
  | OpExchange
  | OpArrayUpdate
  | OpShuffle
  -- Group 5: Perceus RC, FBIP Reuse, TRMC Holes & LIFO Frames (7)
  | OpDup
  | OpDrop
  | OpIsUnique
  | OpReset
  | OpReuse
  | OpHole
  | OpFrameOp
  -- Group 6: Builtin or Rust call (1)
  | OpExtCall

public export
opCode : Op -> Bits8
opCode OpConst       = 0
opCode OpAlu         = 2
opCode OpCast        = 3
opCode OpWhere       = 4
opCode OpJump        = 7
opCode OpSwitch      = 8
opCode OpReturn      = 9
opCode OpCall        = 10
opCode OpTailCall    = 11
opCode OpGuard       = 12
opCode OpCrash       = 13
opCode OpCon         = 16
opCode OpField       = 17
opCode OpTag         = 18
opCode OpLambda      = 19
opCode OpApply       = 20
opCode OpMemoDelay   = 21
opCode OpMemoForce   = 22
opCode OpArrayBuild  = 23
opCode OpArrayIndex  = 24
opCode OpArrayView   = 25
opCode OpRange       = 26
opCode OpReduce      = 27
opCode OpSync     = 45
opCode OpAlloc       = 29
opCode OpLoad        = 30
opCode OpStore       = 31
opCode OpExchange    = 32
opCode OpArrayUpdate = 34
opCode OpShuffle     = 35
opCode OpDup         = 37
opCode OpDrop        = 38
opCode OpIsUnique    = 39
opCode OpReset       = 40
opCode OpReuse       = 41
opCode OpHole        = 42
opCode OpFrameOp     = 43
opCode OpExtCall     = 44

public export
allOps : List Op
allOps =
  [ OpConst, OpAlu, OpCast, OpWhere
  , OpJump, OpSwitch, OpReturn, OpCall, OpTailCall
  , OpGuard, OpCrash
  , OpCon, OpField, OpTag, OpLambda, OpApply, OpMemoDelay, OpMemoForce
  , OpArrayBuild, OpArrayIndex, OpArrayView, OpRange, OpReduce, OpSync
  , OpAlloc, OpLoad, OpStore, OpExchange, OpArrayUpdate
  , OpShuffle
  , OpDup, OpDrop, OpIsUnique, OpReset, OpReuse, OpHole, OpFrameOp
  , OpExtCall
  ]

public export
opFromCode : Bits8 -> Maybe Op
opFromCode = decodeCodeTable opCode allOps

public export
0 opFromCodeCanon : (b : Bits8) -> (o : Op) -> opFromCode b = Just o -> opCode o = b
opFromCodeCanon = decodeCodeTableCanon opCode allOps

public export
Eq Op where
  a == b = opCode a == opCode b

public export
opName : Op -> String
opName OpConst       = "const"
opName OpAlu         = "alu"
opName OpCast        = "cast"
opName OpWhere       = "where"
opName OpJump        = "jump"
opName OpSwitch      = "switch"
opName OpReturn      = "return"
opName OpCall        = "call"
opName OpTailCall    = "tail_call"
opName OpGuard       = "guard"
opName OpCrash       = "crash"
opName OpCon         = "con"
opName OpField       = "field"
opName OpTag         = "tag"
opName OpLambda      = "lambda"
opName OpApply       = "apply"
opName OpMemoDelay   = "memo_delay"
opName OpMemoForce   = "memo_force"
opName OpArrayBuild  = "array_build"
opName OpArrayIndex  = "array_index"
opName OpArrayView   = "array_view"
opName OpRange       = "range"
opName OpReduce      = "reduce"
opName OpSync     = "sync"
opName OpAlloc       = "alloc"
opName OpLoad        = "load"
opName OpStore       = "store"
opName OpExchange    = "exchange"
opName OpArrayUpdate = "array_update"
opName OpShuffle     = "shuffle"
opName OpDup         = "dup"
opName OpDrop        = "drop"
opName OpIsUnique    = "is_unique"
opName OpReset       = "reset"
opName OpReuse       = "reuse"
opName OpHole        = "hole"
opName OpFrameOp     = "frame_op"
opName OpExtCall     = "ext_call"

public export
Show Op where
  show = opName

-- Exhaustive sub-opcode enums with single-source binary codes and ASCII names

public export
data AluOp
  -- Unary (24): integer, boolean, IEEE/SFU float, bit manipulation, vector splat
  = AluNeg | AluBitNot | AluNot | AluFNeg
  | AluSqrt | AluSin | AluCos | AluTan | AluASin | AluACos | AluATan
  | AluExp | AluLog | AluFloor | AluCeil | AluRecip
  | AluPopcnt | AluClz | AluCtz | AluBswap
  | AluExp2 | AluLog2 | AluRsqrt | AluSplat
  -- Binary (37): integer, float, bitwise, shift, rotate, mul-hi, comparisons, min/max, vector/LUT
  | AluAdd | AluSub | AluMul | AluUDiv | AluURem | AluEuclidDiv | AluEuclidMod
  | AluFAdd | AluFSub | AluFMul | AluFDiv | AluFPow
  | AluAnd | AluOr | AluXor | AluShlS | AluShlU | AluShrS | AluShrU
  | AluEq | AluNe | AluSLt | AluSLe | AluULt | AluULe
  | AluFEq | AluFNe | AluFLt | AluFLe
  | AluMin | AluMax
  | AluRotl | AluMulHi | AluLut4 | AluExtract | AluZipLo | AluZipHi
  -- Ternary (4): fused multiply-add, 3-input bitwise LUT, byte permute, vector lane insert
  | AluFma
  | AluLop3 Bits8
  | AluPrmt
  | AluInsert

public export
data AluArity = Arity1 | Arity2 | Arity3

public export
data AluWireKind = WireSingle | WireImm Bits8

||| Single authoritative specification per ALU op: wire byte, arity (1..3),
||| non-zero divisor requirement, and wire framing (only code 62 carries an immediate).
public export
record AluSpec where
  constructor MkAluSpec
  code        : Bits8
  arity       : AluArity
  nonZero     : Bool
  wire        : AluWireKind
  0 wireValid : Not (code = 62) -> wire = WireSingle

public export
singleAlu : Bits8 -> AluArity -> Bool -> AluSpec
singleAlu c ar nz = MkAluSpec c ar nz WireSingle (\_ => Refl)

public export
aluSpec : AluOp -> AluSpec
aluSpec AluNeg        = singleAlu 0  Arity1 False
aluSpec AluBitNot     = singleAlu 1  Arity1 False
aluSpec AluNot        = singleAlu 2  Arity1 False
aluSpec AluFNeg       = singleAlu 3  Arity1 False
aluSpec AluSqrt       = singleAlu 4  Arity1 False
aluSpec AluSin        = singleAlu 5  Arity1 False
aluSpec AluCos        = singleAlu 6  Arity1 False
aluSpec AluTan        = singleAlu 7  Arity1 False
aluSpec AluASin       = singleAlu 8  Arity1 False
aluSpec AluACos       = singleAlu 9  Arity1 False
aluSpec AluATan       = singleAlu 10 Arity1 False
aluSpec AluExp        = singleAlu 11 Arity1 False
aluSpec AluLog        = singleAlu 12 Arity1 False
aluSpec AluFloor      = singleAlu 13 Arity1 False
aluSpec AluCeil       = singleAlu 14 Arity1 False
aluSpec AluRecip      = singleAlu 15 Arity1 False
aluSpec AluPopcnt     = singleAlu 16 Arity1 False
aluSpec AluClz        = singleAlu 17 Arity1 False
aluSpec AluCtz        = singleAlu 18 Arity1 False
aluSpec AluBswap      = singleAlu 19 Arity1 False
aluSpec AluExp2       = singleAlu 20 Arity1 False
aluSpec AluLog2       = singleAlu 21 Arity1 False
aluSpec AluRsqrt      = singleAlu 22 Arity1 False
aluSpec AluSplat      = singleAlu 23 Arity1 False
aluSpec AluAdd        = singleAlu 24 Arity2 False
aluSpec AluSub        = singleAlu 25 Arity2 False
aluSpec AluMul        = singleAlu 26 Arity2 False
aluSpec AluUDiv       = singleAlu 27 Arity2 True
aluSpec AluURem       = singleAlu 28 Arity2 True
aluSpec AluEuclidDiv  = singleAlu 29 Arity2 True
aluSpec AluEuclidMod  = singleAlu 30 Arity2 True
aluSpec AluFAdd       = singleAlu 31 Arity2 False
aluSpec AluFSub       = singleAlu 32 Arity2 False
aluSpec AluFMul       = singleAlu 33 Arity2 False
aluSpec AluFDiv       = singleAlu 34 Arity2 False
aluSpec AluFPow       = singleAlu 35 Arity2 False
aluSpec AluAnd        = singleAlu 36 Arity2 False
aluSpec AluOr         = singleAlu 37 Arity2 False
aluSpec AluXor        = singleAlu 38 Arity2 False
aluSpec AluShlS       = singleAlu 39 Arity2 False
aluSpec AluShlU       = singleAlu 40 Arity2 False
aluSpec AluShrS       = singleAlu 41 Arity2 False
aluSpec AluShrU       = singleAlu 42 Arity2 False
aluSpec AluEq         = singleAlu 43 Arity2 False
aluSpec AluNe         = singleAlu 44 Arity2 False
aluSpec AluSLt        = singleAlu 45 Arity2 False
aluSpec AluSLe        = singleAlu 46 Arity2 False
aluSpec AluULt        = singleAlu 47 Arity2 False
aluSpec AluULe        = singleAlu 48 Arity2 False
aluSpec AluFEq        = singleAlu 49 Arity2 False
aluSpec AluFNe        = singleAlu 50 Arity2 False
aluSpec AluFLt        = singleAlu 51 Arity2 False
aluSpec AluFLe        = singleAlu 52 Arity2 False
aluSpec AluMin        = singleAlu 53 Arity2 False
aluSpec AluMax        = singleAlu 54 Arity2 False
aluSpec AluRotl       = singleAlu 55 Arity2 False
aluSpec AluMulHi      = singleAlu 56 Arity2 False
aluSpec AluLut4       = singleAlu 57 Arity2 False
aluSpec AluExtract    = singleAlu 58 Arity2 False
aluSpec AluZipLo      = singleAlu 59 Arity2 False
aluSpec AluZipHi      = singleAlu 60 Arity2 False
aluSpec AluFma        = singleAlu 61 Arity3 False
aluSpec (AluLop3 imm) = MkAluSpec 62 Arity3 False (WireImm imm) (\neq => void (neq Refl))
aluSpec AluPrmt       = singleAlu 63 Arity3 False
aluSpec AluInsert     = singleAlu 64 Arity3 False

public export
aluOpCode : AluOp -> Bits8
aluOpCode a = (aluSpec a).code

||| All 64 single-byte ALU opcodes (excludes `AluLop3`, whose code 62 carries an
||| immediate byte and decodes via `decodeAluOp`).
public export
allSingleAluOps : List AluOp
allSingleAluOps =
  [ AluNeg, AluBitNot, AluNot, AluFNeg
  , AluSqrt, AluSin, AluCos, AluTan, AluASin, AluACos, AluATan
  , AluExp, AluLog, AluFloor, AluCeil, AluRecip
  , AluPopcnt, AluClz, AluCtz, AluBswap
  , AluExp2, AluLog2, AluRsqrt, AluSplat
  , AluAdd, AluSub, AluMul, AluUDiv, AluURem, AluEuclidDiv, AluEuclidMod
  , AluFAdd, AluFSub, AluFMul, AluFDiv, AluFPow
  , AluAnd, AluOr, AluXor, AluShlS, AluShlU, AluShrS, AluShrU
  , AluEq, AluNe, AluSLt, AluSLe, AluULt, AluULe
  , AluFEq, AluFNe, AluFLt, AluFLe
  , AluMin, AluMax
  , AluRotl, AluMulHi, AluLut4, AluExtract, AluZipLo, AluZipHi
  , AluFma, AluPrmt, AluInsert
  ]

public export
aluOpFromCode : Bits8 -> Maybe AluOp
aluOpFromCode = decodeCodeTable aluOpCode allSingleAluOps

public export
0 aluOpFromCodeCanon : (b : Bits8) -> (a : AluOp) -> aluOpFromCode b = Just a -> aluOpCode a = b
aluOpFromCodeCanon = decodeCodeTableCanon aluOpCode allSingleAluOps

||| Code 62 belongs exclusively to 2-byte `AluLop3 imm` and never decodes as a 1-byte ALU op.
public export
0 aluOpFromCodeLop3Absent : aluOpFromCode 62 = Nothing
aluOpFromCodeLop3Absent = Refl

public export
encodeAluOp : AluOp -> List Bits8
encodeAluOp a = case (aluSpec a).wire of
  WireSingle  => [(aluSpec a).code]
  WireImm imm => [(aluSpec a).code, imm]

||| Closed binary wire decode error for ALU opcodes.
public export
data AluWireErr = AluEOF | AluTruncatedLop3 | AluInvalidCode Bits8

public export
Eq AluWireErr where
  AluEOF           == AluEOF           = True
  AluEOF           == AluTruncatedLop3 = False
  AluEOF           == AluInvalidCode _ = False
  AluTruncatedLop3 == AluEOF           = False
  AluTruncatedLop3 == AluTruncatedLop3 = True
  AluTruncatedLop3 == AluInvalidCode _ = False
  AluInvalidCode _ == AluEOF           = False
  AluInvalidCode _ == AluTruncatedLop3 = False
  AluInvalidCode a == AluInvalidCode b = a == b

public export
Show AluWireErr where
  show AluEOF             = "wire: unexpected EOF reading alu"
  show AluTruncatedLop3   = "wire: truncated lop3 immediate"
  show (AluInvalidCode b) = "wire: invalid alu code " ++ show b

public export
decodeAluOp : List Bits8 -> Either AluWireErr (AluOp, List Bits8)
decodeAluOp []          = Left AluEOF
decodeAluOp (b :: rest) =
  case decEq b 62 of
    Yes _ => case rest of
      imm :: tail => Right (AluLop3 imm, tail)
      []          => Left AluTruncatedLop3
    No  _ => case aluOpFromCode b of
      Just a  => Right (a, rest)
      Nothing => Left (AluInvalidCode b)

||| Converse canonicality for full multi-byte `decodeAluOp` (including `AluLop3` code 62).
public export
0 decodeAluOpCanon : (bs : List Bits8) -> (a : AluOp) -> (rest : List Bits8) ->
                     decodeAluOp bs = Right (a, rest) -> encodeAluOp a ++ rest = bs
decodeAluOpCanon []          _ _ prf = absurd prf
decodeAluOpCanon (b :: tail) a rest prf with (decEq b 62)
  _ | Yes eq with (tail)
    _ | []        = absurd prf
    _ | imm :: r  = case prf of Refl => rewrite eq in Refl
  _ | No neq with (aluOpFromCode b) proof hit
    _ | Nothing = absurd prf
    _ | Just a' =
      case prf of
        Refl =>
          let codeEq : ((aluSpec a').code = b)
              codeEq = aluOpFromCodeCanon b a' hit
              not62  : Not ((aluSpec a').code = 62)
              not62 eq62 = neq (trans (sym codeEq) eq62)
              wireEq : ((aluSpec a').wire = WireSingle)
              wireEq = (aluSpec a').wireValid not62
          in rewrite wireEq in rewrite codeEq in Refl

public export
Eq AluOp where
  AluLop3 a == AluLop3 b = a == b
  a         == b         = aluOpCode a == aluOpCode b

public export
aluOpName : AluOp -> String
aluOpName AluNeg        = "neg"
aluOpName AluBitNot     = "bitnot"
aluOpName AluNot        = "not"
aluOpName AluFNeg       = "fneg"
aluOpName AluSqrt       = "sqrt"
aluOpName AluSin        = "sin"
aluOpName AluCos        = "cos"
aluOpName AluTan        = "tan"
aluOpName AluASin       = "asin"
aluOpName AluACos       = "acos"
aluOpName AluATan       = "atan"
aluOpName AluExp        = "exp"
aluOpName AluLog        = "log"
aluOpName AluFloor      = "floor"
aluOpName AluCeil       = "ceil"
aluOpName AluRecip      = "recip"
aluOpName AluPopcnt     = "popcnt"
aluOpName AluClz        = "clz"
aluOpName AluCtz        = "ctz"
aluOpName AluBswap      = "bswap"
aluOpName AluExp2       = "exp2"
aluOpName AluLog2       = "log2"
aluOpName AluRsqrt      = "rsqrt"
aluOpName AluSplat      = "splat"
aluOpName AluAdd        = "add"
aluOpName AluSub        = "sub"
aluOpName AluMul        = "mul"
aluOpName AluUDiv       = "udiv"
aluOpName AluURem       = "urem"
aluOpName AluEuclidDiv  = "ediv"
aluOpName AluEuclidMod  = "emod"
aluOpName AluFAdd       = "fadd"
aluOpName AluFSub       = "fsub"
aluOpName AluFMul       = "fmul"
aluOpName AluFDiv       = "fdiv"
aluOpName AluFPow       = "fpow"
aluOpName AluAnd        = "and"
aluOpName AluOr         = "or"
aluOpName AluXor        = "xor"
aluOpName AluShlS       = "shl_s"
aluOpName AluShlU       = "shl_u"
aluOpName AluShrS       = "shr_s"
aluOpName AluShrU       = "shr_u"
aluOpName AluEq         = "eq"
aluOpName AluNe         = "ne"
aluOpName AluSLt        = "slt"
aluOpName AluSLe        = "sle"
aluOpName AluULt        = "ult"
aluOpName AluULe        = "ule"
aluOpName AluFEq        = "feq"
aluOpName AluFNe        = "fne"
aluOpName AluFLt        = "flt"
aluOpName AluFLe        = "fle"
aluOpName AluMin        = "min"
aluOpName AluMax        = "max"
aluOpName AluRotl       = "rotl"
aluOpName AluMulHi      = "mul_hi"
aluOpName AluLut4       = "lut4"
aluOpName AluExtract    = "extract"
aluOpName AluZipLo      = "zip_lo"
aluOpName AluZipHi      = "zip_hi"
aluOpName AluFma        = "fma"
aluOpName (AluLop3 imm) = "lop3_" ++ show imm
aluOpName AluPrmt       = "prmt"
aluOpName AluInsert     = "insert"

public export
Show AluOp where
  show = aluOpName

public export
aluRequiresNonZero : AluOp -> Bool
aluRequiresNonZero a = (aluSpec a).nonZero

public export
aluArity : AluOp -> Nat
aluArity a = case (aluSpec a).arity of
  Arity1 => 1
  Arity2 => 2
  Arity3 => 3

||| Floating-point types that support hardware scalar arithmetic and IEEE/LLVM
||| float conversions (`half`, `bfloat`, `float`, `double`). Packed 8-bit FP8
||| encodings (`TF8E4M3`, `TF8E5M2`) lower as `i8`/`uchar` storage bits and
||| enter arithmetic via `CastBitcast` or scheduled hardware contractions.
public export
data IsArithFloat : Ty -> Type where
  AFF16  : IsArithFloat TF16
  AFBF16 : IsArithFloat TBF16
  AFF32  : IsArithFloat TF32
  AFF64  : IsArithFloat TF64

public export
decideArithFloat : (t : Ty) -> Maybe (IsArithFloat t)
decideArithFloat TUnit        = Nothing
decideArithFloat TBool        = Nothing
decideArithFloat (TInt _ _)   = Nothing
decideArithFloat TF64         = Just AFF64
decideArithFloat TChar        = Nothing
decideArithFloat TBig         = Nothing
decideArithFloat TStr         = Nothing
decideArithFloat TBuilder     = Nothing
decideArithFloat (TSum _)     = Nothing
decideArithFloat (TProd _)    = Nothing
decideArithFloat (TArray _ _) = Nothing
decideArithFloat (TLArray _ _) = Nothing
decideArithFloat TBuffer      = Nothing
decideArithFloat (TIORef _)   = Nothing
decideArithFloat (TIOArray _) = Nothing
decideArithFloat (TClosure _) = Nothing
decideArithFloat (TMemo _)    = Nothing
decideArithFloat (THolePtr _) = Nothing
decideArithFloat TReuseTok    = Nothing
decideArithFloat TF32         = Just AFF32
decideArithFloat TF16         = Just AFF16
decideArithFloat TBF16        = Just AFBF16
decideArithFloat TF8E4M3      = Nothing
decideArithFloat TF8E5M2      = Nothing
decideArithFloat (TPacked4 _) = Nothing
decideArithFloat (TVec _ _)   = Nothing
decideArithFloat (TFin _)     = Nothing

public export
isArithFloatTy : Ty -> Bool
isArithFloatTy t = isJust (decideArithFloat t)

public export
decBoolTrue : (b : Bool) -> Maybe (b = True)
decBoolTrue True  = Just Refl
decBoolTrue False = Nothing

||| Primitive numeric or boolean scalar elements eligible for SIMD vector ALU
||| (`AluSplat`, `AluExtract`, `AluInsert`, `AluZipLo`, `AluZipHi`) and raw
||| `TBuffer` byte-buffer loads/stores. Excludes linear capabilities (`TReuseTok`,
||| `THolePtr`), nested `TVec`, `TUnit`, `TChar`, and heap types.
public export
data IsPrimScalar : Ty -> Type where
  PSInt   : IsPrimScalar (TInt w s)
  PSFloat : IsArithFloat t -> IsPrimScalar t
  PSBool  : IsPrimScalar TBool

public export
decidePrimScalar : (t : Ty) -> Maybe (IsPrimScalar t)
decidePrimScalar TUnit        = Nothing
decidePrimScalar TBool        = Just PSBool
decidePrimScalar (TInt _ _)   = Just PSInt
decidePrimScalar TF64         = Just (PSFloat AFF64)
decidePrimScalar TChar        = Nothing
decidePrimScalar TBig         = Nothing
decidePrimScalar TStr         = Nothing
decidePrimScalar TBuilder     = Nothing
decidePrimScalar (TSum _)     = Nothing
decidePrimScalar (TProd _)    = Nothing
decidePrimScalar (TArray _ _) = Nothing
decidePrimScalar (TLArray _ _) = Nothing
decidePrimScalar TBuffer      = Nothing
decidePrimScalar (TIORef _)   = Nothing
decidePrimScalar (TIOArray _) = Nothing
decidePrimScalar (TClosure _) = Nothing
decidePrimScalar (TMemo _)    = Nothing
decidePrimScalar (THolePtr _) = Nothing
decidePrimScalar TReuseTok    = Nothing
decidePrimScalar TF32         = Just (PSFloat AFF32)
decidePrimScalar TF16         = Just (PSFloat AFF16)
decidePrimScalar TBF16        = Just (PSFloat AFBF16)
decidePrimScalar TF8E4M3      = Nothing
decidePrimScalar TF8E5M2      = Nothing
decidePrimScalar (TPacked4 _) = Nothing
decidePrimScalar (TVec _ _)   = Nothing
decidePrimScalar (TFin _)     = Nothing

public export
isPrimScalarTy : Ty -> Bool
isPrimScalarTy t = isJust (decidePrimScalar t)

||| Data-driven unary ALU typing relation (makes ill-typed scalar ops unrepresentable).
public export
data AluUnaryTyping : AluOp -> Ty -> Ty -> Type where
  AUTNeg    : AluUnaryTyping AluNeg    (TInt w s) (TInt w s)
  AUTBitNot : AluUnaryTyping AluBitNot (TInt w s) (TInt w s)
  AUTNot    : AluUnaryTyping AluNot    TBool      TBool
  AUTFNeg   : {auto 0 flt : IsArithFloat t} -> AluUnaryTyping AluFNeg   t t
  AUTSqrt   : {auto 0 flt : IsArithFloat t} -> AluUnaryTyping AluSqrt   t t
  AUTSin    : {auto 0 flt : IsArithFloat t} -> AluUnaryTyping AluSin    t t
  AUTCos    : {auto 0 flt : IsArithFloat t} -> AluUnaryTyping AluCos    t t
  AUTTan    : {auto 0 flt : IsArithFloat t} -> AluUnaryTyping AluTan    t t
  AUTASin   : {auto 0 flt : IsArithFloat t} -> AluUnaryTyping AluASin   t t
  AUTACos   : {auto 0 flt : IsArithFloat t} -> AluUnaryTyping AluACos   t t
  AUTATan   : {auto 0 flt : IsArithFloat t} -> AluUnaryTyping AluATan   t t
  AUTExp    : {auto 0 flt : IsArithFloat t} -> AluUnaryTyping AluExp    t t
  AUTLog    : {auto 0 flt : IsArithFloat t} -> AluUnaryTyping AluLog    t t
  AUTFloor  : {auto 0 flt : IsArithFloat t} -> AluUnaryTyping AluFloor  t t
  AUTCeil   : {auto 0 flt : IsArithFloat t} -> AluUnaryTyping AluCeil   t t
  AUTRecip  : {auto 0 flt : IsArithFloat t} -> AluUnaryTyping AluRecip  t t
  AUTPopcnt : AluUnaryTyping AluPopcnt (TInt w s) (TInt w s)
  AUTClz    : AluUnaryTyping AluClz    (TInt w s) (TInt w s)
  AUTCtz    : AluUnaryTyping AluCtz    (TInt w s) (TInt w s)
  AUTBswap  : AluUnaryTyping AluBswap  (TInt w s) (TInt w s)
  AUTExp2   : {auto 0 flt : IsArithFloat t} -> AluUnaryTyping AluExp2   t t
  AUTLog2   : {auto 0 flt : IsArithFloat t} -> AluUnaryTyping AluLog2   t t
  AUTRsqrt  : {auto 0 flt : IsArithFloat t} -> AluUnaryTyping AluRsqrt  t t
  AUTSplat  : {auto 0 pos : n > 0 = True} -> {auto 0 sc : IsPrimScalar el} ->
              AluUnaryTyping AluSplat el (TVec n el)

||| Data-driven binary ALU typing relation (covers all total binary ops).
||| Signed and unsigned integer ordering comparisons pin operand signedness so
||| downstream passes and GPU backends never reinterpret storage bits ad hoc.
public export
data AluBinTyping : AluOp -> Ty -> Ty -> Ty -> Type where
  ABTAdd      : AluBinTyping AluAdd     (TInt w s) (TInt w s) (TInt w s)
  ABTSub      : AluBinTyping AluSub     (TInt w s) (TInt w s) (TInt w s)
  ABTMul      : AluBinTyping AluMul     (TInt w s) (TInt w s) (TInt w s)
  ABTAnd      : AluBinTyping AluAnd     (TInt w s) (TInt w s) (TInt w s)
  ABTOr       : AluBinTyping AluOr      (TInt w s) (TInt w s) (TInt w s)
  ABTXor      : AluBinTyping AluXor     (TInt w s) (TInt w s) (TInt w s)
  ABTShlS     : AluBinTyping AluShlS    (TInt w Signed) (TInt w Signed) (TInt w Signed)
  ABTShlU     : AluBinTyping AluShlU    (TInt w Unsigned) (TInt w Unsigned) (TInt w Unsigned)
  ABTShrS     : AluBinTyping AluShrS    (TInt w Signed) (TInt w Signed) (TInt w Signed)
  ABTShrU     : AluBinTyping AluShrU    (TInt w Unsigned) (TInt w Unsigned) (TInt w Unsigned)
  ABTMin      : AluBinTyping AluMin     (TInt w s) (TInt w s) (TInt w s)
  ABTMinFloat : {auto 0 flt : IsArithFloat t} -> AluBinTyping AluMin t t t
  ABTMax      : AluBinTyping AluMax     (TInt w s) (TInt w s) (TInt w s)
  ABTMaxFloat : {auto 0 flt : IsArithFloat t} -> AluBinTyping AluMax t t t
  ABTRotl     : AluBinTyping AluRotl    (TInt w s) (TInt w s) (TInt w s)
  ABTMulHi    : AluBinTyping AluMulHi   (TInt w s) (TInt w s) (TInt w s)
  ABTFAdd     : {auto 0 flt : IsArithFloat t} -> AluBinTyping AluFAdd t t t
  ABTFSub     : {auto 0 flt : IsArithFloat t} -> AluBinTyping AluFSub t t t
  ABTFMul     : {auto 0 flt : IsArithFloat t} -> AluBinTyping AluFMul t t t
  ABTFDiv     : {auto 0 flt : IsArithFloat t} -> AluBinTyping AluFDiv t t t
  ABTFPow     : {auto 0 flt : IsArithFloat t} -> AluBinTyping AluFPow t t t
  ABTEqInt    : AluBinTyping AluEq      (TInt w s) (TInt w s) TBool
  ABTEqBool   : AluBinTyping AluEq      TBool TBool TBool
  ABTEqChar   : AluBinTyping AluEq      TChar TChar TBool
  ABTEqFin    : AluBinTyping AluEq      (TFin b) (TFin b) TBool
  ABTNeInt    : AluBinTyping AluNe      (TInt w s) (TInt w s) TBool
  ABTNeBool   : AluBinTyping AluNe      TBool TBool TBool
  ABTNeChar   : AluBinTyping AluNe      TChar TChar TBool
  ABTNeFin    : AluBinTyping AluNe      (TFin b) (TFin b) TBool
  ABTSLt      : AluBinTyping AluSLt     (TInt w Signed) (TInt w Signed) TBool
  ABTSLe      : AluBinTyping AluSLe     (TInt w Signed) (TInt w Signed) TBool
  ABTULt      : AluBinTyping AluULt     (TInt w Unsigned) (TInt w Unsigned) TBool
  ABTULe      : AluBinTyping AluULe     (TInt w Unsigned) (TInt w Unsigned) TBool
  ABTFEq      : {auto 0 flt : IsArithFloat t} -> AluBinTyping AluFEq t t TBool
  ABTFNe      : {auto 0 flt : IsArithFloat t} -> AluBinTyping AluFNe t t TBool
  ABTFLt      : {auto 0 flt : IsArithFloat t} -> AluBinTyping AluFLt t t TBool
  ABTFLe      : {auto 0 flt : IsArithFloat t} -> AluBinTyping AluFLe t t TBool
  ABTLut4     : {auto 0 okIdx : widthBits wIdx <= widthBits wTbl = True} ->
                {auto 0 okDst : widthBits wDst <= widthBits wTbl = True} ->
                AluBinTyping AluLut4 (TInt wIdx sIdx) (TInt wTbl sTbl) (TInt wDst sDst)
  ABTExtract  : {auto 0 sc : IsPrimScalar el} -> AluBinTyping AluExtract (TVec n el) (TInt w s) el
  ABTZipLo    : {auto 0 sc : IsPrimScalar el} -> AluBinTyping AluZipLo   (TVec n el) (TVec n el) (TVec n el)
  ABTZipHi    : {auto 0 sc : IsPrimScalar el} -> AluBinTyping AluZipHi   (TVec n el) (TVec n el) (TVec n el)

||| Data-driven guarded division/remainder ALU typing relation.
public export
data AluDivTyping : AluOp -> Ty -> Type where
  ADTUDiv      : AluDivTyping AluUDiv      (TInt w Unsigned)
  ADTURem      : AluDivTyping AluURem      (TInt w Unsigned)
  ADTEuclidDiv : AluDivTyping AluEuclidDiv (TInt w Signed)
  ADTEuclidMod : AluDivTyping AluEuclidMod (TInt w Signed)

||| Data-driven ternary ALU typing relation.
public export
data AluTernaryTyping : AluOp -> Ty -> Ty -> Ty -> Ty -> Type where
  ATTFma    : {auto 0 flt : IsArithFloat t} -> AluTernaryTyping AluFma t t t t
  ATTLop3   : AluTernaryTyping (AluLop3 imm) (TInt w s) (TInt w s) (TInt w s) (TInt w s)
  ATTPrmt   : AluTernaryTyping AluPrmt (TInt W32 s) (TInt W32 s) (TInt W32 s) (TInt W32 s)
  ATTInsert : {auto 0 sc : IsPrimScalar el} -> AluTernaryTyping AluInsert (TVec n el) el (TInt w s) (TVec n el)

||| Single authoritative ALU typing relation unifying unary, binary, guarded-div,
||| and ternary ALU ops; both `Typed` and `Arena.verifyFn` derive from this.
public export
data AluTyping : AluOp -> List Ty -> Ty -> Type where
  ATUnary   : AluUnaryTyping op a r -> AluTyping op [a] r
  ATBin     : AluBinTyping op a b r -> AluTyping op [a, b] r
  ATDiv     : AluDivTyping op a -> AluTyping op [a, a] a
  ATTernary : AluTernaryTyping op a b c r -> AluTyping op [a, b, c] r

||| A successful type derivation already establishes the recipe spine.
public export
0 typedArity : AluTyping op args r -> aluArity op = length args
typedArity (ATUnary AUTNeg) = Refl
typedArity (ATUnary AUTBitNot) = Refl
typedArity (ATUnary AUTNot) = Refl
typedArity (ATUnary AUTFNeg) = Refl
typedArity (ATUnary AUTSqrt) = Refl
typedArity (ATUnary AUTSin) = Refl
typedArity (ATUnary AUTCos) = Refl
typedArity (ATUnary AUTTan) = Refl
typedArity (ATUnary AUTASin) = Refl
typedArity (ATUnary AUTACos) = Refl
typedArity (ATUnary AUTATan) = Refl
typedArity (ATUnary AUTExp) = Refl
typedArity (ATUnary AUTLog) = Refl
typedArity (ATUnary AUTFloor) = Refl
typedArity (ATUnary AUTCeil) = Refl
typedArity (ATUnary AUTRecip) = Refl
typedArity (ATUnary AUTPopcnt) = Refl
typedArity (ATUnary AUTClz) = Refl
typedArity (ATUnary AUTCtz) = Refl
typedArity (ATUnary AUTBswap) = Refl
typedArity (ATUnary AUTExp2) = Refl
typedArity (ATUnary AUTLog2) = Refl
typedArity (ATUnary AUTRsqrt) = Refl
typedArity (ATUnary AUTSplat) = Refl
typedArity (ATBin ABTAdd) = Refl
typedArity (ATBin ABTSub) = Refl
typedArity (ATBin ABTMul) = Refl
typedArity (ATBin ABTAnd) = Refl
typedArity (ATBin ABTOr) = Refl
typedArity (ATBin ABTXor) = Refl
typedArity (ATBin ABTShlS) = Refl
typedArity (ATBin ABTShlU) = Refl
typedArity (ATBin ABTShrS) = Refl
typedArity (ATBin ABTShrU) = Refl
typedArity (ATBin ABTMin) = Refl
typedArity (ATBin ABTMinFloat) = Refl
typedArity (ATBin ABTMax) = Refl
typedArity (ATBin ABTMaxFloat) = Refl
typedArity (ATBin ABTRotl) = Refl
typedArity (ATBin ABTMulHi) = Refl
typedArity (ATBin ABTFAdd) = Refl
typedArity (ATBin ABTFSub) = Refl
typedArity (ATBin ABTFMul) = Refl
typedArity (ATBin ABTFDiv) = Refl
typedArity (ATBin ABTFPow) = Refl
typedArity (ATBin ABTEqInt) = Refl
typedArity (ATBin ABTEqBool) = Refl
typedArity (ATBin ABTEqChar) = Refl
typedArity (ATBin ABTEqFin) = Refl
typedArity (ATBin ABTNeInt) = Refl
typedArity (ATBin ABTNeBool) = Refl
typedArity (ATBin ABTNeChar) = Refl
typedArity (ATBin ABTNeFin) = Refl
typedArity (ATBin ABTSLt) = Refl
typedArity (ATBin ABTSLe) = Refl
typedArity (ATBin ABTULt) = Refl
typedArity (ATBin ABTULe) = Refl
typedArity (ATBin ABTFEq) = Refl
typedArity (ATBin ABTFNe) = Refl
typedArity (ATBin ABTFLt) = Refl
typedArity (ATBin ABTFLe) = Refl
typedArity (ATBin ABTLut4) = Refl
typedArity (ATBin ABTExtract) = Refl
typedArity (ATBin ABTZipLo) = Refl
typedArity (ATBin ABTZipHi) = Refl
typedArity (ATDiv ADTUDiv) = Refl
typedArity (ATDiv ADTURem) = Refl
typedArity (ATDiv ADTEuclidDiv) = Refl
typedArity (ATDiv ADTEuclidMod) = Refl
typedArity (ATTernary ATTFma) = Refl
typedArity (ATTernary ATTLop3) = Refl
typedArity (ATTernary ATTPrmt) = Refl
typedArity (ATTernary ATTInsert) = Refl

public export
decideUnaryInt : (op : AluOp) -> ({w : Width} -> {s : Signedness} -> AluUnaryTyping op (TInt w s) (TInt w s)) ->
                 (args : List Ty) -> (res : Ty) -> Maybe (AluTyping op args res)
decideUnaryInt _ ctor [TInt w1 s1] (TInt w2 s2) =
  case (decEqWidth w1 w2, decEqSignedness s1 s2) of
    (Yes Refl, Yes Refl) => Just (ATUnary ctor)
    _                    => Nothing
decideUnaryInt _ _ _ _ = Nothing

public export
decideUnaryFloat : (op : AluOp) -> ({t : Ty} -> {auto 0 flt : IsArithFloat t} -> AluUnaryTyping op t t) ->
                   (args : List Ty) -> (res : Ty) -> Maybe (AluTyping op args res)
decideUnaryFloat _ ctor [t] r =
  case (decideArithFloat t, decEqTy t r) of
    (Just flt, Yes Refl) => Just (ATUnary (ctor {flt}))
    _                    => Nothing
decideUnaryFloat _ _ _ _ = Nothing

public export
decideBinInt : (op : AluOp) -> ({w : Width} -> {s : Signedness} -> AluBinTyping op (TInt w s) (TInt w s) (TInt w s)) ->
               (args : List Ty) -> (res : Ty) -> Maybe (AluTyping op args res)
decideBinInt _ ctor [TInt w1 s1, TInt w2 s2] (TInt w3 s3) =
  case (decEqWidth w1 w2, decEqWidth w1 w3) of
    (Yes Refl, Yes Refl) =>
      case (decEqSignedness s1 s2, decEqSignedness s1 s3) of
        (Yes Refl, Yes Refl) => Just (ATBin ctor)
        _ => Nothing
    _ => Nothing
decideBinInt _ _ _ _ = Nothing

public export
decideBinSignedInt : (op : AluOp) -> (sgn : Signedness) ->
                     ({w : Width} -> AluBinTyping op (TInt w sgn) (TInt w sgn) (TInt w sgn)) ->
                     (args : List Ty) -> (res : Ty) -> Maybe (AluTyping op args res)
decideBinSignedInt _ sgn ctor [TInt w1 s1, TInt w2 s2] (TInt w3 s3) =
  case (decEqWidth w1 w2, decEqWidth w1 w3) of
    (Yes Refl, Yes Refl) =>
      case (decEqSignedness s1 sgn, decEqSignedness s2 sgn, decEqSignedness s3 sgn) of
        (Yes Refl, Yes Refl, Yes Refl) => Just (ATBin ctor)
        _ => Nothing
    _ => Nothing
decideBinSignedInt _ _ _ _ _ = Nothing

public export
decideDivInt : (op : AluOp) -> (sgn : Signedness) ->
               ({w : Width} -> AluDivTyping op (TInt w sgn)) ->
               (args : List Ty) -> (res : Ty) -> Maybe (AluTyping op args res)
decideDivInt _ sgn ctor [TInt w1 s1, TInt w2 s2] (TInt w3 s3) =
  case (decEqWidth w1 w2, decEqWidth w1 w3) of
    (Yes Refl, Yes Refl) =>
      case (decEqSignedness s1 sgn, decEqSignedness s2 sgn, decEqSignedness s3 sgn) of
        (Yes Refl, Yes Refl, Yes Refl) => Just (ATDiv ctor)
        _ => Nothing
    _ => Nothing
decideDivInt _ _ _ _ _ = Nothing

public export
decideBinFloat : (op : AluOp) -> ({t : Ty} -> {auto 0 flt : IsArithFloat t} -> AluBinTyping op t t t) ->
                 (args : List Ty) -> (res : Ty) -> Maybe (AluTyping op args res)
decideBinFloat _ ctor [t1, t2] r =
  case (decideArithFloat t1, decEqTy t1 t2, decEqTy t1 r) of
    (Just flt, Yes Refl, Yes Refl) => Just (ATBin (ctor {flt}))
    _ => Nothing
decideBinFloat _ _ _ _ = Nothing

public export
decideIntCmp : (op : AluOp) -> ({w : Width} -> {s : Signedness} -> AluBinTyping op (TInt w s) (TInt w s) TBool) ->
               (args : List Ty) -> (res : Ty) -> Maybe (AluTyping op args res)
decideIntCmp _ ctor [TInt w1 s1, TInt w2 s2] TBool =
  case (decEqWidth w1 w2, decEqSignedness s1 s2) of
    (Yes Refl, Yes Refl) => Just (ATBin ctor)
    _ => Nothing
decideIntCmp _ _ _ _ = Nothing

public export
decideSignedIntCmp : (op : AluOp) -> (sgn : Signedness) ->
                     ({w : Width} -> AluBinTyping op (TInt w sgn) (TInt w sgn) TBool) ->
                     (args : List Ty) -> (res : Ty) -> Maybe (AluTyping op args res)
decideSignedIntCmp _ sgn ctor [TInt w1 s1, TInt w2 s2] TBool =
  case (decEqWidth w1 w2, decEqSignedness s1 sgn, decEqSignedness s2 sgn) of
    (Yes Refl, Yes Refl, Yes Refl) => Just (ATBin ctor)
    _ => Nothing
decideSignedIntCmp _ _ _ _ _ = Nothing

public export
decideFloatCmp : (op : AluOp) -> ({t : Ty} -> {auto 0 flt : IsArithFloat t} -> AluBinTyping op t t TBool) ->
                 (args : List Ty) -> (res : Ty) -> Maybe (AluTyping op args res)
decideFloatCmp _ ctor [t1, t2] TBool =
  case (decideArithFloat t1, decEqTy t1 t2) of
    (Just flt, Yes Refl) => Just (ATBin (ctor {flt}))
    _ => Nothing
decideFloatCmp _ _ _ _ = Nothing

public export
decideVecZip : (op : AluOp) -> ({n : Nat} -> {el : Ty} -> {auto 0 sc : IsPrimScalar el} -> AluBinTyping op (TVec n el) (TVec n el) (TVec n el)) ->
               (args : List Ty) -> (res : Ty) -> Maybe (AluTyping op args res)
decideVecZip _ ctor [TVec n1 e1, TVec n2 e2] (TVec n3 e3) =
  case (decidePrimScalar e1, decEq n1 n2, decEq n1 n3) of
    (Just sc, Yes Refl, Yes Refl) =>
      case (decEqTy e1 e2, decEqTy e1 e3) of
        (Yes Refl, Yes Refl) => Just (ATBin (ctor {sc}))
        _ => Nothing
    _ => Nothing
decideVecZip _ _ _ _ = Nothing

||| Single-source decision procedure for `AluTyping` (exhaustive over all 65 `AluOp`s).
public export
decideAluTyping : (op : AluOp) -> (args : List Ty) -> (res : Ty) -> Maybe (AluTyping op args res)
decideAluTyping AluNeg        args r = decideUnaryInt   AluNeg    AUTNeg    args r
decideAluTyping AluBitNot     args r = decideUnaryInt   AluBitNot AUTBitNot args r
decideAluTyping AluPopcnt     args r = decideUnaryInt   AluPopcnt AUTPopcnt args r
decideAluTyping AluClz        args r = decideUnaryInt   AluClz    AUTClz    args r
decideAluTyping AluCtz        args r = decideUnaryInt   AluCtz    AUTCtz    args r
decideAluTyping AluBswap      args r = decideUnaryInt   AluBswap  AUTBswap  args r
decideAluTyping AluNot        [TBool] TBool = Just (ATUnary AUTNot)
decideAluTyping AluNot        _       _     = Nothing
decideAluTyping AluFNeg       args r = decideUnaryFloat AluFNeg   AUTFNeg   args r
decideAluTyping AluSqrt       args r = decideUnaryFloat AluSqrt   AUTSqrt   args r
decideAluTyping AluSin        args r = decideUnaryFloat AluSin    AUTSin    args r
decideAluTyping AluCos        args r = decideUnaryFloat AluCos    AUTCos    args r
decideAluTyping AluTan        args r = decideUnaryFloat AluTan    AUTTan    args r
decideAluTyping AluASin       args r = decideUnaryFloat AluASin   AUTASin   args r
decideAluTyping AluACos       args r = decideUnaryFloat AluACos   AUTACos   args r
decideAluTyping AluATan       args r = decideUnaryFloat AluATan   AUTATan   args r
decideAluTyping AluExp        args r = decideUnaryFloat AluExp    AUTExp    args r
decideAluTyping AluLog        args r = decideUnaryFloat AluLog    AUTLog    args r
decideAluTyping AluFloor      args r = decideUnaryFloat AluFloor  AUTFloor  args r
decideAluTyping AluCeil       args r = decideUnaryFloat AluCeil   AUTCeil   args r
decideAluTyping AluRecip      args r = decideUnaryFloat AluRecip  AUTRecip  args r
decideAluTyping AluExp2       args r = decideUnaryFloat AluExp2   AUTExp2   args r
decideAluTyping AluLog2       args r = decideUnaryFloat AluLog2   AUTLog2   args r
decideAluTyping AluRsqrt      args r = decideUnaryFloat AluRsqrt  AUTRsqrt  args r
decideAluTyping AluSplat      [el] (TVec n el') =
  case (decBoolTrue (n > 0), decidePrimScalar el, decEqTy el el') of
    (Just pos, Just sc, Yes Refl) => Just (ATUnary (AUTSplat {pos} {sc}))
    _ => Nothing
decideAluTyping AluSplat      _    _ = Nothing
decideAluTyping AluAdd        args r = decideBinInt       AluAdd       ABTAdd   args r
decideAluTyping AluSub        args r = decideBinInt       AluSub       ABTSub   args r
decideAluTyping AluMul        args r = decideBinInt       AluMul       ABTMul   args r
decideAluTyping AluAnd        args r = decideBinInt       AluAnd       ABTAnd   args r
decideAluTyping AluOr         args r = decideBinInt       AluOr        ABTOr    args r
decideAluTyping AluXor        args r = decideBinInt       AluXor       ABTXor   args r
decideAluTyping AluRotl       args r = decideBinInt       AluRotl      ABTRotl  args r
decideAluTyping AluMulHi      args r = decideBinInt       AluMulHi     ABTMulHi args r
decideAluTyping AluMin        [TInt w1 s1, TInt w2 s2] (TInt w3 s3) =
  decideBinInt AluMin ABTMin [TInt w1 s1, TInt w2 s2] (TInt w3 s3)
decideAluTyping AluMin        args r = decideBinFloat AluMin ABTMinFloat args r
decideAluTyping AluMax        [TInt w1 s1, TInt w2 s2] (TInt w3 s3) =
  decideBinInt AluMax ABTMax [TInt w1 s1, TInt w2 s2] (TInt w3 s3)
decideAluTyping AluMax        args r = decideBinFloat AluMax ABTMaxFloat args r
decideAluTyping AluShlS       args r = decideBinSignedInt AluShlS      Signed   ABTShlS      args r
decideAluTyping AluShlU       args r = decideBinSignedInt AluShlU      Unsigned ABTShlU      args r
decideAluTyping AluShrS       args r = decideBinSignedInt AluShrS      Signed   ABTShrS      args r
decideAluTyping AluShrU       args r = decideBinSignedInt AluShrU      Unsigned ABTShrU      args r
decideAluTyping AluUDiv       args r = decideDivInt       AluUDiv      Unsigned ADTUDiv      args r
decideAluTyping AluURem       args r = decideDivInt       AluURem      Unsigned ADTURem      args r
decideAluTyping AluEuclidDiv  args r = decideDivInt       AluEuclidDiv Signed   ADTEuclidDiv args r
decideAluTyping AluEuclidMod  args r = decideDivInt       AluEuclidMod Signed   ADTEuclidMod args r
decideAluTyping AluFAdd       args r = decideBinFloat     AluFAdd      ABTFAdd  args r
decideAluTyping AluFSub       args r = decideBinFloat     AluFSub      ABTFSub  args r
decideAluTyping AluFMul       args r = decideBinFloat     AluFMul      ABTFMul  args r
decideAluTyping AluFDiv       args r = decideBinFloat     AluFDiv      ABTFDiv  args r
decideAluTyping AluFPow       args r = decideBinFloat     AluFPow      ABTFPow  args r
decideAluTyping AluFma        [t1, t2, t3] r =
  case decideArithFloat t1 of
    Just flt =>
      case (decEqTy t1 t2, decEqTy t1 t3, decEqTy t1 r) of
        (Yes Refl, Yes Refl, Yes Refl) => Just (ATTernary (ATTFma {flt}))
        _ => Nothing
    Nothing => Nothing
decideAluTyping AluFma        _ _ = Nothing
decideAluTyping (AluLop3 _)   [TInt w1 s1, TInt w2 s2, TInt w3 s3] (TInt w4 s4) =
  case (decEqWidth w1 w2, decEqWidth w1 w3, decEqWidth w1 w4) of
    (Yes Refl, Yes Refl, Yes Refl) =>
      case (decEqSignedness s1 s2, decEqSignedness s1 s3, decEqSignedness s1 s4) of
        (Yes Refl, Yes Refl, Yes Refl) => Just (ATTernary ATTLop3)
        _ => Nothing
    _ => Nothing
decideAluTyping (AluLop3 _)   _ _ = Nothing
decideAluTyping AluPrmt       [TInt W32 s1, TInt W32 s2, TInt W32 s3] (TInt W32 s4) =
  case (decEqSignedness s1 s2, decEqSignedness s1 s3, decEqSignedness s1 s4) of
    (Yes Refl, Yes Refl, Yes Refl) => Just (ATTernary ATTPrmt)
    _ => Nothing
decideAluTyping AluPrmt       _ _ = Nothing
decideAluTyping AluLut4       [TInt wIdx _, TInt wTbl _] (TInt wDst _) =
  case (decBoolTrue (widthBits wIdx <= widthBits wTbl), decBoolTrue (widthBits wDst <= widthBits wTbl)) of
    (Just okIdx, Just okDst) => Just (ATBin (ABTLut4 {okIdx} {okDst}))
    _ => Nothing
decideAluTyping AluLut4       _ _ = Nothing
decideAluTyping AluExtract    [TVec _ el, TInt _ _] r =
  case (decidePrimScalar el, decEqTy el r) of
    (Just sc, Yes Refl) => Just (ATBin (ABTExtract {sc}))
    _                   => Nothing
decideAluTyping AluExtract    _ _ = Nothing
decideAluTyping AluInsert     [TVec n el, el', TInt _ _] (TVec n' el'') =
  case (decidePrimScalar el, decEq n n') of
    (Just sc, Yes Refl) =>
      case (decEqTy el el', decEqTy el el'') of
        (Yes Refl, Yes Refl) => Just (ATTernary (ATTInsert {sc}))
        _ => Nothing
    _ => Nothing
decideAluTyping AluInsert     _ _ = Nothing
decideAluTyping AluZipLo      args r = decideVecZip       AluZipLo ABTZipLo args r
decideAluTyping AluZipHi      args r = decideVecZip       AluZipHi ABTZipHi args r
decideAluTyping AluEq         [TInt w1 s1, TInt w2 s2] TBool = decideIntCmp AluEq ABTEqInt [TInt w1 s1, TInt w2 s2] TBool
decideAluTyping AluEq         [TBool, TBool]           TBool = Just (ATBin ABTEqBool)
decideAluTyping AluEq         [TChar, TChar]           TBool = Just (ATBin ABTEqChar)
decideAluTyping AluEq         [TFin b1, TFin b2]       TBool = case decEq b1 b2 of Yes Refl => Just (ATBin ABTEqFin); No _ => Nothing
decideAluTyping AluEq         _                        _     = Nothing
decideAluTyping AluNe         [TInt w1 s1, TInt w2 s2] TBool = decideIntCmp AluNe ABTNeInt [TInt w1 s1, TInt w2 s2] TBool
decideAluTyping AluNe         [TBool, TBool]           TBool = Just (ATBin ABTNeBool)
decideAluTyping AluNe         [TChar, TChar]           TBool = Just (ATBin ABTNeChar)
decideAluTyping AluNe         [TFin b1, TFin b2]       TBool = case decEq b1 b2 of Yes Refl => Just (ATBin ABTNeFin); No _ => Nothing
decideAluTyping AluNe         _                        _     = Nothing
decideAluTyping AluSLt        args r = decideSignedIntCmp AluSLt Signed   ABTSLt args r
decideAluTyping AluSLe        args r = decideSignedIntCmp AluSLe Signed   ABTSLe args r
decideAluTyping AluULt        args r = decideSignedIntCmp AluULt Unsigned ABTULt args r
decideAluTyping AluULe        args r = decideSignedIntCmp AluULe Unsigned ABTULe args r
decideAluTyping AluFEq        args r = decideFloatCmp     AluFEq ABTFEq args r
decideAluTyping AluFNe        args r = decideFloatCmp     AluFNe ABTFNe args r
decideAluTyping AluFLt        args r = decideFloatCmp     AluFLt ABTFLt args r
decideAluTyping AluFLe        args r = decideFloatCmp     AluFLe ABTFLe args r

||| Boolean view of `AluTyping` derived directly from `decideAluTyping`.
public export
aluTypesOk : AluOp -> List Ty -> Ty -> Bool
aluTypesOk op args res = isJust (decideAluTyping op args res)

-- Cast ops with strict capability-unforgeable typing

public export
data CastOp
  = CastZExt | CastSExt | CastTrunc
  | CastSIToFP | CastUIToFP | CastFPToSI | CastFPToUI
  | CastBitcast | CastNumWiden | CastNumNarrow

public export
castNeedsFinite : CastOp -> Bool
castNeedsFinite CastZExt      = False
castNeedsFinite CastSExt      = False
castNeedsFinite CastTrunc     = False
castNeedsFinite CastSIToFP    = False
castNeedsFinite CastUIToFP    = False
castNeedsFinite CastFPToSI    = True
castNeedsFinite CastFPToUI    = True
castNeedsFinite CastBitcast   = False
castNeedsFinite CastNumWiden  = False
castNeedsFinite CastNumNarrow = False

public export
castOpCode : CastOp -> Bits8
castOpCode CastZExt      = 0
castOpCode CastSExt      = 1
castOpCode CastTrunc     = 2
castOpCode CastSIToFP    = 3
castOpCode CastUIToFP    = 4
castOpCode CastFPToSI    = 5
castOpCode CastFPToUI    = 6
castOpCode CastBitcast   = 7
castOpCode CastNumWiden  = 8
castOpCode CastNumNarrow = 9

public export
allCastOps : List CastOp
allCastOps =
  [ CastZExt, CastSExt, CastTrunc
  , CastSIToFP, CastUIToFP, CastFPToSI, CastFPToUI
  , CastBitcast, CastNumWiden, CastNumNarrow
  ]

public export
castOpFromCode : Bits8 -> Maybe CastOp
castOpFromCode = decodeCodeTable castOpCode allCastOps

public export
0 castOpFromCodeCanon : (b : Bits8) -> (c : CastOp) -> castOpFromCode b = Just c -> castOpCode c = b
castOpFromCodeCanon = decodeCodeTableCanon castOpCode allCastOps

public export
Eq CastOp where
  a == b = castOpCode a == castOpCode b

public export
castOpName : CastOp -> String
castOpName CastZExt      = "zext"
castOpName CastSExt      = "sext"
castOpName CastTrunc     = "trunc"
castOpName CastSIToFP    = "sitofp"
castOpName CastUIToFP    = "uitofp"
castOpName CastFPToSI    = "fptosi"
castOpName CastFPToUI    = "fptoui"
castOpName CastBitcast   = "bitcast"
castOpName CastNumWiden  = "num_widen"
castOpName CastNumNarrow = "num_narrow"

public export
Show CastOp where
  show = castOpName

||| Strictly typed scalar/numeric casts (single source of truth for `Typed` and `Arena.verifyFn`).
||| The only managed result is a fresh BigInt. Conversions cannot forge
||| a token, hole or alias of another managed input.
||| Floating-point conversions admit `IsArithFloat` (`TF16`, `TBF16`, `TF32`, `TF64`),
||| matching LLVM `sitofp`/`uitofp`/`fptosi`/`fptoui`/`fpext`/`fptrunc`; packed FP8
||| storage bytes (`TF8E4M3`, `TF8E5M2`) convert only via `CastBitcast`.
public export
data CastTyping : CastOp -> Ty -> Ty -> Type where
  CTZExt           : {auto 0 ok : widthBits w1 < widthBits w2 = True} ->
                     CastTyping CastZExt (TInt w1 s1) (TInt w2 s2)
  CTSExt           : {auto 0 ok : widthBits w1 < widthBits w2 = True} ->
                     CastTyping CastSExt (TInt w1 s1) (TInt w2 s2)
  CTTrunc          : {auto 0 ok : widthBits w2 < widthBits w1 = True} ->
                     CastTyping CastTrunc (TInt w1 s1) (TInt w2 s2)
  CTSIToFP         : {auto 0 flt : IsArithFloat b} ->
                     CastTyping CastSIToFP (TInt w Signed) b
  CTUIToFP         : {auto 0 flt : IsArithFloat b} ->
                     CastTyping CastUIToFP (TInt w Unsigned) b
  CTFPToSI         : {auto 0 flt : IsArithFloat a} ->
                     CastTyping CastFPToSI a (TInt w Signed)
  CTFPToUI         : {auto 0 flt : IsArithFloat a} ->
                     CastTyping CastFPToUI a (TInt w Unsigned)
  CTBitcast        : (0 _ : CanBitcast a b) -> CastTyping CastBitcast a b
  CTNumWiden       : CastTyping CastNumWiden (TInt w s) TBig
  CTFinWiden       : CastTyping CastNumWiden (TFin b) TBig
  CTNumWidenFloat  : {auto 0 fltA : IsArithFloat a} -> {auto 0 fltB : IsArithFloat b} ->
                     {auto 0 ok : floatRank a < floatRank b = True} ->
                     CastTyping CastNumWiden a b
  CTIntChar        : CastTyping CastNumNarrow (TInt w s) TChar
  CTNumNarrow      : CastTyping CastNumNarrow TBig (TInt w s)
  CTNumNarrowFloat : {auto 0 fltA : IsArithFloat a} -> {auto 0 fltB : IsArithFloat b} ->
                     {auto 0 ok : floatRank b < floatRank a = True} ->
                     CastTyping CastNumNarrow a b

public export
asIntTy : (t : Ty) -> Maybe (w : Width ** s : Signedness ** t = TInt w s)
asIntTy (TInt w s)   = Just (w ** s ** Refl)
asIntTy TUnit        = Nothing
asIntTy TBool        = Nothing
asIntTy TF64         = Nothing
asIntTy TChar        = Nothing
asIntTy TBig         = Nothing
asIntTy TStr         = Nothing
asIntTy TBuilder     = Nothing
asIntTy (TSum _)     = Nothing
asIntTy (TProd _)    = Nothing
asIntTy (TArray _ _) = Nothing
asIntTy (TLArray _ _) = Nothing
asIntTy TBuffer      = Nothing
asIntTy (TIORef _)   = Nothing
asIntTy (TIOArray _) = Nothing
asIntTy (TClosure _) = Nothing
asIntTy (TMemo _)    = Nothing
asIntTy (THolePtr _) = Nothing
asIntTy TReuseTok    = Nothing
asIntTy TF32         = Nothing
asIntTy TF16         = Nothing
asIntTy TBF16        = Nothing
asIntTy TF8E4M3      = Nothing
asIntTy TF8E5M2      = Nothing
asIntTy (TPacked4 _) = Nothing
asIntTy (TVec _ _)   = Nothing
asIntTy (TFin _)     = Nothing

public export
asIntOfWidth : (w : Width) -> (t : Ty) -> Maybe (s : Signedness ** t = TInt w s)
asIntOfWidth w t = case asIntTy t of
  Just (w2 ** s ** Refl) => case decEqWidth w w2 of
    Yes Refl => Just (s ** Refl)
    No  _    => Nothing
  Nothing => Nothing

public export
bitcastFromInt : (w : Width) -> (s : Signedness) -> (b : Ty) -> Maybe (CanBitcast (TInt w s) b)
bitcastFromInt w1 _ (TInt w2 _) = case decEqWidth w1 w2 of
  Yes Refl => Just BitcastIntSign
  No  _    => Nothing
bitcastFromInt W64 _ TF64         = Just BitcastI64F64
bitcastFromInt W32 _ TF64         = Nothing
bitcastFromInt W16 _ TF64         = Nothing
bitcastFromInt W8  _ TF64         = Nothing
bitcastFromInt W32 _ TF32         = Just BitcastI32F32
bitcastFromInt W64 _ TF32         = Nothing
bitcastFromInt W16 _ TF32         = Nothing
bitcastFromInt W8  _ TF32         = Nothing
bitcastFromInt W16 _ TF16         = Just BitcastI16F16
bitcastFromInt W64 _ TF16         = Nothing
bitcastFromInt W32 _ TF16         = Nothing
bitcastFromInt W8  _ TF16         = Nothing
bitcastFromInt W16 _ TBF16        = Just BitcastI16BF16
bitcastFromInt W64 _ TBF16        = Nothing
bitcastFromInt W32 _ TBF16        = Nothing
bitcastFromInt W8  _ TBF16        = Nothing
bitcastFromInt W8  _ TF8E4M3      = Just BitcastI8F8E4M3
bitcastFromInt W64 _ TF8E4M3      = Nothing
bitcastFromInt W32 _ TF8E4M3      = Nothing
bitcastFromInt W16 _ TF8E4M3      = Nothing
bitcastFromInt W8  _ TF8E5M2      = Just BitcastI8F8E5M2
bitcastFromInt W64 _ TF8E5M2      = Nothing
bitcastFromInt W32 _ TF8E5M2      = Nothing
bitcastFromInt W16 _ TF8E5M2      = Nothing
bitcastFromInt W8  _ (TPacked4 _) = Just BitcastI8Packed4
bitcastFromInt W64 _ (TPacked4 _) = Nothing
bitcastFromInt W32 _ (TPacked4 _) = Nothing
bitcastFromInt W16 _ (TPacked4 _) = Nothing
bitcastFromInt _   _ TUnit        = Nothing
bitcastFromInt _   _ TBool        = Nothing
bitcastFromInt _   _ TChar        = Nothing
bitcastFromInt _   _ TBig         = Nothing
bitcastFromInt _   _ TStr         = Nothing
bitcastFromInt _   _ TBuilder     = Nothing
bitcastFromInt _   _ (TSum _)     = Nothing
bitcastFromInt _   _ (TProd _)    = Nothing
bitcastFromInt _   _ (TArray _ _) = Nothing
bitcastFromInt _   _ (TLArray _ _) = Nothing
bitcastFromInt _   _ TBuffer      = Nothing
bitcastFromInt _   _ (TIORef _)   = Nothing
bitcastFromInt _   _ (TIOArray _) = Nothing
bitcastFromInt _   _ (TClosure _) = Nothing
bitcastFromInt _   _ (TMemo _)    = Nothing
bitcastFromInt _   _ (THolePtr _) = Nothing
bitcastFromInt _   _ TReuseTok    = Nothing
bitcastFromInt _   _ (TVec _ _)   = Nothing
bitcastFromInt w   Unsigned (TFin b) = case decEqWidth w (finBoundWidth b) of
  Yes Refl => Just BitcastUIntFin
  No  _    => Nothing
bitcastFromInt _   Signed   (TFin _) = Nothing

public export
decideBitcast : (a, b : Ty) -> Maybe (CanBitcast a b)
decideBitcast (TInt w1 s1) b = bitcastFromInt w1 s1 b
decideBitcast TF64         b = case asIntOfWidth W64 b of Just (_ ** Refl) => Just BitcastF64I64;   Nothing => Nothing
decideBitcast TF32         b = case asIntOfWidth W32 b of Just (_ ** Refl) => Just BitcastF32I32;   Nothing => Nothing
decideBitcast TF16         b = case asIntOfWidth W16 b of Just (_ ** Refl) => Just BitcastF16I16;   Nothing => Nothing
decideBitcast TBF16        b = case asIntOfWidth W16 b of Just (_ ** Refl) => Just BitcastBF16I16;  Nothing => Nothing
decideBitcast TF8E4M3      b = case asIntOfWidth W8  b of Just (_ ** Refl) => Just BitcastF8E4M3I8; Nothing => Nothing
decideBitcast TF8E5M2      b = case asIntOfWidth W8  b of Just (_ ** Refl) => Just BitcastF8E5M2I8; Nothing => Nothing
decideBitcast (TPacked4 _) b = case asIntOfWidth W8  b of Just (_ ** Refl) => Just BitcastPacked4I8; Nothing => Nothing
decideBitcast TChar        b = case asIntOfWidth W32 b of
  Just (Unsigned ** Refl) => Just BitcastCharU32
  Just (Signed   ** _)    => Nothing
  Nothing                 => Nothing
decideBitcast (TFin bound) b = case asIntOfWidth (finBoundWidth bound) b of
  Just (Unsigned ** Refl) => Just BitcastFinUInt
  Just (Signed   ** _)    => Nothing
  Nothing                 => Nothing
decideBitcast TUnit        _ = Nothing
decideBitcast TBool        _ = Nothing
decideBitcast TBig         _ = Nothing
decideBitcast TStr         _ = Nothing
decideBitcast TBuilder     _ = Nothing
decideBitcast (TSum _)     _ = Nothing
decideBitcast (TProd _)    _ = Nothing
decideBitcast (TArray _ _) _ = Nothing
decideBitcast (TLArray _ _) _ = Nothing
decideBitcast TBuffer      _ = Nothing
decideBitcast (TIORef _)   _ = Nothing
decideBitcast (TIOArray _) _ = Nothing
decideBitcast (TClosure _) _ = Nothing
decideBitcast (TMemo _)    _ = Nothing
decideBitcast (THolePtr _) _ = Nothing
decideBitcast TReuseTok    _ = Nothing
decideBitcast (TVec _ _)   _ = Nothing

public export
decideIntDst : (cop : CastOp) -> (a : Ty) -> (w2 : Width) -> (s2 : Signedness) -> Maybe (CastTyping cop a (TInt w2 s2))
decideIntDst CastZExt a w2 _ = case asIntTy a of
  Just (w1 ** _ ** Refl) => case decBoolTrue (widthBits w1 < widthBits w2) of
    Just ok => Just (CTZExt {ok})
    Nothing => Nothing
  Nothing => Nothing
decideIntDst CastSExt a w2 _ = case asIntTy a of
  Just (w1 ** _ ** Refl) => case decBoolTrue (widthBits w1 < widthBits w2) of
    Just ok => Just (CTSExt {ok})
    Nothing => Nothing
  Nothing => Nothing
decideIntDst CastTrunc a w2 _ = case asIntTy a of
  Just (w1 ** _ ** Refl) => case decBoolTrue (widthBits w2 < widthBits w1) of
    Just ok => Just (CTTrunc {ok})
    Nothing => Nothing
  Nothing => Nothing
decideIntDst CastSIToFP _ _ _ = Nothing
decideIntDst CastUIToFP _ _ _ = Nothing
decideIntDst CastFPToSI t _ Signed = case decideArithFloat t of
  Just flt => Just (CTFPToSI {flt})
  Nothing  => Nothing
decideIntDst CastFPToSI _ _ Unsigned = Nothing
decideIntDst CastFPToUI t _ Unsigned = case decideArithFloat t of
  Just flt => Just (CTFPToUI {flt})
  Nothing  => Nothing
decideIntDst CastFPToUI _ _ Signed = Nothing
decideIntDst CastBitcast a w2 s2 = map (\bc => CTBitcast bc) (decideBitcast a (TInt w2 s2))
decideIntDst CastNumWiden _ _ _ = Nothing
decideIntDst CastNumNarrow a _ _ = case decEqTy a TBig of
  Yes Refl => Just CTNumNarrow
  No  _    => Nothing

public export
decideArithFloatDst : {b : Ty} -> (0 fltB : IsArithFloat b) -> (cop : CastOp) -> (a : Ty) -> Maybe (CastTyping cop a b)
decideArithFloatDst _    CastZExt      _ = Nothing
decideArithFloatDst _    CastSExt      _ = Nothing
decideArithFloatDst _    CastTrunc     _ = Nothing
decideArithFloatDst fltB CastSIToFP    a = case asIntTy a of
  Just (_ ** Signed   ** Refl) => Just (CTSIToFP {flt = fltB})
  Just (_ ** Unsigned ** _)    => Nothing
  Nothing                      => Nothing
decideArithFloatDst fltB CastUIToFP    a = case asIntTy a of
  Just (_ ** Unsigned ** Refl) => Just (CTUIToFP {flt = fltB})
  Just (_ ** Signed   ** _)    => Nothing
  Nothing                      => Nothing
decideArithFloatDst _    CastFPToSI    _ = Nothing
decideArithFloatDst _    CastFPToUI    _ = Nothing
decideArithFloatDst _    CastBitcast   a = map (\bc => CTBitcast bc) (decideBitcast a b)
decideArithFloatDst fltB CastNumWiden  a = case decideArithFloat a of
  Just fltA => case decBoolTrue (floatRank a < floatRank b) of
    Just ok => Just (CTNumWidenFloat {fltA} {fltB} {ok})
    Nothing => Nothing
  Nothing => Nothing
decideArithFloatDst fltB CastNumNarrow a = case decideArithFloat a of
  Just fltA => case decBoolTrue (floatRank b < floatRank a) of
    Just ok => Just (CTNumNarrowFloat {fltA} {fltB} {ok})
    Nothing => Nothing
  Nothing => Nothing

public export
decideBitcastOnly : (cop : CastOp) -> (a, b : Ty) -> Maybe (CastTyping cop a b)
decideBitcastOnly CastZExt      _ _ = Nothing
decideBitcastOnly CastSExt      _ _ = Nothing
decideBitcastOnly CastTrunc     _ _ = Nothing
decideBitcastOnly CastSIToFP    _ _ = Nothing
decideBitcastOnly CastUIToFP    _ _ = Nothing
decideBitcastOnly CastFPToSI    _ _ = Nothing
decideBitcastOnly CastFPToUI    _ _ = Nothing
decideBitcastOnly CastBitcast   a b = map (\bc => CTBitcast bc) (decideBitcast a b)
decideBitcastOnly CastNumWiden  _ _ = Nothing
decideBitcastOnly CastNumNarrow _ _ = Nothing

public export
decideBigDst : (cop : CastOp) -> (a : Ty) -> Maybe (CastTyping cop a TBig)
decideBigDst CastZExt      _ = Nothing
decideBigDst CastSExt      _ = Nothing
decideBigDst CastTrunc     _ = Nothing
decideBigDst CastSIToFP    _ = Nothing
decideBigDst CastUIToFP    _ = Nothing
decideBigDst CastFPToSI    _ = Nothing
decideBigDst CastFPToUI    _ = Nothing
decideBigDst CastBitcast   _ = Nothing
decideBigDst CastNumWiden  (TFin _) = Just CTFinWiden
decideBigDst CastNumWiden  a = case asIntTy a of
  Just (_ ** _ ** Refl) => Just CTNumWiden
  Nothing               => Nothing
decideBigDst CastNumNarrow _ = Nothing

public export
decideCharDst : (cop : CastOp) -> (a : Ty) -> Maybe (CastTyping cop a TChar)
decideCharDst CastZExt      _ = Nothing
decideCharDst CastSExt      _ = Nothing
decideCharDst CastTrunc     _ = Nothing
decideCharDst CastSIToFP    _ = Nothing
decideCharDst CastUIToFP    _ = Nothing
decideCharDst CastFPToSI    _ = Nothing
decideCharDst CastFPToUI    _ = Nothing
decideCharDst CastBitcast   _ = Nothing
decideCharDst CastNumWiden  _ = Nothing
decideCharDst CastNumNarrow a = case asIntTy a of
  Just (_ ** _ ** Refl) => Just CTIntChar
  Nothing               => Nothing

||| Single-source decision procedure for `CastTyping` (exhaustive over all 26 `Ty`s).
||| Dispatches on the destination type first so capability types (`TReuseTok`,
||| `THolePtr _`) reject every cast in one definitional step (`Refl`).
public export
decideCastTyping : (cop : CastOp) -> (a, b : Ty) -> Maybe (CastTyping cop a b)
decideCastTyping _   _ TUnit        = Nothing
decideCastTyping _   _ TBool        = Nothing
decideCastTyping cop a (TInt w2 s2) = decideIntDst cop a w2 s2
decideCastTyping cop a TF64         = decideArithFloatDst AFF64  cop a
decideCastTyping cop a TChar        = decideCharDst cop a
decideCastTyping cop a TBig         = decideBigDst cop a
decideCastTyping _   _ TStr         = Nothing
decideCastTyping _   _ TBuilder     = Nothing
decideCastTyping _   _ (TSum _)     = Nothing
decideCastTyping _   _ (TProd _)    = Nothing
decideCastTyping _   _ (TArray _ _) = Nothing
decideCastTyping _   _ (TLArray _ _) = Nothing
decideCastTyping _   _ TBuffer      = Nothing
decideCastTyping _   _ (TIORef _)   = Nothing
decideCastTyping _   _ (TIOArray _) = Nothing
decideCastTyping _   _ (TClosure _) = Nothing
decideCastTyping _   _ (TMemo _)    = Nothing
decideCastTyping _   _ (THolePtr _) = Nothing
decideCastTyping _   _ TReuseTok    = Nothing
decideCastTyping cop a TF32         = decideArithFloatDst AFF32  cop a
decideCastTyping cop a TF16         = decideArithFloatDst AFF16  cop a
decideCastTyping cop a TBF16        = decideArithFloatDst AFBF16 cop a
decideCastTyping cop a TF8E4M3      = decideBitcastOnly cop a TF8E4M3
decideCastTyping cop a TF8E5M2      = decideBitcastOnly cop a TF8E5M2
decideCastTyping cop a (TPacked4 k) = decideBitcastOnly cop a (TPacked4 k)
decideCastTyping _   _ (TVec _ _)   = Nothing
decideCastTyping cop a (TFin b)     = decideBitcastOnly cop a (TFin b)

||| Boolean view of `CastTyping` derived directly from `decideCastTyping`.
public export
castTypesOk : CastOp -> Ty -> Ty -> Bool
castTypesOk cop a b = isJust (decideCastTyping cop a b)

-- Guard kinds & crash causes

public export
data GuardKind
  = GuardNonZero
  | GuardInBounds
  | GuardInRange
  | GuardNonEmpty
  | GuardFinite
  | GuardFitsByte
  | GuardTag

public export
guardKindCode : GuardKind -> Bits8
guardKindCode GuardNonZero  = 0
guardKindCode GuardInBounds = 1
guardKindCode GuardInRange  = 2
guardKindCode GuardNonEmpty = 3
guardKindCode GuardFinite   = 4
guardKindCode GuardFitsByte = 5
guardKindCode GuardTag      = 8

public export
allGuardKinds : List GuardKind
allGuardKinds =
  [ GuardNonZero, GuardInBounds, GuardInRange, GuardNonEmpty
  , GuardFinite, GuardFitsByte, GuardTag
  ]

public export
guardKindFromCode : Bits8 -> Maybe GuardKind
guardKindFromCode = decodeCodeTable guardKindCode allGuardKinds

public export
0 guardKindFromCodeCanon : (b : Bits8) -> (g : GuardKind) -> guardKindFromCode b = Just g -> guardKindCode g = b
guardKindFromCodeCanon = decodeCodeTableCanon guardKindCode allGuardKinds

public export
Eq GuardKind where
  a == b = guardKindCode a == guardKindCode b

public export
guardKindName : GuardKind -> String
guardKindName GuardNonZero  = "nonzero"
guardKindName GuardInBounds = "in_bounds"
guardKindName GuardInRange  = "in_range"
guardKindName GuardNonEmpty = "nonempty"
guardKindName GuardFinite   = "finite"
guardKindName GuardFitsByte = "fits_byte"
guardKindName GuardTag      = "tag"

public export
Show GuardKind where
  show = guardKindName

||| A guard returns its first operand on success. Its remaining operands
||| belong to the relation it establishes. SignedIndexBelow len means
||| 0 <= index && index < len, even when len is an arbitrary signed value.
public export
data GuardCondition a
  = NonZeroInt
  | SignedIndexBelow a
  | SignedSliceWithin a a
  | NonEmptyString
  | FiniteFloat
  | FitsByte
  | MatchesTag a

public export
guardArity : GuardKind -> Nat
guardArity GuardNonZero  = 1
guardArity GuardInBounds = 2
guardArity GuardInRange  = 3
guardArity GuardNonEmpty = 1
guardArity GuardFinite   = 1
guardArity GuardFitsByte = 1
guardArity GuardTag      = 2

public export
record GuardView (a : Type) (0 kind : GuardKind) (0 xs : List a) where
  constructor Guarded
  subject : a
  condition : GuardCondition a
  0 exact : guardArity kind = length xs

public export
guardCondition : (k : GuardKind) -> (xs : List a) -> Maybe (GuardView a k xs)
guardCondition GuardNonZero  xs = case xs of
  [x] => Just (Guarded x NonZeroInt Refl)
  _   => Nothing
guardCondition GuardInBounds xs = case xs of
  [i, len] => Just (Guarded i (SignedIndexBelow len) Refl)
  _        => Nothing
guardCondition GuardInRange  xs = case xs of
  [off, cnt, sz] => Just (Guarded off (SignedSliceWithin cnt sz) Refl)
  _              => Nothing
guardCondition GuardNonEmpty xs = case xs of
  [s] => Just (Guarded s NonEmptyString Refl)
  _   => Nothing
guardCondition GuardFinite   xs = case xs of
  [x] => Just (Guarded x FiniteFloat Refl)
  _   => Nothing
guardCondition GuardFitsByte xs = case xs of
  [x] => Just (Guarded x FitsByte Refl)
  _   => Nothing
guardCondition GuardTag      xs = case xs of
  [t, expected] => Just (Guarded t (MatchesTag expected) Refl)
  _             => Nothing

public export
data CrashCause
  = CrashDivisionByZero
  | CrashIndexOutOfBounds
  | CrashStringIndexOutOfRange
  | CrashHeadOfEmptyString
  | CrashTailOfEmptyString
  | CrashByteRangeOutsideBuffer
  | CrashNonFiniteCast
  | CrashNotAString
  | CrashNoClauseMatched
  | CrashSuspensionForcedItself
  | CrashExitStatusOutOfRange
  | CrashPremiseFalse
  | CrashUserMessage

public export
crashCauseCode : CrashCause -> Bits8
crashCauseCode CrashDivisionByZero         = 0
crashCauseCode CrashIndexOutOfBounds       = 1
crashCauseCode CrashStringIndexOutOfRange  = 2
crashCauseCode CrashHeadOfEmptyString      = 3
crashCauseCode CrashTailOfEmptyString      = 4
crashCauseCode CrashByteRangeOutsideBuffer = 5
crashCauseCode CrashNonFiniteCast          = 6
crashCauseCode CrashNotAString             = 7
crashCauseCode CrashNoClauseMatched        = 8
crashCauseCode CrashSuspensionForcedItself = 9
crashCauseCode CrashExitStatusOutOfRange   = 10
crashCauseCode CrashPremiseFalse           = 11
crashCauseCode CrashUserMessage            = 12

public export
allCrashCauses : List CrashCause
allCrashCauses =
  [ CrashDivisionByZero, CrashIndexOutOfBounds, CrashStringIndexOutOfRange
  , CrashHeadOfEmptyString, CrashTailOfEmptyString, CrashByteRangeOutsideBuffer
  , CrashNonFiniteCast, CrashNotAString, CrashNoClauseMatched
  , CrashSuspensionForcedItself, CrashExitStatusOutOfRange
  , CrashPremiseFalse, CrashUserMessage
  ]

public export
crashCauseFromCode : Bits8 -> Maybe CrashCause
crashCauseFromCode = decodeCodeTable crashCauseCode allCrashCauses

public export
0 crashCauseFromCodeCanon : (b : Bits8) -> (c : CrashCause) -> crashCauseFromCode b = Just c -> crashCauseCode c = b
crashCauseFromCodeCanon = decodeCodeTableCanon crashCauseCode allCrashCauses

public export
Eq CrashCause where
  a == b = crashCauseCode a == crashCauseCode b

public export
crashCauseName : CrashCause -> String
crashCauseName CrashDivisionByZero         = "division_by_zero"
crashCauseName CrashIndexOutOfBounds       = "index_out_of_bounds"
crashCauseName CrashStringIndexOutOfRange  = "string_index_out_of_range"
crashCauseName CrashHeadOfEmptyString      = "head_of_empty_string"
crashCauseName CrashTailOfEmptyString      = "tail_of_empty_string"
crashCauseName CrashByteRangeOutsideBuffer = "byte_range_outside_buffer"
crashCauseName CrashNonFiniteCast          = "non_finite_cast"
crashCauseName CrashNotAString             = "not_a_string"
crashCauseName CrashNoClauseMatched        = "no_clause_matched"
crashCauseName CrashSuspensionForcedItself = "suspension_forced_itself"
crashCauseName CrashExitStatusOutOfRange   = "exit_status_out_of_range"
crashCauseName CrashPremiseFalse           = "premise_false"
crashCauseName CrashUserMessage            = "user_message"

public export
Show CrashCause where
  show = crashCauseName

-- Direct crashes have exactly zero or one operand. A failed guard can
-- report its first input, but never its other bounds or backing values.
public export
data CrashPayload a = BareCrash CrashCause | UserMessage a | ExitStatus a

public export
guardFailure : CrashCause -> a -> CrashPayload a
guardFailure CrashDivisionByZero         _ = BareCrash CrashDivisionByZero
guardFailure CrashIndexOutOfBounds       _ = BareCrash CrashIndexOutOfBounds
guardFailure CrashStringIndexOutOfRange  _ = BareCrash CrashStringIndexOutOfRange
guardFailure CrashHeadOfEmptyString      _ = BareCrash CrashHeadOfEmptyString
guardFailure CrashTailOfEmptyString      _ = BareCrash CrashTailOfEmptyString
guardFailure CrashByteRangeOutsideBuffer _ = BareCrash CrashByteRangeOutsideBuffer
guardFailure CrashNonFiniteCast          _ = BareCrash CrashNonFiniteCast
guardFailure CrashNotAString             _ = BareCrash CrashNotAString
guardFailure CrashNoClauseMatched        _ = BareCrash CrashNoClauseMatched
guardFailure CrashSuspensionForcedItself _ = BareCrash CrashSuspensionForcedItself
guardFailure CrashExitStatusOutOfRange   v = ExitStatus v
guardFailure CrashPremiseFalse           _ = BareCrash CrashPremiseFalse
guardFailure CrashUserMessage            v = UserMessage v

public export
crashPayload : CrashCause -> List a -> Maybe (CrashPayload a)
crashPayload cause []  = Just (BareCrash cause)
crashPayload cause [v] = case guardFailure cause v of
  BareCrash _   => Nothing
  UserMessage x => Just (UserMessage x)
  ExitStatus x  => Just (ExitStatus x)
crashPayload _ (_ :: _ :: _) = Nothing

public export
payloadOk : CrashPayload Ty -> Bool
payloadOk (BareCrash _)   = True
payloadOk (UserMessage t) = t == TStr
payloadOk (ExitStatus t)  = t == TInt W64 Signed

public export
crashTypesOk : CrashCause -> List Ty -> Bool
crashTypesOk cause ts = maybe False payloadOk (crashPayload cause ts)

||| Compatibility relation between a guard's crash cause and its reported subject type.
public export
data GuardCauseOk : CrashCause -> Ty -> Type where
  GCDivisionByZero : GuardCauseOk CrashDivisionByZero r
  GCIndexOutOfBounds : GuardCauseOk CrashIndexOutOfBounds r
  GCStringIndex : GuardCauseOk CrashStringIndexOutOfRange r
  GCHeadEmpty : GuardCauseOk CrashHeadOfEmptyString r
  GCTailEmpty : GuardCauseOk CrashTailOfEmptyString r
  GCByteRange : GuardCauseOk CrashByteRangeOutsideBuffer r
  GCNonFiniteCast : GuardCauseOk CrashNonFiniteCast r
  GCNotAString : GuardCauseOk CrashNotAString r
  GCNoClauseMatched : GuardCauseOk CrashNoClauseMatched r
  GCSuspensionSelf : GuardCauseOk CrashSuspensionForcedItself r
  GCExitStatus : GuardCauseOk CrashExitStatusOutOfRange (TInt W64 Signed)
  GCPremiseFalse : GuardCauseOk CrashPremiseFalse r
  GCUserMessage : GuardCauseOk CrashUserMessage TStr

public export
decideGuardCauseOk : (cause : CrashCause) -> (r : Ty) -> Maybe (GuardCauseOk cause r)
decideGuardCauseOk CrashDivisionByZero         _ = Just GCDivisionByZero
decideGuardCauseOk CrashIndexOutOfBounds       _ = Just GCIndexOutOfBounds
decideGuardCauseOk CrashStringIndexOutOfRange  _ = Just GCStringIndex
decideGuardCauseOk CrashHeadOfEmptyString      _ = Just GCHeadEmpty
decideGuardCauseOk CrashTailOfEmptyString      _ = Just GCTailEmpty
decideGuardCauseOk CrashByteRangeOutsideBuffer _ = Just GCByteRange
decideGuardCauseOk CrashNonFiniteCast          _ = Just GCNonFiniteCast
decideGuardCauseOk CrashNotAString             _ = Just GCNotAString
decideGuardCauseOk CrashNoClauseMatched        _ = Just GCNoClauseMatched
decideGuardCauseOk CrashSuspensionForcedItself _ = Just GCSuspensionSelf
decideGuardCauseOk CrashExitStatusOutOfRange   r = case decEqTy r (TInt W64 Signed) of
  Yes Refl => Just GCExitStatus
  No  _    => Nothing
decideGuardCauseOk CrashPremiseFalse           _ = Just GCPremiseFalse
decideGuardCauseOk CrashUserMessage            r = case decEqTy r TStr of
  Yes Refl => Just GCUserMessage
  No  _    => Nothing

||| Strictly typed guard relation (single source of truth for `Typed` and `Arena.verifyFn`).
||| `GuardFinite` admits every `IsArithFloat` (`TF16`, `TBF16`, `TF32`, `TF64`).
public export
data GuardTyping : GuardKind -> CrashCause -> List Ty -> Ty -> Type where
  GTNonZero  : {auto 0 cOk : GuardCauseOk cause (TInt w s)} ->
               GuardTyping GuardNonZero  cause [TInt w s] (TInt w s)
  GTInBounds : {auto 0 cOk : GuardCauseOk cause (TInt W64 Signed)} ->
               GuardTyping GuardInBounds cause [TInt W64 Signed, TInt W64 Signed] (TInt W64 Signed)
  GTInRange  : {auto 0 cOk : GuardCauseOk cause (TInt W64 Signed)} ->
               GuardTyping GuardInRange  cause [TInt W64 Signed, TInt W64 Signed, TInt W64 Signed] (TInt W64 Signed)
  GTNonEmpty : {auto 0 cOk : GuardCauseOk cause TStr} ->
               GuardTyping GuardNonEmpty cause [TStr] TStr
  GTFinite   : {auto 0 flt : IsArithFloat t} -> {auto 0 cOk : GuardCauseOk cause t} ->
               GuardTyping GuardFinite   cause [t] t
  GTFitsByte : {auto 0 cOk : GuardCauseOk cause (TInt W64 Signed)} ->
               GuardTyping GuardFitsByte cause [TInt W64 Signed] (TInt W64 Signed)
  GTTag      : {auto 0 cOk : GuardCauseOk cause (TInt W32 Unsigned)} ->
               GuardTyping GuardTag      cause [TInt W32 Unsigned, TInt W32 Unsigned] (TInt W32 Unsigned)

public export
0 guardTypingArity : GuardTyping k cause ts res -> guardArity k = length ts
guardTypingArity GTNonZero  = Refl
guardTypingArity GTInBounds = Refl
guardTypingArity GTInRange  = Refl
guardTypingArity GTNonEmpty = Refl
guardTypingArity GTFinite   = Refl
guardTypingArity GTFitsByte = Refl
guardTypingArity GTTag      = Refl

public export
decideGuardTyping : (k : GuardKind) -> (cause : CrashCause) -> (ts : List Ty) -> (res : Ty) ->
                    Maybe (GuardTyping k cause ts res)
decideGuardTyping GuardNonZero cause [TInt w s] (TInt w' s') =
  case (decEqWidth w w', decEqSignedness s s', decideGuardCauseOk cause (TInt w s)) of
    (Yes Refl, Yes Refl, Just cOk) => Just (GTNonZero {cOk})
    _ => Nothing
decideGuardTyping GuardNonZero _ _ _ = Nothing
decideGuardTyping GuardInBounds cause [TInt W64 Signed, TInt W64 Signed] (TInt W64 Signed) =
  map (\cOk => GTInBounds {cOk}) (decideGuardCauseOk cause (TInt W64 Signed))
decideGuardTyping GuardInBounds _ _ _ = Nothing
decideGuardTyping GuardInRange cause [TInt W64 Signed, TInt W64 Signed, TInt W64 Signed] (TInt W64 Signed) =
  map (\cOk => GTInRange {cOk}) (decideGuardCauseOk cause (TInt W64 Signed))
decideGuardTyping GuardInRange _ _ _ = Nothing
decideGuardTyping GuardNonEmpty cause [TStr] TStr =
  map (\cOk => GTNonEmpty {cOk}) (decideGuardCauseOk cause TStr)
decideGuardTyping GuardNonEmpty _ _ _ = Nothing
decideGuardTyping GuardFinite cause [t] res =
  case (decideArithFloat t, decEqTy t res, decideGuardCauseOk cause t) of
    (Just flt, Yes Refl, Just cOk) => Just (GTFinite {flt} {cOk})
    _ => Nothing
decideGuardTyping GuardFinite _ _ _ = Nothing
decideGuardTyping GuardFitsByte cause [TInt W64 Signed] (TInt W64 Signed) =
  map (\cOk => GTFitsByte {cOk}) (decideGuardCauseOk cause (TInt W64 Signed))
decideGuardTyping GuardFitsByte _ _ _ = Nothing
decideGuardTyping GuardTag cause [TInt W32 Unsigned, TInt W32 Unsigned] (TInt W32 Unsigned) =
  map (\cOk => GTTag {cOk}) (decideGuardCauseOk cause (TInt W32 Unsigned))
decideGuardTyping GuardTag _ _ _ = Nothing

public export
guardTyping : (k : GuardKind) -> CrashCause -> (ts : List Ty) -> Ty -> Maybe (GuardView Ty k ts)
guardTyping k cause ts res = do
  _ <- decideGuardTyping k cause ts res
  guardCondition k ts

public export
guardTypesOk : GuardKind -> CrashCause -> List Ty -> Ty -> Bool
guardTypesOk g cause ts t = isJust (decideGuardTyping g cause ts t)

-- Remaining closed sub-enums (single-source codes & names)

public export
data AxisKind
  = AxisLoop | AxisUnroll | AxisUpcast | AxisThread
  | AxisGlobal | AxisLocal | AxisWarp | AxisTensor

public export
axisKindCode : AxisKind -> Bits8
axisKindCode AxisLoop   = 0
axisKindCode AxisUnroll = 1
axisKindCode AxisUpcast = 2
axisKindCode AxisThread = 3
axisKindCode AxisGlobal = 4
axisKindCode AxisLocal  = 5
axisKindCode AxisWarp   = 6
axisKindCode AxisTensor = 7

public export
allAxisKinds : List AxisKind
allAxisKinds = [AxisLoop, AxisUnroll, AxisUpcast, AxisThread, AxisGlobal, AxisLocal, AxisWarp, AxisTensor]

public export
axisKindFromCode : Bits8 -> Maybe AxisKind
axisKindFromCode = decodeCodeTable axisKindCode allAxisKinds

public export
0 axisKindFromCodeCanon : (b : Bits8) -> (a : AxisKind) -> axisKindFromCode b = Just a -> axisKindCode a = b
axisKindFromCodeCanon = decodeCodeTableCanon axisKindCode allAxisKinds

public export
Eq AxisKind where
  a == b = axisKindCode a == axisKindCode b

public export
axisKindName : AxisKind -> String
axisKindName AxisLoop   = "loop"
axisKindName AxisUnroll = "unroll"
axisKindName AxisUpcast = "upcast"
axisKindName AxisThread = "thread"
axisKindName AxisGlobal = "global"
axisKindName AxisLocal  = "local"
axisKindName AxisWarp   = "warp"
axisKindName AxisTensor = "tensor"

public export
data AcOp = AcAdd | AcMul | AcMin | AcMax | AcAnd | AcOr | AcXor

||| Each step consumes two values of the accumulator type and yields that
||| same type. This does not license reassociation of floating-point steps.
public export
data ReduceTyping : AcOp -> Ty -> Type where
  ReduceInt  : ReduceTyping ac (TInt w s)
  ReduceFAdd : {auto 0 flt : IsArithFloat t} -> ReduceTyping AcAdd t
  ReduceFMul : {auto 0 flt : IsArithFloat t} -> ReduceTyping AcMul t
  ReduceFMin : {auto 0 flt : IsArithFloat t} -> ReduceTyping AcMin t
  ReduceFMax : {auto 0 flt : IsArithFloat t} -> ReduceTyping AcMax t
  ReduceAnd  : ReduceTyping AcAnd TBool
  ReduceOr   : ReduceTyping AcOr TBool
  ReduceXor  : ReduceTyping AcXor TBool

public export
decideReduceFloat : {t : Ty} -> (0 flt : IsArithFloat t) -> (ac : AcOp) -> Maybe (ReduceTyping ac t)
decideReduceFloat flt AcAdd = Just (ReduceFAdd {flt})
decideReduceFloat flt AcMul = Just (ReduceFMul {flt})
decideReduceFloat flt AcMin = Just (ReduceFMin {flt})
decideReduceFloat flt AcMax = Just (ReduceFMax {flt})
decideReduceFloat _   AcAnd = Nothing
decideReduceFloat _   AcOr  = Nothing
decideReduceFloat _   AcXor = Nothing

public export
decideReduceBool : (ac : AcOp) -> Maybe (ReduceTyping ac TBool)
decideReduceBool AcAdd = Nothing
decideReduceBool AcMul = Nothing
decideReduceBool AcMin = Nothing
decideReduceBool AcMax = Nothing
decideReduceBool AcAnd = Just ReduceAnd
decideReduceBool AcOr  = Just ReduceOr
decideReduceBool AcXor = Just ReduceXor

public export
decideReduceTyping : (ac : AcOp) -> (t : Ty) -> Maybe (ReduceTyping ac t)
decideReduceTyping _  (TInt _ _)   = Just ReduceInt
decideReduceTyping ac TBool        = decideReduceBool ac
decideReduceTyping ac TF16         = decideReduceFloat AFF16  ac
decideReduceTyping ac TBF16        = decideReduceFloat AFBF16 ac
decideReduceTyping ac TF32         = decideReduceFloat AFF32  ac
decideReduceTyping ac TF64         = decideReduceFloat AFF64  ac
decideReduceTyping _  TUnit        = Nothing
decideReduceTyping _  TChar        = Nothing
decideReduceTyping _  TBig         = Nothing
decideReduceTyping _  TStr         = Nothing
decideReduceTyping _  TBuilder     = Nothing
decideReduceTyping _  (TSum _)     = Nothing
decideReduceTyping _  (TProd _)    = Nothing
decideReduceTyping _  (TArray _ _) = Nothing
decideReduceTyping _  (TLArray _ _) = Nothing
decideReduceTyping _  TBuffer      = Nothing
decideReduceTyping _  (TIORef _)   = Nothing
decideReduceTyping _  (TIOArray _) = Nothing
decideReduceTyping _  (TClosure _) = Nothing
decideReduceTyping _  (TMemo _)    = Nothing
decideReduceTyping _  (THolePtr _) = Nothing
decideReduceTyping _  TReuseTok    = Nothing
decideReduceTyping _  TF8E4M3      = Nothing
decideReduceTyping _  TF8E5M2      = Nothing
decideReduceTyping _  (TPacked4 _) = Nothing
decideReduceTyping _  (TVec _ _)   = Nothing
decideReduceTyping _  (TFin _)     = Nothing

||| Only a fresh allocation can contain destinations. A zero mask has
||| exactly one dynamic representation, so a closed cell needs no mask.
public export
data Formation : Type where
  FreshCell  : Formation
  StaticCell : Formation
  OpenFields : (bits : Bits64) -> (0 nonempty : (bits == 0) = False) -> Formation

public export
formation : Bits64 -> Formation
formation bits with (bits == 0) proof isEmpty
  _ | True  = FreshCell
  _ | False = OpenFields bits isEmpty

public export
holeMask : Formation -> Bits64
holeMask FreshCell           = 0
holeMask StaticCell          = 0
holeMask (OpenFields bits _) = bits

public export
Eq Formation where
  FreshCell      == FreshCell      = True
  FreshCell      == StaticCell     = False
  FreshCell      == OpenFields _ _ = False
  StaticCell     == FreshCell      = False
  StaticCell     == StaticCell     = True
  StaticCell     == OpenFields _ _ = False
  OpenFields _ _ == FreshCell      = False
  OpenFields _ _ == StaticCell     = False
  OpenFields a _ == OpenFields b _ = a == b

||| A nullable reset can allocate instead. Once a token is known to be
||| present, only the same constructor can preserve any stored fields.
public export
data ReusePlan
  = TryReuse Bits64
  | RetagCell
  | SameCtor Bits64
  | OpenReuse Bool Bits64 Bits64

public export
reuseMask : ReusePlan -> Bits64
reuseMask (TryReuse bits) = bits
reuseMask RetagCell       = 0
reuseMask (SameCtor bits) = bits
reuseMask (OpenReuse _ keep _) = keep

public export
reuseHoleMask : ReusePlan -> Bits64
reuseHoleMask (OpenReuse _ _ holes) = holes
reuseHoleMask _ = 0

public export
needsToken : ReusePlan -> Bool
needsToken (TryReuse _) = False
needsToken RetagCell    = True
needsToken (SameCtor _) = True
needsToken (OpenReuse _ _ _) = True

public export
keepsTag : ReusePlan -> Bool
keepsTag (TryReuse _)         = False
keepsTag RetagCell            = False
keepsTag (SameCtor _)         = True
keepsTag (OpenReuse same _ _) = same

public export
Eq ReusePlan where
  TryReuse a        == TryReuse b        = a == b
  RetagCell         == RetagCell         = True
  SameCtor a        == SameCtor b        = a == b
  OpenReuse s1 k1 h1 == OpenReuse s2 k2 h2 = s1 == s2 && k1 == k2 && h1 == h2
  _                 == _                 = False

||| Each relaxation is independent. MMA needs both contraction and reassociation.
public export
record FpContract where
  constructor MkFpContract
  allowFma         : Bool
  allowReassoc     : Bool
  allowScaleFactor : Bool
  allowApproxMath  : Bool
  allowAccWiden    : Bool

public export
Eq FpContract where
  a == b = a.allowFma == b.allowFma
        && a.allowReassoc == b.allowReassoc
        && a.allowScaleFactor == b.allowScaleFactor
        && a.allowApproxMath == b.allowApproxMath
        && a.allowAccWiden == b.allowAccWiden

public export
fpContractStrict : FpContract
fpContractStrict = MkFpContract False False False False False

public export
fpContractAllowsMma : FpContract -> Bool
fpContractAllowsMma c = c.allowFma && c.allowReassoc

public export
fpContractName : FpContract -> String
fpContractName (MkFpContract False False False False False) = "strict_order"
fpContractName (MkFpContract True  False False False False) = "contract_only"
fpContractName (MkFpContract False True  False False False) = "reassoc_only"
fpContractName (MkFpContract False True  False True  False) = "reassoc+approx"
fpContractName (MkFpContract True  True  scale approx widen) =
  "relaxed_mma"
    ++ (if scale  then "+scale"     else "")
    ++ (if approx then "+approx"    else "")
    ++ (if widen  then "+acc_widen" else "")
fpContractName (MkFpContract fma reassoc scale approx widen) =
  let tags = (if fma     then ["fma"]       else [])
          ++ (if reassoc then ["reassoc"]   else [])
          ++ (if scale   then ["scale"]     else [])
          ++ (if approx  then ["approx"]    else [])
          ++ (if widen   then ["acc_widen"] else [])
  in joinPlus tags
  where
    joinPlus : List String -> String
    joinPlus []        = ""
    joinPlus [x]       = x
    joinPlus (x :: xs) = x ++ "+" ++ joinPlus xs

public export
Show FpContract where
  show = fpContractName

||| The operation and its accumulator travel as one. Only import from
||| untyped data needs to decide the relation at run time.
public export
record ScalarStep where
  constructor MkScalarStep
  operation : AcOp
  stateTy : Ty
  0 validStep : ReduceTyping operation stateTy

public export
scalarStep : AcOp -> Ty -> Maybe ScalarStep
scalarStep ac t = do
  ok <- decideReduceTyping ac t
  Just (MkScalarStep ac t ok)

||| A padding value is distinct from the caller's seed. In particular,
||| positive zero is not an additive identity for negative floating zero.
public export
data FoldIdentity = AddZero | MulOne | AllBits | NoBits | DomainMin | DomainMax | NegativeZero

||| Reordering live values and injecting an empty lane are independent.
||| Floating min/max with number-preferred NaNs have no infinity padding.
export
data FoldPermission = Ordered FpContract
                    | NonEmptyTree FpContract
                    | PaddedTree FpContract FoldIdentity

export
foldArithmetic : FoldPermission -> FpContract
foldArithmetic (Ordered c)      = c
foldArithmetic (NonEmptyTree c) = c
foldArithmetic (PaddedTree c _) = c

export
mayContract : FoldPermission -> Bool
mayContract p = (foldArithmetic p).allowFma

export
mayReassociate : FoldPermission -> Bool
mayReassociate (Ordered _)      = False
mayReassociate (NonEmptyTree _) = True
mayReassociate (PaddedTree _ _) = True

export
mergeIdentity : FoldPermission -> Maybe FoldIdentity
mergeIdentity (Ordered _)      = Nothing
mergeIdentity (NonEmptyTree _) = Nothing
mergeIdentity (PaddedTree _ i) = Just i

integerIdentity : AcOp -> FoldIdentity
integerIdentity AcAdd = AddZero
integerIdentity AcMul = MulOne
integerIdentity AcMin = DomainMax
integerIdentity AcMax = DomainMin
integerIdentity AcAnd = AllBits
integerIdentity AcOr  = NoBits
integerIdentity AcXor = NoBits

floatFoldPermission : AcOp -> FpContract -> FoldPermission
floatFoldPermission ac c =
  if c.allowReassoc then case ac of
    AcAdd => PaddedTree c NegativeZero
    AcMul => PaddedTree c MulOne
    AcMin => NonEmptyTree c
    AcMax => NonEmptyTree c
    AcAnd => NonEmptyTree c
    AcOr  => NonEmptyTree c
    AcXor => NonEmptyTree c
  else Ordered c

export
foldPermission : ScalarStep -> FpContract -> FoldPermission
foldPermission (MkScalarStep ac (TInt _ _)    _) c = PaddedTree c (integerIdentity ac)
foldPermission (MkScalarStep ac TBool         _) c = PaddedTree c (integerIdentity ac)
foldPermission (MkScalarStep ac TF16          _) c = floatFoldPermission ac c
foldPermission (MkScalarStep ac TBF16         _) c = floatFoldPermission ac c
foldPermission (MkScalarStep ac TF32          _) c = floatFoldPermission ac c
foldPermission (MkScalarStep ac TF64          _) c = floatFoldPermission ac c
foldPermission (MkScalarStep _  TUnit         _) c = Ordered c
foldPermission (MkScalarStep _  TChar         _) c = Ordered c
foldPermission (MkScalarStep _  TBig          _) c = Ordered c
foldPermission (MkScalarStep _  TStr          _) c = Ordered c
foldPermission (MkScalarStep _  TBuilder      _) c = Ordered c
foldPermission (MkScalarStep _  (TSum _)      _) c = Ordered c
foldPermission (MkScalarStep _  (TProd _)     _) c = Ordered c
foldPermission (MkScalarStep _  (TArray _ _)  _) c = Ordered c
foldPermission (MkScalarStep _  (TLArray _ _) _) c = Ordered c
foldPermission (MkScalarStep _  TBuffer       _) c = Ordered c
foldPermission (MkScalarStep _  (TIORef _)    _) c = Ordered c
foldPermission (MkScalarStep _  (TIOArray _)  _) c = Ordered c
foldPermission (MkScalarStep _  (TClosure _)  _) c = Ordered c
foldPermission (MkScalarStep _  (TMemo _)     _) c = Ordered c
foldPermission (MkScalarStep _  (THolePtr _)  _) c = Ordered c
foldPermission (MkScalarStep _  TReuseTok     _) c = Ordered c
foldPermission (MkScalarStep _  TF8E4M3       _) c = Ordered c
foldPermission (MkScalarStep _  TF8E5M2       _) c = Ordered c
foldPermission (MkScalarStep _  (TPacked4 _)  _) c = Ordered c
foldPermission (MkScalarStep _  (TVec _ _)    _) c = Ordered c
foldPermission (MkScalarStep _  (TFin _)      _) c = Ordered c

public export
acOpCode : AcOp -> Bits8
acOpCode AcAdd = 0
acOpCode AcMul = 1
acOpCode AcMin = 2
acOpCode AcMax = 3
acOpCode AcAnd = 4
acOpCode AcOr  = 5
acOpCode AcXor = 6

public export
allAcOps : List AcOp
allAcOps = [AcAdd, AcMul, AcMin, AcMax, AcAnd, AcOr, AcXor]

public export
acOpFromCode : Bits8 -> Maybe AcOp
acOpFromCode = decodeCodeTable acOpCode allAcOps

public export
0 acOpFromCodeCanon : (b : Bits8) -> (a : AcOp) -> acOpFromCode b = Just a -> acOpCode a = b
acOpFromCodeCanon = decodeCodeTableCanon acOpCode allAcOps

public export
Eq AcOp where
  a == b = acOpCode a == acOpCode b

public export
acOpName : AcOp -> String
acOpName AcAdd = "add"
acOpName AcMul = "mul"
acOpName AcMin = "min"
acOpName AcMax = "max"
acOpName AcAnd = "and"
acOpName AcOr  = "or"
acOpName AcXor = "xor"

public export
data AllocKind
  = AllocHeapUncounted | AllocHeapObject | AllocBuffer
  | AllocIORef | AllocArena | AllocLocal
  | AllocShared | AllocPeer | AllocBuilder | AllocCaf

public export
allocKindCode : AllocKind -> Bits8
allocKindCode AllocHeapUncounted = 0
allocKindCode AllocHeapObject    = 1
allocKindCode AllocBuffer        = 2
allocKindCode AllocIORef         = 3
allocKindCode AllocArena         = 5
allocKindCode AllocLocal         = 6
allocKindCode AllocShared        = 7
allocKindCode AllocPeer          = 8
allocKindCode AllocBuilder       = 9
allocKindCode AllocCaf           = 10

public export
allAllocKinds : List AllocKind
allAllocKinds =
  [ AllocHeapUncounted, AllocHeapObject, AllocBuffer, AllocIORef
  , AllocArena, AllocLocal, AllocShared, AllocPeer, AllocBuilder, AllocCaf
  ]

public export
allocKindFromCode : Bits8 -> Maybe AllocKind
allocKindFromCode = decodeCodeTable allocKindCode allAllocKinds

public export
0 allocKindFromCodeCanon : (b : Bits8) -> (a : AllocKind) -> allocKindFromCode b = Just a -> allocKindCode a = b
allocKindFromCodeCanon = decodeCodeTableCanon allocKindCode allAllocKinds

public export
Eq AllocKind where
  a == b = allocKindCode a == allocKindCode b

public export
allocKindName : AllocKind -> String
allocKindName AllocHeapUncounted = "heap_raw"
allocKindName AllocHeapObject    = "heap_obj"
allocKindName AllocBuffer        = "buffer"
allocKindName AllocIORef         = "ioref"
allocKindName AllocArena         = "arena"
allocKindName AllocLocal         = "local"
allocKindName AllocShared        = "shared"
allocKindName AllocPeer          = "peer"
allocKindName AllocBuilder       = "builder"
allocKindName AllocCaf           = "caf"

-- An exchange moves the sole owner. A read or a retaining write must
-- allow the caller and the slot to own the same value simultaneously.
public export
data SlotTransfer = MoveSlot | RetainSlot

-- A slot cannot outlive a transient hole or reuse token. A counted array
-- owns its elements independently of how its address is passed around.
-- Exhaustive over all 26 `Ty` constructors so new linear capabilities can
-- never fail open into a slot.
public export
slotElementOk : SlotTransfer -> Ty -> Bool
slotElementOk _          TUnit         = True
slotElementOk _          TBool         = True
slotElementOk _          (TInt _ _)    = True
slotElementOk _          TF64          = True
slotElementOk _          TChar         = True
slotElementOk _          TBig          = True
slotElementOk _          TStr          = True
slotElementOk MoveSlot   TBuilder      = True
slotElementOk RetainSlot TBuilder      = False
slotElementOk _          (TSum _)      = True
slotElementOk mode       (TProd ts)    = fields ts
  where
    fields : List Ty -> Bool
    fields []          = True
    fields (t :: rest) = slotElementOk mode t && fields rest
slotElementOk _          (TArray _ t)  = slotElementOk MoveSlot t
slotElementOk _          (TLArray _ t) = slotElementOk MoveSlot t
slotElementOk _          TBuffer       = True
slotElementOk _          (TIORef t)    = slotElementOk RetainSlot t
slotElementOk _          (TIOArray t)  = slotElementOk MoveSlot t
slotElementOk _          (TClosure _)  = True
slotElementOk _          (TMemo _)     = True
slotElementOk _          (THolePtr _)  = False
slotElementOk _          TReuseTok     = False
slotElementOk _          TF32          = True
slotElementOk _          TF16          = True
slotElementOk _          TBF16         = True
slotElementOk _          TF8E4M3       = True
slotElementOk _          TF8E5M2       = True
slotElementOk _          (TPacked4 _)  = True
slotElementOk _          (TVec lanes t) = lanes > 0 && isPrimScalarTy t
slotElementOk _          (TFin _)      = True

-- A count alone can create only zero-initialized plain data. Handles,
-- managed owners and transient capabilities require a real producer.
public export
zeroSlotTy : Ty -> Bool
zeroSlotTy TUnit         = True
zeroSlotTy TBool         = True
zeroSlotTy (TInt _ _)    = True
zeroSlotTy TF64          = True
zeroSlotTy TChar         = True
zeroSlotTy TBig          = False
zeroSlotTy TStr          = False
zeroSlotTy TBuilder      = False
zeroSlotTy (TSum _)      = False
zeroSlotTy (TProd _)     = False
zeroSlotTy (TArray _ _)  = False
zeroSlotTy (TLArray _ _) = False
zeroSlotTy TBuffer       = False
zeroSlotTy (TIORef _)    = False
zeroSlotTy (TIOArray _)  = False
zeroSlotTy (TClosure _)  = False
zeroSlotTy (TMemo _)     = False
zeroSlotTy (THolePtr _)  = False
zeroSlotTy TReuseTok     = False
zeroSlotTy TF32          = True
zeroSlotTy TF16          = True
zeroSlotTy TBF16         = True
zeroSlotTy TF8E4M3       = True
zeroSlotTy TF8E5M2       = True
zeroSlotTy (TPacked4 _)  = True
zeroSlotTy (TVec lanes t) = lanes > 0 && isPrimScalarTy t
zeroSlotTy (TFin _)      = True

-- All other arrays publish only after one value per coordinate has
-- moved into place. Mutable indexing has a single signed coordinate.
public export
arrayBuildOutput : Ty -> Maybe (Nat, Ty)
arrayBuildOutput TUnit         = Nothing
arrayBuildOutput TBool         = Nothing
arrayBuildOutput (TInt _ _)    = Nothing
arrayBuildOutput TF64          = Nothing
arrayBuildOutput TChar         = Nothing
arrayBuildOutput TBig          = Nothing
arrayBuildOutput TStr          = Nothing
arrayBuildOutput TBuilder      = Nothing
arrayBuildOutput (TSum _)      = Nothing
arrayBuildOutput (TProd _)     = Nothing
arrayBuildOutput (TArray rk t) = guard (slotElementOk MoveSlot t) $> (rk, t)
arrayBuildOutput (TLArray 1 t) = guard (slotElementOk MoveSlot t) $> (1, t)
arrayBuildOutput (TLArray _ _) = Nothing
arrayBuildOutput TBuffer       = Nothing
arrayBuildOutput (TIORef _)    = Nothing
arrayBuildOutput (TIOArray t)  = guard (slotElementOk MoveSlot t) $> (1, t)
arrayBuildOutput (TClosure _)  = Nothing
arrayBuildOutput (TMemo _)     = Nothing
arrayBuildOutput (THolePtr _)  = Nothing
arrayBuildOutput TReuseTok     = Nothing
arrayBuildOutput TF32          = Nothing
arrayBuildOutput TF16          = Nothing
arrayBuildOutput TBF16         = Nothing
arrayBuildOutput TF8E4M3       = Nothing
arrayBuildOutput TF8E5M2       = Nothing
arrayBuildOutput (TPacked4 _)  = Nothing
arrayBuildOutput (TVec _ _)    = Nothing
arrayBuildOutput (TFin _)      = Nothing

-- Derive the exact telescope from the result. The typed constructor can
-- use it directly, without reducing the runtime equality decision on Ty.
public export
allocArity : AllocKind -> Nat
allocArity AllocHeapUncounted = 1
allocArity AllocHeapObject    = 1
allocArity AllocBuffer        = 1
allocArity AllocIORef         = 1
allocArity AllocArena         = 1
allocArity AllocLocal         = 1
allocArity AllocShared        = 1
allocArity AllocPeer          = 1
allocArity AllocBuilder       = 0
allocArity AllocCaf           = 1

larrayAllocKind : AllocKind -> Bool
larrayAllocKind AllocHeapUncounted = True
larrayAllocKind AllocHeapObject    = True
larrayAllocKind AllocBuffer        = False
larrayAllocKind AllocIORef         = False
larrayAllocKind AllocArena         = True
larrayAllocKind AllocLocal         = True
larrayAllocKind AllocShared        = True
larrayAllocKind AllocPeer          = True
larrayAllocKind AllocBuilder       = False
larrayAllocKind AllocCaf           = False

public export
allocationOperand : AllocKind -> Ty -> Maybe Ty
allocationOperand kind (TLArray _ t) = guard (larrayAllocKind kind && zeroSlotTy t) $> TInt W64 Signed
allocationOperand AllocIORef (TIORef t) = guard (slotElementOk RetainSlot t) $> t
allocationOperand AllocCaf   (TIORef t@(TSum _)) = Just t
allocationOperand AllocCaf   (TIORef _) = Nothing
allocationOperand AllocHeapUncounted (TIORef _) = Nothing
allocationOperand AllocHeapObject    (TIORef _) = Nothing
allocationOperand AllocBuffer        (TIORef _) = Nothing
allocationOperand AllocArena         (TIORef _) = Nothing
allocationOperand AllocLocal         (TIORef _) = Nothing
allocationOperand AllocShared        (TIORef _) = Nothing
allocationOperand AllocPeer          (TIORef _) = Nothing
allocationOperand AllocBuilder       (TIORef _) = Nothing
allocationOperand AllocBuffer TBuffer = Just (TInt W64 Signed)
allocationOperand AllocHeapUncounted TBuffer = Nothing
allocationOperand AllocHeapObject    TBuffer = Nothing
allocationOperand AllocIORef         TBuffer = Nothing
allocationOperand AllocArena         TBuffer = Nothing
allocationOperand AllocLocal         TBuffer = Nothing
allocationOperand AllocShared        TBuffer = Nothing
allocationOperand AllocPeer          TBuffer = Nothing
allocationOperand AllocBuilder       TBuffer = Nothing
allocationOperand AllocCaf           TBuffer = Nothing
allocationOperand _ TUnit         = Nothing
allocationOperand _ TBool         = Nothing
allocationOperand _ (TInt _ _)    = Nothing
allocationOperand _ TF64          = Nothing
allocationOperand _ TChar         = Nothing
allocationOperand _ TBig          = Nothing
allocationOperand _ TStr          = Nothing
allocationOperand _ TBuilder      = Nothing
allocationOperand _ (TSum _)      = Nothing
allocationOperand _ (TProd _)     = Nothing
allocationOperand _ (TArray _ _)  = Nothing
allocationOperand _ (TIOArray _)  = Nothing
allocationOperand _ (TClosure _)  = Nothing
allocationOperand _ (TMemo _)     = Nothing
allocationOperand _ (THolePtr _)  = Nothing
allocationOperand _ TReuseTok     = Nothing
allocationOperand _ TF32          = Nothing
allocationOperand _ TF16          = Nothing
allocationOperand _ TBF16         = Nothing
allocationOperand _ TF8E4M3       = Nothing
allocationOperand _ TF8E5M2       = Nothing
allocationOperand _ (TPacked4 _)  = Nothing
allocationOperand _ (TVec _ _)    = Nothing
allocationOperand _ (TFin _)      = Nothing

public export
allocationInputs : AllocKind -> Ty -> Maybe (List Ty)
allocationInputs AllocHeapUncounted ty = map (\t => [t]) (allocationOperand AllocHeapUncounted ty)
allocationInputs AllocHeapObject    ty = map (\t => [t]) (allocationOperand AllocHeapObject ty)
allocationInputs AllocBuffer        ty = map (\t => [t]) (allocationOperand AllocBuffer ty)
allocationInputs AllocIORef         ty = map (\t => [t]) (allocationOperand AllocIORef ty)
allocationInputs AllocArena         ty = map (\t => [t]) (allocationOperand AllocArena ty)
allocationInputs AllocLocal         ty = map (\t => [t]) (allocationOperand AllocLocal ty)
allocationInputs AllocShared        ty = map (\t => [t]) (allocationOperand AllocShared ty)
allocationInputs AllocPeer          ty = map (\t => [t]) (allocationOperand AllocPeer ty)
allocationInputs AllocBuilder       ty = guard (ty == TBuilder) $> []
allocationInputs AllocCaf           ty = map (\t => [t]) (allocationOperand AllocCaf ty)

0 optSingletonWidth : (m : Maybe Ty) -> map (\t => [t]) m = Just ts -> 1 = length ts
optSingletonWidth (Just _) Refl = Refl
optSingletonWidth Nothing  Refl impossible

public export
0 allocationWidth : (kind : AllocKind) -> (ty : Ty) -> allocationInputs kind ty = Just ts ->
                    allocArity kind = length ts
allocationWidth AllocHeapUncounted ty ok = optSingletonWidth (allocationOperand AllocHeapUncounted ty) ok
allocationWidth AllocHeapObject    ty ok = optSingletonWidth (allocationOperand AllocHeapObject ty) ok
allocationWidth AllocBuffer        ty ok = optSingletonWidth (allocationOperand AllocBuffer ty) ok
allocationWidth AllocIORef         ty ok = optSingletonWidth (allocationOperand AllocIORef ty) ok
allocationWidth AllocArena         ty ok = optSingletonWidth (allocationOperand AllocArena ty) ok
allocationWidth AllocLocal         ty ok = optSingletonWidth (allocationOperand AllocLocal ty) ok
allocationWidth AllocShared        ty ok = optSingletonWidth (allocationOperand AllocShared ty) ok
allocationWidth AllocPeer          ty ok = optSingletonWidth (allocationOperand AllocPeer ty) ok
allocationWidth AllocBuilder       ty ok with (ty == TBuilder)
  _ | True  = case ok of Refl => Refl
  _ | False = case ok of Refl impossible
allocationWidth AllocCaf           ty ok = optSingletonWidth (allocationOperand AllocCaf ty) ok

public export
allocTypesOk : AllocKind -> List Ty -> Ty -> Bool
allocTypesOk kind args result = allocationInputs kind result == Just args

-- Hardware-aligned Shuffle, CacheHint, and MemScope sub-enums

public export
data ShuffleMode
  = ShflXor | ShflDown | ShflUp | ShflIdx | ShflBroadcast

public export
shuffleModeCode : ShuffleMode -> Bits8
shuffleModeCode ShflXor       = 0
shuffleModeCode ShflDown      = 1
shuffleModeCode ShflUp        = 2
shuffleModeCode ShflIdx       = 3
shuffleModeCode ShflBroadcast = 4

public export
allShuffleModes : List ShuffleMode
allShuffleModes = [ShflXor, ShflDown, ShflUp, ShflIdx, ShflBroadcast]

public export
shuffleModeFromCode : Bits8 -> Maybe ShuffleMode
shuffleModeFromCode = decodeCodeTable shuffleModeCode allShuffleModes

public export
0 shuffleModeFromCodeCanon : (b : Bits8) -> (m : ShuffleMode) -> shuffleModeFromCode b = Just m -> shuffleModeCode m = b
shuffleModeFromCodeCanon = decodeCodeTableCanon shuffleModeCode allShuffleModes

public export
Eq ShuffleMode where
  a == b = shuffleModeCode a == shuffleModeCode b

public export
shuffleModeName : ShuffleMode -> String
shuffleModeName ShflXor       = "xor"
shuffleModeName ShflDown      = "down"
shuffleModeName ShflUp        = "up"
shuffleModeName ShflIdx       = "idx"
shuffleModeName ShflBroadcast = "broadcast"

public export
Show ShuffleMode where
  show = shuffleModeName

public export
data CacheHint = CacheDefault | CacheStreaming | CachePersist

public export
cacheHintCode : CacheHint -> Bits8
cacheHintCode CacheDefault   = 0
cacheHintCode CacheStreaming = 1
cacheHintCode CachePersist   = 2

public export
allCacheHints : List CacheHint
allCacheHints = [CacheDefault, CacheStreaming, CachePersist]

public export
cacheHintFromCode : Bits8 -> Maybe CacheHint
cacheHintFromCode = decodeCodeTable cacheHintCode allCacheHints

public export
0 cacheHintFromCodeCanon : (b : Bits8) -> (c : CacheHint) -> cacheHintFromCode b = Just c -> cacheHintCode c = b
cacheHintFromCodeCanon = decodeCodeTableCanon cacheHintCode allCacheHints

public export
Eq CacheHint where
  a == b = cacheHintCode a == cacheHintCode b

public export
cacheHintName : CacheHint -> String
cacheHintName CacheDefault   = "default"
cacheHintName CacheStreaming = "streaming"
cacheHintName CachePersist   = "persist"

public export
Show CacheHint where
  show = cacheHintName

||| Fences order the issuing thread's memory accesses without waiting.
||| Arrivals require the whole named team and acquire/release shared memory.
||| There is no grid-wide arrival or partial participant mask.
public export
data Sync = FenceThread | FenceDevice | FenceSystem | ArriveWarp | ArriveCta

public export
syncCode : Sync -> Bits8
syncCode FenceThread = 0
syncCode FenceDevice = 1
syncCode FenceSystem = 2
syncCode ArriveWarp  = 3
syncCode ArriveCta   = 4

public export
allSyncs : List Sync
allSyncs = [FenceThread, FenceDevice, FenceSystem, ArriveWarp, ArriveCta]

public export
syncFromCode : Bits8 -> Maybe Sync
syncFromCode = decodeCodeTable syncCode allSyncs

public export
0 syncFromCodeCanon : (b : Bits8) -> (s : Sync) -> syncFromCode b = Just s -> syncCode s = b
syncFromCodeCanon = decodeCodeTableCanon syncCode allSyncs

public export
Eq Sync where
  a == b = syncCode a == syncCode b

public export
Show Sync where
  show FenceThread = "fence.thread"
  show FenceDevice = "fence.device"
  show FenceSystem = "fence.system"
  show ArriveWarp  = "arrive.warp.shared"
  show ArriveCta   = "arrive.cta.shared"

public export
data MemScope = ScopeThread | ScopeWarp | ScopeCta | ScopeDevice | ScopeSystem

public export
memScopeCode : MemScope -> Bits8
memScopeCode ScopeThread = 0
memScopeCode ScopeWarp   = 1
memScopeCode ScopeCta    = 2
memScopeCode ScopeDevice = 3
memScopeCode ScopeSystem = 4

public export
allMemScopes : List MemScope
allMemScopes = [ScopeThread, ScopeWarp, ScopeCta, ScopeDevice, ScopeSystem]

public export
memScopeFromCode : Bits8 -> Maybe MemScope
memScopeFromCode = decodeCodeTable memScopeCode allMemScopes

public export
0 memScopeFromCodeCanon : (b : Bits8) -> (s : MemScope) -> memScopeFromCode b = Just s -> memScopeCode s = b
memScopeFromCodeCanon = decodeCodeTableCanon memScopeCode allMemScopes

public export
Eq MemScope where
  a == b = memScopeCode a == memScopeCode b

public export
memScopeName : MemScope -> String
memScopeName ScopeThread = "thread"
memScopeName ScopeWarp   = "warp"
memScopeName ScopeCta    = "cta"
memScopeName ScopeDevice = "device"
memScopeName ScopeSystem = "system"

public export
Show MemScope where
  show = memScopeName

-- The immutable extent precedes the payload on these mutable objects.
public export
hasStoredExtent : Ty -> Bool
hasStoredExtent TUnit         = False
hasStoredExtent TBool         = False
hasStoredExtent (TInt _ _)    = False
hasStoredExtent TF64          = False
hasStoredExtent TChar         = False
hasStoredExtent TBig          = False
hasStoredExtent TStr          = False
hasStoredExtent TBuilder      = False
hasStoredExtent (TSum _)      = False
hasStoredExtent (TProd _)     = False
hasStoredExtent (TArray _ _)  = False
hasStoredExtent (TLArray _ _) = False
hasStoredExtent TBuffer       = True
hasStoredExtent (TIORef _)    = False
hasStoredExtent (TIOArray _)  = True
hasStoredExtent (TClosure _)  = False
hasStoredExtent (TMemo _)     = False
hasStoredExtent (THolePtr _)  = False
hasStoredExtent TReuseTok     = False
hasStoredExtent TF32          = False
hasStoredExtent TF16          = False
hasStoredExtent TBF16         = False
hasStoredExtent TF8E4M3       = False
hasStoredExtent TF8E5M2       = False
hasStoredExtent (TPacked4 _)  = False
hasStoredExtent (TVec _ _)    = False
hasStoredExtent (TFin _)      = False

-- The address determines whether an index is present and what it counts.
-- Byte offsets have no element alignment, even for a word-sized primitive.
public export
data BufferAddress a = RefCell a | ExtentOf a | LinearSlot a a | IOSlot a a | ByteOffset a a

public export
data BufferAction a = ReadCell | WriteCell a | ExchangeCell MemScope CacheHint a

export
record BufferAccess (a : Type) where
  constructor Access
  location : BufferAddress a
  element : Ty
  operation : BufferAction a

export
(.address) : BufferAccess a -> BufferAddress a
(.address) b = b.location

export
(.elementTy) : BufferAccess a -> Ty
(.elementTy) b = b.element

export
(.action) : BufferAccess a -> BufferAction a
(.action) b = b.operation

-- Typed operands and dynamic values share one access decoder. Only
-- an exchange moves a slot. The other operations must admit retention.
public export
decodeSlotAccess : BufferAction () -> Ty -> List (Ty, a) -> Maybe (BufferAccess a)
decodeSlotAccess op result args = case args of
  (TIORef t, ref) :: rest => typed (RefCell ref) t rest
  (TLArray 1 t, buf) :: (TInt W64 Signed, i) :: rest => typed (LinearSlot buf i) t rest
  (TIOArray t, buf) :: (TInt W64 Signed, i) :: rest => typed (IOSlot buf i) t rest
  [(t, buf)] => case op of
    ReadCell           => guard (hasStoredExtent t && result == TInt W64 Signed) $> Access (ExtentOf buf) result ReadCell
    WriteCell ()       => Nothing
    ExchangeCell _ _ () => Nothing
  (TBuffer, buf) :: (TInt W64 Signed, i) :: rest => case op of
    ReadCell => case rest of
      [] => guard (isPrimScalarTy result) $> Access (ByteOffset buf i) result ReadCell
      _  => Nothing
    WriteCell () => case rest of
      [(t, v)] => guard (result == TUnit && isPrimScalarTy t) $> Access (ByteOffset buf i) t (WriteCell v)
      _        => Nothing
    ExchangeCell _ _ () => Nothing
  _ => Nothing
  where
    typed : BufferAddress a -> Ty -> List (Ty, a) -> Maybe (BufferAccess a)
    typed loc t rest = case op of
      ReadCell => case rest of
        [] => guard (result == t && slotElementOk RetainSlot t) $> Access loc t ReadCell
        _  => Nothing
      WriteCell () => case rest of
        [(u, v)] => guard (result == TUnit && u == t && slotElementOk RetainSlot t) $> Access loc t (WriteCell v)
        _        => Nothing
      ExchangeCell sc ch () => case rest of
        [(u, v)] => guard (result == t && u == t && slotElementOk MoveSlot t) $> Access loc t (ExchangeCell sc ch v)
        _        => Nothing

public export
0 slotSignature : BufferAction () -> Ty -> List Ty -> Bool
slotSignature op result args = maybe False (const True) (decodeSlotAccess op result (map (, ()) args))

-- A closed suspension may still allocate a fresh memo on each execution.
public export
memoCapturesOk : Bool -> List Ty -> Bool
memoCapturesOk True  ts = null ts
memoCapturesOk False _  = True

public export
data DropKind
  = DropFull | DropUniqueDeep | DropUnshare | DropToken | DropMaybeToken

public export
dropKindCode : DropKind -> Bits8
dropKindCode DropFull       = 0
dropKindCode DropUniqueDeep = 1
dropKindCode DropUnshare    = 2
dropKindCode DropToken      = 3
dropKindCode DropMaybeToken = 4

public export
allDropKinds : List DropKind
allDropKinds = [DropFull, DropUniqueDeep, DropUnshare, DropToken, DropMaybeToken]

public export
dropKindFromCode : Bits8 -> Maybe DropKind
dropKindFromCode = decodeCodeTable dropKindCode allDropKinds

public export
0 dropKindFromCodeCanon : (b : Bits8) -> (d : DropKind) -> dropKindFromCode b = Just d -> dropKindCode d = b
dropKindFromCodeCanon = decodeCodeTableCanon dropKindCode allDropKinds

public export
Eq DropKind where
  a == b = dropKindCode a == dropKindCode b

public export
dropKindName : DropKind -> String
dropKindName DropFull       = "full"
dropKindName DropUniqueDeep = "unique"
dropKindName DropUnshare    = "unshare"
dropKindName DropToken      = "token"
dropKindName DropMaybeToken = "maybe_token"

||| Strictly typed input relation for `OpDrop` (token drops accept only `TReuseTok`).
public export
data DropTyping : DropKind -> List Ty -> Type where
  DTFull       : DropTyping DropFull       [t]
  DTUniqueDeep : DropTyping DropUniqueDeep [t]
  DTUnshare    : DropTyping DropUnshare    [t]
  DTToken      : DropTyping DropToken      [TReuseTok]
  DTMaybeToken : DropTyping DropMaybeToken [TReuseTok]

public export
decideDropTyping : (dk : DropKind) -> (ts : List Ty) -> Maybe (DropTyping dk ts)
decideDropTyping DropFull ts = case ts of
  [_] => Just DTFull
  _   => Nothing
decideDropTyping DropUniqueDeep ts = case ts of
  [_] => Just DTUniqueDeep
  _   => Nothing
decideDropTyping DropUnshare ts = case ts of
  [_] => Just DTUnshare
  _   => Nothing
decideDropTyping DropToken ts = case ts of
  [t] => case decEqTy t TReuseTok of
    Yes Refl => Just DTToken
    No  _    => Nothing
  _   => Nothing
decideDropTyping DropMaybeToken ts = case ts of
  [t] => case decEqTy t TReuseTok of
    Yes Refl => Just DTMaybeToken
    No  _    => Nothing
  _   => Nothing

||| Linear TRMC destination hole sub-operations (eliminating `CHole`,
||| `FieldHoleAddr`, and dummy index 0 on `Load`/`Store`).
public export
data HoleKind
  = HoleRoot
  | HoleField Nat
  | HoleFill
  | HoleTake

public export
Eq HoleKind where
  HoleRoot    == HoleRoot    = True
  HoleRoot    == HoleField _ = False
  HoleRoot    == HoleFill    = False
  HoleRoot    == HoleTake    = False
  HoleField _ == HoleRoot    = False
  HoleField i == HoleField j = i == j
  HoleField _ == HoleFill    = False
  HoleField _ == HoleTake    = False
  HoleFill    == HoleRoot    = False
  HoleFill    == HoleField _ = False
  HoleFill    == HoleFill    = True
  HoleFill    == HoleTake    = False
  HoleTake    == HoleRoot    = False
  HoleTake    == HoleField _ = False
  HoleTake    == HoleFill    = False
  HoleTake    == HoleTake    = True

public export
holeKindName : HoleKind -> String
holeKindName HoleRoot      = "root"
holeKindName (HoleField i) = "field#" ++ show i
holeKindName HoleFill      = "fill"
holeKindName HoleTake      = "take"

public export
data FrameKind
  = FramePush | FrameTop | FramePop | FrameFieldLoad | FrameFieldStore

public export
frameKindCode : FrameKind -> Bits8
frameKindCode FramePush       = 0
frameKindCode FrameTop        = 1
frameKindCode FramePop        = 2
frameKindCode FrameFieldLoad  = 3
frameKindCode FrameFieldStore = 4

public export
allFrameKinds : List FrameKind
allFrameKinds = [FramePush, FrameTop, FramePop, FrameFieldLoad, FrameFieldStore]

public export
frameKindFromCode : Bits8 -> Maybe FrameKind
frameKindFromCode = decodeCodeTable frameKindCode allFrameKinds

public export
0 frameKindFromCodeCanon : (b : Bits8) -> (f : FrameKind) -> frameKindFromCode b = Just f -> frameKindCode f = b
frameKindFromCodeCanon = decodeCodeTableCanon frameKindCode allFrameKinds

public export
Eq FrameKind where
  a == b = frameKindCode a == frameKindCode b

public export
frameKindName : FrameKind -> String
frameKindName FramePush       = "push"
frameKindName FrameTop        = "top"
frameKindName FramePop        = "pop"
frameKindName FrameFieldLoad  = "fload"
frameKindName FrameFieldStore = "fstore"

-- Frames use signed 64-bit byte addresses. Decode the wire operands once
-- per consumer, keeping the checked address separate from the payload.
public export
frameArity : FrameKind -> Nat
frameArity FramePush       = 0
frameArity FrameTop        = 0
frameArity FramePop        = 0
frameArity FrameFieldLoad  = 1
frameArity FrameFieldStore = 2

public export
data FrameAccess : Type -> (a : Type) -> (0 kind : FrameKind) -> (0 xs : List a) -> Type where
  FrameEnter  : Nat -> FrameAccess p a FramePush []
  FrameCursor : FrameAccess p a FrameTop []
  FrameLeave  : Nat -> FrameAccess p a FramePop []
  FrameRead   : p -> Nat -> FrameAccess p a FrameFieldLoad [base]
  FrameWrite  : p -> Nat -> a -> FrameAccess p a FrameFieldStore [base, value]

public export
frameAccess : (a -> Maybe p) -> (kind : FrameKind) -> Nat -> Ty -> (xs : List a) ->
              Maybe (FrameAccess p a kind xs)
frameAccess _ FramePush n (TInt W64 Signed) [] = Just (FrameEnter n)
frameAccess _ FramePush _ _ _ = Nothing
frameAccess _ FrameTop 0 (TInt W64 Signed) [] = Just FrameCursor
frameAccess _ FrameTop _ _ _ = Nothing
frameAccess _ FramePop n TUnit [] = Just (FrameLeave n)
frameAccess _ FramePop _ _ _ = Nothing
frameAccess addr FrameFieldLoad off _ [b] = map (\p => FrameRead p off) (addr b)
frameAccess _ FrameFieldLoad _ _ _ = Nothing
frameAccess addr FrameFieldStore off TUnit [b, v] = map (\p => FrameWrite p off v) (addr b)
frameAccess _ FrameFieldStore _ _ _ = Nothing

public export
frameAddress : Ty -> Maybe ()
frameAddress ty = case decEqTy ty (TInt W64 Signed) of
  Yes _ => Just ()
  No  _ => Nothing

public export
frameSignature : FrameKind -> Nat -> Ty -> List Ty -> Bool
frameSignature kind off result operands = isJust (frameAccess frameAddress kind off result operands)

public export
0 frameArityOf : (access : Maybe (FrameAccess p a kind xs)) -> isJust access = True ->
                 frameArity kind = length xs
frameArityOf (Just (FrameEnter _))    _ = Refl
frameArityOf (Just FrameCursor)       _ = Refl
frameArityOf (Just (FrameLeave _))    _ = Refl
frameArityOf (Just (FrameRead _ _))   _ = Refl
frameArityOf (Just (FrameWrite _ _ _)) _ = Refl
frameArityOf Nothing Refl impossible

public export
data RegionKind
  = RgnFnBody | RgnJoin | RgnLoop | RgnSwitchArm
  | RgnLambda | RgnMemo | RgnArrayBody | RgnRangeBody
  | RgnReduceBody | RgnUpdateBody

public export
rgnKindCode : RegionKind -> Bits8
rgnKindCode RgnFnBody     = 0
rgnKindCode RgnJoin       = 1
rgnKindCode RgnLoop       = 2
rgnKindCode RgnSwitchArm  = 3
rgnKindCode RgnLambda     = 4
rgnKindCode RgnMemo       = 5
rgnKindCode RgnArrayBody  = 6
rgnKindCode RgnRangeBody  = 7
rgnKindCode RgnReduceBody = 8
rgnKindCode RgnUpdateBody = 9

public export
allRegionKinds : List RegionKind
allRegionKinds =
  [ RgnFnBody, RgnJoin, RgnLoop, RgnSwitchArm, RgnLambda
  , RgnMemo, RgnArrayBody, RgnRangeBody, RgnReduceBody, RgnUpdateBody
  ]

public export
rgnKindFromCode : Bits8 -> Maybe RegionKind
rgnKindFromCode = decodeCodeTable rgnKindCode allRegionKinds

public export
0 rgnKindFromCodeCanon : (b : Bits8) -> (r : RegionKind) -> rgnKindFromCode b = Just r -> rgnKindCode r = b
rgnKindFromCodeCanon = decodeCodeTableCanon rgnKindCode allRegionKinds

public export
Eq RegionKind where
  a == b = rgnKindCode a == rgnKindCode b

public export
rgnKindName : RegionKind -> String
rgnKindName RgnFnBody     = "fn"
rgnKindName RgnJoin       = "join"
rgnKindName RgnLoop       = "loop"
rgnKindName RgnSwitchArm  = "arm"
rgnKindName RgnLambda     = "lam"
rgnKindName RgnMemo       = "memo"
rgnKindName RgnArrayBody  = "arr"
rgnKindName RgnRangeBody  = "range"
rgnKindName RgnReduceBody = "reduce"
rgnKindName RgnUpdateBody = "upd"

-- Monotonic compilation pipeline phases with inductive ordering

public export
data Phase
  = PhPreDefunc
  | PhPostDefunc
  | PhPostArrays
  | PhPostMemory
  | PhPostTRMC
  | PhPostFrames

public export
phaseCode : Phase -> Bits8
phaseCode PhPreDefunc  = 0
phaseCode PhPostDefunc = 1
phaseCode PhPostArrays = 2
phaseCode PhPostMemory = 3
phaseCode PhPostTRMC   = 4
phaseCode PhPostFrames = 5

public export
Eq Phase where
  a == b = phaseCode a == phaseCode b

public export
data PhaseStep : Phase -> Phase -> Type where
  StepDefunc : PhaseStep PhPreDefunc  PhPostDefunc
  StepArrays : PhaseStep PhPostDefunc PhPostArrays
  StepMemory : PhaseStep PhPostArrays PhPostMemory
  StepTRMC   : PhaseStep PhPostMemory PhPostTRMC
  StepFrames : PhaseStep PhPostTRMC   PhPostFrames

public export
data PhaseLe : Phase -> Phase -> Type where
  PhRefl : PhaseLe p p
  PhStep : PhaseStep a b -> PhaseLe b c -> PhaseLe a c

public export
phaseLeTrans : PhaseLe a b -> PhaseLe b c -> PhaseLe a c
phaseLeTrans PhRefl        bc = bc
phaseLeTrans (PhStep s ab) bc = PhStep s (phaseLeTrans ab bc)

public export
decidePhaseLe : (a, b : Phase) -> Maybe (PhaseLe a b)
decidePhaseLe PhPreDefunc  PhPreDefunc  = Just PhRefl
decidePhaseLe PhPreDefunc  PhPostDefunc = Just (PhStep StepDefunc PhRefl)
decidePhaseLe PhPreDefunc  PhPostArrays = Just (PhStep StepDefunc (PhStep StepArrays PhRefl))
decidePhaseLe PhPreDefunc  PhPostMemory = Just (PhStep StepDefunc (PhStep StepArrays (PhStep StepMemory PhRefl)))
decidePhaseLe PhPreDefunc  PhPostTRMC   = Just (PhStep StepDefunc (PhStep StepArrays (PhStep StepMemory (PhStep StepTRMC PhRefl))))
decidePhaseLe PhPreDefunc  PhPostFrames = Just (PhStep StepDefunc (PhStep StepArrays (PhStep StepMemory (PhStep StepTRMC (PhStep StepFrames PhRefl)))))
decidePhaseLe PhPostDefunc PhPreDefunc  = Nothing
decidePhaseLe PhPostDefunc PhPostDefunc = Just PhRefl
decidePhaseLe PhPostDefunc PhPostArrays = Just (PhStep StepArrays PhRefl)
decidePhaseLe PhPostDefunc PhPostMemory = Just (PhStep StepArrays (PhStep StepMemory PhRefl))
decidePhaseLe PhPostDefunc PhPostTRMC   = Just (PhStep StepArrays (PhStep StepMemory (PhStep StepTRMC PhRefl)))
decidePhaseLe PhPostDefunc PhPostFrames = Just (PhStep StepArrays (PhStep StepMemory (PhStep StepTRMC (PhStep StepFrames PhRefl))))
decidePhaseLe PhPostArrays PhPreDefunc  = Nothing
decidePhaseLe PhPostArrays PhPostDefunc = Nothing
decidePhaseLe PhPostArrays PhPostArrays = Just PhRefl
decidePhaseLe PhPostArrays PhPostMemory = Just (PhStep StepMemory PhRefl)
decidePhaseLe PhPostArrays PhPostTRMC   = Just (PhStep StepMemory (PhStep StepTRMC PhRefl))
decidePhaseLe PhPostArrays PhPostFrames = Just (PhStep StepMemory (PhStep StepTRMC (PhStep StepFrames PhRefl)))
decidePhaseLe PhPostMemory PhPreDefunc  = Nothing
decidePhaseLe PhPostMemory PhPostDefunc = Nothing
decidePhaseLe PhPostMemory PhPostArrays = Nothing
decidePhaseLe PhPostMemory PhPostMemory = Just PhRefl
decidePhaseLe PhPostMemory PhPostTRMC   = Just (PhStep StepTRMC PhRefl)
decidePhaseLe PhPostMemory PhPostFrames = Just (PhStep StepTRMC (PhStep StepFrames PhRefl))
decidePhaseLe PhPostTRMC   PhPreDefunc  = Nothing
decidePhaseLe PhPostTRMC   PhPostDefunc = Nothing
decidePhaseLe PhPostTRMC   PhPostArrays = Nothing
decidePhaseLe PhPostTRMC   PhPostMemory = Nothing
decidePhaseLe PhPostTRMC   PhPostTRMC   = Just PhRefl
decidePhaseLe PhPostTRMC   PhPostFrames = Just (PhStep StepFrames PhRefl)
decidePhaseLe PhPostFrames PhPreDefunc  = Nothing
decidePhaseLe PhPostFrames PhPostDefunc = Nothing
decidePhaseLe PhPostFrames PhPostArrays = Nothing
decidePhaseLe PhPostFrames PhPostMemory = Nothing
decidePhaseLe PhPostFrames PhPostTRMC   = Nothing
decidePhaseLe PhPostFrames PhPostFrames = Just PhRefl

||| Non-empty phase window `[minPh, maxPh]` with ordering proved by construction.
public export
record PhaseWindow where
  constructor MkPhaseWindow
  minPh   : Phase
  maxPh   : Phase
  0 valid : PhaseLe minPh maxPh

public export
winAll : PhaseWindow
winAll = MkPhaseWindow PhPreDefunc PhPostFrames
  (PhStep StepDefunc (PhStep StepArrays (PhStep StepMemory (PhStep StepTRMC (PhStep StepFrames PhRefl)))))

public export
winPreDefunc : PhaseWindow
winPreDefunc = MkPhaseWindow PhPreDefunc PhPreDefunc PhRefl

public export
winPreMemory : PhaseWindow
winPreMemory = MkPhaseWindow PhPreDefunc PhPostArrays (PhStep StepDefunc (PhStep StepArrays PhRefl))

public export
winPostMemory : PhaseWindow
winPostMemory = MkPhaseWindow PhPostMemory PhPostFrames (PhStep StepTRMC (PhStep StepFrames PhRefl))

public export
winPostTRMC : PhaseWindow
winPostTRMC = MkPhaseWindow PhPostTRMC PhPostFrames (PhStep StepFrames PhRefl)

public export
winPostFrames : PhaseWindow
winPostFrames = MkPhaseWindow PhPostFrames PhPostFrames PhRefl

||| Earliest pipeline phase admitting each `AllocKind` (`AllocCaf` starts at `PhPostArrays`).
public export
allocMinPhase : AllocKind -> Phase
allocMinPhase AllocHeapUncounted = PhPreDefunc
allocMinPhase AllocHeapObject    = PhPreDefunc
allocMinPhase AllocBuffer        = PhPreDefunc
allocMinPhase AllocIORef         = PhPreDefunc
allocMinPhase AllocArena         = PhPreDefunc
allocMinPhase AllocLocal         = PhPreDefunc
allocMinPhase AllocShared        = PhPreDefunc
allocMinPhase AllocPeer          = PhPreDefunc
allocMinPhase AllocBuilder       = PhPreDefunc
allocMinPhase AllocCaf           = PhPostArrays

-- Unified zero-wildcard OpSpec: role, memory class, phase window, intrinsic effect upper bound

public export
data OpRole = RolePure | RoleStmt | RoleTerm

public export
opRoleCode : OpRole -> Bits8
opRoleCode RolePure = 0
opRoleCode RoleStmt = 1
opRoleCode RoleTerm = 2

public export
Eq OpRole where
  a == b = opRoleCode a == opRoleCode b

||| Closed memory-effect classification for every opcode.
||| Makes illegal combinations unrepresentable: every write invalidates cached
||| heap reads, every memory effect implies `memMayHaveEffect = True`, and
||| `RolePure` ops are constrained to `MemPure` in `OpSpec`.
public export
data MemEffectClass
  = MemPure
  | MemEffectOnly
  | MemAlloc
  | MemAllocBarrier
  | MemBarrier
  | MemReadMut
  | MemWrite
  | MemReadWrite
  | MemAllocWrite
  | MemFull

public export
memAllocates : MemEffectClass -> Bool
memAllocates MemPure         = False
memAllocates MemEffectOnly   = False
memAllocates MemAlloc        = True
memAllocates MemAllocBarrier = True
memAllocates MemBarrier      = False
memAllocates MemReadMut      = False
memAllocates MemWrite        = False
memAllocates MemReadWrite    = False
memAllocates MemAllocWrite   = True
memAllocates MemFull         = True

public export
memReadsMutable : MemEffectClass -> Bool
memReadsMutable MemPure         = False
memReadsMutable MemEffectOnly   = False
memReadsMutable MemAlloc        = False
memReadsMutable MemAllocBarrier = False
memReadsMutable MemBarrier      = False
memReadsMutable MemReadMut      = True
memReadsMutable MemWrite        = False
memReadsMutable MemReadWrite    = True
memReadsMutable MemAllocWrite   = False
memReadsMutable MemFull         = True

public export
memWritesMemory : MemEffectClass -> Bool
memWritesMemory MemPure         = False
memWritesMemory MemEffectOnly   = False
memWritesMemory MemAlloc        = False
memWritesMemory MemAllocBarrier = False
memWritesMemory MemBarrier      = False
memWritesMemory MemReadMut      = False
memWritesMemory MemWrite        = True
memWritesMemory MemReadWrite    = True
memWritesMemory MemAllocWrite   = True
memWritesMemory MemFull         = True

public export
memInvalidatesHeapReads : MemEffectClass -> Bool
memInvalidatesHeapReads MemPure         = False
memInvalidatesHeapReads MemEffectOnly   = False
memInvalidatesHeapReads MemAlloc        = False
memInvalidatesHeapReads MemAllocBarrier = True
memInvalidatesHeapReads MemBarrier      = True
memInvalidatesHeapReads MemReadMut      = False
memInvalidatesHeapReads MemWrite        = True
memInvalidatesHeapReads MemReadWrite    = True
memInvalidatesHeapReads MemAllocWrite   = True
memInvalidatesHeapReads MemFull         = True

public export
memMayHaveEffect : MemEffectClass -> Bool
memMayHaveEffect MemPure         = False
memMayHaveEffect MemEffectOnly   = True
memMayHaveEffect MemAlloc        = True
memMayHaveEffect MemAllocBarrier = True
memMayHaveEffect MemBarrier      = True
memMayHaveEffect MemReadMut      = True
memMayHaveEffect MemWrite        = True
memMayHaveEffect MemReadWrite    = True
memMayHaveEffect MemAllocWrite   = True
memMayHaveEffect MemFull         = True

public export
0 memWritesImpliesInvalidates : (m : MemEffectClass) -> memWritesMemory m = True -> memInvalidatesHeapReads m = True
memWritesImpliesInvalidates MemPure         p = absurd p
memWritesImpliesInvalidates MemEffectOnly   p = absurd p
memWritesImpliesInvalidates MemAlloc        p = absurd p
memWritesImpliesInvalidates MemAllocBarrier p = absurd p
memWritesImpliesInvalidates MemBarrier      p = absurd p
memWritesImpliesInvalidates MemReadMut      p = absurd p
memWritesImpliesInvalidates MemWrite        _ = Refl
memWritesImpliesInvalidates MemReadWrite    _ = Refl
memWritesImpliesInvalidates MemAllocWrite   _ = Refl
memWritesImpliesInvalidates MemFull         _ = Refl

||| Single authoritative specification record per opcode.
||| `roleConsistent` makes a side-effectful or memory-touching `RolePure` op unrepresentable.
||| `effConsistent` makes a non-eliminable effect with `memMayHaveEffect = False` unrepresentable.
public export
record OpSpec where
  constructor MkOpSpec
  role             : OpRole
  mem              : MemEffectClass
  window           : PhaseWindow
  intrinsicEff     : Effects
  0 roleConsistent : role = RolePure -> (mem = MemPure, intrinsicEff = UOp.Effects.pureEff)
  0 effConsistent  : canEliminate intrinsicEff = False -> memMayHaveEffect mem = True

0 effImpOk : (e : Effects) -> (mc : MemEffectClass) ->
             boolImplies (not (canEliminate e)) (memMayHaveEffect mc) = True ->
             canEliminate e = False -> memMayHaveEffect mc = True
effImpOk e mc p h with (canEliminate e)
  _ | False = p
  _ | True  = absurd h

public export
pureOpSpec : PhaseWindow -> OpSpec
pureOpSpec w = MkOpSpec RolePure MemPure w pureEff (\_ => (Refl, Refl)) (\case Refl impossible)

public export
stmtOpSpec : (m : MemEffectClass) -> PhaseWindow -> (eff : Effects) ->
             {auto 0 ok : boolImplies (not (canEliminate eff)) (memMayHaveEffect m) = True} -> OpSpec
stmtOpSpec m w eff = MkOpSpec RoleStmt m w eff (\case Refl impossible) (effImpOk eff m ok)

public export
termOpSpec : (m : MemEffectClass) -> PhaseWindow -> (eff : Effects) ->
             {auto 0 ok : boolImplies (not (canEliminate eff)) (memMayHaveEffect m) = True} -> OpSpec
termOpSpec m w eff = MkOpSpec RoleTerm m w eff (\case Refl impossible) (effImpOk eff m ok)

||| Exhaustive 38-row opcode specification table (zero wildcards).
public export
opSpec : Op -> OpSpec
-- Group 1: Values & Pure Scalar (4)
opSpec OpConst       = pureOpSpec winAll
opSpec OpAlu         = pureOpSpec winAll
opSpec OpCast        = pureOpSpec winAll
opSpec OpWhere       = pureOpSpec winAll
-- Group 2: Structured Regions, Control & Guards (7)
opSpec OpJump        = termOpSpec MemEffectOnly   winAll        pureEff
opSpec OpSwitch      = termOpSpec MemEffectOnly   winAll        pureEff
opSpec OpReturn      = termOpSpec MemEffectOnly   winAll        pureEff
opSpec OpCall        = stmtOpSpec MemFull         winAll        allEffects
opSpec OpTailCall    = termOpSpec MemFull         winAll        allEffects
opSpec OpGuard       = stmtOpSpec MemEffectOnly   winAll        effCrash
opSpec OpCrash       = termOpSpec MemEffectOnly   winAll        effCrash
-- Group 3: ADTs, Closures & Suspensions (7)
opSpec OpCon         = stmtOpSpec MemAlloc        winAll        pureEff
opSpec OpField       = stmtOpSpec MemPure         winAll        pureEff
opSpec OpTag         = stmtOpSpec MemPure         winAll        pureEff
opSpec OpLambda      = stmtOpSpec MemAlloc        winPreDefunc  pureEff
opSpec OpApply       = stmtOpSpec MemFull         winPreDefunc  allEffects
opSpec OpMemoDelay   = stmtOpSpec MemAlloc        winPreMemory  pureEff
opSpec OpMemoForce   = stmtOpSpec MemFull         winPreMemory  allEffects
-- Group 4: Pull-Arrays, Rangeify Kernels, Linear Mutable Memory & Hardware Primitives (12)
opSpec OpArrayBuild  = stmtOpSpec MemAllocBarrier winAll        effCrash
opSpec OpArrayIndex  = stmtOpSpec MemEffectOnly   winAll        effCrash
opSpec OpArrayView   = stmtOpSpec MemPure         winAll        pureEff
opSpec OpRange       = stmtOpSpec MemBarrier      winAll        pureEff
opSpec OpReduce      = stmtOpSpec MemBarrier      winAll        pureEff
opSpec OpSync     = stmtOpSpec MemBarrier      winAll        pureEff
opSpec OpAlloc       = stmtOpSpec MemAlloc        winAll        effCrash
opSpec OpLoad        = stmtOpSpec MemReadMut      winAll        pureEff
opSpec OpStore       = stmtOpSpec MemWrite        winAll        pureEff
opSpec OpExchange    = stmtOpSpec MemReadWrite    winAll        pureEff
opSpec OpArrayUpdate = stmtOpSpec MemReadWrite    winAll        pureEff
opSpec OpShuffle     = stmtOpSpec MemEffectOnly   winAll        pureEff
-- Group 5: Perceus RC, FBIP Reuse, TRMC Holes & LIFO Frames (7)
opSpec OpDup         = stmtOpSpec MemWrite        winPostMemory pureEff
opSpec OpDrop        = stmtOpSpec MemWrite        winPostMemory allEffects
opSpec OpIsUnique    = stmtOpSpec MemReadMut      winPostMemory pureEff
opSpec OpReset       = stmtOpSpec MemReadWrite    winPostMemory pureEff
opSpec OpReuse       = stmtOpSpec MemAllocWrite   winPostMemory pureEff
opSpec OpHole        = stmtOpSpec MemFull         winPostTRMC   pureEff
opSpec OpFrameOp     = stmtOpSpec MemReadWrite    winPostFrames pureEff
-- Group 6: Builtin or Rust call (1)
opSpec OpExtCall     = stmtOpSpec MemFull         winAll        allEffects

public export
opRole : Op -> OpRole
opRole o = (opSpec o).role

public export
opMinPhase : Op -> Phase
opMinPhase o = (opSpec o).window.minPh

public export
opMaxPhase : Op -> Phase
opMaxPhase o = (opSpec o).window.maxPh

public export
opAllocates : Op -> Bool
opAllocates o = memAllocates (opSpec o).mem

public export
opReadsMutable : Op -> Bool
opReadsMutable o = memReadsMutable (opSpec o).mem

public export
opWritesMemory : Op -> Bool
opWritesMemory o = memWritesMemory (opSpec o).mem

public export
opInvalidatesHeapReads : Op -> Bool
opInvalidatesHeapReads o = memInvalidatesHeapReads (opSpec o).mem

public export
opMayHaveEffect : Op -> Bool
opMayHaveEffect o = memMayHaveEffect (opSpec o).mem

public export
opEffectsUpper : Op -> Effects
opEffectsUpper o = (opSpec o).intrinsicEff

||| Exact op-level hash-cons eligibility: identical to `opRole o == RolePure`.
public export
opCanHashCons : Op -> Bool
opCanHashCons o = opRole o == RolePure

||| Witness that opcode `o` is legal in compilation phase `ph`.
public export
record AllowedInPhase (ph : Phase) (o : Op) where
  constructor MkAllowedInPhase
  0 geMin : PhaseLe (opSpec o).window.minPh ph
  0 leMax : PhaseLe ph (opSpec o).window.maxPh

public export
decideAllowedInPhase : (ph : Phase) -> (o : Op) -> Maybe (AllowedInPhase ph o)
decideAllowedInPhase ph o =
  case (decidePhaseLe (opSpec o).window.minPh ph, decidePhaseLe ph (opSpec o).window.maxPh) of
    (Just lo, Just hi) => Just (MkAllowedInPhase lo hi)
    (Nothing, _)       => Nothing
    (Just _,  Nothing) => Nothing

public export
allowedInPhase : Phase -> Op -> Bool
allowedInPhase ph o = isJust (decideAllowedInPhase ph o)

public export
0 opWritesImpliesInvalidates : (o : Op) -> opWritesMemory o = True -> opInvalidatesHeapReads o = True
opWritesImpliesInvalidates o = memWritesImpliesInvalidates (opSpec o).mem

public export
0 opPureIsInert : (o : Op) -> opRole o = RolePure ->
                  (opMayHaveEffect o = False, opAllocates o = False, opReadsMutable o = False,
                   opWritesMemory o = False, opInvalidatesHeapReads o = False, opEffectsUpper o = UOp.Effects.pureEff)
opPureIsInert o prf =
  let (memEq, effEq) = (opSpec o).roleConsistent prf
  in (rewrite memEq in Refl, rewrite memEq in Refl, rewrite memEq in Refl,
      rewrite memEq in Refl, rewrite memEq in Refl, effEq)
