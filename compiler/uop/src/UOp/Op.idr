-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Closed 38-op Scoped-Region UOp opcode algebra, single-source sub-enum codecs,
||| data-driven ALU/Cast/Guard typing rules, and zero-exception role/purity tables.
|||
||| Scalar families require a defined operand at admission before interning.
||| `OpHole` handles TRMC destinations. Only `OpReset` mints `TReuseTok`.
module UOp.Op

import Data.Bits
import Data.List
import Data.Maybe
import Decidable.Equality
import UOp.Bits
import UOp.Types

%default total

||| Closed 38-op opcode set (hard cap <= 45).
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
  | OpBarrier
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
opCode OpBarrier     = 28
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
opFromCode : Bits8 -> Maybe Op
opFromCode 0  = Just OpConst
opFromCode 2  = Just OpAlu
opFromCode 3  = Just OpCast
opFromCode 4  = Just OpWhere
opFromCode 7  = Just OpJump
opFromCode 8  = Just OpSwitch
opFromCode 9  = Just OpReturn
opFromCode 10 = Just OpCall
opFromCode 11 = Just OpTailCall
opFromCode 12 = Just OpGuard
opFromCode 13 = Just OpCrash
opFromCode 16 = Just OpCon
opFromCode 17 = Just OpField
opFromCode 18 = Just OpTag
opFromCode 19 = Just OpLambda
opFromCode 20 = Just OpApply
opFromCode 21 = Just OpMemoDelay
opFromCode 22 = Just OpMemoForce
opFromCode 23 = Just OpArrayBuild
opFromCode 24 = Just OpArrayIndex
opFromCode 25 = Just OpArrayView
opFromCode 26 = Just OpRange
opFromCode 27 = Just OpReduce
opFromCode 28 = Just OpBarrier
opFromCode 29 = Just OpAlloc
opFromCode 30 = Just OpLoad
opFromCode 31 = Just OpStore
opFromCode 32 = Just OpExchange
opFromCode 34 = Just OpArrayUpdate
opFromCode 35 = Just OpShuffle
opFromCode 37 = Just OpDup
opFromCode 38 = Just OpDrop
opFromCode 39 = Just OpIsUnique
opFromCode 40 = Just OpReset
opFromCode 41 = Just OpReuse
opFromCode 42 = Just OpHole
opFromCode 43 = Just OpFrameOp
opFromCode 44 = Just OpExtCall
opFromCode _  = Nothing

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
opName OpBarrier     = "barrier"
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

public export
parseOpName : String -> Maybe Op
parseOpName "const"        = Just OpConst
parseOpName "alu"          = Just OpAlu
parseOpName "cast"         = Just OpCast
parseOpName "where"        = Just OpWhere
parseOpName "jump"         = Just OpJump
parseOpName "switch"       = Just OpSwitch
parseOpName "return"       = Just OpReturn
parseOpName "call"         = Just OpCall
parseOpName "tail_call"    = Just OpTailCall
parseOpName "guard"        = Just OpGuard
parseOpName "crash"        = Just OpCrash
parseOpName "con"          = Just OpCon
parseOpName "field"        = Just OpField
parseOpName "tag"          = Just OpTag
parseOpName "lambda"       = Just OpLambda
parseOpName "apply"        = Just OpApply
parseOpName "memo_delay"   = Just OpMemoDelay
parseOpName "memo_force"   = Just OpMemoForce
parseOpName "array_build"  = Just OpArrayBuild
parseOpName "array_index"  = Just OpArrayIndex
parseOpName "array_view"   = Just OpArrayView
parseOpName "range"        = Just OpRange
parseOpName "reduce"       = Just OpReduce
parseOpName "barrier"      = Just OpBarrier
parseOpName "alloc"        = Just OpAlloc
parseOpName "load"         = Just OpLoad
parseOpName "store"        = Just OpStore
parseOpName "exchange"     = Just OpExchange
parseOpName "array_update" = Just OpArrayUpdate
parseOpName "shuffle"      = Just OpShuffle
parseOpName "dup"          = Just OpDup
parseOpName "drop"         = Just OpDrop
parseOpName "is_unique"    = Just OpIsUnique
parseOpName "reset"        = Just OpReset
parseOpName "reuse"        = Just OpReuse
parseOpName "hole"         = Just OpHole
parseOpName "frame_op"     = Just OpFrameOp
parseOpName "ext_call"     = Just OpExtCall
parseOpName _              = Nothing

public export
allOps : List Op
allOps =
  [ OpConst, OpAlu, OpCast, OpWhere
  , OpJump, OpSwitch, OpReturn, OpCall, OpTailCall
  , OpGuard, OpCrash
  , OpCon, OpField, OpTag, OpLambda, OpApply, OpMemoDelay, OpMemoForce
  , OpArrayBuild, OpArrayIndex, OpArrayView, OpRange, OpReduce, OpBarrier
  , OpAlloc, OpLoad, OpStore, OpExchange, OpArrayUpdate
  , OpShuffle
  , OpDup, OpDrop, OpIsUnique, OpReset, OpReuse, OpHole, OpFrameOp
  , OpExtCall
  ]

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
aluOpCode : AluOp -> Bits8
aluOpCode AluNeg       = 0
aluOpCode AluBitNot    = 1
aluOpCode AluNot       = 2
aluOpCode AluFNeg      = 3
aluOpCode AluSqrt      = 4
aluOpCode AluSin       = 5
aluOpCode AluCos       = 6
aluOpCode AluTan       = 7
aluOpCode AluASin      = 8
aluOpCode AluACos      = 9
aluOpCode AluATan      = 10
aluOpCode AluExp       = 11
aluOpCode AluLog       = 12
aluOpCode AluFloor     = 13
aluOpCode AluCeil      = 14
aluOpCode AluRecip     = 15
aluOpCode AluPopcnt    = 16
aluOpCode AluClz       = 17
aluOpCode AluCtz       = 18
aluOpCode AluBswap     = 19
aluOpCode AluExp2      = 20
aluOpCode AluLog2      = 21
aluOpCode AluRsqrt     = 22
aluOpCode AluSplat     = 23
aluOpCode AluAdd       = 24
aluOpCode AluSub       = 25
aluOpCode AluMul       = 26
aluOpCode AluUDiv      = 27
aluOpCode AluURem      = 28
aluOpCode AluEuclidDiv = 29
aluOpCode AluEuclidMod = 30
aluOpCode AluFAdd      = 31
aluOpCode AluFSub      = 32
aluOpCode AluFMul      = 33
aluOpCode AluFDiv      = 34
aluOpCode AluFPow      = 35
aluOpCode AluAnd       = 36
aluOpCode AluOr        = 37
aluOpCode AluXor       = 38
aluOpCode AluShlS      = 39
aluOpCode AluShlU      = 40
aluOpCode AluShrS      = 41
aluOpCode AluShrU      = 42
aluOpCode AluEq        = 43
aluOpCode AluNe        = 44
aluOpCode AluSLt       = 45
aluOpCode AluSLe       = 46
aluOpCode AluULt       = 47
aluOpCode AluULe       = 48
aluOpCode AluFEq       = 49
aluOpCode AluFNe       = 50
aluOpCode AluFLt       = 51
aluOpCode AluFLe       = 52
aluOpCode AluMin       = 53
aluOpCode AluMax       = 54
aluOpCode AluRotl      = 55
aluOpCode AluMulHi     = 56
aluOpCode AluLut4      = 57
aluOpCode AluExtract   = 58
aluOpCode AluZipLo     = 59
aluOpCode AluZipHi     = 60
aluOpCode AluFma       = 61
aluOpCode (AluLop3 _)  = 62
aluOpCode AluPrmt      = 63
aluOpCode AluInsert    = 64

public export
aluOpFromCode : Bits8 -> Maybe AluOp
aluOpFromCode 0  = Just AluNeg
aluOpFromCode 1  = Just AluBitNot
aluOpFromCode 2  = Just AluNot
aluOpFromCode 3  = Just AluFNeg
aluOpFromCode 4  = Just AluSqrt
aluOpFromCode 5  = Just AluSin
aluOpFromCode 6  = Just AluCos
aluOpFromCode 7  = Just AluTan
aluOpFromCode 8  = Just AluASin
aluOpFromCode 9  = Just AluACos
aluOpFromCode 10 = Just AluATan
aluOpFromCode 11 = Just AluExp
aluOpFromCode 12 = Just AluLog
aluOpFromCode 13 = Just AluFloor
aluOpFromCode 14 = Just AluCeil
aluOpFromCode 15 = Just AluRecip
aluOpFromCode 16 = Just AluPopcnt
aluOpFromCode 17 = Just AluClz
aluOpFromCode 18 = Just AluCtz
aluOpFromCode 19 = Just AluBswap
aluOpFromCode 20 = Just AluExp2
aluOpFromCode 21 = Just AluLog2
aluOpFromCode 22 = Just AluRsqrt
aluOpFromCode 23 = Just AluSplat
aluOpFromCode 24 = Just AluAdd
aluOpFromCode 25 = Just AluSub
aluOpFromCode 26 = Just AluMul
aluOpFromCode 27 = Just AluUDiv
aluOpFromCode 28 = Just AluURem
aluOpFromCode 29 = Just AluEuclidDiv
aluOpFromCode 30 = Just AluEuclidMod
aluOpFromCode 31 = Just AluFAdd
aluOpFromCode 32 = Just AluFSub
aluOpFromCode 33 = Just AluFMul
aluOpFromCode 34 = Just AluFDiv
aluOpFromCode 35 = Just AluFPow
aluOpFromCode 36 = Just AluAnd
aluOpFromCode 37 = Just AluOr
aluOpFromCode 38 = Just AluXor
aluOpFromCode 39 = Just AluShlS
aluOpFromCode 40 = Just AluShlU
aluOpFromCode 41 = Just AluShrS
aluOpFromCode 42 = Just AluShrU
aluOpFromCode 43 = Just AluEq
aluOpFromCode 44 = Just AluNe
aluOpFromCode 45 = Just AluSLt
aluOpFromCode 46 = Just AluSLe
aluOpFromCode 47 = Just AluULt
aluOpFromCode 48 = Just AluULe
aluOpFromCode 49 = Just AluFEq
aluOpFromCode 50 = Just AluFNe
aluOpFromCode 51 = Just AluFLt
aluOpFromCode 52 = Just AluFLe
aluOpFromCode 53 = Just AluMin
aluOpFromCode 54 = Just AluMax
aluOpFromCode 55 = Just AluRotl
aluOpFromCode 56 = Just AluMulHi
aluOpFromCode 57 = Just AluLut4
aluOpFromCode 58 = Just AluExtract
aluOpFromCode 59 = Just AluZipLo
aluOpFromCode 60 = Just AluZipHi
aluOpFromCode 61 = Just AluFma
aluOpFromCode 63 = Just AluPrmt
aluOpFromCode 64 = Just AluInsert
aluOpFromCode _  = Nothing

public export
encodeAluOp : AluOp -> List Bits8
encodeAluOp (AluLop3 imm) = [62, imm]
encodeAluOp a             = [aluOpCode a]

public export
decodeAluOp : List Bits8 -> Either String (AluOp, List Bits8)
decodeAluOp (62 :: imm :: rest) = Right (AluLop3 imm, rest)
decodeAluOp (62 :: [])          = Left "wire: truncated lop3 immediate"
decodeAluOp (b :: rest)         =
  case aluOpFromCode b of
    Just a  => Right (a, rest)
    Nothing => Left ("wire: invalid alu code " ++ show b)
decodeAluOp []                  = Left "wire: unexpected EOF reading alu"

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
aluRequiresNonZero AluUDiv      = True
aluRequiresNonZero AluURem      = True
aluRequiresNonZero AluEuclidDiv = True
aluRequiresNonZero AluEuclidMod = True
aluRequiresNonZero _            = False

public export
aluArity : AluOp -> Nat
aluArity AluNeg      = 1
aluArity AluBitNot   = 1
aluArity AluNot      = 1
aluArity AluFNeg     = 1
aluArity AluSqrt     = 1
aluArity AluSin      = 1
aluArity AluCos      = 1
aluArity AluTan      = 1
aluArity AluASin     = 1
aluArity AluACos     = 1
aluArity AluATan     = 1
aluArity AluExp      = 1
aluArity AluLog      = 1
aluArity AluFloor    = 1
aluArity AluCeil     = 1
aluArity AluRecip    = 1
aluArity AluPopcnt   = 1
aluArity AluClz      = 1
aluArity AluCtz      = 1
aluArity AluBswap    = 1
aluArity AluExp2     = 1
aluArity AluLog2     = 1
aluArity AluRsqrt    = 1
aluArity AluSplat    = 1
aluArity AluFma      = 3
aluArity (AluLop3 _) = 3
aluArity AluPrmt     = 3
aluArity AluInsert   = 3
aluArity _           = 2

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
isArithFloatTy : Ty -> Bool
isArithFloatTy TF16  = True
isArithFloatTy TBF16 = True
isArithFloatTy TF32  = True
isArithFloatTy TF64  = True
isArithFloatTy _     = False

public export
decideArithFloat : (t : Ty) -> Maybe (IsArithFloat t)
decideArithFloat TF16  = Just AFF16
decideArithFloat TBF16 = Just AFBF16
decideArithFloat TF32  = Just AFF32
decideArithFloat TF64  = Just AFF64
decideArithFloat _     = Nothing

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
isPrimScalarTy : Ty -> Bool
isPrimScalarTy (TInt _ _) = True
isPrimScalarTy TBool      = True
isPrimScalarTy t          = isArithFloatTy t

public export
decidePrimScalar : (t : Ty) -> Maybe (IsPrimScalar t)
decidePrimScalar (TInt _ _) = Just PSInt
decidePrimScalar TBool      = Just PSBool
decidePrimScalar t          = map PSFloat (decideArithFloat t)

||| Data-driven unary ALU typing relation (makes ill-typed scalar ops unrepresentable).
public export
data AluUnaryTyping : AluOp -> Ty -> Ty -> Type where
  AUTNeg    : AluUnaryTyping AluNeg    (TInt w s) (TInt w s)
  AUTBitNot : AluUnaryTyping AluBitNot (TInt w s) (TInt w s)
  AUTNot    : AluUnaryTyping AluNot    TBool      TBool
  AUTFNeg   : {auto flt : IsArithFloat t} -> AluUnaryTyping AluFNeg   t t
  AUTSqrt   : {auto flt : IsArithFloat t} -> AluUnaryTyping AluSqrt   t t
  AUTSin    : {auto flt : IsArithFloat t} -> AluUnaryTyping AluSin    t t
  AUTCos    : {auto flt : IsArithFloat t} -> AluUnaryTyping AluCos    t t
  AUTTan    : {auto flt : IsArithFloat t} -> AluUnaryTyping AluTan    t t
  AUTASin   : {auto flt : IsArithFloat t} -> AluUnaryTyping AluASin   t t
  AUTACos   : {auto flt : IsArithFloat t} -> AluUnaryTyping AluACos   t t
  AUTATan   : {auto flt : IsArithFloat t} -> AluUnaryTyping AluATan   t t
  AUTExp    : {auto flt : IsArithFloat t} -> AluUnaryTyping AluExp    t t
  AUTLog    : {auto flt : IsArithFloat t} -> AluUnaryTyping AluLog    t t
  AUTFloor  : {auto flt : IsArithFloat t} -> AluUnaryTyping AluFloor  t t
  AUTCeil   : {auto flt : IsArithFloat t} -> AluUnaryTyping AluCeil   t t
  AUTRecip  : {auto flt : IsArithFloat t} -> AluUnaryTyping AluRecip  t t
  AUTPopcnt : AluUnaryTyping AluPopcnt (TInt w s) (TInt w s)
  AUTClz    : AluUnaryTyping AluClz    (TInt w s) (TInt w s)
  AUTCtz    : AluUnaryTyping AluCtz    (TInt w s) (TInt w s)
  AUTBswap  : AluUnaryTyping AluBswap  (TInt w s) (TInt w s)
  AUTExp2   : {auto flt : IsArithFloat t} -> AluUnaryTyping AluExp2   t t
  AUTLog2   : {auto flt : IsArithFloat t} -> AluUnaryTyping AluLog2   t t
  AUTRsqrt  : {auto flt : IsArithFloat t} -> AluUnaryTyping AluRsqrt  t t
  AUTSplat  : {auto 0 pos : n > 0 = True} -> {auto sc : IsPrimScalar el} ->
              AluUnaryTyping AluSplat el (TVec n el)

||| Data-driven binary ALU typing relation (covers all total binary ops).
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
  ABTMinFloat : {auto flt : IsArithFloat t} -> AluBinTyping AluMin t t t
  ABTMax      : AluBinTyping AluMax     (TInt w s) (TInt w s) (TInt w s)
  ABTMaxFloat : {auto flt : IsArithFloat t} -> AluBinTyping AluMax t t t
  ABTRotl     : AluBinTyping AluRotl    (TInt w s) (TInt w s) (TInt w s)
  ABTMulHi    : AluBinTyping AluMulHi   (TInt w s) (TInt w s) (TInt w s)
  ABTFAdd     : {auto flt : IsArithFloat t} -> AluBinTyping AluFAdd t t t
  ABTFSub     : {auto flt : IsArithFloat t} -> AluBinTyping AluFSub t t t
  ABTFMul     : {auto flt : IsArithFloat t} -> AluBinTyping AluFMul t t t
  ABTFDiv     : {auto flt : IsArithFloat t} -> AluBinTyping AluFDiv t t t
  ABTFPow     : {auto flt : IsArithFloat t} -> AluBinTyping AluFPow t t t
  ABTEqInt    : AluBinTyping AluEq      (TInt w s) (TInt w s) TBool
  ABTEqBool   : AluBinTyping AluEq      TBool TBool TBool
  ABTEqChar   : AluBinTyping AluEq      TChar TChar TBool
  ABTNeInt    : AluBinTyping AluNe      (TInt w s) (TInt w s) TBool
  ABTNeBool   : AluBinTyping AluNe      TBool TBool TBool
  ABTNeChar   : AluBinTyping AluNe      TChar TChar TBool
  ABTSLt      : AluBinTyping AluSLt     (TInt w s) (TInt w s) TBool
  ABTSLe      : AluBinTyping AluSLe     (TInt w s) (TInt w s) TBool
  ABTULt      : AluBinTyping AluULt     (TInt w s) (TInt w s) TBool
  ABTULe      : AluBinTyping AluULe     (TInt w s) (TInt w s) TBool
  ABTFEq      : {auto flt : IsArithFloat t} -> AluBinTyping AluFEq t t TBool
  ABTFNe      : {auto flt : IsArithFloat t} -> AluBinTyping AluFNe t t TBool
  ABTFLt      : {auto flt : IsArithFloat t} -> AluBinTyping AluFLt t t TBool
  ABTFLe      : {auto flt : IsArithFloat t} -> AluBinTyping AluFLe t t TBool
  ABTLut4     : {auto 0 okIdx : widthBits wIdx <= widthBits wTbl = True} ->
                {auto 0 okDst : widthBits wDst <= widthBits wTbl = True} ->
                AluBinTyping AluLut4 (TInt wIdx sIdx) (TInt wTbl sTbl) (TInt wDst sDst)
  ABTExtract  : {auto sc : IsPrimScalar el} -> AluBinTyping AluExtract (TVec n el) (TInt w s) el
  ABTZipLo    : {auto sc : IsPrimScalar el} -> AluBinTyping AluZipLo   (TVec n el) (TVec n el) (TVec n el)
  ABTZipHi    : {auto sc : IsPrimScalar el} -> AluBinTyping AluZipHi   (TVec n el) (TVec n el) (TVec n el)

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
  ATTFma    : {auto flt : IsArithFloat t} -> AluTernaryTyping AluFma t t t t
  ATTLop3   : AluTernaryTyping (AluLop3 imm) (TInt w s) (TInt w s) (TInt w s) (TInt w s)
  ATTPrmt   : AluTernaryTyping AluPrmt (TInt W32 s) (TInt W32 s) (TInt W32 s) (TInt W32 s)
  ATTInsert : {auto sc : IsPrimScalar el} -> AluTernaryTyping AluInsert (TVec n el) el (TInt w s) (TVec n el)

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
typedArity (ATBin ABTNeInt) = Refl
typedArity (ATBin ABTNeBool) = Refl
typedArity (ATBin ABTNeChar) = Refl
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
decideUnaryFloat : (op : AluOp) -> ({t : Ty} -> {auto flt : IsArithFloat t} -> AluUnaryTyping op t t) ->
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
decideBinFloat : (op : AluOp) -> ({t : Ty} -> {auto flt : IsArithFloat t} -> AluBinTyping op t t t) ->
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
decideFloatCmp : (op : AluOp) -> ({t : Ty} -> {auto flt : IsArithFloat t} -> AluBinTyping op t t TBool) ->
                 (args : List Ty) -> (res : Ty) -> Maybe (AluTyping op args res)
decideFloatCmp _ ctor [t1, t2] TBool =
  case (decideArithFloat t1, decEqTy t1 t2) of
    (Just flt, Yes Refl) => Just (ATBin (ctor {flt}))
    _ => Nothing
decideFloatCmp _ _ _ _ = Nothing

public export
decideVecZip : (op : AluOp) -> ({n : Nat} -> {el : Ty} -> {auto sc : IsPrimScalar el} -> AluBinTyping op (TVec n el) (TVec n el) (TVec n el)) ->
               (args : List Ty) -> (res : Ty) -> Maybe (AluTyping op args res)
decideVecZip _ ctor [TVec n1 e1, TVec n2 e2] (TVec n3 e3) =
  case (decidePrimScalar e1, decEq n1 n2, decEq n1 n3) of
    (Just sc, Yes Refl, Yes Refl) =>
      case (decEqTy e1 e2, decEqTy e1 e3) of
        (Yes Refl, Yes Refl) => Just (ATBin (ctor {sc}))
        _ => Nothing
    _ => Nothing
decideVecZip _ _ _ _ = Nothing

||| Single-source decision procedure for `AluTyping`.
public export
decideAluTyping : (op : AluOp) -> (args : List Ty) -> (res : Ty) -> Maybe (AluTyping op args res)
decideAluTyping AluNeg        args r = decideUnaryInt   AluNeg    AUTNeg    args r
decideAluTyping AluBitNot     args r = decideUnaryInt   AluBitNot AUTBitNot args r
decideAluTyping AluPopcnt     args r = decideUnaryInt   AluPopcnt AUTPopcnt args r
decideAluTyping AluClz        args r = decideUnaryInt   AluClz    AUTClz    args r
decideAluTyping AluCtz        args r = decideUnaryInt   AluCtz    AUTCtz    args r
decideAluTyping AluBswap      args r = decideUnaryInt   AluBswap  AUTBswap  args r
decideAluTyping AluNot        [TBool] TBool = Just (ATUnary AUTNot)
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
decideAluTyping (AluLop3 _)   [TInt w1 s1, TInt w2 s2, TInt w3 s3] (TInt w4 s4) =
  case (decEqWidth w1 w2, decEqWidth w1 w3, decEqWidth w1 w4) of
    (Yes Refl, Yes Refl, Yes Refl) =>
      case (decEqSignedness s1 s2, decEqSignedness s1 s3, decEqSignedness s1 s4) of
        (Yes Refl, Yes Refl, Yes Refl) => Just (ATTernary ATTLop3)
        _ => Nothing
    _ => Nothing
decideAluTyping AluPrmt       [TInt W32 s1, TInt W32 s2, TInt W32 s3] (TInt W32 s4) =
  case (decEqSignedness s1 s2, decEqSignedness s1 s3, decEqSignedness s1 s4) of
    (Yes Refl, Yes Refl, Yes Refl) => Just (ATTernary ATTPrmt)
    _ => Nothing
decideAluTyping AluLut4       [TInt wIdx _, TInt wTbl _] (TInt wDst _) =
  case (decBoolTrue (widthBits wIdx <= widthBits wTbl), decBoolTrue (widthBits wDst <= widthBits wTbl)) of
    (Just okIdx, Just okDst) => Just (ATBin (ABTLut4 {okIdx} {okDst}))
    _ => Nothing
decideAluTyping AluExtract    [TVec _ el, TInt _ _] r =
  case (decidePrimScalar el, decEqTy el r) of
    (Just sc, Yes Refl) => Just (ATBin (ABTExtract {sc}))
    _                   => Nothing
decideAluTyping AluInsert     [TVec n el, el', TInt _ _] (TVec n' el'') =
  case (decidePrimScalar el, decEq n n') of
    (Just sc, Yes Refl) =>
      case (decEqTy el el', decEqTy el el'') of
        (Yes Refl, Yes Refl) => Just (ATTernary (ATTInsert {sc}))
        _ => Nothing
    _ => Nothing
decideAluTyping AluZipLo      args r = decideVecZip   AluZipLo ABTZipLo args r
decideAluTyping AluZipHi      args r = decideVecZip   AluZipHi ABTZipHi args r
decideAluTyping AluEq         [TInt w1 s1, TInt w2 s2] TBool = decideIntCmp AluEq ABTEqInt [TInt w1 s1, TInt w2 s2] TBool
decideAluTyping AluEq         [TBool, TBool]           TBool = Just (ATBin ABTEqBool)
decideAluTyping AluEq         [TChar, TChar]           TBool = Just (ATBin ABTEqChar)
decideAluTyping AluNe         [TInt w1 s1, TInt w2 s2] TBool = decideIntCmp AluNe ABTNeInt [TInt w1 s1, TInt w2 s2] TBool
decideAluTyping AluNe         [TBool, TBool]           TBool = Just (ATBin ABTNeBool)
decideAluTyping AluNe         [TChar, TChar]           TBool = Just (ATBin ABTNeChar)
decideAluTyping AluSLt        args r = decideIntCmp   AluSLt   ABTSLt   args r
decideAluTyping AluSLe        args r = decideIntCmp   AluSLe   ABTSLe   args r
decideAluTyping AluULt        args r = decideIntCmp   AluULt   ABTULt   args r
decideAluTyping AluULe        args r = decideIntCmp   AluULe   ABTULe   args r
decideAluTyping AluFEq        args r = decideFloatCmp AluFEq   ABTFEq   args r
decideAluTyping AluFNe        args r = decideFloatCmp AluFNe   ABTFNe   args r
decideAluTyping AluFLt        args r = decideFloatCmp AluFLt   ABTFLt   args r
decideAluTyping AluFLe        args r = decideFloatCmp AluFLe   ABTFLe   args r
decideAluTyping _ _ _ = Nothing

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
castNeedsFinite CastFPToSI = True
castNeedsFinite CastFPToUI = True
castNeedsFinite _ = False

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
castOpFromCode : Bits8 -> Maybe CastOp
castOpFromCode 0 = Just CastZExt
castOpFromCode 1 = Just CastSExt
castOpFromCode 2 = Just CastTrunc
castOpFromCode 3 = Just CastSIToFP
castOpFromCode 4 = Just CastUIToFP
castOpFromCode 5 = Just CastFPToSI
castOpFromCode 6 = Just CastFPToUI
castOpFromCode 7 = Just CastBitcast
castOpFromCode 8 = Just CastNumWiden
castOpFromCode 9 = Just CastNumNarrow
castOpFromCode _ = Nothing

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
||| By construction, NO `CastOp` can ever target `TReuseTok`, `THolePtr`, or any
||| heap-managed type (forging capabilities via cast is unrepresentable).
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
  CTSIToFP         : {auto flt : IsArithFloat b} ->
                     CastTyping CastSIToFP (TInt w Signed) b
  CTUIToFP         : {auto flt : IsArithFloat b} ->
                     CastTyping CastUIToFP (TInt w Unsigned) b
  CTFPToSI         : {auto flt : IsArithFloat a} ->
                     CastTyping CastFPToSI a (TInt w Signed)
  CTFPToUI         : {auto flt : IsArithFloat a} ->
                     CastTyping CastFPToUI a (TInt w Unsigned)
  CTBitcast        : CanBitcast a b -> CastTyping CastBitcast a b
  CTNumWiden       : CastTyping CastNumWiden (TInt w s) TBig
  CTNumWidenFloat  : {auto fltA : IsArithFloat a} -> {auto fltB : IsArithFloat b} ->
                     {auto 0 ok : floatRank a < floatRank b = True} ->
                     CastTyping CastNumWiden a b
  CTIntChar        : CastTyping CastNumNarrow (TInt w s) TChar
  CTNumNarrow      : CastTyping CastNumNarrow TBig (TInt w s)
  CTNumNarrowFloat : {auto fltA : IsArithFloat a} -> {auto fltB : IsArithFloat b} ->
                     {auto 0 ok : floatRank b < floatRank a = True} ->
                     CastTyping CastNumNarrow a b

public export
decideBitcast : (a, b : Ty) -> Maybe (CanBitcast a b)
decideBitcast (TInt w1 _) (TInt w2 _) =
  case decEqWidth w1 w2 of
    Yes Refl => Just BitcastIntSign
    No  _    => Nothing
decideBitcast (TInt W64 _) TF64 = Just BitcastI64F64
decideBitcast TF64 (TInt W64 _) = Just BitcastF64I64
decideBitcast (TInt W32 _) TF32 = Just BitcastI32F32
decideBitcast TF32 (TInt W32 _) = Just BitcastF32I32
decideBitcast (TInt W16 _) TF16 = Just BitcastI16F16
decideBitcast TF16 (TInt W16 _) = Just BitcastF16I16
decideBitcast (TInt W16 _) TBF16 = Just BitcastI16BF16
decideBitcast TBF16 (TInt W16 _) = Just BitcastBF16I16
decideBitcast (TInt W8 _) TF8E4M3 = Just BitcastI8F8E4M3
decideBitcast TF8E4M3 (TInt W8 _) = Just BitcastF8E4M3I8
decideBitcast (TInt W8 _) TF8E5M2 = Just BitcastI8F8E5M2
decideBitcast TF8E5M2 (TInt W8 _) = Just BitcastF8E5M2I8
decideBitcast (TInt W8 _) (TPacked4 _) = Just BitcastI8Packed4
decideBitcast (TPacked4 _) (TInt W8 _) = Just BitcastPacked4I8
decideBitcast TChar (TInt W32 Unsigned) = Just BitcastCharU32
decideBitcast _ _ = Nothing

public export
decideIntDst : (cop : CastOp) -> (a : Ty) -> (w2 : Width) -> (s2 : Signedness) -> Maybe (CastTyping cop a (TInt w2 s2))
decideIntDst CastZExt (TInt w1 _) w2 _ =
  case decBoolTrue (widthBits w1 < widthBits w2) of
    Just ok => Just (CTZExt {ok})
    Nothing => Nothing
decideIntDst CastSExt (TInt w1 _) w2 _ =
  case decBoolTrue (widthBits w1 < widthBits w2) of
    Just ok => Just (CTSExt {ok})
    Nothing => Nothing
decideIntDst CastTrunc (TInt w1 _) w2 _ =
  case decBoolTrue (widthBits w2 < widthBits w1) of
    Just ok => Just (CTTrunc {ok})
    Nothing => Nothing
decideIntDst CastFPToSI t _ Signed =
  case decideArithFloat t of
    Just flt => Just (CTFPToSI {flt})
    Nothing  => Nothing
decideIntDst CastFPToUI t _ Unsigned =
  case decideArithFloat t of
    Just flt => Just (CTFPToUI {flt})
    Nothing  => Nothing
decideIntDst CastBitcast a w2 s2 = map CTBitcast (decideBitcast a (TInt w2 s2))
decideIntDst CastNumNarrow TBig _ _ = Just CTNumNarrow
decideIntDst _ _ _ _ = Nothing

public export
decideArithFloatDst : {b : Ty} -> (fltB : IsArithFloat b) -> (cop : CastOp) -> (a : Ty) -> Maybe (CastTyping cop a b)
decideArithFloatDst fltB CastSIToFP (TInt _ Signed)   = Just (CTSIToFP {flt = fltB})
decideArithFloatDst fltB CastUIToFP (TInt _ Unsigned) = Just (CTUIToFP {flt = fltB})
decideArithFloatDst fltB CastNumWiden a =
  case decideArithFloat a of
    Just fltA =>
      case decBoolTrue (floatRank a < floatRank b) of
        Just ok => Just (CTNumWidenFloat {fltA} {fltB} {ok})
        Nothing => Nothing
    Nothing => Nothing
decideArithFloatDst fltB CastNumNarrow a =
  case decideArithFloat a of
    Just fltA =>
      case decBoolTrue (floatRank b < floatRank a) of
        Just ok => Just (CTNumNarrowFloat {fltA} {fltB} {ok})
        Nothing => Nothing
    Nothing => Nothing
decideArithFloatDst _ CastBitcast a = map CTBitcast (decideBitcast a b)
decideArithFloatDst _ _ _ = Nothing

public export
decideBitcastOnly : (cop : CastOp) -> (a, b : Ty) -> Maybe (CastTyping cop a b)
decideBitcastOnly CastBitcast a b = map CTBitcast (decideBitcast a b)
decideBitcastOnly _           _ _ = Nothing

public export
decideBigDst : (cop : CastOp) -> (a : Ty) -> Maybe (CastTyping cop a TBig)
decideBigDst CastNumWiden (TInt _ _) = Just CTNumWiden
decideBigDst _            _          = Nothing

public export
decideCharDst : (cop : CastOp) -> (a : Ty) -> Maybe (CastTyping cop a TChar)
decideCharDst CastNumNarrow (TInt _ _) = Just CTIntChar
decideCharDst _ _ = Nothing

||| Single-source decision procedure for `CastTyping`.
||| Dispatches on the destination type first so capability types (`TReuseTok`,
||| `THolePtr _`) reject every cast in one definitional step (`Refl`).
public export
decideCastTyping : (cop : CastOp) -> (a, b : Ty) -> Maybe (CastTyping cop a b)
decideCastTyping cop a (TInt w2 s2) = decideIntDst cop a w2 s2
decideCastTyping cop a TF64         = decideArithFloatDst AFF64  cop a
decideCastTyping cop a TF32         = decideArithFloatDst AFF32  cop a
decideCastTyping cop a TF16         = decideArithFloatDst AFF16  cop a
decideCastTyping cop a TBF16        = decideArithFloatDst AFBF16 cop a
decideCastTyping cop a TF8E4M3      = decideBitcastOnly cop a TF8E4M3
decideCastTyping cop a TF8E5M2      = decideBitcastOnly cop a TF8E5M2
decideCastTyping cop a (TPacked4 k) = decideBitcastOnly cop a (TPacked4 k)
decideCastTyping cop a TChar        = decideCharDst cop a
decideCastTyping cop a TBig         = decideBigDst cop a
decideCastTyping _   _ _            = Nothing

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
  | GuardHoldsString
  | GuardDistinctBuf

public export
guardKindCode : GuardKind -> Bits8
guardKindCode GuardNonZero     = 0
guardKindCode GuardInBounds    = 1
guardKindCode GuardInRange     = 2
guardKindCode GuardNonEmpty    = 3
guardKindCode GuardFinite      = 4
guardKindCode GuardFitsByte    = 5
guardKindCode GuardHoldsString = 6
guardKindCode GuardDistinctBuf = 7

public export
guardKindFromCode : Bits8 -> Maybe GuardKind
guardKindFromCode 0 = Just GuardNonZero
guardKindFromCode 1 = Just GuardInBounds
guardKindFromCode 2 = Just GuardInRange
guardKindFromCode 3 = Just GuardNonEmpty
guardKindFromCode 4 = Just GuardFinite
guardKindFromCode 5 = Just GuardFitsByte
guardKindFromCode 6 = Just GuardHoldsString
guardKindFromCode 7 = Just GuardDistinctBuf
guardKindFromCode _ = Nothing

public export
Eq GuardKind where
  a == b = guardKindCode a == guardKindCode b

public export
guardKindName : GuardKind -> String
guardKindName GuardNonZero     = "nonzero"
guardKindName GuardInBounds    = "in_bounds"
guardKindName GuardInRange     = "in_range"
guardKindName GuardNonEmpty    = "nonempty"
guardKindName GuardFinite      = "finite"
guardKindName GuardFitsByte    = "fits_byte"
guardKindName GuardHoldsString = "holds_str"
guardKindName GuardDistinctBuf = "distinct_buf"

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
  | FiniteDouble
  | FitsByte
  | HoldsString a a
  | DistinctFrom a

public export
guardArity : GuardKind -> Nat
guardArity GuardInBounds = 2
guardArity GuardInRange = 3
guardArity GuardHoldsString = 3
guardArity GuardDistinctBuf = 2
guardArity _ = 1

public export
record GuardView (a : Type) (0 kind : GuardKind) (0 xs : List a) where
  constructor Guarded
  subject : a
  condition : GuardCondition a
  0 exact : guardArity kind = length xs

public export
guardCondition : (k : GuardKind) -> (xs : List a) -> Maybe (GuardView a k xs)
guardCondition GuardNonZero     [x]             = Just (Guarded x NonZeroInt Refl)
guardCondition GuardInBounds    [i, len]        = Just (Guarded i (SignedIndexBelow len) Refl)
guardCondition GuardInRange     [off, cnt, sz]  = Just (Guarded off (SignedSliceWithin cnt sz) Refl)
guardCondition GuardNonEmpty    [s]             = Just (Guarded s NonEmptyString Refl)
guardCondition GuardFinite      [x]             = Just (Guarded x FiniteDouble Refl)
guardCondition GuardFitsByte    [x]             = Just (Guarded x FitsByte Refl)
guardCondition GuardHoldsString [buf, off, len] = Just (Guarded buf (HoldsString off len) Refl)
guardCondition GuardDistinctBuf [x, y]          = Just (Guarded x (DistinctFrom y) Refl)
guardCondition _ _ = Nothing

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

-- Direct crashes have exactly zero or one operand. A failed guard can
-- report its first input, but never its other bounds or backing values.
public export
data CrashPayload a = BareCrash CrashCause | UserMessage a | ExitStatus a

public export
guardFailure : CrashCause -> a -> CrashPayload a
guardFailure CrashUserMessage v = UserMessage v
guardFailure CrashExitStatusOutOfRange v = ExitStatus v
guardFailure cause _ = BareCrash cause

public export
crashPayload : CrashCause -> List a -> Maybe (CrashPayload a)
crashPayload cause [] = Just (BareCrash cause)
crashPayload cause [v] = case guardFailure cause v of
  BareCrash _ => Nothing
  payload => Just payload
crashPayload _ _ = Nothing

public export
payloadOk : CrashPayload Ty -> Bool
payloadOk (BareCrash _) = True
payloadOk (UserMessage ty) = ty == TStr
payloadOk (ExitStatus ty) = ty == TInt W64 Signed

public export
crashTypesOk : CrashCause -> List Ty -> Bool
crashTypesOk cause ts = maybe False payloadOk (crashPayload cause ts)

public export
guardTyping : (k : GuardKind) -> CrashCause -> (ts : List Ty) -> Ty -> Maybe (GuardView Ty k ts)
guardTyping k cause ts result = do
  guard (payloadOk (guardFailure cause result))
  view <- guardCondition k ts
  guard $ case (view.subject, view.condition, result) of
    (TInt w s, NonZeroInt, TInt w' s') => w == w' && s == s'
    (TInt W64 Signed, SignedIndexBelow (TInt W64 Signed), TInt W64 Signed) => True
    (TInt W64 Signed, SignedSliceWithin (TInt W64 Signed) (TInt W64 Signed), TInt W64 Signed) => True
    (TStr, NonEmptyString, TStr) => True
    (TF64, FiniteDouble, TF64) => True
    (TInt W64 Signed, FitsByte, TInt W64 Signed) => True
    (TBuffer, HoldsString (TInt W64 Signed) (TInt W64 Signed), TBuffer) => True
    (TBuffer, DistinctFrom TBuffer, TBuffer) => True
    _ => False
  Just view

public export
guardTypesOk : GuardKind -> CrashCause -> List Ty -> Ty -> Bool
guardTypesOk g cause ts t = isJust (guardTyping g cause ts t)

public export
0 guardWidth : (view : Maybe (GuardView a k xs)) -> isJust view = True -> guardArity k = length xs
guardWidth (Just view) _ = view.exact
guardWidth Nothing Refl impossible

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
crashCauseFromCode : Bits8 -> Maybe CrashCause
crashCauseFromCode 0  = Just CrashDivisionByZero
crashCauseFromCode 1  = Just CrashIndexOutOfBounds
crashCauseFromCode 2  = Just CrashStringIndexOutOfRange
crashCauseFromCode 3  = Just CrashHeadOfEmptyString
crashCauseFromCode 4  = Just CrashTailOfEmptyString
crashCauseFromCode 5  = Just CrashByteRangeOutsideBuffer
crashCauseFromCode 6  = Just CrashNonFiniteCast
crashCauseFromCode 7  = Just CrashNotAString
crashCauseFromCode 8  = Just CrashNoClauseMatched
crashCauseFromCode 9  = Just CrashSuspensionForcedItself
crashCauseFromCode 10 = Just CrashExitStatusOutOfRange
crashCauseFromCode 11 = Just CrashPremiseFalse
crashCauseFromCode 12 = Just CrashUserMessage
crashCauseFromCode _  = Nothing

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
axisKindFromCode : Bits8 -> Maybe AxisKind
axisKindFromCode 0 = Just AxisLoop
axisKindFromCode 1 = Just AxisUnroll
axisKindFromCode 2 = Just AxisUpcast
axisKindFromCode 3 = Just AxisThread
axisKindFromCode 4 = Just AxisGlobal
axisKindFromCode 5 = Just AxisLocal
axisKindFromCode 6 = Just AxisWarp
axisKindFromCode 7 = Just AxisTensor
axisKindFromCode _ = Nothing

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
  ReduceInt : ReduceTyping ac (TInt w s)
  ReduceFAdd : {auto 0 flt : IsArithFloat t} -> ReduceTyping AcAdd t
  ReduceFMul : {auto 0 flt : IsArithFloat t} -> ReduceTyping AcMul t
  ReduceFMin : {auto 0 flt : IsArithFloat t} -> ReduceTyping AcMin t
  ReduceFMax : {auto 0 flt : IsArithFloat t} -> ReduceTyping AcMax t
  ReduceAnd : ReduceTyping AcAnd TBool
  ReduceOr  : ReduceTyping AcOr TBool
  ReduceXor : ReduceTyping AcXor TBool

public export
decideReduceTyping : (ac : AcOp) -> (t : Ty) -> Maybe (ReduceTyping ac t)
decideReduceTyping _ (TInt _ _) = Just ReduceInt
decideReduceTyping AcAdd t = map (\flt => ReduceFAdd {flt}) (decideArithFloat t)
decideReduceTyping AcMul t = map (\flt => ReduceFMul {flt}) (decideArithFloat t)
decideReduceTyping AcMin t = map (\flt => ReduceFMin {flt}) (decideArithFloat t)
decideReduceTyping AcMax t = map (\flt => ReduceFMax {flt}) (decideArithFloat t)
decideReduceTyping AcAnd TBool = Just ReduceAnd
decideReduceTyping AcOr  TBool = Just ReduceOr
decideReduceTyping AcXor TBool = Just ReduceXor
decideReduceTyping _ _ = Nothing

||| Only a fresh allocation can contain destinations. A zero mask has
||| exactly one dynamic representation, so a closed cell needs no mask.
public export
data Formation : Type where
  FreshCell : Formation
  StaticCell : Formation
  OpenFields : (bits : Bits64) -> (0 nonempty : (bits == 0) = False) -> Formation

public export
formation : Bits64 -> Formation
formation bits with (bits == 0) proof isEmpty
  _ | True = FreshCell
  _ | False = OpenFields bits isEmpty

public export
holeMask : Formation -> Bits64
holeMask (OpenFields bits _) = bits
holeMask _ = 0

public export
Eq Formation where
  FreshCell == FreshCell = True
  StaticCell == StaticCell = True
  OpenFields a _ == OpenFields b _ = a == b
  _ == _ = False

||| A nullable reset can allocate instead. Once a token is known to be
||| present, only the same constructor can preserve any stored fields.
public export
data ReusePlan = TryReuse Bits64 | RetagCell | SameCtor Bits64

public export
reuseMask : ReusePlan -> Bits64
reuseMask (TryReuse bits) = bits
reuseMask RetagCell = 0
reuseMask (SameCtor bits) = bits

public export
needsToken : ReusePlan -> Bool
needsToken (TryReuse _) = False
needsToken _ = True

public export
keepsTag : ReusePlan -> Bool
keepsTag (SameCtor _) = True
keepsTag _ = False

public export
Eq ReusePlan where
  TryReuse a == TryReuse b = a == b
  RetagCell == RetagCell = True
  SameCtor a == SameCtor b = a == b
  _ == _ = False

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
foldArithmetic (Ordered c) = c
foldArithmetic (NonEmptyTree c) = c
foldArithmetic (PaddedTree c _) = c

export
mayContract : FoldPermission -> Bool
mayContract p = (foldArithmetic p).allowFma

export
mayReassociate : FoldPermission -> Bool
mayReassociate (Ordered _) = False
mayReassociate _ = True

export
mergeIdentity : FoldPermission -> Maybe FoldIdentity
mergeIdentity (PaddedTree _ i) = Just i
mergeIdentity _ = Nothing

integerIdentity : AcOp -> FoldIdentity
integerIdentity AcAdd = AddZero
integerIdentity AcMul = MulOne
integerIdentity AcMin = DomainMax
integerIdentity AcMax = DomainMin
integerIdentity AcAnd = AllBits
integerIdentity AcOr  = NoBits
integerIdentity AcXor = NoBits

export
foldPermission : ScalarStep -> FpContract -> FoldPermission
foldPermission (MkScalarStep ac (TInt _ _) _) c = PaddedTree c (integerIdentity ac)
foldPermission (MkScalarStep ac TBool _) c = PaddedTree c (integerIdentity ac)
foldPermission (MkScalarStep ac _ _) c =
  if c.allowReassoc then case ac of
    AcAdd => PaddedTree c NegativeZero
    AcMul => PaddedTree c MulOne
    _ => NonEmptyTree c
  else Ordered c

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
acOpFromCode : Bits8 -> Maybe AcOp
acOpFromCode 0 = Just AcAdd
acOpFromCode 1 = Just AcMul
acOpFromCode 2 = Just AcMin
acOpFromCode 3 = Just AcMax
acOpFromCode 4 = Just AcAnd
acOpFromCode 5 = Just AcOr
acOpFromCode 6 = Just AcXor
acOpFromCode _ = Nothing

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
allocKindFromCode : Bits8 -> Maybe AllocKind
allocKindFromCode 0 = Just AllocHeapUncounted
allocKindFromCode 1 = Just AllocHeapObject
allocKindFromCode 2 = Just AllocBuffer
allocKindFromCode 3 = Just AllocIORef
allocKindFromCode 5 = Just AllocArena
allocKindFromCode 6 = Just AllocLocal
allocKindFromCode 7 = Just AllocShared
allocKindFromCode 8 = Just AllocPeer
allocKindFromCode 9 = Just AllocBuilder
allocKindFromCode 10 = Just AllocCaf
allocKindFromCode _ = Nothing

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
public export
slotElementOk : SlotTransfer -> Ty -> Bool
slotElementOk _ TReuseTok = False
slotElementOk _ (THolePtr _) = False
slotElementOk _ (TIORef t) = slotElementOk RetainSlot t
slotElementOk _ (TArray _ t) = slotElementOk MoveSlot t
slotElementOk _ (TLArray _ t) = slotElementOk MoveSlot t
slotElementOk _ (TIOArray t) = slotElementOk MoveSlot t
slotElementOk _ (TVec lanes t) = lanes > 0 && isPrimScalarTy t
slotElementOk mode (TProd ts) = fields ts
  where
    fields : List Ty -> Bool
    fields [] = True
    fields (t :: rest) = slotElementOk mode t && fields rest
slotElementOk MoveSlot _ = True
slotElementOk RetainSlot t = not (isStrictlyLinearTy t)

-- A count alone can create only zero-initialized plain data. Handles,
-- managed owners and transient capabilities require a real producer.
public export
zeroSlotTy : Ty -> Bool
zeroSlotTy TUnit = True
zeroSlotTy TChar = True
zeroSlotTy TF8E4M3 = True
zeroSlotTy TF8E5M2 = True
zeroSlotTy (TPacked4 _) = True
zeroSlotTy t@(TVec _ _) = slotElementOk MoveSlot t
zeroSlotTy t = isPrimScalarTy t

-- All other arrays publish only after one value per coordinate has
-- moved into place. Mutable indexing has a single signed coordinate.
public export
arrayBuildOutput : Ty -> Maybe (Nat, Ty)
arrayBuildOutput (TArray rank t) = guard (slotElementOk MoveSlot t) $> (rank, t)
arrayBuildOutput (TIOArray t) = guard (slotElementOk MoveSlot t) $> (1, t)
arrayBuildOutput (TLArray 1 t) = guard (slotElementOk MoveSlot t) $> (1, t)
arrayBuildOutput _ = Nothing

-- Derive the exact telescope from the result. The typed constructor can
-- use it directly, without reducing the runtime equality decision on Ty.
public export
allocArity : AllocKind -> Nat
allocArity kind = if kind == AllocBuilder then 0 else 1

public export
allocationOperand : AllocKind -> Ty -> Maybe Ty
allocationOperand AllocBuilder _ = Nothing
allocationOperand AllocIORef (TIORef t) = guard (slotElementOk RetainSlot t) $> t
allocationOperand AllocCaf (TIORef t@(TSum _)) = Just t
allocationOperand AllocBuffer TBuffer = Just (TInt W64 Signed)
allocationOperand AllocIORef _ = Nothing
allocationOperand AllocCaf _ = Nothing
allocationOperand AllocBuffer _ = Nothing
allocationOperand _ (TLArray _ t) = guard (zeroSlotTy t) $> TInt W64 Signed
allocationOperand _ _ = Nothing

public export
allocationInputs : AllocKind -> Ty -> Maybe (List Ty)
allocationInputs kind ty = if kind == AllocBuilder then guard (ty == TBuilder) $> []
                           else map (\t => [t]) (allocationOperand kind ty)

public export
0 allocationWidth : (kind : AllocKind) -> (ty : Ty) -> allocationInputs kind ty = Just ts ->
                    allocArity kind = length ts
allocationWidth kind ty ok with (kind == AllocBuilder)
  _ | True with (ty == TBuilder)
    _ | True = case ok of Refl => Refl
    _ | False = case ok of Refl impossible
  _ | False with (allocationOperand kind ty)
    _ | Just _ = case ok of Refl => Refl
    _ | Nothing = case ok of Refl impossible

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
shuffleModeFromCode : Bits8 -> Maybe ShuffleMode
shuffleModeFromCode 0 = Just ShflXor
shuffleModeFromCode 1 = Just ShflDown
shuffleModeFromCode 2 = Just ShflUp
shuffleModeFromCode 3 = Just ShflIdx
shuffleModeFromCode 4 = Just ShflBroadcast
shuffleModeFromCode _ = Nothing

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
cacheHintFromCode : Bits8 -> Maybe CacheHint
cacheHintFromCode 0 = Just CacheDefault
cacheHintFromCode 1 = Just CacheStreaming
cacheHintFromCode 2 = Just CachePersist
cacheHintFromCode _ = Nothing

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
memScopeFromCode : Bits8 -> Maybe MemScope
memScopeFromCode 0 = Just ScopeThread
memScopeFromCode 1 = Just ScopeWarp
memScopeFromCode 2 = Just ScopeCta
memScopeFromCode 3 = Just ScopeDevice
memScopeFromCode 4 = Just ScopeSystem
memScopeFromCode _ = Nothing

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
hasStoredExtent TBuffer = True
hasStoredExtent (TIOArray _) = True
hasStoredExtent _ = False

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
    ReadCell => guard (hasStoredExtent t && result == TInt W64 Signed) $> Access (ExtentOf buf) result ReadCell
    _ => Nothing
  (TBuffer, buf) :: (TInt W64 Signed, i) :: rest => case (op, rest) of
    (ReadCell, []) => guard (isPrimScalarTy result) $> Access (ByteOffset buf i) result ReadCell
    (WriteCell (), [(t, v)]) => guard (result == TUnit && isPrimScalarTy t) $> Access (ByteOffset buf i) t (WriteCell v)
    _ => Nothing
  _ => Nothing
  where
    typed : BufferAddress a -> Ty -> List (Ty, a) -> Maybe (BufferAccess a)
    typed loc t rest = case (op, rest) of
      (ReadCell, []) => guard (result == t && slotElementOk RetainSlot t) $> Access loc t ReadCell
      (WriteCell (), [(u, v)]) => guard (result == TUnit && u == t && slotElementOk RetainSlot t) $> Access loc t (WriteCell v)
      (ExchangeCell sc ch (), [(u, v)]) => guard (result == t && u == t && slotElementOk MoveSlot t) $> Access loc t (ExchangeCell sc ch v)
      _ => Nothing

public export
0 slotSignature : BufferAction () -> Ty -> List Ty -> Bool
slotSignature op result args = maybe False (const True) (decodeSlotAccess op result (map (, ()) args))

-- A closed suspension may still allocate a fresh memo on each execution.
public export
memoCapturesOk : Bool -> List Ty -> Bool
memoCapturesOk True ts = null ts
memoCapturesOk False _ = True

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
dropKindFromCode : Bits8 -> Maybe DropKind
dropKindFromCode 0 = Just DropFull
dropKindFromCode 1 = Just DropUniqueDeep
dropKindFromCode 2 = Just DropUnshare
dropKindFromCode 3 = Just DropToken
dropKindFromCode 4 = Just DropMaybeToken
dropKindFromCode _ = Nothing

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

public export
dropInputError : DropKind -> List Ty -> Maybe String
dropInputError DropToken [TReuseTok] = Nothing
dropInputError DropMaybeToken [TReuseTok] = Nothing
dropInputError DropToken _ = Just "drop.token expects reuse_tok"
dropInputError DropMaybeToken _ = Just "drop.maybe_token expects reuse_tok"
dropInputError _ [_] = Nothing
dropInputError _ _ = Just "drop expects 1 arg"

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
  HoleRoot      == HoleRoot      = True
  HoleField i   == HoleField j   = i == j
  HoleFill      == HoleFill      = True
  HoleTake      == HoleTake      = True
  _             == _             = False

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
frameKindFromCode : Bits8 -> Maybe FrameKind
frameKindFromCode 0 = Just FramePush
frameKindFromCode 1 = Just FrameTop
frameKindFromCode 2 = Just FramePop
frameKindFromCode 3 = Just FrameFieldLoad
frameKindFromCode 4 = Just FrameFieldStore
frameKindFromCode _ = Nothing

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
frameArity FrameFieldLoad = 1
frameArity FrameFieldStore = 2
frameArity _ = 0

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
frameAccess _ FrameTop 0 (TInt W64 Signed) [] = Just FrameCursor
frameAccess _ FramePop n TUnit [] = Just (FrameLeave n)
frameAccess addr FrameFieldLoad off _ [b] = map (\p => FrameRead p off) (addr b)
frameAccess addr FrameFieldStore off TUnit [b, v] = map (\p => FrameWrite p off v) (addr b)
frameAccess _ _ _ _ _ = Nothing

public export
frameAddress : Ty -> Maybe ()
frameAddress (TInt W64 Signed) = Just ()
frameAddress _ = Nothing

public export
frameSignature : FrameKind -> Nat -> Ty -> List Ty -> Bool
frameSignature kind off result operands = isJust (frameAccess frameAddress kind off result operands)

public export
0 frameArityOf : (access : Maybe (FrameAccess p a kind xs)) -> isJust access = True ->
                 frameArity kind = length xs
frameArityOf (Just (FrameEnter _)) _ = Refl
frameArityOf (Just FrameCursor) _ = Refl
frameArityOf (Just (FrameLeave _)) _ = Refl
frameArityOf (Just (FrameRead _ _)) _ = Refl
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
rgnKindFromCode : Bits8 -> Maybe RegionKind
rgnKindFromCode 0  = Just RgnFnBody
rgnKindFromCode 1  = Just RgnJoin
rgnKindFromCode 2  = Just RgnLoop
rgnKindFromCode 3  = Just RgnSwitchArm
rgnKindFromCode 4  = Just RgnLambda
rgnKindFromCode 5  = Just RgnMemo
rgnKindFromCode 6  = Just RgnArrayBody
rgnKindFromCode 7  = Just RgnRangeBody
rgnKindFromCode 8  = Just RgnReduceBody
rgnKindFromCode 9  = Just RgnUpdateBody
rgnKindFromCode _  = Nothing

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

-- Monotonic compilation pipeline phases

public export
data Phase
  = PhPreDefunc
  | PhPostDefunc
  | PhPostArrays
  | PhPostMemory
  | PhPostTRMC
  | PhPostFrames

public export
phaseOrd : Phase -> Nat
phaseOrd PhPreDefunc  = 0
phaseOrd PhPostDefunc = 1
phaseOrd PhPostArrays = 2
phaseOrd PhPostMemory = 3
phaseOrd PhPostTRMC   = 4
phaseOrd PhPostFrames = 5

public export
Eq Phase where
  a == b = phaseOrd a == phaseOrd b

public export
opMinPhase : Op -> Phase
opMinPhase OpDup      = PhPostMemory
opMinPhase OpDrop     = PhPostMemory
opMinPhase OpIsUnique = PhPostMemory
opMinPhase OpReset    = PhPostMemory
opMinPhase OpReuse    = PhPostMemory
opMinPhase OpHole     = PhPostTRMC
opMinPhase OpFrameOp  = PhPostFrames
opMinPhase _          = PhPreDefunc

public export
opMaxPhase : Op -> Phase
opMaxPhase OpLambda     = PhPreDefunc
opMaxPhase OpApply      = PhPreDefunc
opMaxPhase OpMemoDelay  = PhPostArrays
opMaxPhase OpMemoForce  = PhPostArrays
opMaxPhase _            = PhPostFrames

public export
allowedInPhase : Phase -> Op -> Bool
allowedInPhase ph o =
  phaseOrd (opMinPhase o) <= phaseOrd ph && phaseOrd ph <= phaseOrd (opMaxPhase o)

-- Zero-exception structural roles & side-effect classification

public export
data OpRole = RolePure | RoleStmt | RoleTerm

public export
Eq OpRole where
  RolePure  == RolePure  = True
  RoleStmt  == RoleStmt  = True
  RoleTerm  == RoleTerm  = True
  _         == _         = False

||| Exact structural role of each op.
||| Every `RolePure` op is unconditionally pure, total, and hash-consable
||| (with zero sub-mode exceptions).
public export
opRole : Op -> OpRole
opRole OpConst       = RolePure
opRole OpAlu         = RolePure
opRole OpCast        = RolePure
opRole OpWhere       = RolePure
opRole OpJump        = RoleTerm
opRole OpSwitch      = RoleTerm
opRole OpReturn      = RoleTerm
opRole OpTailCall    = RoleTerm
opRole OpCrash       = RoleTerm
opRole _             = RoleStmt

public export
opAllocates : Op -> Bool
opAllocates OpCon        = True
opAllocates OpReuse      = True
opAllocates OpAlloc      = True
opAllocates OpHole       = True
opAllocates OpLambda     = True
opAllocates OpMemoDelay  = True
opAllocates OpArrayBuild = True
opAllocates OpExtCall    = True
opAllocates _            = False

public export
opReadsMutable : Op -> Bool
opReadsMutable OpLoad        = True
opReadsMutable OpIsUnique    = True
opReadsMutable OpReset       = True
opReadsMutable OpHole        = True
opReadsMutable OpMemoForce   = True
opReadsMutable OpFrameOp     = True
opReadsMutable OpExchange    = True
opReadsMutable OpArrayUpdate = True
opReadsMutable OpCall        = True
opReadsMutable OpTailCall    = True
opReadsMutable OpExtCall     = True
opReadsMutable _             = False

public export
opWritesMemory : Op -> Bool
opWritesMemory OpStore       = True
opWritesMemory OpExchange    = True
opWritesMemory OpArrayUpdate = True
opWritesMemory OpDup         = True
opWritesMemory OpDrop        = True
opWritesMemory OpReset       = True
opWritesMemory OpReuse       = True
opWritesMemory OpHole        = True
opWritesMemory OpMemoForce   = True
opWritesMemory OpFrameOp     = True
opWritesMemory OpCall        = True
opWritesMemory OpTailCall    = True
opWritesMemory OpApply       = True
opWritesMemory OpExtCall     = True
opWritesMemory _             = False

||| An intervening write or synchronization can invalidate a preceding read.
public export
opInvalidatesHeapReads : Op -> Bool
opInvalidatesHeapReads OpArrayBuild = True
opInvalidatesHeapReads OpRange      = True
opInvalidatesHeapReads OpReduce     = True
opInvalidatesHeapReads OpBarrier    = True
opInvalidatesHeapReads o            = opWritesMemory o

public export
opMayHaveEffect : Op -> Bool
opMayHaveEffect OpConst      = False
opMayHaveEffect OpAlu        = False
opMayHaveEffect OpCast       = False
opMayHaveEffect OpWhere      = False
opMayHaveEffect OpField      = False
opMayHaveEffect OpTag        = False
opMayHaveEffect OpArrayView  = False
opMayHaveEffect _            = True

||| Exact op-level hash-cons eligibility: identical to `opRole o == RolePure`.
public export
opCanHashCons : Op -> Bool
opCanHashCons o = opRole o == RolePure
