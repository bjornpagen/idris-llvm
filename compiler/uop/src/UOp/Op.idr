-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Closed 45-op Scoped-Region UOp opcode algebra, single-source sub-enum codecs,
||| data-driven ALU/Cast/Guard typing rules, and zero-exception role/purity tables.
|||
||| Every `RolePure` opcode is unconditionally pure, total, non-allocating, and
||| non-mutable-reading (`OpField` is strictly pure; TRMC holes live under
||| `OpHole`; `TReuseTok` is minted exclusively by `OpReset`).
module UOp.Op

import Data.List
import UOp.Bits
import UOp.Types

%default total

||| Closed 45-op opcode set (hard cap <= 45).
public export
data Op
  -- Group 1: Values & Pure Scalar (5)
  = OpConst
  | OpParam
  | OpAlu
  | OpCast
  | OpWhere
  -- Group 2: Structured Regions, Control & Guards (11)
  | OpJoin
  | OpLoop
  | OpJump
  | OpSwitch
  | OpReturn
  | OpCall
  | OpTailCall
  | OpGuard
  | OpCrash
  | OpUnreachable
  | OpWait
  -- Group 3: ADTs, Closures & Suspensions (7)
  | OpCon
  | OpField
  | OpTag
  | OpLambda
  | OpApply
  | OpMemoDelay
  | OpMemoForce
  -- Group 4: Pull-Arrays, Rangeify Kernels, Linear Mutable Memory & Hardware Primitives (14)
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
  | OpMma
  | OpArrayUpdate
  | OpShuffle
  | OpAsyncCopy
  -- Group 5: Perceus RC, FBIP Reuse, TRMC Holes & LIFO Frames (7)
  | OpDup
  | OpDrop
  | OpIsUnique
  | OpReset
  | OpReuse
  | OpHole
  | OpFrameOp
  -- Group 6: Unified Runtime / Foreign / Shard-Fork Call (1)
  | OpExtCall

public export
opCode : Op -> Bits8
opCode OpConst       = 0
opCode OpParam       = 1
opCode OpAlu         = 2
opCode OpCast        = 3
opCode OpWhere       = 4
opCode OpJoin        = 5
opCode OpLoop        = 6
opCode OpJump        = 7
opCode OpSwitch      = 8
opCode OpReturn      = 9
opCode OpCall        = 10
opCode OpTailCall    = 11
opCode OpGuard       = 12
opCode OpCrash       = 13
opCode OpUnreachable = 14
opCode OpWait        = 15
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
opCode OpMma         = 33
opCode OpArrayUpdate = 34
opCode OpShuffle     = 35
opCode OpAsyncCopy   = 36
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
opFromCode 1  = Just OpParam
opFromCode 2  = Just OpAlu
opFromCode 3  = Just OpCast
opFromCode 4  = Just OpWhere
opFromCode 5  = Just OpJoin
opFromCode 6  = Just OpLoop
opFromCode 7  = Just OpJump
opFromCode 8  = Just OpSwitch
opFromCode 9  = Just OpReturn
opFromCode 10 = Just OpCall
opFromCode 11 = Just OpTailCall
opFromCode 12 = Just OpGuard
opFromCode 13 = Just OpCrash
opFromCode 14 = Just OpUnreachable
opFromCode 15 = Just OpWait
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
opFromCode 33 = Just OpMma
opFromCode 34 = Just OpArrayUpdate
opFromCode 35 = Just OpShuffle
opFromCode 36 = Just OpAsyncCopy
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
opName OpParam       = "param"
opName OpAlu         = "alu"
opName OpCast        = "cast"
opName OpWhere       = "where"
opName OpJoin        = "join"
opName OpLoop        = "loop"
opName OpJump        = "jump"
opName OpSwitch      = "switch"
opName OpReturn      = "return"
opName OpCall        = "call"
opName OpTailCall    = "tail_call"
opName OpGuard       = "guard"
opName OpCrash       = "crash"
opName OpUnreachable = "unreachable"
opName OpWait        = "wait"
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
opName OpMma         = "mma"
opName OpArrayUpdate = "array_update"
opName OpShuffle     = "shuffle"
opName OpAsyncCopy   = "async_copy"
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
parseOpName "param"        = Just OpParam
parseOpName "alu"          = Just OpAlu
parseOpName "cast"         = Just OpCast
parseOpName "where"        = Just OpWhere
parseOpName "join"         = Just OpJoin
parseOpName "loop"         = Just OpLoop
parseOpName "jump"         = Just OpJump
parseOpName "switch"       = Just OpSwitch
parseOpName "return"       = Just OpReturn
parseOpName "call"         = Just OpCall
parseOpName "tail_call"    = Just OpTailCall
parseOpName "guard"        = Just OpGuard
parseOpName "crash"        = Just OpCrash
parseOpName "unreachable"  = Just OpUnreachable
parseOpName "wait"         = Just OpWait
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
parseOpName "mma"          = Just OpMma
parseOpName "array_update" = Just OpArrayUpdate
parseOpName "shuffle"      = Just OpShuffle
parseOpName "async_copy"   = Just OpAsyncCopy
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
  [ OpConst, OpParam, OpAlu, OpCast, OpWhere
  , OpJoin, OpLoop, OpJump, OpSwitch, OpReturn, OpCall, OpTailCall
  , OpGuard, OpCrash, OpUnreachable, OpWait
  , OpCon, OpField, OpTag, OpLambda, OpApply, OpMemoDelay, OpMemoForce
  , OpArrayBuild, OpArrayIndex, OpArrayView, OpRange, OpReduce, OpBarrier
  , OpAlloc, OpLoad, OpStore, OpExchange, OpMma, OpArrayUpdate
  , OpShuffle, OpAsyncCopy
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

||| Data-driven unary ALU typing relation (makes ill-typed scalar ops unrepresentable).
public export
data AluUnaryTyping : AluOp -> Ty -> Ty -> Type where
  AUTNeg    : AluUnaryTyping AluNeg    (TInt w s) (TInt w s)
  AUTBitNot : AluUnaryTyping AluBitNot (TInt w s) (TInt w s)
  AUTNot    : AluUnaryTyping AluNot    TBool      TBool
  AUTFNeg   : AluUnaryTyping AluFNeg   TF64       TF64
  AUTSqrt   : AluUnaryTyping AluSqrt   TF64       TF64
  AUTSin    : AluUnaryTyping AluSin    TF64       TF64
  AUTCos    : AluUnaryTyping AluCos    TF64       TF64
  AUTTan    : AluUnaryTyping AluTan    TF64       TF64
  AUTASin   : AluUnaryTyping AluASin   TF64       TF64
  AUTACos   : AluUnaryTyping AluACos   TF64       TF64
  AUTATan   : AluUnaryTyping AluATan   TF64       TF64
  AUTExp    : AluUnaryTyping AluExp    TF64       TF64
  AUTLog    : AluUnaryTyping AluLog    TF64       TF64
  AUTFloor  : AluUnaryTyping AluFloor  TF64       TF64
  AUTCeil   : AluUnaryTyping AluCeil   TF64       TF64
  AUTRecip  : AluUnaryTyping AluRecip  TF64       TF64
  AUTPopcnt : AluUnaryTyping AluPopcnt (TInt w s) (TInt w s)
  AUTClz    : AluUnaryTyping AluClz    (TInt w s) (TInt w s)
  AUTCtz    : AluUnaryTyping AluCtz    (TInt w s) (TInt w s)
  AUTBswap  : AluUnaryTyping AluBswap  (TInt w s) (TInt w s)
  AUTExp2   : AluUnaryTyping AluExp2   TF64       TF64
  AUTLog2   : AluUnaryTyping AluLog2   TF64       TF64
  AUTRsqrt  : AluUnaryTyping AluRsqrt  TF64       TF64

||| Data-driven binary ALU typing relation (covers all total binary ops).
public export
data AluBinTyping : AluOp -> Ty -> Ty -> Ty -> Type where
  ABTAdd    : AluBinTyping AluAdd   (TInt w s) (TInt w s) (TInt w s)
  ABTSub    : AluBinTyping AluSub   (TInt w s) (TInt w s) (TInt w s)
  ABTMul    : AluBinTyping AluMul   (TInt w s) (TInt w s) (TInt w s)
  ABTAnd    : AluBinTyping AluAnd   (TInt w s) (TInt w s) (TInt w s)
  ABTOr     : AluBinTyping AluOr    (TInt w s) (TInt w s) (TInt w s)
  ABTXor    : AluBinTyping AluXor   (TInt w s) (TInt w s) (TInt w s)
  ABTShlS   : AluBinTyping AluShlS  (TInt w Signed) (TInt w Signed) (TInt w Signed)
  ABTShlU   : AluBinTyping AluShlU  (TInt w Unsigned) (TInt w Unsigned) (TInt w Unsigned)
  ABTShrS   : AluBinTyping AluShrS  (TInt w Signed) (TInt w Signed) (TInt w Signed)
  ABTShrU   : AluBinTyping AluShrU  (TInt w Unsigned) (TInt w Unsigned) (TInt w Unsigned)
  ABTMin    : AluBinTyping AluMin   (TInt w s) (TInt w s) (TInt w s)
  ABTMax    : AluBinTyping AluMax   (TInt w s) (TInt w s) (TInt w s)
  ABTRotl   : AluBinTyping AluRotl  (TInt w s) (TInt w s) (TInt w s)
  ABTMulHi  : AluBinTyping AluMulHi (TInt w s) (TInt w s) (TInt w s)
  ABTFAdd   : AluBinTyping AluFAdd  TF64 TF64 TF64
  ABTFSub   : AluBinTyping AluFSub  TF64 TF64 TF64
  ABTFMul   : AluBinTyping AluFMul  TF64 TF64 TF64
  ABTFDiv   : AluBinTyping AluFDiv  TF64 TF64 TF64
  ABTFPow   : AluBinTyping AluFPow  TF64 TF64 TF64
  ABTEqInt  : AluBinTyping AluEq    (TInt w s) (TInt w s) TBool
  ABTEqBool : AluBinTyping AluEq    TBool TBool TBool
  ABTEqChar : AluBinTyping AluEq    TChar TChar TBool
  ABTNeInt  : AluBinTyping AluNe    (TInt w s) (TInt w s) TBool
  ABTNeBool : AluBinTyping AluNe    TBool TBool TBool
  ABTNeChar : AluBinTyping AluNe    TChar TChar TBool
  ABTSLt    : AluBinTyping AluSLt   (TInt w s) (TInt w s) TBool
  ABTSLe    : AluBinTyping AluSLe   (TInt w s) (TInt w s) TBool
  ABTULt    : AluBinTyping AluULt   (TInt w s) (TInt w s) TBool
  ABTULe    : AluBinTyping AluULe   (TInt w s) (TInt w s) TBool
  ABTFEq    : AluBinTyping AluFEq   TF64 TF64 TBool
  ABTFNe    : AluBinTyping AluFNe   TF64 TF64 TBool
  ABTFLt    : AluBinTyping AluFLt   TF64 TF64 TBool
  ABTFLe    : AluBinTyping AluFLe   TF64 TF64 TBool

||| Data-driven guarded division/remainder ALU typing relation.
public export
data AluDivTyping : AluOp -> Ty -> Type where
  ADTUDiv      : AluDivTyping AluUDiv      (TInt w Unsigned)
  ADTURem      : AluDivTyping AluURem      (TInt w Unsigned)
  ADTEuclidDiv : AluDivTyping AluEuclidDiv (TInt w Signed)
  ADTEuclidMod : AluDivTyping AluEuclidMod (TInt w Signed)

||| Decidable mirror of `AluUnaryTyping` / `AluBinTyping` / `AluDivTyping` for `verifyFn`.
public export
aluTypesOk : AluOp -> List Ty -> Ty -> Bool
aluTypesOk AluNeg [TInt w s] r = r == TInt w s
aluTypesOk AluBitNot [TInt w s] r = r == TInt w s
aluTypesOk AluPopcnt [TInt w s] r = r == TInt w s
aluTypesOk AluClz [TInt w s] r = r == TInt w s
aluTypesOk AluCtz [TInt w s] r = r == TInt w s
aluTypesOk AluBswap [TInt w s] r = r == TInt w s
aluTypesOk AluNot [TBool] TBool = True
aluTypesOk AluFNeg [t] r = isFloatTy t && r == t
aluTypesOk AluSqrt [t] r = isFloatTy t && r == t
aluTypesOk AluSin [t] r = isFloatTy t && r == t
aluTypesOk AluCos [t] r = isFloatTy t && r == t
aluTypesOk AluTan [t] r = isFloatTy t && r == t
aluTypesOk AluASin [t] r = isFloatTy t && r == t
aluTypesOk AluACos [t] r = isFloatTy t && r == t
aluTypesOk AluATan [t] r = isFloatTy t && r == t
aluTypesOk AluExp [t] r = isFloatTy t && r == t
aluTypesOk AluLog [t] r = isFloatTy t && r == t
aluTypesOk AluFloor [t] r = isFloatTy t && r == t
aluTypesOk AluCeil [t] r = isFloatTy t && r == t
aluTypesOk AluRecip [t] r = isFloatTy t && r == t
aluTypesOk AluExp2 [t] r = isFloatTy t && r == t
aluTypesOk AluLog2 [t] r = isFloatTy t && r == t
aluTypesOk AluRsqrt [t] r = isFloatTy t && r == t
aluTypesOk AluSplat [el] (TVec n el') = n > 0 && isUnboxedScalar el && el == el'
aluTypesOk AluAdd [TInt w1 s1, TInt w2 s2] r = w1 == w2 && s1 == s2 && r == TInt w1 s1
aluTypesOk AluSub [TInt w1 s1, TInt w2 s2] r = w1 == w2 && s1 == s2 && r == TInt w1 s1
aluTypesOk AluMul [TInt w1 s1, TInt w2 s2] r = w1 == w2 && s1 == s2 && r == TInt w1 s1
aluTypesOk AluAnd [TInt w1 s1, TInt w2 s2] r = w1 == w2 && s1 == s2 && r == TInt w1 s1
aluTypesOk AluOr  [TInt w1 s1, TInt w2 s2] r = w1 == w2 && s1 == s2 && r == TInt w1 s1
aluTypesOk AluXor [TInt w1 s1, TInt w2 s2] r = w1 == w2 && s1 == s2 && r == TInt w1 s1
aluTypesOk AluRotl [TInt w1 s1, TInt w2 s2] r = w1 == w2 && s1 == s2 && r == TInt w1 s1
aluTypesOk AluMulHi [TInt w1 s1, TInt w2 s2] r = w1 == w2 && s1 == s2 && r == TInt w1 s1
aluTypesOk AluMin [t1, t2] r = (isFloatTy t1 || (case t1 of TInt _ _ => True; _ => False)) && t1 == t2 && r == t1
aluTypesOk AluMax [t1, t2] r = (isFloatTy t1 || (case t1 of TInt _ _ => True; _ => False)) && t1 == t2 && r == t1
aluTypesOk AluShlS [TInt w1 Signed, TInt w2 Signed] r = w1 == w2 && r == TInt w1 Signed
aluTypesOk AluShlU [TInt w1 Unsigned, TInt w2 Unsigned] r = w1 == w2 && r == TInt w1 Unsigned
aluTypesOk AluShrS [TInt w1 Signed, TInt w2 Signed] r = w1 == w2 && r == TInt w1 Signed
aluTypesOk AluShrU [TInt w1 Unsigned, TInt w2 Unsigned] r = w1 == w2 && r == TInt w1 Unsigned
aluTypesOk AluUDiv [TInt w1 Unsigned, TInt w2 Unsigned] r = w1 == w2 && r == TInt w1 Unsigned
aluTypesOk AluURem [TInt w1 Unsigned, TInt w2 Unsigned] r = w1 == w2 && r == TInt w1 Unsigned
aluTypesOk AluEuclidDiv [TInt w1 Signed, TInt w2 Signed] r = w1 == w2 && r == TInt w1 Signed
aluTypesOk AluEuclidMod [TInt w1 Signed, TInt w2 Signed] r = w1 == w2 && r == TInt w1 Signed
aluTypesOk AluFAdd [t1, t2] r = isFloatTy t1 && t1 == t2 && r == t1
aluTypesOk AluFSub [t1, t2] r = isFloatTy t1 && t1 == t2 && r == t1
aluTypesOk AluFMul [t1, t2] r = isFloatTy t1 && t1 == t2 && r == t1
aluTypesOk AluFDiv [t1, t2] r = isFloatTy t1 && t1 == t2 && r == t1
aluTypesOk AluFPow [t1, t2] r = isFloatTy t1 && t1 == t2 && r == t1
aluTypesOk AluFma [t1, t2, t3] r = isFloatTy t1 && t1 == t2 && t1 == t3 && r == t1
aluTypesOk (AluLop3 _) [TInt w1 s1, TInt w2 s2, TInt w3 s3] r =
  w1 == w2 && w1 == w3 && s1 == s2 && s1 == s3 && r == TInt w1 s1
aluTypesOk AluPrmt [TInt W32 s1, TInt W32 s2, TInt W32 s3] r =
  s1 == s2 && s1 == s3 && r == TInt W32 s1
aluTypesOk AluLut4 [a, b] r = isUnboxedScalar a && isUnboxedScalar b && isUnboxedScalar r
aluTypesOk AluExtract [TVec _ el, TInt _ _] r = r == el
aluTypesOk AluInsert [TVec n el, el', TInt _ _] r = el == el' && r == TVec n el
aluTypesOk AluZipLo [TVec n1 el1, TVec n2 el2] r = n1 == n2 && el1 == el2 && r == TVec n1 el1
aluTypesOk AluZipHi [TVec n1 el1, TVec n2 el2] r = n1 == n2 && el1 == el2 && r == TVec n1 el1
aluTypesOk AluEq [TInt w1 s1, TInt w2 s2] TBool = w1 == w2 && s1 == s2
aluTypesOk AluEq [TBool, TBool] TBool = True
aluTypesOk AluEq [TChar, TChar] TBool = True
aluTypesOk AluNe [TInt w1 s1, TInt w2 s2] TBool = w1 == w2 && s1 == s2
aluTypesOk AluNe [TBool, TBool] TBool = True
aluTypesOk AluNe [TChar, TChar] TBool = True
aluTypesOk AluSLt [TInt w1 s1, TInt w2 s2] TBool = w1 == w2 && s1 == s2
aluTypesOk AluSLe [TInt w1 s1, TInt w2 s2] TBool = w1 == w2 && s1 == s2
aluTypesOk AluULt [TInt w1 s1, TInt w2 s2] TBool = w1 == w2 && s1 == s2
aluTypesOk AluULe [TInt w1 s1, TInt w2 s2] TBool = w1 == w2 && s1 == s2
aluTypesOk AluFEq [t1, t2] TBool = isFloatTy t1 && t1 == t2
aluTypesOk AluFNe [t1, t2] TBool = isFloatTy t1 && t1 == t2
aluTypesOk AluFLt [t1, t2] TBool = isFloatTy t1 && t1 == t2
aluTypesOk AluFLe [t1, t2] TBool = isFloatTy t1 && t1 == t2
aluTypesOk _ _ _ = False

-- Cast ops with strict capability-unforgeable typing

public export
data CastOp
  = CastZExt | CastSExt | CastTrunc
  | CastSIToFP | CastUIToFP | CastFPToSI | CastFPToUI
  | CastBitcast | CastNumWiden | CastNumNarrow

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

||| Strictly typed scalar/numeric casts.
||| By construction, NO `CastOp` can ever target `TReuseTok`, `THolePtr`, or any
||| heap-managed type (forging capabilities via cast is unrepresentable).
public export
data CastTyping : CastOp -> Ty -> Ty -> Type where
  CTZExt      : {auto 0 ok : widthBits w1 < widthBits w2 = True} ->
                CastTyping CastZExt (TInt w1 s1) (TInt w2 s2)
  CTSExt      : {auto 0 ok : widthBits w1 < widthBits w2 = True} ->
                CastTyping CastSExt (TInt w1 s1) (TInt w2 s2)
  CTTrunc     : {auto 0 ok : widthBits w2 < widthBits w1 = True} ->
                CastTyping CastTrunc (TInt w1 s1) (TInt w2 s2)
  CTSIToFP    : CastTyping CastSIToFP (TInt w Signed) TF64
  CTUIToFP    : CastTyping CastUIToFP (TInt w Unsigned) TF64
  CTFPToSI    : CastTyping CastFPToSI TF64 (TInt w Signed)
  CTFPToUI    : CastTyping CastFPToUI TF64 (TInt w Unsigned)
  CTBitcast   : CanBitcast a b -> CastTyping CastBitcast a b
  CTNumWiden  : CastTyping CastNumWiden (TInt w s) TBig
  CTNumNarrow : CastTyping CastNumNarrow TBig (TInt w s)

public export
castTypesOk : CastOp -> Ty -> Ty -> Bool
castTypesOk cop a (TInt w2 s2) =
  case (cop, a) of
    (CastZExt, TInt w1 _)      => widthBits w1 < widthBits w2
    (CastSExt, TInt w1 _)      => widthBits w1 < widthBits w2
    (CastTrunc, TInt w1 _)     => widthBits w2 < widthBits w1
    (CastFPToSI, t)            => isFloatTy t && s2 == Signed
    (CastFPToUI, t)            => isFloatTy t && s2 == Unsigned
    (CastBitcast, _)           => canBitcastBool a (TInt w2 s2)
    (CastNumNarrow, TBig)      => True
    _                          => False
castTypesOk cop a TF64 =
  case (cop, a) of
    (CastSIToFP, TInt _ Signed)   => True
    (CastUIToFP, TInt _ Unsigned) => True
    (CastNumWiden, t)             => isFloatTy t && floatRank t < floatRank TF64
    (CastBitcast, _)              => canBitcastBool a TF64
    _                             => False
castTypesOk cop a TF32 =
  case (cop, a) of
    (CastSIToFP, TInt _ Signed)   => True
    (CastUIToFP, TInt _ Unsigned) => True
    (CastNumWiden, t)             => isFloatTy t && floatRank t < floatRank TF32
    (CastNumNarrow, t)            => isFloatTy t && floatRank TF32 < floatRank t
    (CastBitcast, _)              => canBitcastBool a TF32
    _                             => False
castTypesOk cop a TF16 =
  case (cop, a) of
    (CastNumWiden, t)             => isFloatTy t && floatRank t < floatRank TF16
    (CastNumNarrow, t)            => isFloatTy t && floatRank TF16 < floatRank t
    (CastBitcast, _)              => canBitcastBool a TF16
    _                             => False
castTypesOk cop a TBF16 =
  case (cop, a) of
    (CastNumWiden, t)             => isFloatTy t && floatRank t < floatRank TBF16
    (CastNumNarrow, t)            => isFloatTy t && floatRank TBF16 < floatRank t
    (CastBitcast, _)              => canBitcastBool a TBF16
    _                             => False
castTypesOk cop a TF8E4M3 =
  case (cop, a) of
    (CastNumNarrow, t)            => isFloatTy t && floatRank TF8E4M3 < floatRank t
    (CastBitcast, _)              => canBitcastBool a TF8E4M3
    _                             => False
castTypesOk cop a TF8E5M2 =
  case (cop, a) of
    (CastNumNarrow, t)            => isFloatTy t && floatRank TF8E5M2 < floatRank t
    (CastBitcast, _)              => canBitcastBool a TF8E5M2
    _                             => False
castTypesOk cop a (TPacked4 k) = case cop of CastBitcast => canBitcastBool a (TPacked4 k); _ => False
castTypesOk cop a TChar = case cop of CastBitcast => canBitcastBool a TChar; _ => False
castTypesOk cop a TBig  = case (cop, a) of (CastNumWiden, TInt _ _) => True; _ => False
castTypesOk _ _ _ = False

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

public export
guardTypesOk : GuardKind -> List Ty -> Ty -> Bool
guardTypesOk GuardNonZero     [TInt w s] (TInt w' s') = w == w' && s == s'
guardTypesOk GuardInBounds    [TInt W64 Signed, TInt W64 Signed] (TInt W64 Signed) = True
guardTypesOk GuardInRange     [TInt W64 Signed, TInt W64 Signed, TInt W64 Signed] (TInt W64 Signed) = True
guardTypesOk GuardNonEmpty    [TStr] TStr = True
guardTypesOk GuardFinite      [TF64] TF64 = True
guardTypesOk GuardFitsByte    [TInt W64 Signed] (TInt W64 Signed) = True
guardTypesOk GuardHoldsString [TBuffer, TInt W64 Signed, TInt W64 Signed] TBuffer = True
guardTypesOk GuardDistinctBuf [TBuffer, TBuffer] TBuffer = True
guardTypesOk _ _ _ = False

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
data MemoMode = MemoShared | MemoConsume

public export
memoModeCode : MemoMode -> Bits8
memoModeCode MemoShared  = 0
memoModeCode MemoConsume = 1

public export
memoModeFromCode : Bits8 -> Maybe MemoMode
memoModeFromCode 0 = Just MemoShared
memoModeFromCode 1 = Just MemoConsume
memoModeFromCode _ = Nothing

public export
Eq MemoMode where
  a == b = memoModeCode a == memoModeCode b

public export
memoModeName : MemoMode -> String
memoModeName MemoShared  = "shared"
memoModeName MemoConsume = "consume"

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
  | AllocIORef | AllocIOArray | AllocArena | AllocLocal
  | AllocShared | AllocPeer

public export
allocKindCode : AllocKind -> Bits8
allocKindCode AllocHeapUncounted = 0
allocKindCode AllocHeapObject    = 1
allocKindCode AllocBuffer        = 2
allocKindCode AllocIORef         = 3
allocKindCode AllocIOArray       = 4
allocKindCode AllocArena         = 5
allocKindCode AllocLocal         = 6
allocKindCode AllocShared        = 7
allocKindCode AllocPeer          = 8

public export
allocKindFromCode : Bits8 -> Maybe AllocKind
allocKindFromCode 0 = Just AllocHeapUncounted
allocKindFromCode 1 = Just AllocHeapObject
allocKindFromCode 2 = Just AllocBuffer
allocKindFromCode 3 = Just AllocIORef
allocKindFromCode 4 = Just AllocIOArray
allocKindFromCode 5 = Just AllocArena
allocKindFromCode 6 = Just AllocLocal
allocKindFromCode 7 = Just AllocShared
allocKindFromCode 8 = Just AllocPeer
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
allocKindName AllocIOArray       = "ioarr"
allocKindName AllocArena         = "arena"
allocKindName AllocLocal         = "local"
allocKindName AllocShared        = "shared"
allocKindName AllocPeer          = "peer"

-- Hardware-aligned MMA, Shuffle, AsyncCopy, CacheHint, and MemScope sub-enums

public export
data MmaShape
  = Mma8x8x8 | Mma16x8x16 | Mma16x8x64 | Mma32x32 | Mma256x256

public export
mmaShapeCode : MmaShape -> Bits8
mmaShapeCode Mma8x8x8   = 0
mmaShapeCode Mma16x8x16 = 1
mmaShapeCode Mma16x8x64 = 2
mmaShapeCode Mma32x32   = 3
mmaShapeCode Mma256x256 = 4

public export
mmaShapeFromCode : Bits8 -> Maybe MmaShape
mmaShapeFromCode 0 = Just Mma8x8x8
mmaShapeFromCode 1 = Just Mma16x8x16
mmaShapeFromCode 2 = Just Mma16x8x64
mmaShapeFromCode 3 = Just Mma32x32
mmaShapeFromCode 4 = Just Mma256x256
mmaShapeFromCode _ = Nothing

public export
Eq MmaShape where
  a == b = mmaShapeCode a == mmaShapeCode b

public export
mmaShapeName : MmaShape -> String
mmaShapeName Mma8x8x8   = "8x8x8"
mmaShapeName Mma16x8x16 = "16x8x16"
mmaShapeName Mma16x8x64 = "16x8x64"
mmaShapeName Mma32x32   = "32x32"
mmaShapeName Mma256x256 = "256x256"

public export
Show MmaShape where
  show = mmaShapeName

public export
data MmaDType
  = MmaF16F32 | MmaBF16F32 | MmaF32 | MmaF8E4M3F32 | MmaMxf4F32 | MmaS8S32

public export
mmaDTypeCode : MmaDType -> Bits8
mmaDTypeCode MmaF16F32    = 0
mmaDTypeCode MmaBF16F32   = 1
mmaDTypeCode MmaF32       = 2
mmaDTypeCode MmaF8E4M3F32 = 3
mmaDTypeCode MmaMxf4F32   = 4
mmaDTypeCode MmaS8S32     = 5

public export
mmaDTypeFromCode : Bits8 -> Maybe MmaDType
mmaDTypeFromCode 0 = Just MmaF16F32
mmaDTypeFromCode 1 = Just MmaBF16F32
mmaDTypeFromCode 2 = Just MmaF32
mmaDTypeFromCode 3 = Just MmaF8E4M3F32
mmaDTypeFromCode 4 = Just MmaMxf4F32
mmaDTypeFromCode 5 = Just MmaS8S32
mmaDTypeFromCode _ = Nothing

public export
Eq MmaDType where
  a == b = mmaDTypeCode a == mmaDTypeCode b

public export
mmaDTypeName : MmaDType -> String
mmaDTypeName MmaF16F32    = "f16_f32"
mmaDTypeName MmaBF16F32   = "bf16_f32"
mmaDTypeName MmaF32       = "f32"
mmaDTypeName MmaF8E4M3F32 = "f8e4m3_f32"
mmaDTypeName MmaMxf4F32   = "mxf4_f32"
mmaDTypeName MmaS8S32     = "s8_s32"

public export
Show MmaDType where
  show = mmaDTypeName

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
data AsyncCopyKind
  = CopyGlobalToShared | CopyTma2D | CopyVmemDma | CopyIciSend | CopyPeerStore

public export
asyncCopyKindCode : AsyncCopyKind -> Bits8
asyncCopyKindCode CopyGlobalToShared = 0
asyncCopyKindCode CopyTma2D          = 1
asyncCopyKindCode CopyVmemDma        = 2
asyncCopyKindCode CopyIciSend        = 3
asyncCopyKindCode CopyPeerStore      = 4

public export
asyncCopyKindFromCode : Bits8 -> Maybe AsyncCopyKind
asyncCopyKindFromCode 0 = Just CopyGlobalToShared
asyncCopyKindFromCode 1 = Just CopyTma2D
asyncCopyKindFromCode 2 = Just CopyVmemDma
asyncCopyKindFromCode 3 = Just CopyIciSend
asyncCopyKindFromCode 4 = Just CopyPeerStore
asyncCopyKindFromCode _ = Nothing

public export
Eq AsyncCopyKind where
  a == b = asyncCopyKindCode a == asyncCopyKindCode b

public export
asyncCopyKindName : AsyncCopyKind -> String
asyncCopyKindName CopyGlobalToShared = "g2s"
asyncCopyKindName CopyTma2D          = "tma2d"
asyncCopyKindName CopyVmemDma        = "vmem_dma"
asyncCopyKindName CopyIciSend        = "ici_send"
asyncCopyKindName CopyPeerStore      = "peer_store"

public export
Show AsyncCopyKind where
  show = asyncCopyKindName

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

public export
data LoadMode = LoadBorrow | LoadMaybeCell | LoadUnalignedBytes

public export
loadModeCode : LoadMode -> Bits8
loadModeCode LoadBorrow         = 0
loadModeCode LoadMaybeCell      = 1
loadModeCode LoadUnalignedBytes = 2

public export
loadModeFromCode : Bits8 -> Maybe LoadMode
loadModeFromCode 0 = Just LoadBorrow
loadModeFromCode 1 = Just LoadMaybeCell
loadModeFromCode 2 = Just LoadUnalignedBytes
loadModeFromCode _ = Nothing

public export
Eq LoadMode where
  a == b = loadModeCode a == loadModeCode b

public export
loadModeName : LoadMode -> String
loadModeName LoadBorrow         = "borrow"
loadModeName LoadMaybeCell      = "maybe_cell"
loadModeName LoadUnalignedBytes = "unaligned"

public export
data StoreMode = StoreRaw | StoreUnalignedBytes

public export
storeModeCode : StoreMode -> Bits8
storeModeCode StoreRaw            = 0
storeModeCode StoreUnalignedBytes = 1

public export
storeModeFromCode : Bits8 -> Maybe StoreMode
storeModeFromCode 0 = Just StoreRaw
storeModeFromCode 1 = Just StoreUnalignedBytes
storeModeFromCode _ = Nothing

public export
Eq StoreMode where
  a == b = storeModeCode a == storeModeCode b

public export
storeModeName : StoreMode -> String
storeModeName StoreRaw            = "raw"
storeModeName StoreUnalignedBytes = "unaligned"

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

public export
data RegionKind
  = RgnFnBody | RgnJoin | RgnLoop | RgnSwitchArm
  | RgnLambda | RgnMemo | RgnArrayBody | RgnRangeBody
  | RgnReduceBody | RgnUpdateBody | RgnWaitResume | RgnWaitCancel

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
rgnKindCode RgnWaitResume = 10
rgnKindCode RgnWaitCancel = 11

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
rgnKindFromCode 10 = Just RgnWaitResume
rgnKindFromCode 11 = Just RgnWaitCancel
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
rgnKindName RgnWaitResume = "resume"
rgnKindName RgnWaitCancel = "cancel"

-- Monotonic compilation pipeline phases

public export
data Phase
  = PhPreDefunc
  | PhPostDefunc
  | PhPostArrays
  | PhPostTRMC
  | PhPostMemory
  | PhPostFrames

public export
phaseOrd : Phase -> Nat
phaseOrd PhPreDefunc  = 0
phaseOrd PhPostDefunc = 1
phaseOrd PhPostArrays = 2
phaseOrd PhPostTRMC   = 3
phaseOrd PhPostMemory = 4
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
opMinPhase OpFrameOp  = PhPostFrames
opMinPhase _          = PhPreDefunc

public export
opMaxPhase : Op -> Phase
opMaxPhase OpLambda     = PhPreDefunc
opMaxPhase OpApply      = PhPreDefunc
opMaxPhase OpArrayBuild = PhPostDefunc
opMaxPhase _            = PhPostFrames

public export
allowedInPhase : Phase -> Op -> Bool
allowedInPhase ph o =
  phaseOrd (opMinPhase o) <= phaseOrd ph && phaseOrd ph <= phaseOrd (opMaxPhase o)

-- Zero-exception structural roles & side-effect classification

public export
data OpRole = RoleParam | RolePure | RoleStmt | RoleTerm

public export
Eq OpRole where
  RoleParam == RoleParam = True
  RolePure  == RolePure  = True
  RoleStmt  == RoleStmt  = True
  RoleTerm  == RoleTerm  = True
  _         == _         = False

||| Exact structural role of each op.
||| Every `RolePure` op is unconditionally pure, total, and hash-consable
||| (with zero sub-mode exceptions).
public export
opRole : Op -> OpRole
opRole OpParam       = RoleParam
opRole OpConst       = RolePure
opRole OpAlu         = RolePure
opRole OpCast        = RolePure
opRole OpWhere       = RolePure
opRole OpField       = RolePure
opRole OpTag         = RolePure
opRole OpArrayIndex  = RolePure
opRole OpArrayView   = RolePure
opRole OpJump        = RoleTerm
opRole OpSwitch      = RoleTerm
opRole OpReturn      = RoleTerm
opRole OpTailCall    = RoleTerm
opRole OpCrash       = RoleTerm
opRole OpUnreachable = RoleTerm
opRole OpWait        = RoleTerm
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
opReadsMutable OpAsyncCopy   = True
opReadsMutable OpArrayUpdate = True
opReadsMutable OpCall        = True
opReadsMutable OpTailCall    = True
opReadsMutable OpExtCall     = True
opReadsMutable _             = False

public export
opWritesMemory : Op -> Bool
opWritesMemory OpStore       = True
opWritesMemory OpExchange    = True
opWritesMemory OpAsyncCopy   = True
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
opWritesMemory OpExtCall     = True
opWritesMemory _             = False

public export
opMayHaveEffect : Op -> Bool
opMayHaveEffect OpConst      = False
opMayHaveEffect OpParam      = False
opMayHaveEffect OpAlu        = False
opMayHaveEffect OpCast       = False
opMayHaveEffect OpWhere      = False
opMayHaveEffect OpField      = False
opMayHaveEffect OpTag        = False
opMayHaveEffect OpArrayIndex = False
opMayHaveEffect OpArrayView  = False
opMayHaveEffect _            = True

||| Exact op-level hash-cons eligibility: identical to `opRole o == RolePure`.
public export
opCanHashCons : Op -> Bool
opCanHashCons o = opRole o == RolePure
