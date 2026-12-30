-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Each ALU operation selects its wire encoding, arity and typing rule together.
module UOp.Op.Alu

import Data.Maybe
import Decidable.Equality
import UOp.Types
import UOp.Op.Scalar

%default total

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
data AluWireKind = WireSingle | WireImm Bits8

||| Closed typing-rule classification for all 65 `AluOp`s (single source of
||| truth for arity, `Alu*Typing`, and `decideAluTyping`).
public export
data AluRule
  = RUnInt | RUnBool | RUnFloat | RSplat
  | RBinInt | RBinIntOrFloat | RBinShift Signedness | RBinDiv Signedness
  | RBinFloat | REqNe | RSignedCmp Signedness | RFloatCmp
  | RLut4 | RExtract | RZip
  | RFma | RLop3 | RPrmt | RInsert

public export
ruleArity : AluRule -> Nat
ruleArity RUnInt         = 1
ruleArity RUnBool        = 1
ruleArity RUnFloat       = 1
ruleArity RSplat         = 1
ruleArity RFma           = 3
ruleArity RLop3          = 3
ruleArity RPrmt          = 3
ruleArity RInsert        = 3
ruleArity _              = 2

||| Single authoritative specification per ALU op: wire byte, typing rule
||| (determining arity), non-zero divisor requirement, and wire framing
||| (only code 62 carries an immediate).
public export
record AluSpec where
  constructor MkAluSpec
  code        : Bits8
  rule        : AluRule
  nonZero     : Bool
  name        : String
  wire        : AluWireKind
  0 wireValid : Not (code = 62) -> wire = WireSingle

public export
singleAlu : Bits8 -> AluRule -> Bool -> String -> AluSpec
singleAlu c rl nz nm = MkAluSpec c rl nz nm WireSingle (\_ => Refl)

public export
aluSpec : AluOp -> AluSpec
aluSpec AluNeg        = singleAlu 0  RUnInt               False "neg"
aluSpec AluBitNot     = singleAlu 1  RUnInt               False "bitnot"
aluSpec AluNot        = singleAlu 2  RUnBool              False "not"
aluSpec AluFNeg       = singleAlu 3  RUnFloat             False "fneg"
aluSpec AluSqrt       = singleAlu 4  RUnFloat             False "sqrt"
aluSpec AluSin        = singleAlu 5  RUnFloat             False "sin"
aluSpec AluCos        = singleAlu 6  RUnFloat             False "cos"
aluSpec AluTan        = singleAlu 7  RUnFloat             False "tan"
aluSpec AluASin       = singleAlu 8  RUnFloat             False "asin"
aluSpec AluACos       = singleAlu 9  RUnFloat             False "acos"
aluSpec AluATan       = singleAlu 10 RUnFloat             False "atan"
aluSpec AluExp        = singleAlu 11 RUnFloat             False "exp"
aluSpec AluLog        = singleAlu 12 RUnFloat             False "log"
aluSpec AluFloor      = singleAlu 13 RUnFloat             False "floor"
aluSpec AluCeil       = singleAlu 14 RUnFloat             False "ceil"
aluSpec AluRecip      = singleAlu 15 RUnFloat             False "recip"
aluSpec AluPopcnt     = singleAlu 16 RUnInt               False "popcnt"
aluSpec AluClz        = singleAlu 17 RUnInt               False "clz"
aluSpec AluCtz        = singleAlu 18 RUnInt               False "ctz"
aluSpec AluBswap      = singleAlu 19 RUnInt               False "bswap"
aluSpec AluExp2       = singleAlu 20 RUnFloat             False "exp2"
aluSpec AluLog2       = singleAlu 21 RUnFloat             False "log2"
aluSpec AluRsqrt      = singleAlu 22 RUnFloat             False "rsqrt"
aluSpec AluSplat      = singleAlu 23 RSplat               False "splat"
aluSpec AluAdd        = singleAlu 24 RBinInt              False "add"
aluSpec AluSub        = singleAlu 25 RBinInt              False "sub"
aluSpec AluMul        = singleAlu 26 RBinInt              False "mul"
aluSpec AluUDiv       = singleAlu 27 (RBinDiv Unsigned)   True  "udiv"
aluSpec AluURem       = singleAlu 28 (RBinDiv Unsigned)   True  "urem"
aluSpec AluEuclidDiv  = singleAlu 29 (RBinDiv Signed)     True  "ediv"
aluSpec AluEuclidMod  = singleAlu 30 (RBinDiv Signed)     True  "emod"
aluSpec AluFAdd       = singleAlu 31 RBinFloat            False "fadd"
aluSpec AluFSub       = singleAlu 32 RBinFloat            False "fsub"
aluSpec AluFMul       = singleAlu 33 RBinFloat            False "fmul"
aluSpec AluFDiv       = singleAlu 34 RBinFloat            False "fdiv"
aluSpec AluFPow       = singleAlu 35 RBinFloat            False "fpow"
aluSpec AluAnd        = singleAlu 36 RBinInt              False "and"
aluSpec AluOr         = singleAlu 37 RBinInt              False "or"
aluSpec AluXor        = singleAlu 38 RBinInt              False "xor"
aluSpec AluShlS       = singleAlu 39 (RBinShift Signed)   False "shl_s"
aluSpec AluShlU       = singleAlu 40 (RBinShift Unsigned) False "shl_u"
aluSpec AluShrS       = singleAlu 41 (RBinShift Signed)   False "shr_s"
aluSpec AluShrU       = singleAlu 42 (RBinShift Unsigned) False "shr_u"
aluSpec AluEq         = singleAlu 43 REqNe                False "eq"
aluSpec AluNe         = singleAlu 44 REqNe                False "ne"
aluSpec AluSLt        = singleAlu 45 (RSignedCmp Signed)  False "slt"
aluSpec AluSLe        = singleAlu 46 (RSignedCmp Signed)  False "sle"
aluSpec AluULt        = singleAlu 47 (RSignedCmp Unsigned) False "ult"
aluSpec AluULe        = singleAlu 48 (RSignedCmp Unsigned) False "ule"
aluSpec AluFEq        = singleAlu 49 RFloatCmp            False "feq"
aluSpec AluFNe        = singleAlu 50 RFloatCmp            False "fne"
aluSpec AluFLt        = singleAlu 51 RFloatCmp            False "flt"
aluSpec AluFLe        = singleAlu 52 RFloatCmp            False "fle"
aluSpec AluMin        = singleAlu 53 RBinIntOrFloat       False "min"
aluSpec AluMax        = singleAlu 54 RBinIntOrFloat       False "max"
aluSpec AluRotl       = singleAlu 55 RBinInt              False "rotl"
aluSpec AluMulHi      = singleAlu 56 RBinInt              False "mul_hi"
aluSpec AluLut4       = singleAlu 57 RLut4                False "lut4"
aluSpec AluExtract    = singleAlu 58 RExtract             False "extract"
aluSpec AluZipLo      = singleAlu 59 RZip                 False "zip_lo"
aluSpec AluZipHi      = singleAlu 60 RZip                 False "zip_hi"
aluSpec AluFma        = singleAlu 61 RFma                 False "fma"
aluSpec (AluLop3 imm) = MkAluSpec 62 RLop3 False ("lop3_" ++ show imm) (WireImm imm) (\neq => void (neq Refl))
aluSpec AluPrmt       = singleAlu 63 RPrmt                False "prmt"
aluSpec AluInsert     = singleAlu 64 RInsert              False "insert"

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
  AluTruncatedLop3 == AluTruncatedLop3 = True
  AluInvalidCode a == AluInvalidCode b = a == b
  _                == _                = False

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
aluOpName a = (aluSpec a).name

public export
Show AluOp where
  show = aluOpName

public export
aluRequiresNonZero : AluOp -> Bool
aluRequiresNonZero a = (aluSpec a).nonZero

public export
aluArity : AluOp -> Nat
aluArity a = ruleArity (aluSpec a).rule

||| Data-driven unary ALU typing relation indexed by `aluSpec`.
public export
data AluUnaryTyping : AluOp -> Ty -> Ty -> Type where
  AUTInt   : (op : AluOp) -> {auto 0 ok : (aluSpec op).rule = RUnInt} ->
             AluUnaryTyping op (TInt w s) (TInt w s)
  AUTNot   : AluUnaryTyping AluNot TBool TBool
  AUTFloat : (op : AluOp) -> {auto 0 ok : (aluSpec op).rule = RUnFloat} ->
             {auto 0 flt : IsArithFloat t} -> AluUnaryTyping op t t
  AUTSplat : {auto 0 pos : n > 0 = True} -> {auto 0 sc : IsPrimScalar el} ->
             AluUnaryTyping AluSplat el (TVec n el)

||| Data-driven binary ALU typing relation indexed by `aluSpec`.
public export
data AluBinTyping : AluOp -> Ty -> Ty -> Ty -> Type where
  ABTInt           : (op : AluOp) -> {auto 0 ok : (aluSpec op).rule = RBinInt} ->
                     AluBinTyping op (TInt w s) (TInt w s) (TInt w s)
  ABTIntOrFloatInt : (op : AluOp) -> {auto 0 ok : (aluSpec op).rule = RBinIntOrFloat} ->
                     AluBinTyping op (TInt w s) (TInt w s) (TInt w s)
  ABTIntOrFloatFlt : (op : AluOp) -> {auto 0 ok : (aluSpec op).rule = RBinIntOrFloat} ->
                     {auto 0 flt : IsArithFloat t} -> AluBinTyping op t t t
  ABTShift         : (op : AluOp) -> (sgn : Signedness) ->
                     {auto 0 ok : (aluSpec op).rule = RBinShift sgn} ->
                     AluBinTyping op (TInt w sgn) (TInt w sgn) (TInt w sgn)
  ABTFloat         : (op : AluOp) -> {auto 0 ok : (aluSpec op).rule = RBinFloat} ->
                     {auto 0 flt : IsArithFloat t} -> AluBinTyping op t t t
  ABTEqNeInt       : (op : AluOp) -> {auto 0 ok : (aluSpec op).rule = REqNe} ->
                     AluBinTyping op (TInt w s) (TInt w s) TBool
  ABTEqNeBool      : (op : AluOp) -> {auto 0 ok : (aluSpec op).rule = REqNe} ->
                     AluBinTyping op TBool TBool TBool
  ABTEqNeChar      : (op : AluOp) -> {auto 0 ok : (aluSpec op).rule = REqNe} ->
                     AluBinTyping op TChar TChar TBool
  ABTEqNeFin       : (op : AluOp) -> {auto 0 ok : (aluSpec op).rule = REqNe} ->
                     {auto 0 valid : ValidFinBound b} -> AluBinTyping op (TFin b) (TFin b) TBool
  ABTSignedCmp     : (op : AluOp) -> (sgn : Signedness) ->
                     {auto 0 ok : (aluSpec op).rule = RSignedCmp sgn} ->
                     AluBinTyping op (TInt w sgn) (TInt w sgn) TBool
  ABTFloatCmp      : (op : AluOp) -> {auto 0 ok : (aluSpec op).rule = RFloatCmp} ->
                     {auto 0 flt : IsArithFloat t} -> AluBinTyping op t t TBool
  ABTLut4          : {wTbl, wDst : Width} -> {auto 0 okIdx : widthBits wIdx <= widthBits wTbl = True} ->
                     {auto 0 okDst : widthBits wDst <= widthBits wTbl = True} ->
                     AluBinTyping AluLut4 (TInt wIdx sIdx) (TInt wTbl sTbl) (TInt wDst sDst)
  ABTExtract       : {auto 0 pos : n > 0 = True} -> {auto 0 sc : IsPrimScalar el} ->
                     AluBinTyping AluExtract (TVec n el) (TInt w s) el
  ABTZip           : (op : AluOp) -> {auto 0 ok : (aluSpec op).rule = RZip} ->
                     {auto 0 pos : n > 0 = True} -> {auto 0 sc : IsPrimScalar el} ->
                     AluBinTyping op (TVec n el) (TVec n el) (TVec n el)

||| Data-driven guarded division/remainder ALU typing relation indexed by `aluSpec`.
public export
data AluDivTyping : AluOp -> Ty -> Type where
  ADTDiv : (op : AluOp) -> (sgn : Signedness) ->
           {auto 0 ok : (aluSpec op).rule = RBinDiv sgn} ->
           AluDivTyping op (TInt w sgn)

||| Data-driven ternary ALU typing relation.
public export
data AluTernaryTyping : AluOp -> Ty -> Ty -> Ty -> Ty -> Type where
  ATTFma    : {auto 0 flt : IsArithFloat t} -> AluTernaryTyping AluFma t t t t
  ATTLop3   : AluTernaryTyping (AluLop3 imm) (TInt w s) (TInt w s) (TInt w s) (TInt w s)
  ATTPrmt   : AluTernaryTyping AluPrmt (TInt W32 s) (TInt W32 s) (TInt W32 s) (TInt W32 s)
  ATTInsert : {auto 0 pos : n > 0 = True} -> {auto 0 sc : IsPrimScalar el} -> AluTernaryTyping AluInsert (TVec n el) el (TInt w s) (TVec n el)

||| Single authoritative ALU typing relation unifying unary, binary, guarded-div,
||| and ternary ALU ops; both `Typed` and `Arena.verifyFn` derive from this.
public export
data AluTyping : AluOp -> List Ty -> Ty -> Type where
  ATUnary   : AluUnaryTyping op a r -> AluTyping op [a] r
  ATBin     : AluBinTyping op a b r -> AluTyping op [a, b] r
  ATDiv     : AluDivTyping op a -> AluTyping op [a, a] a
  ATTernary : AluTernaryTyping op a b c r -> AluTyping op [a, b, c] r

public export
decideSameInt1 : (args : List Ty) -> (res : Ty) ->
                 ({w : Width} -> {s : Signedness} -> AluTyping op [TInt w s] (TInt w s)) ->
                 Maybe (AluTyping op args res)
decideSameInt1 [TInt w1 s1] (TInt w2 s2) ctor =
  case (decEqWidth w1 w2, decEqSignedness s1 s2) of
    (Yes Refl, Yes Refl) => Just ctor
    _                    => Nothing
decideSameInt1 _ _ _ = Nothing

public export
matchSameInt2 : {0 op : AluOp} -> {0 w1, w2, w3 : Width} -> {0 s1, s2, s3 : Signedness} ->
                Dec (w1 = w2) -> Dec (w1 = w3) -> Dec (s1 = s2) -> Dec (s1 = s3) ->
                AluTyping op [TInt w1 s1, TInt w1 s1] (TInt w1 s1) ->
                Maybe (AluTyping op [TInt w1 s1, TInt w2 s2] (TInt w3 s3))
matchSameInt2 (Yes Refl) (Yes Refl) (Yes Refl) (Yes Refl) ctor = Just ctor
matchSameInt2 _ _ _ _ _ = Nothing

public export
decideSameInt2 : (args : List Ty) -> (res : Ty) ->
                 ({w : Width} -> {s : Signedness} -> AluTyping op [TInt w s, TInt w s] (TInt w s)) ->
                 Maybe (AluTyping op args res)
decideSameInt2 [TInt w1 s1, TInt w2 s2] (TInt w3 s3) ctor =
  matchSameInt2 (decEqWidth w1 w2) (decEqWidth w1 w3) (decEqSignedness s1 s2) (decEqSignedness s1 s3) (ctor {w = w1} {s = s1})
decideSameInt2 _ _ _ = Nothing

public export
matchSigned2 : {0 op : AluOp} -> {0 w1, w2, w3 : Width} -> {0 s1, s2, s3, sgn : Signedness} ->
               Dec (w1 = w2) -> Dec (w1 = w3) ->
               Dec (s1 = sgn) -> Dec (s2 = sgn) -> Dec (s3 = sgn) ->
               AluTyping op [TInt w1 sgn, TInt w1 sgn] (TInt w1 sgn) ->
               Maybe (AluTyping op [TInt w1 s1, TInt w2 s2] (TInt w3 s3))
matchSigned2 (Yes Refl) (Yes Refl) (Yes Refl) (Yes Refl) (Yes Refl) ctor = Just ctor
matchSigned2 _ _ _ _ _ _ = Nothing

public export
decideSigned2 : (sgn : Signedness) -> (args : List Ty) -> (res : Ty) ->
                ({w : Width} -> AluTyping op [TInt w sgn, TInt w sgn] (TInt w sgn)) ->
                Maybe (AluTyping op args res)
decideSigned2 sgn [TInt w1 s1, TInt w2 s2] (TInt w3 s3) ctor =
  matchSigned2 (decEqWidth w1 w2) (decEqWidth w1 w3)
               (decEqSignedness s1 sgn) (decEqSignedness s2 sgn) (decEqSignedness s3 sgn)
               (ctor {w = w1})
decideSigned2 _ _ _ _ = Nothing

public export
decideSameFloat1 : (args : List Ty) -> (res : Ty) ->
                   ({t : Ty} -> {auto 0 flt : IsArithFloat t} -> AluTyping op [t] t) ->
                   Maybe (AluTyping op args res)
decideSameFloat1 [t] r ctor =
  case (decideArithFloat t, decEqTy t r) of
    (Just flt, Yes Refl) => Just (ctor {flt})
    _                    => Nothing
decideSameFloat1 _ _ _ = Nothing

public export
decideSameFloat2 : (args : List Ty) -> (res : Ty) ->
                   ({t : Ty} -> {auto 0 flt : IsArithFloat t} -> AluTyping op [t, t] t) ->
                   Maybe (AluTyping op args res)
decideSameFloat2 [t1, t2] r ctor =
  case (decideArithFloat t1, decEqTy t1 t2, decEqTy t1 r) of
    (Just flt, Yes Refl, Yes Refl) => Just (ctor {flt})
    _ => Nothing
decideSameFloat2 _ _ _ = Nothing

public export
matchZip : {0 n1, n2, n3 : Nat} -> {0 e1, e2, e3 : Ty} -> (op : AluOp) ->
           (0 eq : (aluSpec op).rule = RZip) ->
           Maybe (n1 > 0 = True) -> Dec (n1 = n2) -> Dec (n1 = n3) ->
           Maybe (IsPrimScalar e1) -> Dec (e1 = e2) -> Dec (e1 = e3) ->
           Maybe (AluTyping op [TVec n1 e1, TVec n2 e2] (TVec n3 e3))
matchZip op eq (Just pos) (Yes Refl) (Yes Refl) (Just sc) (Yes Refl) (Yes Refl) =
  Just (ATBin (ABTZip op {ok = eq} {pos} {sc}))
matchZip _ _ _ _ _ _ _ _ = Nothing

public export
matchFma : {0 t1, t2, t3, res : Ty} ->
           Maybe (IsArithFloat t1) -> Dec (t1 = t2) -> Dec (t1 = t3) -> Dec (t1 = res) ->
           Maybe (AluTyping AluFma [t1, t2, t3] res)
matchFma (Just flt) (Yes Refl) (Yes Refl) (Yes Refl) = Just (ATTernary (ATTFma {flt}))
matchFma _ _ _ _ = Nothing

public export
matchLop3 : {0 w1, w2, w3, w4 : Width} -> {0 s1, s2, s3, s4 : Signedness} -> {0 imm : Bits8} ->
            Dec (w1 = w2) -> Dec (w1 = w3) -> Dec (w1 = w4) ->
            Dec (s1 = s2) -> Dec (s1 = s3) -> Dec (s1 = s4) ->
            Maybe (AluTyping (AluLop3 imm) [TInt w1 s1, TInt w2 s2, TInt w3 s3] (TInt w4 s4))
matchLop3 (Yes Refl) (Yes Refl) (Yes Refl) (Yes Refl) (Yes Refl) (Yes Refl) =
  Just (ATTernary (ATTLop3 {imm}))
matchLop3 _ _ _ _ _ _ = Nothing

public export
matchPrmt : {0 s1, s2, s3, s4 : Signedness} ->
            Dec (s1 = s2) -> Dec (s1 = s3) -> Dec (s1 = s4) ->
            Maybe (AluTyping AluPrmt [TInt W32 s1, TInt W32 s2, TInt W32 s3] (TInt W32 s4))
matchPrmt (Yes Refl) (Yes Refl) (Yes Refl) = Just (ATTernary ATTPrmt)
matchPrmt _ _ _ = Nothing

public export
matchInsert : {0 n, n' : Nat} -> {0 el, el', el'' : Ty} -> {0 w : Width} -> {0 s : Signedness} ->
              Maybe (n > 0 = True) -> Maybe (IsPrimScalar el) ->
              Dec (n = n') -> Dec (el = el') -> Dec (el = el'') ->
              Maybe (AluTyping AluInsert [TVec n el, el', TInt w s] (TVec n' el''))
matchInsert (Just pos) (Just sc) (Yes Refl) (Yes Refl) (Yes Refl) =
  Just (ATTernary (ATTInsert {pos} {sc}))
matchInsert _ _ _ _ _ = Nothing

||| Single-source rule-dispatched decision procedure for `AluTyping`.
public export
decideAluByRule : (rl : AluRule) -> (op : AluOp) -> (0 eq : (aluSpec op).rule = rl) ->
                  (args : List Ty) -> (res : Ty) -> Maybe (AluTyping op args res)
decideAluByRule RUnInt op eq args r = decideSameInt1 args r (ATUnary (AUTInt op {ok = eq}))
decideAluByRule RUnBool AluNot _ [TBool] TBool = Just (ATUnary AUTNot)
decideAluByRule RUnFloat op eq args r = decideSameFloat1 args r (ATUnary (AUTFloat op {ok = eq}))
decideAluByRule RSplat AluSplat _ [el] (TVec n el') =
  case (decBoolTrue (n > 0), decidePrimScalar el, decEqTy el el') of
    (Just pos, Just sc, Yes Refl) => Just (ATUnary (AUTSplat {pos} {sc}))
    _                             => Nothing
decideAluByRule RBinInt op eq args r = decideSameInt2 args r (ATBin (ABTInt op {ok = eq}))
decideAluByRule RBinIntOrFloat op eq [TInt w1 s1, TInt w2 s2] (TInt w3 s3) =
  decideSameInt2 [TInt w1 s1, TInt w2 s2] (TInt w3 s3) (ATBin (ABTIntOrFloatInt op {ok = eq}))
decideAluByRule RBinIntOrFloat op eq args r =
  decideSameFloat2 args r (ATBin (ABTIntOrFloatFlt op {ok = eq}))
decideAluByRule (RBinShift sgn) op eq args r = decideSigned2 sgn args r (ATBin (ABTShift op sgn {ok = eq}))
decideAluByRule (RBinDiv sgn) op eq args r = decideSigned2 sgn args r (ATDiv (ADTDiv op sgn {ok = eq}))
decideAluByRule RBinFloat op eq args r = decideSameFloat2 args r (ATBin (ABTFloat op {ok = eq}))
decideAluByRule REqNe op eq [TInt w1 s1, TInt w2 s2] TBool =
  case (decEqWidth w1 w2, decEqSignedness s1 s2) of
    (Yes Refl, Yes Refl) => Just (ATBin (ABTEqNeInt op {ok = eq}))
    _                    => Nothing
decideAluByRule REqNe op eq [TBool, TBool] TBool = Just (ATBin (ABTEqNeBool op {ok = eq}))
decideAluByRule REqNe op eq [TChar, TChar] TBool = Just (ATBin (ABTEqNeChar op {ok = eq}))
decideAluByRule REqNe op eq [TFin b1, TFin b2] TBool =
  case (decEq b1 b2, decBoolTrue (isValidFinBound b1)) of
    (Yes Refl, Just valid) => Just (ATBin (ABTEqNeFin op {ok = eq} {valid}))
    _                      => Nothing
decideAluByRule (RSignedCmp sgn) op eq [TInt w1 s1, TInt w2 s2] TBool =
  case (decEqWidth w1 w2, decEqSignedness s1 sgn, decEqSignedness s2 sgn) of
    (Yes Refl, Yes Refl, Yes Refl) => Just (ATBin (ABTSignedCmp op sgn {ok = eq}))
    _ => Nothing
decideAluByRule RFloatCmp op eq [t1, t2] TBool =
  case (decideArithFloat t1, decEqTy t1 t2) of
    (Just flt, Yes Refl) => Just (ATBin (ABTFloatCmp op {ok = eq} {flt}))
    _ => Nothing
decideAluByRule RLut4 AluLut4 _ [TInt wIdx _, TInt wTbl _] (TInt wDst _) =
  case (decBoolTrue (widthBits wIdx <= widthBits wTbl), decBoolTrue (widthBits wDst <= widthBits wTbl)) of
    (Just okIdx, Just okDst) => Just (ATBin (ABTLut4 {okIdx} {okDst}))
    _ => Nothing
decideAluByRule RExtract AluExtract _ [TVec n el, TInt _ _] res =
  case (decBoolTrue (n > 0), decidePrimScalar el, decEqTy el res) of
    (Just pos, Just sc, Yes Refl) => Just (ATBin (ABTExtract {pos} {sc}))
    _                             => Nothing
decideAluByRule RZip op eq [TVec n1 e1, TVec n2 e2] (TVec n3 e3) =
  matchZip op eq (decBoolTrue (n1 > 0)) (decEq n1 n2) (decEq n1 n3) (decidePrimScalar e1) (decEqTy e1 e2) (decEqTy e1 e3)
decideAluByRule RFma AluFma _ [t1, t2, t3] res =
  matchFma (decideArithFloat t1) (decEqTy t1 t2) (decEqTy t1 t3) (decEqTy t1 res)
decideAluByRule RLop3 (AluLop3 imm) _ [TInt w1 s1, TInt w2 s2, TInt w3 s3] (TInt w4 s4) =
  matchLop3 {imm} (decEqWidth w1 w2) (decEqWidth w1 w3) (decEqWidth w1 w4) (decEqSignedness s1 s2) (decEqSignedness s1 s3) (decEqSignedness s1 s4)
decideAluByRule RPrmt AluPrmt _ [TInt W32 s1, TInt W32 s2, TInt W32 s3] (TInt W32 s4) =
  matchPrmt (decEqSignedness s1 s2) (decEqSignedness s1 s3) (decEqSignedness s1 s4)
decideAluByRule RInsert AluInsert _ [TVec n el, el', TInt w s] (TVec n' el'') =
  matchInsert (decBoolTrue (n > 0)) (decidePrimScalar el) (decEq n n') (decEqTy el el') (decEqTy el el'')
decideAluByRule _ _ _ _ _ = Nothing

public export
decideAluTyping : (op : AluOp) -> (args : List Ty) -> (res : Ty) -> Maybe (AluTyping op args res)
decideAluTyping op args r = decideAluByRule (aluSpec op).rule op Refl args r

||| Boolean view of `AluTyping` derived directly from `decideAluTyping`.
public export
aluTypesOk : AluOp -> List Ty -> Ty -> Bool
aluTypesOk op args res = isJust (decideAluTyping op args res)

public export
0 typedArity : AluTyping op args r -> aluArity op = length args
typedArity (ATUnary (AUTInt op {ok}))         = rewrite ok in Refl
typedArity (ATUnary AUTNot)                    = Refl
typedArity (ATUnary (AUTFloat op {ok}))       = rewrite ok in Refl
typedArity (ATUnary AUTSplat)                  = Refl
typedArity (ATBin (ABTInt op {ok}))           = rewrite ok in Refl
typedArity (ATBin (ABTIntOrFloatInt op {ok})) = rewrite ok in Refl
typedArity (ATBin (ABTIntOrFloatFlt op {ok})) = rewrite ok in Refl
typedArity (ATBin (ABTShift op _ {ok}))       = rewrite ok in Refl
typedArity (ATBin (ABTFloat op {ok}))         = rewrite ok in Refl
typedArity (ATBin (ABTEqNeInt op {ok}))       = rewrite ok in Refl
typedArity (ATBin (ABTEqNeBool op {ok}))      = rewrite ok in Refl
typedArity (ATBin (ABTEqNeChar op {ok}))      = rewrite ok in Refl
typedArity (ATBin (ABTEqNeFin op {ok}))       = rewrite ok in Refl
typedArity (ATBin (ABTSignedCmp op _ {ok}))   = rewrite ok in Refl
typedArity (ATBin (ABTFloatCmp op {ok}))      = rewrite ok in Refl
typedArity (ATBin ABTLut4)                    = Refl
typedArity (ATBin ABTExtract)                 = Refl
typedArity (ATBin (ABTZip op {ok}))           = rewrite ok in Refl
typedArity (ATDiv (ADTDiv op _ {ok}))         = rewrite ok in Refl
typedArity (ATTernary ATTFma)                 = Refl
typedArity (ATTernary ATTLop3)                = Refl
typedArity (ATTernary ATTPrmt)                = Refl
typedArity (ATTernary ATTInsert)              = Refl
