-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Primitive arithmetic, comparison, string, and numeric-cast lowering.
module Front.Prims.Arith

import Core.FC
import Core.TT.Primitive
import Data.List
import Front.Builder
import Front.Diag
import Front.Prims.Types
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types

%default total

public export
rtBigSub, rtBigMul, rtBigPred, rtStrCmp, rtIoGetByte, rtStrScalarAt, rtStrDropBytes : RtSym
rtBigSub       = MkRtSym 16 "idris_rt_big_sub"        TBig
rtBigMul       = MkRtSym 17 "idris_rt_big_mul"        TBig
rtBigPred      = MkRtSym 47 "idris_rt_big_pred"       TBig
rtStrCmp       = MkRtSym 34 "idris_rt_str_cmp"        (TInt W32 Signed)
rtIoGetByte    = MkRtSym 38 "idris_rt_io_get_byte"    (TInt W32 Signed)
rtStrScalarAt  = MkRtSym 49 "idris_rt_str_scalar_at"  TChar
rtStrDropBytes = MkRtSym 50 "idris_rt_str_drop_bytes" TStr

public export
boolToInt64 : UOpId -> FnBuilder -> (UOpId, FnBuilder)
boolToInt64 cond b0 =
  let (c1, b1) = emitConst (CBits W64 Signed 1) b0
      (c0, b2) = emitConst (CBits W64 Signed 0) b1
  in emitWhere (TInt W64 Signed) cond c1 c0 b2

cmpZeroI32 : AluOp -> UOpId -> FnBuilder -> (UOpId, FnBuilder)
cmpZeroI32 op cmpVal b0 =
  let (z, b1) = emitConst (CBits W32 Signed 0) b0; (cond, b2) = emitAlu op TBool [cmpVal, z] b1
  in boolToInt64 cond b2

public export
emitIntConvert : Width -> Signedness -> Width -> Signedness -> UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitIntConvert w1 s1 w2 s2 x b =
  if w1 == w2 then if s1 == s2 then (x, b) else emitCast CastBitcast (TInt w2 s2) x b
  else if widthBits w1 < widthBits w2 then emitCast (case s1 of Signed => CastSExt; Unsigned => CastZExt) (TInt w2 s2) x b
  else emitCast CastTrunc (TInt w2 s2) x b

public export
emitIntToChar : Width -> Signedness -> UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitIntToChar w s x b0 =
  let u64Ty = TInt W64 Unsigned
      u32Ty = TInt W32 Unsigned
      (w64, b1)   = emitIntConvert w s W64 Unsigned x b0
      (loMax, b2) = emitConst (CBits W64 Unsigned 0xD7FF) b1
      (hiMin, b3) = emitConst (CBits W64 Unsigned 0xE000) b2
      (hiMax, b4) = emitConst (CBits W64 Unsigned 0x10FFFF) b3
      (c1, b5)    = emitAlu AluULe TBool [w64, loMax] b4
      (c2, b6)    = emitAlu AluULe TBool [hiMin, w64] b5
      (c3, b7)    = emitAlu AluULe TBool [w64, hiMax] b6
      (cT, b8)    = emitConst (CBool True) b7
      (cF, b9)    = emitConst (CBool False) b8
      (hi, b10)   = emitWhere TBool c2 c3 cF b9
      (ok, b11)   = emitWhere TBool c1 cT hi b10
      (u32, b12)  = emitCast CastTrunc u32Ty w64 b11
      (z32, b13)  = emitConst (CBits W32 Unsigned 0) b12
      (sel, b14)  = emitWhere u32Ty ok u32 z32 b13
  in emitCast CastBitcast TChar sel b14

public export
emitStrPutPart : UOpId -> (UOpId, Ty) -> FnBuilder -> (UOpId, FnBuilder)
emitStrPutPart bld (val, TStr)  b0 = emitCoreExt symStrPutS [bld, val] b0
emitStrPutPart bld (val, TChar) b0 = emitCoreExt symStrPutC [bld, val] b0
emitStrPutPart bld (val, TF64)  b0 = emitCoreExt symStrPutD [bld, val] b0
emitStrPutPart bld (val, TBig)  b0 = emitCoreExt symStrPutB [bld, val] b0
emitStrPutPart bld (val, TInt w Signed) b0 =
  let (w64, b1) = emitIntConvert w Signed W64 Signed val b0
  in emitCoreExt symStrPutI [bld, w64] b1
emitStrPutPart bld (val, TInt w Unsigned) b0 =
  let (w64, b1) = emitIntConvert w Unsigned W64 Unsigned val b0
  in emitCoreExt symStrPutU [bld, w64] b1
emitStrPutPart bld (val, _) b0 = emitCoreExt symStrPutS [bld, val] b0

public export
formatToStr : List (UOpId, Ty) -> FnBuilder -> (UOpId, FnBuilder)
formatToStr pieces b0 =
  let (bld0, b1) = emitConst CEmptyBuilder b0
      (bld1, b2) = go bld0 pieces b1
  in emitCoreExt symStrFreeze [bld1] b2
  where
    go : UOpId -> List (UOpId, Ty) -> FnBuilder -> (UOpId, FnBuilder)
    go cur []        st = (cur, st)
    go cur (p :: ps) st = let (nxt, st1) = emitStrPutPart cur p st in go nxt ps st1

lowerCast : FC -> PrimType -> PrimType -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
lowerCast fc fromPt toPt x b =
  let loc = fcToLoc fc in
  case (classifyPrim fromPt, classifyPrim toPt) of
    (PCInt w1 s1, PCInt w2 s2) => Right (emitIntConvert w1 s1 w2 s2 x b)
    (PCInt _ s, PCF64)         => Right (emitCast (case s of Signed => CastSIToFP; Unsigned => CastUIToFP) TF64 x b)
    (PCF64, PCInt w2 s2)       =>
      let (finX, b1) = emitGuard GuardFinite CrashNonFiniteCast loc TF64 [x] b
      in Right (emitCast (case s2 of Signed => CastFPToSI; Unsigned => CastFPToUI) (TInt w2 s2) finX b1)
    (PCInt _ _, PCBig)         => Right (emitCast CastNumWiden TBig x b)
    (PCBig, PCInt w2 s2)       => Right (emitCast CastNumNarrow (TInt w2 s2) x b)
    (PCInt w s, PCChar)        => Right (emitIntToChar w s x b)
    (PCChar, PCInt w2 s2)      => let (u32, b1) = emitCast CastBitcast (TInt W32 Unsigned) x b in Right (emitIntConvert W32 Unsigned w2 s2 u32 b1)
    (PCChar, PCBig)            => let (u32, b1) = emitCast CastBitcast (TInt W32 Unsigned) x b in Right (emitCast CastNumWiden TBig u32 b1)
    (PCBig, PCChar)            => let (i64, b1) = emitCast CastNumNarrow (TInt W64 Signed) x b in Right (emitIntToChar W64 Signed i64 b1)
    (PCF64, PCBig)             => let (finX, b1) = emitGuard GuardFinite CrashNonFiniteCast loc TF64 [x] b
                                  in Right (emitRt (MkRtSym 26 "idris_rt_big_from_double" TBig) [finX] b1)
    (PCBig, PCF64)             => Right (emitRt (MkRtSym 27 "idris_rt_big_to_double" TF64) [x] b)
    (PCStr, PCStr)             => Right (x, b)
    (PCInt w s, PCStr)         => Right (formatToStr [(x, TInt w s)] b)
    (PCF64, PCStr)             => Right (formatToStr [(x, TF64)] b)
    (PCChar, PCStr)            => Right (formatToStr [(x, TChar)] b)
    (PCBig, PCStr)             => Right (formatToStr [(x, TBig)] b)
    (PCStr, PCInt w2 s2)       => let (i64, b1) = emitRt (MkRtSym 35 "idris_rt_str_to_int" (TInt W64 Signed)) [x] b
                                  in Right (emitIntConvert W64 Signed w2 s2 i64 b1)
    (PCStr, PCBig)             => Right (emitRt (MkRtSym 28 "idris_rt_big_from_str" TBig) [x] b)
    (PCStr, PCF64)             => Right (emitRt (MkRtSym 36 "idris_rt_str_to_double" TF64) [x] b)
    _ => Left (refuse RefPrimitive fc ("unsupported primitive cast from " ++ show fromPt ++ " to " ++ show toPt)
                 "convert through a supported scalar, integer, or string cast")

data CmpDir = CmpEq | CmpLt | CmpLe

pickCmp : AluOp -> AluOp -> AluOp -> CmpDir -> AluOp
pickCmp eq _ _ CmpEq = eq; pickCmp _ lt _ CmpLt = lt; pickCmp _ _ le CmpLe = le

lowerCmp : FC -> CmpDir -> PrimType -> UOpId -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
lowerCmp fc dir pt a bnd b0 =
  let signedOp = pickCmp AluEq AluSLt AluSLe dir in
  case classifyPrim pt of
    PCInt _ Signed   => let (c, b1) = emitAlu signedOp TBool [a, bnd] b0 in Right (boolToInt64 c b1)
    PCInt _ Unsigned => let (c, b1) = emitAlu (pickCmp AluEq AluULt AluULe dir) TBool [a, bnd] b0 in Right (boolToInt64 c b1)
    PCF64            => let (c, b1) = emitAlu (pickCmp AluFEq AluFLt AluFLe dir) TBool [a, bnd] b0 in Right (boolToInt64 c b1)
    PCChar => case dir of
      CmpEq => let (c, b1) = emitAlu AluEq TBool [a, bnd] b0 in Right (boolToInt64 c b1)
      _     => let (ua, b1) = emitCast CastBitcast (TInt W32 Unsigned) a b0
                   (ub, b2) = emitCast CastBitcast (TInt W32 Unsigned) bnd b1
                   (c, b3)  = emitAlu (pickCmp AluEq AluULt AluULe dir) TBool [ua, ub] b2
               in Right (boolToInt64 c b3)
    PCBig   => let (ord, b1) = emitCoreExt symBigCmp [a, bnd] b0 in Right (cmpZeroI32 signedOp ord b1)
    PCStr   => let (ord, b1) = emitRt rtStrCmp [a, bnd] b0 in Right (cmpZeroI32 signedOp ord b1)
    PCWorld => Left (refuse RefPrimitive fc "cannot compare %World values" "do not compare opaque world tokens")

-- Descriptor classifying every numeric/math/string `PrimFn` once so `primArgTys`
-- and `lowerPrimValue` share one single source of truth.
data PrimSpec
  = PSNumArith PrimType AluOp AluOp (Maybe AluOp) RtSym Bool
  | PSNumUnary PrimType AluOp (Maybe AluOp) RtSym
  | PSCmp CmpDir PrimType Bool
  | PSF64Alu AluOp Nat
  | PSStr
  | PSCast PrimType PrimType
  | PSEscape Bool

classifyPrimFn : {k : Nat} -> PrimFn k -> PrimSpec
classifyPrimFn (Add pt)      = PSNumArith pt AluAdd AluAdd (Just AluFAdd) (rtFromExt symBigAdd) False
classifyPrimFn (Sub pt)      = PSNumArith pt AluSub AluSub (Just AluFSub) rtBigSub False
classifyPrimFn (Mul pt)      = PSNumArith pt AluMul AluMul (Just AluFMul) rtBigMul False
classifyPrimFn (Div pt)      = PSNumArith pt AluEuclidDiv AluUDiv (Just AluFDiv) (MkRtSym 18 "idris_rt_big_div" TBig) True
classifyPrimFn (Mod pt)      = PSNumArith pt AluEuclidMod AluURem Nothing (MkRtSym 19 "idris_rt_big_mod" TBig) True
classifyPrimFn (ShiftL pt)   = PSNumArith pt AluShlS AluShlU Nothing (MkRtSym 24 "idris_rt_big_shl" TBig) False
classifyPrimFn (ShiftR pt)   = PSNumArith pt AluShrS AluShrU Nothing (MkRtSym 25 "idris_rt_big_shr" TBig) False
classifyPrimFn (BAnd pt)     = PSNumArith pt AluAnd AluAnd Nothing (MkRtSym 21 "idris_rt_big_and" TBig) False
classifyPrimFn (BOr pt)      = PSNumArith pt AluOr AluOr Nothing (MkRtSym 22 "idris_rt_big_or" TBig) False
classifyPrimFn (BXOr pt)     = PSNumArith pt AluXor AluXor Nothing (MkRtSym 23 "idris_rt_big_xor" TBig) False
classifyPrimFn (Neg pt)      = PSNumUnary pt AluNeg (Just AluFNeg) (MkRtSym 20 "idris_rt_big_neg" TBig)
classifyPrimFn (LT pt)       = PSCmp CmpLt pt False; classifyPrimFn (LTE pt) = PSCmp CmpLe pt False
classifyPrimFn (EQ pt)       = PSCmp CmpEq pt False; classifyPrimFn (GT pt)  = PSCmp CmpLt pt True
classifyPrimFn (GTE pt)      = PSCmp CmpLe pt True
classifyPrimFn DoubleExp     = PSF64Alu AluExp 1;   classifyPrimFn DoubleLog     = PSF64Alu AluLog 1
classifyPrimFn DoublePow     = PSF64Alu AluFPow 2;  classifyPrimFn DoubleSin     = PSF64Alu AluSin 1
classifyPrimFn DoubleCos     = PSF64Alu AluCos 1;   classifyPrimFn DoubleTan     = PSF64Alu AluTan 1
classifyPrimFn DoubleASin    = PSF64Alu AluASin 1;  classifyPrimFn DoubleACos    = PSF64Alu AluACos 1
classifyPrimFn DoubleATan    = PSF64Alu AluATan 1;  classifyPrimFn DoubleSqrt    = PSF64Alu AluSqrt 1
classifyPrimFn DoubleFloor   = PSF64Alu AluFloor 1; classifyPrimFn DoubleCeiling = PSF64Alu AluCeil 1
classifyPrimFn (Cast a b)    = PSCast a b;          classifyPrimFn BelieveMe     = PSEscape True
classifyPrimFn Crash         = PSEscape False;      classifyPrimFn _             = PSStr

public export
primArgTys : {k : Nat} -> PrimFn k -> List Ty
primArgTys StrIndex  = [TStr, TInt W64 Signed]; primArgTys StrCons   = [TChar, TStr]
primArgTys StrAppend = [TStr, TStr];            primArgTys StrSubstr = [TInt W64 Signed, TInt W64 Signed, TStr]
primArgTys pfn = case classifyPrimFn pfn of
  PSNumArith pt _ _ _ _ _ => let t = primTypeToTy pt in [t, t]
  PSNumUnary pt _ _ _     => [primTypeToTy pt]
  PSCmp _ pt _            => let t = primTypeToTy pt in [t, t]
  PSF64Alu _ ar           => replicate ar TF64
  PSStr                   => [TStr]
  PSCast a _              => [primTypeToTy a]
  PSEscape _              => []

||| Lower a fully-applied Idris `PrimFn` given its runtime UOp operands.
public export
lowerPrimValue : FC -> {arity : Nat} -> PrimFn arity -> List UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
lowerPrimValue fc pfn args st = case (classifyPrimFn pfn, args) of
  (PSNumArith pt sOp uOp mFOp bigExt guardNz, [a, b]) => case classifyPrim pt of
    PCInt w s =>
      let op = case s of Signed => sOp; Unsigned => uOp
          (rhs, st1) = if guardNz then emitGuard GuardNonZero CrashDivisionByZero (fcToLoc fc) (TInt w s) [b] st else (b, st)
      in Right (emitAlu op (TInt w s) [a, rhs] st1)
    PCF64 => maybe (Left (refuse RefPrimitive fc ("unsupported " ++ show pfn ++ " on " ++ show pt) "use integral types"))
                   (\fop => Right (emitAlu fop TF64 [a, b] st)) mFOp
    PCBig => Right (emitRt bigExt [a, b] st)
    _     => Left (refuse RefPrimitive fc ("unsupported " ++ show pfn ++ " on " ++ show pt) "use numeric types")
  (PSNumUnary pt iOp mFOp bigExt, [a]) => case classifyPrim pt of
    PCInt w s => Right (emitAlu iOp (TInt w s) [a] st)
    PCF64     => maybe (Left (refuse RefPrimitive fc ("unsupported Neg on " ++ show pt) "use numeric types"))
                       (\fop => Right (emitAlu fop TF64 [a] st)) mFOp
    PCBig     => Right (emitRt bigExt [a] st)
    _         => Left (refuse RefPrimitive fc ("unsupported Neg on " ++ show pt) "use numeric types")
  (PSCmp dir pt swap, [a, b]) => if swap then lowerCmp fc dir pt b a st else lowerCmp fc dir pt a b st
  (PSF64Alu aop _, xs)        => Right (emitAlu aop TF64 xs st)
  (PSCast a b, [x])           => lowerCast fc a b x st
  (PSEscape True, _)          => Left (refuse RefEscapeHatch fc "prim__believe_me is forbidden in the strict subset"
                                   "remove believe_me and express the conversion with well-typed values")
  (PSEscape False, _)         => Left (refuse RefEscapeHatch fc "prim__crash is forbidden as a value expression"
                                   "use total definitions or trusted library crash wrappers")
  (PSStr, _) => case (pfn, args) of
    (StrLength, [s]) => Right (emitCoreExt symStrLength [s] st)
    (StrHead, [s])   => let (ne, st1) = emitGuard GuardNonEmpty CrashHeadOfEmptyString (fcToLoc fc) TStr [s] st
                        in Right (emitRt (MkRtSym 29 "idris_rt_str_head" TChar) [ne] st1)
    (StrTail, [s])   => let (ne, st1) = emitGuard GuardNonEmpty CrashTailOfEmptyString (fcToLoc fc) TStr [s] st
                        in Right (emitRt (MkRtSym 30 "idris_rt_str_tail" TStr) [ne] st1)
    (StrIndex, [s, i]) =>
      let (len, st1) = emitCoreExt symStrLength [s] st
          (okI, st2) = emitGuard GuardInBounds CrashStringIndexOutOfRange (fcToLoc fc) (TInt W64 Signed) [i, len] st1
      in Right (emitRt (MkRtSym 31 "idris_rt_str_index" TChar) [s, okI] st2)
    (StrCons, [c, s])          => Right (formatToStr [(c, TChar), (s, TStr)] st)
    (StrAppend, [a, b])        => Right (emitCoreExt symStrConcat [a, b] st)
    (StrReverse, [s])          => Right (emitRt (MkRtSym 32 "idris_rt_str_reverse" TStr) [s] st)
    (StrSubstr, [off, len, s]) => Right (emitRt (MkRtSym 33 "idris_rt_str_substr" TStr) [s, off, len] st)
    _ => Left (refuse RefPrimitive fc ("primitive " ++ show pfn ++ " received unexpected arity " ++ show (length args))
                 "ensure primitive calls are fully applied")
  _ => Left (refuse RefPrimitive fc ("primitive " ++ show pfn ++ " received unexpected arity " ++ show (length args))
               "ensure primitive calls are fully applied")
