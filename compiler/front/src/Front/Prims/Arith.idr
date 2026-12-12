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

||| Derive a frontend `RtSym` from the single-source `UOp.ExtSym.BuiltinSym` table,
||| lowering `THandle` results to signed 64-bit integers (`ti64`) to match `Front`'s
||| `Ptr`/`AnyPtr` representation.
public export
rtBuiltin : BuiltinSym -> RtSym
rtBuiltin bs =
  let s = builtinExtSym bs
      r = case s.ret of THandle => ti64; other => other
  in MkRtSym s.symId s.name r

||| Emit a canonical runtime call from its closed `BuiltinSym` identifier.
public export
emitBuiltin : BuiltinSym -> List UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitBuiltin bs = emitRt (rtBuiltin bs)

public export
boolToInt64 : UOpId -> FnBuilder -> (UOpId, FnBuilder)
boolToInt64 cond b0 =
  let (c1, b1) = emitConst (CBits W64 Signed 1) b0
      (c0, b2) = emitConst (CBits W64 Signed 0) b1
  in emitWhere ti64 cond c1 c0 b2

cmpZeroI32 : AluOp -> UOpId -> FnBuilder -> (UOpId, FnBuilder)
cmpZeroI32 op cmpVal b0 =
  let (z, b1) = emitConst (CBits W32 Signed 0) b0
      (cond, b2) = emitAluBin op TBool cmpVal z b1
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
  let u32Ty = TInt W32 Unsigned
      (w64, b1)   = emitIntConvert w s W64 Unsigned x b0
      (loMax, b2) = emitConst (CBits W64 Unsigned 0xD7FF) b1
      (hiMin, b3) = emitConst (CBits W64 Unsigned 0xE000) b2
      (hiMax, b4) = emitConst (CBits W64 Unsigned 0x10FFFF) b3
      (c1, b5)    = emitAluBin AluULe TBool w64 loMax b4
      (c2, b6)    = emitAluBin AluULe TBool hiMin w64 b5
      (c3, b7)    = emitAluBin AluULe TBool w64 hiMax b6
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
      let (finX, b1) = emitGuardVal GuardFinite CrashNonFiniteCast loc TF64 x [] b
      in Right (emitCast (case s2 of Signed => CastFPToSI; Unsigned => CastFPToUI) (TInt w2 s2) finX b1)
    (PCInt _ _, PCBig)         => Right (emitCast CastNumWiden TBig x b)
    (PCBig, PCInt w2 s2)       => Right (emitCast CastNumNarrow (TInt w2 s2) x b)
    (PCInt w s, PCChar)        => Right (emitIntToChar w s x b)
    (PCChar, PCInt w2 s2)      => let (u32, b1) = emitCast CastBitcast (TInt W32 Unsigned) x b in Right (emitIntConvert W32 Unsigned w2 s2 u32 b1)
    (PCChar, PCBig)            => let (u32, b1) = emitCast CastBitcast (TInt W32 Unsigned) x b in Right (emitCast CastNumWiden TBig u32 b1)
    (PCBig, PCChar)            => let (i64, b1) = emitCast CastNumNarrow ti64 x b in Right (emitIntToChar W64 Signed i64 b1)
    (PCF64, PCBig)             => let (finX, b1) = emitGuardVal GuardFinite CrashNonFiniteCast loc TF64 x [] b
                                  in Right (emitBuiltin SymBigFromDouble [finX] b1)
    (PCBig, PCF64)             => Right (emitBuiltin SymBigToDouble [x] b)
    (PCStr, PCStr)             => Right (x, b)
    (PCInt w s, PCStr)         => Right (formatToStr [(x, TInt w s)] b)
    (PCF64, PCStr)             => Right (formatToStr [(x, TF64)] b)
    (PCChar, PCStr)            => Right (formatToStr [(x, TChar)] b)
    (PCBig, PCStr)             => Right (formatToStr [(x, TBig)] b)
    (PCStr, PCInt w2 s2)       => let (i64, b1) = emitBuiltin SymStrToInt [x] b
                                  in Right (emitIntConvert W64 Signed w2 s2 i64 b1)
    (PCStr, PCBig)             => Right (emitBuiltin SymBigFromStr [x] b)
    (PCStr, PCF64)             => Right (emitBuiltin SymStrToDouble [x] b)
    _ => Left (refuse RefPrimitive fc ("unsupported primitive cast from " ++ show fromPt ++ " to " ++ show toPt)
                 "convert through a supported scalar, integer, or string cast")

data CmpDir = CmpEq | CmpLt | CmpLe

pickCmp : AluOp -> AluOp -> AluOp -> CmpDir -> AluOp
pickCmp eq _ _ CmpEq = eq; pickCmp _ lt _ CmpLt = lt; pickCmp _ _ le CmpLe = le

lowerCmp : FC -> CmpDir -> PrimType -> UOpId -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
lowerCmp fc dir pt a bnd b0 =
  let signedOp = pickCmp AluEq AluSLt AluSLe dir in
  case classifyPrim pt of
    PCInt _ Signed   => let (c, b1) = emitAluBin signedOp TBool a bnd b0 in Right (boolToInt64 c b1)
    PCInt _ Unsigned => let (c, b1) = emitAluBin (pickCmp AluEq AluULt AluULe dir) TBool a bnd b0 in Right (boolToInt64 c b1)
    PCF64            => let (c, b1) = emitAluBin (pickCmp AluFEq AluFLt AluFLe dir) TBool a bnd b0 in Right (boolToInt64 c b1)
    PCChar => case dir of
      CmpEq => let (c, b1) = emitAluBin AluEq TBool a bnd b0 in Right (boolToInt64 c b1)
      _     => let (ua, b1) = emitCast CastBitcast (TInt W32 Unsigned) a b0
                   (ub, b2) = emitCast CastBitcast (TInt W32 Unsigned) bnd b1
                   (c, b3)  = emitAluBin (pickCmp AluEq AluULt AluULe dir) TBool ua ub b2
               in Right (boolToInt64 c b3)
    PCBig   => let (ord, b1) = emitCoreExt symBigCmp [a, bnd] b0 in Right (cmpZeroI32 signedOp ord b1)
    PCStr   => let (ord, b1) = emitBuiltin SymStrCmp [a, bnd] b0 in Right (cmpZeroI32 signedOp ord b1)
    PCWorld => Left (refuse RefPrimitive fc "cannot compare %World values" "do not compare opaque world tokens")

-- Descriptor classifying every numeric/math/string `PrimFn` once so `primArgTys`
-- and `lowerPrimValue` share one single source of truth.
data PrimSpec
  = PSNumArith PrimType AluOp AluOp (Maybe AluOp) BuiltinSym Bool
  | PSNumUnary PrimType AluOp (Maybe AluOp) BuiltinSym
  | PSCmp CmpDir PrimType Bool
  | PSF64Unary AluOp
  | PSF64Bin AluOp
  | PSStr
  | PSCast PrimType PrimType
  | PSEscape Bool

classifyPrimFn : {k : Nat} -> PrimFn k -> PrimSpec
classifyPrimFn (Add pt)      = PSNumArith pt AluAdd AluAdd (Just AluFAdd) SymBigAdd False
classifyPrimFn (Sub pt)      = PSNumArith pt AluSub AluSub (Just AluFSub) SymBigSub False
classifyPrimFn (Mul pt)      = PSNumArith pt AluMul AluMul (Just AluFMul) SymBigMul False
classifyPrimFn (Div pt)      = PSNumArith pt AluEuclidDiv AluUDiv (Just AluFDiv) SymBigDiv True
classifyPrimFn (Mod pt)      = PSNumArith pt AluEuclidMod AluURem Nothing SymBigMod True
classifyPrimFn (ShiftL pt)   = PSNumArith pt AluShlS AluShlU Nothing SymBigShl False
classifyPrimFn (ShiftR pt)   = PSNumArith pt AluShrS AluShrU Nothing SymBigShr False
classifyPrimFn (BAnd pt)     = PSNumArith pt AluAnd AluAnd Nothing SymBigAnd False
classifyPrimFn (BOr pt)      = PSNumArith pt AluOr AluOr Nothing SymBigOr False
classifyPrimFn (BXOr pt)     = PSNumArith pt AluXor AluXor Nothing SymBigXor False
classifyPrimFn (Neg pt)      = PSNumUnary pt AluNeg (Just AluFNeg) SymBigNeg
classifyPrimFn (LT pt)       = PSCmp CmpLt pt False; classifyPrimFn (LTE pt) = PSCmp CmpLe pt False
classifyPrimFn (EQ pt)       = PSCmp CmpEq pt False; classifyPrimFn (GT pt)  = PSCmp CmpLt pt True
classifyPrimFn (GTE pt)      = PSCmp CmpLe pt True
classifyPrimFn DoubleExp     = PSF64Unary AluExp;    classifyPrimFn DoubleLog     = PSF64Unary AluLog
classifyPrimFn DoublePow     = PSF64Bin AluFPow;     classifyPrimFn DoubleSin     = PSF64Unary AluSin
classifyPrimFn DoubleCos     = PSF64Unary AluCos;    classifyPrimFn DoubleTan     = PSF64Unary AluTan
classifyPrimFn DoubleASin    = PSF64Unary AluASin;   classifyPrimFn DoubleACos    = PSF64Unary AluACos
classifyPrimFn DoubleATan    = PSF64Unary AluATan;   classifyPrimFn DoubleSqrt    = PSF64Unary AluSqrt
classifyPrimFn DoubleFloor   = PSF64Unary AluFloor;  classifyPrimFn DoubleCeiling = PSF64Unary AluCeil
classifyPrimFn (Cast a b)    = PSCast a b;           classifyPrimFn BelieveMe     = PSEscape True
classifyPrimFn Crash         = PSEscape False;       classifyPrimFn _             = PSStr

public export
primArgTys : {k : Nat} -> PrimFn k -> List Ty
primArgTys StrIndex  = [TStr, ti64];      primArgTys StrCons   = [TChar, TStr]
primArgTys StrAppend = [TStr, TStr];      primArgTys StrSubstr = [ti64, ti64, TStr]
primArgTys pfn = case classifyPrimFn pfn of
  PSNumArith pt _ _ _ _ _ => let t = primTypeToTy pt in [t, t]
  PSNumUnary pt _ _ _     => [primTypeToTy pt]
  PSCmp _ pt _            => let t = primTypeToTy pt in [t, t]
  PSF64Unary _            => [TF64]
  PSF64Bin _              => [TF64, TF64]
  PSStr                   => [TStr]
  PSCast a _              => [primTypeToTy a]
  PSEscape _              => []

||| Lower a fully-applied Idris `PrimFn` given its runtime UOp operands.
public export
lowerPrimValue : FC -> {arity : Nat} -> PrimFn arity -> List UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
lowerPrimValue fc pfn args st = case (classifyPrimFn pfn, args) of
  (PSNumArith pt sOp uOp mFOp bigSym guardNz, [a, b]) => case classifyPrim pt of
    PCInt w s =>
      let op = case s of Signed => sOp; Unsigned => uOp
          (rhs, st1) = if guardNz then emitGuardVal GuardNonZero CrashDivisionByZero (fcToLoc fc) (TInt w s) b [] st else (b, st)
      in Right (emitAluBin op (TInt w s) a rhs st1)
    PCF64 => maybe (Left (refuse RefPrimitive fc ("unsupported " ++ show pfn ++ " on " ++ show pt) "use integral types"))
                   (\fop => Right (emitAluBin fop TF64 a b st)) mFOp
    PCBig => Right (emitBuiltin bigSym [a, b] st)
    _     => Left (refuse RefPrimitive fc ("unsupported " ++ show pfn ++ " on " ++ show pt) "use numeric types")
  (PSNumUnary pt iOp mFOp bigSym, [a]) => case classifyPrim pt of
    PCInt w s => Right (emitAluUnary iOp (TInt w s) a st)
    PCF64     => maybe (Left (refuse RefPrimitive fc ("unsupported Neg on " ++ show pt) "use numeric types"))
                       (\fop => Right (emitAluUnary fop TF64 a st)) mFOp
    PCBig     => Right (emitBuiltin bigSym [a] st)
    _         => Left (refuse RefPrimitive fc ("unsupported Neg on " ++ show pt) "use numeric types")
  (PSCmp dir pt swap, [a, b]) => if swap then lowerCmp fc dir pt b a st else lowerCmp fc dir pt a b st
  (PSF64Unary aop, [x])       => Right (emitAluUnary aop TF64 x st)
  (PSF64Bin aop, [a, b])      => Right (emitAluBin aop TF64 a b st)
  (PSCast a b, [x])           => lowerCast fc a b x st
  (PSEscape True, _)          => Left (refuse RefEscapeHatch fc "prim__believe_me is forbidden in the strict subset"
                                   "remove believe_me and express the conversion with well-typed values")
  (PSEscape False, _)         => Left (refuse RefEscapeHatch fc "prim__crash is forbidden as a value expression"
                                   "use total definitions or trusted library crash wrappers")
  (PSStr, _) => case (pfn, args) of
    (StrLength, [s]) => Right (emitCoreExt symStrLength [s] st)
    (StrHead, [s])   => let (ne, st1) = emitGuardVal GuardNonEmpty CrashHeadOfEmptyString (fcToLoc fc) TStr s [] st
                        in Right (emitBuiltin SymStrHead [ne] st1)
    (StrTail, [s])   => let (ne, st1) = emitGuardVal GuardNonEmpty CrashTailOfEmptyString (fcToLoc fc) TStr s [] st
                        in Right (emitBuiltin SymStrTail [ne] st1)
    (StrIndex, [s, i]) =>
      let (len, st1) = emitCoreExt symStrLength [s] st
          (okI, st2) = emitGuardVal GuardInBounds CrashStringIndexOutOfRange (fcToLoc fc) ti64 i [len] st1
      in Right (emitBuiltin SymStrIndex [s, okI] st2)
    (StrCons, [c, s])          => Right (formatToStr [(c, TChar), (s, TStr)] st)
    (StrAppend, [a, b])        => Right (emitCoreExt symStrConcat [a, b] st)
    (StrReverse, [s])          => Right (emitBuiltin SymStrReverse [s] st)
    (StrSubstr, [off, len, s]) => Right (emitBuiltin SymStrSubstr [s, off, len] st)
    _ => Left (refuse RefPrimitive fc ("primitive " ++ show pfn ++ " received unexpected arity " ++ show (length args))
                 "ensure primitive calls are fully applied")
  _ => Left (refuse RefPrimitive fc ("primitive " ++ show pfn ++ " received unexpected arity " ++ show (length args))
               "ensure primitive calls are fully applied")
