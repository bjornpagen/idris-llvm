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
boolToInt64 : Loc -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
boolToInt64 loc cond b0 =
  let (c1, b1) = emitConst (CBits W64 Signed 1) b0
      (c0, b2) = emitConst (CBits W64 Signed 0) b1
  in emitWhere loc cond c1 c0 b2

public export
emitIntToChar : Loc -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitIntToChar loc x b0 = do
  (w64, b1) <- emitIntConvert loc W64 Unsigned x b0
  let (loMax, b2) = emitConst (CBits W64 Unsigned 0xD7FF) b1
      (hiMin, b3) = emitConst (CBits W64 Unsigned 0xE000) b2
      (hiMax, b4) = emitConst (CBits W64 Unsigned 0x10FFFF) b3
  (c1, b5) <- emitPrimAlu loc AluULe TBool [w64, loMax] b4
  (c2, b6) <- emitPrimAlu loc AluULe TBool [hiMin, w64] b5
  (c3, b7) <- emitPrimAlu loc AluULe TBool [w64, hiMax] b6
  let (cT, b8) = emitConst (CBool True) b7
      (cF, b9) = emitConst (CBool False) b8
  (hi, b10) <- emitWhere loc c2 c3 cF b9
  (ok, b11) <- emitWhere loc c1 cT hi b10
  (u32, b12) <- emitCast loc CastTrunc (TInt W32 Unsigned) w64 b11
  let (z32, b13) = emitConst (CBits W32 Unsigned 0) b12
  (sel, b14) <- emitWhere loc ok u32 z32 b13
  emitCast loc CastBitcast TChar sel b14

public export
emitStrPutPart : Loc -> UOpId -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitStrPutPart loc bld val b0 = case tyOfNode b0 val of
  Just TStr  => append symStrPutS
  Just TChar => append symStrPutC
  Just TF64  => append symStrPutD
  Just TBig  => append symStrPutB
  Just (TInt _ s) => do
    (w64, b1) <- emitIntConvert loc W64 s val b0
    Right (emitCoreExt (case s of Signed => symStrPutI; Unsigned => symStrPutU) [bld, w64] b1)
  _ => Left (ErrDiag (MkDiag RefType ("cannot format v" ++ show val) loc "supply a string, character or number"))
  where
    append : ExtSym -> Either FrontErr (UOpId, FnBuilder)
    append sym = Right (emitCoreExt sym [bld, val] b0)

formatToStr : Loc -> List UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
formatToStr loc pieces b0 = do
  let (bld0, b1) = emitConst CEmptyBuilder b0
  (bld1, b2) <- foldlM (\(cur, b), u => emitStrPutPart loc cur u b) (bld0, b1) pieces
  Right (emitCoreExt symStrFreeze [bld1] b2)

lowerCast : FC -> PrimType -> PrimType -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
lowerCast fc fromPt toPt x b =
  let loc = fcToLoc fc in
  case (classifyPrim fromPt, classifyPrim toPt) of
    (PCInt _ _, PCInt w s) => emitIntConvert loc w s x b
    (PCInt _ s, PCF64)     => emitCast loc (case s of Signed => CastSIToFP; Unsigned => CastUIToFP) TF64 x b
    (PCF64, PCInt w s)     => emitCast loc (case s of Signed => CastFPToSI; Unsigned => CastFPToUI) (TInt w s) x b
    (PCInt _ _, PCBig)     => emitCast loc CastNumWiden TBig x b
    (PCBig, PCInt w s)     => emitCast loc CastNumNarrow (TInt w s) x b
    (PCInt _ _, PCChar)    => emitIntToChar loc x b
    (PCChar, PCInt w s)    => do
      (u32, b1) <- emitCast loc CastBitcast (TInt W32 Unsigned) x b
      emitIntConvert loc w s u32 b1
    (PCChar, PCBig) => do
      (u32, b1) <- emitCast loc CastBitcast (TInt W32 Unsigned) x b
      emitCast loc CastNumWiden TBig u32 b1
    (PCBig, PCChar) => do
      (i64, b1) <- emitCast loc CastNumNarrow ti64 x b
      emitIntToChar loc i64 b1
    (PCF64, PCBig)             => do
      (finX, b1) <- emitGuardVal GuardFinite CrashNonFiniteCast loc x [] b
      Right (emitBuiltin SymBigFromDouble [finX] b1)
    (PCBig, PCF64)             => Right (emitBuiltin SymBigToDouble [x] b)
    (PCStr, PCStr)             => Right (x, b)
    (PCInt _ _, PCStr)         => formatToStr loc [x] b
    (PCF64, PCStr)             => formatToStr loc [x] b
    (PCChar, PCStr)            => formatToStr loc [x] b
    (PCBig, PCStr)             => formatToStr loc [x] b
    (PCStr, PCInt w2 s2)       => let (i64, b1) = emitBuiltin SymStrToInt [x] b
                                  in emitIntConvert loc w2 s2 i64 b1
    (PCStr, PCBig)             => Right (emitBuiltin SymBigFromStr [x] b)
    (PCStr, PCF64)             => Right (emitBuiltin SymStrToDouble [x] b)
    _ => Left (refuse RefPrimitive fc ("unsupported primitive cast from " ++ show fromPt ++ " to " ++ show toPt)
                 "convert through a supported scalar, integer, or string cast")

data CmpDir = CmpEq | CmpLt | CmpLe

pickCmp : AluOp -> AluOp -> AluOp -> CmpDir -> AluOp
pickCmp eq _ _ CmpEq = eq; pickCmp _ lt _ CmpLt = lt; pickCmp _ _ le CmpLe = le

lowerCmp : FC -> CmpDir -> PrimType -> UOpId -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
lowerCmp fc dir pt a bnd b0 =
  let signedOp = pickCmp AluEq AluSLt AluSLe dir
      unsignedOp = pickCmp AluEq AluULt AluULe dir
      cmpZero = \ord, st => let (z, st1) = emitConst (CBits W32 Signed 0) st in cmp signedOp ord z st1 in
  case classifyPrim pt of
    PCInt _ Signed   => cmp signedOp a bnd b0
    PCInt _ Unsigned => cmp unsignedOp a bnd b0
    PCF64            => cmp (pickCmp AluFEq AluFLt AluFLe dir) a bnd b0
    PCChar => case dir of
      CmpEq => cmp AluEq a bnd b0
      _     => do
        (ua, b1) <- emitCast (fcToLoc fc) CastBitcast (TInt W32 Unsigned) a b0
        (ub, b2) <- emitCast (fcToLoc fc) CastBitcast (TInt W32 Unsigned) bnd b1
        cmp unsignedOp ua ub b2
    PCBig   => let (ord, b1) = emitCoreExt symBigCmp [a, bnd] b0 in cmpZero ord b1
    PCStr   => let (ord, b1) = emitBuiltin SymStrCmp [a, bnd] b0 in cmpZero ord b1
    PCWorld => Left (refuse RefPrimitive fc "cannot compare %World values" "do not compare opaque world tokens")
  where
    cmp : AluOp -> UOpId -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
    cmp op x y b = do
      (c, next) <- emitPrimAlu (fcToLoc fc) op TBool [x, y] b
      boolToInt64 (fcToLoc fc) c next

-- Descriptor classifying every numeric/math/string `PrimFn` once so `primArgTys`
-- and `lowerPrimValue` share one single source of truth.
data PrimSpec
  = PSNumArith PrimType AluOp AluOp (Maybe AluOp) BuiltinSym
  | PSNumUnary PrimType AluOp (Maybe AluOp) BuiltinSym
  | PSCmp CmpDir PrimType Bool
  | PSF64Unary AluOp
  | PSF64Bin AluOp
  | PSStr
  | PSCast PrimType PrimType
  | PSEscape Bool

classifyPrimFn : {k : Nat} -> PrimFn k -> PrimSpec
classifyPrimFn (Add pt)      = PSNumArith pt AluAdd AluAdd (Just AluFAdd) SymBigAdd
classifyPrimFn (Sub pt)      = PSNumArith pt AluSub AluSub (Just AluFSub) SymBigSub
classifyPrimFn (Mul pt)      = PSNumArith pt AluMul AluMul (Just AluFMul) SymBigMul
classifyPrimFn (Div pt)      = PSNumArith pt AluEuclidDiv AluUDiv (Just AluFDiv) SymBigDiv
classifyPrimFn (Mod pt)      = PSNumArith pt AluEuclidMod AluURem Nothing SymBigMod
classifyPrimFn (ShiftL pt)   = PSNumArith pt AluShlS AluShlU Nothing SymBigShl
classifyPrimFn (ShiftR pt)   = PSNumArith pt AluShrS AluShrU Nothing SymBigShr
classifyPrimFn (BAnd pt)     = PSNumArith pt AluAnd AluAnd Nothing SymBigAnd
classifyPrimFn (BOr pt)      = PSNumArith pt AluOr AluOr Nothing SymBigOr
classifyPrimFn (BXOr pt)     = PSNumArith pt AluXor AluXor Nothing SymBigXor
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
  PSNumArith pt _ _ _ _   => let t = primTypeToTy pt in [t, t]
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
  (PSNumArith pt sOp uOp mFOp bigSym, [a, b]) => case classifyPrim pt of
    PCInt w s =>
      emitPrimAlu (fcToLoc fc) (case s of Signed => sOp; Unsigned => uOp) (TInt w s) [a, b] st
    PCF64 => maybe (Left (refuse RefPrimitive fc ("unsupported " ++ show pfn ++ " on " ++ show pt) "use integral types"))
                   (\fop => emitPrimAlu (fcToLoc fc) fop TF64 [a, b] st) mFOp
    PCBig => Right (emitBuiltin bigSym [a, b] st)
    _     => Left (refuse RefPrimitive fc ("unsupported " ++ show pfn ++ " on " ++ show pt) "use numeric types")
  (PSNumUnary pt iOp mFOp bigSym, [a]) => case classifyPrim pt of
    PCInt w s => emitPrimAlu (fcToLoc fc) iOp (TInt w s) [a] st
    PCF64     => maybe (Left (refuse RefPrimitive fc ("unsupported Neg on " ++ show pt) "use numeric types"))
                       (\fop => emitPrimAlu (fcToLoc fc) fop TF64 [a] st) mFOp
    PCBig     => Right (emitBuiltin bigSym [a] st)
    _         => Left (refuse RefPrimitive fc ("unsupported Neg on " ++ show pt) "use numeric types")
  (PSCmp dir pt swap, [a, b]) => if swap then lowerCmp fc dir pt b a st else lowerCmp fc dir pt a b st
  (PSF64Unary aop, [x])       => emitPrimAlu (fcToLoc fc) aop TF64 [x] st
  (PSF64Bin aop, [a, b])      => emitPrimAlu (fcToLoc fc) aop TF64 [a, b] st
  (PSCast a b, [x])           => lowerCast fc a b x st
  (PSEscape True, _)          => Left (refuse RefEscapeHatch fc "prim__believe_me is forbidden in the strict subset"
                                   "remove believe_me and express the conversion with well-typed values")
  (PSEscape False, _)         => Left (refuse RefEscapeHatch fc "prim__crash is forbidden as a value expression"
                                   "use total definitions or trusted library crash wrappers")
  (PSStr, _) => case (pfn, args) of
    (StrLength, [s]) => Right (emitCoreExt symStrLength [s] st)
    (StrHead, [s])   => do
      (ne, st1) <- emitGuardVal GuardNonEmpty CrashHeadOfEmptyString (fcToLoc fc) s [] st
      Right (emitBuiltin SymStrHead [ne] st1)
    (StrTail, [s])   => do
      (ne, st1) <- emitGuardVal GuardNonEmpty CrashTailOfEmptyString (fcToLoc fc) s [] st
      Right (emitBuiltin SymStrTail [ne] st1)
    (StrIndex, [s, i]) => do
      let (len, st1) = emitCoreExt symStrLength [s] st
      (okI, st2) <- emitGuardVal GuardInBounds CrashStringIndexOutOfRange (fcToLoc fc) i [len] st1
      Right (emitBuiltin SymStrIndex [s, okI] st2)
    (StrCons, [c, s])          => formatToStr (fcToLoc fc) [c, s] st
    (StrAppend, [a, b])        => Right (emitCoreExt symStrConcat [a, b] st)
    (StrReverse, [s])          => Right (emitBuiltin SymStrReverse [s] st)
    (StrSubstr, [off, len, s]) => Right (emitBuiltin SymStrSubstr [s, off, len] st)
    _ => Left (refuse RefPrimitive fc ("primitive " ++ show pfn ++ " received unexpected arity " ++ show (length args))
                 "ensure primitive calls are fully applied")
  _ => Left (refuse RefPrimitive fc ("primitive " ++ show pfn ++ " received unexpected arity " ++ show (length args))
               "ensure primitive calls are fully applied")
