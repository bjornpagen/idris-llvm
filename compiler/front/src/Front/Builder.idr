-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Lower checked primitives and seal synthesized helpers and sum transports.
module Front.Builder

import Core.Context
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Front.Diag
import Front.Lower.Env
import public Front.Lower.Premise
import Front.Prims.Types
import Idris.Snapshot
import UOp.Arena
import public UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types
import public Front.Builder.Signature
import public Front.Builder.Literal
import public Front.Builder.Sequence
import public Front.Builder.Service
import public Front.Builder.Sums
import public Front.Builder.Region

%default total

-- A helper body must be the exact one produced by its recipe.
public export
data UnionArmRecipe = UArmZero | UArmBig | UArmChild FnInfo | UArmFin Ty

public export
data SynthRecipe
  = RListToStr Loc CtorInfo CtorInfo
  | RListUnlines Loc CtorInfo CtorInfo
  | RListJoinByLoop Loc CtorInfo CtorInfo
  | RListJoinBy Loc CtorInfo CtorInfo FnInfo
  | RStrUnpack Loc CtorInfo CtorInfo
  | RStrIsPrefixLoop Loc
  | RStrIsPrefix Loc FnInfo
  | RStrIsSuffixLoop Loc
  | RStrIsSuffix Loc FnInfo
  | RStrCharAt Loc
  | RArrIdx1D Loc CtorInfo Ty
  | RDecEq Loc Ty CtorInfo CtorInfo CtorInfo ClosHandle
  | RFinNarrowBig Loc CrashCause (Maybe Integer) Ty
  | RFinLive Loc Ty
  | RFinCrash Loc Ty
  | RFinStrengthenBound Loc CtorInfo CtorInfo Ty Ty Integer
  | RFinStrengthenDyn Loc CtorInfo CtorInfo Ty
  | RUnionFin Loc (List (CtorInfo, UnionArmRecipe))

public export
boolToInt64 : Loc -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
boolToInt64 loc cond b0 =
  let (c1, b1) = emitConst (CBits W64 Signed 1) b0
      (c0, b2) = emitConst (CBits W64 Signed 0) b1
  in emitWhere loc cond c1 c0 b2

public export
emitIntToChar : Loc -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitIntToChar loc x b = emitCast loc CastNumNarrow TChar x b

public export
emitStrPutPart : Loc -> UOpId -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitStrPutPart loc bld val b0 = case tyOfNode b0 val of
  Just TStr  => append SymStrPutS
  Just TChar => append SymStrPutC
  Just TF64  => append SymStrPutD
  Just TBig  => append SymStrPutB
  Just (TInt _ s) => do
    (w64, b1) <- emitIntConvert loc W64 s val b0
    case s of
      Signed   => emitBuiltin loc SymStrPutI [bld, w64] b1
      Unsigned => emitBuiltin loc SymStrPutU [bld, w64] b1
  _ => Left (refuseAt RefType loc ("cannot format v" ++ show val) "supply a string, character or number")
  where
    append : (sym : BuiltinSym) -> {auto 0 nonService : isServiceSym sym = False} -> Either FrontErr (UOpId, FnBuilder)
    append sym {nonService} = emitBuiltin loc sym {nonService} [bld, val] b0

formatToStr : Loc -> List UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
formatToStr loc pieces b0 = do
  let (bld0, b1) = emitBuilder b0
  (bld1, b2) <- foldlM (\(cur, b), u => emitStrPutPart loc cur u b) (bld0, b1) pieces
  emitBuiltin loc SymStrFreeze [bld1] b2

lowerCastPrim : FC -> PrimType -> PrimType -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
lowerCastPrim fc fromPt toPt x b =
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
    (PCF64, PCBig) => do
      (finX, b1) <- emitGuardVal GuardFinite CrashNonFiniteCast loc x [] b
      emitBuiltin loc SymBigFromDouble [finX] b1
    (PCBig, PCF64)       => emitBuiltin loc SymBigToDouble [x] b
    (PCStr, PCStr)       => Right (x, b)
    (PCInt _ _, PCStr)   => formatToStr loc [x] b
    (PCF64, PCStr)       => formatToStr loc [x] b
    (PCChar, PCStr)      => formatToStr loc [x] b
    (PCBig, PCStr)       => formatToStr loc [x] b
    (PCStr, PCInt w2 s2) => do
      (i64, b1) <- emitBuiltin loc SymStrToInt [x] b
      emitIntConvert loc w2 s2 i64 b1
    (PCStr, PCBig) => emitBuiltin loc SymBigFromStr [x] b
    (PCStr, PCF64) => emitBuiltin loc SymStrToDouble [x] b
    _ => Left (refuse RefPrimitive fc ("unsupported primitive cast from " ++ show fromPt ++ " to " ++ show toPt)
                 "convert through a supported scalar, integer, or string cast")

data CmpDir = CmpEq | CmpLt | CmpLe

pickCmp : AluOp -> AluOp -> AluOp -> CmpDir -> AluOp
pickCmp eq _ _ CmpEq = eq; pickCmp _ lt _ CmpLt = lt; pickCmp _ _ le CmpLe = le

lowerCmpPrim : FC -> CmpDir -> PrimType -> UOpId -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
lowerCmpPrim fc dir pt a bnd b0 =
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
    PCBig   => emitBuiltin (fcToLoc fc) SymBigCmp [a, bnd] b0 >>= uncurry cmpZero
    PCStr   => emitBuiltin (fcToLoc fc) SymStrCmp [a, bnd] b0 >>= uncurry cmpZero
    PCWorld => Left (refuse RefPrimitive fc "cannot compare %World values" "do not compare opaque world tokens")
  where
    cmp : AluOp -> UOpId -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
    cmp op x y b = emitPrimAlu (fcToLoc fc) op TBool [x, y] b >>= uncurry (boolToInt64 (fcToLoc fc))

data PrimSpec
  = PSNumArith PrimType AluOp AluOp (Maybe AluOp) PlainSym
  | PSNumUnary PrimType AluOp (Maybe AluOp) PlainSym
  | PSCmp CmpDir PrimType Bool
  | PSF64Unary AluOp
  | PSF64Bin AluOp
  | PSStr
  | PSCast PrimType PrimType
  | PSEscape Bool

classifyPrimFn : {k : Nat} -> PrimFn k -> PrimSpec
classifyPrimFn (Add pt)      = PSNumArith pt AluAdd AluAdd (Just AluFAdd) (plainSym SymBigAdd)
classifyPrimFn (Sub pt)      = PSNumArith pt AluSub AluSub (Just AluFSub) (plainSym SymBigSub)
classifyPrimFn (Mul pt)      = PSNumArith pt AluMul AluMul (Just AluFMul) (plainSym SymBigMul)
classifyPrimFn (Div pt)      = PSNumArith pt AluEuclidDiv AluUDiv (Just AluFDiv) (plainSym SymBigDiv)
classifyPrimFn (Mod pt)      = PSNumArith pt AluEuclidMod AluURem Nothing (plainSym SymBigMod)
classifyPrimFn (ShiftL pt)   = PSNumArith pt AluShlS AluShlU Nothing (plainSym SymBigShl)
classifyPrimFn (ShiftR pt)   = PSNumArith pt AluShrS AluShrU Nothing (plainSym SymBigShr)
classifyPrimFn (BAnd pt)     = PSNumArith pt AluAnd AluAnd Nothing (plainSym SymBigAnd)
classifyPrimFn (BOr pt)      = PSNumArith pt AluOr AluOr Nothing (plainSym SymBigOr)
classifyPrimFn (BXOr pt)     = PSNumArith pt AluXor AluXor Nothing (plainSym SymBigXor)
classifyPrimFn (Neg pt)      = PSNumUnary pt AluNeg (Just AluFNeg) (plainSym SymBigNeg)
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
    PCBig => do
      (d, st1) <- if aluRequiresNonZero sOp then emitGuardVal GuardNonZero CrashDivisionByZero (fcToLoc fc) b [] st
                                            else Right (b, st)
      emitBuiltin (fcToLoc fc) bigSym.rawSym {nonService = bigSym.nonService} [a, d] st1
    _     => Left (refuse RefPrimitive fc ("unsupported " ++ show pfn ++ " on " ++ show pt) "use numeric types")
  (PSNumUnary pt iOp mFOp bigSym, [a]) => case classifyPrim pt of
    PCInt w s => emitPrimAlu (fcToLoc fc) iOp (TInt w s) [a] st
    PCF64     => maybe (Left (refuse RefPrimitive fc ("unsupported Neg on " ++ show pt) "use numeric types"))
                       (\fop => emitPrimAlu (fcToLoc fc) fop TF64 [a] st) mFOp
    PCBig     => emitBuiltin (fcToLoc fc) bigSym.rawSym {nonService = bigSym.nonService} [a] st
    _         => Left (refuse RefPrimitive fc ("unsupported Neg on " ++ show pt) "use numeric types")
  (PSCmp dir pt swap, [a, b]) => if swap then lowerCmpPrim fc dir pt b a st else lowerCmpPrim fc dir pt a b st
  (PSF64Unary aop, [x])       => emitPrimAlu (fcToLoc fc) aop TF64 [x] st
  (PSF64Bin aop, [a, b])      => emitPrimAlu (fcToLoc fc) aop TF64 [a, b] st
  (PSCast a b, [x])           => lowerCastPrim fc a b x st
  (PSEscape True, _)          => Left (refuse RefEscapeHatch fc "prim__believe_me is forbidden in the strict subset"
                                   "remove believe_me and express the conversion with well-typed values")
  (PSEscape False, _)         => Left (refuse RefEscapeHatch fc "prim__crash is forbidden as a value expression"
                                   "use total definitions or trusted library crash wrappers")
  (PSStr, _) => case (pfn, args) of
    (StrLength, [s]) => emitBuiltin (fcToLoc fc) SymStrLength [s] st
    (StrHead, [s])   => do
      (ne, st1) <- emitGuardVal GuardNonEmpty CrashHeadOfEmptyString (fcToLoc fc) s [] st
      emitBuiltin (fcToLoc fc) SymStrHead [ne] st1
    (StrTail, [s])   => do
      (ne, st1) <- emitGuardVal GuardNonEmpty CrashTailOfEmptyString (fcToLoc fc) s [] st
      emitBuiltin (fcToLoc fc) SymStrTail [ne] st1
    (StrIndex, [s, i]) => do
      (len, st1) <- emitBuiltin (fcToLoc fc) SymStrLength [s] st
      (okI, st2) <- emitGuardVal GuardInBounds CrashStringIndexOutOfRange (fcToLoc fc) i [len] st1
      emitBuiltin (fcToLoc fc) SymStrIndex [s, okI] st2
    (StrCons, [c, s])          => formatToStr (fcToLoc fc) [c, s] st
    (StrAppend, [a, b])        => emitBuiltin (fcToLoc fc) SymStrConcat [a, b] st
    (StrReverse, [s])          => emitBuiltin (fcToLoc fc) SymStrReverse [s] st
    (StrSubstr, [off, len, s]) => emitBuiltin (fcToLoc fc) SymStrSubstr [s, off, len] st
    _ => Left (refuse RefPrimitive fc ("primitive " ++ show pfn ++ " received unexpected arity " ++ show (length args))
                 "ensure primitive calls are fully applied")
  _ => Left (refuse RefPrimitive fc ("primitive " ++ show pfn ++ " received unexpected arity " ++ show (length args))
               "ensure primitive calls are fully applied")

||| Selector for mutable array updates (replaces function field in `HookOp`).
public export
data ArrayMutKind = MutWrite | MutExchange

public export
Eq ArrayMutKind where
  MutWrite == MutWrite = True
  MutExchange == MutExchange = True
  _ == _ = False

||| Closed pure emitter algebra for non-service runtime hooks.
public export
data HookOp
  = OpBuiltin PlainSym
  | OpConst ConstVal
  | OpDirEntryError
  | OpGetChar
  | OpExit
  | OpOsClockValid
  | OpOsClockPart AluOp
  | OpNewArray Ty
  | OpArrayRead
  | OpArrayMut ArrayMutKind
  | OpArraySwap
  | OpNewIORef Ty
  | OpReadIORef
  | OpWriteIORef
  | OpIsNullHandle
  | OpIdentity
  | OpExtent
  | OpBufNew
  | OpBufGet BufScalarKind
  | OpBufSet BufScalarKind
  | OpBufCopy
  | OpBufSetString
  | OpBufGetString
  | OpBufFileIO PlainSym
  | OpNatCmpZero AluOp
  | OpNatMinus
  | OpNatMinMax Bool
  | OpNatCmp CtorInfo CtorInfo CtorInfo
  | OpNatDivMod PlainSym

eqBufScalar : BufScalarKind -> BufScalarKind -> Bool
eqBufScalar BSByte BSByte = True
eqBufScalar BSIntNative BSIntNative = True
eqBufScalar BSDouble BSDouble = True
eqBufScalar (BSBits x) (BSBits y) = x == y
eqBufScalar (BSInt x) (BSInt y) = x == y
eqBufScalar _ _ = False

eqCtorKey : CtorInfo -> CtorInfo -> Bool
eqCtorKey a b = a.ctorSum == b.ctorSum && a.ctorId == b.ctorId && a.ctorName == b.ctorName

public export
Eq HookOp where
  OpBuiltin a == OpBuiltin b = a == b
  OpConst a == OpConst b = a == b
  OpDirEntryError == OpDirEntryError = True
  OpGetChar == OpGetChar = True
  OpExit == OpExit = True
  OpOsClockValid == OpOsClockValid = True
  OpOsClockPart a == OpOsClockPart b = a == b
  OpNewArray a == OpNewArray b = a == b
  OpArrayRead == OpArrayRead = True
  OpArrayMut a == OpArrayMut b = a == b
  OpArraySwap == OpArraySwap = True
  OpNewIORef a == OpNewIORef b = a == b
  OpReadIORef == OpReadIORef = True
  OpWriteIORef == OpWriteIORef = True
  OpIsNullHandle == OpIsNullHandle = True
  OpIdentity == OpIdentity = True
  OpExtent == OpExtent = True
  OpBufNew == OpBufNew = True
  OpBufGet a == OpBufGet b = eqBufScalar a b
  OpBufSet a == OpBufSet b = eqBufScalar a b
  OpBufCopy == OpBufCopy = True
  OpBufSetString == OpBufSetString = True
  OpBufGetString == OpBufGetString = True
  OpBufFileIO a == OpBufFileIO b = a == b
  OpNatCmpZero a == OpNatCmpZero b = a == b
  OpNatMinus == OpNatMinus = True
  OpNatMinMax a == OpNatMinMax b = a == b
  OpNatCmp a1 a2 a3 == OpNatCmp b1 b2 b3 = eqCtorKey a1 b1 && eqCtorKey a2 b2 && eqCtorKey a3 b3
  OpNatDivMod a == OpNatDivMod b = a == b
  _ == _ = False

bufCheckRangeB : Loc -> UOpId -> UOpId -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
bufCheckRangeB loc bu off len b0 = do
  (sz, b1) <- emitExtent loc bu b0
  emitGuardVal GuardInRange CrashByteRangeOutsideBuffer loc off [len, sz] b1

bufCheckFixedB : Loc -> UOpId -> UOpId -> Integer -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
bufCheckFixedB loc bu off nBytes b0 =
  let (cnt, b1) = emitConst (CBits W64 Signed nBytes) b0
  in bufCheckRangeB loc bu off cnt b1

export
emitHookOp : Loc -> HookOp -> List UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitHookOp loc op args b = case (op, args) of
  (OpBuiltin sym, us) => emitBuiltin loc sym.rawSym {nonService = sym.nonService} us b
  (OpConst cv, _) => Right (emitConst cv b)
  (OpDirEntryError, [_]) => emitBuiltin loc SymIoErrno [] b
  (OpGetChar, []) => emitBuiltin loc SymIoGetByte [] b >>= uncurry (emitIntToChar loc)
  (OpExit, [code]) => do
    (okC, b1) <- emitGuardVal GuardFitsByte CrashExitStatusOutOfRange loc code [] b
    (u8, b2) <- emitCast loc CastTrunc (TInt W8 Unsigned) okC b1
    emitBuiltin loc SymExit [u8] b2
  (OpOsClockValid, [clk]) => do
    let (z, ba) = emitConst (CBits W64 Signed 0) b
    (ge, bb) <- emitPrimAlu loc AluSLe TBool [z, clk] ba
    boolToInt64 loc ge bb
  (OpOsClockPart alu, [clk]) => do
    let (bil, ba) = emitConst (CBits W64 Signed 1000000000) b
    (v, bb) <- emitPrimAlu loc alu ti64 [clk, bil] ba
    emitIntConvert loc W64 Unsigned v bb
  (OpNewArray elTy, [len, def]) => emitArrayRepeat loc elTy len def b
  (OpArrayRead, [arr, idx]) => emitArrayAccess loc arr idx ReadSlot b
  (OpArrayMut MutWrite, [arr, idx, val]) => emitArrayAccess loc arr idx (WriteSlot val) b
  (OpArrayMut MutExchange, [arr, idx, val]) => emitArrayAccess loc arr idx (ExchangeSlot val) b
  (OpArraySwap, [arr, i, j]) => emitArrayAccess loc arr i (SwapSlots j) b
  (OpNewIORef elTy, [val]) => emitAllocStmt loc val (TIORef elTy) b
  (OpReadIORef, [ref]) => emitLoadRef loc ref b
  (OpWriteIORef, [ref, val]) => emitStoreRef loc ref val b
  (OpIsNullHandle, [h]) => do
    let (nh, b1) = emitConst (CBits W64 Signed (-1)) b
    (eq, b2) <- emitPrimAlu loc AluEq TBool [h, nh] b1
    boolToInt64 loc eq b2
  (OpIdentity, [x]) => Right (x, b)
  (OpExtent, [bu]) => emitExtent loc bu b
  (OpBufNew, [s]) => emitAllocStmt loc s TBuffer b
  (OpBufGet k, [bu, off]) => do
    let rawTy = case k of BSByte => TInt W8 Unsigned; _ => bufScalarTy k
    (okO, ba) <- bufCheckFixedB loc bu off (cast (bufScalarBytes k)) b
    (val, bb) <- emitLoadBytes loc rawTy bu okO ba
    case k of BSByte => emitIntConvert loc W64 Signed val bb; _ => Right (val, bb)
  (OpBufSet k, [bu, off, vu]) => do
    (okO, ba) <- bufCheckFixedB loc bu off (cast (bufScalarBytes k)) b
    (stV, bb) <- case k of BSByte => emitIntConvert loc W8 Unsigned vu ba; _ => Right (vu, ba)
    emitStoreBytes loc bu okO stV bb
  (OpBufCopy, [su, so, ln, du, dOff]) => do
    (okSo, ba) <- bufCheckRangeB loc su so ln b
    (okDo, bb) <- bufCheckRangeB loc du dOff ln ba
    emitBuiltin loc SymIoBufferCopy [su, okSo, ln, du, okDo] bb
  (OpBufSetString, [bu, off, su]) => do
    (blen, ba) <- emitBuiltin loc SymStrBytesLength [su] b
    (okO, bb) <- bufCheckRangeB loc bu off blen ba
    emitBuiltin loc SymIoBufferSetString [bu, okO, su] bb
  (OpBufGetString, [bu, off, ln]) => do
    (okO, ba) <- bufCheckRangeB loc bu off ln b
    emitBuiltin loc SymIoBufferGetString [bu, okO, ln] ba
  (OpBufFileIO sym, [hu, bu, off, mu]) => do
    (okO, ba) <- bufCheckRangeB loc bu off mu b
    emitBuiltin loc sym.rawSym {nonService = sym.nonService} [hu, bu, okO, mu] ba
  (OpNatCmpZero alu, [x, y]) => natCmpZeroB loc alu x y b
  (OpNatMinus, [x, y]) => do
    (d, b1) <- emitBuiltin loc SymBigSub [x, y] b
    emitBuiltin loc SymNatFromBig [d] b1
  (OpNatMinMax pickMin, [x, y]) => do
    (ord, s1) <- emitBuiltin loc SymBigCmp [x, y] b
    let (z32, s2) = emitConst (CBits W32 Signed 0) s1
    (le, s3) <- emitPrimAlu loc AluSLe TBool [ord, z32] s2
    if pickMin then emitWhere loc le x y s3 else emitWhere loc le y x s3
  (OpNatCmp cLT cEQ cGT, [x, y]) => do
    (ord, s1) <- emitBuiltin loc SymBigCmp [x, y] b
    let (z32, s2) = emitConst (CBits W32 Signed 0) s1
    (isLt, s3) <- emitPrimAlu loc AluSLt TBool [ord, z32] s2
    (isEq, s4) <- emitPrimAlu loc AluEq TBool [ord, z32] s3
    (ltU, s5) <- emitCon loc cLT [] s4
    (eqU, s6) <- emitCon loc cEQ [] s5
    (gtU, s7) <- emitCon loc cGT [] s6
    (eg, s8) <- emitWhere loc isEq eqU gtU s7
    emitWhere loc isLt ltU eg s8
  (OpNatDivMod sym, [x, y]) => do
    (d, s1) <- emitGuardVal GuardNonZero CrashPremiseFalse loc y [] b
    emitBuiltin loc sym.rawSym {nonService = sym.nonService} [x, d] s1
  _ => Left (badOperand loc "hook op operand mismatch")

||| Pure total builder for every deterministic compiler-synthesized helper.
||| `Accounted.DerivedSynth` requires equality with `buildSynthRecipe`, so an
||| unrelated sealed body can never impersonate a synthesized helper.
export
buildSynthRecipe : SynthRecipe -> FnInfo -> Either FrontErr RegionEnd
buildSynthRecipe recipe info =
  let (pIds, b0) = initFnBuilder info in
  case (recipe, pIds) of
    (RListToStr loc _ cCons, [curL, curB]) => do
      (tagU, b1) <- emitTag loc curL b0
      (nilA, b2)  <- switchArmE b1 (yieldB . emitBuiltin loc SymStrFreeze [curB])
      (consA, b3) <- switchArmE b2 (\bb => do
        (hd, bb1) <- emitField loc cCons 0 curL bb
        (tl, bb2) <- emitField loc cCons 1 curL bb1
        (cb', bb3) <- emitStrPutPart loc curB hd bb2
        Right (TailTo info [tl, cb'], bb3))
      (defA, b4)  <- switchArmE b3 (\bc => Right (CrashAt CrashNoClauseMatched loc, bc))
      Right (BranchOn tagU [(0, nilA), (1, consA)] defA, b4)
    (RListUnlines loc _ cCons, [curL, curB]) => do
      (tagU, b1) <- emitTag loc curL b0
      (nilA, b2)  <- switchArmE b1 (yieldB . emitBuiltin loc SymStrFreeze [curB])
      (consA, b3) <- switchArmE b2 (\bb => do
        (hd, bb1) <- emitField loc cCons 0 curL bb
        (tl, bb2) <- emitField loc cCons 1 curL bb1
        (cb1, bb3) <- emitBuiltin loc SymStrPutS [curB, hd] bb2
        let (nl, bb4) = emitConst (CChar '\n') bb3
        (cb2, bb5) <- emitBuiltin loc SymStrPutC [cb1, nl] bb4
        Right (TailTo info [tl, cb2], bb5))
      (defA, b4)  <- switchArmE b3 (\bc => Right (CrashAt CrashNoClauseMatched loc, bc))
      Right (BranchOn tagU [(0, nilA), (1, consA)] defA, b4)
    (RListJoinByLoop loc _ cCons, [sepP, curL, curB]) => do
      (tagU, b1) <- emitTag loc curL b0
      (nilA, b2)  <- switchArmE b1 (yieldB . emitBuiltin loc SymStrFreeze [curB])
      (consA, b3) <- switchArmE b2 (\bb => do
        (hd, bb1) <- emitField loc cCons 0 curL bb
        (tl, bb2) <- emitField loc cCons 1 curL bb1
        (cb1, bb3) <- emitBuiltin loc SymStrPutS [curB, sepP] bb2
        (cb2, bb4) <- emitBuiltin loc SymStrPutS [cb1, hd] bb3
        Right (TailTo info [sepP, tl, cb2], bb4))
      (defA, b4)  <- switchArmE b3 (\bc => Right (CrashAt CrashNoClauseMatched loc, bc))
      Right (BranchOn tagU [(0, nilA), (1, consA)] defA, b4)
    (RListJoinBy loc _ cCons loopInfo, [sepP, curL]) => do
      (tagU, b1) <- emitTag loc curL b0
      (nilA, b2)  <- switchArmE b1 (\ba => let (eU, ba1) = emitConst (CStr "") ba in Right (YieldValue eU, ba1))
      (consA, b3) <- switchArmE b2 (\bb => do
        (hd, bb1) <- emitField loc cCons 0 curL bb
        (tl, bb2) <- emitField loc cCons 1 curL bb1
        let (bld0, bb3) = emitBuilder bb2
        (cb1, bb4) <- emitBuiltin loc SymStrPutS [bld0, hd] bb3
        Right (TailTo loopInfo [sepP, tl, cb1], bb4))
      (defA, b4)  <- switchArmE b3 (\bc => Right (CrashAt CrashNoClauseMatched loc, bc))
      Right (BranchOn tagU [(0, nilA), (1, consA)] defA, b4)
    (RStrUnpack loc cNil cCons, [sP, oP, nP]) => do
      (done, b1) <- emitPrimAlu loc AluSLe TBool [nP, oP] b0
      (doneA, b2) <- switchArmE b1 (yieldB . emitCon loc cNil [])
      (stepA, b3) <- switchArmE b2 (\bb => do
        (ch, bb1) <- emitBuiltin loc SymStrScalarAt [sP, oP] bb
        (st, bb2) <- emitBuiltin loc SymStrScalarBytes [ch] bb1
        (no, bb3) <- emitPrimAlu loc AluAdd ti64 [oP, st] bb2
        (tl, bb4) <- emitCall loc info [sP, no, nP] bb3
        yieldB (emitCon loc cCons [ch, tl] bb4))
      Right (BranchOn done [(1, doneA)] stepA, b3)
    (RStrIsPrefixLoop loc, [pP, sP, oP, nP]) => do
      (done, b1) <- emitPrimAlu loc AluSLe TBool [nP, oP] b0
      (doneA, b2) <- switchArmE b1 (\ba => let (tU, ba1) = emitConst (CBool True) ba in Right (YieldValue tU, ba1))
      (stepA, b3) <- switchArmE b2 (\bb => do
        (cp, bb1) <- emitBuiltin loc SymStrScalarAt [pP, oP] bb
        (cs, bb2) <- emitBuiltin loc SymStrScalarAt [sP, oP] bb1
        (eq, bb3) <- emitPrimAlu loc AluEq TBool [cp, cs] bb2
        (neA, bb4) <- switchArmE bb3 (\bc => let (fU, bc1) = emitConst (CBool False) bc in Right (YieldValue fU, bc1))
        (eqA, bb5) <- switchArmE bb4 (\bd => do
          (st, bd1) <- emitBuiltin loc SymStrScalarBytes [cp] bd
          (no, bd2) <- emitPrimAlu loc AluAdd ti64 [oP, st] bd1
          Right (TailTo info [pP, sP, no, nP], bd2))
        Right (BranchOn eq [(1, eqA)] neA, bb5))
      Right (BranchOn done [(1, doneA)] stepA, b3)
    (RStrIsPrefix loc loopInfo, [pP, sP]) => do
      (pLen, b1) <- emitBuiltin loc SymStrBytesLength [pP] b0
      (sLen, b2) <- emitBuiltin loc SymStrBytesLength [sP] b1
      (fits, b3) <- emitPrimAlu loc AluSLe TBool [pLen, sLen] b2
      (okA, b4) <- switchArmE b3 (\ba => let (z0, ba1) = emitConst (CBits W64 Signed 0) ba in Right (TailTo loopInfo [pP, sP, z0, pLen], ba1))
      (noA, b5) <- switchArmE b4 (\bb => let (fU, bb1) = emitConst (CBool False) bb in Right (YieldValue fU, bb1))
      Right (BranchOn fits [(1, okA)] noA, b5)
    (RStrIsSuffixLoop loc, [pP, sP, pOff, sOff, pLen]) => do
      (done, b1) <- emitPrimAlu loc AluSLe TBool [pLen, pOff] b0
      (doneA, b2) <- switchArmE b1 (\ba => let (tU, ba1) = emitConst (CBool True) ba in Right (YieldValue tU, ba1))
      (stepA, b3) <- switchArmE b2 (\bb => do
        (cp, bb1) <- emitBuiltin loc SymStrScalarAt [pP, pOff] bb
        (cs, bb2) <- emitBuiltin loc SymStrScalarAt [sP, sOff] bb1
        (eq, bb3) <- emitPrimAlu loc AluEq TBool [cp, cs] bb2
        (neA, bb4) <- switchArmE bb3 (\bc => let (fU, bc1) = emitConst (CBool False) bc in Right (YieldValue fU, bc1))
        (eqA, bb5) <- switchArmE bb4 (\bd => do
          let (one, bd1) = emitConst (CBits W64 Signed 1) bd
          (np, bd2) <- emitPrimAlu loc AluAdd ti64 [pOff, one] bd1
          (ns, bd3) <- emitPrimAlu loc AluAdd ti64 [sOff, one] bd2
          Right (TailTo info [pP, sP, np, ns, pLen], bd3))
        Right (BranchOn eq [(1, eqA)] neA, bb5))
      Right (BranchOn done [(1, doneA)] stepA, b3)
    (RStrIsSuffix loc loopInfo, [pP, sP]) => do
      (pBytes, b1) <- emitBuiltin loc SymStrBytesLength [pP] b0
      (sBytes, b2) <- emitBuiltin loc SymStrBytesLength [sP] b1
      (fitsB, b3) <- emitPrimAlu loc AluSLe TBool [pBytes, sBytes] b2
      (noA, b4) <- switchArmE b3 (\ba => let (fU, ba1) = emitConst (CBool False) ba in Right (YieldValue fU, ba1))
      (okA, b5) <- switchArmE b4 (\bb => do
        (pSc, bb1) <- emitBuiltin loc SymStrLength [pP] bb
        (sSc, bb2) <- emitBuiltin loc SymStrLength [sP] bb1
        (sAscii, bb3) <- emitPrimAlu loc AluEq TBool [sBytes, sSc] bb2
        (asciiA, bb4) <- switchArmE bb3 (\bc => do
          (pAscii, bc1) <- emitPrimAlu loc AluEq TBool [pBytes, pSc] bc
          (goA, bc2) <- switchArmE bc1 (\bd => do
            (base, bd1) <- emitPrimAlu loc AluSub ti64 [sBytes, pBytes] bd
            let (z0, bd2) = emitConst (CBits W64 Signed 0) bd1
            Right (TailTo loopInfo [pP, sP, z0, base, pBytes], bd2))
          (failA, bc3) <- switchArmE bc2 (\be => let (fU, be1) = emitConst (CBool False) be in Right (YieldValue fU, be1))
          Right (BranchOn pAscii [(1, goA)] failA, bc3))
        (utf8A, bb5) <- switchArmE bb4 (\bc => do
          (fitsSc, bc1) <- emitPrimAlu loc AluSLe TBool [pSc, sSc] bc
          (cmpA, bc2) <- switchArmE bc1 (\bd => do
            (start, bd1) <- emitPrimAlu loc AluSub ti64 [sSc, pSc] bd
            (tailS, bd2) <- emitBuiltin loc SymStrSubstr [sP, start, pSc] bd1
            (ord, bd3) <- emitBuiltin loc SymStrCmp [tailS, pP] bd2
            let (z32, bd4) = emitConst (CBits W32 Signed 0) bd3
            yieldB (emitPrimAlu loc AluEq TBool [ord, z32] bd4))
          (failA, bc3) <- switchArmE bc2 (\be => let (fU, be1) = emitConst (CBool False) be in Right (YieldValue fU, be1))
          Right (BranchOn fitsSc [(1, cmpA)] failA, bc3))
        Right (BranchOn sAscii [(1, asciiA)] utf8A, bb5))
      Right (BranchOn fitsB [(1, okA)] noA, b5)
    (RStrCharAt loc, [sP, iP]) => do
      (nU, b1)  <- emitBuiltin loc SymStrLength [sP] b0
      (iu, b2)  <- emitCast loc CastBitcast (TInt W64 Unsigned) iP b1
      (nu, b3)  <- emitCast loc CastBitcast (TInt W64 Unsigned) nU b2
      (okB, b4) <- emitPrimAlu loc AluULt TBool [iu, nu] b3
      (okA, b5) <- switchArmE b4 (yieldB . emitBuiltin loc SymStrIndex [sP, iP])
      (noA, b6) <- switchArmE b5 (\ba => let (nul, ba1) = emitConst (CChar '\0') ba in Right (YieldValue nul, ba1))
      Right (BranchOn okB [(1, okA)] noA, b6)
    (RArrIdx1D loc cSto jTy, [arrP, jP]) => do
      (tg, b1) <- emitTag loc arrP b0
      (stoA, b2) <- switchArmE b1 (\ba => do
        (sl, ba1) <- emitField loc cSto 1 arrP ba
        (off, ba2) <- emitFinToI64 loc jP jTy ba1
        (v, ba3) <- emitArrayAccess loc sl off ReadSlot ba2
        Right (YieldValue v, ba3))
      (empA, b3) <- switchArmE b2 (\bb => Right (CrashAt CrashPremiseFalse loc, bb))
      Right (BranchOn tg [(1, stoA)] empA, b3)
    (RDecEq loc argTy cEq cYes cNo noH, [aP, bP]) =>
      let mkYes : FnBuilder -> Either FrontErr (UOpId, FnBuilder)
          mkYes ba = do (r, ba1) <- emitCon loc cEq [] ba; emitCon loc cYes [r] ba1
      in case argTy of
        TUnit => yieldB (mkYes b0)
        _ => do
          (isEq, b1) <- if argTy == TBig then natCmpZeroB loc AluEq aP bP b0 else emitPrimAlu loc AluEq TBool [aP, bP] b0
          (yesA, b2) <- switchArmE b1 (yieldB . mkYes)
          (noA, b3)  <- switchArmE b2 (\bb => do
            (_, bl0) <- enterLambda loc noH [] bb
            (nl, bb2) <- finishBody loc (CrashAt CrashPremiseFalse loc, bl0)
            yieldB (emitCon loc cNo [nl] bb2))
          Right (BranchOn isEq [(1, yesA)] noA, b3)
    (RFinNarrowBig loc cause bound dstTy, [xP]) => emitNarrowFin loc cause xP bound dstTy b0
    (RFinLive loc ty, [lim, val]) => emitLiveFin loc (RequireFin CrashPremiseFalse) lim val ty b0
    (RFinCrash loc _, []) => Right (CrashAt CrashPremiseFalse loc, b0)
    (RFinStrengthenBound loc none some src dst bnd, [x]) => emitStrengthenFin loc none some x src dst bnd b0
    (RFinStrengthenDyn loc none some ty, [n, x]) => emitLiveFin loc (OptionalFin none some) n x ty b0
    (RUnionFin loc armSpecs, [cell]) => do
      (tag, b1) <- emitTag loc cell b0
      (arms, b2) <- buildUnionArms loc cell armSpecs b1
      (defA, b3) <- switchArmE b2 (\bc => Right (CrashAt CrashPremiseFalse loc, bc))
      Right (BranchOn tag arms defA, b3)
    _ => Left (ErrInternal info.mangledName Misfit)
  where
    buildUnionArms : Loc -> UOpId -> List (CtorInfo, UnionArmRecipe) -> FnBuilder ->
                     Either FrontErr (List (Integer, RegionId), FnBuilder)
    buildUnionArms _ _ [] b = Right ([], b)
    buildUnionArms loc cell ((ci, kind) :: rest) b = do
      (armR, b1) <- switchArmE b $ \ba => case kind of
        UArmZero => let (z, ba1) = emitConst (CBig 0) ba in Right (YieldValue z, ba1)
        UArmBig => map (\(u, ba1) => (YieldValue u, ba1)) (emitField loc ci 0 cell ba)
        UArmChild childFn => map (\(u, ba1) => (TailTo childFn [u], ba1)) (emitField loc ci 0 cell ba)
        UArmFin ty => do
          (u, ba1) <- emitField loc ci 0 cell ba
          fv <- emitFinUnwrap loc u ty ba1
          yieldB (emitCast loc CastNumWiden TBig fv.fvRaw fv.fvBuilder)
      (more, b2) <- buildUnionArms loc cell rest b1
      Right ((cast ci.ctorId, armR) :: more, b2)

||| Predicate checking whether `dstCtors` has no live arity-matching image for `sCtor`.
public export
noLiveTransportDst : CtorInfo -> List CtorInfo -> Bool
noLiveTransportDst sCtor =
  all (\dc => not (dc.ctorName == sCtor.ctorName && not dc.isImpossible && length dc.fieldTys == length sCtor.fieldTys))

-- The storage key can omit an index that rules out a tag at this particular
-- endpoint. Only a rigid contradiction in the declared result excludes it.
public export
excludesTag : Term vs -> ClosedTerm -> Bool
excludesTag (Bind _ _ (Pi {}) sc) end = excludesTag sc end
excludesTag ret end = case (unwindApp ret, unwindApp end) of
  ((Ref _ (TyCon _) n, ps), (Ref _ (TyCon _) m, xs)) =>
    n == m && length ps == length xs && any (\(x, p) => rigidConflict (bare x) p) (zip xs ps)
  _ => False

public export
data TransportArmPlan
  = ArmBlocked
  | ArmFields (List (UOpId -> FnBuilder -> Core (Either FrontErr (UOpId, FnBuilder))))

||| Build a synthesized helper recipe and finalize its `BuiltBody`.
export
buildVerifiedRecipe : (info : FnInfo) -> (recipe : SynthRecipe) -> Either FrontErr BuiltBody
buildVerifiedRecipe info recipe = do
  end <- buildSynthRecipe recipe info
  body <- mapFst (ErrInternal (builderFnName (snd end)) . Misbuilt . show) (finishRoot end)
  case decEqFnInfo (bodyInfo body) info of
    No _ => Left (ErrInternal info.mangledName Misfit)
    Yes _ => Right body

||| Build a sum-transport helper function, verifying constructor sums,
||| arities, and transported field types.
export
buildSumTransport : (loc : Loc) -> (fnI : FnInfo) ->
                    (srcInfo, dstInfo : SumInfo) ->
                    ((sCtor, dCtor : CtorInfo) -> Core (Either FrontErr TransportArmPlan)) ->
                    Core (Either FrontErr BuiltBody)
buildSumTransport loc fnI srcInfo dstInfo planArm =
  case (decEqParamList fnI.paramTys [(TSum srcInfo.sumId, Owned)],
        decEqTy fnI.retTy (TSum dstInfo.sumId)) of
    (Yes _, Yes _) => case initFnBuilder fnI of
      ([srcP], b0) => case emitTag loc srcP b0 of
        Left err => pure (Left err)
        Right (tagU, b1) => do
          Right (arms, b2) <- buildArms srcP srcInfo.ctors b1
            | Left err => pure (Left err)
          case finishSubRegion (CrashAt CrashPremiseFalse loc, enterArm b2) of
            Left err => pure (Left (ErrInternal (builderFnName b2) (Misbuilt (show err))))
            Right (defR, b3) => case finishRoot (BranchOn tagU arms defR, b3) of
              Left err => pure (Left (ErrInternal (builderFnName b3) (Misbuilt (show err))))
              Right body => case (decEqFnInfo (bodyInfo body) fnI,
                                  decEqParamList (bodyInfo body).paramTys [(TSum srcInfo.sumId, Owned)],
                                  decEqTy (bodyInfo body).retTy (TSum dstInfo.sumId)) of
                (Yes _, Yes _, Yes _) => pure (Right body)
                _ => pure (Left (ErrInternal fnI.mangledName Misfit))
      _ => pure (Left (ErrInternal fnI.mangledName Misfit))
    _ => pure (Left (ErrInternal fnI.mangledName Misfit))
  where
    closeDead : FnBuilder -> Core (Either FrontErr (RegionId, FnBuilder))
    closeDead b = pure $ case finishSubRegion (CrashAt CrashPremiseFalse loc, enterArm b) of
      Left err => Left (ErrInternal (builderFnName b) (Misbuilt (show err)))
      Right ok => Right ok

    buildFields : UOpId -> CtorInfo -> Nat -> List Ty ->
                  List (UOpId -> FnBuilder -> Core (Either FrontErr (UOpId, FnBuilder))) ->
                  FnBuilder -> Core (Either FrontErr (List UOpId, FnBuilder))
    buildFields _ _ _ [] [] b = pure (Right ([], b))
    buildFields srcP sCtor i (dTy :: dTys) (coerce :: cs) b = do
      Right (fU, b1) <- pure (emitField loc sCtor i srcP b) | Left err => pure (Left err)
      Right (fU', b2) <- coerce fU b1 | Left err => pure (Left err)
      True <- pure (tyOfNode b2 fU' == Just dTy && builderFn b2 == builderFn b1)
        | False => pure (Left (refuseAt RefType loc "transported field failed type or function identity check"
                                 "report this internal sum transport mismatch"))
      Right (fs, b3) <- buildFields srcP sCtor (S i) dTys cs b2 | Left err => pure (Left err)
      pure (Right (fU' :: fs, b3))
    buildFields _ _ _ _ _ _ =
      pure (Left (refuseAt RefType loc "destination constructor mismatched during sum transport"
                    "report this internal sum transport mismatch"))

    buildArm : UOpId -> CtorInfo -> FnBuilder -> Core (Either FrontErr (RegionId, FnBuilder))
    buildArm srcP sCtor b =
      if sCtor.ctorSum /= srcInfo.sumId then
        pure (Left (refuseAt RefType loc "source constructor sum mismatch during transport"
                      "report this internal sum transport mismatch"))
      else if sCtor.isImpossible then closeDead b
      else case find (\dc => dc.ctorName == sCtor.ctorName && not dc.isImpossible && length dc.fieldTys == length sCtor.fieldTys) dstInfo.ctors of
        Nothing => if noLiveTransportDst sCtor dstInfo.ctors
                     then closeDead b
                     else pure (Left (ErrInternal (show sCtor.ctorName) Misfit))
        Just dCtor => do
          Right plan <- planArm sCtor dCtor | Left err => pure (Left err)
          case plan of
            ArmBlocked => closeDead b
            ArmFields coercers =>
              if dCtor.ctorSum /= dstInfo.sumId || dCtor.isImpossible || length dCtor.fieldTys /= length sCtor.fieldTys then
                pure (Left (refuseAt RefType loc "destination constructor mismatched during sum transport"
                              "report this internal sum transport mismatch"))
              else do
                Right (fUids, bF) <- buildFields srcP sCtor 0 dCtor.fieldTys coercers (enterArm b)
                  | Left err => pure (Left err)
                Right (u, bC) <- pure (emitCon loc dCtor fUids bF) | Left err => pure (Left err)
                pure $ case finishSubRegion (YieldValue u, bC) of
                  Left err => Left (ErrInternal (builderFnName bC) (Misbuilt (show err)))
                  Right ok => Right ok

    buildArms : UOpId -> List CtorInfo -> FnBuilder -> Core (Either FrontErr (List (Integer, RegionId), FnBuilder))
    buildArms _ [] b = pure (Right ([], b))
    buildArms srcP (sc :: rest) b = do
      Right (rgnId, b1) <- buildArm srcP sc b | Left err => pure (Left err)
      Right (more, b2) <- buildArms srcP rest b1 | Left err => pure (Left err)
      pure (Right ((cast sc.ctorId, rgnId) :: more, b2))
