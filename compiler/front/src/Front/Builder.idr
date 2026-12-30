-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Lower checked primitives onto the 14-symbol kernel and sealed `idris_rt.r2i`,
||| and build sum transports.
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
import UOp.Literal
import UOp.Op
import UOp.Types
import public Front.Builder.Signature
import public Front.Builder.Literal
import public Front.Builder.Sequence
import public Front.Builder.Service
import public Front.Builder.Sums
import public Front.Builder.Region

%default total

emitRt : RustRegistry -> Loc -> String -> List UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitRt reg loc sym = emitRuntime loc reg sym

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
  Just TStr  => emitBuiltin loc SymStrPutS [bld, val] b0
  Just TChar => emitBuiltin loc SymStrPutC [bld, val] b0
  Just TF64  => emitBuiltin loc SymStrPutD [bld, val] b0
  Just TBig  => emitBuiltin loc SymStrPutB [bld, val] b0
  Just (TInt _ s) => do
    (w64, b1) <- emitIntConvert loc W64 s val b0
    case s of
      Signed   => emitBuiltin loc SymStrPutI [bld, w64] b1
      Unsigned => emitBuiltin loc SymStrPutU [bld, w64] b1
  _ => Left (refuseAt RefType loc ("cannot format v" ++ show val) "supply a string, character or number")

formatToStr : Loc -> List UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
formatToStr loc pieces b0 = do
  let (bld0, b1) = emitBuilder b0
  (bld1, b2) <- foldlM (\(cur, b), u => emitStrPutPart loc cur u b) (bld0, b1) pieces
  emitBuiltin loc SymStrFreeze [bld1] b2

lowerCastPrim : RustRegistry -> FC -> PrimType -> PrimType -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
lowerCastPrim reg fc fromPt toPt x b =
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
      emitRt reg loc "idris_rt_big_from_double" [finX] b1
    (PCBig, PCF64)       => emitRt reg loc "idris_rt_big_to_double" [x] b
    (PCStr, PCStr)       => Right (x, b)
    (PCInt _ _, PCStr)   => formatToStr loc [x] b
    (PCF64, PCStr)       => formatToStr loc [x] b
    (PCChar, PCStr)      => formatToStr loc [x] b
    (PCBig, PCStr)       => formatToStr loc [x] b
    (PCStr, PCInt w2 s2) => do
      (i64, b1) <- emitRt reg loc "idris_rt_str_to_int" [x] b
      emitIntConvert loc w2 s2 i64 b1
    (PCStr, PCBig) => emitRt reg loc "idris_rt_big_from_str" [x] b
    (PCStr, PCF64) => emitRt reg loc "idris_rt_str_to_double" [x] b
    _ => Left (refuse RefPrimitive fc ("unsupported primitive cast from " ++ show fromPt ++ " to " ++ show toPt)
                 "convert through a supported scalar, integer, or string cast")

data CmpDir = CmpEq | CmpLt | CmpLe

pickCmp : AluOp -> AluOp -> AluOp -> CmpDir -> AluOp
pickCmp eq _ _ CmpEq = eq; pickCmp _ lt _ CmpLt = lt; pickCmp _ _ le CmpLe = le

lowerCmpPrim : RustRegistry -> FC -> CmpDir -> PrimType -> UOpId -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
lowerCmpPrim reg fc dir pt a bnd b0 =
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
    PCStr   => emitRt reg (fcToLoc fc) "idris_rt_str_cmp" [a, bnd] b0 >>= uncurry cmpZero
    PCWorld => Left (refuse RefPrimitive fc "cannot compare %World values" "do not compare opaque world tokens")
  where
    cmp : AluOp -> UOpId -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
    cmp op x y b = emitPrimAlu (fcToLoc fc) op TBool [x, y] b >>= uncurry (boolToInt64 (fcToLoc fc))

data BigRtOp
  = BigAdd | BigSub | BigMul | BigDiv | BigMod | BigNeg
  | BigAnd | BigOr  | BigXor | BigShl | BigShr

bigRtSym : BigRtOp -> String
bigRtSym BigAdd = "idris_rt_big_add"; bigRtSym BigSub = "idris_rt_big_sub"
bigRtSym BigMul = "idris_rt_big_mul"; bigRtSym BigDiv = "idris_rt_big_div"
bigRtSym BigMod = "idris_rt_big_mod"; bigRtSym BigNeg = "idris_rt_big_neg"
bigRtSym BigAnd = "idris_rt_big_and"; bigRtSym BigOr  = "idris_rt_big_or"
bigRtSym BigXor = "idris_rt_big_xor"; bigRtSym BigShl = "idris_rt_big_shl"
bigRtSym BigShr = "idris_rt_big_shr"

data PrimSpec
  = PSNumArith PrimType AluOp AluOp (Maybe AluOp) BigRtOp
  | PSNumUnary PrimType AluOp (Maybe AluOp) BigRtOp
  | PSCmp CmpDir PrimType Bool
  | PSF64Unary AluOp
  | PSF64Bin AluOp
  | PSStr
  | PSCast PrimType PrimType
  | PSEscape Bool

classifyPrimFn : {k : Nat} -> PrimFn k -> PrimSpec
classifyPrimFn (Add pt)      = PSNumArith pt AluAdd AluAdd (Just AluFAdd) BigAdd
classifyPrimFn (Sub pt)      = PSNumArith pt AluSub AluSub (Just AluFSub) BigSub
classifyPrimFn (Mul pt)      = PSNumArith pt AluMul AluMul (Just AluFMul) BigMul
classifyPrimFn (Div pt)      = PSNumArith pt AluEuclidDiv AluUDiv (Just AluFDiv) BigDiv
classifyPrimFn (Mod pt)      = PSNumArith pt AluEuclidMod AluURem Nothing BigMod
classifyPrimFn (ShiftL pt)   = PSNumArith pt AluShlS AluShlU Nothing BigShl
classifyPrimFn (ShiftR pt)   = PSNumArith pt AluShrS AluShrU Nothing BigShr
classifyPrimFn (BAnd pt)     = PSNumArith pt AluAnd AluAnd Nothing BigAnd
classifyPrimFn (BOr pt)      = PSNumArith pt AluOr AluOr Nothing BigOr
classifyPrimFn (BXOr pt)     = PSNumArith pt AluXor AluXor Nothing BigXor
classifyPrimFn (Neg pt)      = PSNumUnary pt AluNeg (Just AluFNeg) BigNeg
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
lowerPrimValue : RustRegistry -> FC -> {arity : Nat} -> PrimFn arity -> List UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
lowerPrimValue reg fc pfn args st = case (classifyPrimFn pfn, args) of
  (PSNumArith pt sOp uOp mFOp bigOp, [a, b]) => case classifyPrim pt of
    PCInt w s =>
      emitPrimAlu (fcToLoc fc) (case s of Signed => sOp; Unsigned => uOp) (TInt w s) [a, b] st
    PCF64 => maybe (Left (refuse RefPrimitive fc ("unsupported " ++ show pfn ++ " on " ++ show pt) "use integral types"))
                   (\fop => emitPrimAlu (fcToLoc fc) fop TF64 [a, b] st) mFOp
    PCBig => do
      (d, st1) <- if aluRequiresNonZero sOp then emitGuardVal GuardNonZero CrashDivisionByZero (fcToLoc fc) b [] st
                                            else Right (b, st)
      emitRt reg (fcToLoc fc) (bigRtSym bigOp) [a, d] st1
    _     => Left (refuse RefPrimitive fc ("unsupported " ++ show pfn ++ " on " ++ show pt) "use numeric types")
  (PSNumUnary pt iOp mFOp bigOp, [a]) => case classifyPrim pt of
    PCInt w s => emitPrimAlu (fcToLoc fc) iOp (TInt w s) [a] st
    PCF64     => maybe (Left (refuse RefPrimitive fc ("unsupported Neg on " ++ show pt) "use numeric types"))
                       (\fop => emitPrimAlu (fcToLoc fc) fop TF64 [a] st) mFOp
    PCBig     => emitRt reg (fcToLoc fc) (bigRtSym bigOp) [a] st
    _         => Left (refuse RefPrimitive fc ("unsupported Neg on " ++ show pt) "use numeric types")
  (PSCmp dir pt swap, [a, b]) => if swap then lowerCmpPrim reg fc dir pt b a st else lowerCmpPrim reg fc dir pt a b st
  (PSF64Unary aop, [x])       => emitPrimAlu (fcToLoc fc) aop TF64 [x] st
  (PSF64Bin aop, [a, b])      => emitPrimAlu (fcToLoc fc) aop TF64 [a, b] st
  (PSCast a b, [x])           => lowerCastPrim reg fc a b x st
  (PSEscape True, _)          => Left (refuse RefEscapeHatch fc "prim__believe_me is forbidden in the strict subset"
                                   "remove believe_me and express the conversion with well-typed values")
  (PSEscape False, _)         => Left (refuse RefEscapeHatch fc "prim__crash is forbidden as a value expression"
                                   "use total definitions or trusted library crash wrappers")
  (PSStr, _) => case (pfn, args) of
    (StrLength, [s]) => emitBuiltin (fcToLoc fc) SymStrLength [s] st
    (StrHead, [s])   => do
      (ne, st1) <- emitGuardVal GuardNonEmpty CrashHeadOfEmptyString (fcToLoc fc) s [] st
      emitRt reg (fcToLoc fc) "idris_rt_str_head" [ne] st1
    (StrTail, [s])   => do
      (ne, st1) <- emitGuardVal GuardNonEmpty CrashTailOfEmptyString (fcToLoc fc) s [] st
      emitRt reg (fcToLoc fc) "idris_rt_str_tail" [ne] st1
    (StrIndex, [s, i]) => do
      (len, st1) <- emitBuiltin (fcToLoc fc) SymStrLength [s] st
      (okI, st2) <- emitGuardVal GuardInBounds CrashStringIndexOutOfRange (fcToLoc fc) i [len] st1
      emitRt reg (fcToLoc fc) "idris_rt_str_index" [s, okI] st2
    (StrCons, [c, s])          => formatToStr (fcToLoc fc) [c, s] st
    (StrAppend, [a, b])        => emitBuiltin (fcToLoc fc) SymStrConcat [a, b] st
    (StrReverse, [s])          => emitRt reg (fcToLoc fc) "idris_rt_str_reverse" [s] st
    (StrSubstr, [off, len, s]) => emitRt reg (fcToLoc fc) "idris_rt_str_substr" [s, off, len] st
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

public export
data NatDivModKind = NatDiv | NatMod

public export
Eq NatDivModKind where
  NatDiv == NatDiv = True
  NatMod == NatMod = True
  _ == _ = False

public export
data NatRtUnary = NatFromBig

public export
Eq NatRtUnary where
  NatFromBig == NatFromBig = True

public export
data NatRtBin = NatAdd | NatMul

public export
Eq NatRtBin where
  NatAdd == NatAdd = True
  NatMul == NatMul = True
  _ == _ = False

||| Closed pure emitter algebra for remaining non-R2I compiler hooks
||| (polymorphic UOp memory/array/ref/buffer ops, exit, and `TBig` Nat arithmetic).
||| OS/file/dir/clock/buffer-IO/string hooks live directly in sealed `idris_rt.r2i`.
public export
data HookOp
  = OpBuiltin BuiltinSym
  | OpConst ConstVal
  | OpExit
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
  | OpNatCmpZero AluOp
  | OpNatUnary NatRtUnary
  | OpNatBin NatRtBin
  | OpNatMinus
  | OpNatMinMax Bool
  | OpNatCmp CtorInfo CtorInfo CtorInfo
  | OpNatDivMod NatDivModKind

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
  OpExit == OpExit = True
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
  OpNatCmpZero a == OpNatCmpZero b = a == b
  OpNatUnary a == OpNatUnary b = a == b
  OpNatBin a == OpNatBin b = a == b
  OpNatMinus == OpNatMinus = True
  OpNatMinMax a == OpNatMinMax b = a == b
  OpNatCmp a1 a2 a3 == OpNatCmp b1 b2 b3 = eqCtorKey a1 b1 && eqCtorKey a2 b2 && eqCtorKey a3 b3
  OpNatDivMod a == OpNatDivMod b = a == b
  _ == _ = False

bufCheckFixedB : Loc -> UOpId -> UOpId -> Integer -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
bufCheckFixedB loc bu off nBytes b0 = do
  let (cnt, b1) = emitConst (CBits W64 Signed nBytes) b0
  (sz, b2) <- emitExtent loc bu b1
  emitGuardVal GuardInRange CrashByteRangeOutsideBuffer loc off [cnt, sz] b2

export
emitHookOp : RustRegistry -> Loc -> HookOp -> List UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitHookOp reg loc op args b = case (op, args) of
  (OpBuiltin sym, us) => emitBuiltin loc sym us b
  (OpConst cv, _) => Right (emitConst cv b)
  (OpExit, [code]) => do
    (okC, b1) <- emitGuardVal GuardFitsByte CrashExitStatusOutOfRange loc code [] b
    (u8, b2) <- emitCast loc CastTrunc (TInt W8 Unsigned) okC b1
    emitBuiltin loc SymExit [u8] b2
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
  (OpNatCmpZero alu, [x, y]) => natCmpZeroB loc alu x y b
  (OpNatUnary NatFromBig, [x]) => emitRt reg loc "idris_rt_nat_from_big" [x] b
  (OpNatBin NatAdd, [x, y]) => emitRt reg loc "idris_rt_big_add" [x, y] b
  (OpNatBin NatMul, [x, y]) => emitRt reg loc "idris_rt_big_mul" [x, y] b
  (OpNatMinus, [x, y]) => do
    (d, b1) <- emitRt reg loc "idris_rt_big_sub" [x, y] b
    emitRt reg loc "idris_rt_nat_from_big" [d] b1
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
  (OpNatDivMod k, [x, y]) => do
    (d, s1) <- emitGuardVal GuardNonZero CrashPremiseFalse loc y [] b
    emitRt reg loc (case k of NatDiv => "idris_rt_big_div"; NatMod => "idris_rt_big_mod") [x, d] s1
  _ => Left (badOperand loc "hook op operand mismatch")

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
