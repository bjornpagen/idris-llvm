-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Exact literal encoding and finite-index conversion plans.
module Front.Builder.Literal

import Core.Name.Naturals
import Core.TT
import Data.Buffer
import Data.DPair
import Data.List
import Data.Maybe
import Data.Nat
import Front.Lower.Env
import Front.Prims.Types
import Libraries.Data.IntMap
import UOp.Op
import UOp.Typed
import UOp.Types

%default total

||| Sealed IEEE-754 bit encoding witness for `Double` literals.
||| Primitive trust boundary: host `Data.Buffer.{setDouble,getBits64}` defines
||| the exact bit pattern for `+0.0`, `-0.0`, `+Inf`, `-Inf`, and `NaN`.
export
data DoubleBits : Double -> Bits64 -> Type where
  MkDoubleBits : (0 d : Double) -> (0 bits : Bits64) -> DoubleBits d bits

export
encodeDoubleBits : HasIO io => Buffer -> (d : Double) -> io (Subset Bits64 (DoubleBits d))
encodeDoubleBits buf d = do
  setDouble buf 0 d
  bits <- getBits64 buf 0
  pure (Element bits (MkDoubleBits d bits))

-- Shared pure `Constant` -> normalized `ConstVal` conversion.
-- Only `Db` requires buffer bit conversion (`encodeDoubleBits`).
public export
normConstVal : ConstVal -> ConstVal
normConstVal (CBits w s n) = CBits w s (maskBits w n)
normConstVal cv            = cv

public export
constToNormUOp : Constant -> Maybe ConstVal
constToNormUOp (I n)   = Just (normConstVal (CBits W64 Signed (cast n)))
constToNormUOp (I8 n)  = Just (normConstVal (CBits W8 Signed (cast n)))
constToNormUOp (I16 n) = Just (normConstVal (CBits W16 Signed (cast n)))
constToNormUOp (I32 n) = Just (normConstVal (CBits W32 Signed (cast n)))
constToNormUOp (I64 n) = Just (normConstVal (CBits W64 Signed (cast n)))
constToNormUOp (B8 n)  = Just (normConstVal (CBits W8 Unsigned (cast n)))
constToNormUOp (B16 n) = Just (normConstVal (CBits W16 Unsigned (cast n)))
constToNormUOp (B32 n) = Just (normConstVal (CBits W32 Unsigned (cast n)))
constToNormUOp (B64 n) = Just (normConstVal (CBits W64 Unsigned (cast n)))
constToNormUOp (BI n)  = Just (CBig n)
constToNormUOp (Ch ch) = Just (CChar ch)
constToNormUOp (Str s) = Just (CStr s)
constToNormUOp _       = Nothing

||| Canonical relation from a checked Idris `Constant` to the exact normalized
||| `ConstVal` emitted into `FnBuilder`. Closes signed/unsigned widths,
||| arbitrary integers, Unicode chars, exact strings, unit/type erasure, and
||| IEEE-754 `Double` bit patterns via sealed `DoubleBits`.
public export
data ConstLowering : (0 cst : Constant) -> (0 cv : ConstVal) -> Type where
  LowerPrimConst     : {0 cst : Constant} -> {0 cv : ConstVal} ->
                       (0 exact : constToNormUOp cst = Just cv) ->
                       ConstLowering cst cv
  LowerDoubleConst   : {0 d : Double} -> {0 bits : Bits64} ->
                       (0 bitsOk : DoubleBits d bits) ->
                       ConstLowering (Db d) (CF64 bits)
  LowerWorldConst    : ConstLowering WorldVal CUnit
  LowerPrimTypeConst : {0 pt : PrimType} -> ConstLowering (PrT pt) CUnit

-- Unified closed natural-number evaluator shared by `Builder` and `Lower`
-- (structurally recursive, zero fuel, zero downstream deps).
public export
evalClosedNat : Term vs -> Maybe Integer
evalClosedNat (Ref _ (DataCon _ _) dn) = case classifyDataCon dn of
  Just DCZ  => Just 0
  Just DCFZ => Just 0
  _         => Nothing
evalClosedNat (App _ (Ref _ (DataCon _ _) dn) x) = case classifyDataCon dn of
  Just DCS  => (+ 1) <$> evalClosedNat x
  Just DCFZ => Just 0
  _         => Nothing
evalClosedNat (App _ (App _ (Ref _ (DataCon _ _) dn) _) x) =
  if classifyDataCon dn == Just DCFS then (+ 1) <$> evalClosedNat x else Nothing
evalClosedNat (App _ (Ref _ Func fn) x) =
  case naturalOperationNamed fn of
    Just OfInteger => evalClosedNat x
    _              => Nothing
evalClosedNat (PrimVal _ (BI n)) = if n >= 0 then Just n else Nothing
evalClosedNat (As _ _ _ p)       = evalClosedNat p
evalClosedNat _                  = Nothing

-- Pure, total constructor-specialization helpers (`ctorErasedMask`,
-- `appliedFamily`, `rigidConflict`, `instCtorEqWitnesses`) live in
-- `Front.Lower.Unify`.

||| Both the layout producer and its field evidence check arity even for phantom handle arguments.
public export
fixedDomainTy : SpecialTyCon -> Nat -> List ClosedTerm -> Maybe Ty
fixedDomainTy STUnit    0 []  = Just TUnit
fixedDomainTy STBool    0 []  = Just TBool
fixedDomainTy STNat     0 []  = Just TBig
fixedDomainTy STBuffer  0 []  = Just TBuffer
fixedDomainTy STOSClock 0 []  = Just (TInt W64 Signed)
fixedDomainTy STHandle  0 []  = Just (TInt W64 Signed)
fixedDomainTy STHandle  1 [_] = Just (TInt W64 Signed)
fixedDomainTy _ _ _           = Nothing

public export
finStorage : Ty -> Bool
finStorage TUnit             = True
finStorage (TFin b)          = isValidFinBound b
finStorage (TInt _ Unsigned) = True
finStorage TBig              = True
finStorage _                 = False

-- Check the mathematical value before converting it to the payload width.
public export
finLiteral : Ty -> Maybe Integer -> Integer -> Maybe ConstVal
finLiteral ty bound k = do
  guard (k >= 0 && maybe True (k <) bound && maybe True (k <) (tyFinBound ty))
  case ty of
    TUnit => Just CUnit
    TFin b => Just (CFin b (cast k))
    TInt w Unsigned => Just (CBits w Unsigned k)
    TBig => Just (CBig k)
    _ => Nothing

public export
tyConHead : ClosedTerm -> Maybe (Name, List ClosedTerm)
tyConHead tm = case unwindApp (stripWrap tm) of
  (Ref _ (TyCon _) tn, args) => Just (tn, args)
  _ => Nothing

public export
ioHead : ClosedTerm -> Maybe ClosedTerm
ioHead tm = case unwindApp (stripWrap tm) of
  (Ref _ (TyCon _) tn, [inner]) => if classifyTyConName tn == Just STIO then Just inner else Nothing
  _ => Nothing

public export
isNonErasedBound : IntMap ClosedTerm -> Nat -> Bool
isNonErasedBound bMap pos = case IntMap.lookup (cast pos) bMap of
  Just (Erased _ _) => False
  Just _            => True
  Nothing           => False

public export
data DirectFin = FCKeep | FCUnitZeroLit ConstVal | FCFinBounded Integer

public export
data RecipeFin = FCBigGuard | FCBigToFin Integer | FCImpossibleCrash

||| The choice of emitter determines which operations it can receive.
public export
data FinCoercePlan = InlineFin DirectFin | InvokeFin RecipeFin

public export
planFinCoerce : Maybe Integer -> Ty -> Ty -> Maybe FinCoercePlan
planFinCoerce _         TBig  TBig  = Just (InvokeFin FCBigGuard)
planFinCoerce mDstBound TUnit expTy = case finLiteral expTy mDstBound 0 of
  Just CUnit => Just (InlineFin FCKeep)
  Just cv    => Just (InlineFin (FCUnitZeroLit cv))
  Nothing    => if finStorage expTy then Just (InvokeFin FCImpossibleCrash) else Nothing
planFinCoerce mDstBound TBig  expTy = case tyFinBound expTy of
  Just tyBnd => Just (InvokeFin (FCBigToFin (maybe tyBnd (min tyBnd) mDstBound)))
  Nothing    => Nothing
planFinCoerce mDstBound actTy expTy = case tyFinBound actTy of
  Nothing => Nothing
  Just srcBnd => case (if expTy == TBig then Just srcBnd else tyFinBound expTy) of
    Nothing => Nothing
    Just tyBnd =>
      let bnd = maybe tyBnd (min tyBnd) mDstBound in
      if bnd <= 0 then Just (InvokeFin FCImpossibleCrash)
      else if actTy == expTy && srcBnd <= bnd then Just (InlineFin FCKeep)
      else Just (InlineFin (FCFinBounded bnd))

public export
constSwitchKey : Constant -> Maybe Integer
constSwitchKey (I n)   = Just (cast n)
constSwitchKey (I8 n)  = Just (cast n)
constSwitchKey (I16 n) = Just (cast n)
constSwitchKey (I32 n) = Just (cast n)
constSwitchKey (I64 n) = Just (cast n)
constSwitchKey (B8 n)  = Just (cast n)
constSwitchKey (B16 n) = Just (cast n)
constSwitchKey (B32 n) = Just (cast n)
constSwitchKey (B64 n) = Just (cast n)
constSwitchKey (Ch c)  = Just (cast (ord c))
constSwitchKey _       = Nothing
