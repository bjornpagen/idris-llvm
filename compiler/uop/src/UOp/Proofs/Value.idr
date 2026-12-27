-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Erased standalone laws for the R5/R6 scalar finite-bound contract,
||| `UOp.Value` narrowing/float-conversion semantics, and `UOp.Typed` domain guards.
module UOp.Proofs.Value

import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Equality
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types
import UOp.Value

%default total

public export
0 bitcastRejectsUIntFin : (w : Width) -> (s : Signedness) -> (b : Bits64) ->
                          CanBitcast (TInt w s) (TFin b) -> Void
bitcastRejectsUIntFin _ _ _ _ impossible

public export
0 decideBitcastRejectsUIntFin : (w : Width) -> (s : Signedness) -> (b : Bits64) ->
                                decideBitcast (TInt w s) (TFin b) = Nothing
decideBitcastRejectsUIntFin _ _ _ = Refl

public export
0 finCanonicalBounds :
  (finTyForBound 0 = TUnit, finTyForBound 1 = TUnit,
   finTyForBound 2 = TFin 2, finTyForBound 256 = TInt W8 Unsigned,
   isValidFinBound 0 = False, isValidFinBound 1 = False,
   isValidFinBound 256 = False, isValidFinBound 65536 = False,
   isValidFinBound 4294967296 = False, isValidFinBound 2 = True,
   isValidFinBound 3 = True, isValidFinBound 5 = True,
   isValidFinBound 0xFFFFFFFFFFFFFFFF = True)
finCanonicalBounds =
  (Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl)

public export
0 invalidFinBoundsRejected :
  (decideCastTyping CastBitcast (TInt W8 Unsigned) (TFin 0) = Nothing,
   decideCastTyping CastBitcast (TInt W8 Unsigned) (TFin 1) = Nothing,
   decideCastTyping CastBitcast (TInt W8 Unsigned) (TFin 256) = Nothing,
   decideBitcast (TFin 0) (TInt W8 Unsigned) = Nothing,
   decideBitcast (TFin 1) (TInt W8 Unsigned) = Nothing,
   decideBitcast (TFin 256) (TInt W8 Unsigned) = Nothing,
   zeroSlotTy (TFin 0) = False, zeroSlotTy (TFin 1) = False,
   zeroSlotTy (TFin 256) = False,
   slotElementOk MoveSlot (TFin 0) = False, slotElementOk MoveSlot (TFin 1) = False,
   slotElementOk MoveSlot (TFin 256) = False)
invalidFinBoundsRejected =
  (Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl)

public export
0 fin5Val4NotBelow3 : FinValueBelow 4 3 -> Void
fin5Val4NotBelow3 (_, lt) = absurd lt

public export
0 fin5NotSubsetFin3 : FinSubset 5 3 -> Void
fin5NotSubsetFin3 (_, _, le) = absurd le

public export
0 fin5RejectedForFin3 :
  (decideFinConstBelow 4 3 = Nothing,
   decideFinSubset 5 3 = Nothing,
   decideFinGuardedBelow 5 3 = Nothing)
fin5RejectedForFin3 = (Refl, Refl, Refl)

public export
0 fin3SubsetFin5 : FinSubset 3 5
fin3SubsetFin5 = (Refl, Refl, Refl)

public export
0 finOutOfRangeFaults :
  (b : Bits64) -> {auto 0 valid : ValidFinBound b} ->
  (x : BitsWord (finBoundWidth b)) -> (rawBits x < cast b) = False ->
  UOp.Value.scalarCast (CTUIntFin {b} {valid}) (VBits (finBoundWidth b) Unsigned x) = Stuck OutOfFinRange
finOutOfRangeFaults _ _ oob = rewrite oob in Refl

public export
0 finNarrowInRangeExact :
  (b : Bits64) -> {auto 0 valid : ValidFinBound b} ->
  (x : BitsWord (finBoundWidth b)) -> (rawBits x < cast b) = True ->
  UOp.Value.scalarCast (CTUIntFin {b} {valid}) (VBits (finBoundWidth b) Unsigned x) =
  Exact (VFin b (cast (rawBits x)))
finNarrowInRangeExact _ _ ok = rewrite ok in Refl

public export
0 finWideningBitcastExact :
  (b : Bits64) -> {auto 0 valid : ValidFinBound b} -> (v : Bits64) ->
  UOp.Value.scalarCast (CTBitcast (BitcastFinUInt {b} {valid})) (VFin b v) =
  Exact (word (finBoundWidth b) Unsigned (cast v))
finWideningBitcastExact _ _ = Refl

public export
0 fin5Val4StuckAtFin3 :
  (x : BitsWord W8) -> rawBits x = 4 ->
  UOp.Value.scalarCast (CTUIntFin {b = 3}) (VBits W8 Unsigned x) = Stuck OutOfFinRange
fin5Val4StuckAtFin3 _ eq = rewrite eq in Refl

public export
0 managedProdScalar :
  (isManagedTy (TProd []) = False,
   isManagedTy (TProd [TInt W64 Signed, TBool, TFin 5]) = False,
   isManagedTy (TProd [TInt W64 Signed, TStr]) = True,
   isUnboxedScalar (TProd [TInt W64 Signed]) = False)
managedProdScalar = (Refl, Refl, Refl, Refl)

public export
0 fpToUiAgreesWithFpToSi :
  (w : Width) -> (bits : Bits64) ->
  rawResultBits (UOp.Value.scalarCast (CTFPToUI {a = TF64} {w}) (VF64 bits)) =
  rawResultBits (UOp.Value.scalarCast (CTFPToSI {a = TF64} {w}) (VF64 bits))
fpToUiAgreesWithFpToSi w bits with (finiteF64ToBits w bits)
  _ | Just _  = Refl
  _ | Nothing = Refl

public export
0 typedRejectsBadCFin :
  (constValid UOp.Types.emptyTypeEnv (CFin 0 0) = False,
   constValid UOp.Types.emptyTypeEnv (CFin 1 0) = False,
   constValid UOp.Types.emptyTypeEnv (CFin 256 0) = False,
   constValid UOp.Types.emptyTypeEnv (CFin 3 4) = False,
   constValid UOp.Types.emptyTypeEnv (CFin 5 4) = True,
   constValid UOp.Types.emptyTypeEnv (CFin 3 2) = True)
typedRejectsBadCFin = (Refl, Refl, Refl, Refl, Refl, Refl)

public export
0 typedRejectsUnguardedFin3Cast :
  CastDomain CastBitcast {ctx = [TInt W8 Unsigned]} Here (CTUIntFin {b = 3}) [] -> Void
typedRejectsUnguardedFin3Cast _ impossible

public export
0 typedRejectsFin5AsFin3Cast :
  CastDomain CastBitcast {ctx = [TInt W8 Unsigned]} Here (CTUIntFin {b = 3}) [FFinBelow 5 Here] -> Void
typedRejectsFin5AsFin3Cast Here impossible
typedRejectsFin5AsFin3Cast (There _) impossible

public export
0 typedAdmitsGuardedFin3Cast :
  Binding UOp.Types.emptyTypeEnv [TInt W8 Unsigned] [FFinBelow 3 Here] (TFin 3)
typedAdmitsGuardedFin3Cast = ECast CastBitcast Here (TFin 3)

public export
0 invalidFinOpsRejected :
  (isScrutTyBool (TFin 0) = False,
   isScrutTyBool (TFin 1) = False,
   isScrutTyBool (TFin 256) = False,
   isScrutTyBool (TFin 3) = True,
   decideAluTyping AluEq [TFin 0, TFin 0] TBool = Nothing,
   decideAluTyping AluEq [TFin 1, TFin 1] TBool = Nothing,
   decideAluTyping AluEq [TFin 256, TFin 256] TBool = Nothing,
   decideAluTyping AluNe [TFin 0, TFin 0] TBool = Nothing,
   decideAluTyping AluNe [TFin 1, TFin 1] TBool = Nothing,
   decideAluTyping AluNe [TFin 256, TFin 256] TBool = Nothing,
   decideCastTyping CastNumWiden (TFin 0) TBig = Nothing,
   decideCastTyping CastNumWiden (TFin 1) TBig = Nothing,
   decideCastTyping CastNumWiden (TFin 256) TBig = Nothing)
invalidFinOpsRejected =
  (Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl)

public export
0 foldInvalidFinRejected :
  (foldAlu AluEq TBool [CFin 0 0, CFin 0 0] = Nothing,
   foldAlu AluEq TBool [CFin 3 5, CFin 3 5] = Nothing,
   foldAlu AluEq TBool [CFin 5 4, CFin 5 4] = Just (CBool True),
   foldCast CastNumWiden TBig (CFin 0 0) = Nothing,
   foldCast CastNumWiden TBig (CFin 3 5) = Nothing,
   foldCast CastBitcast (TInt W8 Unsigned) (CFin 3 5) = Nothing,
   foldCast CastNumWiden TBig (CFin 5 4) = Just (CBig 4))
foldInvalidFinRejected = (Refl, Refl, Refl, Refl, Refl, Refl, Refl)

public export
0 switchKeyFinLaws :
  (switchKey (CFin 0 0) = Nothing,
   switchKey (CFin 1 0) = Nothing,
   switchKey (CFin 256 0) = Nothing,
   switchKey (CFin 3 5) = Nothing,
   switchKey (CFin 5 4) = Just 4,
   switchKey (CFin 3 2) = Just 2)
switchKeyFinLaws = (Refl, Refl, Refl, Refl, Refl, Refl)

public export
0 localOnlyRejectsLinear :
  (isSendTy UOp.Types.emptyTypeEnv TBuilder = False,
   isSendTy UOp.Types.emptyTypeEnv TBuffer = False,
   isSendTy UOp.Types.emptyTypeEnv TReuseTok = False,
   isSendTy UOp.Types.emptyTypeEnv (THolePtr TUnit) = False,
   isSendTy UOp.Types.emptyTypeEnv (TFin 5) = True)
localOnlyRejectsLinear = (Refl, Refl, Refl, Refl, Refl)

0 decEqReflWidth : (w : Width) -> decEqWidth w w = Yes Refl
decEqReflWidth w with (decEqWidth w w)
  _ | Yes Refl = Refl
  _ | No  neq  = void (neq Refl)

0 boolTrueRestore : (x : Bool) -> (0 ok : x = True) -> x = True
boolTrueRestore True  _    = Refl
boolTrueRestore False Refl impossible

public export
0 foldCastUIntFinOutOfRange :
  (b : Bits64) -> {auto 0 valid : ValidFinBound b} ->
  (n : Integer) -> (rawBits (bitsWord (finBoundWidth b) n) < cast b) = False ->
  foldCast CastBitcast (TFin b) (CBits (finBoundWidth b) Unsigned n) = Nothing
foldCastUIntFinOutOfRange b {valid} n oob =
  rewrite decEqReflWidth (finBoundWidth b) in
  rewrite boolTrueRestore (isValidFinBound b) valid in
  rewrite oob in Refl

public export
0 foldCastUIntFinInRange :
  (b : Bits64) -> {auto 0 valid : ValidFinBound b} ->
  (n : Integer) -> (rawBits (bitsWord (finBoundWidth b) n) < cast b) = True ->
  foldCast CastBitcast (TFin b) (CBits (finBoundWidth b) Unsigned n) =
  Just (CFin b (cast (rawBits (bitsWord (finBoundWidth b) n))))
foldCastUIntFinInRange b {valid} n ok =
  rewrite decEqReflWidth (finBoundWidth b) in
  rewrite boolTrueRestore (isValidFinBound b) valid in
  rewrite ok in Refl

public export
0 packed4CodeTableLaws :
  (packed4FromCode (packed4Code P4E2M1) = Just P4E2M1,
   packed4FromCode (packed4Code P4S4) = Just P4S4,
   packed4FromCode (packed4Code P4U4) = Just P4U4,
   (k : Packed4Kind) -> packed4FromCode 3 = Just k -> Void)
packed4CodeTableLaws = (Refl, Refl, Refl, no3)
  where
    0 no3 : (k : Packed4Kind) -> packed4FromCode 3 = Just k -> Void
    no3 P4E2M1 h = case packed4Canon 3 P4E2M1 h of Refl impossible
    no3 P4S4   h = case packed4Canon 3 P4S4   h of Refl impossible
    no3 P4U4   h = case packed4Canon 3 P4U4   h of Refl impossible

public export
0 narrowFinCheckedAgrees :
  {bound : Bits64} -> (src : FinBoundSource bound) ->
  (v : Value (TInt (finBoundWidth bound) Unsigned)) ->
  narrowFinChecked src v = scalarCast (CTUIntFin {b = bound} {valid = finBoundSourceValid src}) v
narrowFinCheckedAgrees _ _ = Refl

public export
0 emptyVecAluRejected :
  (decideAluTyping AluSplat [TInt W32 Signed] (TVec 0 (TInt W32 Signed)) = Nothing,
   decideAluTyping AluExtract [TVec 0 (TInt W32 Signed), TInt W32 Unsigned] (TInt W32 Signed) = Nothing,
   decideAluTyping AluZipLo [TVec 0 (TInt W32 Signed), TVec 0 (TInt W32 Signed)] (TVec 0 (TInt W32 Signed)) = Nothing,
   decideAluTyping AluZipHi [TVec 0 (TInt W32 Signed), TVec 0 (TInt W32 Signed)] (TVec 0 (TInt W32 Signed)) = Nothing,
   decideAluTyping AluInsert [TVec 0 (TInt W32 Signed), TInt W32 Signed, TInt W32 Unsigned] (TVec 0 (TInt W32 Signed)) = Nothing,
   isJust (decideAluTyping AluSplat [TInt W32 Signed] (TVec 4 (TInt W32 Signed))) = True,
   isJust (decideAluTyping AluExtract [TVec 4 (TInt W32 Signed), TInt W32 Unsigned] (TInt W32 Signed)) = True,
   isJust (decideAluTyping AluZipLo [TVec 4 (TInt W32 Signed), TVec 4 (TInt W32 Signed)] (TVec 4 (TInt W32 Signed))) = True,
   isJust (decideAluTyping AluInsert [TVec 4 (TInt W32 Signed), TInt W32 Signed, TInt W32 Unsigned] (TVec 4 (TInt W32 Signed))) = True)
emptyVecAluRejected = (Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl)

public export
0 promotionRejectsMutableAndLinear :
  (promotionDependencies (MkSumMeta 0 [[TBuilder]] False) = Nothing,
   promotionDependencies (MkSumMeta 0 [[TBuffer]] False) = Nothing,
   promotionDependencies (MkSumMeta 0 [[TIORef (TInt W64 Signed)]] False) = Nothing,
   promotionDependencies (MkSumMeta 0 [[TIOArray TBool]] False) = Nothing,
   promotionDependencies (MkSumMeta 0 [[THolePtr TUnit]] False) = Nothing,
   promotionDependencies (MkSumMeta 0 [[TReuseTok]] False) = Nothing,
   promotionDependencies (MkSumMeta 0 [[TClosure 0]] False) = Nothing,
   promotionDependencies (MkSumMeta 0 [[TLArray 1 (TInt W64 Signed)]] False) = Nothing,
   promotionDependencies (MkSumMeta 0 [[TMemo (TInt W64 Signed)]] False) = Nothing,
   promotionDependencies (MkSumMeta 0 [[TFin 0]] False) = Nothing,
   promotionDependencies (MkSumMeta 0 [[TVec 0 (TInt W32 Signed)]] False) = Nothing,
   promotionDependencies (MkSumMeta 0 [[TInt W64 Signed]] True) = Nothing,
   promotionDependencies (MkSumMeta 0 [[TInt W64 Signed, TFin 5, TStr]] False) = Just [])
promotionRejectsMutableAndLinear = (Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl)

public export
0 memoSlotRejectsLinearAndInvalidFin :
  (slotElementOk MoveSlot (TMemo TReuseTok) = False,
   slotElementOk MoveSlot (TMemo (THolePtr TUnit)) = False,
   slotElementOk MoveSlot (TMemo TBuilder) = False,
   slotElementOk MoveSlot (TMemo (TFin 0)) = False,
   slotElementOk RetainSlot (TMemo (TInt W64 Signed)) = True)
memoSlotRejectsLinearAndInvalidFin = (Refl, Refl, Refl, Refl, Refl)

0 splitAndTrue : {0 a, b : Bool} -> (a && b) = True -> (a = True, b = True)
splitAndTrue {a = True} p = (Refl, p)
splitAndTrue {a = False} p = absurd p

0 primScalarFactsOf : {0 t : Ty} -> IsPrimScalar t ->
                      (isStrictlyLinearTy t = False, isManagedTy t = False,
                       (env : TypeEnv) -> isSendTy env t = True)
primScalarFactsOf PSBool           = (Refl, Refl, \_ => Refl)
primScalarFactsOf PSInt            = (Refl, Refl, \_ => Refl)
primScalarFactsOf (PSFloat AFF16)  = (Refl, Refl, \_ => Refl)
primScalarFactsOf (PSFloat AFBF16) = (Refl, Refl, \_ => Refl)
primScalarFactsOf (PSFloat AFF32)  = (Refl, Refl, \_ => Refl)
primScalarFactsOf (PSFloat AFF64)  = (Refl, Refl, \_ => Refl)

0 primScalarFacts : (t : Ty) -> isPrimScalarTy t = True ->
                    (isStrictlyLinearTy t = False, isManagedTy t = False,
                     (env : TypeEnv) -> isSendTy env t = True)
primScalarFacts t h with (decidePrimScalar t)
  _ | Just ps = primScalarFactsOf ps
  _ | Nothing = absurd h

0 primScalarNotLinear : (t : Ty) -> isPrimScalarTy t = True -> isStrictlyLinearTy t = False
primScalarNotLinear t h = fst (primScalarFacts t h)

0 primScalarLocalOnlyOf : {0 t : Ty} -> IsPrimScalar t ->
                          (v : Nat -> a -> Maybe a) -> (acc : a) -> inspectTy LocalOnly v t acc = Just acc
primScalarLocalOnlyOf PSBool           _ _ = Refl
primScalarLocalOnlyOf PSInt            _ _ = Refl
primScalarLocalOnlyOf (PSFloat AFF16)  _ _ = Refl
primScalarLocalOnlyOf (PSFloat AFBF16) _ _ = Refl
primScalarLocalOnlyOf (PSFloat AFF32)  _ _ = Refl
primScalarLocalOnlyOf (PSFloat AFF64)  _ _ = Refl

0 primScalarLocalOnly : (t : Ty) -> isPrimScalarTy t = True ->
                        (v : Nat -> a -> Maybe a) -> (acc : a) -> inspectTy LocalOnly v t acc = Just acc
primScalarLocalOnly t h v acc with (decidePrimScalar t)
  _ | Just ps = primScalarLocalOnlyOf ps v acc
  _ | Nothing = absurd h

0 orTrueR : (b : Bool) -> (b || True) = True
orTrueR True  = Refl
orTrueR False = Refl

0 andFalseR : (b : Bool) -> (b && False) = False
andFalseR True  = Refl
andFalseR False = Refl

0 vecRetainRejectsLinear : (lanes : Nat) -> (a : Ty) -> isStrictlyLinearTy a = True ->
                           slotElementOk RetainSlot (TVec lanes a) = False
vecRetainRejectsLinear lanes a h with (lanes > 0)
  _ | False = Refl
  _ | True  with (isPrimScalarTy a) proof sc
    _ | False = Refl
    _ | True  = absurd (trans (sym h) (primScalarNotLinear a sc))

0 LinearTyLaws : Ty -> Type
LinearTyLaws t =
  (isManagedTy t = True,
   slotElementOk RetainSlot t = False,
   (k : Reachability) -> Either (k = LocalOnly) (k = PromisedCell) ->
   {0 a : Type} -> (v : Nat -> a -> Maybe a) -> (acc : a) -> inspectTy k v t acc = Nothing)

0 handleInspectNone :
  {0 t : Ty} ->
  ({0 a : Type} -> (v : Nat -> a -> Maybe a) -> (acc : a) -> inspectTy LocalOnly v t acc = Nothing) ->
  ({0 a : Type} -> (v : Nat -> a -> Maybe a) -> (acc : a) -> inspectTy PromisedCell v t acc = Nothing) ->
  (k : Reachability) -> Either (k = LocalOnly) (k = PromisedCell) ->
  {0 a : Type} -> (v : Nat -> a -> Maybe a) -> (acc : a) -> inspectTy k v t acc = Nothing
handleInspectNone fL _ LocalOnly    _            v acc = fL v acc
handleInspectNone _ fP PromisedCell _            v acc = fP v acc
handleInspectNone _ _  (Undeclared _) (Left Refl)  _ _ impossible
handleInspectNone _ _  (Undeclared _) (Right Refl) _ _ impossible
handleInspectNone _ _  (FirstOrder _)  (Left Refl)  _ _ impossible
handleInspectNone _ _  (FirstOrder _)  (Right Refl) _ _ impossible
handleInspectNone _ _  ImmutableResult (Left Refl)  _ _ impossible
handleInspectNone _ _  ImmutableResult (Right Refl) _ _ impossible

0 vecPromisedNone :
  (lanes : Nat) -> (a : Ty) ->
  ({0 b : Type} -> (v : Nat -> b -> Maybe b) -> (acc : b) -> inspectTy PromisedCell v a acc = Nothing) ->
  {0 b : Type} -> (v : Nat -> b -> Maybe b) -> (acc : b) -> inspectTy PromisedCell v (TVec lanes a) acc = Nothing
vecPromisedNone lanes a f v acc with (lanes > 0)
  _ | True  = f v acc
  _ | False = Refl

0 bindNothing : (m : Maybe a) -> ((x : a) -> f x = Nothing) -> (m >>= f) = Nothing
bindNothing Nothing  _ = Refl
bindNothing (Just x) g = g x

mutual
  0 strictlyLinearLaws : (t : Ty) -> isStrictlyLinearTy t = True -> LinearTyLaws t
  strictlyLinearLaws TReuseTok _ =
    (Refl, Refl, handleInspectNone (\_, _ => Refl) (\_, _ => Refl))
  strictlyLinearLaws (THolePtr _) _ =
    (Refl, Refl, handleInspectNone (\_, _ => Refl) (\_, _ => Refl))
  strictlyLinearLaws TBuilder _ =
    (Refl, Refl, handleInspectNone (\_, _ => Refl) (\_, _ => Refl))
  strictlyLinearLaws (TVec lanes a) h =
    let (mg, _, insp) = strictlyLinearLaws a h
    in (mg, vecRetainRejectsLinear lanes a h,
        handleInspectNone {t = TVec lanes a} (insp LocalOnly (Left Refl)) (vecPromisedNone lanes a (insp PromisedCell (Right Refl))))
  strictlyLinearLaws (TProd ts) h = strictlyLinearLawsProd ts h
  strictlyLinearLaws TUnit h = absurd h
  strictlyLinearLaws TBool h = absurd h
  strictlyLinearLaws (TInt _ _) h = absurd h
  strictlyLinearLaws TF64 h = absurd h
  strictlyLinearLaws TChar h = absurd h
  strictlyLinearLaws TBig h = absurd h
  strictlyLinearLaws TStr h = absurd h
  strictlyLinearLaws (TSum _) h = absurd h
  strictlyLinearLaws (TArray _ _) h = absurd h
  strictlyLinearLaws (TLArray _ _) h = absurd h
  strictlyLinearLaws TBuffer h = absurd h
  strictlyLinearLaws (TIORef _) h = absurd h
  strictlyLinearLaws (TIOArray _) h = absurd h
  strictlyLinearLaws (TClosure _) h = absurd h
  strictlyLinearLaws (TMemo _) h = absurd h
  strictlyLinearLaws TF32 h = absurd h
  strictlyLinearLaws TF16 h = absurd h
  strictlyLinearLaws TBF16 h = absurd h
  strictlyLinearLaws TF8E4M3 h = absurd h
  strictlyLinearLaws TF8E5M2 h = absurd h
  strictlyLinearLaws (TPacked4 _) h = absurd h
  strictlyLinearLaws (TFin _) h = absurd h

  0 strictlyLinearLawsProd : (ts : List Ty) -> isStrictlyLinearTy (TProd ts) = True -> LinearTyLaws (TProd ts)
  strictlyLinearLawsProd [] h = absurd h
  strictlyLinearLawsProd (x :: xs) h with (isStrictlyLinearTy x) proof lx
    _ | True =
      let (mg, slot, insp) = strictlyLinearLaws x lx
      in (rewrite mg in Refl,
          rewrite slot in Refl,
          \k, kp, v, acc => rewrite insp k kp v acc in Refl)
    _ | False =
      let (mg, slot, insp) = strictlyLinearLawsProd xs h
      in (rewrite mg in orTrueR (isManagedTy x),
          rewrite slot in andFalseR (slotElementOk RetainSlot x),
          \k, kp, v, acc => bindNothing (inspectTy k v x acc) (insp k kp v))

public export
0 strictlyLinearIsManaged : (t : Ty) -> isStrictlyLinearTy t = True -> isManagedTy t = True
strictlyLinearIsManaged t h = fst (strictlyLinearLaws t h)

public export
0 retainSlotRejectsStrictlyLinear : (t : Ty) -> isStrictlyLinearTy t = True -> slotElementOk RetainSlot t = False
retainSlotRejectsStrictlyLinear t h = fst (snd (strictlyLinearLaws t h))

public export
0 strictlyLinearInspectNone :
  (k : Reachability) -> Either (k = LocalOnly) (k = PromisedCell) ->
  (t : Ty) -> isStrictlyLinearTy t = True ->
  (v : Nat -> a -> Maybe a) -> (acc : a) -> inspectTy k v t acc = Nothing
strictlyLinearInspectNone k kp t h v acc = snd (snd (strictlyLinearLaws t h)) k kp v acc

mutual
  public export
  0 retainSlotImpliesMoveSlot : (t : Ty) -> slotElementOk RetainSlot t = True -> slotElementOk MoveSlot t = True
  retainSlotImpliesMoveSlot TUnit _ = Refl
  retainSlotImpliesMoveSlot TBool _ = Refl
  retainSlotImpliesMoveSlot (TInt _ _) _ = Refl
  retainSlotImpliesMoveSlot TF64 _ = Refl
  retainSlotImpliesMoveSlot TChar _ = Refl
  retainSlotImpliesMoveSlot TBig _ = Refl
  retainSlotImpliesMoveSlot TStr _ = Refl
  retainSlotImpliesMoveSlot TBuilder _ = Refl
  retainSlotImpliesMoveSlot (TSum _) _ = Refl
  retainSlotImpliesMoveSlot (TProd ts) h = retainSlotImpliesMoveSlotProd ts h
  retainSlotImpliesMoveSlot (TArray _ _) h = h
  retainSlotImpliesMoveSlot (TLArray _ _) h = h
  retainSlotImpliesMoveSlot TBuffer _ = Refl
  retainSlotImpliesMoveSlot (TIORef _) h = h
  retainSlotImpliesMoveSlot (TIOArray _) h = h
  retainSlotImpliesMoveSlot (TClosure _) _ = Refl
  retainSlotImpliesMoveSlot (TMemo _) h = h
  retainSlotImpliesMoveSlot (THolePtr _) h = absurd h
  retainSlotImpliesMoveSlot TReuseTok h = absurd h
  retainSlotImpliesMoveSlot TF32 _ = Refl
  retainSlotImpliesMoveSlot TF16 _ = Refl
  retainSlotImpliesMoveSlot TBF16 _ = Refl
  retainSlotImpliesMoveSlot TF8E4M3 _ = Refl
  retainSlotImpliesMoveSlot TF8E5M2 _ = Refl
  retainSlotImpliesMoveSlot (TPacked4 _) _ = Refl
  retainSlotImpliesMoveSlot (TVec _ _) h = h
  retainSlotImpliesMoveSlot (TFin _) h = h

  0 retainSlotImpliesMoveSlotProd : (ts : List Ty) -> slotElementOk RetainSlot (TProd ts) = True -> slotElementOk MoveSlot (TProd ts) = True
  retainSlotImpliesMoveSlotProd [] _ = Refl
  retainSlotImpliesMoveSlotProd (x :: xs) h =
    let (hx, hxs) = splitAndTrue h
    in rewrite retainSlotImpliesMoveSlot x hx in retainSlotImpliesMoveSlotProd xs hxs

public export
0 strictlyLinearNotSendable : (env : TypeEnv) -> (t : Ty) -> isStrictlyLinearTy t = True -> isSendTy env t = False
strictlyLinearNotSendable env t h =
  rewrite strictlyLinearInspectNone LocalOnly (Left Refl) t h (visitSum LocalOnly env env.sums) [] in Refl

0 leftNothing : {0 a, b : Type} -> {0 m : Maybe a} -> {0 f : a -> Maybe b} ->
                m = Nothing -> (m >>= f) = Nothing
leftNothing Refl = Refl

public export
0 strictlyLinearNotPromotable : (sid : Nat) -> (t : Ty) -> isStrictlyLinearTy t = True ->
                                promotionDependencies (MkSumMeta sid [[t]] False) = Nothing
strictlyLinearNotPromotable sid t h =
  leftNothing (leftNothing (strictlyLinearInspectNone PromisedCell (Right Refl) t h _ Prelude.Nil))

public export
0 zeroSlotCoherent :
  (t : Ty) -> zeroSlotTy t = True ->
  (slotElementOk RetainSlot t = True, isManagedTy t = False, isStrictlyLinearTy t = False,
   (env : TypeEnv) -> isSendTy env t = True)
zeroSlotCoherent TUnit _ = (Refl, Refl, Refl, \_ => Refl)
zeroSlotCoherent TBool _ = (Refl, Refl, Refl, \_ => Refl)
zeroSlotCoherent (TInt _ _) _ = (Refl, Refl, Refl, \_ => Refl)
zeroSlotCoherent TF64 _ = (Refl, Refl, Refl, \_ => Refl)
zeroSlotCoherent TChar _ = (Refl, Refl, Refl, \_ => Refl)
zeroSlotCoherent TF32 _ = (Refl, Refl, Refl, \_ => Refl)
zeroSlotCoherent TF16 _ = (Refl, Refl, Refl, \_ => Refl)
zeroSlotCoherent TBF16 _ = (Refl, Refl, Refl, \_ => Refl)
zeroSlotCoherent TF8E4M3 _ = (Refl, Refl, Refl, \_ => Refl)
zeroSlotCoherent TF8E5M2 _ = (Refl, Refl, Refl, \_ => Refl)
zeroSlotCoherent (TPacked4 _) _ = (Refl, Refl, Refl, \_ => Refl)
zeroSlotCoherent (TVec _ el) h =
  let (_, sc) = splitAndTrue h
      (linF, mgF, _) = primScalarFacts el sc
  in (h, mgF, linF,
      \env => rewrite primScalarLocalOnly el sc (visitSum LocalOnly env env.sums) [] in Refl)
zeroSlotCoherent (TFin _) h = (h, Refl, Refl, \_ => Refl)
zeroSlotCoherent TBig h = absurd h
zeroSlotCoherent TStr h = absurd h
zeroSlotCoherent TBuilder h = absurd h
zeroSlotCoherent (TSum _) h = absurd h
zeroSlotCoherent (TProd _) h = absurd h
zeroSlotCoherent (TArray _ _) h = absurd h
zeroSlotCoherent (TLArray _ _) h = absurd h
zeroSlotCoherent TBuffer h = absurd h
zeroSlotCoherent (TIORef _) h = absurd h
zeroSlotCoherent (TIOArray _) h = absurd h
zeroSlotCoherent (TClosure _) h = absurd h
zeroSlotCoherent (TMemo _) h = absurd h
zeroSlotCoherent (THolePtr _) h = absurd h
zeroSlotCoherent TReuseTok h = absurd h

public export
0 divByZeroAlwaysStuck :
  {0 op : AluOp} -> {0 w : Width} -> {0 s : Signedness} ->
  (dt : AluDivTyping op (TInt w s)) -> (a : Value (TInt w s)) ->
  (d : BitsWord w) -> rawBits d = 0 ->
  scalarAlu (ATDiv dt) [a, VBits w s d] = Stuck DivisionByZero
divByZeroAlwaysStuck ADTUDiv      _ _ eq = rewrite eq in Refl
divByZeroAlwaysStuck ADTURem      _ _ eq = rewrite eq in Refl
divByZeroAlwaysStuck ADTEuclidDiv _ _ eq = rewrite eq in Refl
divByZeroAlwaysStuck ADTEuclidMod _ _ eq = rewrite eq in Refl

public export
0 fpNonFiniteCastAlwaysStuck :
  (w : Width) -> (bits : Bits64) -> isFiniteF64Bits bits = False ->
  (UOp.Value.scalarCast (CTFPToSI {a = TF64} {w}) (VF64 bits) = Stuck NotFinite,
   UOp.Value.scalarCast (CTFPToUI {a = TF64} {w}) (VF64 bits) = Stuck NotFinite)
fpNonFiniteCastAlwaysStuck _ _ nf = (rewrite nf in Refl, rewrite nf in Refl)

public export
0 foldNonFiniteCastNothing :
  (w : Width) -> (bits : Bits64) -> isFiniteF64Bits bits = False ->
  (foldCast CastFPToSI (TInt w Signed) (CF64 bits) = Nothing,
   foldCast CastFPToUI (TInt w Unsigned) (CF64 bits) = Nothing)
foldNonFiniteCastNothing _ _ nf = (rewrite nf in Refl, rewrite nf in Refl)

0 arithFloatNotManaged : {0 t : Ty} -> IsArithFloat t -> isManagedTy t = False
arithFloatNotManaged AFF16  = Refl
arithFloatNotManaged AFBF16 = Refl
arithFloatNotManaged AFF32  = Refl
arithFloatNotManaged AFF64  = Refl

0 bitcastNotManaged : {0 a, b : Ty} -> CanBitcast a b -> isManagedTy b = False
bitcastNotManaged BitcastIntSign   = Refl
bitcastNotManaged BitcastI64F64    = Refl
bitcastNotManaged BitcastF64I64    = Refl
bitcastNotManaged BitcastI32F32    = Refl
bitcastNotManaged BitcastF32I32    = Refl
bitcastNotManaged BitcastI16F16    = Refl
bitcastNotManaged BitcastF16I16    = Refl
bitcastNotManaged BitcastI16BF16   = Refl
bitcastNotManaged BitcastBF16I16   = Refl
bitcastNotManaged BitcastI8F8E4M3  = Refl
bitcastNotManaged BitcastF8E4M3I8  = Refl
bitcastNotManaged BitcastI8F8E5M2  = Refl
bitcastNotManaged BitcastF8E5M2I8  = Refl
bitcastNotManaged BitcastI8Packed4 = Refl
bitcastNotManaged BitcastPacked4I8 = Refl
bitcastNotManaged BitcastCharU32   = Refl
bitcastNotManaged BitcastFinUInt   = Refl

public export
0 castManagedResultOnlyBig : {0 cop : CastOp} -> {0 a, b : Ty} ->
                             CastTyping cop a b -> isManagedTy b = True -> b = TBig
castManagedResultOnlyBig CTZExt                    h = absurd h
castManagedResultOnlyBig CTSExt                    h = absurd h
castManagedResultOnlyBig CTTrunc                   h = absurd h
castManagedResultOnlyBig (CTSIToFP {flt})          h = absurd (trans (sym (arithFloatNotManaged flt)) h)
castManagedResultOnlyBig (CTUIToFP {flt})          h = absurd (trans (sym (arithFloatNotManaged flt)) h)
castManagedResultOnlyBig CTFPToSI                  h = absurd h
castManagedResultOnlyBig CTFPToUI                  h = absurd h
castManagedResultOnlyBig (CTBitcast bc)            h = absurd (trans (sym (bitcastNotManaged bc)) h)
castManagedResultOnlyBig CTUIntFin                 h = absurd h
castManagedResultOnlyBig CTNumWiden                _ = Refl
castManagedResultOnlyBig CTFinWiden                _ = Refl
castManagedResultOnlyBig (CTNumWidenFloat {fltB})  h = absurd (trans (sym (arithFloatNotManaged fltB)) h)
castManagedResultOnlyBig CTIntChar                 h = absurd h
castManagedResultOnlyBig CTNumNarrow               h = absurd h
castManagedResultOnlyBig (CTNumNarrowFloat {fltB}) h = absurd (trans (sym (arithFloatNotManaged fltB)) h)

public export
0 combineBoolReduceExact :
  {0 ac : AcOp} -> ReduceTyping ac TBool -> (a, b : Value TBool) ->
  (v : Value TBool ** combine ac a b = Exact v)
combineBoolReduceExact ReduceAnd (VBool x) (VBool y) = (VBool (x && y) ** Refl)
combineBoolReduceExact ReduceOr  (VBool x) (VBool y) = (VBool (x || y) ** Refl)
combineBoolReduceExact ReduceXor (VBool x) (VBool y) = (VBool (x /= y) ** Refl)

public export
0 zeroSlotImpliesMoveSlot : (t : Ty) -> zeroSlotTy t = True -> slotElementOk MoveSlot t = True
zeroSlotImpliesMoveSlot t h = retainSlotImpliesMoveSlot t (fst (zeroSlotCoherent t h))

public export
0 combineIntReduceExact :
  {0 w : Width} -> {0 s : Signedness} ->
  (ac : AcOp) -> (a, b : Value (TInt w s)) ->
  (v : Value (TInt w s) ** combine ac a b = Exact v)
combineIntReduceExact AcAdd (VBits w s x) (VBits _ _ y) = (word w s (bitAdd w (rawBits x) (rawBits y)) ** Refl)
combineIntReduceExact AcMul (VBits w s x) (VBits _ _ y) = (word w s (bitMul w (rawBits x) (rawBits y)) ** Refl)
combineIntReduceExact AcMin (VBits w s x) (VBits _ _ y) = (word w s (bitMin w s (rawBits x) (rawBits y)) ** Refl)
combineIntReduceExact AcMax (VBits w s x) (VBits _ _ y) = (word w s (bitMax w s (rawBits x) (rawBits y)) ** Refl)
combineIntReduceExact AcAnd (VBits w s x) (VBits _ _ y) = (word w s (bitAnd w (rawBits x) (rawBits y)) ** Refl)
combineIntReduceExact AcOr  (VBits w s x) (VBits _ _ y) = (word w s (bitOr w (rawBits x) (rawBits y)) ** Refl)
combineIntReduceExact AcXor (VBits w s x) (VBits _ _ y) = (word w s (bitXor w (rawBits x) (rawBits y)) ** Refl)

0 boolFalseRestore : (x : Bool) -> (0 ok : x = False) -> x = False
boolFalseRestore False _    = Refl
boolFalseRestore True  Refl impossible

0 notTrueIsFalse : {0 b : Bool} -> not b = True -> b = False
notTrueIsFalse {b = False} _ = Refl
notTrueIsFalse {b = True}  p = absurd p

public export
0 dropTypingSound : {0 dk : DropKind} -> {0 ts : List Ty} ->
                    DropTyping dk ts -> isJust (decideDropTyping dk ts) = True
dropTypingSound (DTFull {t} {notTok}) =
  rewrite boolFalseRestore (isReuseTokTy t) notTok in Refl
dropTypingSound (DTUniqueDeep {t} {notTok}) =
  rewrite boolFalseRestore (isReuseTokTy t) notTok in Refl
dropTypingSound (DTUnshare {t} {notLin}) =
  rewrite boolFalseRestore (isStrictlyLinearTy t) notLin in Refl
dropTypingSound DTToken      = Refl
dropTypingSound DTMaybeToken = Refl

public export
0 dropTypingComplete : (dk : DropKind) -> (ts : List Ty) ->
                       isJust (decideDropTyping dk ts) = True -> DropTyping dk ts
dropTypingComplete dk ts prf with (decideDropTyping dk ts)
  _ | Just dt = dt
  _ | Nothing = absurd prf

public export
0 valueDropRejectsReuseTok :
  (DropTyping DropFull [TReuseTok] -> Void,
   DropTyping DropUniqueDeep [TReuseTok] -> Void,
   DropTyping DropUnshare [TReuseTok] -> Void,
   decideDropTyping DropFull [TReuseTok] = Nothing,
   decideDropTyping DropUniqueDeep [TReuseTok] = Nothing,
   decideDropTyping DropUnshare [TReuseTok] = Nothing)
valueDropRejectsReuseTok =
  (\(DTFull {notTok}) => absurd notTok,
   \(DTUniqueDeep {notTok}) => absurd notTok,
   \(DTUnshare {notLin}) => absurd notLin,
   Refl, Refl, Refl)

public export
0 unshareRejectsStrictlyLinear :
  (t : Ty) -> isStrictlyLinearTy t = True ->
  (DropTyping DropUnshare [t] -> Void, decideDropTyping DropUnshare [t] = Nothing)
unshareRejectsStrictlyLinear t h =
  (\(DTUnshare {notLin}) => absurd (trans (sym h) notLin),
   rewrite h in Refl)

public export
0 tokenDropOnlyReuseTok :
  {0 t : Ty} -> isReuseTokTy t = False ->
  (DropTyping DropToken [t] -> Void, DropTyping DropMaybeToken [t] -> Void)
tokenDropOnlyReuseTok h =
  (\dt => case dt of DTToken => absurd h,
   \dt => case dt of DTMaybeToken => absurd h)

public export
0 cafMemoRejectsCaptures : (x : Ty) -> (xs : List Ty) -> memoCapturesOk True (x :: xs) = False
cafMemoRejectsCaptures _ _ = Refl

public export
0 nonCafMemoRejectsCapabilities :
  (memoCapturesOk False [TReuseTok] = False,
   memoCapturesOk False [THolePtr TUnit] = False,
   memoCapturesOk False [TFin 0] = False,
   memoCapturesOk False [TVec 0 (TInt W32 Signed)] = False,
   memoCapturesOk False [TInt W64 Signed, TSum 1] = True)
nonCafMemoRejectsCapabilities = (Refl, Refl, Refl, Refl, Refl)

public export
0 shareableManagedNotLinear :
  (t : Ty) -> isShareableManagedTy t = True ->
  (isManagedTy t = True, isStrictlyLinearTy t = False)
shareableManagedNotLinear _ h =
  let (mg, nl) = splitAndTrue h
  in (mg, notTrueIsFalse nl)

public export
0 strictlyLinearNotShareable :
  (t : Ty) -> isStrictlyLinearTy t = True -> isShareableManagedTy t = False
strictlyLinearNotShareable t h = rewrite h in andFalseR (isManagedTy t)

public export
0 memoDelayPhaseLaws :
  (memoDelayPhaseOk True PhPreDefunc = False,
   memoDelayPhaseOk True PhPostDefunc = False,
   memoDelayPhaseOk True PhPostArrays = True,
   allowedInPhase PhPostMemory OpMemoDelay = False,
   (ph : Phase) -> memoDelayPhaseOk False ph = True)
memoDelayPhaseLaws = (Refl, Refl, Refl, Refl, \_ => Refl)

public export
0 immutableResultLaws :
  let e1    = MkTypeEnv [MkSumMeta 0 [[TBool, TBool]] False]
      e2    = MkTypeEnv [MkSumMeta 0 [[TBool, TBool]] False, MkSumMeta 99 [[TBuilder]] False]
      e2Bad = MkTypeEnv [MkSumMeta 0 [[TBool, TBool]] False, MkSumMeta 99 [[TIORef TBool]] False]
      eRec  = MkTypeEnv [MkSumMeta 0 [[], [TInt W64 Signed, TSum 0]] False]
      eMut  = MkTypeEnv [MkSumMeta 0 [[TSum 1]] False, MkSumMeta 1 [[TIORef TBool]] False]
      eEve  = MkTypeEnv [MkSumMeta 0 [[], [TSum 1]] False, MkSumMeta 1 [[TSum 0]] False]
      eCyc  = MkTypeEnv [MkSumMeta 0 [[TSum 1]] False, MkSumMeta 1 [[TSum 0, TIORef TBool]] False]
      eBuf  = MkTypeEnv [MkSumMeta 0 [[TBuffer]] False]
      eLArr = MkTypeEnv [MkSumMeta 0 [[TLArray 1 (TInt W64 Signed)]] False]
      eIArr = MkTypeEnv [MkSumMeta 0 [[TIOArray TBool]] False]
      eArr  = MkTypeEnv [MkSumMeta 0 [[TArray 1 (TInt W64 Signed)]] False]
      eClos = MkTypeEnv [MkSumMeta 0 [[TClosure 0]] False]
      eBld  = MkTypeEnv [MkSumMeta 0 [[TBuilder]] False]
      eHole = MkTypeEnv [MkSumMeta 0 [[THolePtr TUnit]] False]
      eTok  = MkTypeEnv [MkSumMeta 0 [[TReuseTok]] False]
      eSp   = MkTypeEnv [MkSumMeta 1000 [[TBool, TSum 50000]] False, MkSumMeta 50000 [[], [TInt W64 Signed, TSum 1000]] False, MkSumMeta 7 [[TIORef TBool]] False]
      eSpC  = MkTypeEnv [MkSumMeta 100 [[TSum 200]] False, MkSumMeta 200 [[TSum 300]] False, MkSumMeta 300 [[TSum 100, TIORef TBool]] False]
  in (isImmutableResultTy e1 (TSum 0) = True,
      isImmutableResultTy e2 (TSum 0) = True,
      isImmutableResultTy eRec (TSum 0) = True,
      isImmutableResultTy e1 (TProd [TBool, TBool, TBig, TStr]) = True,
      isImmutableResultTy e1 (TMemo (TSum 0)) = True,
      isImmutableResultTy eMut (TSum 0) = False,
      isImmutableResultTy e1 (TSum 42) = False,
      isImmutableResultTy e1 (TMemo TBuffer) = False,
      isImmutableResultTy e1 (TProd [TBool, TIORef TBool]) = False,
      isImmutableResultTy e1 (TArray 1 (TInt W64 Signed)) = False,
      isImmutableResultTy e1 (TLArray 1 (TInt W64 Signed)) = False,
      isImmutableResultTy e1 (TClosure 0) = False,
      isImmutableResultTy e1 (TFin 0) = False,
      isImmutableResultTy e1 (TVec 0 (TInt W32 Signed)) = False,
      isImmutableResultTy eEve (TSum 0) = True,
      isImmutableResultTy eEve (TSum 1) = True,
      isImmutableResultTy eEve (TProd [TSum 0, TSum 1]) = True,
      isImmutableResultTy e1 (TProd [TSum 0, TSum 0]) = True,
      isImmutableResultTy e2Bad (TProd [TSum 0, TSum 0]) = True,
      isImmutableResultTy eCyc (TSum 0) = False,
      isImmutableResultTy eCyc (TSum 1) = False,
      isImmutableResultTy eBuf (TSum 0) = False,
      isImmutableResultTy eLArr (TSum 0) = False,
      isImmutableResultTy eIArr (TSum 0) = False,
      isImmutableResultTy eArr (TSum 0) = False,
      isImmutableResultTy eClos (TSum 0) = False,
      isImmutableResultTy eBld (TSum 0) = False,
      isImmutableResultTy eHole (TSum 0) = False,
      isImmutableResultTy eTok (TSum 0) = False,
      isImmutableResultTy e1 (TProd [TBool, TSum 42]) = False,
      isImmutableResultTy e1 (TMemo (TSum 42)) = False,
      isImmutableResultTy eSp (TSum 1000) = True,
      isImmutableResultTy eSp (TSum 50000) = True,
      isImmutableResultTy eSp (TProd [TSum 1000, TSum 50000]) = True,
      isImmutableResultTy eSp (TSum 7) = False,
      isImmutableResultTy eSpC (TSum 100) = False,
      isImmutableResultTy eSpC (TSum 200) = False,
      isImmutableResultTy eSpC (TSum 300) = False)
immutableResultLaws =
  (Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl,
   Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl,
   Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl,
   Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl)

-- Precomputed per-sum immutable table contract and equivalence with `isImmutableResultTy`

0 elemConsHead : (x : Nat) -> (xs : List Nat) -> elem x (x :: xs) = True
elemConsHead x xs = rewrite equalNatSelf x in Refl

0 elemConsTail : (x, y : Nat) -> (xs : List Nat) -> elem x xs = True -> elem x (y :: xs) = True
elemConsTail x y xs h with (x == y)
  _ | True  = Refl
  _ | False = h

0 elemConsFalse : (x, y : Nat) -> (xs : List Nat) -> (x = y -> Void) -> elem x xs = False -> elem x (y :: xs) = False
elemConsFalse x y xs neq h with (x == y) proof eq
  _ | True  = absurd (neq (equalNatSound x y eq))
  _ | False = h

0 Subset : List Nat -> List Nat -> Type
Subset xs ys = (x : Nat) -> elem x xs = True -> elem x ys = True

0 subRefl : Subset xs xs
subRefl _ h = h

0 subTrans : Subset xs ys -> Subset ys zs -> Subset xs zs
subTrans f g x h = g x (f x h)

0 subCons : (x : Nat) -> Subset xs (x :: xs)
subCons x y h = elemConsTail y x xs h

0 countUnvisited : List SumMeta -> List Nat -> Nat
countUnvisited []        _    = Z
countUnvisited (s :: ss) seen =
  if elem s.sumId seen then countUnvisited ss seen else S (countUnvisited ss seen)

0 countUnvisitedNil : (ss : List SumMeta) -> countUnvisited ss Prelude.Nil = length ss
countUnvisitedNil []        = Refl
countUnvisitedNil (s :: ss) = cong S (countUnvisitedNil ss)

0 countUnvisitedMono : (ss : List SumMeta) -> (a, b : List Nat) -> Subset a b ->
                       LTE (countUnvisited ss b) (countUnvisited ss a)
countUnvisitedMono []        _ _ _   = LTEZero
countUnvisitedMono (s :: ss) a b sub with (elem s.sumId a) proof ea
  _ | True  = rewrite sub s.sumId ea in countUnvisitedMono ss a b sub
  _ | False with (elem s.sumId b)
    _ | True  = lteSuccRight (countUnvisitedMono ss a b sub)
    _ | False = LTESucc (countUnvisitedMono ss a b sub)

0 countUnvisitedStrict : (ss : List SumMeta) -> (sid : Nat) -> (seen : List Nat) -> (sm : SumMeta) ->
                         lookupSum sid ss = Just sm -> elem sid seen = False ->
                         LTE (S (countUnvisited ss (sid :: seen))) (countUnvisited ss seen)
countUnvisitedStrict []        _   _    _  lk _    = absurd lk
countUnvisitedStrict (s :: ss) sid seen sm lk notS with (s.sumId == sid) proof eq
  _ | True =
    let sEq = the (Equal s.sumId sid) (equalNatSound s.sumId sid eq)
    in rewrite sEq in
       rewrite notS in
       LTESucc (countUnvisitedMono ss seen (sid :: seen) (subCons sid))
  _ | False =
    let ih = countUnvisitedStrict ss sid seen sm lk notS
    in case decBool (elem s.sumId seen) of
         Left yes =>
           rewrite yes in ih
         Right no =>
           rewrite no in LTESucc ih
  where
    decBool : (b : Bool) -> Either (b = True) (b = False)
    decBool True  = Left Refl
    decBool False = Right Refl

0 lookupSumAppendJust : (sid : Nat) -> (xs, ys : List SumMeta) -> (sm : SumMeta) ->
                        lookupSum sid xs = Just sm -> lookupSum sid (xs ++ ys) = Just sm
lookupSumAppendJust _   []        _  _  lk = absurd lk
lookupSumAppendJust sid (s :: ss) ys sm lk with (s.sumId == sid)
  _ | True  = lk
  _ | False = lookupSumAppendJust sid ss ys sm lk

public export
0 sumTableVisit : (Nat -> Bool) -> Nat -> () -> Maybe ()
sumTableVisit okSum sid _ = if okSum sid then Just () else Nothing

public export
0 ClosedSumTable : Reachability -> TypeEnv -> (Nat -> Bool) -> Type
ClosedSumTable k env okSum =
  (sid : Nat) -> okSum sid = True ->
  (sm : SumMeta ** (lookupSum sid env.sums = Just sm,
                    inspectSum k (sumTableVisit okSum) sm () = Just ()))

public export
0 MaximalSumTable : Reachability -> TypeEnv -> (Nat -> Bool) -> Type
MaximalSumTable k env okSum =
  (cand : Nat -> Bool) -> ClosedSumTable k env cand ->
  (sid : Nat) -> cand sid = True -> okSum sid = True

0 bindJustInv : (m : Maybe a) -> (f : a -> Maybe b) -> (y : b) ->
                (m >>= f) = Just y -> (x : a ** (m = Just x, f x = Just y))
bindJustInv Nothing  _ _ h = absurd h
bindJustInv (Just x) _ _ h = (x ** (Refl, h))

0 sumTableVisitJust : (p : Nat -> Bool) -> (sid : Nat) -> (u : ()) ->
                      sumTableVisit p sid u = Just () -> p sid = True
sumTableVisitJust p sid _ h with (p sid)
  _ | True  = Refl
  _ | False = absurd h

0 sumTableVisitOfTrue : (p : Nat -> Bool) -> (sid : Nat) -> p sid = True ->
                        sumTableVisit p sid () = Just ()
sumTableVisitOfTrue p sid h = rewrite h in Refl

-- Single structural reduction of `inspectTy ImmutableResult` into its exact
-- dependency list (`runDeps`), eliminating repeated 27-constructor inductions.
0 appAssoc : (xs, ys, zs : List a) -> (xs ++ ys) ++ zs = xs ++ (ys ++ zs)
appAssoc []        _  _  = Refl
appAssoc (x :: xs) ys zs = cong (x ::) (appAssoc xs ys zs)

0 appNilR : (xs : List a) -> xs ++ Prelude.Nil = xs
appNilR []        = Refl
appNilR (x :: xs) = cong (x ::) (appNilR xs)

0 bindEq : (m : Maybe a) -> ((x : a) -> f x = g x) -> (m >>= f) = (m >>= g)
bindEq Nothing  _ = Refl
bindEq (Just x) h = h x

0 bindAssoc : (m : Maybe a) -> (f : a -> Maybe b) -> (g : b -> Maybe c) ->
              ((m >>= f) >>= g) = (m >>= (\x => f x >>= g))
bindAssoc Nothing  _ _ = Refl
bindAssoc (Just _) _ _ = Refl

0 runDeps : (Nat -> a -> Maybe a) -> List Nat -> a -> Maybe a
runDeps _ []        acc = Just acc
runDeps v (d :: ds) acc = runDeps v ds acc >>= v d

0 runDepsNilR : (v : Nat -> a -> Maybe a) -> (m : Maybe a) -> (m >>= runDeps v Prelude.Nil) = m
runDepsNilR _ Nothing  = Refl
runDepsNilR _ (Just _) = Refl

0 runDepsAppend : (v : Nat -> a -> Maybe a) -> (xs, ys : List Nat) -> (acc : a) ->
                  runDeps v (xs ++ ys) acc = (runDeps v ys acc >>= runDeps v xs)
runDepsAppend v []        ys acc = sym (runDepsNilR v (runDeps v ys acc))
runDepsAppend v (x :: xs) ys acc =
  rewrite runDepsAppend v xs ys acc in
  bindAssoc (runDeps v ys acc) (runDeps v xs) (v x)

0 runDepsTableSound : (p : Nat -> Bool) -> (deps : List Nat) ->
                      runDeps (sumTableVisit p) deps () = Just () ->
                      (d : Nat) -> elem d deps = True -> p d = True
runDepsTableSound _ []        _ _ el = absurd el
runDepsTableSound p (x :: xs) h d el =
  let (() ** (hxs, hx)) = bindJustInv (runDeps (sumTableVisit p) xs ()) (sumTableVisit p x) () h
  in case decNat d x of
       Yes eq => rewrite eq in sumTableVisitJust p x () hx
       No neq => runDepsTableSound p xs hxs d (notHead d x xs neq el)
  where
    notHead : (a, b : Nat) -> (rest : List Nat) -> (a = b -> Void) ->
              elem a (b :: rest) = True -> elem a rest = True
    notHead a b rest neq h with (a == b) proof eq
      _ | True  = absurd (neq (equalNatSound a b eq))
      _ | False = h

0 runDepsTableComplete : (p : Nat -> Bool) -> (deps : List Nat) ->
                         ((d : Nat) -> elem d deps = True -> p d = True) ->
                         runDeps (sumTableVisit p) deps () = Just ()
runDepsTableComplete _ []        _  = Refl
runDepsTableComplete p (x :: xs) ok =
  rewrite runDepsTableComplete p xs (\d, el => ok d (elemConsTail d x xs el)) in
  sumTableVisitOfTrue p x (ok x (elemConsHead x xs))

0 runDepsSimOk : (okSum : Nat -> Bool) -> {0 a : Type} -> {0 Inv : a -> Type} ->
                 (v : Nat -> a -> Maybe a) ->
                 ((sid : Nat) -> (acc : a) -> Inv acc -> okSum sid = True ->
                  (acc' : a ** (v sid acc = Just acc', Inv acc'))) ->
                 (deps : List Nat) -> ((d : Nat) -> elem d deps = True -> okSum d = True) ->
                 (acc : a) -> Inv acc -> (acc' : a ** (runDeps v deps acc = Just acc', Inv acc'))
runDepsSimOk _ _ _ [] _ acc inv = (acc ** (Refl, inv))
runDepsSimOk okSum v step (x :: xs) ok acc inv =
  let (mid ** (hxs, invM)) = runDepsSimOk okSum v step xs (\d, el => ok d (elemConsTail d x xs el)) acc inv
      (out ** (hx, invO)) = step x mid invM (ok x (elemConsHead x xs))
  in (out ** (rewrite hxs in hx, invO))

mutual
  0 inspectTyImmAsDeps :
    (t : Ty) -> (ds : List Nat) ->
    Either
      (inspectTy ImmutableResult (\d, xs => Just (d :: xs)) t ds = Nothing,
       {0 a : Type} -> (v : Nat -> a -> Maybe a) -> (acc : a) ->
       inspectTy ImmutableResult v t acc = Nothing)
      (newDeps : List Nat **
       (inspectTy ImmutableResult (\d, xs => Just (d :: xs)) t ds = Just (newDeps ++ ds),
        {0 a : Type} -> (v : Nat -> a -> Maybe a) -> (acc : a) ->
        inspectTy ImmutableResult v t acc = runDeps v newDeps acc))
  inspectTyImmAsDeps (TSum sid) ds = Right ([sid] ** (Refl, \_, _ => Refl))
  inspectTyImmAsDeps (TProd xs) ds = inspectFieldsImmAsDeps xs ds
  inspectTyImmAsDeps (TVec lanes t) ds with (lanes > 0)
    _ | True  = inspectTyImmAsDeps t ds
    _ | False = Left (Refl, \_, _ => Refl)
  inspectTyImmAsDeps (TMemo t) ds = inspectTyImmAsDeps t ds
  inspectTyImmAsDeps (TFin b) ds with (isValidFinBound b)
    _ | True  = Right ([] ** (Refl, \_, _ => Refl))
    _ | False = Left (Refl, \_, _ => Refl)
  inspectTyImmAsDeps (TArray _ _) _  = Left (Refl, \_, _ => Refl)
  inspectTyImmAsDeps (TLArray _ _) _ = Left (Refl, \_, _ => Refl)
  inspectTyImmAsDeps (TClosure _) _  = Left (Refl, \_, _ => Refl)
  inspectTyImmAsDeps TBuilder _      = Left (Refl, \_, _ => Refl)
  inspectTyImmAsDeps TBuffer _       = Left (Refl, \_, _ => Refl)
  inspectTyImmAsDeps (TIORef _) _    = Left (Refl, \_, _ => Refl)
  inspectTyImmAsDeps (TIOArray _) _  = Left (Refl, \_, _ => Refl)
  inspectTyImmAsDeps (THolePtr _) _  = Left (Refl, \_, _ => Refl)
  inspectTyImmAsDeps TReuseTok _     = Left (Refl, \_, _ => Refl)
  inspectTyImmAsDeps TUnit _         = Right ([] ** (Refl, \_, _ => Refl))
  inspectTyImmAsDeps TBool _         = Right ([] ** (Refl, \_, _ => Refl))
  inspectTyImmAsDeps (TInt _ _) _    = Right ([] ** (Refl, \_, _ => Refl))
  inspectTyImmAsDeps TF64 _          = Right ([] ** (Refl, \_, _ => Refl))
  inspectTyImmAsDeps TChar _         = Right ([] ** (Refl, \_, _ => Refl))
  inspectTyImmAsDeps TBig _          = Right ([] ** (Refl, \_, _ => Refl))
  inspectTyImmAsDeps TStr _          = Right ([] ** (Refl, \_, _ => Refl))
  inspectTyImmAsDeps TF32 _          = Right ([] ** (Refl, \_, _ => Refl))
  inspectTyImmAsDeps TF16 _          = Right ([] ** (Refl, \_, _ => Refl))
  inspectTyImmAsDeps TBF16 _         = Right ([] ** (Refl, \_, _ => Refl))
  inspectTyImmAsDeps TF8E4M3 _       = Right ([] ** (Refl, \_, _ => Refl))
  inspectTyImmAsDeps TF8E5M2 _       = Right ([] ** (Refl, \_, _ => Refl))
  inspectTyImmAsDeps (TPacked4 _) _  = Right ([] ** (Refl, \_, _ => Refl))

  0 inspectFieldsImmAsDeps :
    (xs : List Ty) -> (ds : List Nat) ->
    Either
      (inspectFields ImmutableResult (\d, ys => Just (d :: ys)) xs ds = Nothing,
       {0 a : Type} -> (v : Nat -> a -> Maybe a) -> (acc : a) ->
       inspectFields ImmutableResult v xs acc = Nothing)
      (newDeps : List Nat **
       (inspectFields ImmutableResult (\d, ys => Just (d :: ys)) xs ds = Just (newDeps ++ ds),
        {0 a : Type} -> (v : Nat -> a -> Maybe a) -> (acc : a) ->
        inspectFields ImmutableResult v xs acc = runDeps v newDeps acc))
  inspectFieldsImmAsDeps [] _ = Right ([] ** (Refl, \_, _ => Refl))
  inspectFieldsImmAsDeps (x :: xs) ds = case inspectTyImmAsDeps x ds of
    Left (hx, vx) => Left (rewrite hx in Refl, \v, acc => rewrite vx v acc in Refl)
    Right (dx ** (hx, vx)) => case inspectFieldsImmAsDeps xs (dx ++ ds) of
      Left (hxs, vxs) => Left (rewrite hx in hxs, \v, acc => rewrite vx v acc in bindNothing (runDeps v dx acc) (vxs v))
      Right (dxs ** (hxs, vxs)) =>
        Right (dxs ++ dx **
          (rewrite hx in rewrite hxs in cong Just (sym (appAssoc dxs dx ds)),
           \v, acc => rewrite vx v acc in rewrite runDepsAppend v dxs dx acc in bindEq (runDeps v dx acc) (vxs v)))

  0 inspectCtorsImmAsDeps :
    (cs : List (List Ty)) -> (ds : List Nat) ->
    Either
      (inspectCtors ImmutableResult (\d, ys => Just (d :: ys)) cs ds = Nothing,
       {0 a : Type} -> (v : Nat -> a -> Maybe a) -> (acc : a) ->
       inspectCtors ImmutableResult v cs acc = Nothing)
      (newDeps : List Nat **
       (inspectCtors ImmutableResult (\d, ys => Just (d :: ys)) cs ds = Just (newDeps ++ ds),
        {0 a : Type} -> (v : Nat -> a -> Maybe a) -> (acc : a) ->
        inspectCtors ImmutableResult v cs acc = runDeps v newDeps acc))
  inspectCtorsImmAsDeps [] _ = Right ([] ** (Refl, \_, _ => Refl))
  inspectCtorsImmAsDeps (c :: cs) ds = case inspectFieldsImmAsDeps c ds of
    Left (hc, vc) => Left (rewrite hc in Refl, \v, acc => rewrite vc v acc in Refl)
    Right (dc ** (hc, vc)) => case inspectCtorsImmAsDeps cs (dc ++ ds) of
      Left (hcs, vcs) => Left (rewrite hc in hcs, \v, acc => rewrite vc v acc in bindNothing (runDeps v dc acc) (vcs v))
      Right (dcs ** (hcs, vcs)) =>
        Right (dcs ++ dc **
          (rewrite hc in rewrite hcs in cong Just (sym (appAssoc dcs dc ds)),
           \v, acc => rewrite vc v acc in rewrite runDepsAppend v dcs dc acc in bindEq (runDeps v dc acc) (vcs v)))

-- Public erased bridges connecting `inspectCtors`/`inspectTy ImmutableResult`
-- dependency collection to any visitor or per-sum lookup table.
public export
0 inspectCtorsImmDepsNone :
  (cs : List (List Ty)) ->
  inspectCtors ImmutableResult (\d, ys => Just (d :: ys)) cs Prelude.Nil = Nothing ->
  {0 a : Type} -> (v : Nat -> a -> Maybe a) -> (acc : a) ->
  inspectCtors ImmutableResult v cs acc = Nothing
inspectCtorsImmDepsNone cs h v acc = case inspectCtorsImmAsDeps cs Prelude.Nil of
  Left (_, vNone) => vNone v acc
  Right (deps ** (hJust, _)) => absurd (trans (sym h) hJust)

public export
0 inspectCtorsImmDepsTable :
  (cs : List (List Ty)) -> (deps : List Nat) ->
  inspectCtors ImmutableResult (\d, ys => Just (d :: ys)) cs Prelude.Nil = Just deps ->
  (okSum : Nat -> Bool) ->
  (inspectCtors ImmutableResult (sumTableVisit okSum) cs () = Just () ->
     (d : Nat) -> elem d deps = True -> okSum d = True,
   ((d : Nat) -> elem d deps = True -> okSum d = True) ->
     inspectCtors ImmutableResult (sumTableVisit okSum) cs () = Just ())
inspectCtorsImmDepsTable cs deps h okSum = case inspectCtorsImmAsDeps cs Prelude.Nil of
  Left (hNone, _) => absurd (trans (sym h) hNone)
  Right (nd ** (hJust, vEq)) =>
    let eqD = the (Equal deps nd) (trans (justInj (trans (sym h) hJust)) (appNilR nd))
    in (\ok, d, el => runDepsTableSound okSum nd (rewrite sym (vEq (sumTableVisit okSum) ()) in ok) d (rewrite sym eqD in el)
       , \all => rewrite vEq (sumTableVisit okSum) () in runDepsTableComplete okSum nd (\d, el => all d (rewrite eqD in el)))
  where
    justInj : {0 x, y : b} -> Just x = Just y -> x = y
    justInj Refl = Refl

public export
0 inspectTyImmDepsNone :
  (t : Ty) ->
  inspectTy ImmutableResult (\d, ys => Just (d :: ys)) t Prelude.Nil = Nothing ->
  {0 a : Type} -> (v : Nat -> a -> Maybe a) -> (acc : a) ->
  inspectTy ImmutableResult v t acc = Nothing
inspectTyImmDepsNone t h v acc = case inspectTyImmAsDeps t Prelude.Nil of
  Left (_, vNone) => vNone v acc
  Right (deps ** (hJust, _)) => absurd (trans (sym h) hJust)

public export
0 inspectTyImmDepsTable :
  (t : Ty) -> (deps : List Nat) ->
  inspectTy ImmutableResult (\d, ys => Just (d :: ys)) t Prelude.Nil = Just deps ->
  (okSum : Nat -> Bool) ->
  (inspectTy ImmutableResult (sumTableVisit okSum) t () = Just () ->
     (d : Nat) -> elem d deps = True -> okSum d = True,
   ((d : Nat) -> elem d deps = True -> okSum d = True) ->
     inspectTy ImmutableResult (sumTableVisit okSum) t () = Just ())
inspectTyImmDepsTable t deps h okSum = case inspectTyImmAsDeps t Prelude.Nil of
  Left (hNone, _) => absurd (trans (sym h) hNone)
  Right (nd ** (hJust, vEq)) =>
    let eqD = the (Equal deps nd) (trans (justInj (trans (sym h) hJust)) (appNilR nd))
    in (\ok, d, el => runDepsTableSound okSum nd (rewrite sym (vEq (sumTableVisit okSum) ()) in ok) d (rewrite sym eqD in el)
       , \all => rewrite vEq (sumTableVisit okSum) () in runDepsTableComplete okSum nd (\d, el => all d (rewrite eqD in el)))
  where
    justInj : {0 x, y : b} -> Just x = Just y -> x = y
    justInj Refl = Refl

-- Derived monotonicity, simulation, and visit-step laws via `inspectTyImmAsDeps`.
0 inspectTyImmMono : (p, q : Nat -> Bool) -> ((sid : Nat) -> p sid = True -> q sid = True) ->
                   (t : Ty) -> inspectTy ImmutableResult (sumTableVisit p) t () = Just () ->
                   inspectTy ImmutableResult (sumTableVisit q) t () = Just ()
inspectTyImmMono p q pq t h = case inspectTyImmAsDeps t Prelude.Nil of
  Left (_, vNone) => absurd (trans (sym h) (vNone (sumTableVisit p) ()))
  Right (nd ** (_, vEq)) =>
    rewrite vEq (sumTableVisit q) () in
    runDepsTableComplete q nd (\d, el => pq d (runDepsTableSound p nd (rewrite sym (vEq (sumTableVisit p) ()) in h) d el))

0 inspectCtorsImmMono : (p, q : Nat -> Bool) -> ((sid : Nat) -> p sid = True -> q sid = True) ->
                      (cs : List (List Ty)) -> inspectCtors ImmutableResult (sumTableVisit p) cs () = Just () ->
                      inspectCtors ImmutableResult (sumTableVisit q) cs () = Just ()
inspectCtorsImmMono p q pq cs h = case inspectCtorsImmAsDeps cs Prelude.Nil of
  Left (_, vNone) => absurd (trans (sym h) (vNone (sumTableVisit p) ()))
  Right (nd ** (_, vEq)) =>
    rewrite vEq (sumTableVisit q) () in
    runDepsTableComplete q nd (\d, el => pq d (runDepsTableSound p nd (rewrite sym (vEq (sumTableVisit p) ()) in h) d el))

0 ValidImmStep : TypeEnv -> List Nat -> List Nat -> Type
ValidImmStep env seen out =
  (Subset seen out,
   (u : Nat) -> elem u out = True -> elem u seen = False ->
   (sm : SumMeta ** (lookupSum u env.sums = Just sm,
                     inspectCtors ImmutableResult (sumTableVisit (\x => elem x out)) sm.ctors () = Just ())))

0 validImmStepRefl : ValidImmStep env seen seen
validImmStepRefl = (subRefl, \_, yin, yout => absurd (trans (sym yin) yout))

0 validImmStepTrans : ValidImmStep env a b -> ValidImmStep env b c -> ValidImmStep env a c
validImmStepTrans (subAB, clAB) (subBC, clBC) =
  (subTrans subAB subBC,
   \u, uc, notA => case decBool (elem u b) of
     Left ub =>
       let (sm ** (lk, ins)) = clAB u ub notA
       in (sm ** (lk, inspectCtorsImmMono (\x => elem x b) (\x => elem x c) subBC sm.ctors ins))
     Right notB => clBC u uc notB)
  where
    decBool : (x : Bool) -> Either (x = True) (x = False)
    decBool True  = Left Refl
    decBool False = Right Refl

0 runDepsVisitStep :
  (env : TypeEnv) -> (v : Nat -> List Nat -> Maybe (List Nat)) ->
  ((sid : Nat) -> (s, s' : List Nat) -> v sid s = Just s' -> (ValidImmStep env s s', elem sid s' = True)) ->
  (deps : List Nat) -> (seen, out : List Nat) ->
  runDeps v deps seen = Just out ->
  (ValidImmStep env seen out, (d : Nat) -> elem d deps = True -> elem d out = True)
runDepsVisitStep _ _ _ [] seen out h = case h of Refl => (validImmStepRefl, \_, el => absurd el)
runDepsVisitStep env v vLaw (d :: ds) seen out h =
  let (mid ** (hds, hd)) = bindJustInv (runDeps v ds seen) (v d) out h
      (vs1, inDs) = runDepsVisitStep env v vLaw ds seen mid hds
      (vs2, inD) = vLaw d mid out hd
  in (validImmStepTrans vs1 vs2, \x, el => case decNat x d of
        Yes eq => rewrite eq in inD
        No neq => fst vs2 x (inDs x (notHead x d ds neq el)))
  where
    notHead : (a, b : Nat) -> (rest : List Nat) -> (a = b -> Void) ->
              elem a (b :: rest) = True -> elem a rest = True
    notHead a b rest neq h with (a == b) proof eq
      _ | True  = absurd (neq (equalNatSound a b eq))
      _ | False = h

0 visitSumImmSound :
  (env : TypeEnv) -> (fuel : List SumMeta) ->
  (sid : Nat) -> (seen, out : List Nat) ->
  visitSum ImmutableResult env fuel sid seen = Just out ->
  (ValidImmStep env seen out, elem sid out = True)
visitSumImmSound _ [] sid seen out h with (elem sid seen) proof el
  _ | True  = case h of Refl => (validImmStepRefl, el)
  _ | False = absurd h
visitSumImmSound env (_ :: rest) sid seen out h with (elem sid seen) proof el
  _ | True  = case h of Refl => (validImmStepRefl, el)
  _ | False =
    let (sm ** (lk, ins)) = bindJustInv (lookupSum sid env.sums) (\sm => inspectCtors ImmutableResult (visitSum ImmutableResult env rest) sm.ctors (sid :: seen)) out h
    in case inspectCtorsImmAsDeps sm.ctors Prelude.Nil of
         Left (_, vNone) => absurd (trans (sym ins) (vNone (visitSum ImmutableResult env rest) (sid :: seen)))
         Right (nd ** (_, vEq)) =>
           let ((subOut, clOut), allIn) = runDepsVisitStep env (visitSum ImmutableResult env rest) (visitSumImmSound env rest) nd (sid :: seen) out (rewrite sym (vEq (visitSum ImmutableResult env rest) (sid :: seen)) in ins)
               okSm = rewrite vEq (sumTableVisit (\x => elem x out)) () in runDepsTableComplete (\x => elem x out) nd allIn
               subSeenOut : Subset seen out
               subSeenOut x hx = subOut x (elemConsTail x sid seen hx)
               clSeenOut : (u : Nat) -> elem u out = True -> elem u seen = False ->
                           (sm' : SumMeta ** (lookupSum u env.sums = Just sm', inspectCtors ImmutableResult (sumTableVisit (\x => elem x out)) sm'.ctors () = Just ()))
               clSeenOut u uIn uNotSeen = case decNat u sid of
                 Yes eqS => (sm ** (rewrite eqS in lk, okSm))
                 No  neq => clOut u uIn (elemConsFalse u sid seen neq uNotSeen)
           in ((subSeenOut, clSeenOut), subOut sid (elemConsHead sid seen))

0 visitSumImmComplete :
  (env : TypeEnv) -> (okSum : Nat -> Bool) ->
  ClosedSumTable ImmutableResult env okSum ->
  (fuel : List SumMeta) -> (sid : Nat) -> (seen : List Nat) ->
  LTE (countUnvisited env.sums seen) (length fuel) ->
  okSum sid = True ->
  (out : List Nat ** (visitSum ImmutableResult env fuel sid seen = Just out, Subset seen out))
visitSumImmComplete env okSum cl [] sid seen bud okSid with (elem sid seen) proof el
  _ | True  = (seen ** (Refl, subRefl))
  _ | False =
    let (sm ** (lk, _)) = cl sid okSid
    in absurd (transitive (countUnvisitedStrict env.sums sid seen sm lk el) bud)
visitSumImmComplete env okSum cl (_ :: rest) sid seen bud okSid with (elem sid seen) proof el
  _ | True  = (seen ** (Refl, subRefl))
  _ | False =
    let (sm ** (lk, okSm)) = cl sid okSid
        bud' = fromLteSucc (transitive (countUnvisitedStrict env.sums sid seen sm lk el) bud)
    in case inspectCtorsImmAsDeps sm.ctors Prelude.Nil of
         Left (_, vNone) => absurd (trans (sym okSm) (vNone (sumTableVisit okSum) ()))
         Right (nd ** (_, vEq)) =>
           let okDeps = runDepsTableSound okSum nd (rewrite sym (vEq (sumTableVisit okSum) ()) in okSm)
               Inv : List Nat -> Type
               Inv s = (Subset (sid :: seen) s, LTE (countUnvisited env.sums s) (length rest))
               step : (u : Nat) -> (s : List Nat) -> Inv s -> okSum u = True ->
                      (s' : List Nat ** (visitSum ImmutableResult env rest u s = Just s', Inv s'))
               step u s (subS, budS) okU =
                 let (s' ** (hv, subSS')) = visitSumImmComplete env okSum cl rest u s budS okU
                 in (s' ** (hv, (\x, hx => subSS' x (subS x hx), transitive (countUnvisitedMono env.sums s s' subSS') budS)))
           in case runDepsSimOk okSum (visitSum ImmutableResult env rest) step nd okDeps (sid :: seen) (\_, hx => hx, bud') of
                (out ** (hRun, (subOut, _))) =>
                  (out ** (rewrite lk in rewrite vEq (visitSum ImmutableResult env rest) (sid :: seen) in hRun,
                           \x, hx => subOut x (elemConsTail x sid seen hx)))

0 inspectTyImmVisitClosed :
  (env : TypeEnv) -> (fuel : List SumMeta) ->
  (t : Ty) -> (final : List Nat) ->
  inspectTy ImmutableResult (visitSum ImmutableResult env fuel) t Prelude.Nil = Just final ->
  (ClosedSumTable ImmutableResult env (\x => elem x final), inspectTy ImmutableResult (sumTableVisit (\x => elem x final)) t () = Just ())
inspectTyImmVisitClosed env fuel t final h = case inspectTyImmAsDeps t Prelude.Nil of
  Left (_, vNone) => absurd (trans (sym h) (vNone (visitSum ImmutableResult env fuel) Prelude.Nil))
  Right (nd ** (_, vEq)) =>
    let ((_, cl), allIn) = runDepsVisitStep env (visitSum ImmutableResult env fuel) (visitSumImmSound env fuel) nd Prelude.Nil final (rewrite sym (vEq (visitSum ImmutableResult env fuel) Prelude.Nil) in h)
    in (\u, uIn => cl u uIn Refl, rewrite vEq (sumTableVisit (\x => elem x final)) () in runDepsTableComplete (\x => elem x final) nd allIn)

0 closedTableImpliesImmutable :
  (env : TypeEnv) -> (okSum : Nat -> Bool) ->
  ClosedSumTable ImmutableResult env okSum ->
  (t : Ty) -> inspectTy ImmutableResult (sumTableVisit okSum) t () = Just () ->
  isImmutableResultTy env t = True
closedTableImpliesImmutable env okSum cl t okT = case inspectTyImmAsDeps t Prelude.Nil of
  Left (_, vNone) => absurd (trans (sym okT) (vNone (sumTableVisit okSum) ()))
  Right (nd ** (_, vEq)) =>
    let okDeps = runDepsTableSound okSum nd (rewrite sym (vEq (sumTableVisit okSum) ()) in okT)
        step : (sid : Nat) -> (s : List Nat) ->
               LTE (countUnvisited env.sums s) (length env.sums) -> okSum sid = True ->
               (s' : List Nat ** (visitSum ImmutableResult env env.sums sid s = Just s',
                                  LTE (countUnvisited env.sums s') (length env.sums)))
        step sid s bud okSid =
          let (s' ** (hv, sub)) = visitSumImmComplete env okSum cl env.sums sid s bud okSid
          in (s' ** (hv, transitive (countUnvisitedMono env.sums s s' sub) bud))
        init : LTE (countUnvisited env.sums Prelude.Nil) (length env.sums)
        init = rewrite countUnvisitedNil env.sums in reflexive
    in case runDepsSimOk okSum (visitSum ImmutableResult env env.sums) step nd okDeps Prelude.Nil init of
         (_ ** (hRun, _)) => rewrite vEq (visitSum ImmutableResult env env.sums) Prelude.Nil in rewrite hRun in Refl

public export
0 immutableTableExact :
  (env : TypeEnv) -> (okSum : Nat -> Bool) ->
  ClosedSumTable ImmutableResult env okSum ->
  MaximalSumTable ImmutableResult env okSum ->
  (t : Ty) ->
  isJust (inspectTy ImmutableResult (sumTableVisit okSum) t ()) = isImmutableResultTy env t
immutableTableExact env okSum cl mx t with (inspectTy ImmutableResult (sumTableVisit okSum) t ()) proof ht
  _ | Just () with (inspectTy ImmutableResult (visitSum ImmutableResult env env.sums) t Prelude.Nil) proof hv
    _ | Just _  = Refl
    _ | Nothing =
      let eq = closedTableImpliesImmutable env okSum cl t ht
      in absurd (trans (sym eq) (cong isJust hv))
  _ | Nothing with (inspectTy ImmutableResult (visitSum ImmutableResult env env.sums) t Prelude.Nil) proof hv
    _ | Nothing = Refl
    _ | Just final =
      let (clF, okF) = inspectTyImmVisitClosed env env.sums t final hv
          okT = inspectTyImmMono (\x => elem x final) okSum (mx (\x => elem x final) clF) t okF
      in absurd (trans (sym ht) okT)

public export
0 immutableResultAppendTrue :
  (env : TypeEnv) -> (extra : List SumMeta) -> (t : Ty) ->
  isImmutableResultTy env t = True ->
  isImmutableResultTy (MkTypeEnv (env.sums ++ extra)) t = True
immutableResultAppendTrue env extra t h with (inspectTy ImmutableResult (visitSum ImmutableResult env env.sums) t Prelude.Nil) proof hv
  _ | Nothing = absurd h
  _ | Just final =
    let (clF, okF) = inspectTyImmVisitClosed env env.sums t final hv
        clExt : ClosedSumTable ImmutableResult (MkTypeEnv (env.sums ++ extra)) (\x => elem x final)
        clExt sid sIn =
          let (sm ** (lk, okSm)) = clF sid sIn
          in (sm ** (lookupSumAppendJust sid env.sums extra sm lk, okSm))
    in closedTableImpliesImmutable (MkTypeEnv (env.sums ++ extra)) (\x => elem x final) clExt t okF

mutual
  0 inspectTyImmAndDom :
    (s, dom : Nat -> Bool) -> (t : Ty) ->
    inspectTy ImmutableResult (sumTableVisit s) t () = Just () ->
    inspectTy (Undeclared (const True)) (sumTableVisit dom) t () = Just () ->
    inspectTy ImmutableResult (sumTableVisit (\x => s x && dom x)) t () = Just ()
  inspectTyImmAndDom s dom (TSum sid) hs hd =
    sumTableVisitOfTrue (\x => s x && dom x) sid (rewrite sumTableVisitJust s sid () hs in sumTableVisitJust dom sid () hd)
  inspectTyImmAndDom s dom (TProd xs) hs hd = inspectFieldsImmAndDom s dom xs hs hd
  inspectTyImmAndDom s dom (TVec lanes t) hs hd with (lanes > 0)
    _ | True  = inspectTyImmAndDom s dom t hs hd
    _ | False = absurd hs
  inspectTyImmAndDom s dom (TMemo t) hs hd = inspectTyImmAndDom s dom t hs hd
  inspectTyImmAndDom _ _ (TFin b) hs _ with (isValidFinBound b)
    _ | True  = Refl
    _ | False = absurd hs
  inspectTyImmAndDom _ _ (TArray _ _) hs _ = absurd hs
  inspectTyImmAndDom _ _ (TLArray _ _) hs _ = absurd hs
  inspectTyImmAndDom _ _ (TClosure _) hs _ = absurd hs
  inspectTyImmAndDom _ _ TBuilder hs _ = absurd hs
  inspectTyImmAndDom _ _ TBuffer hs _ = absurd hs
  inspectTyImmAndDom _ _ (TIORef _) hs _ = absurd hs
  inspectTyImmAndDom _ _ (TIOArray _) hs _ = absurd hs
  inspectTyImmAndDom _ _ (THolePtr _) hs _ = absurd hs
  inspectTyImmAndDom _ _ TReuseTok hs _ = absurd hs
  inspectTyImmAndDom _ _ TUnit _ _ = Refl
  inspectTyImmAndDom _ _ TBool _ _ = Refl
  inspectTyImmAndDom _ _ (TInt _ _) _ _ = Refl
  inspectTyImmAndDom _ _ TF64 _ _ = Refl
  inspectTyImmAndDom _ _ TChar _ _ = Refl
  inspectTyImmAndDom _ _ TBig _ _ = Refl
  inspectTyImmAndDom _ _ TStr _ _ = Refl
  inspectTyImmAndDom _ _ TF32 _ _ = Refl
  inspectTyImmAndDom _ _ TF16 _ _ = Refl
  inspectTyImmAndDom _ _ TBF16 _ _ = Refl
  inspectTyImmAndDom _ _ TF8E4M3 _ _ = Refl
  inspectTyImmAndDom _ _ TF8E5M2 _ _ = Refl
  inspectTyImmAndDom _ _ (TPacked4 _) _ _ = Refl

  0 inspectFieldsImmAndDom :
    (s, dom : Nat -> Bool) -> (xs : List Ty) ->
    inspectFields ImmutableResult (sumTableVisit s) xs () = Just () ->
    inspectFields (Undeclared (const True)) (sumTableVisit dom) xs () = Just () ->
    inspectFields ImmutableResult (sumTableVisit (\x => s x && dom x)) xs () = Just ()
  inspectFieldsImmAndDom _ _ [] _ _ = Refl
  inspectFieldsImmAndDom s dom (x :: xs) hs hd =
    let (() ** (hx1, hxs1)) = bindJustInv (inspectTy ImmutableResult (sumTableVisit s) x ()) (inspectFields ImmutableResult (sumTableVisit s) xs) () hs
        (() ** (hx2, hxs2)) = bindJustInv (inspectTy (Undeclared (const True)) (sumTableVisit dom) x ()) (inspectFields (Undeclared (const True)) (sumTableVisit dom) xs) () hd
    in rewrite inspectTyImmAndDom s dom x hx1 hx2 in inspectFieldsImmAndDom s dom xs hxs1 hxs2

  0 inspectCtorsImmAndDom :
    (s, dom : Nat -> Bool) -> (cs : List (List Ty)) ->
    inspectCtors ImmutableResult (sumTableVisit s) cs () = Just () ->
    inspectCtors (Undeclared (const True)) (sumTableVisit dom) cs () = Just () ->
    inspectCtors ImmutableResult (sumTableVisit (\x => s x && dom x)) cs () = Just ()
  inspectCtorsImmAndDom _ _ [] _ _ = Refl
  inspectCtorsImmAndDom s dom (c :: cs) hs hd =
    let (() ** (hc1, hcs1)) = bindJustInv (inspectFields ImmutableResult (sumTableVisit s) c ()) (inspectCtors ImmutableResult (sumTableVisit s) cs) () hs
        (() ** (hc2, hcs2)) = bindJustInv (inspectFields (Undeclared (const True)) (sumTableVisit dom) c ()) (inspectCtors (Undeclared (const True)) (sumTableVisit dom) cs) () hd
    in rewrite inspectFieldsImmAndDom s dom c hc1 hc2 in inspectCtorsImmAndDom s dom cs hcs1 hcs2

0 immutableResultEnvDir :
  (env1, env2 : TypeEnv) -> (dom : Nat -> Bool) -> (t : Ty) ->
  inspectTy (Undeclared (const True)) (sumTableVisit dom) t () = Just () ->
  ((u : Nat) -> dom u = True -> lookupSum u env1.sums = lookupSum u env2.sums) ->
  ((u : Nat) -> (sm : SumMeta) -> dom u = True -> lookupSum u env1.sums = Just sm ->
   inspectSum (Undeclared (const True)) (sumTableVisit dom) sm () = Just ()) ->
  isImmutableResultTy env1 t = True -> isImmutableResultTy env2 t = True
immutableResultEnvDir env1 env2 dom t tDom eqLk domCl h1 with (inspectTy ImmutableResult (visitSum ImmutableResult env1 env1.sums) t Prelude.Nil) proof hv
  _ | Nothing = absurd h1
  _ | Just final =
    let (clF, okF) = inspectTyImmVisitClosed env1 env1.sums t final hv
        sAnd : Nat -> Bool
        sAnd x = elem x final && dom x
        clAnd : ClosedSumTable ImmutableResult env2 sAnd
        clAnd u uAnd =
          let (uF, dU) = splitAndTrue uAnd
              (sm ** (lk1, okSm)) = clF u uF
              lk2 = rewrite sym (eqLk u dU) in lk1
              smDom = domCl u sm dU lk1
          in (sm ** (lk2, inspectCtorsImmAndDom (\x => elem x final) dom sm.ctors okSm smDom))
    in closedTableImpliesImmutable env2 sAnd clAnd t (inspectTyImmAndDom (\x => elem x final) dom t okF tDom)

public export
0 immutableResultEnvAgree :
  (env1, env2 : TypeEnv) -> (dom : Nat -> Bool) -> (t : Ty) ->
  inspectTy (Undeclared (const True)) (sumTableVisit dom) t () = Just () ->
  ((u : Nat) -> dom u = True -> lookupSum u env1.sums = lookupSum u env2.sums) ->
  ((u : Nat) -> (sm : SumMeta) -> dom u = True -> lookupSum u env1.sums = Just sm ->
   inspectSum (Undeclared (const True)) (sumTableVisit dom) sm () = Just ()) ->
  isImmutableResultTy env1 t = isImmutableResultTy env2 t
immutableResultEnvAgree env1 env2 dom t tDom eqLk domCl =
  let fwd = immutableResultEnvDir env1 env2 dom t tDom eqLk domCl
      bwd = immutableResultEnvDir env2 env1 dom t tDom
              (\u, d => sym (eqLk u d))
              (\u, sm, d, lk2 => domCl u sm d (rewrite eqLk u d in lk2))
  in go (isImmutableResultTy env1 t) (isImmutableResultTy env2 t) Refl Refl fwd bwd
  where
    go : (b1, b2 : Bool) -> isImmutableResultTy env1 t = b1 -> isImmutableResultTy env2 t = b2 ->
         (isImmutableResultTy env1 t = True -> isImmutableResultTy env2 t = True) ->
         (isImmutableResultTy env2 t = True -> isImmutableResultTy env1 t = True) ->
         isImmutableResultTy env1 t = isImmutableResultTy env2 t
    go True  True  e1 e2 _ _ = trans e1 (sym e2)
    go False False e1 e2 _ _ = trans e1 (sym e2)
    go True  False e1 e2 f _ = absurd (trans (sym e2) (f e1))
    go False True  e1 e2 _ b = absurd (trans (sym e1) (b e2))

public export
0 immutableResultRejectsOmittedSum :
  (env : TypeEnv) -> (sid : Nat) -> lookupSum sid env.sums = Nothing ->
  isImmutableResultTy env (TSum sid) = False
immutableResultRejectsOmittedSum (MkTypeEnv []) _ _ = Refl
immutableResultRejectsOmittedSum (MkTypeEnv (_ :: _)) sid lk =
  rewrite lk in Refl

public export
0 immutableResultRejectsMutableSum :
  (env : TypeEnv) -> (sid : Nat) -> (sm : SumMeta) ->
  lookupSum sid env.sums = Just sm ->
  inspectSum ImmutableResult (\_, _ => Just ()) sm () = Nothing ->
  isImmutableResultTy env (TSum sid) = False
immutableResultRejectsMutableSum (MkTypeEnv []) _ _ lk _ = absurd lk
immutableResultRejectsMutableSum (MkTypeEnv (s :: rest)) sid sm lk bad =
  case inspectCtorsImmAsDeps sm.ctors Prelude.Nil of
    Left (_, vNone) => rewrite lk in rewrite vNone (visitSum ImmutableResult (MkTypeEnv (s :: rest)) rest) [sid] in Refl
    Right (nd ** (_, vEq)) =>
      absurd (trans (sym bad) (trans (vEq (\_, _ => Just ()) ()) (runDepsTableComplete (\_ => True) nd (\_, _ => Refl))))

-- HQ 16:37 UTC: Erased reverse-edge fixed-point, closure, maximality, and queue-drain laws
-- directly modeling A3's `Arena.computeImmutableSums` (sparse IDs and recursive components).
public export
0 rowsToSums : List (Nat, List (List Ty)) -> List SumMeta
rowsToSums []               = []
rowsToSums ((sid, cs) :: r) = MkSumMeta sid cs False :: rowsToSums r

public export
0 rowsTypeEnv : List (Nat, List (List Ty)) -> TypeEnv
rowsTypeEnv rows = MkTypeEnv (rowsToSums rows)

0 lookupSumRowsMeta : (rows : List (Nat, List (List Ty))) -> (sid : Nat) -> (sm : SumMeta) ->
                      lookupSum sid (rowsToSums rows) = Just sm ->
                      (cs : List (List Ty) ** sm = MkSumMeta sid cs False)
lookupSumRowsMeta [] _ _ lk = absurd lk
lookupSumRowsMeta ((s, cs) :: rest) sid sm lk with (s == sid) proof eq
  _ | True  = case lk of Refl => (cs ** rewrite equalNatSound s sid eq in Refl)
  _ | False = lookupSumRowsMeta rest sid sm lk

0 lengthRowsToSums : (xs : List (Nat, List (List Ty))) -> length (rowsToSums xs) = length xs
lengthRowsToSums []        = Refl
lengthRowsToSums ((_, _) :: xs) = cong S (lengthRowsToSums xs)

public export
data ForcedBad : List (Nat, List (List Ty)) -> Nat -> Type where
  FBDirect :
    lookupSum sid (rowsTypeEnv rows).sums = Just (MkSumMeta sid cs False) ->
    inspectCtors ImmutableResult (\d, xs => Just (d :: xs)) cs Prelude.Nil = Nothing ->
    ForcedBad rows sid
  FBUndeclared :
    lookupSum sid (rowsTypeEnv rows).sums = Just (MkSumMeta sid cs False) ->
    inspectCtors ImmutableResult (\d, xs => Just (d :: xs)) cs Prelude.Nil = Just deps ->
    elem d deps = True ->
    lookupSum d (rowsTypeEnv rows).sums = Nothing ->
    ForcedBad rows sid
  FBDep :
    lookupSum sid (rowsTypeEnv rows).sums = Just (MkSumMeta sid cs False) ->
    inspectCtors ImmutableResult (\d, xs => Just (d :: xs)) cs Prelude.Nil = Just deps ->
    elem d deps = True ->
    ForcedBad rows d ->
    ForcedBad rows sid

public export
0 forcedBadNotInClosed :
  (rows : List (Nat, List (List Ty))) -> (cand : Nat -> Bool) ->
  ClosedSumTable ImmutableResult (rowsTypeEnv rows) cand ->
  (sid : Nat) -> ForcedBad rows sid -> cand sid = False
forcedBadNotInClosed rows cand cl sid fb with (cand sid) proof hc
  _ | False = Refl
  _ | True =
    let (sm ** (lkC, okSm)) = cl sid hc
    in case fb of
      FBDirect lkF hNone =>
        let eqSm = justInj (trans (sym lkC) lkF)
            okNone = inspectCtorsImmDepsNone _ hNone (sumTableVisit cand) ()
            okF = replace {p = \m => inspectCtors ImmutableResult (sumTableVisit cand) m.ctors () = Just ()} eqSm okSm
        in absurd (trans (sym okF) okNone)
      FBUndeclared lkF hDeps elD lkNone =>
        let eqSm = justInj (trans (sym lkC) lkF)
            okF = replace {p = \m => inspectCtors ImmutableResult (sumTableVisit cand) m.ctors () = Just ()} eqSm okSm
            okD = fst (inspectCtorsImmDepsTable _ _ hDeps cand) okF _ elD
            (_ ** (lkDC, _)) = cl _ okD
        in absurd (trans (sym lkDC) lkNone)
      FBDep lkF hDeps elD fbD =>
        let eqSm = justInj (trans (sym lkC) lkF)
            okF = replace {p = \m => inspectCtors ImmutableResult (sumTableVisit cand) m.ctors () = Just ()} eqSm okSm
            okD = fst (inspectCtorsImmDepsTable _ _ hDeps cand) okF _ elD
        in absurd (trans (sym okD) (forcedBadNotInClosed rows cand cl _ fbD))
  where
    justInj : {0 x, y : b} -> Just x = Just y -> x = y
    justInj Refl = Refl

public export
record RevEdgeFixedPoint (rows : List (Nat, List (List Ty))) (rev : Nat -> List Nat) (bad : Nat -> Bool) where
  constructor MkRevEdgeFixedPoint
  0 revComplete :
    (sid : Nat) -> (cs : List (List Ty)) -> (deps : List Nat) ->
    lookupSum sid (rowsTypeEnv rows).sums = Just (MkSumMeta sid cs False) ->
    inspectCtors ImmutableResult (\d, xs => Just (d :: xs)) cs Prelude.Nil = Just deps ->
    ((d : Nat) -> elem d deps = True -> isJust (lookupSum d (rowsTypeEnv rows).sums) = True) ->
    (d : Nat) -> elem d deps = True -> elem sid (rev d) = True
  0 badDirect :
    (sid : Nat) -> (cs : List (List Ty)) ->
    lookupSum sid (rowsTypeEnv rows).sums = Just (MkSumMeta sid cs False) ->
    inspectCtors ImmutableResult (\d, xs => Just (d :: xs)) cs Prelude.Nil = Nothing ->
    bad sid = True
  0 badUndeclared :
    (sid : Nat) -> (cs : List (List Ty)) -> (deps : List Nat) -> (d : Nat) ->
    lookupSum sid (rowsTypeEnv rows).sums = Just (MkSumMeta sid cs False) ->
    inspectCtors ImmutableResult (\d', xs => Just (d' :: xs)) cs Prelude.Nil = Just deps ->
    elem d deps = True ->
    lookupSum d (rowsTypeEnv rows).sums = Nothing ->
    bad sid = True
  0 badRevClosed :
    (u, p : Nat) -> bad u = True -> elem p (rev u) = True -> bad p = True
  0 badSound :
    (u : Nat) -> bad u = True -> ForcedBad rows u

public export
0 revEdgeOkSum : List (Nat, List (List Ty)) -> (Nat -> Bool) -> Nat -> Bool
revEdgeOkSum rows bad sid = isJust (lookupSum sid (rowsTypeEnv rows).sums) && not (bad sid)

public export
0 revEdgeInitBudget :
  (rows : List (Nat, List (List Ty))) ->
  LTE (countUnvisited (rowsTypeEnv rows).sums Prelude.Nil) (length rows)
revEdgeInitBudget rows =
  rewrite countUnvisitedNil (rowsTypeEnv rows).sums in
  rewrite lengthRowsToSums rows in reflexive

public export
0 revEdgeQueueCannotExhaust :
  (rows : List (Nat, List (List Ty))) -> (popped : List Nat) -> (u : Nat) ->
  isJust (lookupSum u (rowsTypeEnv rows).sums) = True ->
  elem u popped = False ->
  LTE (countUnvisited (rowsTypeEnv rows).sums popped) Z -> Void
revEdgeQueueCannotExhaust rows popped u lkJ notPop bud with (lookupSum u (rowsTypeEnv rows).sums) proof lk
  _ | Nothing = absurd lkJ
  _ | Just sm = absurd (transitive (countUnvisitedStrict (rowsTypeEnv rows).sums u popped sm lk notPop) bud)

public export
0 revEdgeDequeueStep :
  (rows : List (Nat, List (List Ty))) -> (popped : List Nat) -> (u : Nat) -> (k : Nat) ->
  isJust (lookupSum u (rowsTypeEnv rows).sums) = True ->
  elem u popped = False ->
  LTE (countUnvisited (rowsTypeEnv rows).sums popped) (S k) ->
  LTE (countUnvisited (rowsTypeEnv rows).sums (u :: popped)) k
revEdgeDequeueStep rows popped u k lkJ notPop bud with (lookupSum u (rowsTypeEnv rows).sums) proof lk
  _ | Nothing = absurd lkJ
  _ | Just sm = fromLteSucc (transitive (countUnvisitedStrict (rowsTypeEnv rows).sums u popped sm lk notPop) bud)

0 revEdgeClosedAux :
  (rows : List (Nat, List (List Ty))) -> (rev : Nat -> List Nat) -> (bad : Nat -> Bool) ->
  RevEdgeFixedPoint rows rev bad ->
  (sid : Nat) -> (m : Maybe SumMeta) -> (lk : lookupSum sid (rowsTypeEnv rows).sums = m) ->
  (ok : (isJust m && not (bad sid)) = True) ->
  (sm' : SumMeta ** (lookupSum sid (rowsTypeEnv rows).sums = Just sm',
                     inspectSum ImmutableResult (sumTableVisit (revEdgeOkSum rows bad)) sm' () = Just ()))
revEdgeClosedAux _ _ _ _ _ Nothing _ ok = absurd ok
revEdgeClosedAux rows rev bad fp sid (Just sm) lk notBad =
  let (cs ** eqSm) = lookupSumRowsMeta rows sid sm lk
      lkM = rewrite sym eqSm in lk
  in go cs eqSm lkM
  where
    allDeclFor : (cs : List (List Ty)) -> (deps : List Nat) ->
                 lookupSum sid (rowsTypeEnv rows).sums = Just (MkSumMeta sid cs False) ->
                 inspectCtors ImmutableResult (\d, xs => Just (d :: xs)) cs Prelude.Nil = Just deps ->
                 (d : Nat) -> elem d deps = True -> isJust (lookupSum d (rowsTypeEnv rows).sums) = True
    allDeclFor cs deps lkM hr d elD with (lookupSum d (rowsTypeEnv rows).sums) proof lkD
      _ | Just _  = Refl
      _ | Nothing = absurd (trans (sym (fp.badUndeclared sid cs deps d lkM hr elD lkD)) (notTrueIsFalse notBad))

    go : (cs : List (List Ty)) -> (eqSm : sm = MkSumMeta sid cs False) ->
         lookupSum sid (rowsTypeEnv rows).sums = Just (MkSumMeta sid cs False) ->
         (sm' : SumMeta ** (lookupSum sid (rowsTypeEnv rows).sums = Just sm',
                            inspectSum ImmutableResult (sumTableVisit (revEdgeOkSum rows bad)) sm' () = Just ()))
    go cs eqSm lkM with (inspectCtors ImmutableResult (\d, xs => Just (d :: xs)) cs Prelude.Nil) proof hr
      _ | Nothing = absurd (trans (sym (fp.badDirect sid cs lkM hr)) (notTrueIsFalse notBad))
      _ | Just deps =
        let allDecl = allDeclFor cs deps lkM hr
            allOk : (d : Nat) -> elem d deps = True -> revEdgeOkSum rows bad d = True
            allOk d elD =
              let dDecl = allDecl d elD
                  dNotBad = dOk d elD
              in rewrite dDecl in dNotBad
        in (sm ** (lk, rewrite eqSm in snd (inspectCtorsImmDepsTable cs deps hr (revEdgeOkSum rows bad)) allOk))
      where
        dOk : (d : Nat) -> elem d deps = True -> not (bad d) = True
        dOk d elD with (bad d) proof hbd
          _ | False = Refl
          _ | True  =
            let edge = fp.revComplete sid cs deps lkM hr (allDeclFor cs deps lkM hr) d elD
            in absurd (trans (sym (fp.badRevClosed d sid hbd edge)) (notTrueIsFalse notBad))

public export
0 revEdgeClosed :
  (rows : List (Nat, List (List Ty))) -> (rev : Nat -> List Nat) -> (bad : Nat -> Bool) ->
  RevEdgeFixedPoint rows rev bad ->
  ClosedSumTable ImmutableResult (rowsTypeEnv rows) (revEdgeOkSum rows bad)
revEdgeClosed rows rev bad fp sid okSid =
  revEdgeClosedAux rows rev bad fp sid (lookupSum sid (rowsTypeEnv rows).sums) Refl okSid

public export
0 revEdgeMaximal :
  (rows : List (Nat, List (List Ty))) -> (rev : Nat -> List Nat) -> (bad : Nat -> Bool) ->
  RevEdgeFixedPoint rows rev bad ->
  MaximalSumTable ImmutableResult (rowsTypeEnv rows) (revEdgeOkSum rows bad)
revEdgeMaximal rows rev bad fp cand cl sid okC with (cl sid okC) | (bad sid) proof hbd
  _ | (_ ** (lk, _)) | False = rewrite lk in Refl
  _ | _              | True  = absurd (trans (sym okC) (forcedBadNotInClosed rows cand cl sid (fp.badSound sid hbd)))

public export
0 revEdgeTableExact :
  (rows : List (Nat, List (List Ty))) -> (rev : Nat -> List Nat) -> (bad : Nat -> Bool) ->
  RevEdgeFixedPoint rows rev bad ->
  (t : Ty) ->
  isJust (inspectTy ImmutableResult (sumTableVisit (revEdgeOkSum rows bad)) t ()) =
  isImmutableResultTy (rowsTypeEnv rows) t
revEdgeTableExact rows rev bad fp =
  immutableTableExact (rowsTypeEnv rows) (revEdgeOkSum rows bad)
    (revEdgeClosed rows rev bad fp) (revEdgeMaximal rows rev bad fp)

public export
0 strictlyLinearNotImmutable :
  (env : TypeEnv) -> (t : Ty) -> isStrictlyLinearTy t = True -> isImmutableResultTy env t = False
strictlyLinearNotImmutable env t h = case inspectTyImmAsDeps t Prelude.Nil of
  Left (_, vNone) => rewrite vNone (visitSum ImmutableResult env env.sums) Prelude.Nil in Refl
  Right (nd ** (_, vEq)) =>
    let none0 = strictlyLinearImmutableNone t h (\_, _ => Just ()) ()
    in absurd (trans (sym none0) (trans (vEq (\_, _ => Just ()) ()) (runDepsTableComplete (\_ => True) nd (\_, _ => Refl))))
  where
    mutual
      0 strictlyLinearImmutableNone :
        (ty : Ty) -> isStrictlyLinearTy ty = True ->
        {0 a : Type} -> (v : Nat -> a -> Maybe a) -> (acc : a) ->
        inspectTy ImmutableResult v ty acc = Nothing
      strictlyLinearImmutableNone TReuseTok _ _ _ = Refl
      strictlyLinearImmutableNone (THolePtr _) _ _ _ = Refl
      strictlyLinearImmutableNone TBuilder _ _ _ = Refl
      strictlyLinearImmutableNone (TVec lanes el) hl v acc with (lanes > 0)
        _ | True  = strictlyLinearImmutableNone el hl v acc
        _ | False = Refl
      strictlyLinearImmutableNone (TProd ts) hl v acc = strictlyLinearImmutableNoneProd ts hl v acc
      strictlyLinearImmutableNone TUnit hl _ _ = absurd hl
      strictlyLinearImmutableNone TBool hl _ _ = absurd hl
      strictlyLinearImmutableNone (TInt _ _) hl _ _ = absurd hl
      strictlyLinearImmutableNone TF64 hl _ _ = absurd hl
      strictlyLinearImmutableNone TChar hl _ _ = absurd hl
      strictlyLinearImmutableNone TBig hl _ _ = absurd hl
      strictlyLinearImmutableNone TStr hl _ _ = absurd hl
      strictlyLinearImmutableNone (TSum _) hl _ _ = absurd hl
      strictlyLinearImmutableNone (TArray _ _) hl _ _ = absurd hl
      strictlyLinearImmutableNone (TLArray _ _) hl _ _ = absurd hl
      strictlyLinearImmutableNone TBuffer hl _ _ = absurd hl
      strictlyLinearImmutableNone (TIORef _) hl _ _ = absurd hl
      strictlyLinearImmutableNone (TIOArray _) hl _ _ = absurd hl
      strictlyLinearImmutableNone (TClosure _) hl _ _ = absurd hl
      strictlyLinearImmutableNone (TMemo _) hl _ _ = absurd hl
      strictlyLinearImmutableNone TF32 hl _ _ = absurd hl
      strictlyLinearImmutableNone TF16 hl _ _ = absurd hl
      strictlyLinearImmutableNone TBF16 hl _ _ = absurd hl
      strictlyLinearImmutableNone TF8E4M3 hl _ _ = absurd hl
      strictlyLinearImmutableNone TF8E5M2 hl _ _ = absurd hl
      strictlyLinearImmutableNone (TPacked4 _) hl _ _ = absurd hl
      strictlyLinearImmutableNone (TFin _) hl _ _ = absurd hl

      0 strictlyLinearImmutableNoneProd :
        (ts : List Ty) -> isStrictlyLinearTy (TProd ts) = True ->
        {0 a : Type} -> (v : Nat -> a -> Maybe a) -> (acc : a) ->
        inspectFields ImmutableResult v ts acc = Nothing
      strictlyLinearImmutableNoneProd [] hl _ _ = absurd hl
      strictlyLinearImmutableNoneProd (x :: xs) hl v acc with (isStrictlyLinearTy x) proof lx
        _ | True  = rewrite strictlyLinearImmutableNone x lx v acc in Refl
        _ | False = bindNothing (inspectTy ImmutableResult v x acc) (strictlyLinearImmutableNoneProd xs hl v)

-- HQ 16:52 UTC: Concrete downstream bridge from A3's sealed `ImmutableSumTable`
-- / `Declarations` / `LinkedProof` directly to `isImmutableResultTy (rowsTypeEnv ...)`.
-- Zero extra semantic hypotheses, zero runtime proof lists, zero second traversal.

public export
0 treeBad : SumTree Bool -> Nat -> Bool
treeBad tbl sid = case stLookup sid tbl of
  Just False => True
  _          => False

public export
0 treeRev : SumTree (List Nat) -> Nat -> List Nat
treeRev rev u = fromMaybe [] (stLookup u rev)

0 runDepsExt : {0 a : Type} -> (v1, v2 : Nat -> a -> Maybe a) ->
               ((sid : Nat) -> (acc : a) -> v1 sid acc = v2 sid acc) ->
               (deps : List Nat) -> (acc : a) ->
               runDeps v1 deps acc = runDeps v2 deps acc
runDepsExt _ _ _ [] _ = Refl
runDepsExt v1 v2 ext (d :: ds) acc =
  rewrite runDepsExt v1 v2 ext ds acc in bindEq (runDeps v2 ds acc) (ext d)

0 inspectTyImmVisitorExt : {0 a : Type} -> (v1, v2 : Nat -> a -> Maybe a) ->
                           ((sid : Nat) -> (acc : a) -> v1 sid acc = v2 sid acc) ->
                           (t : Ty) -> (acc : a) ->
                           inspectTy ImmutableResult v1 t acc = inspectTy ImmutableResult v2 t acc
inspectTyImmVisitorExt v1 v2 ext t acc = case inspectTyImmAsDeps t Prelude.Nil of
  Left (_, vNone) => trans (vNone v1 acc) (sym (vNone v2 acc))
  Right (nd ** (_, vEq)) =>
    trans (vEq v1 acc) (trans (runDepsExt v1 v2 ext nd acc) (sym (vEq v2 acc)))

0 allNatTrue : (p : Nat -> Bool) -> (xs : List Nat) ->
               ((d : Nat) -> elem d xs = True -> p d = True) ->
               all p xs = True
allNatTrue _ [] _ = Refl
allNatTrue p (x :: xs) ok =
  rewrite ok x (elemConsHead x xs) in
  allNatTrue p xs (\d, el => ok d (elemConsTail d x xs el))

0 allNatFalse : (p : Nat -> Bool) -> (xs : List Nat) -> (d : Nat) ->
                elem d xs = True -> p d = False ->
                all p xs = False
allNatFalse _ [] _ el _ = absurd el
allNatFalse p (x :: xs) d el pd with (p x) proof px
  _ | False = Refl
  _ | True  = case decNat d x of
    Yes eq => absurd (trans (sym pd) (rewrite eq in px))
    No neq => allNatFalse p xs d (notHeadEl d x xs neq el) pd
  where
    notHeadEl : (a, b : Nat) -> (rest : List Nat) -> (a = b -> Void) ->
                elem a (b :: rest) = True -> elem a rest = True
    notHeadEl a b rest neq h with (a == b) proof eq
      _ | True  = absurd (neq (equalNatSound a b eq))
      _ | False = h

0 allNatFalseWitness : (p : Nat -> Bool) -> (xs : List Nat) ->
                       all p xs = False ->
                       (d : Nat ** (elem d xs = True, p d = False))
allNatFalseWitness _ [] h = absurd h
allNatFalseWitness p (x :: xs) h with (p x) proof px
  _ | False = (x ** (elemConsHead x xs, px))
  _ | True  =
    let (d ** (el, pd)) = allNatFalseWitness p xs h
    in (d ** (elemConsTail d x xs el, pd))

0 lookupSumRowsEq : (q : Nat) -> (ss : List (Nat, List (List Ty))) ->
                    lookupSum q (rowsTypeEnv ss).sums = map (\cs => MkSumMeta q cs False) (lookupRow q ss)
lookupSumRowsEq _ [] = Refl
lookupSumRowsEq q ((k, cs) :: rest) with (k == q) proof eq
  _ | True  = rewrite equalNatSound k q eq in Refl
  _ | False = lookupSumRowsEq q rest

0 isJustMap : (f : a -> b) -> (m : Maybe a) -> isJust (map f m) = isJust m
isJustMap _ Nothing  = Refl
isJustMap _ (Just _) = Refl

0 lookupSumRowsIsJust : (q : Nat) -> (ss : List (Nat, List (List Ty))) ->
                        isJust (lookupSum q (rowsTypeEnv ss).sums) = isJust (lookupRow q ss)
lookupSumRowsIsJust q ss =
  rewrite lookupSumRowsEq q ss in isJustMap (\cs => MkSumMeta q cs False) (lookupRow q ss)

0 lookupSumRowsJustInv : (q : Nat) -> (ss : List (Nat, List (List Ty))) -> (cs : List (List Ty)) ->
                         lookupSum q (rowsTypeEnv ss).sums = Just (MkSumMeta q cs False) ->
                         lookupRow q ss = Just cs
lookupSumRowsJustInv q ss cs h =
  let eq = trans (sym (lookupSumRowsEq q ss)) h
  in go (lookupRow q ss) eq
  where
    go : (m : Maybe (List (List Ty))) ->
         map (\cs' => MkSumMeta q cs' False) m = Just (MkSumMeta q cs False) ->
         m = Just cs
    go Nothing h' = absurd h'
    go (Just cs') h' = case h' of Refl => Refl

0 lookupSumRowsNothingInv : (q : Nat) -> (ss : List (Nat, List (List Ty))) ->
                            lookupSum q (rowsTypeEnv ss).sums = Nothing ->
                            lookupRow q ss = Nothing
lookupSumRowsNothingInv q ss h =
  let eq = trans (sym (lookupSumRowsEq q ss)) h
  in go (lookupRow q ss) eq
  where
    go : (m : Maybe (List (List Ty))) ->
         map (\cs' => MkSumMeta q cs' False) m = Nothing ->
         m = Nothing
    go Nothing _ = Refl
    go (Just _) h' = absurd h'

0 sortedCompleteFromAsc : (ss : List (Nat, List (List Ty))) ->
                          checkStrictAsc (sortByKey ss) = Right () ->
                          (sid : Nat) -> (cs : List (List Ty)) ->
                          lookupSum sid (rowsTypeEnv ss).sums = Just (MkSumMeta sid cs False) ->
                          Elem (sid, cs) (sortByKey ss)
sortedCompleteFromAsc ss asc sid cs lk =
  lookupRowInSorted (sortByKey ss) sid cs (trans (lookupRowSortEq ss asc sid) (lookupSumRowsJustInv sid ss cs lk))

0 sortedSoundFromAsc : (ss : List (Nat, List (List Ty))) ->
                       checkStrictAsc (sortByKey ss) = Right () ->
                       (sid : Nat) -> (cs : List (List Ty)) ->
                       Elem (sid, cs) (sortByKey ss) ->
                       lookupSum sid (rowsTypeEnv ss).sums = Just (MkSumMeta sid cs False)
sortedSoundFromAsc ss asc sid cs el =
  rewrite lookupSumRowsEq sid ss in
  rewrite sym (lookupRowSortEq ss asc sid) in
  rewrite sortedRowLookup (sortByKey ss) asc sid cs el in Refl

0 stLookupBaseIsJustEq : (ss : List (Nat, List (List Ty))) ->
                         checkStrictAsc (sortByKey ss) = Right () ->
                         (q : Nat) ->
                         isJust (stLookup q (fromSorted (sortByKey ss))) = isJust (lookupSum q (rowsTypeEnv ss).sums)
stLookupBaseIsJustEq ss asc q =
  rewrite stLookupBaseEq ss asc q in
  sym (lookupSumRowsIsJust q ss)

0 stLookupBaseNothingInv : (ss : List (Nat, List (List Ty))) ->
                           checkStrictAsc (sortByKey ss) = Right () ->
                           (q : Nat) ->
                           stLookup q (fromSorted (sortByKey ss)) = Nothing ->
                           lookupSum q (rowsTypeEnv ss).sums = Nothing
stLookupBaseNothingInv ss asc q h =
  rewrite lookupSumRowsEq q ss in
  rewrite trans (sym (stLookupBaseEq ss asc q)) h in Refl

0 stLookupAddRevMono : (sid : Nat) -> (ds : List Nat) -> (rv : SumTree (List Nat)) ->
                       (u, p : Nat) ->
                       elem p (treeRev rv u) = True ->
                       elem p (treeRev (addRevEdges sid ds rv) u) = True
stLookupAddRevMono _ [] _ _ _ h = h
stLookupAddRevMono sid (d :: ds) rv u p h =
  stLookupAddRevMono sid ds (stModify d (sid ::) rv) u p $
    case decNat u d of
      Yes eq =>
        let h' = replace {p = \y => elem p (treeRev rv y) = True} eq h
        in goCons (stLookup d rv) Refl (rewrite eq in stLookupModifySame d (sid ::) rv) h'
      No neq =>
        replace {p = \m => elem p (fromMaybe [] m) = True} (sym (stLookupModifyOther u d neq (sid ::) rv)) h
  where
    goCons : (m : Maybe (List Nat)) -> stLookup d rv = m ->
             stLookup u (stModify d (sid ::) rv) = map (sid ::) (stLookup d rv) ->
             elem p (fromMaybe [] m) = True ->
             elem p (treeRev (stModify d (sid ::) rv) u) = True
    goCons Nothing _ _ hp = absurd hp
    goCons (Just ys) hm hmod hp =
      let eqM = the (Equal (stLookup u (stModify d (sid ::) rv)) (Just (sid :: ys)))
                    (trans hmod (cong (map (sid ::)) hm))
      in rewrite eqM in elemConsTail p sid ys hp

0 GoodDomEq : List (Nat, List (List Ty)) -> SumTree Bool -> Type
GoodDomEq ss good = (k : Nat) -> isJust (stLookup k good) = isJust (lookupSum k (rowsTypeEnv ss).sums)

0 IsDepEdge : List (Nat, List (List Ty)) -> Nat -> Nat -> Type
IsDepEdge ss u p =
  (cs : List (List Ty) **
   (deps : List Nat **
    (lookupSum p (rowsTypeEnv ss).sums = Just (MkSumMeta p cs False),
     inspectCtors ImmutableResult (\d, xs => Just (d :: xs)) cs Prelude.Nil = Just deps,
     elem u deps = True)))

0 RevSound : List (Nat, List (List Ty)) -> SumTree (List Nat) -> Type
RevSound ss rv = (u, p : Nat) -> elem p (treeRev rv u) = True -> IsDepEdge ss u p

0 forcedBadFromDep : IsDepEdge ss u p -> ForcedBad ss u -> ForcedBad ss p
forcedBadFromDep (_ ** (_ ** (lkP, hDeps, elU))) fbU = FBDep lkP hDeps elU fbU

0 isJustOfEqJust : {0 a : Type} -> {0 m : Maybe a} -> {0 x : a} -> m = Just x -> isJust m = True
isJustOfEqJust Refl = Refl

0 isJustTrueSome : {0 a : Type} -> (m : Maybe a) -> isJust m = True -> (x : a ** m = Just x)
isJustTrueSome Nothing h = absurd h
isJustTrueSome (Just x) _ = (x ** Refl)

0 domFalseInv : (ss : List (Nat, List (List Ty))) -> (good : SumTree Bool) ->
                GoodDomEq ss good -> (p : Nat) ->
                isJust (lookupSum p (rowsTypeEnv ss).sums) = True ->
                (b : Bool ** stLookup p good = Just b)
domFalseInv ss good dom p h = isJustTrueSome (stLookup p good) (rewrite dom p in h)

record DrainInv (0 ss : List (Nat, List (List Ty))) (0 rv : SumTree (List Nat)) (0 good : SumTree Bool) (0 q : List Nat) where
  constructor MkDrainInv
  0 domEq : GoodDomEq ss good
  0 badSound : (u : Nat) -> stLookup u good = Just False -> ForcedBad ss u
  0 queueBad : (u : Nat) -> elem u q = True -> stLookup u good = Just False
  0 offQueueClosed : (u, p : Nat) -> stLookup u good = Just False -> elem u q = False ->
                     elem p (treeRev rv u) = True -> stLookup p good = Just False

record EnqueueBadRes (0 ss : List (Nat, List (List Ty))) (0 good : SumTree Bool) (0 q : List Nat) (0 ps : List Nat) (0 good' : SumTree Bool) (0 q' : List Nat) where
  constructor MkEnqueueBadRes
  0 domEq' : GoodDomEq ss good'
  0 falseMono : (x : Nat) -> stLookup x good = Just False -> stLookup x good' = Just False
  0 queueSub : Subset q q'
  0 badSound' : (x : Nat) -> stLookup x good' = Just False -> ForcedBad ss x
  0 queueBad' : (x : Nat) -> elem x q' = True -> stLookup x good' = Just False
  0 newBadInQueue : (x : Nat) -> stLookup x good' = Just False -> elem x q' = False ->
                    (stLookup x good = Just False, elem x q = False)
  0 psMarked : (p : Nat) -> elem p ps = True -> stLookup p good' = Just False

0 markFalseDomEq : (ss : List (Nat, List (List Ty))) -> (p : Nat) -> (good : SumTree Bool) ->
                   GoodDomEq ss good -> GoodDomEq ss (snd (stMarkFalse p good))
markFalseDomEq ss p good dom k = case decNat k p of
  Yes eq =>
    rewrite eq in
    rewrite stLookupMarkFalseSame p good in
    trans (isJustMap (\_ => False) (stLookup p good)) (dom p)
  No neq =>
    rewrite stLookupMarkFalseOther k p neq good in dom k

0 notHeadEl : (a, b : Nat) -> (rest : List Nat) -> (a = b -> Void) ->
              elem a (b :: rest) = True -> elem a rest = True
notHeadEl a b rest neq h with (a == b) proof eq
  _ | True  = absurd (neq (equalNatSound a b eq))
  _ | False = h

0 notHeadFalse : (a, b : Nat) -> (rest : List Nat) -> (a = b -> Void) ->
                 elem a (b :: rest) = False -> elem a rest = False
notHeadFalse a b rest neq h with (a == b) proof eq
  _ | True  = absurd (neq (equalNatSound a b eq))
  _ | False = h

0 eqTrueFromBoolEq : (m : Maybe Bool) -> (m == Just True) = True -> m = Just True
eqTrueFromBoolEq (Just True)  _ = Refl
eqTrueFromBoolEq (Just False) h = absurd h
eqTrueFromBoolEq Nothing      h = absurd h

0 mapConstFalseEq : (m : Maybe Bool) -> (m == Just True) = False -> map (\_ => False) m = m
mapConstFalseEq Nothing      _ = Refl
mapConstFalseEq (Just False) _ = Refl
mapConstFalseEq (Just True)  h = absurd h

0 decBoolVal : (b : Bool) -> Either (b = True) (b = False)
decBoolVal True  = Left Refl
decBoolVal False = Right Refl

0 mapConstTrueNotFalse : (m : Maybe a) -> map (\_ => True) m = Just False -> Void
mapConstTrueNotFalse Nothing  h = absurd h
mapConstTrueNotFalse (Just _) h = case h of {}

0 elemFromMaybeMapConstNil : (m : Maybe a) -> (p : Nat) ->
                             elem p (fromMaybe (the (List Nat) []) (map (\_ => the (List Nat) []) m)) = True -> Void
elemFromMaybeMapConstNil Nothing  _ h = absurd h
elemFromMaybeMapConstNil (Just _) _ h = absurd h

0 isNothingOfFalse : (m : Maybe a) -> isJust m = False -> m = Nothing
isNothingOfFalse Nothing  _ = Refl
isNothingOfFalse (Just _) h = absurd h

0 enqueueBadSpec :
  (ss : List (Nat, List (List Ty))) ->
  (gd : SumTree Bool) -> (q, ps : List Nat) ->
  (0 dom : GoodDomEq ss gd) ->
  (0 bSnd : (u : Nat) -> stLookup u gd = Just False -> ForcedBad ss u) ->
  (0 qBad : (u : Nat) -> elem u q = True -> stLookup u gd = Just False) ->
  (0 psDecl : (p : Nat) -> elem p ps = True -> isJust (lookupSum p (rowsTypeEnv ss).sums) = True) ->
  (0 psSnd : (p : Nat) -> elem p ps = True -> ForcedBad ss p) ->
  EnqueueBadRes ss gd q ps (fst (enqueueBad gd q ps)) (snd (enqueueBad gd q ps))
enqueueBadSpec _ gd q [] dom bSnd qBad _ _ =
  MkEnqueueBadRes dom (\_, h => h) subRefl bSnd qBad (\_, h, e => (h, e)) (\_, el => absurd el)
enqueueBadSpec ss gd q (p :: ps) dom bSnd qBad psDecl psSnd with (stMarkFalse p gd) proof hp
  _ | (True, gd1) = stepTrue (cong fst hp) (cong snd hp)
    where
      0 stepTrue : fst (stMarkFalse p gd) = True -> snd (stMarkFalse p gd) = gd1 ->
                   EnqueueBadRes ss gd q (p :: ps) (fst (enqueueBad gd1 (p :: q) ps)) (snd (enqueueBad gd1 (p :: q) ps))
      stepTrue fstEq gd1Eq =
        finishTrue (enqueueBadSpec ss gd1 (p :: q) ps dom1 bSnd1 qBad1
                      (\r, er => psDecl r (elemConsTail r p ps er))
                      (\r, er => psSnd r (elemConsTail r p ps er)))
        where
          0 pWasTrue : stLookup p gd = Just True
          pWasTrue = eqTrueFromBoolEq (stLookup p gd) (trans (sym (stMarkFalseTrueIff p gd)) fstEq)
          0 pNowFalse : stLookup p gd1 = Just False
          pNowFalse = replace {p = \t => stLookup p t = Just False} gd1Eq
                        (rewrite stLookupMarkFalseSame p gd in rewrite pWasTrue in Refl)
          0 dom1 : GoodDomEq ss gd1
          dom1 = replace {p = \t => GoodDomEq ss t} gd1Eq (markFalseDomEq ss p gd dom)
          0 mono1 : (x : Nat) -> stLookup x gd = Just False -> stLookup x gd1 = Just False
          mono1 x hx = case decNat x p of
            Yes eq => rewrite eq in pNowFalse
            No neq => replace {p = \t => stLookup x t = Just False} gd1Eq
                        (rewrite stLookupMarkFalseOther x p neq gd in hx)
          0 bSnd1 : (x : Nat) -> stLookup x gd1 = Just False -> ForcedBad ss x
          bSnd1 x hx = case decNat x p of
            Yes eq => rewrite eq in psSnd p (elemConsHead p ps)
            No neq => bSnd x (rewrite sym (stLookupMarkFalseOther x p neq gd) in rewrite gd1Eq in hx)
          0 qBad1 : (x : Nat) -> elem x (p :: q) = True -> stLookup x gd1 = Just False
          qBad1 x el = case decNat x p of
            Yes eq => rewrite eq in pNowFalse
            No neq => mono1 x (qBad x (notHeadEl x p q neq el))
          0 finishTrue : EnqueueBadRes ss gd1 (p :: q) ps (fst (enqueueBad gd1 (p :: q) ps)) (snd (enqueueBad gd1 (p :: q) ps)) ->
                         EnqueueBadRes ss gd q (p :: ps) (fst (enqueueBad gd1 (p :: q) ps)) (snd (enqueueBad gd1 (p :: q) ps))
          finishTrue ih = MkEnqueueBadRes
            ih.domEq'
            (\x, hx => ih.falseMono x (mono1 x hx))
            (\x, ex => ih.queueSub x (elemConsTail x p q ex))
            ih.badSound'
            ih.queueBad'
            (\x, hx, notIn =>
              let (hx1, notPQ) = ih.newBadInQueue x hx notIn
              in case decNat x p of
                   Yes eq => absurd (trans (sym notPQ) (rewrite eq in elemConsHead p q))
                   No neq =>
                     (rewrite sym (stLookupMarkFalseOther x p neq gd) in rewrite gd1Eq in hx1,
                      notHeadFalse x p q neq notPQ))
            (\r, el => case decNat r p of
              Yes eq => rewrite eq in ih.falseMono p pNowFalse
              No neq => ih.psMarked r (notHeadEl r p ps neq el))
  _ | (False, gd1) = stepFalse (cong fst hp) (cong snd hp)
    where
      0 stepFalse : fst (stMarkFalse p gd) = False -> snd (stMarkFalse p gd) = gd1 ->
                    EnqueueBadRes ss gd q (p :: ps) (fst (enqueueBad gd1 q ps)) (snd (enqueueBad gd1 q ps))
      stepFalse fstEq gd1Eq =
        finishFalse (enqueueBadSpec ss gd1 q ps dom1 bSnd1 qBad1
                       (\r, er => psDecl r (elemConsTail r p ps er))
                       (\r, er => psSnd r (elemConsTail r p ps er)))
        where
          0 chEq : (stLookup p gd == Just True) = False
          chEq = trans (sym (stMarkFalseTrueIff p gd)) fstEq
          0 pNowFalse : stLookup p gd1 = Just False
          pNowFalse =
            let (b ** hb) = domFalseInv ss gd dom p (psDecl p (elemConsHead p ps))
            in replace {p = \t => stLookup p t = Just False} gd1Eq
                 (rewrite stLookupMarkFalseSame p gd in rewrite hb in Refl)
          0 dom1 : GoodDomEq ss gd1
          dom1 = replace {p = \t => GoodDomEq ss t} gd1Eq (markFalseDomEq ss p gd dom)
          0 mono1 : (x : Nat) -> stLookup x gd = Just False -> stLookup x gd1 = Just False
          mono1 x hx = case decNat x p of
            Yes eq => rewrite eq in pNowFalse
            No neq => replace {p = \t => stLookup x t = Just False} gd1Eq
                        (rewrite stLookupMarkFalseOther x p neq gd in hx)
          0 sameGood : (x : Nat) -> stLookup x gd1 = stLookup x gd
          sameGood x = case decNat x p of
            Yes eq =>
              rewrite eq in
              replace {p = \t => stLookup p t = stLookup p gd} gd1Eq
                (rewrite stLookupMarkFalseSame p gd in mapConstFalseEq (stLookup p gd) chEq)
            No neq =>
              replace {p = \t => stLookup x t = stLookup x gd} gd1Eq
                (stLookupMarkFalseOther x p neq gd)
          0 bSnd1 : (x : Nat) -> stLookup x gd1 = Just False -> ForcedBad ss x
          bSnd1 x hx = bSnd x (rewrite sym (sameGood x) in hx)
          0 qBad1 : (x : Nat) -> elem x q = True -> stLookup x gd1 = Just False
          qBad1 x el = mono1 x (qBad x el)
          0 finishFalse : EnqueueBadRes ss gd1 q ps (fst (enqueueBad gd1 q ps)) (snd (enqueueBad gd1 q ps)) ->
                          EnqueueBadRes ss gd q (p :: ps) (fst (enqueueBad gd1 q ps)) (snd (enqueueBad gd1 q ps))
          finishFalse ih = MkEnqueueBadRes
            ih.domEq'
            (\x, hx => ih.falseMono x (mono1 x hx))
            ih.queueSub
            ih.badSound'
            ih.queueBad'
            (\x, hx, notIn =>
              let (hx1, notQ) = ih.newBadInQueue x hx notIn
              in (rewrite sym (sameGood x) in hx1, notQ))
            (\r, el => case decNat r p of
              Yes eq => rewrite eq in ih.falseMono p pNowFalse
              No neq => ih.psMarked r (notHeadEl r p ps neq el))

record DrainOut (0 ss : List (Nat, List (List Ty))) (0 rv : SumTree (List Nat)) (0 gd : SumTree Bool) (0 final : SumTree Bool) where
  constructor MkDrainOut
  0 domEqF : GoodDomEq ss final
  0 falseMonoF : (x : Nat) -> stLookup x gd = Just False -> stLookup x final = Just False
  0 badSoundF : (u : Nat) -> stLookup u final = Just False -> ForcedBad ss u
  0 badRevClosedF : (u, p : Nat) -> stLookup u final = Just False ->
                      elem p (treeRev rv u) = True -> stLookup p final = Just False

0 propagateBadDrain :
  (ss : List (Nat, List (List Ty))) ->
  (rv : SumTree (List Nat)) ->
  (0 rSnd : RevSound ss rv) ->
  (budget : Nat) ->
  (gd : SumTree Bool) -> (q : List Nat) ->
  (0 ok : LTE (countTrue gd + length q) budget) ->
  (0 inv : DrainInv ss rv gd q) ->
  DrainOut ss rv gd (propagateBad budget gd q rv ok)
propagateBadDrain ss rv _ _ gd [] _ inv =
  MkDrainOut inv.domEq (\_, h => h) inv.badSound (\u, p, hb, he => inv.offQueueClosed u p hb Refl he)
propagateBadDrain _ _ _ Z gd (_ :: rest) ok _ =
  void (uninhabited (replace {p = \n => LTE n Z} (sym (plusSuccRightSucc (countTrue gd) (length rest))) ok))
propagateBadDrain ss rv rSnd (S k) gd (u :: rest) ok inv =
  stepEnq (enqueueBadSpec ss gd rest (fromMaybe [] (stLookup u rv)) inv.domEq inv.badSound
            (\x, el => inv.queueBad x (elemConsTail x u rest el)) psDecl psSnd)
  where
    0 uFb : ForcedBad ss u
    uFb = inv.badSound u (inv.queueBad u (elemConsHead u rest))
    0 psDecl : (p : Nat) -> elem p (fromMaybe [] (stLookup u rv)) = True -> isJust (lookupSum p (rowsTypeEnv ss).sums) = True
    psDecl p el =
      let (_ ** (_ ** (lkP, _, _))) = rSnd u p el
      in isJustOfEqJust lkP
    0 psSnd : (p : Nat) -> elem p (fromMaybe [] (stLookup u rv)) = True -> ForcedBad ss p
    psSnd p el = forcedBadFromDep (rSnd u p el) uFb
    0 stepEnq : EnqueueBadRes ss gd rest (fromMaybe [] (stLookup u rv))
                  (fst (enqueueBad gd rest (fromMaybe [] (stLookup u rv))))
                  (snd (enqueueBad gd rest (fromMaybe [] (stLookup u rv)))) ->
                DrainOut ss rv gd
                  (propagateBad k (fst (enqueueBad gd rest (fromMaybe [] (stLookup u rv))))
                                  (snd (enqueueBad gd rest (fromMaybe [] (stLookup u rv)))) rv
                                  (fromLteSucc (replace {p = \n => LTE n (S k)}
                                    (trans (sym (plusSuccRightSucc (countTrue gd) (length rest)))
                                           (cong S (sym (enqueueBadMeasure gd rest (fromMaybe [] (stLookup u rv)))))) ok)))
    stepEnq enq =
      let inv1 = MkDrainInv enq.domEq' enq.badSound' enq.queueBad' $
            \x, p, hxBad, notQ1, hEdge =>
              case decNat x u of
                Yes eq =>
                  enq.psMarked p (replace {p = \y => elem p (treeRev rv y) = True} eq hEdge)
                No neq =>
                  let (hxOld, notRest) = enq.newBadInQueue x hxBad notQ1
                      notOldQ = elemConsFalse x u rest neq notRest
                  in enq.falseMono p (inv.offQueueClosed x p hxOld notOldQ hEdge)
          out = propagateBadDrain ss rv rSnd k
                  (fst (enqueueBad gd rest (fromMaybe [] (stLookup u rv))))
                  (snd (enqueueBad gd rest (fromMaybe [] (stLookup u rv))))
                  (fromLteSucc (replace {p = \n => LTE n (S k)}
                    (trans (sym (plusSuccRightSucc (countTrue gd) (length rest)))
                           (cong S (sym (enqueueBadMeasure gd rest (fromMaybe [] (stLookup u rv)))))) ok))
                  inv1
      in MkDrainOut out.domEqF (\x, hx => out.falseMonoF x (enq.falseMono x hx)) out.badSoundF out.badRevClosedF

record InitStateInv (0 ss : List (Nat, List (List Ty))) (0 base : SumTree (List (List Ty))) (0 st : ImmWork) where
  constructor MkInitStateInv
  0 goodDom : GoodDomEq ss st.good
  0 revDom : (k : Nat) -> isJust (stLookup k st.rev) = isJust (stLookup k base)
  0 revSound : RevSound ss st.rev
  0 badSound : (u : Nat) -> stLookup u st.good = Just False -> ForcedBad ss u
  0 queueBad : (u : Nat) -> elem u st.queue = True -> stLookup u st.good = Just False
  0 badInQueue : (u : Nat) -> stLookup u st.good = Just False -> elem u st.queue = True

0 initBaseInv : (ss : List (Nat, List (List Ty))) ->
                (0 asc : checkStrictAsc (sortByKey ss) = Right ()) ->
                InitStateInv ss (fromSorted (sortByKey ss))
                  (MkImmWork (stMap (\_ => True) (fromSorted (sortByKey ss))) []
                             (stMap (\_ => []) (fromSorted (sortByKey ss))))
initBaseInv ss asc =
  MkInitStateInv
    (\k => trans (cong isJust (stLookupMap (\_ => True) (fromSorted (sortByKey ss)) k))
                 (trans (isJustMap (\_ => True) (stLookup k (fromSorted (sortByKey ss)))) (stLookupBaseIsJustEq ss asc k)))
    (\k => trans (cong isJust (stLookupMap (\_ => the (List Nat) []) (fromSorted (sortByKey ss)) k))
                 (isJustMap (\_ => the (List Nat) []) (stLookup k (fromSorted (sortByKey ss)))))
    (\u, p, el =>
      void (elemFromMaybeMapConstNil (stLookup u (fromSorted (sortByKey ss))) p
              (replace {p = \m => elem p (fromMaybe [] m) = True}
                 (stLookupMap (\_ => []) (fromSorted (sortByKey ss)) u) el)))
    (\u, h => void (noFalse u h))
    (\_, el => absurd el)
    (\u, h => void (noFalse u h))
  where
    0 noFalse : (u : Nat) -> stLookup u (stMap (\_ => True) (fromSorted (sortByKey ss))) = Just False -> Void
    noFalse u h =
      mapConstTrueNotFalse (stLookup u (fromSorted (sortByKey ss)))
        (trans (sym (stLookupMap (\_ => True) (fromSorted (sortByKey ss)) u)) h)

0 AllRowsSound : List (Nat, List (List Ty)) -> List (Nat, List (List Ty)) -> Type
AllRowsSound ss rows =
  (sid : Nat) -> (cs : List (List Ty)) -> Elem (sid, cs) rows ->
  lookupSum sid (rowsTypeEnv ss).sums = Just (MkSumMeta sid cs False)

record StepRes (0 ss : List (Nat, List (List Ty))) (0 base : SumTree (List (List Ty))) (0 st : ImmWork) (0 row : (Nat, List (List Ty))) (0 st' : ImmWork) where
  constructor MkStepRes
  0 inv' : InitStateInv ss base st'
  0 goodFalseMono : (x : Nat) -> stLookup x st.good = Just False -> stLookup x st'.good = Just False
  0 revMono : (u, p : Nat) -> elem p (treeRev st.rev u) = True -> elem p (treeRev st'.rev u) = True
  0 rowBadDirect : inspectCtors ImmutableResult (\d, xs => Just (d :: xs)) (snd row) Prelude.Nil = Nothing ->
                   stLookup (fst row) st'.good = Just False
  0 rowBadUndeclared : (deps : List Nat) -> (d : Nat) ->
                       inspectCtors ImmutableResult (\d', xs => Just (d' :: xs)) (snd row) Prelude.Nil = Just deps ->
                       elem d deps = True ->
                       lookupSum d (rowsTypeEnv ss).sums = Nothing ->
                       stLookup (fst row) st'.good = Just False
  0 rowRevComplete : (deps : List Nat) ->
                     inspectCtors ImmutableResult (\d, xs => Just (d :: xs)) (snd row) Prelude.Nil = Just deps ->
                     ((d : Nat) -> elem d deps = True -> isJust (lookupSum d (rowsTypeEnv ss).sums) = True) ->
                     (d : Nat) -> elem d deps = True -> elem (fst row) (treeRev st'.rev d) = True

0 justEqInj : {0 x, y : b} -> Just x = Just y -> x = y
justEqInj Refl = Refl

0 stepImmutableSpec :
  (ss : List (Nat, List (List Ty))) ->
  (0 asc : checkStrictAsc (sortByKey ss) = Right ()) ->
  (st : ImmWork) -> (row : (Nat, List (List Ty))) ->
  (0 inv : InitStateInv ss (fromSorted (sortByKey ss)) st) ->
  (0 rowSnd : lookupSum (fst row) (rowsTypeEnv ss).sums = Just (MkSumMeta (fst row) (snd row) False)) ->
  StepRes ss (fromSorted (sortByKey ss)) st row (stepImmutable (fromSorted (sortByKey ss)) st row)
stepImmutableSpec ss asc (MkImmWork gd q rv) (sid, cs) inv rowSnd
  with (inspectCtors ImmutableResult (\d, ds => Just (d :: ds)) cs (the (List Nat) [])) proof hInsp
  _ | Nothing = finishNone (enqueueBadSpec ss gd q [sid] inv.goodDom inv.badSound inv.queueBad psDecl psSnd)
    where
      0 psDecl : (p : Nat) -> elem p [sid] = True -> isJust (lookupSum p (rowsTypeEnv ss).sums) = True
      psDecl p el = case decNat p sid of
        Yes eq => rewrite eq in isJustOfEqJust rowSnd
        No neq => absurd (notHeadEl p sid [] neq el)
      0 psSnd : (p : Nat) -> elem p [sid] = True -> ForcedBad ss p
      psSnd p el = case decNat p sid of
        Yes eq => rewrite eq in FBDirect rowSnd hInsp
        No neq => absurd (notHeadEl p sid [] neq el)
      0 finishNone : EnqueueBadRes ss gd q [sid] (fst (enqueueBad gd q [sid])) (snd (enqueueBad gd q [sid])) ->
                     StepRes ss (fromSorted (sortByKey ss)) (MkImmWork gd q rv) (sid, cs)
                       (MkImmWork (fst (enqueueBad gd q [sid])) (snd (enqueueBad gd q [sid])) rv)
      finishNone enq =
        let inv' = MkInitStateInv enq.domEq' inv.revDom inv.revSound enq.badSound' enq.queueBad' $
              \u, hu => case decBoolVal (elem u (snd (enqueueBad gd q [sid]))) of
                Left yes => yes
                Right no => enq.queueSub u (inv.badInQueue u (fst (enq.newBadInQueue u hu no)))
        in MkStepRes inv' enq.falseMono (\_, _, h => h)
             (\_ => enq.psMarked sid (elemConsHead sid []))
             (\_, _, hd, _, _ => absurd (trans (sym hInsp) hd))
             (\_, hd, _, _, _ => absurd (trans (sym hInsp) hd))
  _ | Just deps with (all (\d => isJust (stLookup d (fromSorted (sortByKey ss)))) deps) proof hAll
    _ | True =
      MkStepRes inv' (\_, h => h) (stLookupAddRevMono sid deps rv)
        (\hn => absurd (trans (sym hInsp) hn))
        (\deps', d, hd, elD, lkNone =>
          let eqD = justEqInj (trans (sym hInsp) hd)
              elD' = replace {p = \xs => elem d xs = True} (sym eqD) elD
              pFalse = the (isJust (stLookup d (fromSorted (sortByKey ss))) = False)
                         (rewrite stLookupBaseIsJustEq ss asc d in rewrite lkNone in Refl)
          in absurd (trans (sym hAll) (allNatFalse (\x => isJust (stLookup x (fromSorted (sortByKey ss)))) deps d elD' pFalse)))
        (\deps', hd, allDecl, d, elD =>
          let eqD = justEqInj (trans (sym hInsp) hd)
              elD' = replace {p = \xs => elem d xs = True} (sym eqD) elD
              domD = the (isJust (stLookup d rv) = True)
                       (rewrite inv.revDom d in rewrite stLookupBaseIsJustEq ss asc d in allDecl d elD)
          in stLookupAddRevHit sid deps rv d elD' domD)
      where
        0 revDom' : (k : Nat) -> isJust (stLookup k (addRevEdges sid deps rv)) = isJust (stLookup k (fromSorted (sortByKey ss)))
        revDom' k = trans (stLookupAddRevDom sid deps rv k) (inv.revDom k)
        0 revSnd' : RevSound ss (addRevEdges sid deps rv)
        revSnd' u p el = case stLookupAddRevFrom sid deps rv u p el of
          Left old => inv.revSound u p old
          Right (eqP, elU) => rewrite eqP in (cs ** (deps ** (rowSnd, hInsp, elU)))
        0 inv' : InitStateInv ss (fromSorted (sortByKey ss)) (MkImmWork gd q (addRevEdges sid deps rv))
        inv' = MkInitStateInv inv.goodDom revDom' revSnd' inv.badSound inv.queueBad inv.badInQueue
    _ | False = finishBad (allNatFalseWitness (\d => isJust (stLookup d (fromSorted (sortByKey ss)))) deps hAll)
      where
        0 finishBad : (dBad : Nat ** (elem dBad deps = True, isJust (stLookup dBad (fromSorted (sortByKey ss))) = False)) ->
                      StepRes ss (fromSorted (sortByKey ss)) (MkImmWork gd q rv) (sid, cs)
                        (MkImmWork (fst (enqueueBad gd q [sid])) (snd (enqueueBad gd q [sid])) rv)
        finishBad (dBad ** (elBad, dMissing)) =
          goEnq (enqueueBadSpec ss gd q [sid] inv.goodDom inv.badSound inv.queueBad psDecl psSnd)
          where
            0 lkNone : lookupSum dBad (rowsTypeEnv ss).sums = Nothing
            lkNone = stLookupBaseNothingInv ss asc dBad (isNothingOfFalse (stLookup dBad (fromSorted (sortByKey ss))) dMissing)
            0 psDecl : (p : Nat) -> elem p [sid] = True -> isJust (lookupSum p (rowsTypeEnv ss).sums) = True
            psDecl p el = case decNat p sid of
              Yes eq => rewrite eq in isJustOfEqJust rowSnd
              No neq => absurd (notHeadEl p sid [] neq el)
            0 psSnd : (p : Nat) -> elem p [sid] = True -> ForcedBad ss p
            psSnd p el = case decNat p sid of
              Yes eq => rewrite eq in FBUndeclared rowSnd hInsp elBad lkNone
              No neq => absurd (notHeadEl p sid [] neq el)
            0 goEnq : EnqueueBadRes ss gd q [sid] (fst (enqueueBad gd q [sid])) (snd (enqueueBad gd q [sid])) ->
                      StepRes ss (fromSorted (sortByKey ss)) (MkImmWork gd q rv) (sid, cs)
                        (MkImmWork (fst (enqueueBad gd q [sid])) (snd (enqueueBad gd q [sid])) rv)
            goEnq enq =
              let inv' = MkInitStateInv enq.domEq' inv.revDom inv.revSound enq.badSound' enq.queueBad' $
                    \u, hu => case decBoolVal (elem u (snd (enqueueBad gd q [sid]))) of
                      Left yes => yes
                      Right no => enq.queueSub u (inv.badInQueue u (fst (enq.newBadInQueue u hu no)))
              in MkStepRes inv' enq.falseMono (\_, _, h => h)
                   (\hn => absurd (trans (sym hInsp) hn))
                   (\_, _, _, _, _ => enq.psMarked sid (elemConsHead sid []))
                   (\deps', hd, allDecl, _, _ =>
                     let eqD = justEqInj (trans (sym hInsp) hd)
                         elBad' = replace {p = \xs => elem dBad xs = True} eqD elBad
                     in absurd (trans (sym (allDecl dBad elBad')) (rewrite lkNone in Refl)))

record InitRowsRes (0 ss : List (Nat, List (List Ty))) (0 base : SumTree (List (List Ty))) (0 rows : List (Nat, List (List Ty))) (0 st : ImmWork) (0 st' : ImmWork) where
  constructor MkInitRowsRes
  0 inv' : InitStateInv ss base st'
  0 goodFalseMono : (x : Nat) -> stLookup x st.good = Just False -> stLookup x st'.good = Just False
  0 revMono : (u, p : Nat) -> elem p (treeRev st.rev u) = True -> elem p (treeRev st'.rev u) = True
  0 rowsBadDirect : (sid : Nat) -> (cs : List (List Ty)) -> Elem (sid, cs) rows ->
                    inspectCtors ImmutableResult (\d, xs => Just (d :: xs)) cs Prelude.Nil = Nothing ->
                    stLookup sid st'.good = Just False
  0 rowsBadUndeclared : (sid : Nat) -> (cs : List (List Ty)) -> (deps : List Nat) -> (d : Nat) ->
                        Elem (sid, cs) rows ->
                        inspectCtors ImmutableResult (\d', xs => Just (d' :: xs)) cs Prelude.Nil = Just deps ->
                        elem d deps = True ->
                        lookupSum d (rowsTypeEnv ss).sums = Nothing ->
                        stLookup sid st'.good = Just False
  0 rowsRevComplete : (sid : Nat) -> (cs : List (List Ty)) -> (deps : List Nat) ->
                      Elem (sid, cs) rows ->
                      inspectCtors ImmutableResult (\d, xs => Just (d :: xs)) cs Prelude.Nil = Just deps ->
                      ((d : Nat) -> elem d deps = True -> isJust (lookupSum d (rowsTypeEnv ss).sums) = True) ->
                      (d : Nat) -> elem d deps = True -> elem sid (treeRev st'.rev d) = True

0 initImmutableSpec :
  (ss : List (Nat, List (List Ty))) ->
  (0 asc : checkStrictAsc (sortByKey ss) = Right ()) ->
  (rows : List (Nat, List (List Ty))) -> (st : ImmWork) ->
  (0 inv : InitStateInv ss (fromSorted (sortByKey ss)) st) ->
  (0 allSnd : AllRowsSound ss rows) ->
  InitRowsRes ss (fromSorted (sortByKey ss)) rows st (initImmutable (fromSorted (sortByKey ss)) rows st)
initImmutableSpec _ _ [] _ inv _ =
  MkInitRowsRes inv (\_, h => h) (\_, _, h => h)
    (\_, _, el => absurd el) (\_, _, _, _, el => absurd el) (\_, _, _, el => absurd el)
initImmutableSpec ss asc ((sid, cs) :: rest) st inv allSnd =
  stepCons (stepImmutableSpec ss asc st (sid, cs) inv (allSnd sid cs Here))
  where
    0 stepCons : StepRes ss (fromSorted (sortByKey ss)) st (sid, cs)
                   (stepImmutable (fromSorted (sortByKey ss)) st (sid, cs)) ->
                 InitRowsRes ss (fromSorted (sortByKey ss)) ((sid, cs) :: rest) st
                   (initImmutable (fromSorted (sortByKey ss)) rest
                      (stepImmutable (fromSorted (sortByKey ss)) st (sid, cs)))
    stepCons sr =
      let ih = initImmutableSpec ss asc rest (stepImmutable (fromSorted (sortByKey ss)) st (sid, cs)) sr.inv'
                 (\s, c, el => allSnd s c (There el))
      in MkInitRowsRes
           ih.inv'
           (\x, hx => ih.goodFalseMono x (sr.goodFalseMono x hx))
           (\u, p, he => ih.revMono u p (sr.revMono u p he))
           (\s, c, el, hNone => case el of
             Here => ih.goodFalseMono sid (sr.rowBadDirect hNone)
             There q => ih.rowsBadDirect s c q hNone)
           (\s, c, deps, d, el, hDeps, elD, lkNone => case el of
             Here => ih.goodFalseMono sid (sr.rowBadUndeclared deps d hDeps elD lkNone)
             There q => ih.rowsBadUndeclared s c deps d q hDeps elD lkNone)
           (\s, c, deps, el, hDeps, allDecl, d, elD => case el of
             Here => ih.revMono d sid (sr.rowRevComplete deps hDeps allDecl d elD)
             There q => ih.rowsRevComplete s c deps q hDeps allDecl d elD)

0 initToDrainInv : InitStateInv ss base st -> DrainInv ss st.rev st.good st.queue
initToDrainInv inv =
  MkDrainInv inv.goodDom inv.badSound inv.queueBad
    (\u, _, hu, notQ, _ => absurd (trans (sym (inv.badInQueue u hu)) notQ))

0 treeBadEqFalse : (tbl : SumTree Bool) -> (sid : Nat) ->
                   treeBad tbl sid = True -> stLookup sid tbl = Just False
treeBadEqFalse tbl sid h with (stLookup sid tbl)
  _ | Just False = Refl
  _ | Just True  = absurd h
  _ | Nothing    = absurd h

0 treeBadOfFalse : (tbl : SumTree Bool) -> (sid : Nat) ->
                   stLookup sid tbl = Just False -> treeBad tbl sid = True
treeBadOfFalse tbl sid h = rewrite h in Refl

public export
0 concreteRevEdgeFixedPoint :
  (ss : List (Nat, List (List Ty))) ->
  (0 asc : checkStrictAsc (sortByKey ss) = Right ()) ->
  (GoodDomEq ss (finishImmutable (stSize (fromSorted (sortByKey ss)))
                   (initImmState (fromSorted (sortByKey ss)) (sortByKey ss))
                   (initImmutableBudget (fromSorted (sortByKey ss)) (sortByKey ss))),
   RevEdgeFixedPoint ss
     (treeRev (initImmState (fromSorted (sortByKey ss)) (sortByKey ss)).rev)
     (treeBad (finishImmutable (stSize (fromSorted (sortByKey ss)))
                (initImmState (fromSorted (sortByKey ss)) (sortByKey ss))
                (initImmutableBudget (fromSorted (sortByKey ss)) (sortByKey ss)))))
concreteRevEdgeFixedPoint ss asc =
  go (initImmutableSpec ss asc (sortByKey ss)
        (MkImmWork (stMap (\_ => True) (fromSorted (sortByKey ss))) []
                   (stMap (\_ => []) (fromSorted (sortByKey ss))))
        (initBaseInv ss asc)
        (sortedSoundFromAsc ss asc))
  where
    0 go : InitRowsRes ss (fromSorted (sortByKey ss)) (sortByKey ss)
             (MkImmWork (stMap (\_ => True) (fromSorted (sortByKey ss))) []
                        (stMap (\_ => []) (fromSorted (sortByKey ss))))
             (initImmState (fromSorted (sortByKey ss)) (sortByKey ss)) ->
           (GoodDomEq ss (finishImmutable (stSize (fromSorted (sortByKey ss)))
                            (initImmState (fromSorted (sortByKey ss)) (sortByKey ss))
                            (initImmutableBudget (fromSorted (sortByKey ss)) (sortByKey ss))),
            RevEdgeFixedPoint ss
              (treeRev (initImmState (fromSorted (sortByKey ss)) (sortByKey ss)).rev)
              (treeBad (finishImmutable (stSize (fromSorted (sortByKey ss)))
                         (initImmState (fromSorted (sortByKey ss)) (sortByKey ss))
                         (initImmutableBudget (fromSorted (sortByKey ss)) (sortByKey ss)))))
    go initRes =
      let drain = propagateBadDrain ss (initImmState (fromSorted (sortByKey ss)) (sortByKey ss)).rev
                    initRes.inv'.revSound
                    (stSize (fromSorted (sortByKey ss)))
                    (initImmState (fromSorted (sortByKey ss)) (sortByKey ss)).good
                    (initImmState (fromSorted (sortByKey ss)) (sortByKey ss)).queue
                    (initImmutableBudget (fromSorted (sortByKey ss)) (sortByKey ss))
                    (initToDrainInv initRes.inv')
      in (drain.domEqF,
          MkRevEdgeFixedPoint
            (\sid, cs, deps, lk, hDeps, allDecl, d, elD =>
              initRes.rowsRevComplete sid cs deps (sortedCompleteFromAsc ss asc sid cs lk) hDeps allDecl d elD)
            (\sid, cs, lk, hNone =>
              treeBadOfFalse _ sid (drain.falseMonoF sid (initRes.rowsBadDirect sid cs (sortedCompleteFromAsc ss asc sid cs lk) hNone)))
            (\sid, cs, deps, d, lk, hDeps, elD, lkNone =>
              treeBadOfFalse _ sid (drain.falseMonoF sid (initRes.rowsBadUndeclared sid cs deps d (sortedCompleteFromAsc ss asc sid cs lk) hDeps elD lkNone)))
            (\u, p, hb, he =>
              treeBadOfFalse _ p (drain.badRevClosedF u p (treeBadEqFalse _ u hb) he))
            (\u, hb => drain.badSoundF u (treeBadEqFalse _ u hb)))

0 sumTreeOkEqRevEdge : (ss : List (Nat, List (List Ty))) -> (tbl : SumTree Bool) ->
                       GoodDomEq ss tbl -> (sid : Nat) ->
                       sumTreeOk tbl sid = revEdgeOkSum ss (treeBad tbl) sid
sumTreeOkEqRevEdge ss tbl dom sid =
  let dEq = sym (dom sid)
  in go (stLookup sid tbl) Refl dEq
  where
    go : (m : Maybe Bool) -> stLookup sid tbl = m ->
         isJust (lookupSum sid (rowsTypeEnv ss).sums) = isJust m ->
         fromMaybe False m =
           (isJust (lookupSum sid (rowsTypeEnv ss).sums) &&
            not (case m of
                   Just False => True
                   _          => False))
    go Nothing _ lkEq = rewrite lkEq in Refl
    go (Just True) _ lkEq = rewrite lkEq in Refl
    go (Just False) _ lkEq = rewrite lkEq in Refl

public export
0 concretePropagateExact :
  (ss : List (Nat, List (List Ty))) ->
  (0 asc : checkStrictAsc (sortByKey ss) = Right ()) ->
  (t : Ty) ->
  immutableResultTyIn
    (finishImmutable (stSize (fromSorted (sortByKey ss)))
       (initImmState (fromSorted (sortByKey ss)) (sortByKey ss))
       (initImmutableBudget (fromSorted (sortByKey ss)) (sortByKey ss)))
    t = isImmutableResultTy (rowsTypeEnv ss) t
concretePropagateExact ss asc t =
  go (concreteRevEdgeFixedPoint ss asc)
  where
    0 go : (GoodDomEq ss (finishImmutable (stSize (fromSorted (sortByKey ss)))
                            (initImmState (fromSorted (sortByKey ss)) (sortByKey ss))
                            (initImmutableBudget (fromSorted (sortByKey ss)) (sortByKey ss))),
            RevEdgeFixedPoint ss
              (treeRev (initImmState (fromSorted (sortByKey ss)) (sortByKey ss)).rev)
              (treeBad (finishImmutable (stSize (fromSorted (sortByKey ss)))
                         (initImmState (fromSorted (sortByKey ss)) (sortByKey ss))
                         (initImmutableBudget (fromSorted (sortByKey ss)) (sortByKey ss))))) ->
           immutableResultTyIn
             (finishImmutable (stSize (fromSorted (sortByKey ss)))
                (initImmState (fromSorted (sortByKey ss)) (sortByKey ss))
                (initImmutableBudget (fromSorted (sortByKey ss)) (sortByKey ss)))
             t = isImmutableResultTy (rowsTypeEnv ss) t
    go (domF, fp) =
      trans (cong isJust (inspectTyImmVisitorExt
              (UOp.Arena.sumTreeVisit
                 (finishImmutable (stSize (fromSorted (sortByKey ss)))
                    (initImmState (fromSorted (sortByKey ss)) (sortByKey ss))
                    (initImmutableBudget (fromSorted (sortByKey ss)) (sortByKey ss))))
              (UOp.Proofs.Value.sumTableVisit
                 (revEdgeOkSum ss
                    (treeBad (finishImmutable (stSize (fromSorted (sortByKey ss)))
                                (initImmState (fromSorted (sortByKey ss)) (sortByKey ss))
                                (initImmutableBudget (fromSorted (sortByKey ss)) (sortByKey ss))))))
              (\sid, () =>
                rewrite sumTreeOkEqRevEdge ss
                  (finishImmutable (stSize (fromSorted (sortByKey ss)))
                     (initImmState (fromSorted (sortByKey ss)) (sortByKey ss))
                     (initImmutableBudget (fromSorted (sortByKey ss)) (sortByKey ss)))
                  domF sid in Refl)
              t ()))
            (revEdgeTableExact ss
               (treeRev (initImmState (fromSorted (sortByKey ss)) (sortByKey ss)).rev)
               (treeBad (finishImmutable (stSize (fromSorted (sortByKey ss)))
                           (initImmState (fromSorted (sortByKey ss)) (sortByKey ss))
                           (initImmutableBudget (fromSorted (sortByKey ss)) (sortByKey ss))))
               fp t)

public export
0 immutableSumTableExact :
  {0 ss : List (Nat, List (List Ty))} ->
  (tbl : ImmutableSumTable ss) ->
  (t : Ty) ->
  immutableResultTyIn (immutableTree tbl) t = isImmutableResultTy (rowsTypeEnv ss) t
immutableSumTableExact {ss} tbl t =
  let (asc ** eqTbl) = admittedImmutableParts tbl
  in rewrite eqTbl in concretePropagateExact ss asc t

public export
0 declarationsImmutableResultExact :
  (ds : Declarations) ->
  (t : Ty) ->
  immutableResultTy ds t = isImmutableResultTy (rowsTypeEnv (declaredSums ds)) t
declarationsImmutableResultExact ds t =
  trans (immutableResultTyDef ds t) (immutableSumTableExact (sumImmutableTable ds) t)

public export
0 linkedImmutableResultExact :
  {0 ph : Phase} -> {0 imports : RustRegistry} -> {0 m : UIRModule} ->
  (lp : LinkedProof ph imports m) ->
  (t : Ty) ->
  immutableResultTy (linkedDeclarations lp) t = isImmutableResultTy (rowsTypeEnv m.sums) t
linkedImmutableResultExact lp t =
  rewrite sym (linkedDeclaredSums lp) in declarationsImmutableResultExact (linkedDeclarations lp) t

-- HQ 16:52 UTC concrete controls directly over A3's production `SumTree`
-- construction (`sortByKey`/`fromSorted`/`initImmState`/`finishImmutable`).
public export
0 concreteBridgeControls :
  let sparsePerm : List (Nat, List (List Ty))
      sparsePerm = [(50000, [[], [TInt W64 Signed, TSum 1000]]), (7, [[TIORef TBool]]), (1000, [[TBool, TSum 50000]])]
      dupEdges : List (Nat, List (List Ty))
      dupEdges = [(10, [[TSum 20, TSum 20], [TSum 20]]), (20, [[TBool]]), (30, [[TSum 20, TSum 40, TSum 40]]), (40, [[TSum 40, TIORef TBool]])]
      safeCycle : List (Nat, List (List Ty))
      safeCycle = [(300, [[], [TSum 100]]), (100, [[TSum 200]]), (200, [[TSum 300]])]
      badCycle : List (Nat, List (List Ty))
      badCycle = [(200, [[TSum 300]]), (300, [[TSum 100, TIORef TBool]]), (100, [[TSum 200]])]
      missing : List (Nat, List (List Ty))
      missing = [(50, [[TSum 9999]]), (20, [[TSum 10, TSum 9999]]), (10, [[TSum 20]]), (5, [[TBool]])]
      run : List (Nat, List (List Ty)) -> SumTree Bool
      run ss = finishImmutable (stSize (fromSorted (sortByKey ss)))
                 (initImmState (fromSorted (sortByKey ss)) (sortByKey ss))
                 (initImmutableBudget (fromSorted (sortByKey ss)) (sortByKey ss))
  in (immutableResultTyIn (run sparsePerm) (TSum 1000) = True,
      immutableResultTyIn (run sparsePerm) (TSum 50000) = True,
      immutableResultTyIn (run sparsePerm) (TSum 7) = False,
      immutableResultTyIn (run sparsePerm) (TProd [TSum 1000, TSum 50000]) = True,
      immutableResultTyIn (run dupEdges) (TSum 10) = True,
      immutableResultTyIn (run dupEdges) (TSum 30) = False,
      immutableResultTyIn (run dupEdges) (TSum 40) = False,
      immutableResultTyIn (run safeCycle) (TSum 100) = True,
      immutableResultTyIn (run safeCycle) (TSum 200) = True,
      immutableResultTyIn (run safeCycle) (TSum 300) = True,
      immutableResultTyIn (run badCycle) (TSum 100) = False,
      immutableResultTyIn (run badCycle) (TSum 200) = False,
      immutableResultTyIn (run badCycle) (TSum 300) = False,
      immutableResultTyIn (run missing) (TSum 5) = True,
      immutableResultTyIn (run missing) (TSum 50) = False,
      immutableResultTyIn (run missing) (TSum 20) = False,
      immutableResultTyIn (run missing) (TSum 10) = False,
      immutableResultTyIn (run missing) (TSum 9999) = False,
      immutableResultTyIn (run sparsePerm) (TSum 1000) = isImmutableResultTy (rowsTypeEnv sparsePerm) (TSum 1000))
concreteBridgeControls =
  (Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl,
   Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl,
   concretePropagateExact
     [(50000, [[], [TInt W64 Signed, TSum 1000]]), (7, [[TIORef TBool]]), (1000, [[TBool, TSum 50000]])]
     Refl (TSum 1000))
