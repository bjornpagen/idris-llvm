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
import UOp.Bits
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
