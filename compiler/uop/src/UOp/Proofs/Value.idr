-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Erased standalone laws for the R5/R6 scalar finite-bound contract,
||| `UOp.Value` narrowing/float-conversion semantics, and `UOp.Typed` domain guards.
module UOp.Proofs.Value

import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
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
  let e1   = MkTypeEnv [MkSumMeta 0 [[TBool, TBool]] False]
      e2   = MkTypeEnv [MkSumMeta 0 [[TBool, TBool]] False, MkSumMeta 99 [[TBuilder]] False]
      eRec = MkTypeEnv [MkSumMeta 0 [[], [TInt W64 Signed, TSum 0]] False]
      eMut = MkTypeEnv [MkSumMeta 0 [[TSum 1]] False, MkSumMeta 1 [[TIORef TBool]] False]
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
      isImmutableResultTy e1 (TVec 0 (TInt W32 Signed)) = False)
immutableResultLaws = (Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl)

mutual
  0 strictlyLinearImmutableNone :
    (t : Ty) -> isStrictlyLinearTy t = True ->
    {0 a : Type} -> (v : Nat -> a -> Maybe a) -> (acc : a) ->
    inspectTy ImmutableResult v t acc = Nothing
  strictlyLinearImmutableNone TReuseTok    _ _ _ = Refl
  strictlyLinearImmutableNone (THolePtr _) _ _ _ = Refl
  strictlyLinearImmutableNone TBuilder     _ _ _ = Refl
  strictlyLinearImmutableNone (TVec lanes el) h v acc with (lanes > 0)
    _ | True  = strictlyLinearImmutableNone el h v acc
    _ | False = Refl
  strictlyLinearImmutableNone (TProd ts) h v acc = strictlyLinearImmutableNoneProd ts h v acc
  strictlyLinearImmutableNone TUnit        h _ _ = absurd h
  strictlyLinearImmutableNone TBool        h _ _ = absurd h
  strictlyLinearImmutableNone (TInt _ _)   h _ _ = absurd h
  strictlyLinearImmutableNone TF64         h _ _ = absurd h
  strictlyLinearImmutableNone TChar        h _ _ = absurd h
  strictlyLinearImmutableNone TBig         h _ _ = absurd h
  strictlyLinearImmutableNone TStr         h _ _ = absurd h
  strictlyLinearImmutableNone (TSum _)     h _ _ = absurd h
  strictlyLinearImmutableNone (TArray _ _) h _ _ = absurd h
  strictlyLinearImmutableNone (TLArray _ _) h _ _ = absurd h
  strictlyLinearImmutableNone TBuffer      h _ _ = absurd h
  strictlyLinearImmutableNone (TIORef _)   h _ _ = absurd h
  strictlyLinearImmutableNone (TIOArray _) h _ _ = absurd h
  strictlyLinearImmutableNone (TClosure _) h _ _ = absurd h
  strictlyLinearImmutableNone (TMemo _)    h _ _ = absurd h
  strictlyLinearImmutableNone TF32         h _ _ = absurd h
  strictlyLinearImmutableNone TF16         h _ _ = absurd h
  strictlyLinearImmutableNone TBF16        h _ _ = absurd h
  strictlyLinearImmutableNone TF8E4M3      h _ _ = absurd h
  strictlyLinearImmutableNone TF8E5M2      h _ _ = absurd h
  strictlyLinearImmutableNone (TPacked4 _) h _ _ = absurd h
  strictlyLinearImmutableNone (TFin _)     h _ _ = absurd h

  0 strictlyLinearImmutableNoneProd :
    (ts : List Ty) -> isStrictlyLinearTy (TProd ts) = True ->
    {0 a : Type} -> (v : Nat -> a -> Maybe a) -> (acc : a) ->
    inspectFields ImmutableResult v ts acc = Nothing
  strictlyLinearImmutableNoneProd [] h _ _ = absurd h
  strictlyLinearImmutableNoneProd (x :: xs) h v acc with (isStrictlyLinearTy x) proof lx
    _ | True  = rewrite strictlyLinearImmutableNone x lx v acc in Refl
    _ | False = bindNothing (inspectTy ImmutableResult v x acc) (strictlyLinearImmutableNoneProd xs h v)

public export
0 strictlyLinearNotImmutable :
  (env : TypeEnv) -> (t : Ty) -> isStrictlyLinearTy t = True -> isImmutableResultTy env t = False
strictlyLinearNotImmutable env t h =
  rewrite strictlyLinearImmutableNone t h (visitSum ImmutableResult env env.sums) Prelude.Nil in Refl
