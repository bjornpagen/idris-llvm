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
   {0 a : Type} -> (v : Nat -> a -> Maybe a) -> (acc : a) -> inspectTy k v t acc = Nothing,
   {0 a : Type} -> (v : Nat -> a -> Maybe a) -> (acc : a) -> inspectTy ImmutableResult v t acc = Nothing)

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

0 vecImmNone :
  (lanes : Nat) -> (a : Ty) ->
  ({0 b : Type} -> (v : Nat -> b -> Maybe b) -> (acc : b) -> inspectTy ImmutableResult v a acc = Nothing) ->
  {0 b : Type} -> (v : Nat -> b -> Maybe b) -> (acc : b) -> inspectTy ImmutableResult v (TVec lanes a) acc = Nothing
vecImmNone lanes a f v acc with (lanes > 0)
  _ | True  = f v acc
  _ | False = Refl

0 bindNothing : (m : Maybe a) -> ((x : a) -> f x = Nothing) -> (m >>= f) = Nothing
bindNothing Nothing  _ = Refl
bindNothing (Just x) g = g x

mutual
  0 strictlyLinearLaws : (t : Ty) -> isStrictlyLinearTy t = True -> LinearTyLaws t
  strictlyLinearLaws TReuseTok _ =
    (Refl, Refl, handleInspectNone (\_, _ => Refl) (\_, _ => Refl), \_, _ => Refl)
  strictlyLinearLaws (THolePtr _) _ =
    (Refl, Refl, handleInspectNone (\_, _ => Refl) (\_, _ => Refl), \_, _ => Refl)
  strictlyLinearLaws TBuilder _ =
    (Refl, Refl, handleInspectNone (\_, _ => Refl) (\_, _ => Refl), \_, _ => Refl)
  strictlyLinearLaws (TVec lanes a) h =
    let (mg, _, insp, imm) = strictlyLinearLaws a h
    in (mg, vecRetainRejectsLinear lanes a h,
        handleInspectNone {t = TVec lanes a} (insp LocalOnly (Left Refl)) (vecPromisedNone lanes a (insp PromisedCell (Right Refl))),
        vecImmNone lanes a imm)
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
      let (mg, slot, insp, imm) = strictlyLinearLaws x lx
      in (rewrite mg in Refl,
          rewrite slot in Refl,
          \k, kp, v, acc => rewrite insp k kp v acc in Refl,
          \v, acc => rewrite imm v acc in Refl)
    _ | False =
      let (mg, slot, insp, imm) = strictlyLinearLawsProd xs h
      in (rewrite mg in orTrueR (isManagedTy x),
          rewrite slot in andFalseR (slotElementOk RetainSlot x),
          \k, kp, v, acc => bindNothing (inspectTy k v x acc) (insp k kp v),
          \v, acc => bindNothing (inspectTy ImmutableResult v x acc) (imm v))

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
strictlyLinearInspectNone k kp t h v acc = fst (snd (snd (strictlyLinearLaws t h))) k kp v acc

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
elemConsHead x xs = rewrite natEqSelf x in Refl

0 elemConsTail : (x, y : Nat) -> (xs : List Nat) -> elem x xs = True -> elem x (y :: xs) = True
elemConsTail x y xs h with (x == y)
  _ | True  = Refl
  _ | False = h

0 elemConsFalse : (x, y : Nat) -> (xs : List Nat) -> (x = y -> Void) -> elem x xs = False -> elem x (y :: xs) = False
elemConsFalse x y xs neq h with (x == y) proof eq
  _ | True  = absurd (neq (natEqSound x y eq))
  _ | False = h

0 decBoolVal : (b : Bool) -> Either (b = True) (b = False)
decBoolVal True  = Left Refl
decBoolVal False = Right Refl

0 notHeadEl : (a, b : Nat) -> (rest : List Nat) -> (a = b -> Void) ->
              elem a (b :: rest) = True -> elem a rest = True
notHeadEl a b rest neq h with (a == b) proof eq
  _ | True  = absurd (neq (natEqSound a b eq))
  _ | False = h

0 notHeadFalse : (a, b : Nat) -> (rest : List Nat) -> (a = b -> Void) ->
                 elem a (b :: rest) = False -> elem a rest = False
notHeadFalse a b rest neq h with (a == b) proof eq
  _ | True  = absurd (neq (natEqSound a b eq))
  _ | False = h

0 justEqInj : {0 x, y : b} -> Just x = Just y -> x = y
justEqInj Refl = Refl

0 isJustMap : (f : a -> b) -> (m : Maybe a) -> isJust (map f m) = isJust m
isJustMap _ Nothing  = Refl
isJustMap _ (Just _) = Refl

0 isJustTrueSome : {0 a : Type} -> (m : Maybe a) -> isJust m = True -> (x : a ** m = Just x)
isJustTrueSome Nothing  h = absurd h
isJustTrueSome (Just x) _ = (x ** Refl)

0 isNothingOfFalse : (m : Maybe a) -> isJust m = False -> m = Nothing
isNothingOfFalse Nothing  _ = Refl
isNothingOfFalse (Just _) h = absurd h

0 elemAppendOr : (a : Nat) -> (xs, ys : List Nat) -> elem a (xs ++ ys) = True ->
                 Either (elem a xs = True) (elem a ys = True)
elemAppendOr _ [] _ h = Right h
elemAppendOr a (x :: xs) ys h with (a == x)
  _ | True  = Left Refl
  _ | False = elemAppendOr a xs ys h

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
countUnvisitedNil (_ :: ss) = cong S (countUnvisitedNil ss)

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
    rewrite natEqSound s.sumId sid eq in
    rewrite notS in
    LTESucc (countUnvisitedMono ss seen (sid :: seen) (subCons sid))
  _ | False =
    let ih = countUnvisitedStrict ss sid seen sm lk notS
    in case decBoolVal (elem s.sumId seen) of
         Left yes => rewrite yes in ih
         Right no => rewrite no in LTESucc ih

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

-- Single structural reduction of `inspectTy/Fields/Ctors ImmutableResult` via
-- `ImmDepsAt` + `immBind`, eliminating duplicated 27-case inductions and wrappers.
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

0 runDepsExt : {0 a : Type} -> (v1, v2 : Nat -> a -> Maybe a) ->
               ((sid : Nat) -> (acc : a) -> v1 sid acc = v2 sid acc) ->
               (deps : List Nat) -> (acc : a) ->
               runDeps v1 deps acc = runDeps v2 deps acc
runDepsExt _ _ _ [] _ = Refl
runDepsExt v1 v2 ext (d :: ds) acc =
  rewrite runDepsExt v1 v2 ext ds acc in bindEq (runDeps v2 ds acc) (ext d)

0 runDepsTableSound : (p : Nat -> Bool) -> (deps : List Nat) ->
                      runDeps (sumTableVisit p) deps () = Just () ->
                      (d : Nat) -> elem d deps = True -> p d = True
runDepsTableSound _ []        _ _ el = absurd el
runDepsTableSound p (x :: xs) h d el =
  let (() ** (hxs, hx)) = bindJustInv (runDeps (sumTableVisit p) xs ()) (sumTableVisit p x) () h
  in case decEq d x of
       Yes eq => rewrite eq in sumTableVisitJust p x () hx
       No neq => runDepsTableSound p xs hxs d (notHeadEl d x xs neq el)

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

data ImmSubject = SubTy Ty | SubFields (List Ty) | SubCtors (List (List Ty))

0 inspectSub : Reachability -> (Nat -> a -> Maybe a) -> ImmSubject -> a -> Maybe a
inspectSub k v (SubTy t)      acc = inspectTy k v t acc
inspectSub k v (SubFields xs) acc = inspectFields k v xs acc
inspectSub k v (SubCtors cs)  acc = inspectCtors k v cs acc

0 ImmDepsAt : ImmSubject -> List Nat -> Type
ImmDepsAt s ds =
  Either
    (inspectSub ImmutableResult (\d, xs => Just (d :: xs)) s ds = Nothing,
     {0 a : Type} -> (v : Nat -> a -> Maybe a) -> (acc : a) -> inspectSub ImmutableResult v s acc = Nothing)
    (deps : List Nat **
     (inspectSub ImmutableResult (\d, xs => Just (d :: xs)) s ds = Just (deps ++ ds),
      {0 a : Type} -> (v : Nat -> a -> Maybe a) -> (acc : a) -> inspectSub ImmutableResult v s acc = runDeps v deps acc,
      (dom : Nat -> Bool) -> inspectSub (Undeclared (const True)) (sumTableVisit dom) s () = Just () ->
      (d : Nat) -> elem d deps = True -> dom d = True))

0 immCons :
  {0 s1, s2, s12 : ImmSubject} -> {0 ds : List Nat} ->
  (0 eqStep : (k : Reachability) -> {0 a : Type} -> (v : Nat -> a -> Maybe a) -> (acc : a) ->
              inspectSub k v s12 acc = (inspectSub k v s1 acc >>= inspectSub k v s2)) ->
  ImmDepsAt s1 ds ->
  ((d1 : List Nat) -> ImmDepsAt s2 (d1 ++ ds)) ->
  ImmDepsAt s12 ds
immCons {s1} {s2} {s12} {ds} eqStep (Left (hc1, hv1)) _ =
  Left (rewrite eqStep ImmutableResult (\d, xs => Just (d :: xs)) ds in rewrite hc1 in Refl,
        \v, acc => rewrite eqStep ImmutableResult v acc in rewrite hv1 v acc in Refl)
immCons {s1} {s2} {s12} {ds} eqStep (Right (d1 ** (hc1, hv1, hd1))) k = case k d1 of
  Left (hc2, hv2) =>
    Left (rewrite eqStep ImmutableResult (\d, xs => Just (d :: xs)) ds in rewrite hc1 in hc2,
          \v, acc => rewrite eqStep ImmutableResult v acc in rewrite hv1 v acc in bindNothing (runDeps v d1 acc) (hv2 v))
  Right (d2 ** (hc2, hv2, hd2)) =>
    Right (d2 ++ d1 **
      (rewrite eqStep ImmutableResult (\d, xs => Just (d :: xs)) ds in rewrite hc1 in rewrite hc2 in cong Just (sym (appAssoc d2 d1 ds)),
       \v, acc => rewrite eqStep ImmutableResult v acc in rewrite hv1 v acc in rewrite runDepsAppend v d2 d1 acc in bindEq (runDeps v d1 acc) (hv2 v),
       \dom, hd, d, el =>
         let (() ** (h1, h2)) = bindJustInv (inspectSub (Undeclared (const True)) (sumTableVisit dom) s1 ())
                                            (inspectSub (Undeclared (const True)) (sumTableVisit dom) s2) ()
                                            (rewrite sym (eqStep (Undeclared (const True)) (sumTableVisit dom) ()) in hd)
         in case elemAppendOr d d2 d1 el of
              Left l  => hd2 dom h2 d l
              Right r => hd1 dom h1 d r))

mutual
  0 inspectTyImmAsDeps : (t : Ty) -> (ds : List Nat) -> ImmDepsAt (SubTy t) ds
  inspectTyImmAsDeps (TSum sid) ds =
    Right ([sid] ** (Refl, \_, _ => Refl, \dom, hd, d, el =>
      case decEq d sid of
        Yes eq => rewrite eq in sumTableVisitJust dom sid () hd
        No neq => absurd (notHeadEl d sid [] neq el)))
  inspectTyImmAsDeps (TProd xs) ds = inspectFieldsImmAsDeps xs ds
  inspectTyImmAsDeps (TVec lanes t) ds with (lanes > 0)
    _ | True  = inspectTyImmAsDeps t ds
    _ | False = Left (Refl, \_, _ => Refl)
  inspectTyImmAsDeps (TMemo t) ds = inspectTyImmAsDeps t ds
  inspectTyImmAsDeps (TFin b) ds with (isValidFinBound b)
    _ | True  = Right ([] ** (Refl, \_, _ => Refl, \_, _, _, el => absurd el))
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
  inspectTyImmAsDeps TUnit _         = Right ([] ** (Refl, \_, _ => Refl, \_, _, _, el => absurd el))
  inspectTyImmAsDeps TBool _         = Right ([] ** (Refl, \_, _ => Refl, \_, _, _, el => absurd el))
  inspectTyImmAsDeps (TInt _ _) _    = Right ([] ** (Refl, \_, _ => Refl, \_, _, _, el => absurd el))
  inspectTyImmAsDeps TF64 _          = Right ([] ** (Refl, \_, _ => Refl, \_, _, _, el => absurd el))
  inspectTyImmAsDeps TChar _         = Right ([] ** (Refl, \_, _ => Refl, \_, _, _, el => absurd el))
  inspectTyImmAsDeps TBig _          = Right ([] ** (Refl, \_, _ => Refl, \_, _, _, el => absurd el))
  inspectTyImmAsDeps TStr _          = Right ([] ** (Refl, \_, _ => Refl, \_, _, _, el => absurd el))
  inspectTyImmAsDeps TF32 _          = Right ([] ** (Refl, \_, _ => Refl, \_, _, _, el => absurd el))
  inspectTyImmAsDeps TF16 _          = Right ([] ** (Refl, \_, _ => Refl, \_, _, _, el => absurd el))
  inspectTyImmAsDeps TBF16 _         = Right ([] ** (Refl, \_, _ => Refl, \_, _, _, el => absurd el))
  inspectTyImmAsDeps TF8E4M3 _       = Right ([] ** (Refl, \_, _ => Refl, \_, _, _, el => absurd el))
  inspectTyImmAsDeps TF8E5M2 _       = Right ([] ** (Refl, \_, _ => Refl, \_, _, _, el => absurd el))
  inspectTyImmAsDeps (TPacked4 _) _  = Right ([] ** (Refl, \_, _ => Refl, \_, _, _, el => absurd el))

  0 inspectFieldsImmAsDeps : (xs : List Ty) -> (ds : List Nat) -> ImmDepsAt (SubFields xs) ds
  inspectFieldsImmAsDeps [] _ = Right ([] ** (Refl, \_, _ => Refl, \_, _, _, el => absurd el))
  inspectFieldsImmAsDeps (x :: xs) ds =
    immCons {s1 = SubTy x} {s2 = SubFields xs} {s12 = SubFields (x :: xs)}
      (\k, v, acc => bindEq (inspectTy k v x acc) (\_ => Refl))
      (inspectTyImmAsDeps x ds) (\d1 => inspectFieldsImmAsDeps xs (d1 ++ ds))

  0 inspectCtorsImmAsDeps : (cs : List (List Ty)) -> (ds : List Nat) -> ImmDepsAt (SubCtors cs) ds
  inspectCtorsImmAsDeps [] _ = Right ([] ** (Refl, \_, _ => Refl, \_, _, _, el => absurd el))
  inspectCtorsImmAsDeps (c :: cs) ds =
    immCons {s1 = SubFields c} {s2 = SubCtors cs} {s12 = SubCtors (c :: cs)}
      (\k, v, acc => bindEq (inspectFields k v c acc) (\_ => Refl))
      (inspectFieldsImmAsDeps c ds) (\d1 => inspectCtorsImmAsDeps cs (d1 ++ ds))

0 inspectSubImmAsDeps : (s : ImmSubject) -> (ds : List Nat) -> ImmDepsAt s ds
inspectSubImmAsDeps (SubTy t)      ds = inspectTyImmAsDeps t ds
inspectSubImmAsDeps (SubFields xs) ds = inspectFieldsImmAsDeps xs ds
inspectSubImmAsDeps (SubCtors cs)  ds = inspectCtorsImmAsDeps cs ds

-- Generic eliminators over `ImmSubject`
0 immDepsNone :
  (s : ImmSubject) ->
  inspectSub ImmutableResult (\d, ys => Just (d :: ys)) s Prelude.Nil = Nothing ->
  {0 a : Type} -> (v : Nat -> a -> Maybe a) -> (acc : a) ->
  inspectSub ImmutableResult v s acc = Nothing
immDepsNone s h v acc = case inspectSubImmAsDeps s Prelude.Nil of
  Left (_, hv) => hv v acc
  Right (_ ** (hc, _, _)) => absurd (trans (sym h) hc)

0 immDepsTable :
  (s : ImmSubject) -> (deps : List Nat) ->
  inspectSub ImmutableResult (\d, ys => Just (d :: ys)) s Prelude.Nil = Just deps ->
  (okSum : Nat -> Bool) ->
  (inspectSub ImmutableResult (sumTableVisit okSum) s () = Just () ->
     (d : Nat) -> elem d deps = True -> okSum d = True,
   ((d : Nat) -> elem d deps = True -> okSum d = True) ->
     inspectSub ImmutableResult (sumTableVisit okSum) s () = Just ())
immDepsTable s deps h okSum = case inspectSubImmAsDeps s Prelude.Nil of
  Left (hc, _) => absurd (trans (sym h) hc)
  Right (nd ** (hc, hv, _)) =>
    let eqD = trans (justEqInj (trans (sym h) hc)) (appNilR nd)
    in (\ok, d, el => runDepsTableSound okSum nd (rewrite sym (hv (sumTableVisit okSum) ()) in ok) d (rewrite sym eqD in el)
       ,\all => rewrite hv (sumTableVisit okSum) () in runDepsTableComplete okSum nd (\d, el => all d (rewrite eqD in el)))

0 immDepsMono :
  (s : ImmSubject) -> (p, q : Nat -> Bool) -> ((sid : Nat) -> p sid = True -> q sid = True) ->
  inspectSub ImmutableResult (sumTableVisit p) s () = Just () ->
  inspectSub ImmutableResult (sumTableVisit q) s () = Just ()
immDepsMono s p q pq h = case inspectSubImmAsDeps s Prelude.Nil of
  Left (_, hv) => absurd (trans (sym h) (hv (sumTableVisit p) ()))
  Right (nd ** (_, hv, _)) =>
    rewrite hv (sumTableVisit q) () in
    runDepsTableComplete q nd (\d, el => pq d (runDepsTableSound p nd (rewrite sym (hv (sumTableVisit p) ()) in h) d el))

0 immDepsAndDom :
  (s : ImmSubject) -> (p, dom : Nat -> Bool) ->
  inspectSub ImmutableResult (sumTableVisit p) s () = Just () ->
  inspectSub (Undeclared (const True)) (sumTableVisit dom) s () = Just () ->
  inspectSub ImmutableResult (sumTableVisit (\x => p x && dom x)) s () = Just ()
immDepsAndDom s p dom hp hd = case inspectSubImmAsDeps s Prelude.Nil of
  Left (_, hv) => absurd (trans (sym hp) (hv (sumTableVisit p) ()))
  Right (nd ** (_, hv, domOf)) =>
    rewrite hv (sumTableVisit (\x => p x && dom x)) () in
    runDepsTableComplete (\x => p x && dom x) nd (\d, el =>
      rewrite runDepsTableSound p nd (rewrite sym (hv (sumTableVisit p) ()) in hp) d el in
      domOf dom hd d el)

0 immDepsVisitorExt :
  (s : ImmSubject) -> {0 a : Type} -> (v1, v2 : Nat -> a -> Maybe a) ->
  ((sid : Nat) -> (acc : a) -> v1 sid acc = v2 sid acc) ->
  (acc : a) -> inspectSub ImmutableResult v1 s acc = inspectSub ImmutableResult v2 s acc
immDepsVisitorExt s v1 v2 ext acc = case inspectSubImmAsDeps s Prelude.Nil of
  Left (_, hv) => trans (hv v1 acc) (sym (hv v2 acc))
  Right (nd ** (_, hv, _)) =>
    trans (hv v1 acc) (trans (runDepsExt v1 v2 ext nd acc) (sym (hv v2 acc)))

public export
0 inspectCtorsImmDepsNone :
  (cs : List (List Ty)) ->
  inspectCtors ImmutableResult (\d, ys => Just (d :: ys)) cs Prelude.Nil = Nothing ->
  {0 a : Type} -> (v : Nat -> a -> Maybe a) -> (acc : a) ->
  inspectCtors ImmutableResult v cs acc = Nothing
inspectCtorsImmDepsNone cs = immDepsNone (SubCtors cs)

public export
0 inspectCtorsImmDepsTable :
  (cs : List (List Ty)) -> (deps : List Nat) ->
  inspectCtors ImmutableResult (\d, ys => Just (d :: ys)) cs Prelude.Nil = Just deps ->
  (okSum : Nat -> Bool) ->
  (inspectCtors ImmutableResult (sumTableVisit okSum) cs () = Just () ->
     (d : Nat) -> elem d deps = True -> okSum d = True,
   ((d : Nat) -> elem d deps = True -> okSum d = True) ->
     inspectCtors ImmutableResult (sumTableVisit okSum) cs () = Just ())
inspectCtorsImmDepsTable cs = immDepsTable (SubCtors cs)

public export
0 inspectTyImmDepsNone :
  (t : Ty) ->
  inspectTy ImmutableResult (\d, ys => Just (d :: ys)) t Prelude.Nil = Nothing ->
  {0 a : Type} -> (v : Nat -> a -> Maybe a) -> (acc : a) ->
  inspectTy ImmutableResult v t acc = Nothing
inspectTyImmDepsNone t = immDepsNone (SubTy t)

public export
0 inspectTyImmDepsTable :
  (t : Ty) -> (deps : List Nat) ->
  inspectTy ImmutableResult (\d, ys => Just (d :: ys)) t Prelude.Nil = Just deps ->
  (okSum : Nat -> Bool) ->
  (inspectTy ImmutableResult (sumTableVisit okSum) t () = Just () ->
     (d : Nat) -> elem d deps = True -> okSum d = True,
   ((d : Nat) -> elem d deps = True -> okSum d = True) ->
     inspectTy ImmutableResult (sumTableVisit okSum) t () = Just ())
inspectTyImmDepsTable t = immDepsTable (SubTy t)

-- Closure, maximality, and invariance theorems for `isImmutableResultTy`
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
   \u, uc, notA => case decBoolVal (elem u b) of
     Left ub =>
       let (sm ** (lk, ins)) = clAB u ub notA
       in (sm ** (lk, immDepsMono (SubCtors sm.ctors) (\x => elem x b) (\x => elem x c) subBC ins))
     Right notB => clBC u uc notB)

0 runDepsVisitStep :
  (env : TypeEnv) -> (v : Nat -> List Nat -> Maybe (List Nat)) ->
  ((sid : Nat) -> (s, s' : List Nat) -> v sid s = Just s' -> (ValidImmStep env s s', elem sid s' = True)) ->
  (deps : List Nat) -> (seen, out : List Nat) ->
  runDeps v deps seen = Just out ->
  (ValidImmStep env seen out, (d : Nat) -> elem d deps = True -> elem d out = True)
runDepsVisitStep _ _ _ [] _ _ h = case h of Refl => (validImmStepRefl, \_, el => absurd el)
runDepsVisitStep env v vLaw (d :: ds) seen out h =
  let (mid ** (hds, hd)) = bindJustInv (runDeps v ds seen) (v d) out h
      (vs1, inDs) = runDepsVisitStep env v vLaw ds seen mid hds
      (vs2, inD) = vLaw d mid out hd
  in (validImmStepTrans vs1 vs2, \x, el => case decEq x d of
        Yes eq => rewrite eq in inD
        No neq => fst vs2 x (inDs x (notHeadEl x d ds neq el)))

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
         Left (_, hv) => absurd (trans (sym ins) (hv (visitSum ImmutableResult env rest) (sid :: seen)))
         Right (nd ** (_, hv, _)) =>
           let ((subOut, clOut), allIn) = runDepsVisitStep env (visitSum ImmutableResult env rest) (visitSumImmSound env rest) nd (sid :: seen) out (rewrite sym (hv (visitSum ImmutableResult env rest) (sid :: seen)) in ins)
               okSm = rewrite hv (sumTableVisit (\x => elem x out)) () in runDepsTableComplete (\x => elem x out) nd allIn
               clSeenOut : (u : Nat) -> elem u out = True -> elem u seen = False ->
                           (sm' : SumMeta ** (lookupSum u env.sums = Just sm', inspectCtors ImmutableResult (sumTableVisit (\x => elem x out)) sm'.ctors () = Just ()))
               clSeenOut u uIn uNotSeen = case decEq u sid of
                 Yes eqS => (sm ** (rewrite eqS in lk, okSm))
                 No  neq => clOut u uIn (elemConsFalse u sid seen neq uNotSeen)
           in ((\x, hx => subOut x (elemConsTail x sid seen hx), clSeenOut), subOut sid (elemConsHead sid seen))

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
         Left (_, hv) => absurd (trans (sym okSm) (hv (sumTableVisit okSum) ()))
         Right (nd ** (_, hv, _)) =>
           let okDeps = runDepsTableSound okSum nd (rewrite sym (hv (sumTableVisit okSum) ()) in okSm)
               Inv : List Nat -> Type
               Inv s = (Subset (sid :: seen) s, LTE (countUnvisited env.sums s) (length rest))
               step : (u : Nat) -> (s : List Nat) -> Inv s -> okSum u = True ->
                      (s' : List Nat ** (visitSum ImmutableResult env rest u s = Just s', Inv s'))
               step u s (subS, budS) okU =
                 let (s' ** (hv', subSS')) = visitSumImmComplete env okSum cl rest u s budS okU
                 in (s' ** (hv', (\x, hx => subSS' x (subS x hx), transitive (countUnvisitedMono env.sums s s' subSS') budS)))
           in case runDepsSimOk okSum (visitSum ImmutableResult env rest) step nd okDeps (sid :: seen) (\_, hx => hx, bud') of
                (out ** (hRun, (subOut, _))) =>
                  (out ** (rewrite lk in rewrite hv (visitSum ImmutableResult env rest) (sid :: seen) in hRun,
                           \x, hx => subOut x (elemConsTail x sid seen hx)))

0 inspectTyImmVisitClosed :
  (env : TypeEnv) -> (fuel : List SumMeta) ->
  (t : Ty) -> (final : List Nat) ->
  inspectTy ImmutableResult (visitSum ImmutableResult env fuel) t Prelude.Nil = Just final ->
  (ClosedSumTable ImmutableResult env (\x => elem x final), inspectTy ImmutableResult (sumTableVisit (\x => elem x final)) t () = Just ())
inspectTyImmVisitClosed env fuel t final h = case inspectTyImmAsDeps t Prelude.Nil of
  Left (_, hv) => absurd (trans (sym h) (hv (visitSum ImmutableResult env fuel) Prelude.Nil))
  Right (nd ** (_, hv, _)) =>
    let ((_, cl), allIn) = runDepsVisitStep env (visitSum ImmutableResult env fuel) (visitSumImmSound env fuel) nd Prelude.Nil final (rewrite sym (hv (visitSum ImmutableResult env fuel) Prelude.Nil) in h)
    in (\u, uIn => cl u uIn Refl, rewrite hv (sumTableVisit (\x => elem x final)) () in runDepsTableComplete (\x => elem x final) nd allIn)

0 closedTableImpliesImmutable :
  (env : TypeEnv) -> (okSum : Nat -> Bool) ->
  ClosedSumTable ImmutableResult env okSum ->
  (t : Ty) -> inspectTy ImmutableResult (sumTableVisit okSum) t () = Just () ->
  isImmutableResultTy env t = True
closedTableImpliesImmutable env okSum cl t okT = case inspectTyImmAsDeps t Prelude.Nil of
  Left (_, hv) => absurd (trans (sym okT) (hv (sumTableVisit okSum) ()))
  Right (nd ** (_, hv, _)) =>
    let okDeps = runDepsTableSound okSum nd (rewrite sym (hv (sumTableVisit okSum) ()) in okT)
        step : (sid : Nat) -> (s : List Nat) ->
               LTE (countUnvisited env.sums s) (length env.sums) -> okSum sid = True ->
               (s' : List Nat ** (visitSum ImmutableResult env env.sums sid s = Just s',
                                  LTE (countUnvisited env.sums s') (length env.sums)))
        step sid s bud okSid =
          let (s' ** (hv', sub)) = visitSumImmComplete env okSum cl env.sums sid s bud okSid
          in (s' ** (hv', transitive (countUnvisitedMono env.sums s s' sub) bud))
        init : LTE (countUnvisited env.sums Prelude.Nil) (length env.sums)
        init = rewrite countUnvisitedNil env.sums in reflexive
    in case runDepsSimOk okSum (visitSum ImmutableResult env env.sums) step nd okDeps Prelude.Nil init of
         (_ ** (hRun, _)) => rewrite hv (visitSum ImmutableResult env env.sums) Prelude.Nil in rewrite hRun in Refl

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
    _ | Nothing = absurd (trans (sym (closedTableImpliesImmutable env okSum cl t ht)) (cong isJust hv))
  _ | Nothing with (inspectTy ImmutableResult (visitSum ImmutableResult env env.sums) t Prelude.Nil) proof hv
    _ | Nothing = Refl
    _ | Just final =
      let (clF, okF) = inspectTyImmVisitClosed env env.sums t final hv
      in absurd (trans (sym ht) (immDepsMono (SubTy t) (\x => elem x final) okSum (mx (\x => elem x final) clF) okF))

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
        clAnd : ClosedSumTable ImmutableResult env2 (\x => elem x final && dom x)
        clAnd u uAnd =
          let (uF, dU) = splitAndTrue uAnd
              (sm ** (lk1, okSm)) = clF u uF
          in (sm ** (rewrite sym (eqLk u dU) in lk1,
                     immDepsAndDom (SubCtors sm.ctors) (\x => elem x final) dom okSm (domCl u sm dU lk1)))
    in closedTableImpliesImmutable env2 (\x => elem x final && dom x) clAnd t
         (immDepsAndDom (SubTy t) (\x => elem x final) dom okF tDom)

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
  in case (decBoolVal (isImmutableResultTy env1 t), decBoolVal (isImmutableResultTy env2 t)) of
       (Left e1, Left e2)   => trans e1 (sym e2)
       (Right e1, Right e2) => trans e1 (sym e2)
       (Left e1, Right e2)  => absurd (trans (sym e2) (fwd e1))
       (Right e1, Left e2)  => absurd (trans (sym e1) (bwd e2))

public export
0 immutableResultRejectsOmittedSum :
  (env : TypeEnv) -> (sid : Nat) -> lookupSum sid env.sums = Nothing ->
  isImmutableResultTy env (TSum sid) = False
immutableResultRejectsOmittedSum (MkTypeEnv []) _ _ = Refl
immutableResultRejectsOmittedSum (MkTypeEnv (_ :: _)) _ lk = rewrite lk in Refl

public export
0 immutableResultRejectsMutableSum :
  (env : TypeEnv) -> (sid : Nat) -> (sm : SumMeta) ->
  lookupSum sid env.sums = Just sm ->
  inspectSum ImmutableResult (\_, _ => Just ()) sm () = Nothing ->
  isImmutableResultTy env (TSum sid) = False
immutableResultRejectsMutableSum (MkTypeEnv []) _ _ lk _ = absurd lk
immutableResultRejectsMutableSum (MkTypeEnv (s :: rest)) sid sm lk bad =
  case inspectCtorsImmAsDeps sm.ctors Prelude.Nil of
    Left (_, hv) => rewrite lk in rewrite hv (visitSum ImmutableResult (MkTypeEnv (s :: rest)) rest) [sid] in Refl
    Right (nd ** (_, hv, _)) =>
      absurd (trans (sym bad) (trans (hv (\_, _ => Just ()) ()) (runDepsTableComplete (\_ => True) nd (\_, _ => Refl))))

public export
0 strictlyLinearNotImmutable :
  (env : TypeEnv) -> (t : Ty) -> isStrictlyLinearTy t = True -> isImmutableResultTy env t = False
strictlyLinearNotImmutable env t h =
  rewrite snd (snd (snd (strictlyLinearLaws t h))) (visitSum ImmutableResult env env.sums) Prelude.Nil in Refl

-- Single indexed source-table parity, soundness, completeness, and uniqueness
-- reusing `UOp.Arena.{sumsTypeEnv, lookupRow, sortByKey, fromSorted, checkStrictAsc}`.
public export
0 rowsTypeEnv : List (Nat, List (List Ty)) -> TypeEnv
rowsTypeEnv = sumsTypeEnv

0 mapJustInv : {0 f : a -> b} -> (m : Maybe a) -> {0 y : b} ->
               map f m = Just y -> (x : a ** (m = Just x, f x = y))
mapJustInv Nothing  h = absurd h
mapJustInv (Just x) h = (x ** (Refl, justEqInj h))

0 lookupSumMapMeta : (q : Nat) -> (f : (Nat, List (List Ty)) -> SumMeta) ->
                     ((k : Nat) -> (cs : List (List Ty)) -> f (k, cs) = MkSumMeta k cs False) ->
                     (ss : List (Nat, List (List Ty))) ->
                     lookupSum q (map f ss) = map (\cs => MkSumMeta q cs False) (lookupRow q ss)
lookupSumMapMeta _ _ _ [] = Refl
lookupSumMapMeta q f hf ((k, cs) :: rest) =
  rewrite hf k cs in case decEq k q of
    Yes Refl => rewrite natEqSelf k in Refl
    No neq   => rewrite natNeqBoolFalse k q neq in lookupSumMapMeta q f hf rest

0 lookupSumRowEq : (q : Nat) -> (ss : List (Nat, List (List Ty))) ->
                   lookupSum q (sumsTypeEnv ss).sums = map (\cs => MkSumMeta q cs False) (lookupRow q ss)
lookupSumRowEq q ss = lookupSumMapMeta q (\(sid, cs) => MkSumMeta sid cs False) (\_, _ => Refl) ss

public export
record SourceSumTable (0 ss : List (Nat, List (List Ty))) where
  constructor MkSourceSumTable
  0 asc : checkStrictAsc (sortByKey ss) = Right ()
  0 baseEq : (q : Nat) -> stLookup q (fromSorted (sortByKey ss)) = lookupRow q ss
  0 envParity : (q : Nat) ->
    lookupSum q (sumsTypeEnv ss).sums = map (\cs => MkSumMeta q cs False) (stLookup q (fromSorted (sortByKey ss)))
  0 rowSound : (sid : Nat) -> (cs : List (List Ty)) -> Elem (sid, cs) (sortByKey ss) ->
    stLookup sid (fromSorted (sortByKey ss)) = Just cs
  0 rowComplete : (sid : Nat) -> (cs : List (List Ty)) ->
    stLookup sid (fromSorted (sortByKey ss)) = Just cs -> Elem (sid, cs) (sortByKey ss)
  0 rowUnique : (sid : Nat) -> (c1, c2 : List (List Ty)) ->
    Elem (sid, c1) ss -> Elem (sid, c2) ss -> c1 = c2

public export
0 indexSourceSums : (ss : List (Nat, List (List Ty))) ->
                    (0 asc : checkStrictAsc (sortByKey ss) = Right ()) ->
                    SourceSumTable ss
indexSourceSums ss asc =
  MkSourceSumTable asc bEq ePar rSnd rCmp rUniq
  where
    0 bEq : (q : Nat) -> stLookup q (fromSorted (sortByKey ss)) = lookupRow q ss
    bEq q = stLookupBaseEq ss asc q
    0 ePar : (q : Nat) ->
      lookupSum q (sumsTypeEnv ss).sums = map (\cs => MkSumMeta q cs False) (stLookup q (fromSorted (sortByKey ss)))
    ePar q = rewrite bEq q in lookupSumRowEq q ss
    0 rSnd : (sid : Nat) -> (cs : List (List Ty)) -> Elem (sid, cs) (sortByKey ss) ->
      stLookup sid (fromSorted (sortByKey ss)) = Just cs
    rSnd sid cs el =
      trans (bEq sid) (trans (sym (lookupRowSortEq ss asc sid)) (sortedRowLookup (sortByKey ss) asc sid cs el))
    0 rCmp : (sid : Nat) -> (cs : List (List Ty)) ->
      stLookup sid (fromSorted (sortByKey ss)) = Just cs -> Elem (sid, cs) (sortByKey ss)
    rCmp sid cs lk =
      lookupRowInSorted (sortByKey ss) sid cs (trans (lookupRowSortEq ss asc sid) (trans (sym (bEq sid)) lk))
    0 rUniq : (sid : Nat) -> (c1, c2 : List (List Ty)) ->
      Elem (sid, c1) ss -> Elem (sid, c2) ss -> c1 = c2
    rUniq sid c1 c2 e1 e2 =
      justEqInj (trans (sym (rSnd sid c1 (elemSortByKey ss (sid, c1) e1)))
                       (rSnd sid c2 (elemSortByKey ss (sid, c2) e2)))

0 srcEnvIsJust : {0 ss : List (Nat, List (List Ty))} -> SourceSumTable ss -> (q : Nat) ->
                 isJust (lookupSum q (sumsTypeEnv ss).sums) = isJust (stLookup q (fromSorted (sortByKey ss)))
srcEnvIsJust src q = rewrite src.envParity q in isJustMap (\cs => MkSumMeta q cs False) (stLookup q (fromSorted (sortByKey ss)))

0 srcBaseJustEnv : {0 ss : List (Nat, List (List Ty))} -> SourceSumTable ss -> (q : Nat) -> (cs : List (List Ty)) ->
                   stLookup q (fromSorted (sortByKey ss)) = Just cs ->
                   lookupSum q (sumsTypeEnv ss).sums = Just (MkSumMeta q cs False)
srcBaseJustEnv src q cs h = rewrite src.envParity q in rewrite h in Refl

-- Direct `ForcedBad` over `lookupRow` (zero redundant `RevEdgeFixedPoint` layer)
public export
data ForcedBad : List (Nat, List (List Ty)) -> Nat -> Type where
  FBDirect :
    lookupRow sid ss = Just cs ->
    inspectCtors ImmutableResult (\d, xs => Just (d :: xs)) cs Prelude.Nil = Nothing ->
    ForcedBad ss sid
  FBUndeclared :
    lookupRow sid ss = Just cs ->
    inspectCtors ImmutableResult (\d, xs => Just (d :: xs)) cs Prelude.Nil = Just deps ->
    elem d deps = True ->
    lookupRow d ss = Nothing ->
    ForcedBad ss sid
  FBDep :
    lookupRow sid ss = Just cs ->
    inspectCtors ImmutableResult (\d, xs => Just (d :: xs)) cs Prelude.Nil = Just deps ->
    elem d deps = True ->
    ForcedBad ss d ->
    ForcedBad ss sid

0 closedLookupOk :
  {0 ss : List (Nat, List (List Ty))} -> SourceSumTable ss ->
  (cand : Nat -> Bool) -> ClosedSumTable ImmutableResult (sumsTypeEnv ss) cand ->
  (sid : Nat) -> (cs : List (List Ty)) ->
  cand sid = True -> lookupRow sid ss = Just cs ->
  inspectCtors ImmutableResult (sumTableVisit cand) cs () = Just ()
closedLookupOk src cand cl sid cs hc lk =
  let (sm ** (lkC, okSm)) = cl sid hc
      eqSm = justEqInj (trans (sym lkC) (rewrite lookupSumRowEq sid ss in rewrite lk in Refl))
  in replace {p = \m => inspectCtors ImmutableResult (sumTableVisit cand) m.ctors () = Just ()} eqSm okSm

public export
0 forcedBadNotInClosed :
  (ss : List (Nat, List (List Ty))) -> (0 src : SourceSumTable ss) ->
  (cand : Nat -> Bool) -> ClosedSumTable ImmutableResult (sumsTypeEnv ss) cand ->
  (sid : Nat) -> ForcedBad ss sid -> cand sid = False
forcedBadNotInClosed ss src cand cl sid fb with (cand sid) proof hc
  _ | False = Refl
  _ | True = case fb of
    FBDirect lkF hNone =>
      absurd (trans (sym (closedLookupOk src cand cl sid _ hc lkF))
                    (inspectCtorsImmDepsNone _ hNone (sumTableVisit cand) ()))
    FBUndeclared {d} lkF hDeps elD lkNone =>
      let okD = fst (inspectCtorsImmDepsTable _ _ hDeps cand) (closedLookupOk src cand cl sid _ hc lkF) d elD
          (_ ** (lkDC, _)) = cl d okD
      in absurd (trans (sym lkDC) (rewrite lookupSumRowEq d ss in rewrite lkNone in Refl))
    FBDep lkF hDeps elD fbD =>
      let okD = fst (inspectCtorsImmDepsTable _ _ hDeps cand) (closedLookupOk src cand cl sid _ hc lkF) _ elD
      in absurd (trans (sym okD) (forcedBadNotInClosed ss src cand cl _ fbD))

-- Concrete `SumTree` BFS invariant proof directly discharging `immutableTableExact`
0 GoodDomEq : List (Nat, List (List Ty)) -> SumTree Bool -> Type
GoodDomEq ss gd = (k : Nat) -> isJust (stLookup k gd) = isJust (stLookup k (fromSorted (sortByKey ss)))

0 RevSound : List (Nat, List (List Ty)) -> SumTree (List Nat) -> Type
RevSound ss rv =
  (u, p : Nat) -> elem p (fromMaybe [] (stLookup u rv)) = True ->
  (cs : List (List Ty) **
   (deps : List Nat **
    (lookupRow p ss = Just cs,
     inspectCtors ImmutableResult (\d, xs => Just (d :: xs)) cs Prelude.Nil = Just deps,
     elem u deps = True)))

0 RowChecked : List (Nat, List (List Ty)) -> SumTree Bool -> SumTree (List Nat) -> (Nat, List (List Ty)) -> Type
RowChecked ss gd rv (sid, cs) =
  stLookup sid gd = Just True ->
  (deps : List Nat **
   (inspectCtors ImmutableResult (\d, xs => Just (d :: xs)) cs Prelude.Nil = Just deps,
    (d : Nat) -> elem d deps = True ->
      (isJust (stLookup d (fromSorted (sortByKey ss))) = True,
       elem sid (fromMaybe [] (stLookup d rv)) = True)))

0 rowCheckedMono :
  {0 ss : List (Nat, List (List Ty))} -> {0 gd, gd' : SumTree Bool} -> {0 rv, rv' : SumTree (List Nat)} ->
  {0 row : (Nat, List (List Ty))} ->
  ((x : Nat) -> stLookup x gd' = Just True -> stLookup x gd = Just True) ->
  ((u, p : Nat) -> elem p (fromMaybe [] (stLookup u rv)) = True -> elem p (fromMaybe [] (stLookup u rv')) = True) ->
  RowChecked ss gd rv row -> RowChecked ss gd' rv' row
rowCheckedMono {row = (sid, cs)} tBack rMono rc hTrue =
  let (deps ** (hInsp, hDeps)) = rc (tBack sid hTrue)
  in (deps ** (hInsp, \d, el => let (decl, inR) = hDeps d el in (decl, rMono d sid inR)))

record DrainInv (0 ss : List (Nat, List (List Ty))) (0 rv : SumTree (List Nat)) (0 gd : SumTree Bool) (0 q : List Nat) where
  constructor MkDrainInv
  0 domEq : GoodDomEq ss gd
  0 badSound : (u : Nat) -> stLookup u gd = Just False -> ForcedBad ss u
  0 queueBad : (u : Nat) -> elem u q = True -> stLookup u gd = Just False
  0 offQueueClosed : (u, p : Nat) -> stLookup u gd = Just False -> elem u q = False ->
                     elem p (fromMaybe [] (stLookup u rv)) = True -> stLookup p gd = Just False

record EnqueueBadRes (0 ss : List (Nat, List (List Ty))) (0 gd : SumTree Bool) (0 q : List Nat) (0 ps : List Nat) (0 gd' : SumTree Bool) (0 q' : List Nat) where
  constructor MkEnqueueBadRes
  0 domEq' : GoodDomEq ss gd'
  0 falseMono : (x : Nat) -> stLookup x gd = Just False -> stLookup x gd' = Just False
  0 trueBack : (x : Nat) -> stLookup x gd' = Just True -> stLookup x gd = Just True
  0 queueSub : Subset q q'
  0 badSound' : (x : Nat) -> stLookup x gd' = Just False -> ForcedBad ss x
  0 queueBad' : (x : Nat) -> elem x q' = True -> stLookup x gd' = Just False
  0 newBadInQueue : (x : Nat) -> stLookup x gd' = Just False -> elem x q' = False ->
                    (stLookup x gd = Just False, elem x q = False)
  0 psMarked : (p : Nat) -> elem p ps = True -> stLookup p gd' = Just False

0 markFalseDomEq : (ss : List (Nat, List (List Ty))) -> (p : Nat) -> (gd : SumTree Bool) ->
                   GoodDomEq ss gd -> GoodDomEq ss (snd (stMarkFalse p gd))
markFalseDomEq ss p gd dom k = case decEq k p of
  Yes eq => rewrite eq in rewrite stLookupMarkFalseSame p gd in trans (isJustMap (\_ => False) (stLookup p gd)) (dom p)
  No neq => rewrite stLookupMarkFalseOther k p neq gd in dom k

0 eqTrueFromBoolEq : (m : Maybe Bool) -> (m == Just True) = True -> m = Just True
eqTrueFromBoolEq (Just True)  _ = Refl
eqTrueFromBoolEq (Just False) h = absurd h
eqTrueFromBoolEq Nothing      h = absurd h

0 mapConstFalseEq : (m : Maybe Bool) -> (m == Just True) = False -> map (\_ => False) m = m
mapConstFalseEq Nothing      _ = Refl
mapConstFalseEq (Just False) _ = Refl
mapConstFalseEq (Just True)  h = absurd h

0 mapConstTrueNotFalse : (m : Maybe a) -> map (\_ => True) m = Just False -> Void
mapConstTrueNotFalse Nothing  h = absurd h
mapConstTrueNotFalse (Just _) h = case h of {}

0 mapConstFalseNotTrue : (m : Maybe a) -> map (\_ => False) m = Just True -> Void
mapConstFalseNotTrue Nothing  h = absurd h
mapConstFalseNotTrue (Just _) h = case h of {}

0 elemFromMaybeMapConstNil : (m : Maybe a) -> (p : Nat) ->
                             elem p (fromMaybe (the (List Nat) []) (map (\_ => the (List Nat) []) m)) = True -> Void
elemFromMaybeMapConstNil Nothing  _ h = absurd h
elemFromMaybeMapConstNil (Just _) _ h = absurd h

0 finishEnqueueStep :
  {0 ss : List (Nat, List (List Ty))} ->
  {0 gd, gd1, gdF : SumTree Bool} -> {0 q, q1, qF, ps : List Nat} -> {0 p : Nat} ->
  (0 pNowFalse : stLookup p gd1 = Just False) ->
  (0 mono1 : (x : Nat) -> stLookup x gd = Just False -> stLookup x gd1 = Just False) ->
  (0 back1 : (x : Nat) -> stLookup x gd1 = Just True -> stLookup x gd = Just True) ->
  (0 qSub1 : Subset q q1) ->
  (0 newBad1 : (x : Nat) -> stLookup x gd1 = Just False -> elem x q1 = False -> (stLookup x gd = Just False, elem x q = False)) ->
  (0 ih : EnqueueBadRes ss gd1 q1 ps gdF qF) ->
  EnqueueBadRes ss gd q (p :: ps) gdF qF
finishEnqueueStep pNowFalse mono1 back1 qSub1 newBad1 ih =
  MkEnqueueBadRes ih.domEq' (\x, hx => ih.falseMono x (mono1 x hx)) (\x, hx => back1 x (ih.trueBack x hx))
    (subTrans qSub1 ih.queueSub) ih.badSound' ih.queueBad'
    (\x, hx, notIn => let (hx1, notQ1) = ih.newBadInQueue x hx notIn in newBad1 x hx1 notQ1)
    (\r, el => case decEq r p of
      Yes eq => rewrite eq in ih.falseMono p pNowFalse
      No neq => ih.psMarked r (notHeadEl r p ps neq el))

0 enqueueBadSpec :
  (ss : List (Nat, List (List Ty))) ->
  (gd : SumTree Bool) -> (q, ps : List Nat) ->
  (0 dom : GoodDomEq ss gd) ->
  (0 bSnd : (u : Nat) -> stLookup u gd = Just False -> ForcedBad ss u) ->
  (0 qBad : (u : Nat) -> elem u q = True -> stLookup u gd = Just False) ->
  (0 psDecl : (p : Nat) -> elem p ps = True -> isJust (stLookup p (fromSorted (sortByKey ss))) = True) ->
  (0 psSnd : (p : Nat) -> elem p ps = True -> ForcedBad ss p) ->
  EnqueueBadRes ss gd q ps (fst (enqueueBad gd q ps)) (snd (enqueueBad gd q ps))
enqueueBadSpec _ gd q [] dom bSnd qBad _ _ =
  MkEnqueueBadRes dom (\_, h => h) (\_, h => h) subRefl bSnd qBad (\_, h, e => (h, e)) (\_, el => absurd el)
enqueueBadSpec ss gd q (p :: ps) dom bSnd qBad psDecl psSnd with (stMarkFalse p gd) proof hp
  _ | (True, gd1) =
    let gd1Eq = cong snd hp
        pWasTrue = eqTrueFromBoolEq (stLookup p gd) (trans (sym (stMarkFalseTrueIff p gd)) (cong fst hp))
        pNowFalse = replace {p = \t => stLookup p t = Just False} gd1Eq
                      (rewrite stLookupMarkFalseSame p gd in rewrite pWasTrue in Refl)
        mono1 : (x : Nat) -> stLookup x gd = Just False -> stLookup x gd1 = Just False
        mono1 x hx = case decEq x p of
          Yes eq => rewrite eq in pNowFalse
          No neq => replace {p = \t => stLookup x t = Just False} gd1Eq
                      (rewrite stLookupMarkFalseOther x p neq gd in hx)
        back1 : (x : Nat) -> stLookup x gd1 = Just True -> stLookup x gd = Just True
        back1 x hx = case decEq x p of
          Yes eq => void (mapConstFalseNotTrue (stLookup p gd)
                      (rewrite sym (stLookupMarkFalseSame p gd) in rewrite gd1Eq in rewrite sym eq in hx))
          No neq => rewrite sym (stLookupMarkFalseOther x p neq gd) in rewrite gd1Eq in hx
    in finishEnqueueStep pNowFalse mono1 back1 (subCons p)
         (\x, hx1, notPQ => case decEq x p of
           Yes eq => absurd (trans (sym notPQ) (rewrite eq in elemConsHead p q))
           No neq => (rewrite sym (stLookupMarkFalseOther x p neq gd) in rewrite gd1Eq in hx1,
                      notHeadFalse x p q neq notPQ))
         (enqueueBadSpec ss gd1 (p :: q) ps
            (replace {p = \t => GoodDomEq ss t} gd1Eq (markFalseDomEq ss p gd dom))
            (\x, hx => case decEq x p of
              Yes eq => rewrite eq in psSnd p (elemConsHead p ps)
              No neq => bSnd x (rewrite sym (stLookupMarkFalseOther x p neq gd) in rewrite gd1Eq in hx))
            (\x, el => case decEq x p of
              Yes eq => rewrite eq in pNowFalse
              No neq => mono1 x (qBad x (notHeadEl x p q neq el)))
            (\r, er => psDecl r (elemConsTail r p ps er))
            (\r, er => psSnd r (elemConsTail r p ps er)))
  _ | (False, gd1) =
    let gd1Eq = cong snd hp
        chEq = trans (sym (stMarkFalseTrueIff p gd)) (cong fst hp)
        (_ ** hb) = isJustTrueSome (stLookup p gd) (rewrite dom p in psDecl p (elemConsHead p ps))
        pNowFalse = replace {p = \t => stLookup p t = Just False} gd1Eq
                      (rewrite stLookupMarkFalseSame p gd in rewrite hb in Refl)
        sameGood : (x : Nat) -> stLookup x gd1 = stLookup x gd
        sameGood x = case decEq x p of
          Yes eq => rewrite eq in replace {p = \t => stLookup p t = stLookup p gd} gd1Eq
                      (rewrite stLookupMarkFalseSame p gd in mapConstFalseEq (stLookup p gd) chEq)
          No neq => replace {p = \t => stLookup x t = stLookup x gd} gd1Eq
                      (stLookupMarkFalseOther x p neq gd)
    in finishEnqueueStep pNowFalse (\x, hx => rewrite sameGood x in hx) (\x, hx => rewrite sym (sameGood x) in hx)
         subRefl (\x, hx1, notQ => (rewrite sym (sameGood x) in hx1, notQ))
         (enqueueBadSpec ss gd1 q ps
            (replace {p = \t => GoodDomEq ss t} gd1Eq (markFalseDomEq ss p gd dom))
            (\x, hx => bSnd x (rewrite sym (sameGood x) in hx))
            (\x, el => rewrite sameGood x in qBad x el)
            (\r, er => psDecl r (elemConsTail r p ps er))
            (\r, er => psSnd r (elemConsTail r p ps er)))

record DrainOut (0 ss : List (Nat, List (List Ty))) (0 rv : SumTree (List Nat)) (0 gd : SumTree Bool) (0 final : SumTree Bool) where
  constructor MkDrainOut
  0 domEqF : GoodDomEq ss final
  0 trueBackF : (x : Nat) -> stLookup x final = Just True -> stLookup x gd = Just True
  0 badSoundF : (u : Nat) -> stLookup u final = Just False -> ForcedBad ss u
  0 badRevClosedF : (u, p : Nat) -> stLookup u final = Just False ->
                      elem p (fromMaybe [] (stLookup u rv)) = True -> stLookup p final = Just False

0 propagateBadDrain :
  (ss : List (Nat, List (List Ty))) -> (0 src : SourceSumTable ss) ->
  (rv : SumTree (List Nat)) -> (0 rSnd : RevSound ss rv) ->
  (budget : Nat) -> (gd : SumTree Bool) -> (q : List Nat) ->
  (0 ok : LTE (countTrue gd + length q) budget) ->
  (0 inv : DrainInv ss rv gd q) ->
  DrainOut ss rv gd (propagateBad budget gd q rv ok)
propagateBadDrain _ _ _ _ _ gd [] _ inv =
  MkDrainOut inv.domEq (\_, h => h) inv.badSound (\u, p, hb, he => inv.offQueueClosed u p hb Refl he)
propagateBadDrain _ _ _ _ Z gd (_ :: rest) ok _ =
  void (uninhabited (replace {p = \n => LTE n Z} (sym (plusSuccRightSucc (countTrue gd) (length rest))) ok))
propagateBadDrain ss src rv rSnd (S k) gd (u :: rest) ok inv =
  stepEnq (enqueueBadSpec ss gd rest (fromMaybe [] (stLookup u rv)) inv.domEq inv.badSound
            (\x, el => inv.queueBad x (elemConsTail x u rest el)) psDecl psSnd)
  where
    0 uFb : ForcedBad ss u
    uFb = inv.badSound u (inv.queueBad u (elemConsHead u rest))
    0 psDecl : (p : Nat) -> elem p (fromMaybe [] (stLookup u rv)) = True -> isJust (stLookup p (fromSorted (sortByKey ss))) = True
    psDecl p el =
      let (_ ** (_ ** (lkP, _, _))) = rSnd u p el
      in rewrite src.baseEq p in rewrite lkP in Refl
    0 psSnd : (p : Nat) -> elem p (fromMaybe [] (stLookup u rv)) = True -> ForcedBad ss p
    psSnd p el = let (_ ** (_ ** (lkP, hD, elU))) = rSnd u p el in FBDep lkP hD elU uFb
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
            \x, p, hxBad, notQ1, hEdge => case decEq x u of
              Yes eq => enq.psMarked p (replace {p = \y => elem p (fromMaybe [] (stLookup y rv)) = True} eq hEdge)
              No neq =>
                let (hxOld, notRest) = enq.newBadInQueue x hxBad notQ1
                in enq.falseMono p (inv.offQueueClosed x p hxOld (elemConsFalse x u rest neq notRest) hEdge)
          out = propagateBadDrain ss src rv rSnd k
                  (fst (enqueueBad gd rest (fromMaybe [] (stLookup u rv))))
                  (snd (enqueueBad gd rest (fromMaybe [] (stLookup u rv))))
                  (fromLteSucc (replace {p = \n => LTE n (S k)}
                    (trans (sym (plusSuccRightSucc (countTrue gd) (length rest)))
                           (cong S (sym (enqueueBadMeasure gd rest (fromMaybe [] (stLookup u rv)))))) ok))
                  inv1
      in MkDrainOut out.domEqF (\x, hx => enq.trueBack x (out.trueBackF x hx)) out.badSoundF out.badRevClosedF

0 elemFromMaybeJust : (m : Maybe (List Nat)) -> (p : Nat) ->
                      elem p (fromMaybe [] m) = True -> (ys : List Nat ** m = Just ys)
elemFromMaybeJust Nothing  _ h = absurd h
elemFromMaybeJust (Just ys) _ _ = (ys ** Refl)

0 stLookupAddRevMono : (sid : Nat) -> (ds : List Nat) -> (rv : SumTree (List Nat)) ->
                       (u, p : Nat) ->
                       elem p (fromMaybe [] (stLookup u rv)) = True ->
                       elem p (fromMaybe [] (stLookup u (addRevEdges sid ds rv))) = True
stLookupAddRevMono _ [] _ _ _ h = h
stLookupAddRevMono sid (d :: ds) rv u p h =
  stLookupAddRevMono sid ds (stModify d (sid ::) rv) u p $ case decEq u d of
    Yes eq =>
      let h' = replace {p = \y => elem p (fromMaybe [] (stLookup y rv)) = True} eq h
          (ys ** hm) = elemFromMaybeJust (stLookup d rv) p h'
          eqM = the (stLookup u (stModify d (sid ::) rv) = Just (sid :: ys))
                  (trans (rewrite eq in stLookupModifySame d (sid ::) rv) (cong (map (sid ::)) hm))
      in rewrite eqM in elemConsTail p sid ys (replace {p = \m => elem p (fromMaybe [] m) = True} hm h')
    No neq =>
      replace {p = \m => elem p (fromMaybe [] m) = True} (sym (stLookupModifyOther u d neq (sid ::) rv)) h

record InitStateInv (0 ss : List (Nat, List (List Ty))) (0 st : ImmWork) where
  constructor MkInitStateInv
  0 goodDom : GoodDomEq ss st.good
  0 revDom : (k : Nat) -> isJust (stLookup k st.rev) = isJust (stLookup k (fromSorted (sortByKey ss)))
  0 revSound : RevSound ss st.rev
  0 badSound : (u : Nat) -> stLookup u st.good = Just False -> ForcedBad ss u
  0 queueBad : (u : Nat) -> elem u st.queue = True -> stLookup u st.good = Just False
  0 badInQueue : (u : Nat) -> stLookup u st.good = Just False -> elem u st.queue = True

0 initBaseInv : (ss : List (Nat, List (List Ty))) ->
                InitStateInv ss
                  (MkImmWork (stMap (\_ => True) (fromSorted (sortByKey ss))) []
                             (stMap (\_ => []) (fromSorted (sortByKey ss))))
initBaseInv ss =
  MkInitStateInv
    (\k => trans (cong isJust (stLookupMap (\_ => True) (fromSorted (sortByKey ss)) k))
                 (isJustMap (\_ => True) (stLookup k (fromSorted (sortByKey ss)))))
    (\k => trans (cong isJust (stLookupMap (\_ => the (List Nat) []) (fromSorted (sortByKey ss)) k))
                 (isJustMap (\_ => the (List Nat) []) (stLookup k (fromSorted (sortByKey ss)))))
    (\u, p, el => void (elemFromMaybeMapConstNil (stLookup u (fromSorted (sortByKey ss))) p
                    (replace {p = \m => elem p (fromMaybe [] m) = True}
                       (stLookupMap (\_ => []) (fromSorted (sortByKey ss)) u) el)))
    (\u, h => void (noFalse u h))
    (\_, el => absurd el)
    (\u, h => void (noFalse u h))
  where
    0 noFalse : (u : Nat) -> stLookup u (stMap (\_ => True) (fromSorted (sortByKey ss))) = Just False -> Void
    noFalse u h = mapConstTrueNotFalse (stLookup u (fromSorted (sortByKey ss)))
                    (trans (sym (stLookupMap (\_ => True) (fromSorted (sortByKey ss)) u)) h)

0 allNatFalse : (p : Nat -> Bool) -> (xs : List Nat) -> (d : Nat) ->
                elem d xs = True -> p d = False -> all p xs = False
allNatFalse _ [] _ el _ = absurd el
allNatFalse p (x :: xs) d el pd with (p x) proof px
  _ | False = Refl
  _ | True  = case decEq d x of
    Yes eq => absurd (trans (sym pd) (rewrite eq in px))
    No neq => allNatFalse p xs d (notHeadEl d x xs neq el) pd

0 allNatFalseWitness : (p : Nat -> Bool) -> (xs : List Nat) ->
                       all p xs = False -> (d : Nat ** (elem d xs = True, p d = False))
allNatFalseWitness _ [] h = absurd h
allNatFalseWitness p (x :: xs) h with (p x) proof px
  _ | False = (x ** (elemConsHead x xs, px))
  _ | True  = let (d ** (el, pd)) = allNatFalseWitness p xs h in (d ** (elemConsTail d x xs el, pd))

record StepRes (0 ss : List (Nat, List (List Ty))) (0 st : ImmWork) (0 row : (Nat, List (List Ty))) (0 st' : ImmWork) where
  constructor MkStepRes
  0 inv' : InitStateInv ss st'
  0 trueBack : (x : Nat) -> stLookup x st'.good = Just True -> stLookup x st.good = Just True
  0 revMono : (u, p : Nat) -> elem p (fromMaybe [] (stLookup u st.rev)) = True -> elem p (fromMaybe [] (stLookup u st'.rev)) = True
  0 rowOk : RowChecked ss st'.good st'.rev row

0 markSidBad :
  (ss : List (Nat, List (List Ty))) -> (0 src : SourceSumTable ss) ->
  (gd : SumTree Bool) -> (q : List Nat) -> (rv : SumTree (List Nat)) ->
  (sid : Nat) -> (cs : List (List Ty)) ->
  (0 inv : InitStateInv ss (MkImmWork gd q rv)) ->
  (0 rowLk : lookupRow sid ss = Just cs) ->
  (0 fbSid : ForcedBad ss sid) ->
  StepRes ss (MkImmWork gd q rv) (sid, cs)
    (MkImmWork (fst (enqueueBad gd q [sid])) (snd (enqueueBad gd q [sid])) rv)
markSidBad ss src gd q rv sid cs inv rowLk fbSid =
  go (enqueueBadSpec ss gd q [sid] inv.goodDom inv.badSound inv.queueBad psDecl psSnd)
  where
    0 psDecl : (p : Nat) -> elem p [sid] = True -> isJust (stLookup p (fromSorted (sortByKey ss))) = True
    psDecl p el = case decEq p sid of
      Yes eq => rewrite eq in rewrite src.baseEq sid in rewrite rowLk in Refl
      No neq => absurd (notHeadEl p sid [] neq el)
    0 psSnd : (p : Nat) -> elem p [sid] = True -> ForcedBad ss p
    psSnd p el = case decEq p sid of
      Yes eq => rewrite eq in fbSid
      No neq => absurd (notHeadEl p sid [] neq el)
    0 go : EnqueueBadRes ss gd q [sid] (fst (enqueueBad gd q [sid])) (snd (enqueueBad gd q [sid])) ->
           StepRes ss (MkImmWork gd q rv) (sid, cs)
             (MkImmWork (fst (enqueueBad gd q [sid])) (snd (enqueueBad gd q [sid])) rv)
    go enq =
      let inv' = MkInitStateInv enq.domEq' inv.revDom inv.revSound enq.badSound' enq.queueBad' $
            \u, hu => case decBoolVal (elem u (snd (enqueueBad gd q [sid]))) of
              Left yes => yes
              Right no => enq.queueSub u (inv.badInQueue u (fst (enq.newBadInQueue u hu no)))
      in MkStepRes inv' enq.trueBack (\_, _, h => h)
           (\hTrue => case trans (sym (enq.psMarked sid (elemConsHead sid []))) hTrue of Refl impossible)

0 stepImmutableSpec :
  (ss : List (Nat, List (List Ty))) -> (0 src : SourceSumTable ss) ->
  (st : ImmWork) -> (row : (Nat, List (List Ty))) ->
  (0 inv : InitStateInv ss st) ->
  (0 rowLk : lookupRow (fst row) ss = Just (snd row)) ->
  StepRes ss st row (stepImmutable (fromSorted (sortByKey ss)) st row)
stepImmutableSpec ss src (MkImmWork gd q rv) (sid, cs) inv rowLk
  with (inspectCtors ImmutableResult (\d, ds => Just (d :: ds)) cs (the (List Nat) [])) proof hInsp
  _ | Nothing = markSidBad ss src gd q rv sid cs inv rowLk (FBDirect rowLk hInsp)
  _ | Just deps with (all (\d => isJust (stLookup d (fromSorted (sortByKey ss)))) deps) proof hAll
    _ | True =
      MkStepRes inv' (\_, h => h) (stLookupAddRevMono sid deps rv) $
        \_ => (deps ** (hInsp, \d, elD =>
          let declD = case decBoolVal (isJust (stLookup d (fromSorted (sortByKey ss)))) of
                Left y => y
                Right n => absurd (trans (sym hAll) (allNatFalse (\x => isJust (stLookup x (fromSorted (sortByKey ss)))) deps d elD n))
          in (declD, stLookupAddRevHit sid deps rv d elD (rewrite inv.revDom d in declD))))
      where
        0 revDom' : (k : Nat) -> isJust (stLookup k (addRevEdges sid deps rv)) = isJust (stLookup k (fromSorted (sortByKey ss)))
        revDom' k = trans (stLookupAddRevDom sid deps rv k) (inv.revDom k)
        0 revSnd' : RevSound ss (addRevEdges sid deps rv)
        revSnd' u p el = case stLookupAddRevFrom sid deps rv u p el of
          Left old => inv.revSound u p old
          Right (eqP, elU) => rewrite eqP in (cs ** (deps ** (rowLk, hInsp, elU)))
        0 inv' : InitStateInv ss (MkImmWork gd q (addRevEdges sid deps rv))
        inv' = MkInitStateInv inv.goodDom revDom' revSnd' inv.badSound inv.queueBad inv.badInQueue
    _ | False =
      let (dBad ** (elBad, dMiss)) = allNatFalseWitness (\d => isJust (stLookup d (fromSorted (sortByKey ss)))) deps hAll
          lkNone = trans (sym (src.baseEq dBad)) (isNothingOfFalse (stLookup dBad (fromSorted (sortByKey ss))) dMiss)
      in markSidBad ss src gd q rv sid cs inv rowLk (FBUndeclared rowLk hInsp elBad lkNone)

record InitRowsRes (0 ss : List (Nat, List (List Ty))) (0 rows : List (Nat, List (List Ty))) (0 st, st' : ImmWork) where
  constructor MkInitRowsRes
  0 inv' : InitStateInv ss st'
  0 trueBack : (x : Nat) -> stLookup x st'.good = Just True -> stLookup x st.good = Just True
  0 revMono : (u, p : Nat) -> elem p (fromMaybe [] (stLookup u st.rev)) = True -> elem p (fromMaybe [] (stLookup u st'.rev)) = True
  0 rowsOk : (row : (Nat, List (List Ty))) -> Elem row rows -> RowChecked ss st'.good st'.rev row

0 initImmutableSpec :
  (ss : List (Nat, List (List Ty))) -> (0 src : SourceSumTable ss) ->
  (rows : List (Nat, List (List Ty))) -> (st : ImmWork) ->
  (0 inv : InitStateInv ss st) ->
  (0 allLk : (row : (Nat, List (List Ty))) -> Elem row rows -> lookupRow (fst row) ss = Just (snd row)) ->
  InitRowsRes ss rows st (initImmutable (fromSorted (sortByKey ss)) rows st)
initImmutableSpec _ _ [] _ inv _ =
  MkInitRowsRes inv (\_, h => h) (\_, _, h => h) (\_, el => absurd el)
initImmutableSpec ss src ((sid, cs) :: rest) st inv allLk =
  stepCons (stepImmutableSpec ss src st (sid, cs) inv (allLk (sid, cs) Here))
  where
    0 stepCons : StepRes ss st (sid, cs) (stepImmutable (fromSorted (sortByKey ss)) st (sid, cs)) ->
                 InitRowsRes ss ((sid, cs) :: rest) st
                   (initImmutable (fromSorted (sortByKey ss)) rest (stepImmutable (fromSorted (sortByKey ss)) st (sid, cs)))
    stepCons sr =
      let ih = initImmutableSpec ss src rest (stepImmutable (fromSorted (sortByKey ss)) st (sid, cs)) sr.inv'
                 (\r, el => allLk r (There el))
      in MkInitRowsRes ih.inv' (\x, hx => sr.trueBack x (ih.trueBack x hx))
           (\u, p, he => ih.revMono u p (sr.revMono u p he))
           (\r, el => case el of
             Here => rowCheckedMono {row = (sid, cs)} ih.trueBack ih.revMono sr.rowOk
             There q => ih.rowsOk r q)

public export
0 admittedInitState : List (Nat, List (List Ty)) -> ImmWork
admittedInitState ss = initImmState (fromSorted (sortByKey ss)) (sortByKey ss)

public export
0 admittedSumTree : List (Nat, List (List Ty)) -> SumTree Bool
admittedSumTree ss =
  finishImmutable (stSize (fromSorted (sortByKey ss)))
    (admittedInitState ss)
    (initImmutableBudget (fromSorted (sortByKey ss)) (sortByKey ss))

0 finishPropagateExact :
  (ss : List (Nat, List (List Ty))) -> (0 src : SourceSumTable ss) ->
  (0 initRes : InitRowsRes ss (sortByKey ss)
                 (MkImmWork (stMap (\_ => True) (fromSorted (sortByKey ss))) []
                            (stMap (\_ => []) (fromSorted (sortByKey ss))))
                 (admittedInitState ss)) ->
  (t : Ty) ->
  immutableResultTyIn (admittedSumTree ss) t = isImmutableResultTy (sumsTypeEnv ss) t
finishPropagateExact ss src initRes t =
  let drain = propagateBadDrain ss src (admittedInitState ss).rev initRes.inv'.revSound
                (stSize (fromSorted (sortByKey ss))) (admittedInitState ss).good (admittedInitState ss).queue
                (initImmutableBudget (fromSorted (sortByKey ss)) (sortByKey ss))
                (MkDrainInv initRes.inv'.goodDom initRes.inv'.badSound initRes.inv'.queueBad
                   (\u, _, hu, notQ, _ => absurd (trans (sym (initRes.inv'.badInQueue u hu)) notQ)))
      clTbl : ClosedSumTable ImmutableResult (sumsTypeEnv ss) (sumTreeOk (admittedSumTree ss))
      clTbl sid okSid with (stLookup sid (admittedSumTree ss)) proof hLk
        _ | Nothing    = absurd okSid
        _ | Just False = absurd okSid
        _ | Just True  =
          let (cs ** hBase) = isJustTrueSome (stLookup sid (fromSorted (sortByKey ss))) (rewrite sym (drain.domEqF sid) in rewrite hLk in Refl)
              (deps ** (hInsp, hDeps)) = initRes.rowsOk (sid, cs) (src.rowComplete sid cs hBase) (drain.trueBackF sid hLk)
              allOk : (d : Nat) -> elem d deps = True -> sumTreeOk (admittedSumTree ss) d = True
              allOk d elD =
                let (declD, inRev) = hDeps d elD
                    (b ** hb) = isJustTrueSome (stLookup d (admittedSumTree ss)) (rewrite drain.domEqF d in declD)
                in case b of
                     True  => rewrite hb in Refl
                     False => case trans (sym hLk) (drain.badRevClosedF d sid hb inRev) of Refl impossible
          in (MkSumMeta sid cs False ** (srcBaseJustEnv src sid cs hBase, snd (inspectCtorsImmDepsTable cs deps hInsp (sumTreeOk (admittedSumTree ss))) allOk))
      mxTbl : MaximalSumTable ImmutableResult (sumsTypeEnv ss) (sumTreeOk (admittedSumTree ss))
      mxTbl cand clC sid okC =
        let (_ ** (lkC, _)) = clC sid okC
            (cs ** (hBase, _)) = mapJustInv (stLookup sid (fromSorted (sortByKey ss))) (trans (sym (src.envParity sid)) lkC)
            (b ** hb) = isJustTrueSome (stLookup sid (admittedSumTree ss)) (rewrite drain.domEqF sid in rewrite hBase in Refl)
        in case b of
             True  => rewrite hb in Refl
             False => absurd (trans (sym okC) (forcedBadNotInClosed ss src cand clC sid (drain.badSoundF sid hb)))
  in trans (cong isJust (immDepsVisitorExt (SubTy t)
                           (UOp.Arena.sumTreeVisit (admittedSumTree ss))
                           (sumTableVisit (sumTreeOk (admittedSumTree ss)))
                           (\sid, () => case sumTreeOk (admittedSumTree ss) sid of
                             True  => Refl
                             False => Refl)
                           ()))
           (immutableTableExact (sumsTypeEnv ss) (sumTreeOk (admittedSumTree ss)) clTbl mxTbl t)

public export
0 concretePropagateExact :
  (ss : List (Nat, List (List Ty))) ->
  (0 asc : checkStrictAsc (sortByKey ss) = Right ()) ->
  (t : Ty) ->
  immutableResultTyIn (admittedSumTree ss) t = isImmutableResultTy (sumsTypeEnv ss) t
concretePropagateExact ss asc t =
  let src = indexSourceSums ss asc
  in finishPropagateExact ss src
       (initImmutableSpec ss src (sortByKey ss)
          (MkImmWork (stMap (\_ => True) (fromSorted (sortByKey ss))) []
                     (stMap (\_ => []) (fromSorted (sortByKey ss))))
          (initBaseInv ss)
          (\(sid, cs), el => trans (sym (src.baseEq sid)) (src.rowSound sid cs el)))
       t

public export
0 immutableSumTableExact :
  {0 ss : List (Nat, List (List Ty))} ->
  (tbl : ImmutableSumTable ss) ->
  (t : Ty) ->
  immutableResultTyIn (immutableTree tbl) t = isImmutableResultTy (sumsTypeEnv ss) t
immutableSumTableExact {ss} tbl t =
  let (asc ** eqTbl) = admittedImmutableParts tbl
  in rewrite eqTbl in concretePropagateExact ss asc t

public export
0 declarationsImmutableResultExact :
  (ds : Declarations) ->
  (t : Ty) ->
  immutableResultTy ds t = isImmutableResultTy (sumsTypeEnv (declaredSums ds)) t
declarationsImmutableResultExact ds t =
  trans (immutableResultTyDef ds t) (immutableSumTableExact (sumImmutableTable ds) t)

public export
0 linkedImmutableResultExact :
  {0 ph : Phase} -> {0 imports : RustRegistry} -> {0 m : UIRModule} ->
  (lp : LinkedProof ph imports m) ->
  (t : Ty) ->
  immutableResultTy (linkedDeclarations lp) t = isImmutableResultTy (sumsTypeEnv m.sums) t
linkedImmutableResultExact lp t =
  rewrite sym (linkedDeclaredSums lp) in declarationsImmutableResultExact (linkedDeclarations lp) t

public export
0 declarationsSumTreeParity :
  (ds : Declarations) ->
  (q : Nat) ->
  lookupSum q (sumsTypeEnv (declaredSums ds)).sums =
  map (\cs => MkSumMeta q cs False) (stLookup q (declaredSumTree ds))
declarationsSumTreeParity ds q =
  let (asc ** _) = admittedImmutableParts (sumImmutableTable ds)
  in rewrite declaredSumTreeEq ds in (indexSourceSums (declaredSums ds) asc).envParity q

-- HQ 16:52 UTC concrete controls directly over A3's production `SumTree`
-- construction (`sortByKey`/`fromSorted`/`initImmState`/`finishImmutable`),
-- plus `indexSourceSums` parity/uniqueness and duplicate-sum refusal.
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
      dupSum : List (Nat, List (List Ty))
      dupSum = [(7, [[TBool]]), (10, [[TInt W64 Signed]]), (7, [[TUnit]])]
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
      immutableResultTyIn (run sparsePerm) (TSum 1000) = isImmutableResultTy (sumsTypeEnv sparsePerm) (TSum 1000),
      lookupSum 1000 (sumsTypeEnv sparsePerm).sums = map (\cs => MkSumMeta 1000 cs False) (stLookup 1000 (fromSorted (sortByKey sparsePerm))),
      the (List (List Ty)) [[], [TInt W64 Signed, TSum 1000]] = [[], [TInt W64 Signed, TSum 1000]],
      computeImmutableSumTree dupSum = Left (ErrDuplicateSum 7))
concreteBridgeControls =
  (Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl,
   Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl,
   concretePropagateExact
     [(50000, [[], [TInt W64 Signed, TSum 1000]]), (7, [[TIORef TBool]]), (1000, [[TBool, TSum 50000]])]
     Refl (TSum 1000),
   (indexSourceSums
      [(50000, [[], [TInt W64 Signed, TSum 1000]]), (7, [[TIORef TBool]]), (1000, [[TBool, TSum 50000]])]
      Refl).envParity 1000,
   (indexSourceSums
      [(50000, [[], [TInt W64 Signed, TSum 1000]]), (7, [[TIORef TBool]]), (1000, [[TBool, TSum 50000]])]
      Refl).rowUnique 50000 [[], [TInt W64 Signed, TSum 1000]] [[], [TInt W64 Signed, TSum 1000]] Here Here,
   Refl)
