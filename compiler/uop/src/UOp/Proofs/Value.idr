-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Erased standalone laws for the R5/R6 scalar finite-bound contract,
||| `UOp.Value` narrowing/float-conversion semantics, and `UOp.Typed` domain guards.
module UOp.Proofs.Value

import Data.List.Elem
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

0 decEqReflTy : (t : Ty) -> decEqTy t t = Yes Refl
decEqReflTy t with (decEqTy t t)
  _ | Yes Refl = Refl
  _ | No  neq  = void (neq Refl)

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
emptyVecAluRejected =
  let eqTy = decEqReflTy (TInt W32 Signed)
  in (Refl, Refl, Refl, Refl, Refl,
      rewrite eqTy in Refl, rewrite eqTy in Refl, rewrite eqTy in Refl, rewrite eqTy in Refl)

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
   promotionDependencies (MkSumMeta 0 [[TInt W64 Signed]] True) = Nothing,
   promotionDependencies (MkSumMeta 0 [[TInt W64 Signed, TFin 5, TStr]] False) = Just [])
promotionRejectsMutableAndLinear = (Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl)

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

0 primScalarNotLinear : (t : Ty) -> isPrimScalarTy t = True -> isStrictlyLinearTy t = False
primScalarNotLinear TBool _ = Refl
primScalarNotLinear (TInt _ _) _ = Refl
primScalarNotLinear TF64 _ = Refl
primScalarNotLinear TF32 _ = Refl
primScalarNotLinear TF16 _ = Refl
primScalarNotLinear TBF16 _ = Refl
primScalarNotLinear TUnit h = absurd h
primScalarNotLinear TChar h = absurd h
primScalarNotLinear TBig h = absurd h
primScalarNotLinear TStr h = absurd h
primScalarNotLinear TBuilder h = absurd h
primScalarNotLinear (TSum _) h = absurd h
primScalarNotLinear (TProd _) h = absurd h
primScalarNotLinear (TArray _ _) h = absurd h
primScalarNotLinear (TLArray _ _) h = absurd h
primScalarNotLinear TBuffer h = absurd h
primScalarNotLinear (TIORef _) h = absurd h
primScalarNotLinear (TIOArray _) h = absurd h
primScalarNotLinear (TClosure _) h = absurd h
primScalarNotLinear (TMemo _) h = absurd h
primScalarNotLinear (THolePtr _) h = absurd h
primScalarNotLinear TReuseTok h = absurd h
primScalarNotLinear TF8E4M3 h = absurd h
primScalarNotLinear TF8E5M2 h = absurd h
primScalarNotLinear (TPacked4 _) h = absurd h
primScalarNotLinear (TVec _ _) h = absurd h
primScalarNotLinear (TFin _) h = absurd h

0 primScalarNotManaged : (t : Ty) -> isPrimScalarTy t = True -> isManagedTy t = False
primScalarNotManaged TBool _ = Refl
primScalarNotManaged (TInt _ _) _ = Refl
primScalarNotManaged TF64 _ = Refl
primScalarNotManaged TF32 _ = Refl
primScalarNotManaged TF16 _ = Refl
primScalarNotManaged TBF16 _ = Refl
primScalarNotManaged TUnit h = absurd h
primScalarNotManaged TChar h = absurd h
primScalarNotManaged TBig h = absurd h
primScalarNotManaged TStr h = absurd h
primScalarNotManaged TBuilder h = absurd h
primScalarNotManaged (TSum _) h = absurd h
primScalarNotManaged (TProd _) h = absurd h
primScalarNotManaged (TArray _ _) h = absurd h
primScalarNotManaged (TLArray _ _) h = absurd h
primScalarNotManaged TBuffer h = absurd h
primScalarNotManaged (TIORef _) h = absurd h
primScalarNotManaged (TIOArray _) h = absurd h
primScalarNotManaged (TClosure _) h = absurd h
primScalarNotManaged (TMemo _) h = absurd h
primScalarNotManaged (THolePtr _) h = absurd h
primScalarNotManaged TReuseTok h = absurd h
primScalarNotManaged TF8E4M3 h = absurd h
primScalarNotManaged TF8E5M2 h = absurd h
primScalarNotManaged (TPacked4 _) h = absurd h
primScalarNotManaged (TVec _ _) h = absurd h
primScalarNotManaged (TFin _) h = absurd h

0 primScalarSendable : (k : Reachability) -> (t : Ty) -> isPrimScalarTy t = True ->
                       (v : Nat -> a -> Maybe a) -> (acc : a) -> inspectTy k v t acc = Just acc
primScalarSendable (Undeclared _) TBool _ _ _ = Refl
primScalarSendable LocalOnly TBool _ _ _ = Refl
primScalarSendable PromisedCell TBool _ _ _ = Refl
primScalarSendable (FirstOrder _) TBool _ _ _ = Refl
primScalarSendable (Undeclared _) (TInt _ _) _ _ _ = Refl
primScalarSendable LocalOnly (TInt _ _) _ _ _ = Refl
primScalarSendable PromisedCell (TInt _ _) _ _ _ = Refl
primScalarSendable (FirstOrder _) (TInt _ _) _ _ _ = Refl
primScalarSendable (Undeclared _) TF64 _ _ _ = Refl
primScalarSendable LocalOnly TF64 _ _ _ = Refl
primScalarSendable PromisedCell TF64 _ _ _ = Refl
primScalarSendable (FirstOrder _) TF64 _ _ _ = Refl
primScalarSendable (Undeclared _) TF32 _ _ _ = Refl
primScalarSendable LocalOnly TF32 _ _ _ = Refl
primScalarSendable PromisedCell TF32 _ _ _ = Refl
primScalarSendable (FirstOrder _) TF32 _ _ _ = Refl
primScalarSendable (Undeclared _) TF16 _ _ _ = Refl
primScalarSendable LocalOnly TF16 _ _ _ = Refl
primScalarSendable PromisedCell TF16 _ _ _ = Refl
primScalarSendable (FirstOrder _) TF16 _ _ _ = Refl
primScalarSendable (Undeclared _) TBF16 _ _ _ = Refl
primScalarSendable LocalOnly TBF16 _ _ _ = Refl
primScalarSendable PromisedCell TBF16 _ _ _ = Refl
primScalarSendable (FirstOrder _) TBF16 _ _ _ = Refl
primScalarSendable _ TUnit h _ _ = absurd h
primScalarSendable _ TChar h _ _ = absurd h
primScalarSendable _ TBig h _ _ = absurd h
primScalarSendable _ TStr h _ _ = absurd h
primScalarSendable _ TBuilder h _ _ = absurd h
primScalarSendable _ (TSum _) h _ _ = absurd h
primScalarSendable _ (TProd _) h _ _ = absurd h
primScalarSendable _ (TArray _ _) h _ _ = absurd h
primScalarSendable _ (TLArray _ _) h _ _ = absurd h
primScalarSendable _ TBuffer h _ _ = absurd h
primScalarSendable _ (TIORef _) h _ _ = absurd h
primScalarSendable _ (TIOArray _) h _ _ = absurd h
primScalarSendable _ (TClosure _) h _ _ = absurd h
primScalarSendable _ (TMemo _) h _ _ = absurd h
primScalarSendable _ (THolePtr _) h _ _ = absurd h
primScalarSendable _ TReuseTok h _ _ = absurd h
primScalarSendable _ TF8E4M3 h _ _ = absurd h
primScalarSendable _ TF8E5M2 h _ _ = absurd h
primScalarSendable _ (TPacked4 _) h _ _ = absurd h
primScalarSendable _ (TVec _ _) h _ _ = absurd h
primScalarSendable _ (TFin _) h _ _ = absurd h

mutual
  public export
  0 strictlyLinearIsManaged : (t : Ty) -> isStrictlyLinearTy t = True -> isManagedTy t = True
  strictlyLinearIsManaged TReuseTok _ = Refl
  strictlyLinearIsManaged (THolePtr _) _ = Refl
  strictlyLinearIsManaged TBuilder _ = Refl
  strictlyLinearIsManaged (TVec _ a) h = strictlyLinearIsManaged a h
  strictlyLinearIsManaged (TProd ts) h = strictlyLinearIsManagedProd ts h
  strictlyLinearIsManaged TUnit h = absurd h
  strictlyLinearIsManaged TBool h = absurd h
  strictlyLinearIsManaged (TInt _ _) h = absurd h
  strictlyLinearIsManaged TF64 h = absurd h
  strictlyLinearIsManaged TChar h = absurd h
  strictlyLinearIsManaged TBig h = absurd h
  strictlyLinearIsManaged TStr h = absurd h
  strictlyLinearIsManaged (TSum _) h = absurd h
  strictlyLinearIsManaged (TArray _ _) h = absurd h
  strictlyLinearIsManaged (TLArray _ _) h = absurd h
  strictlyLinearIsManaged TBuffer h = absurd h
  strictlyLinearIsManaged (TIORef _) h = absurd h
  strictlyLinearIsManaged (TIOArray _) h = absurd h
  strictlyLinearIsManaged (TClosure _) h = absurd h
  strictlyLinearIsManaged (TMemo _) h = absurd h
  strictlyLinearIsManaged TF32 h = absurd h
  strictlyLinearIsManaged TF16 h = absurd h
  strictlyLinearIsManaged TBF16 h = absurd h
  strictlyLinearIsManaged TF8E4M3 h = absurd h
  strictlyLinearIsManaged TF8E5M2 h = absurd h
  strictlyLinearIsManaged (TPacked4 _) h = absurd h
  strictlyLinearIsManaged (TFin _) h = absurd h

  0 strictlyLinearIsManagedProd : (ts : List Ty) -> isStrictlyLinearTy (TProd ts) = True -> isManagedTy (TProd ts) = True
  strictlyLinearIsManagedProd [] h = absurd h
  strictlyLinearIsManagedProd (x :: xs) h with (isStrictlyLinearTy x) proof lx
    _ | True  = rewrite strictlyLinearIsManaged x lx in Refl
    _ | False = let ih = strictlyLinearIsManagedProd xs h in rewrite ih in orTrueR (isManagedTy x)
      where
        0 orTrueR : (b : Bool) -> (b || True) = True
        orTrueR True  = Refl
        orTrueR False = Refl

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

mutual
  public export
  0 retainSlotRejectsStrictlyLinear : (t : Ty) -> isStrictlyLinearTy t = True -> slotElementOk RetainSlot t = False
  retainSlotRejectsStrictlyLinear TReuseTok _ = Refl
  retainSlotRejectsStrictlyLinear (THolePtr _) _ = Refl
  retainSlotRejectsStrictlyLinear TBuilder _ = Refl
  retainSlotRejectsStrictlyLinear (TVec lanes a) h with (lanes > 0)
    _ | False = Refl
    _ | True  = case isPrimScalarTy a proof sc of
      False => Refl
      True  => absurd (trans (sym h) (primScalarNotLinear a sc))
  retainSlotRejectsStrictlyLinear (TProd ts) h = retainSlotRejectsStrictlyLinearProd ts h
  retainSlotRejectsStrictlyLinear TUnit h = absurd h
  retainSlotRejectsStrictlyLinear TBool h = absurd h
  retainSlotRejectsStrictlyLinear (TInt _ _) h = absurd h
  retainSlotRejectsStrictlyLinear TF64 h = absurd h
  retainSlotRejectsStrictlyLinear TChar h = absurd h
  retainSlotRejectsStrictlyLinear TBig h = absurd h
  retainSlotRejectsStrictlyLinear TStr h = absurd h
  retainSlotRejectsStrictlyLinear (TSum _) h = absurd h
  retainSlotRejectsStrictlyLinear (TArray _ _) h = absurd h
  retainSlotRejectsStrictlyLinear (TLArray _ _) h = absurd h
  retainSlotRejectsStrictlyLinear TBuffer h = absurd h
  retainSlotRejectsStrictlyLinear (TIORef _) h = absurd h
  retainSlotRejectsStrictlyLinear (TIOArray _) h = absurd h
  retainSlotRejectsStrictlyLinear (TClosure _) h = absurd h
  retainSlotRejectsStrictlyLinear (TMemo _) h = absurd h
  retainSlotRejectsStrictlyLinear TF32 h = absurd h
  retainSlotRejectsStrictlyLinear TF16 h = absurd h
  retainSlotRejectsStrictlyLinear TBF16 h = absurd h
  retainSlotRejectsStrictlyLinear TF8E4M3 h = absurd h
  retainSlotRejectsStrictlyLinear TF8E5M2 h = absurd h
  retainSlotRejectsStrictlyLinear (TPacked4 _) h = absurd h
  retainSlotRejectsStrictlyLinear (TFin _) h = absurd h

  0 retainSlotRejectsStrictlyLinearProd : (ts : List Ty) -> isStrictlyLinearTy (TProd ts) = True -> slotElementOk RetainSlot (TProd ts) = False
  retainSlotRejectsStrictlyLinearProd [] h = absurd h
  retainSlotRejectsStrictlyLinearProd (x :: xs) h with (isStrictlyLinearTy x) proof lx
    _ | True  = rewrite retainSlotRejectsStrictlyLinear x lx in Refl
    _ | False = rewrite retainSlotRejectsStrictlyLinearProd xs h in andFalseR (slotElementOk RetainSlot x)
      where
        0 andFalseR : (b : Bool) -> (b && False) = False
        andFalseR True  = Refl
        andFalseR False = Refl

mutual
  public export
  0 strictlyLinearInspectNone :
    (k : Reachability) -> Either (k = LocalOnly) (k = PromisedCell) ->
    (t : Ty) -> isStrictlyLinearTy t = True ->
    (v : Nat -> a -> Maybe a) -> (acc : a) -> inspectTy k v t acc = Nothing
  strictlyLinearInspectNone LocalOnly _ TReuseTok _ _ _ = Refl
  strictlyLinearInspectNone PromisedCell _ TReuseTok _ _ _ = Refl
  strictlyLinearInspectNone LocalOnly _ (THolePtr _) _ _ _ = Refl
  strictlyLinearInspectNone PromisedCell _ (THolePtr _) _ _ _ = Refl
  strictlyLinearInspectNone LocalOnly _ TBuilder _ _ _ = Refl
  strictlyLinearInspectNone PromisedCell _ TBuilder _ _ _ = Refl
  strictlyLinearInspectNone (Undeclared _) (Left Refl) _ _ _ _ impossible
  strictlyLinearInspectNone (Undeclared _) (Right Refl) _ _ _ _ impossible
  strictlyLinearInspectNone (FirstOrder _) (Left Refl) _ _ _ _ impossible
  strictlyLinearInspectNone (FirstOrder _) (Right Refl) _ _ _ _ impossible
  strictlyLinearInspectNone k kp (TVec _ t) h v acc = strictlyLinearInspectNone k kp t h v acc
  strictlyLinearInspectNone k kp (TProd ts) h v acc = strictlyLinearInspectFieldsNone k kp ts h v acc
  strictlyLinearInspectNone _ _ TUnit h _ _ = absurd h
  strictlyLinearInspectNone _ _ TBool h _ _ = absurd h
  strictlyLinearInspectNone _ _ (TInt _ _) h _ _ = absurd h
  strictlyLinearInspectNone _ _ TF64 h _ _ = absurd h
  strictlyLinearInspectNone _ _ TChar h _ _ = absurd h
  strictlyLinearInspectNone _ _ TBig h _ _ = absurd h
  strictlyLinearInspectNone _ _ TStr h _ _ = absurd h
  strictlyLinearInspectNone _ _ (TSum _) h _ _ = absurd h
  strictlyLinearInspectNone _ _ (TArray _ _) h _ _ = absurd h
  strictlyLinearInspectNone _ _ (TLArray _ _) h _ _ = absurd h
  strictlyLinearInspectNone _ _ TBuffer h _ _ = absurd h
  strictlyLinearInspectNone _ _ (TIORef _) h _ _ = absurd h
  strictlyLinearInspectNone _ _ (TIOArray _) h _ _ = absurd h
  strictlyLinearInspectNone _ _ (TClosure _) h _ _ = absurd h
  strictlyLinearInspectNone _ _ (TMemo _) h _ _ = absurd h
  strictlyLinearInspectNone _ _ TF32 h _ _ = absurd h
  strictlyLinearInspectNone _ _ TF16 h _ _ = absurd h
  strictlyLinearInspectNone _ _ TBF16 h _ _ = absurd h
  strictlyLinearInspectNone _ _ TF8E4M3 h _ _ = absurd h
  strictlyLinearInspectNone _ _ TF8E5M2 h _ _ = absurd h
  strictlyLinearInspectNone _ _ (TPacked4 _) h _ _ = absurd h
  strictlyLinearInspectNone _ _ (TFin _) h _ _ = absurd h

  0 strictlyLinearInspectFieldsNone :
    (k : Reachability) -> Either (k = LocalOnly) (k = PromisedCell) ->
    (ts : List Ty) -> isStrictlyLinearTy (TProd ts) = True ->
    (v : Nat -> a -> Maybe a) -> (acc : a) -> inspectFields k v ts acc = Nothing
  strictlyLinearInspectFieldsNone _ _ [] h _ _ = absurd h
  strictlyLinearInspectFieldsNone k kp (x :: xs) h v acc with (isStrictlyLinearTy x) proof lx
    _ | True  = rewrite strictlyLinearInspectNone k kp x lx v acc in Refl
    _ | False with (inspectTy k v x acc)
      _ | Nothing   = Refl
      _ | Just acc' = strictlyLinearInspectFieldsNone k kp xs h v acc'

public export
0 strictlyLinearNotSendable : (env : TypeEnv) -> (t : Ty) -> isStrictlyLinearTy t = True -> isSendTy env t = False
strictlyLinearNotSendable env t h =
  rewrite strictlyLinearInspectNone LocalOnly (Left Refl) t h (visitSum LocalOnly env env.sums) [] in Refl

public export
0 strictlyLinearNotPromotable : (sid : Nat) -> (t : Ty) -> isStrictlyLinearTy t = True ->
                                promotionDependencies (MkSumMeta sid [[t]] False) = Nothing
strictlyLinearNotPromotable sid t h =
  rewrite strictlyLinearInspectNone PromisedCell (Right Refl) t h (\s, ids => Just (s :: ids)) [] in Refl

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
  in (h, primScalarNotManaged el sc, primScalarNotLinear el sc,
      \env => rewrite primScalarSendable LocalOnly el sc (visitSum LocalOnly env env.sums) [] in Refl)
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
