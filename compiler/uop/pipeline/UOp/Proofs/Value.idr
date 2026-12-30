-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Scalar values, checked casts, faults and reduction laws.
module UOp.Proofs.Value

import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality
import UOp.Bits
import UOp.Op
import UOp.Proofs.Alu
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
  (x : BitsWord (finBoundWidth b)) -> (cast (rawBits x) < b) = False ->
  UOp.Value.scalarCast (CTUIntFin {b} {valid}) (VBits (finBoundWidth b) Unsigned x) = Stuck OutOfFinRange
finOutOfRangeFaults _ _ oob = rewrite oob in Refl

public export
0 finNarrowInRangeExact :
  (b : Bits64) -> {auto 0 valid : ValidFinBound b} ->
  (x : BitsWord (finBoundWidth b)) -> (cast (rawBits x) < b) = True ->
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
0 foldCastUIntFinOutOfRange :
  (b : Bits64) -> {auto 0 valid : ValidFinBound b} ->
  (n : Integer) -> (cast (rawBits (bitsWord (finBoundWidth b) n)) < b) = False ->
  foldCast CastBitcast (TFin b) (CBits (finBoundWidth b) Unsigned n) = Nothing
foldCastUIntFinOutOfRange b {valid} n oob =
  rewrite decEqRefl decEqWidth (finBoundWidth b) in
  rewrite boolTrueRestore (isValidFinBound b) valid in
  rewrite oob in Refl

public export
0 foldCastUIntFinInRange :
  (b : Bits64) -> {auto 0 valid : ValidFinBound b} ->
  (n : Integer) -> (cast (rawBits (bitsWord (finBoundWidth b) n)) < b) = True ->
  foldCast CastBitcast (TFin b) (CBits (finBoundWidth b) Unsigned n) =
  Just (CFin b (cast (rawBits (bitsWord (finBoundWidth b) n))))
foldCastUIntFinInRange b {valid} n ok =
  rewrite decEqRefl decEqWidth (finBoundWidth b) in
  rewrite boolTrueRestore (isValidFinBound b) valid in
  rewrite ok in
  rewrite valid in rewrite ok in Refl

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
0 divByZeroAlwaysStuck :
  {0 op : AluOp} -> {0 w : Width} -> {0 s : Signedness} ->
  (dt : AluDivTyping op (TInt w s)) -> (a : Value (TInt w s)) ->
  (d : BitsWord w) -> rawBits d = 0 ->
  scalarAlu (ATDiv dt) [a, VBits w s d] = Stuck DivisionByZero
divByZeroAlwaysStuck (ADTDiv _ _) (VBits _ _ _) d eq = rewrite rejectZero d eq in Refl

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

public export
0 combineBoolReduceExact :
  {0 ac : AcOp} -> ReduceTyping ac TBool -> (a, b : Value TBool) ->
  (v : Value TBool ** combine ac a b = Exact v)
combineBoolReduceExact ReduceAnd (VBool x) (VBool y) = (VBool (x && y) ** Refl)
combineBoolReduceExact ReduceOr  (VBool x) (VBool y) = (VBool (x || y) ** Refl)
combineBoolReduceExact ReduceXor (VBool x) (VBool y) = (VBool (x /= y) ** Refl)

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
