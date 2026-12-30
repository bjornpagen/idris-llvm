-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Standalone erased non-aliasing and budget proofs for aligned multi-stage
||| shared-memory ring buffers defined in `UOp.Schedule.Legality`.
module UOp.Proofs.Schedule.Legality

import Data.Fin
import Data.Nat
import UOp.Schedule.Legality

%default total

0 lteMultMonoR : (a, b, w : Nat) -> LTE a b -> LTE (a * w) (b * w)
lteMultMonoR Z     _     _ _           = LTEZero
lteMultMonoR (S _) Z     _ p           = absurd p
lteMultMonoR (S a) (S b) w (LTESucc p) = plusLteMonotoneLeft w (a * w) (b * w) (lteMultMonoR a b w p)

0 natLtOrGt : (a, b : Nat) -> Not (a = b) -> Either (LT a b) (LT b a)
natLtOrGt Z     Z     neq = void (neq Refl)
natLtOrGt Z     (S _) _   = Left (LTESucc LTEZero)
natLtOrGt (S _) Z     _   = Right (LTESucc LTEZero)
natLtOrGt (S a) (S b) neq = case natLtOrGt a b (\eq => neq (cong S eq)) of
  Left lt  => Left (LTESucc lt)
  Right gt => Right (LTESucc gt)

0 sliceStepEq : (k, w : Nat) -> k * w + w = S k * w
sliceStepEq k w = plusCommutative (k * w) w

0 finNatInj : {0 len : Nat} -> (a, b : Fin len) -> finToNat a = finToNat b -> a = b
finNatInj FZ     FZ     _  = Refl
finNatInj (FS x) (FS y) eq = cong FS (finNatInj x y (cong pred eq))
finNatInj FZ     (FS _) eq = absurd eq
finNatInj (FS _) FZ     eq = absurd eq

0 finLtBound : {0 len : Nat} -> (x : Fin len) -> LTE (S (finToNat x)) len
finLtBound FZ     = LTESucc LTEZero
finLtBound (FS x) = LTESucc (finLtBound x)

||| Universal erased non-aliasing proof for any two distinct stages of an aligned
||| double- or multi-buffered tile ring: `[off(s1), off(s1)+slice)` and
||| `[off(s2), off(s2)+slice)` are strictly disjoint in shared-memory bytes.
public export
0 ringSlicesDisjoint :
  (l : RingLayout) -> (s1, s2 : Fin l.stages) -> Not (s1 = s2) ->
  Either (LTE (ringOffset l s1 + l.sliceBytes) (ringOffset l s2))
         (LTE (ringOffset l s2 + l.sliceBytes) (ringOffset l s1))
ringSlicesDisjoint l s1 s2 neq =
  case natLtOrGt (finToNat s1) (finToNat s2) (\eq => neq (finNatInj s1 s2 eq)) of
    Left lt  => Left (rewrite sliceStepEq (finToNat s1) l.sliceBytes in
                      lteMultMonoR (S (finToNat s1)) (finToNat s2) l.sliceBytes lt)
    Right gt => Right (rewrite sliceStepEq (finToNat s2) l.sliceBytes in
                       lteMultMonoR (S (finToNat s2)) (finToNat s1) l.sliceBytes gt)

||| Every stage slice `[off(s), off(s)+slice)` fits inside `maxSharedBytes`.
public export
0 ringSliceWithinBudget : (l : RingLayout) -> (s : Fin l.stages) ->
                          LTE (ringOffset l s + l.sliceBytes) l.maxSharedBytes
ringSliceWithinBudget l s =
  rewrite sliceStepEq (finToNat s) l.sliceBytes in
  transitive (lteMultMonoR (S (finToNat s)) l.stages l.sliceBytes (finLtBound s)) l.fitsTotal
