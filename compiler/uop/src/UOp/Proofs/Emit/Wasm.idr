-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Erased arithmetic, interval-split, and termination measure lemmas for
||| `UOp.Emit.Wasm.descriptors`.
module UOp.Proofs.Emit.Wasm

import Data.List
import Data.Nat
import UOp.Proofs.Emit.Delivery
import UOp.Proofs.Emit.LLVM.Shard

%default total

public export
0 lteFalseGe : (m, n : Nat) -> lte m n = False -> LT n m
lteFalseGe Z     _     p = absurd p
lteFalseGe (S _) Z     _ = LTESucc LTEZero
lteFalseGe (S m) (S n) p = LTESucc (lteFalseGe m n p)

public export
0 minusPosFromLt : (a, b : Nat) -> LT a b -> LTE 1 (minus b a)
minusPosFromLt Z     (S _) _            = LTESucc LTEZero
minusPosFromLt (S a) (S b) (LTESucc lt) = minusPosFromLt a b lt

public export
0 minusOneSucc : (n : Nat) -> LT Z n -> S (minus n 1) = n
minusOneSucc Z     lt = absurd lt
minusOneSucc (S k) _  = rewrite minusZeroRight k in Refl

public export
0 plusMinusLeft : (a, b : Nat) -> LTE a b -> a + minus b a = b
plusMinusLeft a b le = rewrite plusCommutative a (minus b a) in plusMinusLte a b le

public export
0 subLtSub : (a, b, c : Nat) -> LTE c a -> LT a b -> LT (minus a c) (minus b c)
subLtSub a     b     Z     _            lt = rewrite minusZeroRight a in rewrite minusZeroRight b in lt
subLtSub Z     _     (S _) ca           _  = absurd ca
subLtSub (S _) Z     (S _) _            lt = absurd lt
subLtSub (S a) (S b) (S c) (LTESucc ca) (LTESucc lt) = subLtSub a b c ca lt

public export
0 ltRightOfSplit : (idx, mid, sp : Nat) -> LTE mid idx -> LT idx sp ->
                   LT (minus idx mid) (minus sp mid)
ltRightOfSplit idx mid sp le lt = subLtSub idx sp mid le lt

public export
0 ge2OfLtLt : (a, b, sp : Nat) -> LT a b -> LT b sp -> LTE 2 sp
ge2OfLtLt _ _ _ (LTESucc _) (LTESucc (LTESucc _)) = LTESucc (LTESucc LTEZero)

public export
0 splitTotal : (mid, sp : Nat) -> LT mid sp -> mid + minus sp mid = S (minus sp 1)
splitTotal mid sp mLt =
  trans (plusMinusLeft mid sp (lteSuccLeft mLt))
        (sym (minusOneSucc sp (transitive (LTESucc LTEZero) mLt)))

public export
0 splitClaimStep : (mid, sp : Nat) -> LTE 1 mid -> LT mid sp ->
                   S (minus mid 1 + minus (minus sp mid) 1) = minus sp 1
splitClaimStep mid sp mGe1 mLt =
  injective $
    trans (cong S (cong (+ minus (minus sp mid) 1) (minusOneSucc mid mGe1))) $
    trans (plusSuccRightSucc mid (minus (minus sp mid) 1)) $
    trans (cong (mid +) (minusOneSucc (minus sp mid) (minusPosFromLt mid sp mLt)))
          (splitTotal mid sp mLt)

public export
0 splitStepLeft : (mid, sp, lu : Nat) -> LT mid sp -> S lu = minus mid 1 ->
                  S (lu + minus sp mid) = minus sp 1
splitStepLeft Z     _  _  _   stepL = absurd stepL
splitStepLeft (S k) sp lu mLt stepL =
  injective $
    trans (cong S (cong (+ minus sp (S k)) stepL)) $
    trans (cong (+ minus sp (S k)) (minusOneSucc (S k) (LTESucc LTEZero)))
          (splitTotal (S k) sp mLt)

public export
0 splitStepRight : (mid, sp, ru : Nat) -> LT mid sp -> S ru = minus (minus sp mid) 1 ->
                   S (mid + ru) = minus sp 1
splitStepRight mid sp ru mLt stepR =
  injective $
    trans (cong S (plusSuccRightSucc mid ru)) $
    trans (plusSuccRightSucc mid (S ru)) $
    trans (cong (mid +) (trans (cong S stepR) (minusOneSucc (minus sp mid) (minusPosFromLt mid sp mLt))))
          (splitTotal mid sp mLt)

public export
0 lengthRevOnto : (acc, xs : List a) -> length (reverseOnto acc xs) = length xs + length acc
lengthRevOnto acc []        = Refl
lengthRevOnto acc (x :: xs) =
  rewrite lengthRevOnto (x :: acc) xs in
  sym (plusSuccRightSucc (length xs) (length acc))

public export
0 lengthRev : (xs : List a) -> length (reverse xs) = length xs
lengthRev xs = rewrite lengthRevOnto [] xs in plusZeroRightNeutral (length xs)

public export
0 workClaimLte : (u', u, b : Nat) -> S u' = u -> LTE (twice u' + S b) (twice u + b)
workClaimLte u' .(S u') b Refl =
  rewrite sym (plusSuccRightSucc (twice u') b) in
  lteSuccRight reflexive

public export
0 workStepLt : (u', u, r, b', b : Nat) ->
               LTE (twice u' + b') (twice u + b) ->
               LT (twice u' + (r + b')) (twice u + (S r + b))
workStepLt u' u r b' b dec =
  rewrite plusAssociative (twice u') r b' in
  rewrite plusCommutative (twice u') r in
  rewrite sym (plusAssociative r (twice u') b') in
  rewrite plusAssociative (twice u) (S r) b in
  rewrite plusCommutative (twice u) (S r) in
  rewrite sym (plusAssociative (S r) (twice u) b) in
  LTESucc (plusLteMonotone reflexive dec)

public export
0 workFlipStepLt : (u', u, r, b' : Nat) -> (back : List a) ->
                   length (reverse back) = S r ->
                   LTE (twice u' + b') (twice u + 0) ->
                   LT (twice u' + (r + b')) (twice u + (0 + length back))
workFlipStepLt u' u r b' back revEq dec =
  rewrite lenEq in
  rewrite sym (plusZeroRightNeutral (S r)) in step
  where
    lenEq : length back = S r
    lenEq = trans (sym (lengthRev back)) revEq
    step : LT (twice u' + (r + b')) (twice u + (S r + 0))
    step = workStepLt u' u r b' 0 dec
