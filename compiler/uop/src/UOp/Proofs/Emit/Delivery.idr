-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Erased arithmetic and bound lemmas for `UOp.Emit.Delivery`.
module UOp.Proofs.Emit.Delivery

import Data.Nat

%default total

||| O(1) runtime `lte` soundness returning erased proofs (zero `LTESucc` allocation).
public export
0 lteBoolSound : (m, n : Nat) -> lte m n = True -> LTE m n
lteBoolSound Z     _     _ = LTEZero
lteBoolSound (S _) Z     p = absurd p
lteBoolSound (S m) (S n) p = LTESucc (lteBoolSound m n p)

public export
0 minusLte : (k, j : Nat) -> LTE (minus k j) k
minusLte k     Z     = rewrite minusZeroRight k in reflexive
minusLte Z     (S _) = LTEZero
minusLte (S k) (S j) = lteSuccRight (minusLte k j)

public export
0 minusPosLt : (rem, d : Nat) -> LT Z rem -> LT Z d -> LT (minus rem d) rem
minusPosLt (S k) (S j) _ _ = LTESucc (minusLte k j)

public export
0 plusMinusEq : (base, span, rem, tot : Nat) -> LTE span rem -> base + rem = tot ->
                (base + span) + minus rem span = tot
plusMinusEq base span rem tot spLe eq =
  rewrite sym (plusAssociative base span (minus rem span)) in
  rewrite plusCommutative span (minus rem span) in
  rewrite plusMinusLte span rem spLe in eq
