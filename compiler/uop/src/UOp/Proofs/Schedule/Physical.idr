-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Standalone erased injectivity proof for ordinary 64-bit row addressing.
module UOp.Proofs.Schedule.Physical

import Data.Nat

%default total

0 notLtSelf : {a : Nat} -> LT a a -> Void
notLtSelf (LTESucc p) = notLtSelf p

0 plusCancelL : (k, a, b : Nat) -> k + a = k + b -> a = b
plusCancelL Z     _ _ eq = eq
plusCancelL (S k) a b eq = plusCancelL k a b (injective eq)

0 zeroRowAbsurd : (r, c1, c2, w, p : Nat) -> LT c1 w -> LTE w p ->
                  c1 = S r * p + c2 -> Void
zeroRowAbsurd r c1 c2 w p h1 hw eq =
  let c1LtP : LT c1 p = transitive h1 hw
      rhsGeP : LTE p (S r * p + c2) =
        rewrite sym (plusAssociative p (r * p) c2) in lteAddRight p
      rhsGeC1 : LTE (S c1) (S r * p + c2) = transitive c1LtP rhsGeP
  in notLtSelf (replace {p = \m => LTE (S c1) m} (sym eq) rhsGeC1)

||| Erased injectivity theorem for ordinary 64-bit row addressing:
||| if columns fit inside `width <= pitch`, equal linear offsets imply equal `(row, col)`.
public export
0 rowAddressInjective : (r1, r2, c1, c2, w, p : Nat) ->
                        LT c1 w -> LT c2 w -> LTE w p ->
                        r1 * p + c1 = r2 * p + c2 -> (r1 = r2, c1 = c2)
rowAddressInjective Z Z c1 c2 _ _ _ _ _ eq = (Refl, eq)
rowAddressInjective Z (S r2) c1 c2 w p h1 _ hw eq =
  absurd (zeroRowAbsurd r2 c1 c2 w p h1 hw eq)
rowAddressInjective (S r1) Z c1 c2 w p _ h2 hw eq =
  absurd (zeroRowAbsurd r1 c2 c1 w p h2 hw (sym eq))
rowAddressInjective (S r1) (S r2) c1 c2 w p h1 h2 hw eq =
  let eq' = trans (plusAssociative p (r1 * p) c1)
                  (trans eq (sym (plusAssociative p (r2 * p) c2)))
      (hr, hc) = rowAddressInjective r1 r2 c1 c2 w p h1 h2 hw (plusCancelL p (r1 * p + c1) (r2 * p + c2) eq')
  in (cong S hr, hc)
