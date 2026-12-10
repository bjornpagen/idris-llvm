-- expect: elaboration, line 23
module Main

-- A false equation: the left side's inner function returns its own
-- argument, the right side's the outer `x`. The conversion check names
-- each binder it goes under, `x` first, and its eta step quotes the right
-- side's body, `k (\y => x)`, naming the quotation's binder `y` afresh,
-- first too: both count from zero. A bound name is a quotation's binder
-- only when it is that binder's whole name, as every other reader of a
-- bound name takes it, and the equation is refused where it is proved.
-- Were a bound name taken for the quotation's binder of the same number,
-- `x` would become `y`, the two sides one term, and the equation
-- accepted; the same capture over the frontend's own bound names would
-- bring a field type `Vect n a` under its `{0 a : Type}` back as `Vect a
-- a`. The stock Idris accepts this.

import Prelude

%default total

0 wrong : (k : (Nat -> Nat) -> Nat -> Nat) ->
          (\x : Nat => \z : Nat => k (\y : Nat => y) z) = (\x : Nat => k (\y : Nat => x))
wrong k = Refl

main : IO ()
main = putStrLn "unreached"
