module Main

import Prelude
import Data.Nat

-- Proofs of quantity 0 whose types a type-level recursion computes, beside
-- the run-time code they are written for: a record's erased field, a
-- definition of quantity 0 that takes it apart, given as an erased argument,
-- and an interface's erased law. None of them runs, so none of what they
-- compute is an instance the program makes.

-- Every item is at most the bound, by recursion on the list.
allBelow : List Nat -> Nat -> Type
allBelow [] b = ()
allBelow (x :: xs) b = (LTE x b, allBelow xs b)

0 Sealed : List Nat -> Nat -> Type
Sealed xs b = (LTE (length xs) b, allBelow xs b)

record Bounded where
  constructor MkBounded
  bound : Nat
  items : List Nat
  0 sealed : Sealed items bound

0 below : (r : Bounded) -> allBelow (items r) (bound r)
below r = snd (sealed r)

sumBelow : (xs : List Nat) -> (b : Nat) -> (0 _ : allBelow xs b) -> Nat
sumBelow [] b _ = 0
sumBelow (x :: xs) b ok = x + sumBelow xs b (snd ok)

total' : Bounded -> Nat
total' r = sumBelow (items r) (bound r) (below r)

interface Sized a where
  size : a -> Nat
  0 kept : {0 b : Type} -> (xs : List Nat) -> (x : a) -> allBelow xs (size x) -> allBelow xs (size x)

0 keptBelow : (xs : List Nat) -> (n : Nat) -> allBelow xs n -> allBelow xs n
keptBelow xs n ok = fst (ok, ())

Sized Bounded where
  size r = total' r
  kept xs r ok = keptBelow xs (size r) ok

three : Bounded
three = MkBounded 3 [1, 2, 3] (lteAddRight 3, (lteAddRight 1, (lteAddRight 2, (lteAddRight 3, ()))))

main : IO ()
main = do
  printLn (total' three)
  printLn (size three)
  printLn (map size [three, MkBounded 2 [2] (lteAddRight 1, (lteAddRight 2, ()))])
