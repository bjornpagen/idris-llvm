-- case: seven	7\n	15\n0\n15\n101\n15\n212\n19\n
-- case: zero	0\n	1\n0\n1\n101\n1\n205\n12\n
module Main

-- A `where` helper whose `with` clause binds pattern names that shadow
-- enclosing variables must still pass the enclosing variables to its helper
-- by scope position, not by name lookup. Checks both runtime separation
-- (outer vs inner values, with an enclosing let) and dependent proofs whose
-- outer and inner types differ.

import Prelude

%default total

covering
readNat : IO Nat
readNat = go 0
  where
    covering
    go : Nat -> IO Nat
    go acc = do
      c <- getChar
      if isDigit c then go (acc * 10 + cast (ord c - 48)) else pure acc

-- Outer `x` (via `useOuter`), outer `let bias`, and inner shadowed `x`
-- across a nested `with`.
outerAndInner : (x : Nat) -> Nat -> (Nat, Nat)
outerAndInner x innerInit =
  let bias = x + 1
      useOuter : Nat
      useOuter = x + bias

      go : (x : Nat) -> (Nat, Nat)
      go x with (x == 0)
        go x | True = (useOuter, x)
        go x | False with (x == 1)
          go x | False | True = (useOuter, x + 100)
          go x | False | False = (useOuter, x + 200)
  in go innerInit

-- Dependent proof shadowed with a different index (`ys` vs `xs`) and `proof e`.
depShadow : (x : Nat) -> (xs : List Nat) -> (x :: xs) = (x :: xs) -> Nat
depShadow x xs prf = walk x xs prf
  where
    walk : (x : Nat) -> (ys : List Nat) -> (x :: ys) = (x :: ys) -> Nat
    walk x [] _ = x
    walk x (y :: ys) prf with (x == y) proof e
      walk x (y :: ys) prf | True = walk y ys Refl + 10
      walk x (y :: ys) prf | False = walk y ys Refl + 1

covering
main : IO ()
main = do
  n <- readNat
  let (o0, i0) = outerAndInner n 0
  let (o1, i1) = outerAndInner n 1
  let (o2, i2) = outerAndInner n (n + 5)
  let d = depShadow n [n, n + 1] Refl
  printLn o0
  printLn i0
  printLn o1
  printLn i1
  printLn o2
  printLn i2
  printLn d
