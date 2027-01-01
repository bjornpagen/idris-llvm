-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Main

import Data.Fin
import Data.Nat

%default total

-- The index can fit a word while the sum already needs a large integer.
sumFrom : (n, i, left : Nat) -> (0 _ : i + left = n) -> Nat -> Nat
sumFrom _ _ Z _ acc = acc
sumFrom n i (S k) same acc =
  let 0 next = trans (plusSuccRightSucc i k) same
      ix = natToFinLT i {prf = replace {p = LTE (S i)} next (lteAddRight (S i))}
  in sumFrom n (S i) k next (acc + finToNat ix)

main : IO ()
main = do
  i <- map (integerToNat . cast) getLine
  k <- map (integerToNat . cast) getLine
  printLn (sumFrom (i + k) i k Refl 0)
