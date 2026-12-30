-- case: digit	0\n	54\n
-- case: letter	A\n	71\n
module Main

-- A quantity-0 definition stands in a runtime argument's type: the
-- vector's length is `twice n`, an index Idris proved, read through the
-- definition's position. The definition's body reads its binder, so the
-- index keeps `n`, a ghost of each instance: a quantity-0 definition runs
-- nowhere, yet its positions are read as much as its body and type read
-- them, never by nothing for its quantity alone.

import Prelude
import Data.Vect

0 twice : Nat -> Nat
twice n = n + n

summed : (0 n : Nat) -> Vect (twice n) Integer -> Integer
summed n xs = foldr (+) 0 xs

main : IO ()
main = do
  c <- getChar
  printLn (summed 2 [1, 2, 3, cast (ord c)])
