-- case: 0	0\n	0\n2\n102\n3\n
-- case: 1	1\n	8\n10\n105\n3\n
-- case: 1000	1000\n	8000\n8002\n3102\n3\n
-- case: 4	4\n	32\n34\n114\n3\n
module Main

-- An implementation that mentions a runtime value only where Idris erases
-- it is a compile-time value all the same: `Foldable (Vect n)` takes the
-- length with quantity 0, so `sum` over a vector whose length is a runtime
-- argument specializes as over any other vector, whether the instance knows
-- the length's shape (`S k`, which Res needs) or not.

import Prelude
import Data.Vect

Res : Nat -> Type
Res Z = String
Res (S _) = Integer

total
withLength : (n : Nat) -> Vect n Int -> Int
withLength n xs = sum xs + cast n

total
shaped : (n : Nat) -> Res n -> Vect n Int -> Integer
shaped Z s xs = cast (length s) + cast (sum xs)
shaped (S k) r xs = r + cast (sum xs)

main : IO ()
main = do
  line <- getLine
  let k = the Nat (cast line)
  printLn (withLength k (replicate k 7))
  printLn (withLength (S k) (1 :: replicate k 7))
  printLn (shaped (S k) 100 (2 :: replicate k 3))
  printLn (shaped Z "abc" [])
