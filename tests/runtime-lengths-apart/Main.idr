-- case: 0	0\n	first empty\nsecond empty\n
-- case: 2	2\n	3\n3\n
module Main

-- Two runtime lengths a signature names only as the indices of its
-- vectors are two values its type does not fix: each index is `?` where
-- it stands, never one term for both, so a match on one vector says
-- nothing of the other's length, and each call passes vectors of two
-- lengths.

import Prelude
import Data.Vect

shapes : (n, m : Nat) -> Vect n Int -> Vect m Int -> String
shapes _ _ [] [] = "both empty"
shapes _ _ [] (_ :: _) = "first empty"
shapes _ _ (_ :: _) [] = "second empty"
shapes _ _ (x :: _) (y :: _) = show (x + y)

main : IO ()
main = do
  line <- getLine
  let n = the Nat (cast line)
  putStrLn (shapes n (S n) (replicate n 1) (replicate (S n) 2))
  putStrLn (shapes (S n) n (replicate (S n) 1) (replicate n 2))
