-- case: 0	0\n	0\n
-- case: 1000	1000\n	1498500\n
-- case: 4	4\n	18\n
module Main

-- A loop the termination checker does not prove ends (it counts up),
-- writing a linear array at a `Fin` whose premise `choose` gives, a total
-- function, as a value the run computes: the premise is a fact whatever
-- the code that uses it, so no write is checked, and the run gives the
-- array's sum.

import Prelude
import Data.So
import Array
import Linear.Notation

fill : {n : Nat} -> (1 _ : LArray [<n] Int) -> Nat -> LArray [<n] Int
fill a i = case choose (i < n) of
  Left inside => fill (LArray.write a [< natToFinLt i @{inside}] (cast i * 3)) (S i)
  Right _ => a

readInt : IO Int
readInt = go 0
  where
    go : Int -> IO Int
    go acc = do
      c <- getChar
      if isDigit c then go (acc * 10 + cast (ord c - 48)) else pure acc

main : IO ()
main = do
  k <- readInt
  let n = cast {to = Nat} k
  let MkBang v = withArray [<n] (the Int 0) (\a => LArray.freeze (fill a 0))
  printLn (sum v)
