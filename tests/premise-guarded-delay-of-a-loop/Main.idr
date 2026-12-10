module Main

-- A premise forced out of a suspension a `covering` function gives,
-- which loops when forced: the walk reads the premise through the force
-- and the suspension to the function, which Idris did not prove ends, so
-- the premise states nothing: the natural is checked below the bound
-- before it is a `Fin` of it. An index below the length reads its
-- element; one past it ends the run with the guard's crash.

import Prelude
import Array

covering
later : (i, n : Nat) -> Inf (LT i n)
later i n = Delay (Force (later i n))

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
  let i = cast {to = Nat} k
  let v = the (Vector 3 Int) (fromList [10, 20, 30])
  printLn (v !! [< natToFinLT i {prf = Force (later i 3)}])
