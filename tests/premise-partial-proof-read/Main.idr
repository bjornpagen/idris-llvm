module Main

-- A vector read at a `Fin` made of a natural on a premise a `partial`
-- lemma gives, which never returns: the premise states nothing, so the
-- natural is checked below the bound before it is a `Fin` of it, and every
-- coordinate the program reads by is checked against its axis's extent.
-- An index below the length reads its element; one past it ends the run
-- with the guard's crash, where today it reads outside the vector.

import Prelude
import Array

partial
bogus : (i, n : Nat) -> LT i n
bogus i n = bogus i n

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
  printLn (v !! [< natToFinLT i {prf = bogus i 3}])
