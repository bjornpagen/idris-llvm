module Main

-- A natural made a `Fin` of a bound the function leaves open, on a premise
-- a lemma Idris cannot prove terminating gives: the numeral holds the
-- natural as it is, presumed below the bound, so its value reads back
-- whole, never truncated to the bound's width once a caller fixes it; and
-- a vector read by it walks the vector until the vector runs out, where the
-- case Idris's coverage excluded by the bound is the premise's crash, where
-- today it reads past the vector.

import Prelude
import Data.Fin
import Data.Vect

partial
bogus : (i, n : Nat) -> LT i n
bogus i n = bogus i n

toFin : (i : Nat) -> {0 n : Nat} -> Fin n
toFin i = natToFinLT i {prf = bogus i n}

readNat : IO Nat
readNat = go 0
  where
    go : Nat -> IO Nat
    go acc = do
      c <- getChar
      if isDigit c then go (acc * 10 + cast (ord c - 48)) else pure acc

main : IO ()
main = do
  k <- readNat
  let i = toFin {n = 3} k
  printLn (finToNat i)
  printLn (index i (the (Vect 3 Int) [10, 20, 30]))
