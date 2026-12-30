-- case: 1	1\n	1\n
-- case: 1000000	1000000\n	1000000\n
module Main

-- A natural made a `Fin` of a bound the function leaves open, on a premise
-- a lemma Idris cannot prove terminating gives, read back once as a
-- natural: the call's result is presumed at the caller, each cast between
-- it and the read a presumption composed of the one below, and the read
-- steps down through all of them to the first. The `Fin` is used once, so
-- every link it stepped past goes, and none is left reading it beside the
-- read. The natural reads back whole, never truncated to the bound.

import Prelude
import Data.Fin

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
  printLn (finToNat (toFin {n = 3} k))
