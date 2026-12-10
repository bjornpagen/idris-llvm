module Main

-- A suspension of a vector, rewritten by an equation of lengths that a
-- lemma Idris cannot prove terminating gives, leaves the rewrite's region
-- at a lazy type stating the rewritten length; forcing it gives the vector
-- at the length the suspension's type states. The suspension is presumed
-- where it leaves the region, so the forced vector is presumed in turn, and
-- a read past the cells it really holds ends with the premise's crash,
-- where without the presumption it reads past them.

import Prelude
import Data.Vect

claim : (n, m : Nat) -> n = m
claim n m = claim n m

later : (k : Nat) -> Lazy (Vect k Int)
later k = Delay (replicate k 7)

forged : (k : Nat) -> Lazy (Vect 3 Int)
forged k = rewrite claim 3 k in later k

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
  printLn (index 2 (Force (forged k)))
