module Main

-- A function that matches an erased equality a lemma Idris cannot prove
-- terminating gives, and ends in a tail call inside the region the match
-- opens: the call stays its function's tail, and what it gives is read
-- presumed at every call of the function, so a read past the vector the
-- tail call really built ends with the premise's crash where the vector
-- runs out, where today it reads past it.

import Prelude
import Data.Vect

claim : (n, m : Nat) -> n = m
claim n m = claim n m

twos : (0 prf : n = 2) -> Vect n Int
twos Refl = replicate 2 9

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
  let v = twos {n = 5} (claim 5 2)
  case k of
    0 => printLn (index 1 v)
    _ => printLn (index 4 v)
