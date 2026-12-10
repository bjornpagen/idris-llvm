module Main

-- A box of a Fin made at its largest value, then retyped by an unproved
-- equation of bounds to a box whose bound the program fixes: the box at
-- that bound holds its Fin in a word of the bound's width, so the re-pack
-- into it tests the number on the premise's grounds, where the number at
-- the bound's largest value is within it and reads back whole, and one past
-- it is the premise's crash.

import Prelude
import Data.Fin

data Box : Nat -> Type where
  MkBox : Fin n -> Box n

claim : (n, m : Nat) -> n = m
claim n m = claim n m

forged : {k : Nat} -> Box (S k) -> Box 3
forged b = rewrite claim 3 (S k) in b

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
  case forged (MkBox (last {n = k})) of
    MkBox i => printLn (finToNat i)
