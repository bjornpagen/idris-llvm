module Main

-- A constructor whose field's length is its binder plus one, built of a
-- vector a rewrite by an unproved equation of lengths gave: no field's
-- hole is the binder alone, so the binder stays the presumed one, and the
-- value built is presumed at its own index; the field read back out of it
-- is presumed in turn, and a read past the cells it really holds ends with
-- the premise's crash, where today it reads past them.

import Prelude
import Data.Vect

claim : (n, m : Nat) -> n = m
claim n m = claim n m

data Grown : Nat -> Type where
  MkGrown : Vect (S n) Int -> Grown n

cellsOf : Grown n -> Vect (S n) Int
cellsOf (MkGrown v) = v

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
  let g = the (Grown 2) (MkGrown (rewrite claim 3 k in replicate k 5))
  printLn (index 2 (cellsOf g))
