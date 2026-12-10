module Main

-- Two vectors zipped after a rewrite by an equation of their lengths that
-- a lemma Idris cannot prove terminating gives: the premise states nothing,
-- so what the rewrite makes of the second vector's length is a
-- presumption, which the copy of zipWith taking it reads as no fact. Where
-- the lengths agree the zip runs; where the second is shorter, zipWith
-- reaches the case Idris's coverage excluded by the lengths, and the run
-- ends with the premise's crash, where today it reads past the shorter
-- vector.

import Prelude
import Data.Vect

claim : (n, m : Nat) -> n = m
claim n m = claim n m

zipLen : {n, m : Nat} -> Vect n Int -> Vect m Int -> Vect n Int
zipLen xs ys = zipWith (+) xs (rewrite claim n m in ys)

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
  printLn (toList (zipLen (replicate 3 1) (replicate k 2)))
