module Main

-- Two arrays zipped after a rewrite by an equation of their shapes that a
-- lemma Idris cannot prove terminating gives: the second array is
-- presumed at the first's shape, so every read of it the zip makes checks
-- its coordinate against the extent it really carries, and a shorter one
-- ends the run with the premise's crash at the first read past it, where
-- today it reads past the array.

import Prelude
import Array

claim : (n, m : Nat) -> n = m
claim n m = claim n m

readNat : IO Nat
readNat = go 0
  where
    go : Nat -> IO Nat
    go acc = do
      c <- getChar
      if isDigit c then go (acc * 10 + cast (ord c - 48)) else pure acc

sums : {k : Nat} -> Vector 3 Int -> Vector k Int -> Vector 3 Int
sums xs ys = zipWith (+) xs (rewrite claim 3 k in ys)

main : IO ()
main = do
  k <- readNat
  let xs = the (Vector 3 Int) (fromList [1, 2, 3])
  let ys = fill ([<] :< k) (the Int 10)
  let zs = sums xs ys
  printLn (zs !! ([<] :< 0))
  printLn (zs !! ([<] :< 2))
