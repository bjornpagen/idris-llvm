module Main

-- A vector rewritten by an unproved equation of lengths, stored in a list
-- and read back: the list's cell holding it is presumed in turn, so the
-- vector read out of it is presumed where it is zipped, and a shorter one
-- ends the run with the premise's crash where zipWith reaches the case its
-- lengths exclude, where today it reads past it.

import Prelude
import Data.Vect

claim : (n, m : Nat) -> n = m
claim n m = claim n m

stored : {n, m : Nat} -> Vect m Int -> List (Vect n Int)
stored ys = [rewrite claim n m in ys]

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
  case stored {n = 3} (replicate k 2) of
    [ys] => printLn (toList (zipWith (+) (replicate 3 1) ys))
    _ => putStrLn "none"
