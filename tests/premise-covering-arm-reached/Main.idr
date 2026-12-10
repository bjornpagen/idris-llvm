module Main

-- A covering function whose clauses leave out the empty vector, which its
-- type excludes, given a vector a rewrite by an unproved equation of
-- lengths made of an empty one: the function's excluded case is reached,
-- and since a presumption reaches the copy of it that takes the vector, the
-- place is the premise's crash, where today it is undefined.

import Prelude
import Data.Vect

claim : (n, m : Nat) -> n = m
claim n m = claim n m

headV : Vect (S n) Int -> Int
headV (x :: _) = x

grown : (n : Nat) -> Vect n Int -> Vect (S n) Int
grown n v = rewrite claim (S n) n in v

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
  printLn (headV (grown k (replicate k 7)))
