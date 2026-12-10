module Main

-- A cast by a family of the program's own whose one constructor's equation
-- makes its two indices one, given a proof of it on an unproved premise:
-- Idris's case builder leaves the match on the erased proof out of the
-- cast's tree, so the cast's leaf runs in the match's region, presumed, and
-- what it gives leaves presumed; where the vector is empty, the excluded
-- case of the reader it reaches is the premise's crash, where today the
-- cast's index is read as a fact.

import Prelude
import Data.Vect

data Same : Nat -> Nat -> Type where
  MkSame : Same n n

castV : (0 p : Nat -> Type) -> (0 _ : Same n m) -> p n -> p m
castV p MkSame v = v

claim : (n, m : Nat) -> Same n m
claim n m = claim n m

headV : Vect (S n) Int -> Int
headV (x :: _) = x

grown : (n : Nat) -> Vect n Int -> Vect (S n) Int
grown n v = castV (\k => Vect k Int) (claim n (S n)) v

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
