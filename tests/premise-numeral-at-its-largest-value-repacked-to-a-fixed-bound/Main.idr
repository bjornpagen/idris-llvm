module Main

-- A box of a Fin made at its largest value, then retyped by an unproved
-- equation of bounds to a box whose bound the program fixes: the box at
-- that bound holds its Fin in a word of the bound's width, so the re-pack
-- into it tests the number on the premise's grounds, where the number at
-- the bound's largest value is within it and reads back whole, and one past
-- it is the premise's crash. Past a word a bound is all in the type: a list
-- is tested number by number. An Integer is a Nat only from zero, and an array
-- of them is never one of Nats: it can be written later through its old type.

import Prelude
import Data.Fin
import Array

data Box : Nat -> Type where
  MkBox : Fin n -> Box n

claim : (n, m : t) -> n = m
claim n m = claim n m

forged : {k : Nat} -> Box (S k) -> Box 3
forged b = rewrite claim 3 (S k) in b

wide : {k : Nat} -> List (Fin (S k)) -> List (Fin 100000000000000000000)
wide xs = replace {p = \n => List (Fin n)} (claim (S k) 100000000000000000000) xs

made : Nat -> Fin 100000000000000000000
made k = natToFinLT k {prf = replace {p = id} (claim Unit (LT k 100000000000000000000)) ()}

Number : Type
Number = Integer

signed : Number -> Maybe Nat
signed i = replace {p = Maybe} (claim Integer Nat) (Just (replace {p = id} (claim Number Integer) i))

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
  if k > 100000000000000000000 then printLn (finToNat (made k)) else if k > 3
    then printLn (map finToInteger (wide [0, last {n = k}]))
    else case forged (MkBox (last {n = k})) of MkBox i => printLn (finToNat i)
  when (k == 2 || k == 4) $ printLn (signed (3 - cast k))
  when (k == 2) $ printLn ((the (Vector 1 Nat) (replace {p = Vector 1} (claim Integer Nat) (fromList [5]))) !! [<0])
