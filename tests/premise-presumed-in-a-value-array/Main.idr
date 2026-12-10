module Main

-- A `Fin` of three made of the input on a premise a lemma Idris cannot
-- prove terminating gives, written into both slots of an array and read
-- back at the slot the input's next character picks: the array's type
-- cannot say its element is presumed, so an element read out of an array
-- of that type is presumed as the one written was, and the vector it
-- indexes is walked until the vector runs out, where the case Idris's
-- coverage excluded by the bound is the premise's crash; an element read
-- as a fact would walk past the vector.

import Prelude
import Data.Fin
import Data.Vect
import Array

partial
bogus : (i, n : Nat) -> LT i n
bogus i n = bogus i n

toFin : (i : Nat) -> {0 n : Nat} -> Fin n
toFin i = natToFinLT i {prf = bogus i n}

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
  c <- getChar
  let i = toFin {n = 3} k
  let at = the (Index [<2]) (if c == 'b' then [<1] else [<0])
  let slots = update (update (fill [<2] (the (Fin 3) FZ)) [<0] i) [<1] i
  printLn (index (slots !! at) (the (Vect 3 Int) [10, 20, 30]))
