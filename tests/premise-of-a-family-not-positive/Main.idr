module Main

-- A premise built of a family Idris did not prove strictly positive: a
-- value of `Bad` applied to itself proves anything, and never returns.
-- The premise rests on that family's constructor, so it states nothing,
-- whatever the termination checker says of the functions around it: the
-- natural is checked below the bound before it is a `Fin` of it. An index
-- below the length reads its element; one past it ends the run with the
-- guard's crash.

import Prelude
import Array

data Bad : Type where
  MkBad : (Bad -> (i : Nat) -> LT i 3) -> Bad

selfApply : Bad -> (i : Nat) -> LT i 3
selfApply (MkBad f) = f (MkBad f)

lie : (i : Nat) -> LT i 3
lie = selfApply (MkBad selfApply)

readInt : IO Int
readInt = go 0
  where
    go : Int -> IO Int
    go acc = do
      c <- getChar
      if isDigit c then go (acc * 10 + cast (ord c - 48)) else pure acc

main : IO ()
main = do
  k <- readInt
  let i = cast {to = Nat} k
  let v = the (Vector 3 Int) (fromList [10, 20, 30])
  printLn (v !! [< natToFinLT i {prf = lie i}])
