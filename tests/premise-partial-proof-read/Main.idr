module Main

-- A vector read at a `Fin` made of a natural on a premise a `partial`
-- lemma gives, which never returns: the premise states nothing, so the
-- natural is checked below the bound before it is a `Fin` of it, and every
-- coordinate the program reads by is checked against its axis's extent.
-- An index below the length reads its element; one past it ends the run
-- with the guard's crash. So it does at a length left open, where the low bits
-- of the index alone are below it, and where an equation as bad moved a `Fin`.
-- A natural made negative the same way is in no `Fin`, whatever its low bits.

import Prelude
import Array

partial
bogus : a
bogus = bogus

partial
at : {0 n : Nat} -> Vector n Int -> Nat -> Int
at v i = v !! [< natToFinLT i {prf = bogus}]

partial
moved : {0 m, n : Nat} -> Vector n Int -> Fin m -> Int
moved v i = v !! [< replace {p = Fin} bogus i]

data Same : a -> b -> Type where It : Same x x

as : (0 _ : Same a b) -> a -> b
as It x = x

readNat : IO Nat
readNat = go 0
  where
    go : Nat -> IO Nat
    go acc = do
      c <- getChar
      if isDigit c then go (acc * 10 + cast (ord c - 48)) else pure acc

partial
main : IO ()
main = do
  k <- readNat
  let v = the (Vector 3 Int) (fromList [10, 20, 30])
  printLn (if k > 18446744073709551617 then moved v (last {n = k}) else at v k)
  printLn (map finToNat (natToFin (as bogus (cast k - 18446744073709551616)) 3))
