module Main

-- A linear array written at a `Fin` made of a natural on a premise a
-- `covering` lemma gives, in a function over an array of any length: the
-- lemma never returns, so the premise states nothing, and the bound the
-- `Fin` is made at is open there, so the write is checked against the
-- array's extent where it is made. An index below the extent writes its
-- element; one past it ends the run with the guard's crash, where today it
-- writes outside the array.

import Prelude
import Array
import Linear.Notation

covering
claim : (i, n : Nat) -> LT i n
claim i n = claim i n

writeAt : {0 n : Nat} -> Nat -> (1 _ : LArray [<n] Int) -> LArray [<n] Int
writeAt i a = LArray.write a [< natToFinLT i {prf = claim i n}] 199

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
  printLn k
  let MkBang v = withArray [<3] (the Int 7) (\a => LArray.freeze (writeAt (cast k) a))
  printLn (v !! [<0] + v !! [<1] + v !! [<2])
