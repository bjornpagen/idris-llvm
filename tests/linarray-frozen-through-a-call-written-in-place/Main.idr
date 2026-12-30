-- case: 0	0\n	0\n
-- case: 1	1\n	101\n
-- case: 5	5\n	125\n
module Main

-- A linear array filled by a recursion that is no tail call, which
-- freezes it once filled: the frozen array reaches the caller as a call's
-- result, never as a constructor the caller's own code built, since a
-- cycle of calls is one the inliner never takes. The recursion gives back
-- the claim its body proves of what it returns: the frozen array, which the
-- linear one held alone. So the caller's update of it is written in place
-- and no buffer is copied anywhere in the program.

import Prelude
import Data.So
import Linear.Notation
import Array

-- The array from position i on, each element twice its position, frozen,
-- with how many elements were written.
fillCount : {n : Nat} -> (1 _ : LArray [<n] Int) -> Nat -> Res Nat (const (!* (Array [<n] Int)))
fillCount a i = case choose (i < n) of
  Left inside =>
    let k # frozen = fillCount (LArray.write a [<natToFinLt i @{inside}] (cast i * 2)) (S i)
    in S k # frozen
  Right _ => Z # LArray.freeze a

readInt : IO Int
readInt = go 0
  where
    go : Int -> IO Int
    go acc = do
      c <- getChar
      if isDigit c then go (acc * 10 + cast (ord c - 48)) else pure acc

-- The count written, and the sum of the array with its first element
-- updated to 100.
compute : Nat -> Int
compute n = unrestricted $ withArray [<n] (the Int 0) $ \a =>
  let k # frozen = fillCount a 0
      MkBang arr = frozen
  in MkBang (case checkIndex n 0 of
               Just i => cast k + sum (update arr [<i] 100)
               Nothing => cast k)

main : IO ()
main = do
  n <- readInt
  printLn (compute (cast n))
