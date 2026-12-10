module Main

-- A linear array of three rewritten to one of a length the input fixes,
-- by an equation of the two lengths a lemma Idris cannot prove
-- terminating gives, and read at the last position that length gives: the
-- read gives the array back (idr.array.read), and it checks its coordinate
-- against the extent the array really carries, so a length past three
-- ends the run with the premise's crash at the read, where a read that
-- took its coordinate as a fact would read past the array.

import Prelude
import Array
import Linear.Notation

claim : (n, m : Nat) -> n = m
claim n m = claim n m

readNat : IO Nat
readNat = go 0
  where
    go : Nat -> IO Nat
    go acc = do
      c <- getChar
      if isDigit c then go (acc * 10 + cast (ord c - 48)) else pure acc

lastOf : (j : Nat) -> (1 _ : LArray [<3] Int) -> !* Int
lastOf j cells =
  let x # cells = LArray.read (the (LArray [<S j] Int) (rewrite claim (S j) 3 in cells)) [<last]
      MkBang _ = LArray.freeze cells
  in MkBang x

main : IO ()
main = do
  k <- readNat
  case k of
    Z => putStrLn "empty"
    S j => do
      let MkBang x = withArray [<3] (the Int 7) (lastOf j)
      printLn x
