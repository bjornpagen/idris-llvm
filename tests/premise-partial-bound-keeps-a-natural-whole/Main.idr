-- case: 0	0\n	2\n
-- case: 4	4\n	6\n
-- case: past-a-word	18446744073709551621\n	18446744073709551623\n
module Main

-- A natural below an array's extent by a premise a `partial` lemma gives:
-- the lemma leaves cases out, so the premise states nothing, and nothing
-- bounds the natural. The loop steps it past every word the premise's
-- relation would have kept it in, and each step is still its successor.
-- A definition that calls a lemma that leaves cases out covers no more,
-- so the loop and main say they are partial.

import Prelude
import Array
import Linear.Notation

partial
claim : (i, n : Nat) -> LT i n
claim Z (S _) = LTESucc LTEZero

-- j stepped up k times, each step below n by claim's word alone.
partial
up : {0 n : Nat} -> (k, j : Nat) -> (0 fits : LT j n) -> (1 _ : LArray [<n] Int) -> Res Nat (const (LArray [<n] Int))
up Z j fits arr = j # arr
up (S k) j fits arr = up k (S j) (claim (S j) n) arr

-- What was reached, and the array, which is spent.
finish : Nat -> (1 _ : LArray [<n] Int) -> !* Nat
finish j arr = let MkBang _ = LArray.freeze arr in MkBang j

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
  let MkBang j = withArray [<3] (the Int 7) (\arr => let j # arr = up 2 k (claim k 3) arr in finish j arr)
  printLn j
