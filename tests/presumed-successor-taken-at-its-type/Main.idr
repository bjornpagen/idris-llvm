-- case: one	1\n	2\n
-- case: two	2\n	3\n
-- case: zero	0\n	1\n
module Main

-- A bounded number rewritten by an unproved equation of bounds is
-- presumed, so its successor, a value built of it, is derived from the
-- presumption and marked. The successor cast to its type (a cast of the
-- mark) is a presumption of the mark at the indices it reads off the mark,
-- so the successor's own index is read by the mark alone. Each successor's
-- value prints.
--
-- The self host found it: the test runner's Gen.pickFrom builds `FS i` of
-- a presumed bound.

import Prelude
import Data.Fin

claim : (n, m : Nat) -> n = m
claim n m = claim n m

bump : {n, m : Nat} -> Fin m -> Fin (S n)
bump i = FS (rewrite claim n m in i)

readNat : IO Nat
readNat = go 0
  where
    go : Nat -> IO Nat
    go acc = do
      c <- getChar
      if isDigit c then go (acc * 10 + cast (ord c - 48)) else pure acc

count : Fin b -> Nat
count FZ = 0
count (FS j) = S (count j)

main : IO ()
main = do
  k <- readNat
  printLn (count (bump {n = 3} (last {n = k})))
