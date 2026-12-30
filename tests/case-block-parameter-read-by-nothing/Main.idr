-- stdin:
-- expect-stdout: 1\n14\n
module Main

-- A case block takes its function's whole environment and then its
-- scrutinee: here a list it never reads and, erased, the proof that one
-- tag is in a list of 2^64 cells (`Listed`), which nothing reads either.
-- Neither is read by anything, so the block takes neither, not even as a
-- ghost, and no call of it reads the proof, which would write out every
-- cell of the list.

import Prelude
import Data.List.Elem
import Listed

pick : List Nat -> (0 p : Elem Tagged (doubled 64)) -> Nat -> Nat
pick xs p n = case n of
  Z => 1
  S k => k + 10

main : IO ()
main = do
  printLn (pick [1, 2, 3] (inDoubled 64) 0)
  printLn (pick [] (inDoubled 64) 5)
