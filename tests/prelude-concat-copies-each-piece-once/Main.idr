-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Main

import Prelude
import Data.List

-- What `concat` of lists copies: a list's `++` copies its left operand and
-- shares its right one, so the elements to the left of each `++` are the
-- work. `Copied` counts them: its `<+>` adds the left operand's size to
-- the count, which is the cost of the association `foldMap` chooses, not a
-- law of a monoid (no lawful monoid's value can tell two associations
-- apart). Over n one-element pieces a right fold copies n, a left fold
-- n(n-1)/2.
record Copied where
  constructor MkCopied
  size : Nat
  copied : Nat

Semigroup Copied where
  MkCopied a w <+> MkCopied b v = MkCopied (a + b) (w + v + a)

Monoid Copied where
  neutral = MkCopied 0 0

-- The copies `concatMap` makes over n pieces of one element each.
copiedOver : Nat -> Nat
copiedOver n = (concatMap (\_ => MkCopied 1 0) (replicate n ())).copied

line : Nat -> String
line n = show n ++ " pieces: " ++ show (copiedOver n) ++ " copied"

main : IO ()
main = do
  -- The same list either way, in the same order.
  printLn (concat [[1, 2], [3], [], [4, 5, 6]] == the (List Integer) [1, 2, 3, 4, 5, 6])
  putStrLn (concatMap show [1, 2, 3] ++ concat ["a", "b"])
  -- Twice the pieces, twice the copies: linear.
  putStrLn (line 1000)
  putStrLn (line 2000)
