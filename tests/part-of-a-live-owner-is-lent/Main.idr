-- case: 0	0	[(0, 0), (1, 1)]\n[(0, 1), (1, 2)]\n
-- case: 3	3	[(3, 3), (4, 4)]\n[(3, 4), (4, 5)]\n
module Main

import Prelude

-- A walk of a part of a value read again after the walk is lent that
-- part. Each box holds a tree, and `summaries` and `deepests` walk a box's
-- tree down its left spine and then read the box's label, so the tree is
-- the box's for the whole walk: `leftmost` reads it as a view, tests no
-- count and frees nothing as it goes, where it was given the tree to keep
-- and took each cell apart behind a test that always found it shared.

data Tree = Leaf | Node Tree Int Tree

record Box where
  constructor MkBox
  label : Int
  tree : Tree

spine : Int -> Tree -> Tree
spine n acc = if n <= 0 then acc else spine (n - 1) (Node acc n Leaf)

leftmost : Int -> Tree -> Int
leftmost k Leaf = k
leftmost k (Node l x _) = leftmost x l

summaries : List Box -> List (Int, Int)
summaries [] = []
summaries (b :: bs) = (leftmost 0 (tree b), label b) :: summaries bs

deepests : List Box -> List (Int, Int)
deepests [] = []
deepests (b :: bs) = (leftmost (label b) (tree b), label b + 1) :: deepests bs

boxes : Int -> List Box
boxes n = [MkBox n (spine n Leaf), MkBox (n + 1) (spine (n + 1) Leaf)]

main : IO ()
main = do
  c <- getChar
  let n = cast (ord c - ord '0')
  printLn (summaries (boxes n))
  printLn (deepests (boxes n))
