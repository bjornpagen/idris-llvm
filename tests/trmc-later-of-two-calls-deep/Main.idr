-- case: 0	0	(0, (0, 0))\n
-- case: 1000000	1000000	(1000000, (500000500000, 1000000))\n
-- case: 3	3	(3, (6, 3))\n
module Main

import Prelude

-- Two self calls into one cell, a million levels down the second: each
-- level builds a node whose left is a leaf grown by the first call and
-- whose right is the rest, grown by the second. The second is the node's
-- last act, so it alone fills a hole: the node is built first, holding the
-- first call's leaf, and the levels are a loop that grows no stack. The
-- node takes both values once, which only rows derived for the program
-- let it build before the call, not the frontend's, by which a call may
-- do anything.

data Tree = Leaf | Node Tree Int Tree

grow : Int -> Tree
grow n = if n <= 0 then Leaf else Node (grow 0) n (grow (n - 1))

leafAt : Tree -> Int
leafAt Leaf = 1
leafAt (Node _ _ _) = 0

-- Down the right spine: the nodes, their sum, and how many left leaves.
walk : Int -> Int -> Int -> Tree -> (Int, Int, Int)
walk c s l Leaf = (c, s, l)
walk c s l (Node left x right) = walk (c + 1) (s + x) (l + leafAt left) right

readInt : IO Int
readInt = go 0
  where
    go : Int -> IO Int
    go acc = do
      c <- getChar
      if isDigit c then go (acc * 10 + cast (ord c - 48)) else pure acc

main : IO ()
main = do
  n <- readInt
  printLn (walk 0 0 0 (grow n))
