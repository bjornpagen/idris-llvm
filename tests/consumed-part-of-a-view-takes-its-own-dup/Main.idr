-- case: 0	0	([3], 0)\n([1], 0)\n
-- case: 2	2	([2, 3, 4], 2)\n([2, 4, 5], 2)\n
-- case: 3	3	([2, 3, 4, 6], 3)\n([2, 4, 6, 7], 3)\n
module Main

import Prelude

-- A walk that rebuilds a path of a tree its caller still holds copies each
-- subtree it keeps, never the tree. `insert` makes a new tree beside the
-- box's, sharing every subtree it does not walk into: each one it keeps is
-- a part of its view of the box's tree, copied where it is kept, so every
-- call of it is given the tree as a view. Where a consumed part made the
-- whole parameter counted, `grown` passed a counted copy of the box's tree,
-- which the box still held, and `insert` took each cell on its path apart
-- behind a test that always found it shared.

data Tree = Leaf | Node Tree Int Tree

record Box where
  constructor MkBox
  label : Int
  tree : Tree

ladder : Int -> Tree -> Tree
ladder n acc = if n <= 0 then acc else ladder (n - 1) (Node Leaf (2 * n) acc)

insert : Int -> Tree -> Tree
insert k Leaf = Node Leaf k Leaf
insert k (Node l x r) = if k < x then Node (insert k l) x r else Node l x (insert k r)

keys : Tree -> List Int -> List Int
keys Leaf acc = acc
keys (Node l x r) acc = keys l (x :: keys r acc)

grown : Int -> Box -> (List Int, Int)
grown k b = (keys (insert k (tree b)) [], label b)

main : IO ()
main = do
  c <- getChar
  let n = cast (ord c - ord '0')
  let b = MkBox n (ladder n Leaf)
  printLn (grown 3 b)
  printLn (grown (2 * n + 1) b)
