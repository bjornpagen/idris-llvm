module Main

-- A suspension held by a field of a family of two members, which names
-- the other member: a Tree's children are a suspended Forest, and a Forest
-- holds Trees. Defunctionalization declares the family again, each lazy
-- field holding a memo family of the labels that reach it, and the memo
-- family's forced value is a Forest, so the memo family, Tree and Forest
-- are one group. A field there is read as a value holds it: the forced
-- value a Forest, Tree's children a member of the group, never a member
-- of the old group named by its old position. The depth is read at run
-- time, so nothing is computed before it runs.

import Prelude

mutual
  data Tree : Type where
    Node : Int -> Lazy Forest -> Tree

  data Forest : Type where
    Done : Forest
    More : Tree -> Forest -> Forest

-- A tree k deep: each node's children, suspended, are two trees one level
-- shallower, of v + 1 and of v * 2.
grow : Nat -> Int -> Tree
grow Z v = Node v Done
grow (S k) v = Node v (More (grow k (v + 1)) (More (grow k (v * 2)) Done))

mutual
  sumTree : Tree -> Int
  sumTree (Node v kids) = v + sumForest kids

  sumForest : Forest -> Int
  sumForest Done = 0
  sumForest (More t f) = sumTree t + sumForest f

main : IO ()
main = do
  line <- getLine
  let depth = the Nat (cast (the Int (cast line)))
  printLn (sumTree (grow depth 1))
