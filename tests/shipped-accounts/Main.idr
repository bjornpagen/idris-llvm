module Main

-- graft takes apart each cell of its list and builds it again around a
-- tree, a self call's result in its tail: the tree is allocated before the
-- cell is taken apart, and the cell taken apart is spent at once on the new
-- one, whose tail is a hole the next step writes, so graft holds nothing
-- at any allocation: its frame bound is zero, and it opens no account.
-- Grown, which the run prints from Grow.idr, holds Tree and grown, which
-- holds the cell it took apart while it makes a tree of some two thousand
-- cells: a function whose bound is a list cell's bytes, past the size at
-- which it calls the runtime instead of inlining it.

import Prelude
import Grown

graft : List Tree -> List Tree
graft [] = []
graft (t :: ts) = Node t 0 Leaf :: graft ts

plant : Int -> List Tree -> List Tree
plant 0 acc = acc
plant n acc = plant (n - 1) (Node Leaf n Leaf :: acc)

weigh : List Tree -> Int -> Int
weigh [] acc = acc
weigh (Node (Node _ v _) _ _ :: ts) acc = weigh ts (acc + v)
weigh (_ :: ts) acc = weigh ts acc

main : IO ()
main = do
  printLn (weigh (graft (plant 100 [])) 0)
  printLn (weigh (grown (plant 100 [])) 0)
