-- case: empty		0\n
-- case: three	abc\n	6\n
module Main

-- A record whose field's type is indexed by a data value, built where that
-- value is a constructor applied to an erased argument: `fill` builds a
-- `Box (Node n)` whose `holds` is a `Full`, a `Holds (Node n)`. The
-- field's type the record's declaration gives there and the type the value
-- is written at are one type, a `Node` over an argument nothing fixes.

import Prelude

data Shape = Leaf | Node Nat

data Holds : Shape -> Type where
  Empty : Holds Leaf
  Full : Nat -> Holds (Node n)

record Box (s : Shape) where
  constructor MkBox
  tag : Nat
  holds : Holds s

fill : {0 n : Nat} -> Nat -> Box (Node n)
fill k = MkBox k (Full k)

count : Box s -> Nat
count b = case b.holds of
  Empty => b.tag
  Full k => k + b.tag

main : IO ()
main = do
  s <- getLine
  printLn (count (fill {n = 0} (length s)))
