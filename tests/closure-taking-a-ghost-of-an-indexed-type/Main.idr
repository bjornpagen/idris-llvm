-- case: four	4\n	12\n
-- case: zero	0\n	3\n
module Main

import Prelude

-- A closure that takes a ghost of an indexed type: `(pick k).run k` is a
-- closure whose own telescope binds `(0 _ : P k k)`, whose index positions
-- are its type's as much as its input's and its result's.

data P : Nat -> Nat -> Type where
  MkP : P n n

record R where
  constructor MkR
  run : (k : Nat) -> (0 _ : P k k) -> (m : Nat) -> Nat

go : Nat -> (0 _ : P k k) -> Nat -> Nat
go k _ m = k + m

pick : Nat -> R
pick k = if k == 0 then MkR (\a, p, m => go a p m) else MkR (\a, _, m => a * m)

apply : ((0 _ : P k k) -> Nat -> Nat) -> Nat -> Nat
apply f m = f MkP m

main : IO ()
main = do
  s <- getLine
  let k = the Nat (cast s)
  printLn (apply ((pick k).run k) 3)
