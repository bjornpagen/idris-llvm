-- case: long	abcde\n	[[5], [5, 6]] [[5], [6]]\n
-- case: short	ab\n	[[2], [2, 3]] [[2], [3]]\n
module Main

-- A list a call may give back, a field of a record the caller keeps. `map
-- joined cs` passes each record on while `cs` lives on, so `joined` and
-- the `(++)` it calls borrow it, and the case of `(++)` that gives back
-- its second argument takes a reference of its own there, a copy of the
-- list it borrowed. That copy is of the list as it was lent, used any
-- number of times, before the cast that made it the case's one use: a
-- copy of a value used once would be a second owner of it, which
-- idris-llvm refused as an internal error. The program links the checked
-- runtime, which ends a run at a count operation on a cell that died or
-- where a cell is still live as main returns, so a run that prints its
-- line is the check.
--
-- harness/Gen.idr's `deleted`, which appends the two sides of a cut it
-- borrows, met it first.

import Prelude
import Data.String

record Cut where
  constructor MkCut
  before : List Nat
  after : List Nat

joined : Cut -> List Nat
joined c = before c ++ after c

main : IO ()
main = do
  input <- getLine
  let n = length input
  let cs = [MkCut [] [n], MkCut [n] [n + 1]]
  putStrLn (show (map joined cs) ++ " " ++ show (map after cs))
