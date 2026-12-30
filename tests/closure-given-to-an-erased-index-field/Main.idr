-- case: digit	0	49\n
-- case: upper	A	66\n
module Main

-- A closure whose type fixes an index (`V []`), given to a constructor of a
-- polymorphic family (`Right`), whose field is keyed with its indices
-- erased: the field knows less of the closure's index positions than the
-- closure's own type, and the closure reaches it reindexed, the same value
-- at the field's type. The index is a ghost, so nothing a run reads is
-- lost: applying the closure taken back out of the field gives what the
-- closure gives.

import Prelude

data V : List Nat -> Type where
  MkV : Nat -> V vs

f : V [] -> V []
f (MkV n) = MkV (S n)

g : (V [] -> V []) -> Either String (V [] -> V [])
g h = Right h

main : IO ()
main = do
  c <- getChar
  case g f of
    Right h => case h (MkV (cast (ord c))) of MkV n => printLn n
    Left s => putStrLn s
