module Main

import Prelude

-- One consumer form met from two places: `near` and `far` each match what
-- `find` gives the same way, at their own source lines, so the two
-- consumers are one form of `find`'s raise, and the copy built of it is
-- the same whichever function a worker reached first.
find : Nat -> List (Nat, Nat) -> Maybe Nat
find k [] = Nothing
find k ((j, v) :: rest) = if j == k then Just v else find k rest

table : List (Nat, Nat)
table = [(1, 10), (2, 20), (3, 30)]

near : Nat -> Nat
near k = case find k table of
  Just v => v + 1
  Nothing => 0

far : Nat -> Nat
far k = case find k table of
  Just v => v + 1
  Nothing => 0

main : IO ()
main = do
  line <- getLine
  let k = cast {to = Nat} (cast {to = Integer} line)
  printLn (near k)
  printLn (far (S k))
