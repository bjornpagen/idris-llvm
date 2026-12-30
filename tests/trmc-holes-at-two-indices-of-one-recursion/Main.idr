-- case: empty		0\n
-- case: three	abc\n	3\n
module Main

import Prelude

-- One recursion with two self calls modulo a context whose cells ask two
-- known indices of the call's result: Zero's field is B 0 m, One's B 1 m.
-- Each hole's destination is the type of what is written through it, the
-- call's result, and each hole states its own field's index, so the one
-- clone fills both kinds of cell.

data B : Nat -> Nat -> Type where
  None : B n 0
  Zero : Nat -> B 0 m -> B n (S m)
  One : Nat -> B 1 m -> B n (S m)

pick : Bool -> Nat
pick True = 0
pick False = 1

build : (b : Bool) -> (xs : List Nat) -> B (pick b) (length xs)
build b [] = None
build b@True (x :: xs) = Zero x (build b xs)
build b@False (x :: xs) = One x (build b xs)

size : B n m -> Nat
size None = 0
size (Zero _ r) = S (size r)
size (One _ r) = S (size r)

main : IO ()
main = do
  x <- getLine
  printLn (size (build (length x > 2) (map (cast . ord) (unpack x))))
