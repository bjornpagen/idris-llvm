-- case: empty-line	\n	1\n
-- case: three-letters	abc\n	10\n
module Main

-- A closure as a type's index: `Tagged f` is indexed by the function `f`
-- itself, so a value of it made where `f` is a run-time argument (`tag`)
-- names the closure's own term as a ghost of the function's type, which
-- the family's index is of whatever closure is given, and the program
-- compiles and runs as written. `tag` is given two closures, so it stays
-- a function whose calls pass each closure and its ghost.

import Prelude

data Tagged : (Nat -> Nat) -> Type where
  MkTagged : Nat -> Tagged f

tag : (f : Nat -> Nat) -> Nat -> Tagged f
tag f n = MkTagged (f n)

untag : Tagged f -> Nat
untag (MkTagged n) = n

main : IO ()
main = do
  line <- getLine
  let n = length line
  printLn (untag (tag S n) + untag (tag (\x => x * 2) n))
