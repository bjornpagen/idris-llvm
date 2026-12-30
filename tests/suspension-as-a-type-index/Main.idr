-- case: empty-line	\n	4\n
-- case: three-letters	abc\n	7\n
module Main

-- A suspension as a type's index: `Held x` is indexed by the suspended
-- natural `x` itself, so a value of it made where `x` is a run-time
-- argument (`hold`) names the suspension's own term as a ghost of its
-- type, which the family's index is of, and the program compiles and runs
-- as written, forcing the suspension where `hold` reads it.

import Prelude

data Held : Lazy Nat -> Type where
  MkHeld : Nat -> Held x

hold : (x : Lazy Nat) -> Held x
hold x = MkHeld (S x)

unhold : Held x -> Nat
unhold (MkHeld n) = n

main : IO ()
main = do
  line <- getLine
  printLn (unhold (hold (length line)) + unhold (hold 2))
