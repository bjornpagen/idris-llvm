-- expect-stdout: 4\n
module Main

import Prelude
import Data.Vect

-- growth-whichever-main's program with `main` in the module that defines
-- `h`: a function whose type argument would grow at each round if `f`'s
-- body stayed folded in its keys. Idris proves `f` ends, so every key
-- unfolds it whichever module holds `main`: the program compiles, as the
-- two-module one does, and prints the same.

export
f : Nat -> Nat
f _ = Z

export
mk : (0 n : Nat) -> Vect (f n) Int
mk n = []

public export
k : Type -> Nat
k (Vect n _) = n
k _ = 0

export
h : (a : Type) -> a -> Nat -> Int
h a x Z = 0
h a x (S fuel) = 1 + h (Vect (f (k a)) Int) (mk (k a)) fuel

main : IO ()
main = printLn (h Int 3 4)
