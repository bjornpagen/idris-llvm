module M

import Prelude
import Data.Vect

-- A function whose type argument would grow at each round if `f`'s body
-- stayed folded in its keys: `f` is exported without its body, but Idris
-- proves it ends, so every key unfolds it, whichever module holds `main`.
-- Its argument then reaches `Vect 0 Int` after one round and stays there,
-- so `h` has two instances however many rounds run.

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
