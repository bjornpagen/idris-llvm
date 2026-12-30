-- case: 0	a	4\n
-- case: 1	b	1\n
module Main

-- Subset's predicate chooses nothing at run time, yet a computation may
-- read it: a type-level type case binds it and applies it, and the result
-- is the type of a runtime argument (`Fin 5`). So a reader that keeps the
-- predicate unread keeps it as written, never drops it: the argument's
-- type is still computed, its literals still its values.

import Prelude
import Data.DPair
import Data.Fin

Fin3 : Nat -> Type
Fin3 n = Fin (n + 3)

Pred : Type -> Nat -> Type
Pred (Subset Nat p) n = p n
Pred _ _ = ()

f : Pred (Subset Nat Fin3) 2 -> Nat
f x = finToNat x

main : IO ()
main = do
  c <- getChar
  printLn (f (if c == 'a' then 4 else 1))
