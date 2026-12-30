-- expect: elaboration, line 16
-- message: Cycle detected in solution of metavariable
module Main

import Prelude

%default total

Wrap : Type -> Type
Wrap a = List a

unifyGlued : {0 f : Nat -> Type} -> ((n : Nat) -> f n = Wrap (f n)) -> Nat
unifyGlued _ = 0

badCycle : Nat
badCycle = unifyGlued (\_ => Refl)

main : IO ()
main = printLn badCycle
