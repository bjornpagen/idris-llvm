-- expect-stdout: 0\n
module Main

import Prelude

%default total

ConstNat : Type -> Type
ConstNat _ = Nat

unifyGlued : {0 f : Nat -> Type} -> ((n : Nat) -> f n = ConstNat (f n)) -> Nat
unifyGlued _ = 0

goodNonCycle : Nat
goodNonCycle = unifyGlued (\_ => Refl)

main : IO ()
main = printLn goodNonCycle
