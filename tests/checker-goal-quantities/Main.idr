-- expect: escape hatch, line 9 of Goal.idr, which is checked first
-- message: unsolved hole ?there
module Main

-- A goal takes what its variables were bound at, also where a later definition
-- names it: its name counts like any function's, and changes nothing in it.
import Goal
%default total

f : (1 x : Nat) -> Nat
f x = ?here

same : (x : Nat) -> f x = Main.here x
same x = Refl

failing "z is not accessible in this context"
  before : (0 z : Nat) -> Nat
  before z = Main.here z

once : (1 y : Nat) -> Nat
once y = Main.here y

failing "There are 2 uses of linear name y"
  beside : (1 y : Nat) -> Two
  beside y = Both y (Main.here y)

failing "There are 2 uses of linear name y"
  twice : (1 y : Nat) -> Two
  twice y = Both (Main.here y) (Main.here y)

failing "There are 2 uses of linear name y"
  imported : (1 y : Nat) -> Two
  imported y = Both y (Goal.there y)

failing "z is not accessible in this context"
  after : (0 z : Nat) -> Nat
  after z = Main.here z

-- `_` under a binder is no goal, so it is bound and each caller chooses it.
data At : Nat -> Type where
  MkAt : At n

bound : (w : At n) -> (f : Nat -> At _) -> f 3 = w -> Nat
bound _ _ _ = 0

both : bound (MkAt {n = 7}) (\_ => MkAt) Refl = bound (MkAt {n = 8}) (\_ => MkAt) Refl
both = Refl

main : IO ()
main = pure ()
