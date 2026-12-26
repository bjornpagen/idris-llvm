-- expect: escape hatch, line 11
-- message: ?here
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

main : IO ()
main = pure ()
