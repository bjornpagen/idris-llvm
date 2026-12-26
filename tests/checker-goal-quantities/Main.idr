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

-- What `_` stands for under a binder is found once the type's open names are
-- being bound. A name is bound then, and each caller chooses it. A goal is not.
data At : Nat -> Type where
  MkAt : At n

Any : {n : Nat} -> Type
Any {n} = At n

name : (w : At n) -> (f : Nat -> At _) -> f 3 = w -> Nat
name _ _ _ = 0

named : Nat
named = name (MkAt {n = 7}) (\_ => MkAt) Refl + name (MkAt {n = 8}) (\_ => MkAt) Refl

failing "?right"
  right : (w : At ?right_) -> (f : Nat -> At _) -> f 3 = w -> Nat
  chosen : right (MkAt {n = 7}) (\_ => MkAt) Refl = 0

failing "?left"
  left : (w : At ?left_) -> (f : Nat -> At _) -> w = f 3 -> Nat
  chosen : left (MkAt {n = 7}) (\_ => MkAt) Refl = 0

failing "?omitted"
  omitted : (w : At ?omitted_) -> (f : Nat -> Any) -> f 3 = w -> Nat
  chosen : omitted (MkAt {n = 7}) (\_ => MkAt) Refl = 0

failing "?local"
  chosen : Nat
  chosen = inner (MkAt {n = 7}) (\_ => MkAt) Refl where
    inner : (w : At ?local_) -> (f : Nat -> At _) -> f 3 = w -> Nat
    inner _ _ _ = 0

main : IO ()
main = pure ()
