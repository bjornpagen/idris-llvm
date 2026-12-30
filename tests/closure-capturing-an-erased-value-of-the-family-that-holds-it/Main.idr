-- stdin: 4
-- expect-stdout: 15\n
module Main

import Prelude

-- A family holding closures (Box), and a closure of that same function type
-- that captures an erased value of the family (b, through t's type): the
-- two name each other, so one group declares both, and the closure's
-- binder is sorted by a member of its own group, which a match on the
-- closures binds at the group's ghost type.
data Box : Type where
  MkBox : (Nat -> Nat) -> Box

data Tagged : Box -> Type where
  T : (b : Box) -> Nat -> Tagged b

tagOf : Tagged b -> Nat
tagOf (T _ k) = k

adder : {0 b : Box} -> Tagged b -> Nat -> Nat
adder t = \n => n + tagOf t

run : Box -> Nat -> Nat
run (MkBox f) n = f n

main : IO ()
main = do
  c <- getChar
  let n = cast {to = Nat} (ord c - ord '0')
  let inner = MkBox (\k => k * 2)
  let outer = MkBox (adder (T inner 3))
  printLn (run outer n + run inner n)
