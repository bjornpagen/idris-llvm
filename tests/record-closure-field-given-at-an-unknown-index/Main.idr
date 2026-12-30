-- case: empty		1\n
-- case: three	abc\n	3\n
module Main

-- A record whose one field is a function returning a `Grammar c`, so the
-- family that field's closures take is indexed by the record's own `c`,
-- and a known `c` leaves fewer of them possible: a `Rule True` and a
-- `Rule False` lay out apart from a `Rule c` at an unknown `c`. The
-- program gives each `Rule` it builds where one at an unknown index is
-- taken (`runRule`, `orNone`), which re-packs it there.

import Prelude

data Result : Bool -> Type where
  Done : Nat -> Result c
  Took : Nat -> Result True

Grammar : Bool -> Type
Grammar c = Nat -> Result c

record Rule (c : Bool) where
  constructor MkRule
  runRule : Nat -> Grammar c

value : Result c -> Nat
value (Done k) = k
value (Took k) = k

alt : {0 c1, c2 : Bool} -> Grammar c1 -> Grammar c2 -> Nat -> Result (c1 && c2)
alt p q n = case p n of
  Done Z => case q n of
    Done k => Done k
    Took k => Done k
  Done k => Done k
  Took k => Done k

orNone : Rule True -> Rule False
orNone x = MkRule (\k => alt (runRule x k) (\n => Done (n + k)))

main : IO ()
main = do
  s <- getLine
  let r = orNone (MkRule (\k, n => if n == 0 then Done 0 else Took n))
  printLn (value (runRule r 1 (length s)))
