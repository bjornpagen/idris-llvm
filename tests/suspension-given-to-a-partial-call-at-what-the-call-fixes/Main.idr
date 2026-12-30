-- case: empty		1\n
-- case: three	abc\n	3\n
module Main

-- A suspension given to a call that is partial where it stands: `alt`
-- applied to two of its three arguments inside a closure, so the
-- suspension is bound before the closure, at the type `alt` takes it at
-- this call, which fixes `c2` to `False`, and the closure passes it on.
-- `alt`'s own type leaves that index to each call, so the call gives the
-- suspension reindexed to that view of it, as it gives a closure, and
-- forcing it yields the value the `Delay` holds.

import Prelude

data Result : Bool -> Type where
  Done : Nat -> Result c
  Took : Nat -> Result True

Grammar : Bool -> Type
Grammar c = Nat -> Result c

record Rule where
  constructor MkRule
  runRule : Nat -> Grammar False

value : Result c -> Nat
value (Done k) = k
value (Took k) = k

alt : {0 c1, c2 : Bool} -> Grammar c1 -> Lazy (Grammar c2) -> Nat -> Result (c1 && c2)
alt p q n = case p n of
  Done Z => case q n of
    Done k => Done k
    Took k => Done k
  Done k => Done k
  Took k => Done k

orNone : Grammar True -> Rule
orNone p = MkRule (\k => alt p (Delay (\n => Done (n + k))))

main : IO ()
main = do
  s <- getLine
  let r = orNone (\n => if n == 0 then Done 0 else Took n)
  printLn (value (runRule r 1 (length s)))
