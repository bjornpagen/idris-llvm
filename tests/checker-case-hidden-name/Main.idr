-- expect-stdout: [5, 7, 12, 8, 9, 2, 4]\n
module Main

-- A name means its innermost binding, on both sides of a case: a local
-- definition hides a parameter from the scrutinee, and a pattern's variable
-- hides a parameter and a local definition from its clause.
import Data.Vect

record R where
  constructor MkR
  fld, oth : Nat

split, typed : Nat -> Nat
split x = case x of { 0 => 0; S k => S k }
  where x : Nat
        x = 5
typed x = case x of { True => 7; False => 0 }
  where x : Bool
        x = True

failing "There are 0 uses of linear name x"
  unused : (1 x : Nat) -> Nat
  unused x = case x of { 0 => 0; S k => S k }
    where x : Nat
          x = 5

field : Nat -> R -> Nat
field x r = case r of MkR {fld = x, oth = y} => x * 10 + y

inner : R -> Nat
inner r = case r of MkR g y => g + y
  where g : Nat
        g = 1000

-- A delayed parameter is split where it stands, and `xs`'s type follows.
-- Where no pattern names the scrutinee's type, it stays delayed.
delayed : (n : Lazy Nat) -> Vect n Nat -> Nat
delayed n xs = case n of { 0 => 0; S k => head xs }

opened : Lazy Nat -> Nat
opened x = case x of { Delay v => v }

called : (Nat -> Lazy Nat) -> Nat
called f = case f 2 of { _ => 4 }

main : IO ()
main = printLn $ the (List Nat) [split 0, typed 0, field 9 (MkR 1 2), inner (MkR 3 5), delayed (Delay 1) [9], opened 2, called (\n => delay n)]
