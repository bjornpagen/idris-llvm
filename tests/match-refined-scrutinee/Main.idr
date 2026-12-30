-- expect-stdout: 1\n12\n1000\n104\n7\n1000\n7\n7\n99\n3\n99\n10\n5\n
module Main

import Prelude

-- Idris's case tree matches a value again inside a case that already
-- refined it: `subject` splits on its spot, then on the reading whose type
-- the spot fixes, and in what is left matches the spot once more on every
-- constructor; `lower` splits on its operation, then on the index two
-- clauses name, and matches the operation again in what is left. Each
-- inner match is on a value known to be fewer constructors than its type
-- has, so a case for one the outer match excluded, or a default it leaves
-- none, can never run. Each answer is the clause Idris's order picks.

data Kind = Writer | Projector | Applier

data Spot = OfParam Nat | OfField Nat | OfHeld

data SpotRead : Spot -> Type where
  ParamRead : (n : Nat) -> SpotRead (OfParam n)
  FieldRead : (n : Nat) -> SpotRead (OfField n)
  HeldRead : SpotRead OfHeld

subject : Kind -> (s : Spot) -> SpotRead s -> Nat
subject Writer (OfParam i) (ParamRead _) = i
subject Projector (OfParam i) (ParamRead _) = i + 10
subject _ (OfField j) (FieldRead _) = j + 100
subject Applier s _ = 1000
subject _ OfHeld HeldRead = 7

data Op = Nat0 | Clamp | Test Nat | Ints Nat | Build | View | Pure Nat | Act Nat | Access Nat Nat | Prim Nat

lower : (k : Nat) -> Op -> Nat
lower _ Nat0 = 0
lower _ Clamp = 1
lower _ (Test n) = 2 + n
lower k (Ints n) = k + n
lower _ Build = 4
lower _ View = 5
lower Z (Pure n) = 6 + n
lower _ (Act n) = 7 + n
lower (S j) (Access a b) = j + a + b
lower _ (Prim n) = 9 + n
lower _ _ = 99

main : IO ()
main = do
  printLn (subject Writer (OfParam 1) (ParamRead 1))
  printLn (subject Projector (OfParam 2) (ParamRead 2))
  printLn (subject Applier (OfParam 3) (ParamRead 3))
  printLn (subject Writer (OfField 4) (FieldRead 4))
  printLn (subject Projector OfHeld HeldRead)
  printLn (subject Applier OfHeld HeldRead)
  printLn (lower 3 (Ints 4))
  printLn (lower 0 (Pure 1))
  printLn (lower 2 (Pure 1))
  printLn (lower 2 (Access 1 1))
  printLn (lower 0 (Access 1 1))
  printLn (lower 0 (Prim 1))
  printLn (lower 5 View)
