-- stdin:
-- expect-stdout: 11\n5\n
module Main

-- A record holds, erased, a box whose one constructor holds a natural,
-- and no type of the record's or the box's reads either. Another
-- definition takes the record apart and gives the box to one that takes
-- it apart in turn, by its one constructor, and reads its natural as an
-- index, the index of a mark's type. A field a match anywhere reads is
-- read: the record holds the box and the box its natural, though nothing
-- the record or the box is built from reads them, and the match on the
-- box reads it as the field it takes apart is read. A type function
-- computes a mark's type from a box the same way, from the box written
-- at the call, which the call's type reads whole.

import Prelude

data Box : Type where
  MkBox : (0 n : Nat) -> Box

-- A mark of a natural, whose family keeps it as an index.
data Mark : Nat -> Type where
  MkMark : Mark n

markOf : (0 n : Nat) -> Mark n -> Nat
markOf _ MkMark = 7

record Holder where
  constructor MkHolder
  0 box : Box
  count : Nat

opened : (0 b : Box) -> Nat -> Nat
opened (MkBox n) c = markOf n MkMark + c

use : Holder -> Nat
use (MkHolder b c) = opened b c

-- The mark of the natural a box holds, as a type function computes it.
0 Marked : Box -> Type
Marked (MkBox n) = Mark n

-- Reads its box only through the type of its mark.
marked : (0 b : Box) -> Marked b -> Nat
marked _ _ = 5

main : IO ()
main = do
  printLn (use (MkHolder (MkBox 3) 4))
  printLn (marked (MkBox 2) MkMark)
