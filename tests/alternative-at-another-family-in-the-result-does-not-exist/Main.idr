-- expect-stdout: (3, (4, 4))\n
module Main

-- A selector of type families, matched at each family it is called at, as
-- the frontend's own `partOf` reads a part of a scope entry: `partOf` is
-- translated once per family `f`, a type family being keyed statically.
-- The value it takes apart, a `Labelled n`, names no `f`; its result, an
-- `f n`, does. At f = Box, the alternative of Whole, whose constructor
-- fixes f to Labelled, would return the whole record where a Box goes, and
-- that of SpareOnly a Maybe; the result's type at the instance tells them
-- apart, so each constructor's equation is false at the other instances
-- and its alternative does not exist there.

import Prelude

data Box : Nat -> Type where
  MkBox : Nat -> Box n

record Labelled (n : Nat) where
  constructor MkLabelled
  box : Box n
  label : Maybe (Box n)

Spare : Nat -> Type
Spare n = Maybe (Box n)

data Part : (Nat -> Type) -> Type where
  Whole : Part Labelled
  BoxOnly : Part Box
  SpareOnly : Part Spare

partOf : Part f -> Labelled n -> f n
partOf Whole e = e
partOf BoxOnly e = e.box
partOf SpareOnly e = e.label

main : IO ()
main = do
  let e = MkLabelled {n = 2} (MkBox 3) (Just (MkBox 4))
  let MkBox a = partOf BoxOnly e
  let MkLabelled _ s = partOf Whole e
  let b = case partOf SpareOnly e of
            Just (MkBox k) => k
            Nothing => 0
  printLn (a, b, maybe 0 (\(MkBox k) => k) s)
