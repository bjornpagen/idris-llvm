-- stdin:
-- expect-stdout: 2\n
module Main

-- A family indexed by a subset whose proof, given at the constructor's
-- erased field, is over a listing of 2^64 cells: a binder Idris erased is
-- given no run-time value, so every type naming the index reads the proof
-- as written, and nothing forms the listing.

import Prelude
import Data.DPair
import Data.List.Elem
import Listed

0 Inside : Tag -> Type
Inside x = Elem x (doubled 64)

data Holds : Subset Tag Inside -> Type where
  MkHolds : Nat -> Holds (Element Tagged (complete Tagged))

get : Holds s -> Nat
get (MkHolds n) = n

main : IO ()
main = printLn (get (MkHolds 2))
