-- stdin: abc\n
-- expect-stdout: 3\n
module Main

-- A family indexed by a subset whose proof, given at the constructor's
-- erased field, is `Here` into a listing of 2^40 cells: the listing is an
-- argument of `Here` at a binder Idris erased, which no run reads, so
-- every type naming the index keys the proof as written and nothing forms
-- the listing.

import Prelude
import Data.DPair
import Data.List
import Data.List.Elem

0 Inside : Nat -> Type
Inside x = Elem x (replicate 1099511627776 0)

data Holds : Subset Nat Inside -> Type where
  MkHolds : Nat -> Holds (Element 0 Here)

get : Holds s -> Nat
get (MkHolds n) = n

main : IO ()
main = do
  s <- getLine
  printLn (get (MkHolds (length s)))
