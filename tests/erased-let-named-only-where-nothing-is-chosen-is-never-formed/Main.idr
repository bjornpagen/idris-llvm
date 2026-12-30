-- stdin:
-- expect-stdout: 3\n
module Main

-- A listing of 2^64 cells (`Listed`) bound by an erased `let` whose
-- variable only a position that chooses nothing names: `Marked`'s `l`
-- types only an erased field, so a `Marked names` holds `names` as written,
-- an index of its family, and the program reads only the count. Nothing
-- forms the let's value, which would write out every cell of the listing,
-- and the compile ends at once.

import Prelude
import Listed

record Marked (l : Listing) where
  constructor MkMarked
  count : Nat
  0 same : l = l

marked : Nat -> Nat
marked n = let 0 names = listing in (MkMarked {l = names} n Refl).count

main : IO ()
main = printLn (marked 3)
