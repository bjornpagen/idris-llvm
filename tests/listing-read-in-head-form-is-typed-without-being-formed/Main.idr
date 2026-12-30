-- stdin:
-- expect-stdout: 3\n
module Main

-- A listing of 2^64 cells (`Listed`) at a position that chooses nothing,
-- of a type over a type variable: `Marked`'s `l` types only an erased
-- field, so the index `Marked tags` is read in head form, the listing
-- unfolded to its constructor with its parts as written, a symbol of the
-- constructor over them. Typing those parts reads the constructor's field
-- types with the parts put in, and `Elem x values` holds the listing at
-- an index, which a key cuts: read as a key reads it, it is never
-- evaluated, and the compile ends at once.

import Prelude
import Listed

record Marked (0 l : Listed a) where
  constructor MkMarked
  count : Nat
  0 same : l = l

marked : Nat -> Nat
marked n = (MkMarked {l = tags} n Refl).count

main : IO ()
main = printLn (marked 3)
