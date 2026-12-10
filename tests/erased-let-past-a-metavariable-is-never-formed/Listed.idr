module Listed

-- A listing of 2^64 cells with the proof that it lists every tag, as the
-- frontend's own `addresses` lists every address. The listing is
-- exported, not public, so a module importing this one sees no cell of
-- it: Idris checks it reading none, and only a reader of its value would
-- write every cell out.

import Prelude
import Data.List.Elem

public export
data Tag = Tagged

public export
record Listing where
  constructor MkListing
  values : List Tag
  complete : (x : Tag) -> Elem x values

-- The one tag, listed 2^d times.
doubled : Nat -> List Tag
doubled Z = [Tagged]
doubled (S d) = doubled d ++ doubled d

appendLeft : Elem x xs -> Elem x (xs ++ ys)
appendLeft Here = Here
appendLeft (There e) = There (appendLeft e)

inDoubled : (d : Nat) -> (x : Tag) -> Elem x (doubled d)
inDoubled Z Tagged = Here
inDoubled (S d) x = appendLeft (inDoubled d x)

export
listing : Listing
listing = MkListing (doubled 64) (inDoubled 64)
