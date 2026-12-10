module Listed

import Prelude
import Data.List.Elem

public export
data Tag = Tagged

-- A listing with its proof that every tag is in it.
public export
record Listing where
  constructor MkListing
  values : List Tag
  0 complete : (x : Tag) -> Elem x values

doubled : Nat -> List Tag
doubled Z = [Tagged]
doubled (S d) = doubled d ++ doubled d

0 appendLeft : Elem x xs -> Elem x (xs ++ ys)
appendLeft Here = Here
appendLeft (There e) = There (appendLeft e)

0 inDoubled : (d : Nat) -> Elem Tagged (doubled d)
inDoubled Z = Here
inDoubled (S d) = appendLeft (inDoubled d)

0 everyIn : (x : Tag) -> Elem x (doubled 64)
everyIn Tagged = inDoubled 64

-- Every tag, listed 2^64 times. Exported, not public: a module importing
-- this one sees no cell of it, so Idris checks the importer reading none.
export
0 every : Listing
every = MkListing (doubled 64) everyIn
