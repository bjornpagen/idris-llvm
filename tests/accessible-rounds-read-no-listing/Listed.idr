module Listed

-- A list of 2^64 cells and the proof that every tag is in it. The list
-- and the proof are exported, not public, so a module importing this one
-- sees no cell of the list: Idris checks it reading none, and only a
-- reader of the proof's value or of the list would write every cell out.

import Prelude
import Data.List.Elem

public export
data Tag = Tagged

-- The one tag, listed 2^d times.
export
doubled : Nat -> List Tag
doubled Z = [Tagged]
doubled (S d) = doubled d ++ doubled d

0 appendLeft : Elem x xs -> Elem x (xs ++ ys)
appendLeft Here = Here
appendLeft (There e) = There (appendLeft e)

0 inDoubled : (d : Nat) -> Elem Tagged (doubled d)
inDoubled Z = Here
inDoubled (S d) = appendLeft (inDoubled d)

-- Every tag is listed.
export
0 complete : (x : Tag) -> Elem x (doubled 64)
complete Tagged = inDoubled 64
