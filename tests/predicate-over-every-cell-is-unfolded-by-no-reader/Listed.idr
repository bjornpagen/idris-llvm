module Listed

import Prelude
import Data.List.Elem

public export
data Tag = Tagged

-- The one tag, listed 2^d times, visible to every reader.
public export
doubled : Nat -> List Tag
doubled Z = [Tagged]
doubled (S d) = doubled d ++ doubled d

0 appendLeft : Elem x xs -> Elem x (xs ++ ys)
appendLeft Here = Here
appendLeft (There e) = There (appendLeft e)

0 inDoubled : (d : Nat) -> Elem Tagged (doubled d)
inDoubled Z = Here
inDoubled (S d) = appendLeft (inDoubled d)

export
0 complete : (x : Tag) -> Elem x (doubled 64)
complete Tagged = inDoubled 64
