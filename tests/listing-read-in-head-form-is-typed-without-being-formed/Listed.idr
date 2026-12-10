module Listed

-- A listing of 2^64 cells with the proof that it lists every tag, as the
-- frontend's own `forms` lists every form. `Elem`'s list index chooses
-- its constructor, so a reader of an `Elem x values` in the form
-- evaluates `values`. The listing is exported, not public, so a module
-- importing this one sees no cell of it.

import Prelude
import Data.List.Elem

public export
data Tag = Tagged

public export
record Listed (a : Type) where
  constructor MkListed
  values : List a
  complete : (x : a) -> Elem x values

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
tags : Listed Tag
tags = MkListed (doubled 64) (inDoubled 64)
