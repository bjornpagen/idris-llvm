module Listed

-- Types every value of which is in one list, as the frontend's own
-- `Finite` is. The lists are erased, and the implementations are
-- exported, not public, so a module importing this one sees no list's
-- cells.

import Prelude
import Data.List.Elem

public export
interface Finite a where
  0 values : List a
  0 complete : (x : a) -> Elem x values

||| One value, at a width.
public export
data Tag : Nat -> Type where
  Tagged : Tag n

-- The one value, listed 2^d times: each half the list one doubling less.
doubled : Nat -> List (Tag n)
doubled Z = [Tagged]
doubled (S d) = doubled d ++ doubled d

0 appendLeft : Elem x xs -> Elem x (xs ++ ys)
appendLeft Here = Here
appendLeft (There e) = There (appendLeft e)

0 inDoubled : (d : Nat) -> Elem (Tagged {n}) (doubled {n} d)
inDoubled Z = Here
inDoubled (S d) = appendLeft (inDoubled d)

||| The tag of width n, listed 2^n times.
export
Finite (Tag n) where
  values = doubled n
  complete Tagged = inDoubled n
