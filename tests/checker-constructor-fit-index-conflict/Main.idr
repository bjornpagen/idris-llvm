-- expect: elaboration, line 20
module Main

-- A match on `Left _` is missing, which only the emptiness of `Left`'s
-- argument can refute (`Coverage.fitting`). `OnlyB` builds a value of
-- `Only B`, so the case stands and the definition is refused where it is
-- declared. At `Only A` (near) its return type puts at the index a
-- constructor no value of `Only A` holds there, so nothing builds one and
-- the same clause covers.

import Prelude

%default total

data Tag = A | B

data Only : Tag -> Type where
  OnlyB : Only B

probe : Either (Only B) Nat -> Nat
probe (Right n) = n

partial
main : IO ()
main = printLn (probe (Right 3) + probe (Left OnlyB))
