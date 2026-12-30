-- case: empty		0\n
-- case: three	abc\n	3\n
module Main

-- A constructor's field holding a suspension of a type whose index a
-- constant fixes (`Lazy (V 5)`): the field's type is written in its own
-- walk, which no run of holes holds, so the constant stands in place and
-- the field has no hole for it, as every other closed index of a field.

import Prelude

data V : Nat -> Type where
  MkV : Nat -> V n

data R : Type where
  MkR : Lazy (V 5) -> R

get : R -> Nat
get (MkR v) = case Force v of
  MkV k => k

main : IO ()
main = do
  s <- getLine
  printLn (get (MkR (MkV (length s))))
