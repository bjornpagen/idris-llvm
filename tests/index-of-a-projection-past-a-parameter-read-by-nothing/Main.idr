-- case: empty		1\n
-- case: three	abc\n	1\n
module Main

-- A constructor whose type's index is a field of an erased record, the
-- projection stuck on the record: the record's parameter types only an
-- erased field, so its position chooses nothing, and the projection reads
-- its binder for it by nothing. Named in the constructor's type only
-- there, the parameter is read by nothing in the constructor too, and the
-- index, the stuck projection, names nothing the projection does not
-- read.

import Prelude

record Wrapped (n : Nat) where
  constructor MkWrapped
  value : Nat
  0 fits : n = n

data Holds : Nat -> Type where
  HeldBy : {0 n : Nat} -> (0 w : Wrapped n) -> Holds w.value

count : Holds k -> Nat
count (HeldBy _) = 1

main : IO ()
main = do
  x <- getLine
  let h = HeldBy {n = length x} (MkWrapped 5 Refl)
  printLn (count h)
