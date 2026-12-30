-- expect-stdout: 0\n
module Main

-- A subset whose predicate names a list of 2^64 + 1 values, nothing or
-- the tag of width 64 listed 2^64 times (`Listed`), given to `pass` and
-- taken apart by `fst`. Idris checks it reading no cell of the list.
-- `fst` reads its predicate by nothing, so no call gives it one, and the
-- predicate in the type of what `fst` takes is put in as the cut, never
-- formed: forming it would write out every cell of the list, and the
-- compile would never end.

import Prelude
import Data.DPair
import Data.List.Elem
import Listed

0 justIn : Elem x xs -> Elem (Just x) (map Just xs)
justIn Here = Here
justIn (There e) = There (justIn e)

Finite (Maybe (Tag 64)) where
  values = Nothing :: map Just (values {a = Tag 64})
  complete Nothing = Here
  complete (Just t) = There (justIn (complete {a = Tag 64} t))

pass : a -> a
pass x = x

number : Maybe (Tag 64) -> Nat
number Nothing = 0
number (Just _) = 1

main : IO ()
main = printLn (number (fst (pass (the (Subset (Maybe (Tag 64)) (\x => Elem x Listed.values)) (Element Nothing (complete Nothing))))))
