-- stdin:
-- expect-stdout: 1\n
module Main

-- An implementation whose erased `complete` has a type naming a list of
-- 2^64 + 1 values, nothing or the tag of width 64 listed 2^64 times,
-- behind another module's exported implementation, as the frontend's own
-- `Finite KindedHeading` names every address. Idris checks it reading no
-- cell of the list, and `listed` takes the dictionary at run time. An
-- erased method is a field no value of the dictionary holds, so growth
-- reads nothing of it; reading it as the interface's own type argument
-- would write out every cell of the list, and the compile would never end.

import Prelude
import Data.List.Elem
import Listed

0 justIn : Elem x xs -> Elem (Just x) (map Just xs)
justIn Here = Here
justIn (There e) = There (justIn e)

Finite (Maybe (Tag 64)) where
  values = Nothing :: map Just (values {a = Tag 64})
  complete Nothing = Here
  complete (Just t) = There (justIn (complete {a = Tag 64} t))

-- A value as it is, with the erased proof that it is listed.
listed : Finite a => (x : a) -> (0 _ : Elem x Listed.values) -> a
listed x _ = x

number : Maybe (Tag 64) -> Nat
number Nothing = 0
number (Just _) = 1

main : IO ()
main = printLn (number (listed (Just Tagged) (complete (Just Tagged))))
