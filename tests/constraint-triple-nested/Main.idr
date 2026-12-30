-- expect-stdout: LT\nGT\nTrue\nFalse\n
module Main

import Prelude

-- Implementations whose constraints are one triple, `(Eq a, Eq b, Eq c) =>`
-- and `(Ord a, Ord b, Ord c) =>`, used at a type nested in itself,
-- `T Bool (T Bool Bool Bool) Bool`. The triple is nested pairs, and each
-- of its parts is a part of what the implementation was given, so the Eq
-- parent of each Ord dictionary is read from the part it came from: no
-- instance grows, and the program compiles and runs.
data T a b c = X a | Y b | Z c

(Eq a, Eq b, Eq c) => Eq (T a b c) where
  X p == X q = p == q
  Y p == Y q = p == q
  Z p == Z q = p == q
  _ == _ = False

(Ord a, Ord b, Ord c) => Ord (T a b c) where
  compare (X p) (X q) = compare p q
  compare (X _) _ = LT
  compare _ (X _) = GT
  compare (Y p) (Y q) = compare p q
  compare (Y _) _ = LT
  compare _ (Y _) = GT
  compare (Z p) (Z q) = compare p q

Nested : Type
Nested = T Bool (T Bool Bool Bool) Bool

main : IO ()
main = do
  printLn (compare (the Nested (X True)) (Y (Z False)))
  printLn (compare (the Nested (Y (Y True))) (Y (X False)))
  printLn (the Nested (Y (Z True)) == Y (Z True))
  printLn (the Nested (Z False) == Z True)
