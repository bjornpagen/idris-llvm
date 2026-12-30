-- expect-stdout: 5\n99\n[False, False, True]\n
module Main

import Prelude

-- The refused program with Box indexed by a Nat: its type reduces on the
-- argument's shape, a constructor each call's instance knows, where an Int
-- has no shape the instance could take.
Box : Nat -> Type
Box Z = Int
Box (S _) = Char

unbox : (n : Nat) -> Box n -> Int
unbox Z x = x
unbox (S _) c = ord c

-- The primitive argument affects the answer. Composing the predicate
-- with a fixed-layout witness leaves the result's storage unchanged.
data Holds : Bool -> Type where
  Hit : Holds True

decide : (b : Bool) -> Maybe (Holds b)
decide True = Just Hit
decide False = Nothing

positive : Int -> Bool
positive n = n > 0

0 Positive : Int -> Type
Positive = Holds . positive

check : (n : Int) -> Maybe (Positive n)
check n = decide (positive n)

main : IO ()
main = do
  putStrLn (prim__cast_IntString (unbox 0 5))
  putStrLn (prim__cast_IntString (unbox 1 'c'))
  printLn (map (\n => maybe False (const True) (check n)) [-1, 0, 1])
