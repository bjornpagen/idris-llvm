-- case: 0	0\n	3\n
-- case: 1	1\n	3\n
-- case: 3	3\n	3\n
module Main

import Prelude

-- The refused program with the key kept: each round holds the same order
-- over the same key's type, its list reversed, so whatever the count the
-- map holds three keys.

data Sorted : Type -> Type where
  MkSorted : Ord k => List k -> Sorted k

deeper : Sorted k -> Nat -> Nat
deeper (MkSorted xs) Z = length xs
deeper (MkSorted xs) (S n) = deeper (MkSorted (reverse xs)) n

main : IO ()
main = do
  line <- getLine
  printLn (deeper (MkSorted [the Int 3, 1, 2]) (integerToNat (cast line)))
