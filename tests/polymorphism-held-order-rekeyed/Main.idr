-- expect: polymorphism, line 16
-- message: passes k as (Builtin.Pair
module Main

import Prelude

-- deeper rekeys a held order each round by the pair of the last round's
-- key: the key's type grows without bound, one pair deeper for each count
-- the run's input gives, and its order with it. The type is the cause,
-- refused as the type it is, whatever the order held over it does. near/
-- rekeys nothing: each round keeps the key's type.

data Sorted : Type -> Type where
  MkSorted : Ord k => List k -> Sorted k

deeper : Sorted k -> Nat -> Nat
deeper (MkSorted xs) Z = length xs
deeper (MkSorted xs) (S n) = deeper (MkSorted (map (\x => (x, the Nat 0)) xs)) n

main : IO ()
main = do
  line <- getLine
  printLn (deeper (MkSorted [the Int 3, 1, 2]) (integerToNat (cast line)))
