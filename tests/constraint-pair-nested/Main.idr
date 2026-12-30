-- expect-stdout: LT\nGT\nTrue\nFalse\n
module Main

import Prelude

-- An implementation whose constraints are one pair, nested in itself:
-- `(O a, O b) => O (Two a b)` at `Two Int (Two Int Int)` and at
-- `Two (Two Int Int) Int`. Its parent `E (Two a b)` is given the pair of
-- its halves' parents, and each half is a part of the pair the
-- implementation was given, as its constraints one by one would be, so
-- the parent of an `O` dictionary is never read as one of `E`'s, no
-- instance grows, and the program compiles and runs.
interface E a where
  eq : a -> a -> Bool

interface E a => O a where
  cmp : a -> a -> Ordering

E Int where
  eq x y = x == y

O Int where
  cmp x y = compare x y

data Two a b = L a | R b

(E a, E b) => E (Two a b) where
  eq (L x) (L y) = eq x y
  eq (R x) (R y) = eq x y
  eq _ _ = False

(O a, O b) => O (Two a b) where
  cmp (L x) (L y) = cmp x y
  cmp (L _) (R _) = LT
  cmp (R _) (L _) = GT
  cmp (R x) (R y) = cmp x y

-- Equality through the parent of an O implementation.
same : O a => a -> a -> Bool
same x y = eq x y

main : IO ()
main = do
  printLn (cmp (the (Two Int (Two Int Int)) (R (L 1))) (R (R 2)))
  printLn (cmp (the (Two (Two Int Int) Int) (L (R 4))) (L (R 3)))
  printLn (same (the (Two Int (Two Int Int)) (R (R 3))) (R (R 3)))
  printLn (same (the (Two (Two Int Int) Int) (L (L 3))) (L (R 3)))
