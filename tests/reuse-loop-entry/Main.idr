-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
-- case: empty	0\n1\n	outside 0\n
-- case: last	1\n2\n	1\n
-- case: repeat	64\n64\n	64\n
-- case: second	6\n3\n	outside 5\n
module Main

import Linear.ST

%hide Prelude.(>>)
%default total

data Window s = Range Nat Nat (STBitSet s)
data View s = Seen Nat (STBitSet s)

outside : Window s -> List Nat -> ST s (Maybe Nat)
outside _ [] = pure Nothing
outside w@(Range lo hi _) (x :: xs) =
  ifST (x < lo || x >= hi) (pure (Just x)) (outside w xs)

-- Either outcome of a reuse decision must loop back with fresh arguments.
walk : Window s -> Window s -> Nat -> List Nat -> List Nat -> ST s (Either Nat (View s))
walk a@(Range _ hi bits) b@(Range _ upper _) count xs ys = do
  Nothing <- outside a xs | Just x => pure (Left x)
  Nothing <- outside b ys | Just y => pure (Left y)
  case count of
    Z => pure (Right (Seen (min hi upper) bits))
    S k => walk a b k [k] [k]

run : Nat -> Nat -> ST s String
run n m = do
  a <- Range 0 n <$> newSTBitSet n
  b <- Range 0 m <$> newSTBitSet m
  Right (Seen size _) <- walk a b n [0] [0]
    | Left x => pure ("outside " ++ show x)
  pure (show size)

main : IO ()
main = do
  n <- getLine
  m <- getLine
  putStrLn (runST (\s => run {s} (cast n) (cast m)))
