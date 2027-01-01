-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2027 Bjorn Pagen
-- case: alias	6\n	(Just True, False)\n
-- case: distinct	7\n	(Just False, True)\n
module Main

import Linear.ST

%hide Prelude.(>>)
%default total

record Bank (0 s : Type) where
  constructor MkBank
  saved : STTable s Bool
  a, b, c, d, e, f, g, h : STRef s Bool

select : Bank s -> Nat -> STRef s Bool
select x 0 = x.a
select x 1 = x.b
select x 2 = x.c
select x 3 = x.d
select x 4 = x.e
select x 5 = x.f
select x 6 = x.g
select x _ = x.h

-- Return both handles after the bank dies. The saved bit predates the write.
sample : Bank s -> Nat -> ST s (STTable s Bool, STRef s Bool)
sample bank i = do
  let bit = select bank i
  writeSTRef bit True
  insertST bank.saved 0 !(readSTRef bank.a)
  writeSTRef bank.a False
  pure (bank.saved, bit)

run : Nat -> (Maybe Bool, Bool)
run i = runST (\s => do
  a <- newSTRef False
  b <- newSTRef False
  t <- newSTTable 1
  (saved, bit) <- sample (MkBank t a b a b a b a b) i
  pure (!(lookupST saved 0), !(readSTRef bit)))

main : IO ()
main = printLn (run (cast !getLine))
