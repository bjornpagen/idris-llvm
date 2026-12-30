-- case: 0	0	(0, 0)\n
-- case: 1000000	1000000	(1000000, 500000500000)\n
-- case: 3	3	(3, 6)\n
module Main

import Prelude

-- A copy a million cells long whose cell holds a field of the argument,
-- read where the cell is built, after the self call. Once a constructor is
-- its cell's allocation and its writes, the call's row holds the writes of
-- the cells it fills, so no query of effects could move the read and the
-- writes before the call: that they may run there was decided before, and
-- the call keeps it. The cell is built first, its tail the place the next
-- level fills, so the levels are a loop that grows no stack.

data Pairs = Done | More Int Int Pairs

firsts : Pairs -> List Int
firsts Done = []
firsts (More a _ rest) = a :: firsts rest

pairsTo : Int -> Pairs -> Pairs
pairsTo n acc = if n <= 0 then acc else pairsTo (n - 1) (More n (n * 2) acc)

countSum : Int -> Int -> List Int -> (Int, Int)
countSum c s [] = (c, s)
countSum c s (x :: xs) = countSum (c + 1) (s + x) xs

readInt : IO Int
readInt = go 0
  where
    go : Int -> IO Int
    go acc = do
      c <- getChar
      if isDigit c then go (acc * 10 + cast (ord c - 48)) else pure acc

main : IO ()
main = do
  n <- readInt
  printLn (countSum 0 0 (firsts (pairsTo n Done)))
