-- case: 1-3	1\n3\n	(78, 0)\n(78, 0)\n
-- case: 100-4	100\n4\n	(2902, 0)\n(2902, 0)\n
-- case: 1000-1	1000\n1\n	(7006, 0)\n(7006, 0)\n
-- case: 5-0	5\n0\n	(0, 0)\n(0, 0)\n
module Main

-- Cells freed and cells of their sizes made after them, step after step:
-- what a step reads of the cells it made is what it wrote there, never what
-- the cells freed before it held, though the allocator may hand a new cell
-- a freed one's memory, and a load of a cell's field is told that what it
-- reads stays while the pointer names it. Each step reads the cells the
-- step before made, lets them die, makes k cells of the same sizes, and
-- reads those; each sum it reads is checked against the one computed from
-- the step's number alone, which reads no cell. `renew` does it in one
-- call that is given the cells, nothing else holding them, frees them and
-- makes the next. The program prints, for each loop, the sum the last
-- step's cells hold and how many sums read differed from what was written.

import Prelude

-- The k values step i writes into its cells.
cells : Int -> Int -> List Int
cells i k = if k <= 0 then [] else (i * 7 + k * 13) :: cells i (k - 1)

-- Their sum, from the step's number alone.
written : Int -> Int -> Int
written i k = if k <= 0 then 0 else (i * 7 + k * 13) + written i (k - 1)

-- The sum of what cells hold, each field read through its cell.
held : List Int -> Int
held [] = 0
held (x :: xs) = x + held xs

-- One where the sum read is not the one written.
differs : Int -> Int -> Int
differs read wrote = if read == wrote then 0 else 1

-- Steps i to n - 1: each reads the last step's cells, which then die,
-- makes step i's and reads them.
loop : Int -> Int -> Int -> List Int -> Int -> (Int, Int)
loop n k i last count =
  if i >= n
     then (held last, count)
     else let before = held last
              made = cells i k
              after = held made
          in loop n k (i + 1) made
               (count + differs before (written (i - 1) k) + differs after (written i k))

-- Given the last step's cells, held by nothing else, reads them, lets them
-- die and makes step i's, all in this one call.
renew : Int -> Int -> List Int -> (Int, List Int)
renew i k last =
  let before = held last
      made = cells i k
  in (before, made)

-- The loop again, each step's free and allocation in one call of renew.
loopRenew : Int -> Int -> Int -> List Int -> Int -> (Int, Int)
loopRenew n k i last count =
  if i >= n
     then (held last, count)
     else let (before, made) = renew i k last
              after = held made
          in loopRenew n k (i + 1) made
               (count + differs before (written (i - 1) k) + differs after (written i k))

main : IO ()
main = do
  n <- map cast getLine
  k <- map cast getLine
  printLn (loop n k 1 (cells 0 k) 0)
  printLn (loopRenew n k 1 (cells 0 k) 0)
