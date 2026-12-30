-- case: 0	0\n	0\n
-- case: 1	1\n	1\n
-- case: 100000	100000\n	100000\n
-- case: 7	7\n	7\n
module Main

-- Prelude's length of a list of Integers is a natural. Its self call's
-- result reaches the addition that combines it with one through a grade
-- cast, as counting's grades leave it, and leaves it through another. The
-- addition is exact, its identity zero, so the recursion is a loop that
-- carries the count, and no frame is pushed for it however long the list.

import Prelude
import Data.List

number : List Char -> Nat -> Nat
number [] n = n
number (c :: cs) n =
  if isDigit c then number cs (n * 10 + cast (ord c - ord '0')) else n

main : IO ()
main = do
  line <- getLine
  let n = number (unpack line) 0
  printLn (length (replicate n (the Integer 7)))
