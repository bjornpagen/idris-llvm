-- case: ten	10\n	110\n
-- case: zero	0\n	0\n
module Main

-- A typed local definition used twice is a function the program calls at
-- each use, with the same argument; once the loop it runs is inlined, two
-- runs of the same loop stand one after the other in main. The loop does
-- no output, reads nothing written between the two and may only not end,
-- which it did not the first time, and its result is read as a value used
-- many times: the second run is given what the first gave, so the sum is
-- computed once. The input is read, so no compile can fold the sum away.

import Prelude

sumTo : Integer -> Integer -> Integer
sumTo acc 0 = acc
sumTo acc n = sumTo (acc + n) (n - 1)

main : IO ()
main = do
  line <- getLine
  let n = the Integer (cast line)
  let x : Integer
      x = sumTo 0 n
  printLn (x + x)
