-- case: equal	7\n7\n	[False, True, False, True, True]\n[False, True, False, True, True]\nEQ\n
-- case: less	3\n4\n	[True, True, False, False, False]\n[True, True, False, False, False]\nLT\n
-- case: text-and-number-disagree	10\n9\n	[False, False, True, True, False]\n[True, True, False, False, False]\nGT\n
module Main

import Prelude

-- Every comparison of two Integers and of two strings, read at run time so
-- no fold decides one: each is one op of its carrier, its predicate the
-- op's own configuration, which the frontend writes and the compiler must
-- read as written. Read as any other, `<` would be `==`.
main : IO ()
main = do
  a <- getLine
  b <- getLine
  let x = the Integer (cast a)
  let y = the Integer (cast b)
  printLn [x < y, x <= y, x > y, x >= y, x == y]
  printLn [a < b, a <= b, a > b, a >= b, a == b]
  printLn (compare x y)
