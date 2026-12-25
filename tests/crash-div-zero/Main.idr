module Main

import Prelude
import Prog

-- The divisor is the digit on stdin, then that less 5 under a dividend
-- past a word, then 0 in a closed call.
partial
main : IO ()
main = do
  c <- getChar
  let d = the Integer (cast (ord c - ord '0'))
  printLn (Prog.divide 10 d)
  printLn (prim__mod_Integer 100000000000000000000000 (d - 5))
  printLn Prog.result
