-- case: byte-0	\0	7\n0\n
-- case: byte-128	\x80	7\n128\n
-- case: byte-9	\t	7\n9\n
-- case: no-input		7\n255\n
module Main

import Prelude
import Prog

-- The closed call, then the same functions on the byte on stdin (255 at
-- the end of input), which no fold knows.
main : IO ()
main = do
  printLn Prog.result
  c <- getChar
  printLn (linearId (clamp (ord c) 9 Ok))
