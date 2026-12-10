module Main

import Prelude
import Prog

-- The argument is the digit on stdin; either branch crashes.
partial
main : IO ()
main = do
  c <- getChar
  printLn (Prog.pick (ord c - ord '0'))
