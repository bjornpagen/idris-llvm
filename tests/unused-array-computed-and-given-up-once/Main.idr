module Main

-- An array nothing uses is still computed, since evaluation is eager and
-- its elements may crash: with 0 read, its one element divides by zero and
-- the program ends there, before it prints; with any other number it
-- prints that number. Its buffer is an allocation counting adopts, given
-- up once, by its count, and never again as the allocation.

import Prelude
import Array

main : IO ()
main = do
  line <- getLine
  let n = the Integer (cast line)
  let ys = tabulate [<1] (\_ => 10 `div` n)
  printLn n
