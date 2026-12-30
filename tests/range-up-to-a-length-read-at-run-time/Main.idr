-- case: empty	\n	3\n
-- case: two	ab\n	5\n
module Main

import Prelude

-- A range up to a length read at run time, the shape of every range in
-- our own code. Its steps meet a constant natural, static data, whose
-- readers include ops whose results hold no reference; what reads those
-- results never meets the data, so it keeps nothing, and the steps take
-- the constant as it stands.

main : IO ()
main = do
  line <- getLine
  printLn (length [1 .. 3 + length line])
