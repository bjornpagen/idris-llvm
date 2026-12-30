-- case: 0	0\n	(0, 0)\n
-- case: 1	1\n	(1, 0)\n
-- case: 100	100\n	(100, 4950)\n
-- case: 4	4\n	(4, 6)\n
module Main

-- A dependent pair of a length and a vector of it: the shape stands under
-- the family's lambda (`\n => Vector n Int`), and the key of the pair holds
-- the family with the shape cut to its form, one axis.

import Prelude
import Array

ramp : Nat -> (n ** Vector n Int)
ramp k = (k ** tabulate [<k] (\[<i] => cast (finToNat i)))

main : IO ()
main = do
  line <- getLine
  let (n ** v) = ramp (cast line)
  printLn (n, sum v)
