-- case: 0	0\n	(1, 0)\n
-- case: 1	1\n	(2, 0)\n
-- case: 100	100\n	(101, 4950)\n
-- case: 4	4\n	(5, 6)\n
module Main

-- A dependent pair whose family's body names an index from outside the
-- family and not its own binder (`\k => Vector n Int`): the key cuts the
-- shape's extent there, and the instance holds it as one of its indices,
-- at its path through the family's body, so the extent is no bare hole.

import Prelude
import Array

ramps : (n : Nat) -> (k : Nat ** Vector n Int)
ramps n = (S n ** tabulate [<n] (\[<i] => cast (finToNat i)))

main : IO ()
main = do
  line <- getLine
  let (k ** v) = ramps (cast line)
  printLn (k, sum v)
