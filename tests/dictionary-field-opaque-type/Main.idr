-- case: 0	0\n	[1, 0]\n[0, 1]\n
-- case: 1	1\n	[2, 1]\n[1, 2]\n
-- case: 5	5\n	[10, 5, 1]\n[1, 5, 10]\n
-- case: minus-3	-3\n	[1, -3, -6]\n[-6, -3, 1]\n
module Main

import Prelude
import Data.SortedMap
import Lib

-- SortedMap Meters String and SortedMap Int String are two types to Idris:
-- Meters is opaque here, with its own (descending) Ord. The compiler sees
-- through Meters, which Lib exports without its definition, so the two are
-- one map type built with two implementations of Ord: each map holds which
-- one built it, and lists its keys in that one's order, descending for
-- Meters and ascending for Int.
main : IO ()
main = do
  line <- getLine
  let n = the Int (cast line)
  let down = the (SortedMap Meters String) (fromList @{ordM} [(meters n, "n"), (meters 1, "1"), (meters (n * 2), "2n")])
  let up = the (SortedMap Int String) (fromList [(n, "n"), (1, "1"), (n * 2, "2n")])
  printLn (map value (keys down))
  printLn (keys up)
