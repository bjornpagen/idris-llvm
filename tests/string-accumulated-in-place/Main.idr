-- case: no-input		a\xce\xb2z\n4000000\n
-- case: one-more	x\n	ax\xce\xb2z\n4000001\n
module Main

-- List concat's right fold would copy eight terabytes of suffixes here.
-- The lifted step receives the suffix before the captured head, so check
-- the order of distinct pieces as well as the cost of the large fold.

import Prelude
import Data.List

main : IO ()
main = do
  line <- getLine
  putStrLn (concat ["a", line, "β", "", "z"])
  printLn (length (concat (replicate (4000000 + length line) "x")))
