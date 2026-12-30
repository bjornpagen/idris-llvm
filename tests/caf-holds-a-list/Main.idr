-- expect-stdout: [0, 3, 4]\n[2, 3, 4]\n
module Main

-- A top-level lazy list is one cell, which holds the list its first force
-- computed for as long as the program runs. `exp 0.0` is computed when the
-- program runs, so the list's cells are the heap's. A field of the forced
-- list, its tail, goes into a fresh cell, which dies after it is printed;
-- the list is then forced again and printed whole: the fresh cell took a
-- reference of its own to the tail, so its death leaves the tail the cell's,
-- and when main returns what the cell holds is no leak.

import Prelude
import Data.List

xs : Lazy (List Int)
xs = Delay (map (\k => k + cast (exp 0.0)) [1, 2, 3])

main : IO ()
main = do
  printLn (0 :: drop 1 (force xs))
  printLn (force xs)
