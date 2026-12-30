-- expect-stdout: [1, 2]\n[2]\n
module Main

-- A field moved out of a cell taken apart is given on as its type holds
-- it, and a field its type lays out in place as words gives up the cell
-- its slot held. A sorted map keyed by Int keeps its leaves as cells, laid
-- out as the tree at an unknown index; deleting from a map of two leaves
-- matches its root at the known index one, where a leaf of two Ints is
-- laid out in place, so the root is taken apart and each leaf moves out as
-- its two words. Each leaf's cell is then given up: the program, run with
-- the checked runtime, ends with no cell live.

import Prelude
import Data.SortedMap

main : IO ()
main = do
  let m = insert (the Int 2) (the Int 4) (insert (the Int 1) (the Int 1) empty)
  putStrLn (show (keys (delete (the Int 11) m)))
  putStrLn (show (keys (delete (the Int 1) m)))
