-- case: no-input		1000000\n
-- case: one-more	x\n	1000001\n
module Main

-- The text of a list, by a right fold whose every level puts an element's
-- text before the text of the rest: `show x ++ shownAll xs`. The string a
-- concatenation at each level built would be copied whole at the level
-- above, about 5 * 10^11 bytes for the million elements here, which no run
-- finishes within its step limit; written into one builder, each element's
-- text after the last, the self call the last piece and so a tail call, it
-- is built in one pass. The count of elements is read, so no compile can
-- fold the text away.

import Prelude
import Data.List

shownAll : List Nat -> String
shownAll [] = ""
shownAll (x :: xs) = show x ++ shownAll xs

main : IO ()
main = do
  line <- getLine
  printLn (length (shownAll (replicate (1000000 + length line) 7)))
