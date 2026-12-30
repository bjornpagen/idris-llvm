-- case: no-input		3000000\n
-- case: one-more	x\n	3000003\n
module Main

-- The Prelude's text of a list: its show' carries the text so far and
-- extends it by each element's, `show' (acc ++ show x ++ ", ") xs`, a self
-- tail call, and its last element ends it, `acc ++ show x`. Copied at each
-- step, the text of the million elements here is about 1.5 * 10^12 bytes
-- copied, which no run finishes within its step limit; carried as a builder,
-- each piece is written once, after the last. The count is read, so no
-- compile can fold the text away.

import Prelude
import Data.List

main : IO ()
main = do
  line <- getLine
  printLn (length (show (replicate (1000000 + length line) (the Nat 3))))
