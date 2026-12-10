module Main

-- base's concat over a list of strings: a left fold whose step, a
-- closure's, appends each element to the text so far. Copied at each step,
-- the text of four million one-character strings is about 8 * 10^12 bytes
-- copied, which no run finishes within its step limit; carried as one
-- builder through the fold and its step, each piece is written once. The
-- count is read, so no compile can fold the text away.

import Prelude
import Data.List

main : IO ()
main = do
  line <- getLine
  printLn (length (concat (replicate (4000000 + length line) "x")))
