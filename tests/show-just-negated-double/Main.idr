-- case: negative	-2.25\n	Just (-2.25)\nJust 2.25\n
-- case: positive	1.5\n	Just 1.5\nJust (-1.5)\n
module Main

-- A number read from stdin shown in a Just, then its negation shown in
-- another. Showing them takes apart a constructor with no cell of its own
-- (an atom) of a type laid out in cells; its unpack was lowered as a value
-- in place's, asking that type for the slots it does not have, and the
-- lowering aborted. Each class of layout is now asked of its own view of
-- the type, so that question is no call that compiles.
-- show-just-negated-integer is the same program at Integer.

import Prelude

main : IO ()
main = do
  line <- getLine
  let x = the Double (cast line)
  printLn (Just x)
  printLn (Just (negate x))
