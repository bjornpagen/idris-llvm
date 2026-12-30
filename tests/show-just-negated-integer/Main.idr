-- case: negative	-12\n	Just (-12)\nJust 12\n
-- case: past-a-word	123456789012345678901234567890\n	Just 123456789012345678901234567890\nJust (-123456789012345678901234567890)\n
-- case: positive	7\n	Just 7\nJust (-7)\n
module Main

-- A number read from stdin shown in a Just, then its negation shown in
-- another. Showing them takes apart a constructor with no cell of its own
-- (an atom) of a type laid out in cells; its unpack was lowered as a value
-- in place's, asking that type for the slots it does not have, and the
-- lowering aborted. Each class of layout is now asked of its own view of
-- the type, so that question is no call that compiles.
-- show-just-negated-double is the same program at Double.

import Prelude

main : IO ()
main = do
  line <- getLine
  let x = the Integer (cast line)
  printLn (Just x)
  printLn (Just (negate x))
