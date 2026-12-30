-- case: empty	\n	False\nFalse\n
-- case: minus	-5\n	True\nTrue\n
-- case: plain	5\n	False\nFalse\n
module Main

import Prelude

-- A suspension made here, holding a string read at run time, is forced
-- once and then dies: `(&&)` takes its second argument lazily, and forces
-- it only where the first is True. The suspension's cell was made in its
-- pending state, holding the string, and the force writes its value over
-- that state, so where it dies it holds the forced value, whatever state
-- its type was made in, and only that is freed. The line read decides the
-- first argument and what the forced value is, so each case runs the force
-- and its death, or neither.
startsMinus : String -> Bool
startsMinus s = case unpack s of
  '-' :: _ => True
  _ => False

main : IO ()
main = do
  line <- getLine
  let s = line ++ "!"
  printLn (length s > 1 && startsMinus s)
  printLn (length s > 1 && startsMinus s)
