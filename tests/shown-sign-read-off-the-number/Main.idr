module Main

-- primNumShow puts a number in parentheses where its text starts with a
-- minus sign, as Just asks of its field at App precedence: firstCharIs
-- (== '-') of the text. A number's text is never empty, so the check of
-- its emptiness that firstCharIs's prim__strHead needs is proven where it
-- runs; and its first character is a minus exactly when the number is
-- below zero, so the sign is read off the number, never off its text. The
-- number is read, so no compile can fold the text away.

import Prelude

main : IO ()
main = do
  line <- getLine
  printLn (Just (the Int (cast line)))
