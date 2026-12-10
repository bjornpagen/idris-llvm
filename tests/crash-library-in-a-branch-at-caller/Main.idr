module Main

-- A crash in code no file of the program holds reports at the program's
-- call that reached it wherever that call stands: in a case branch, which
-- Idris lifts into a case block of its own, and in a lambda the program
-- passes to a library function. The prelude's `div` of Int is a method of
-- an implementation, which the compiler applies in place, so no call of
-- it is left to pass its place on: its crash reports at the program's
-- `div`. The selector and the divisor come from stdin, so no fold decides
-- which call crashes.

import Prelude

readInt : IO Int
readInt = go 0
  where
    go : Int -> IO Int
    go acc = do
      c <- getChar
      if isDigit c then go (acc * 10 + cast (ord c - 48)) else pure acc

main : IO ()
main = do
  sel <- readInt
  z <- readInt
  case sel of
    0 => printLn (100 `div` z)
    _ => printLn (map (\x => 200 `div` x) [z])
