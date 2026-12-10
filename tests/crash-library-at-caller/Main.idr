module Main

-- A crash in code no file of the program holds reports at the place of
-- the call from code a file holds that reached it, whatever the compiler
-- inlines, copies or keeps a call: the prelude's `div` of Int crashes in
-- its own code where its divisor is zero. Called at two places, each
-- crash reports at its own call, so the place is the call's and not the
-- library function's; called through `Identity`'s `div`, base's code
-- calling the prelude's, the crash reports at the program's call of
-- `Identity`'s, the last call from code a file holds. The divisors come
-- from stdin, so no fold decides which call crashes.

import Prelude
import Control.Monad.Identity

readInt : IO Int
readInt = go 0
  where
    go : Int -> IO Int
    go acc = do
      c <- getChar
      if isDigit c then go (acc * 10 + cast (ord c - 48)) else pure acc

main : IO ()
main = do
  p <- readInt
  q <- readInt
  r <- readInt
  printLn (100 `div` p)
  printLn (100 `div` q)
  printLn (runIdentity (Id 100 `div` Id r))
