-- stdin: 5\n
-- expect-stdout: 99,5\n99,5\n
module Main

-- A literal written into an array, linear and mutable, then read back. A
-- literal is static data, and upstream's tensor.insert takes its value at
-- the array's element type exactly, the bare Integer: the linear array's
-- write gives the literal at that type, a grade cast that forgets it is
-- static. The mutable array's write is idr.array.exchange, which takes its
-- value at any hold the slot takes, static data among them. A number read
-- from the input is written beside the literal, so neither array is a
-- constant.

import Prelude
import Array
import Linear.Notation
import Data.IOArray
import Data.String

%default partial

readInt : IO Integer
readInt = go 0
  where
    go : Integer -> IO Integer
    go acc = do
      c <- getChar
      if c >= '0' && c <= '9' then go (acc * 10 + cast (ord c - ord '0')) else pure acc

written : Integer -> (1 _ : LArray [<2] Integer) -> !* (List Integer)
written k arr =
  let MkBang x = LArray.freeze (LArray.write (LArray.write arr [<0] 99) [<1] k)
  in MkBang (toList x)

main : IO ()
main = do
  k <- readInt
  putStrLn (joinBy "," (map show (unrestricted (withArray [<2] 0 (written k)))))
  a <- the (IO (IOArray Integer)) (newArray 2)
  ignore (writeArray a 0 99)
  ignore (writeArray a 1 k)
  Just x <- readArray a 0
    | Nothing => putStrLn "none"
  Just y <- readArray a 1
    | Nothing => putStrLn "none"
  putStrLn (show x ++ "," ++ show y)
