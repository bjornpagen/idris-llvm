module Main

import Data.IORef

data Parcel = Send Int () Int

pair : Int -> Nat -> Parcel
pair x 0 = Send (2*x+1) () (x-3)
pair x (S k) = pair (x + cast k) k

score : (1 p : Parcel) -> Int
score (Send x _ y) = x + 17*y

readScore : Parcel -> Int
readScore (Send x _ y) = x + 17*y

inverted : Parcel -> Int
inverted (Send x _ y) = y + 17*x

main : IO ()
main = do
  c <- getChar
  let n : Int = ord c
  box <- newIORef (pair (n+11) 13)
  let alias = box
  old <- readIORef alias
  writeIORef box (pair (n-5) 3)
  now <- readIORef alias
  printLn (score (pair n 8) + inverted old + 7 * readScore now)
