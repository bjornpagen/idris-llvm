module Main

import Data.IORef

data Parcel = Send Int Int

pair : Int -> Nat -> Parcel
pair x 0 = Send (2*x+1) (x-3)
pair x (S k) = pair (x + cast k) k

score : (1 p : Parcel) -> Int
score (Send x y) = x + 17*y

readScore : Parcel -> Int
readScore (Send x y) = x + 17*y

inverted : Parcel -> Int
inverted (Send x y) = y + 17*x

main : IO ()
main = do
  c <- getChar
  let n : Int = ord c
  box <- newIORef (pair (n+11) 13)
  let alias = box
  old <- readIORef alias
  putStrLn "before"
  let divisor = n - 39
  let changed = div 130 divisor
  writeIORef box (pair changed 3)
  now <- readIORef alias
  printLn (score (pair n 8) + inverted old + 7 * readScore now)
