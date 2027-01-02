module Main

import Data.IORef

data Parcel = Send Int Int

pair : Int -> Nat -> Parcel
pair x 0 = Send (2*x+1) (x-3)
pair x (S k) = pair (x + cast k) k

score : (1 p : Parcel) -> Int
score (Send x y) = x + 17*y

flip : (1 p : Parcel) -> Int
flip (Send x y) = y + 17*x

step : (1 p : Parcel) -> Int -> Parcel
step (Send a b) n = Send (a + n) b

main : IO ()
main = do
  c <- getChar
  let n : Int = ord c
  box <- newIORef (pair (n+11) 13)
  old <- readIORef box
  let changed = step old n
  again <- readIORef box
  printLn (score changed + flip again + score (pair n 8))
