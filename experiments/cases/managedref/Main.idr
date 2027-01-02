module Main

import Data.IORef
data Parcel = Send Int String

pair : Int -> Nat -> Parcel
pair x 0 = Send (2*x+1) (show (x-3))
pair x (S k) = pair (x + cast k) k

score : (1 p : Parcel) -> Int
score (Send x y) = x + 17*cast (length y)

flip : (1 p : Parcel) -> Int
flip (Send x y) = cast (length y) + 17*x



main : IO ()
main = do
  c <- getChar
  let n : Int = ord c
  box <- newIORef (pair (n+11) 13)
  let alias = box
  old <- readIORef alias
  writeIORef box (pair (n-5) 3)
  now <- readIORef alias
  printLn (score (pair n 8) + flip old + 7 * score now)
