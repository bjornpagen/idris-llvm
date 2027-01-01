-- expect: uniqueness, line 23
-- message: Main.sample
module Main

import Data.IORef

data Page = Leaf Int Int
data Album = Wrap Int Int Page
data Hit = Found Int Album

sample : (1 _ : Album) -> Hit
sample (Wrap m p (Leaf x y)) = Found x (Wrap p m (Leaf x y))

score : (1 _ : Hit) -> Int
score (Found z (Wrap m p (Leaf x y))) = z + 10 * x + 100 * y + 1000 * m

main : IO ()
main = do
  k <- getChar
  let n : Int = ord k
  let album = Wrap 3 4 (Leaf n 7)
  held <- newIORef album
  printLn (score (sample album))
  Wrap m p (Leaf x y) <- readIORef held
  printLn (m + x + y)
