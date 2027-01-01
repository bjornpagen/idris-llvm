-- stdin: A\n
-- expect-stdout: 144\n79\n
module Main

import Data.IORef

data Page = Leaf Int Int
data Album = Wrap Int Int Page
data Hit = Found Int Album

sample : (1 _ : Album) -> Hit
sample (Wrap m p (Leaf x y)) = Found x (Wrap m p (Leaf x y))

step : Int -> (1 _ : Album) -> Album
step amount (Wrap m p page) = Wrap (m + amount) p page

score : (1 _ : Hit) -> Album
score (Found z album) = step z album

main : IO ()
main = do
  k <- getChar
  let n : Int = ord k
  let album = Wrap 3 4 (Leaf n 7)
  held <- newIORef album
  Wrap m p (Leaf x y) <- pure (score (sample album))
  printLn (m + p + x + y)
  Wrap m p (Leaf x y) <- readIORef held
  printLn (m + p + x + y)
