-- expect: uniqueness, line 19
-- message: bumpBox
module Main
import Data.IORef
data Box = MkBox Int Int | MkEmpty Int
bumpBox : (1 _ : Box) -> Box
bumpBox (MkBox a b) = MkBox (a + 1) b
bumpBox (MkEmpty a) = MkEmpty (a + 1)
readBox : Box -> Int
readBox (MkBox a b) = a + b
readBox (MkEmpty a) = a
main : IO ()
main = do
  c <- getChar
  let n = cast (ord c - ord '0')
  refRes <- newIORef (MkEmpty 0)
  refKeep <- newIORef (MkEmpty 0)
  let box = MkBox n 20
  let res = bumpBox box
  writeIORef refRes res
  writeIORef refKeep box
  printLn (readBox !(readIORef refRes) + readBox !(readIORef refKeep))
