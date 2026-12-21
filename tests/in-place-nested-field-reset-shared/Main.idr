-- expect: uniqueness, line 19
-- message: field 1
module Main
import Data.IORef
data IList = INil | ICons Int IList
data Box = MkBox Int IList
bumpBoxNested : (1 _ : Box) -> Box
bumpBoxNested (MkBox t (ICons x xs)) = MkBox t (ICons (x + 1) xs)
bumpBoxNested (MkBox t INil) = MkBox t INil
sumI : IList -> Int
sumI INil = 0
sumI (ICons x xs) = x + sumI xs
main : IO ()
main = do
  c <- getChar
  let n = cast (ord c - ord '0')
  refKeep <- newIORef INil
  let xs = ICons n (ICons 20 INil)
  let res = bumpBoxNested (MkBox 1 xs)
  writeIORef refKeep xs
  let MkBox _ ys = res
  printLn (sumI ys + sumI !(readIORef refKeep))
