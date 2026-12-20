-- expect: uniqueness, line 24
-- message: bumpCG
module Main

import Prelude
import Linear.Notation
import Linear.List

build : Int -> LList (!* Int) -@ LList (!* Int)
build n acc = if n <= 0 then acc else build (n - 1) (MkBang n :: acc)

bumpCG : Int -> Int -> LList (!* Int) -@ LList (!* Int)
bumpCG _ _ [] = []
bumpCG k m (MkBang x :: xs) = if (x + m) <= k then MkBang (x + 1) :: bumpCG k m xs else xs

sumL : Int -> LList (!* Int) -@ !* Int
sumL acc [] = MkBang acc
sumL acc (MkBang x :: xs) = sumL (acc + x) xs

main : IO ()
main = do
  c <- getChar
  let xs = build (cast (ord c - ord '0')) []
  let MkBang bumped = sumL 0 (bumpCG 4 1 xs)
  let MkBang plain = sumL 0 xs
  printLn (bumped, plain)
