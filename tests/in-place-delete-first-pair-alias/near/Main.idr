-- case: 1	1\n	2021\n
-- case: 3	3\n	1821\n
-- case: 9	9\n	2121\n
module Main

import Prelude
import Linear.Notation
import Linear.List

build : Int -> LList (!* Int) -@ LList (!* Int)
build n acc = if n <= 0 then acc else build (n - 1) (MkBang n :: acc)

deleteFirst : Int -> LList (!* Int) -@ LList (!* Int)
deleteFirst _ [] = []
deleteFirst target (MkBang x :: xs) =
  if x == target then xs else MkBang x :: deleteFirst target xs

sumL : Int -> LList (!* Int) -@ !* Int
sumL acc [] = MkBang acc
sumL acc (MkBang x :: xs) = sumL (acc + x) xs

main : IO ()
main = do
  c <- getChar
  let MkBang s = sumL 0 (deleteFirst (cast (ord c - ord '0')) (build 6 []))
  let MkBang t = sumL 0 (build 6 [])
  printLn (s * 100 + t)
