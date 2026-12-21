-- expect: uniqueness, line 32
-- message: pairDel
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

wrapDel : Int -> LList (!* Int) -> LList (!* Int)
wrapDel k xs = deleteFirst k xs

sumL : Int -> LList (!* Int) -@ !* Int
sumL acc [] = MkBang acc
sumL acc (MkBang x :: xs) = sumL (acc + x) xs

pairDel : Int -> LList (!* Int) -> LList (!* Int) -> Int
pairDel k xs ys =
  let MkBang s = sumL 0 (wrapDel k xs)
      MkBang t = sumL 0 ys
  in s * 100 + t

main : IO ()
main = do
  c <- getChar
  let xs = build 6 []
  printLn (pairDel (cast (ord c - ord '0')) xs xs)
