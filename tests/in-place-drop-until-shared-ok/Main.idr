-- case: 1	1	(21, 21)\n
-- case: 4	4	(15, 21)\n
-- case: 9	9	(0, 21)\n
module Main

import Prelude
import Linear.Notation
import Linear.List

-- Near-miss control: dropUntil drops prefix cells and returns the untouched
-- suffix (`MkBang x :: xs` folds to the original cell), so it performs no
-- in-place cell mutation and legitimately accepts a shared list.

build : Int -> LList (!* Int) -@ LList (!* Int)
build n acc = if n <= 0 then acc else build (n - 1) (MkBang n :: acc)

dropUntil : Int -> LList (!* Int) -@ LList (!* Int)
dropUntil k [] = []
dropUntil k (MkBang x :: xs) = if x < k then dropUntil k xs else MkBang x :: xs

sumL : Int -> LList (!* Int) -@ !* Int
sumL acc [] = MkBang acc
sumL acc (MkBang x :: xs) = sumL (acc + x) xs

main : IO ()
main = do
  c <- getChar
  let k : Int = cast (ord c - ord '0')
  let xs = build 6 []
  let MkBang dropped = sumL 0 (dropUntil k xs)
  let MkBang plain = sumL 0 xs
  printLn (dropped, plain)
