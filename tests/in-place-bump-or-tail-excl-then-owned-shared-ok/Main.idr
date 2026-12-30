-- case: 0	0	(0, 0)\n
-- case: 3	3	(25, 5)\n
-- case: 6	6	(87, 27)\n
module Main

import Prelude
import Linear.Notation
import Linear.List

build : Int -> LList (!* Int) -@ LList (!* Int)
build n acc = if n <= 0 then acc else build (n - 1) (MkBang n :: acc)

bumpOrTail : Bool -> LList (!* Int) -@ LList (!* Int)
bumpOrTail _ [] = []
bumpOrTail b (MkBang x :: xs) = if b then MkBang (x + 1) :: bumpOrTail b xs else xs

bumpOwned : LList (!* Int) -> LList (!* Int)
bumpOwned [] = []
bumpOwned (MkBang x :: xs) = MkBang (x + 10) :: bumpOwned xs

sumL : Int -> LList (!* Int) -@ !* Int
sumL acc [] = MkBang acc
sumL acc (MkBang x :: xs) = sumL (acc + x) xs

main : IO ()
main = do
  c <- getChar
  let n = cast (ord c - ord '0')
  let ys = bumpOrTail (c > '4') (build n [])
  let MkBang owned = sumL 0 (bumpOwned ys)
  let MkBang plain = sumL 0 ys
  printLn (owned, plain)
