-- case: 0	0\n	(0, 0)\n
-- case: 3	3\n	(9, 6)\n
-- case: 6	6\n	(20, 21)\n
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
  let n = cast (ord c - ord '0')
  let MkBang bumped = sumL 0 (bumpCG 4 1 (build n []))
  let MkBang plain = sumL 0 (build n [])
  printLn (bumped, plain)
