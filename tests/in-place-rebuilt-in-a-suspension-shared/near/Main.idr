-- case: 0	0\n	0\n0\n
-- case: 3	3\n	6\n9\n
module Main

import Prelude
import Linear.Notation
import Linear.List

-- The refused program with the list read before the suspension is built:
-- the read ends before the capture, which is the list's last use, so the
-- suspension's code is given the list alone and rebuilds it in place.

build : Int -> LList (!* Int) -@ LList (!* Int)
build n acc = if n <= 0 then acc else build (n - 1) (MkBang n :: acc)

bump : LList (!* Int) -@ LList (!* Int)
bump [] = []
bump (MkBang x :: xs) = MkBang (x + 1) :: bump xs

sumL : Int -> LList (!* Int) -@ !* Int
sumL acc [] = MkBang acc
sumL acc (MkBang x :: xs) = sumL (acc + x) xs

sumW : LList (!* Int) -> Int
sumW [] = 0
sumW (MkBang x :: xs) = x + sumW xs

bumpedSum : LList (!* Int) -> IO ()
bumpedSum xs = let MkBang s = sumL 0 (bump xs) in printLn s

main : IO ()
main = do
  c <- getChar
  let xs = build (cast (ord c - ord '0')) []
  printLn (sumW xs)
  let later = Delay (bumpedSum xs)
  Force later
