-- expect: uniqueness, line 38
-- message: into a suspension
module Main

import Prelude
import Linear.Notation
import Linear.List

-- A list captured by a suspension whose code rebuilds it in place, and
-- read after the suspension is built: the list the suspension moves in is
-- read again, so the capture holds it shared, and the refusal is at the
-- suspension that captures it. near/ reads the list before the suspension
-- is built, so the capture is the list's last use and the suspension's
-- code rebuilds it in place.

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
  let later = Delay (bumpedSum xs)
  printLn (sumW xs)
  Force later
