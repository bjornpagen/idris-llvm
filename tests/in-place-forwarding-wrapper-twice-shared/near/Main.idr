-- case: 0	0	0\n
-- case: 3	3	906\n
-- case: 9	9	5445\n
module Main

import Prelude
import Linear.Notation
import Linear.List

-- The refused program with a second list built for pairW to read, so its
-- first, and through wrapW bump's, is passed exclusive.

build : Int -> LList (!* Int) -@ LList (!* Int)
build n acc = if n <= 0 then acc else build (n - 1) (MkBang n :: acc)

sumW : LList (!* Int) -> Int
sumW [] = 0
sumW (MkBang x :: xs) = x + sumW xs

bump : LList (!* Int) -@ LList (!* Int)
bump [] = []
bump (MkBang x :: xs) = MkBang (x + 1) :: bump xs

wrapW : LList (!* Int) -> LList (!* Int)
wrapW xs = bump xs

sumL : Int -> LList (!* Int) -@ !* Int
sumL acc [] = MkBang acc
sumL acc (MkBang x :: xs) = sumL (acc + x) xs

pairW : LList (!* Int) -> LList (!* Int) -> Int
pairW xs ys = let MkBang s = sumL 0 (wrapW xs) in s * 100 + sumW ys

main : IO ()
main = do
  c <- getChar
  let n = cast (ord c - ord '0')
  printLn (pairW (build n []) (build n []))
