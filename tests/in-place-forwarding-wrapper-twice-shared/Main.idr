-- expect: uniqueness, line 42
-- message: pairW
module Main

import Prelude
import Linear.Notation
import Linear.List

-- pairW hands its first list, through wrapW, to bump, which rebuilds it in
-- place, and reads its second after: each wrapper's one lasting use of the
-- first list is the call it hands it to, so the requirement that it be
-- exclusive moves out to pairW's callers. The program passes one list as
-- both, so pairW's read of its second would see the cells bump wrote: the
-- call passes the list shared, and is refused there, where the program can
-- be changed. near/ passes two lists.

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
  let xs = build (cast (ord c - ord '0')) []
  printLn (pairW xs xs)
