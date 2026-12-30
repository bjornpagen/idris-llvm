-- case: 0	0	0\n
-- case: 3	3	609\n
-- case: 9	9	4554\n
module Main

import Prelude
import Linear.Notation
import Linear.List

-- Two wrappers that take their list unrestricted and only hand it on
-- towards bump, which rebuilds it in place: outer reads the list, then
-- passes it to wrapW, which passes it to bump. Each wrapper's one lasting
-- use of the list is the call it hands the list to, every other use a read
-- that ends before it, so the list, used many times as Idris proved, is
-- shared with nothing there and claims its cells where bump's promise
-- reaches it, and the program's call, which passes a list built for it,
-- pays the promise: bump rebuilds every cell in place and tests no count.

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

finish : Int -> LList (!* Int) -@ Int
finish n ys = let MkBang s = sumL 0 ys in n * 100 + s

outer : LList (!* Int) -> Int
outer xs = let before = sumW xs in finish before (wrapW xs)

main : IO ()
main = do
  c <- getChar
  printLn (outer (build (cast (ord c - ord '0')) []))
