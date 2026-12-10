module Main

import Prelude
import Linear.Notation
import Linear.List

-- The case of `let MkBang bumped = ...` is a block Idris lifts out of main
-- and gives every variable in scope there: c, xs and first, which the
-- block never names, and the value it matches. A call of the block
-- evaluates each and passes it only what it names, so xs is not passed to
-- it after bump rebuilds the list, and bump is passed the list exclusive.
-- first is evaluated all the same, as every binding is: of an empty list
-- firstOf has no clause, and the program crashes there.

build : Int -> LList (!* Int) -@ LList (!* Int)
build n acc = if n <= 0 then acc else build (n - 1) (MkBang n :: acc)

bump : LList (!* Int) -@ LList (!* Int)
bump [] = []
bump (MkBang x :: xs) = MkBang (x + 1) :: bump xs

sumL : Int -> LList (!* Int) -@ !* Int
sumL acc [] = MkBang acc
sumL acc (MkBang x :: xs) = sumL (acc + x) xs

partial
firstOf : LList (!* Int) -> Int
firstOf (MkBang x :: _) = x

partial
main : IO ()
main = do
  c <- getChar
  let xs = build (cast (ord c - ord '0')) []
  let first = firstOf xs
  let MkBang bumped = sumL 0 (bump xs)
  printLn bumped
