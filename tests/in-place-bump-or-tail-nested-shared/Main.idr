-- expect: uniqueness, line 33
-- message: bumpOrTailNested
module Main

import Prelude
import Linear.Notation
import Linear.List

-- Two-level nested conditional where one leaf returns xs directly while
-- another rebuilds Cons; passing a shared list must be refused.

build : Int -> LList (!* Int) -@ LList (!* Int)
build n acc = if n <= 0 then acc else build (n - 1) (MkBang n :: acc)

bumpOrTailNested : Bool -> Bool -> LList (!* Int) -@ LList (!* Int)
bumpOrTailNested b1 b2 [] = []
bumpOrTailNested b1 b2 (MkBang x :: xs) =
  if b1
    then if b2
           then MkBang (x + 2) :: bumpOrTailNested b1 b2 xs
           else xs
    else MkBang x :: xs

sumL : Int -> LList (!* Int) -@ !* Int
sumL acc [] = MkBang acc
sumL acc (MkBang x :: xs) = sumL (acc + x) xs

main : IO ()
main = do
  c1 <- getChar
  c2 <- getChar
  let xs = build 5 []
  let MkBang bumped = sumL 0 (bumpOrTailNested (c1 > '0') (c2 > '0') xs)
  let MkBang plain = sumL 0 xs
  printLn (bumped, plain)
