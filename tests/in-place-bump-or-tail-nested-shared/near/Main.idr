-- case: 00	00	(15, 15)\n
-- case: 10	10	(14, 15)\n
-- case: 11	11	(25, 15)\n
module Main

import Prelude
import Linear.Notation
import Linear.List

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
  let MkBang bumped = sumL 0 (bumpOrTailNested (c1 > '0') (c2 > '0') (build 5 []))
  let MkBang plain = sumL 0 (build 5 [])
  printLn (bumped, plain)
