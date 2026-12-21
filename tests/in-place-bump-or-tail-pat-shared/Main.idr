-- expect: uniqueness, line 25
-- message: bumpOrTailPat
module Main

import Prelude
import Linear.Notation
import Linear.List

build : Int -> LList (!* Int) -@ LList (!* Int)
build n acc = if n <= 0 then acc else build (n - 1) (MkBang n :: acc)

bumpOrTailPat : Bool -> LList (!* Int) -@ LList (!* Int)
bumpOrTailPat _ [] = []
bumpOrTailPat True (MkBang x :: xs) = MkBang (x + 1) :: bumpOrTailPat True xs
bumpOrTailPat False (MkBang x :: xs) = xs

sumL : Int -> LList (!* Int) -@ !* Int
sumL acc [] = MkBang acc
sumL acc (MkBang x :: xs) = sumL (acc + x) xs

main : IO ()
main = do
  c <- getChar
  let xs = build (cast (ord c - ord '0')) []
  let MkBang bumped = sumL 0 (bumpOrTailPat (c > '4') xs)
  let MkBang plain = sumL 0 xs
  printLn (bumped, plain)
