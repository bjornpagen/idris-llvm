-- stdin: ab\n
-- expect-stdout: (3, 4)\n["ab-1", "ab-2", "ab-3"]\n
module Main

-- A growable linear vector read for its size and its capacity, which gives
-- it back, is then frozen. The vector is an owner whose one use after the
-- reads is the freeze that spends it, and the buffer its capacity is read
-- from is a part of it: the part must not become a second reference to
-- storage the vector's own drop frees by its claim. The checked runtime
-- ends the run at a release whose cell is referenced elsewhere, so a
-- reference kept to the buffer would end it here, however the output reads.

import Prelude
import Linear.Notation
import Array
import Data.Singleton
import Linear.Vec

-- The size and the capacity, with the vector given back.
dims : (1 _ : Vec n String) -> Res (Nat, Nat) (const (Vec n String))
dims a = let Val s # a1 = size a
             c # a2 = capacity a1
         in (s, c) # a2

-- Three pushes, the vector's dims, and the elements.
run : String -> ((Nat, Nat), List String)
run w = unrestricted $ withVec 0 (the String "") (\v0 =>
  let v1 = push (push (push v0 (w ++ "-1")) (w ++ "-2")) (w ++ "-3")
      d # v2 = dims v1
      MkBang f = Vec.freeze v2
  in MkBang (d, toList f))

main : IO ()
main = do
  w <- getLine
  let (d, xs) = run w
  printLn d
  printLn xs
