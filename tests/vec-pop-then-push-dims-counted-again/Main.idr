-- case: ab	ab\n	[Just "ab-3", Just "ab-4"]\n(4, 4)\n(5, 8)\n(9, 12)\n["ab-1", "ab-2", "ab-5", "ab-6", "ab-7"]\n
-- case: no-input		[Just "-3", Just "-4"]\n(4, 4)\n(5, 8)\n(9, 12)\n["-1", "-2", "-5", "-6", "-7"]\n
module Main

-- vec-pop-then-push with the size and the capacity kept: the pair dims
-- gives is used twice, given back as it is and read again after the
-- vector it measured is pushed past its capacity, grown and measured
-- again. So the pair is a counted value used many times, still held when
-- the vector is next used, and read after that use. The elements are
-- strings made at run time, each a cell of its own, so a reference left
-- behind would still be live at the end.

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

-- Three pushes, a pop, a push, a pop and two pushes, each element the word
-- and a number; the size and the capacity then, kept; a push past the
-- capacity, which grows the vector, and the size and the capacity after
-- it; what the pops gave, both pairs, the two added together, and the
-- elements left.
run : String -> (List (Maybe String), (Nat, Nat), (Nat, Nat), (Nat, Nat), List String)
run w = unrestricted $ withVec 0 (the String "") (\v0 =>
  let v1 = push (push (push v0 (w ++ "-1")) (w ++ "-2")) (w ++ "-3")
      x # v2 = pop v1
      v3 = push v2 (w ++ "-4")
      y # v4 = pop v3
      v5 = push (push v4 (w ++ "-5")) (w ++ "-6")
      d # v6 = dims v5
      v7 = push v6 (w ++ "-7")
      e # v8 = dims v7
      MkBang f = Vec.freeze v8
  in MkBang ([Just x, Just y], d, e, (fst d + fst e, snd d + snd e), toList f))

main : IO ()
main = do
  w <- getLine
  let (popped, d, e, both, left) = run w
  printLn popped
  printLn d
  printLn e
  printLn both
  printLn left
