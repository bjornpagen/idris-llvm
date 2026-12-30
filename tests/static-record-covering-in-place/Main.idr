-- case: a	a	200\n
-- case: b	b	306\n
module Main

import Prelude
import Linear.Notation
import Linear.List

-- A box holding a linear list at quantity 1 is promised its rebuild in
-- place through the list, though its own family promises nothing: so a box
-- built of constants is no shared constant. bumpBox takes it apart and
-- builds it again in its own cells, and static data standing for the box
-- would be shared, which the promise refuses. The box is built where it is
-- written, its own; the word it holds and the empty list are constants,
-- static data in its fields. The run writes the box's tag times 100 plus
-- its list's sum, after the bump.

bump : LList (!* Int) -@ LList (!* Int)
bump [] = []
bump (MkBang x :: xs) = MkBang (x + 1) :: bump xs

sumL : Int -> LList (!* Int) -@ !* Int
sumL acc [] = MkBang acc
sumL acc (MkBang x :: xs) = sumL (acc + x) xs

data Box : Type where
  MkBox : !* Int -@ LList (!* Int) -@ Box

bumpBox : Box -@ Box
bumpBox (MkBox (MkBang tag) xs) = MkBox (MkBang (tag + 1)) (bump xs)

totalOf : Box -@ !* Int
totalOf (MkBox (MkBang tag) xs) = let MkBang s = sumL 0 xs in MkBang (tag * 100 + s)

main : IO ()
main = do
  c <- getChar
  let MkBang t = totalOf (if c == 'a'
                             then bumpBox (MkBox (MkBang 1) [])
                             else bumpBox (MkBox (MkBang 2) [MkBang 5]))
  printLn t
