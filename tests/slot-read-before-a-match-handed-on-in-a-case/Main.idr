-- case: ab	ab\n	["ab!", "ab"]\n["one", "one", "one", "ab"]\n
-- case: empty	\n	["!", "word"]\n["one", "one", "one", ""]\n
module Main

-- The first of a linear array's two words moves to the second slot and a
-- line takes its place, unless the line is empty. The word is read before
-- the match on whether the line is empty, and its slot written over in one
-- of the match's cases, so on that path what the write gives back is the
-- word, which the second slot is given. The line, then the line shouted,
-- each take the first slot in turn.
--
-- Beside them, two linear arrays of one element type: the first slot of
-- one is read, the first slot of the other written with the line, and the
-- first slot of the one read again. The write is of the other array, at
-- the same index, so both reads read what the one holds, and the line is
-- in the other alone.

import Prelude
import Array
import Data.Fin
import Linear.Notation

||| Words in a linear array of as many slots, their count held beside it
||| as the type's index.
data Words : Nat -> Type where
  MkWords : (n : Nat) -> (1 slots : LArray [<n] String) -> Words n

||| The words with the first moved to the second slot and `line` first,
||| where `line` is not empty; else as they were.
shift : String -> (1 _ : Words (S (S n))) -> Words (S (S n))
shift line (MkWords (S (S k)) slots) =
  let w # slots = LArray.read slots [<FZ] in
  if line == ""
    then MkWords (S (S k)) slots
    else let slots = LArray.write slots [<FZ] line in
         MkWords (S (S k)) (LArray.write slots [<FS FZ] w)

||| Two words, both "word" at first, after the line and then the line
||| shouted each take the first slot.
run : String -> List String
run line = unrestricted $ withArray [<2] "word" (\slots =>
  let MkWords _ slots = shift (line ++ "!") (shift line (MkWords 2 slots))
      MkBang frozen = LArray.freeze slots
  in MkBang (toList frozen))

||| The first word of one array read before and after the first slot of
||| another is given the line, then both arrays' words: one's, then the
||| other's.
apart : String -> List String
apart line = unrestricted $ withArray [<1] "one" (\ones =>
  withArray [<1] "other" (\others =>
    let before # ones = LArray.read ones [<FZ]
        others = LArray.write others [<FZ] line
        after # ones = LArray.read ones [<FZ]
        MkBang frozenOnes = LArray.freeze ones
        MkBang frozenOthers = LArray.freeze others
    in MkBang (before :: after :: toList frozenOnes ++ toList frozenOthers)))

main : IO ()
main = do
  line <- getLine
  printLn (run line)
  printLn (apart line)
