-- case: ab	ab\n	["ab", "ab!"]\n
-- case: x	x\n	["x!"]\n
module Main

-- The last of a linear array's words gets "!" after it: the word is read
-- out of its slot and the longer one written back over it. The array's
-- size is the type's index, which its holder matches as a successor, so
-- the read stands in a case whose other case cannot happen and the write
-- in what the let after the read continues with. The words printed are
-- the line once per character, the last one shouted.

import Prelude
import Array
import Control.Relation
import Data.Nat
import Linear.Notation

||| Words in a linear array of as many slots, their count held beside it
||| as the type's index.
data Words : Nat -> Type where
  MkWords : (n : Nat) -> (1 slots : LArray [<n] String) -> Words n

||| The words with "!" after the last one, there being a last one.
shoutLast : (1 _ : Words (S n)) -> Words (S n)
shoutLast (MkWords (S k) slots) =
  let w # slots = LArray.read slots [<natToFinLT k {prf = reflexive}] in
  MkWords (S k) (LArray.write slots [<natToFinLT k {prf = reflexive}] (w ++ "!"))

||| The line once per character, the last one shouted; none for an empty
||| line.
run : String -> List String
run line = case length line of
  Z => []
  S k => unrestricted $ withArray [<S k] line (\slots =>
           let MkWords _ slots = shoutLast (MkWords (S k) slots)
               MkBang frozen = LArray.freeze slots
           in MkBang (toList frozen))

main : IO ()
main = do
  line <- getLine
  printLn (run line)
