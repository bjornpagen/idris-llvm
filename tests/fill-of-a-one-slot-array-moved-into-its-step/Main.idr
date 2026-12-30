-- stdin: 7\n
-- expect-stdout: cells: e7.0\n
module Main

-- An array of one slot filled with a string made at run time. The
-- tabulation that fills it runs its step once, as its domain of one index
-- says, so the fill moves into that step, which places it in the slot. The
-- step made a loop of one trip stays its step, run once: a loop's body
-- reads as a step run again, which would give the fill up on every trip,
-- and idris-llvm refused the program so. The program links the checked
-- runtime, which ends a run at a count operation on a cell that died or
-- where a cell is still live as main returns, so a run that prints its
-- line is the check.
--
-- It is the scene of prop-programs' seed 1, which
-- tests/fill-of-an-empty-array-given-up-past-it is, at one slot.

import Prelude
import Array
import Data.String
import Linear.Notation

%default partial

Arr : Nat -> Type
Arr n = LArray [<n] String

mk : Int -> Int -> String
mk k j = "e" ++ show k ++ "." ++ show j

fillFrom : Int -> (len : Nat) -> Nat -> (1 _ : Arr len) -> Arr len
fillFrom k len j arr = case checkIndex len j of
  Nothing => arr
  Just p => fillFrom k len (S j) (LArray.write arr [<p] (mk k (cast j)))

seeded : Int -> (1 _ : Arr n) -> Arr n
seeded k arr = let [<len] # arr = LArray.shape arr in fillFrom k len 0 arr

finish : (1 _ : Arr n) -> !* (List String)
finish arr = let MkBang x = LArray.freeze arr in MkBang ["cells: " ++ joinBy "," (toList x)]

main : IO ()
main = do
  input <- getLine
  let k : Int = cast input
  traverse_ putStrLn (unrestricted (withArray [<1] (mk k 0) (\s => finish (seeded k s))))
