-- stdin: 7\n
-- expect-stdout: cells: \n
module Main

-- An array of no element filled with a string made at run time. The
-- tabulation that fills it goes from its start straight to its end and
-- never runs its step, so the fill, which the step would copy into each
-- slot, is given up past the tabulation. Counting gave it to the step that
-- never ran, so nothing freed it, and the loop the step became, read as a
-- step run again, gave it up on every trip, which idris-llvm refused. The
-- program links the checked runtime, which ends a run where a cell is still
-- live as main returns, so a run that prints its line is the check.
--
-- prop-programs found it at seed 1; this is that program's scene, with the
-- steps it takes from the harness's kit written here.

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
  traverse_ putStrLn (unrestricted (withArray [<0] (mk k 0) (\s => finish (seeded k s))))
