-- stdin: 3\n
-- expect-stdout: w\np3:e3.0,e3.1,e3.2,e3.0\np3:e3.0,e3.1,e3.2,e3.3\n
module Main

-- A thawed array is the linear array's own: LArray.thaw gives its
-- continuation a fresh linear array of the elements, as its body's copy
-- does, so a write in place through it is a write of nothing another holds.
-- Here the array thawed is a field of a record (`Pack`) that the program
-- reads again after, so the record still holds it: the linear array the
-- step writes in place must be a copy, made where the program needs one,
-- and the record keeps its elements. prop-programs found the refusal this
-- checks (its sweep's seed 5, a thaw of a record's array through a step):
-- the linear array thawed was taken as shared, as the record's array is.
-- The record's extent is read, so no pass fixes it.

import Prelude
import Array
import Linear.Notation
import Data.String

%default partial

data Pack : Nat -> Type -> Type where
  MkPack : String -> Array [<n] e -> Pack n e

Step : Type -> Type
Step s = (1 _ : s) -> Res String (const s)

wr : Nat -> String -> Step (LArray [<n] String)
wr i v arr = let [<len] # arr = LArray.shape arr in
  case checkIndex len i of
    Nothing => "none" # arr
    Just p => "w" # LArray.write arr [<p] v

pthaw : Step (LArray [<n] String) -> Pack n String -> (String, Pack n String)
pthaw f (MkPack name x) =
  let MkBang (r, y) = LArray.thaw x (\arr => finished (f arr)) in (r, MkPack name y)
  where
    finished : (1 _ : Res String (const (LArray [<n] String))) -> !* (String, Array [<n] String)
    finished (r # arr) = let MkBang y = LArray.freeze arr in MkBang (r, y)

psay : Pack n String -> String
psay (MkPack name x) = name ++ ":" ++ joinBy "," (toList x)

main : IO ()
main = do
  input <- getLine
  let k : Int = cast input
      p = MkPack ("p" ++ show k) (tabulate [<cast {to = Nat} k + 1] (\i => case i of [<j] => "e" ++ show k ++ "." ++ show (finToNat j)))
      (r, q) = pthaw (wr 3 ("e" ++ show k ++ ".0")) p
  putStrLn r
  putStrLn (psay q)
  putStrLn (psay p)
