-- stdin: 3\n
-- expect-stdout: none\nt3\n\n
module Main

-- A record owning a linear array of no element, the array's extent read
-- through the record, which is taken apart and built again around it,
-- then both spent. The read lends the array's buffer, a part of a part of
-- the record, to read its length: the claims above it cover the buffer,
-- so the loan gives it no second reference, and the array, freed by its
-- claim, frees a buffer nothing else holds. The program links the checked
-- runtime, which ends a run at a count operation on a cell that died, so a
-- run that prints its lines is the check. No element is read: there is
-- none.
--
-- prop-programs found it at seed 11 and shrank it by its tape (zeros but
-- the 80th draw, 3, and the 84th, 1) to one scene, which this is:
--   runtests --prop-program replay '0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,1' main

import Prelude
import Array
import Data.String
import Linear.Notation

Arr : Nat -> Type
Arr n = LArray [<n] Int

-- Every slot j from `j` on written with k * 10 + j, in place.
fillFrom : Int -> (len : Nat) -> Nat -> (1 _ : Arr len) -> Arr len
fillFrom k len j arr = case checkIndex len j of
  Nothing => arr
  Just p => fillFrom k len (S j) (LArray.write arr [<p] (k * 10 + cast j))

seeded : Int -> (1 _ : Arr n) -> Arr n
seeded k arr = let [<len] # arr = LArray.shape arr in fillFrom k len 0 arr

-- The element at i, read after the extent; `none` when i is outside.
rd : Nat -> (1 _ : Arr n) -> Res String (const (Arr n))
rd i arr = let [<len] # arr = LArray.shape arr in
  case checkIndex len i of
    Nothing => "none" # arr
    Just p => let x # arr = LArray.read arr [<p] in show x # arr

-- What was said, and the elements, the array frozen and spent.
finish : List String -> (1 _ : Arr n) -> !* (List String)
finish out arr = let MkBang x = LArray.freeze arr in MkBang (out ++ [joinBy "," (map show (toList x))])

-- A tag beside the array the record owns.
data Owner : Nat -> Type where
  MkOwner : String -> (1 _ : Arr n) -> Owner n

-- A step of the owned array, the record taken apart and built again.
inOwner : ((1 _ : Arr n) -> Res String (const (Arr m))) -> (1 _ : Owner n) -> Res String (const (Owner m))
inOwner f (MkOwner t cells) = let r # cells = f cells in r # MkOwner t cells

finishOwner : List String -> (1 _ : Owner n) -> !* (List String)
finishOwner out (MkOwner t cells) = finish (out ++ [t]) cells

chain : Int -> (1 _ : Owner n) -> !* (List String)
chain k s0 =
  let r1 # s1 = inOwner (rd 0) s0
  in finishOwner [r1] s1

main : IO ()
main = do
  input <- getLine
  let k : Int = cast input
  traverse_ putStrLn (unrestricted (withArray [<0] (k * 10) (\s => chain k (MkOwner ("t" ++ show k) (seeded k s)))))
