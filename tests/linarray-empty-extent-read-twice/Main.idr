-- stdin: 3\n
-- expect-stdout: none\nnone\n\n
module Main

-- A linear array of no element whose extent is read twice before it is
-- frozen. Each read lends the array's buffer, a part of the array, to read
-- its length: the array claims the buffer, so the loan gives the buffer no
-- second reference, and the array, freed by its claim, frees a buffer
-- nothing else holds. The program links the checked runtime, which ends a
-- run at a count operation on a cell that died, so a run that prints its
-- lines is the check. No element is read: there is none.
--
-- prop-programs found it at seed 36 and shrank it by its tape (83 zeros,
-- then 2) to one scene, which this is:
--   runtests --prop-program replay '0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2' main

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

chain : Int -> (1 _ : Arr n) -> !* (List String)
chain k s0 =
  let r1 # s1 = rd 0 s0
      r2 # s2 = rd 0 s1
  in finish [r1, r2] s2

main : IO ()
main = do
  input <- getLine
  let k : Int = cast input
  traverse_ putStrLn (unrestricted (withArray [<0] (k * 10) (\s => chain k (seeded k s))))
