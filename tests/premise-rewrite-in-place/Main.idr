module Main

-- An empty vector rewritten to a vector of two by an equation a lemma
-- Idris cannot prove terminating gives, at a length the program fixes, so
-- its type lays it out in place, two words: the re-pack into that layout
-- relies on the vector holding two cells, which the presumption tests, and
-- the run ends with the premise's crash on the input that asks for the
-- rewritten vector; today it reads two words of no cell.

import Prelude
import Data.Vect

claim : (n, m : Nat) -> n = m
claim n m = claim n m

pairOf : Int -> Vect 2 Int
pairOf x = rewrite claim 2 0 in []

main : IO ()
main = do
  c <- getChar
  putStrLn "start"
  if c == 'y' then printLn (head (pairOf 1) + last (pairOf 2)) else putStrLn "kept"
