module Main

-- A closure of two arguments that gives a Fin of six, retyped to give a
-- Fin of one by a premise a lemma Idris cannot prove terminating gives;
-- applied to one argument, it gives a closure, itself derived from the
-- presumption, whose application is matched at the one case a Fin of one
-- has, FZ. An empty line gives FZ, which prints; a line of one character
-- gives the successor, so the run ends in the premise's crash where the
-- match meets it.

import Prelude
import Data.Fin

claim : (n, m : Nat) -> n = m
claim n m = claim n m

f6 : Nat -> Nat -> Fin 6
f6 _ Z = FZ
f6 _ (S _) = FS FZ

covering
main : IO ()
main = do
  line <- getLine
  let g = replace {p = \n => Nat -> Nat -> Fin n} (claim 6 1) f6
      h = g 0
  case h (length line) of
    FZ => putStrLn "zero"
