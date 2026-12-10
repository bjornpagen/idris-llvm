module Main

-- A closure that gives a Fin of six, retyped to one that gives a Fin of
-- one by a premise a lemma Idris cannot prove terminating gives, applied,
-- and what it gives matched at the one case a Fin of one has, FZ. What an
-- apply of a presumed closure gives is presumed in turn: an empty line
-- gives FZ, which prints; a line of one character gives the successor, so
-- the run ends in the premise's crash where the match meets it.

import Prelude
import Data.Fin

claim : (n, m : Nat) -> n = m
claim n m = claim n m

f6 : Nat -> Fin 6
f6 Z = FZ
f6 (S _) = FS FZ

covering
main : IO ()
main = do
  line <- getLine
  let g = replace {p = \n => Nat -> Fin n} (claim 6 1) f6
  case g (length line) of
    FZ => putStrLn "zero"
