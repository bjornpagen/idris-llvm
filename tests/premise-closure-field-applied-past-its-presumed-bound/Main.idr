module Main

-- A box holding a closure that gives a Fin of six, retyped to a box whose
-- closure gives a Fin of one by a premise a lemma Idris cannot prove
-- terminating gives; the closure read out of the box is derived from the
-- presumption, and what it gives is matched at the one case a Fin of one
-- has, FZ. An empty line gives FZ, which prints; a line of one character
-- gives the successor, so the run ends in the premise's crash where the
-- match meets it.

import Prelude
import Data.Fin

claim : (n, m : Nat) -> n = m
claim n m = claim n m

data Box : Nat -> Type where
  MkBox : (Nat -> Fin n) -> Box n

f6 : Nat -> Fin 6
f6 Z = FZ
f6 (S _) = FS FZ

covering
main : IO ()
main = do
  line <- getLine
  let MkBox g = replace {p = Box} (claim 6 1) (MkBox f6)
  case g (length line) of
    FZ => putStrLn "zero"
