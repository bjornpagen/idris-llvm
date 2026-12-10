module Main

-- A Fin of six made of the line read, retyped to a Fin of one by a premise
-- a lemma Idris cannot prove terminating gives, and matched: Idris's
-- coverage leaves the match one case, FZ, since a Fin of one holds no
-- successor. An empty line gives FZ, which prints; a line of one character
-- gives the successor, a value the premise said cannot be, so the run ends
-- in the premise's crash where the match meets it.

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
  let v = replace {p = Fin} (claim 6 1) (f6 (length line))
  case v of
    FZ => putStrLn "zero"
