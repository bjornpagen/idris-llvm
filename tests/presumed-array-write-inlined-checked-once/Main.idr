module Main

-- An array of as many ones as the line read has characters, retyped to
-- three by a premise a lemma Idris cannot prove terminating gives, and its
-- middle element written, in a function the optimizer writes into its
-- caller. The write's coordinate is checked against the array's own extent
-- where the premise is first marked; marking the caller again, once the
-- function's code is written into it, keeps that check, so the run tests
-- the bound once (mlir.expect). Two characters or more hold the write,
-- whose element prints; fewer end in the premise's crash.

import Prelude
import Array

claim : (n, m : Nat) -> n = m
claim n m = claim n m

written : Nat -> Array [<3] Int
written n = update (replace {p = \k => Array [<k] Int} (claim n 3) (fill [<n] 1)) [<1] 7

main : IO ()
main = do
  line <- getLine
  printLn (written (length line) !! [<1])
