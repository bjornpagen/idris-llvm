-- case: 0	0	[]\n
-- case: 5	5	[5, 3, 1]\n
-- case: 6	6	[6, 4, 2]\n
-- Recursion on a natural through its accessibility under `<`, which Idris
-- erases (base's `Control.WellFounded`). Each step takes the proof apart by
-- its one constructor, `Access`, whose binders are of the sorts the
-- instance `Accessible LT n` gives them, the accessed value a natural, which
-- the clause's successor refines. Each step takes off two, so the naturals
-- the steps start at from n are n, n - 2, and so on while one is left.
module Main

import Prelude
import Control.WellFounded
import Data.Nat

steps : (n : Nat) -> (0 _ : Accessible LT n) -> List Nat
steps Z _ = []
steps (S Z) _ = [1]
steps (S (S k)) (Access rec) = S (S k) :: steps k (rec k (LTESucc (lteSuccRight reflexive)))

main : IO ()
main = do
  line <- getLine
  let n = integerToNat (cast line)
  printLn (steps n (wellFounded n))
