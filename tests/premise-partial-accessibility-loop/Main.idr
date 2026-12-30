-- expect-stdout: not taken\n
module Main

-- A recursion Idris proves ends because it descends on an erased proof of
-- accessibility, each step by a premise it is given, and both are
-- `partial` lemmas', which never return: the natural climbs, and the loop
-- runs forever. The premises its descent rests on state nothing, so the
-- function is not proved to end, and the loop, which runs only on the
-- input 9 that this test does not give, stays a loop that may never end,
-- never one a compiler may assume ends and delete.

import Prelude
import Control.WellFounded
import Data.Nat

partial
bogusAcc : (n : Nat) -> Accessible LT n
bogusAcc n = bogusAcc n

partial
climbs : (m : Nat) -> LT (S m) m
climbs m = climbs m

total
spin : (n : Nat) -> (0 step : (m : Nat) -> LT (S m) m) -> (0 _ : Accessible LT n) -> Nat
spin n step (Access rec) = spin (S n) step (rec (S n) (step n))

partial
main : IO ()
main = do
  c <- getChar
  if c == '9'
    then printLn (spin 0 climbs (bogusAcc 0))
    else putStrLn "not taken"
