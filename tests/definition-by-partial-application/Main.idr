-- case: five	5\n	7\n
-- case: negative	-3\n	-1\n
module Main

import Prelude
import Data.DPair

-- `stepRun` is `step` given its first argument: its clause takes one
-- parameter, its type four, a value, a type family and a proof over it
-- among them. It is a function of its type's arity, so `main`'s call gives
-- it every argument and calls `step` in turn, never a closure. The value
-- comes from stdin.
data Runs : Int -> Int -> Int -> Type where
  Ran : (k, j : Int) -> Runs k j (k + j)

step : (k : Int) -> (j : Int) -> {0 r : Int -> Type} -> (0 lift : {v : Int} -> Runs k j v -> r v) -> Subset Int r
step k j lift = Element (k + j) (lift (Ran k j))

stepRun : (k : Int) -> (j : Int) -> {0 r : Int -> Type} -> (0 lift : {v : Int} -> Runs k j v -> r v) -> Subset Int r
stepRun k = step k

main : IO ()
main = do
  line <- getLine
  let k = cast line
  printLn (fst (stepRun {r = \v => Runs k 2 v} k 2 id))
