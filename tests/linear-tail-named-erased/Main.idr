-- case: 0	0	0\n
-- case: 3	3	12\n
-- case: 5	5	30\n
-- A linear list's tail, used once at run time, is named once more at
-- quantity 0: Idris lifts the where-function `rest` with the clause's
-- pattern variables, the tail among them, erased, and the clause passes
-- the tail to it at run time too. The erased name is no value at run time,
-- so it reads nothing, and the tail's one read is its one use. A list of n
-- gives back its first element plus one and every other doubled.
module Main

import Prelude
import Linear.Notation
import Linear.List

build : Int -> LList (!* Int) -@ LList (!* Int)
build n acc = if n <= 0 then acc else build (n - 1) (MkBang n :: acc)

step : LList (!* Int) -@ LList (!* Int)
step [] = []
step (MkBang x :: xs) = MkBang (x + 1) :: rest xs
  where
    rest : LList (!* Int) -@ LList (!* Int)
    rest [] = []
    rest (MkBang y :: ys) = MkBang (y * 2) :: rest ys

sumL : Int -> LList (!* Int) -@ !* Int
sumL acc [] = MkBang acc
sumL acc (MkBang x :: xs) = sumL (acc + x) xs

main : IO ()
main = do
  c <- getChar
  let n = cast (ord c - ord '0')
  let MkBang s = sumL 0 (step (build n []))
  printLn s
