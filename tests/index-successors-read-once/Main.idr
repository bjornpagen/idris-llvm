-- case: abc	abc\n	7\n
-- case: no-input		7\n
module Main

import Prelude
import Data.Vect

-- A length that is forty successors over an application no instance
-- reduces (`double n`, n the run-time length of the input line). Each
-- index the frontend reads is read once per node of its normal form, so
-- reading this signature costs forty steps, not two to the fortieth: a
-- reading that read a successor's argument and then read it again to
-- intern the stuck term never finished. The program compiles and prints
-- the vector's first element at every length.

double : Nat -> Nat
double Z = Z
double (S k) = S (S (double k))

firstOf : {0 n : Nat} -> Vect (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (double n))))))))))))))))))))))))))))))))))))))))) Int -> Int
firstOf (x :: _) = x

main : IO ()
main = do
  line <- getLine
  let n = length line
  printLn (firstOf {n} (replicate _ 7))
