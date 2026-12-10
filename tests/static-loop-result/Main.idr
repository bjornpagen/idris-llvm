module Main

import Prelude

-- A value a loop's only way out fixes is that constant where it is used.
-- countdown counts the byte read down to 1 and leaves with 5; at 0 it
-- divides by zero, a plain crash that yields nothing. Its one call
-- returns to one place, so it is a loop in main's body, whose result the
-- sparse conditional constant solve on the final bodies proves to be 5,
-- though no op of constants computes it: the list main builds of it is a
-- constructor of constants, static data, so nothing is allocated on the
-- heap though sumOf, which calls itself, takes it apart. The loop still
-- runs: a byte of 0 still crashes, before anything is written. A division
-- by zero is a case `prim__div_Int` leaves out, so countdown, and main,
-- which calls it, are partial.

partial
countdown : Int -> Int
countdown n =
  if n == 1 then 5
  else if n == 0 then prim__div_Int 1 0
  else countdown (prim__sub_Int n 1)

sumOf : List Int -> Int
sumOf [] = 0
sumOf (x :: xs) = x + sumOf xs

partial
main : IO ()
main = do
  c <- getChar
  let r = countdown (ord c)
  printLn (sumOf [r, r, 1])
