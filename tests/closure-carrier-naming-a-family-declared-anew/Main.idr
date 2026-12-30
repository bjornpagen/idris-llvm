-- case: 0	5\n	8\n
-- case: 1	0\n	0\n
module Main

-- A closure whose function type takes a value of a family that holds a
-- function, which defunctionalization declares anew, and whose closures
-- capture nothing of that family: only the closure sum's carrier names it.

import Prelude

data A = MkA (Int -> Int)

useA : A -> Int
useA (MkA f) = f 3

choose : Int -> (A -> Int)
choose n = if n > 0 then useA else (\_ => 0)

main : IO ()
main = do
  line <- getLine
  let n = cast {to = Int} line
  printLn ((choose n) (MkA (\x => x + n)))
