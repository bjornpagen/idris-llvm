-- case: 1	1	1\n3\n
-- case: 5	5	5\n7\n
module Main

-- A suspension whose value is a value array, forced twice. The first force
-- runs its label, which builds the array from the input; the cell keeps the
-- array as its buffer, and the force gives the array itself. The second
-- force reads the array back out of the cell, so both reads see the one
-- array the label built.

import Prelude
import Array

main : IO ()
main = do
  c <- getChar
  let k = cast {to = Int} (ord c - 48)
  let arr = the (Lazy (Vector 3 Int)) (Delay (fromList [k, k + 1, k + 2]))
  printLn (force arr !! [<0])
  printLn (force arr !! [<2])
