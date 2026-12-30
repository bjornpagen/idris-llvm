-- case: empty	\n	[["00", "01", "02"], ["!0", "!1", "!2"]]\n
-- case: word	x\n	[["x00", "x01", "x02"], ["x!0", "x!1", "x!2"]]\n
module Main

-- A rank-2 array of strings made at run time, an array of rows, one row
-- replaced by a row made for it while nothing else holds the array, and
-- the array read back. The new row's strings go into the slots the old
-- row's held, each old string given back as its slot is written over: so
-- every string is released once, which the checked runtime holds the run
-- to, and the array reads back with its new row in place.

import Prelude
import Array

-- Two rows of three strings, each the word and its coordinates.
grid : String -> Array [<2] (Vector 3 String)
grid w = tabulate [<2] (\[<i] => tabulate [<3] (\[<j] => w ++ show (finToNat i) ++ show (finToNat j)))

-- The row that replaces the second: the word, a mark and its column.
row : String -> Vector 3 String
row w = tabulate [<3] (\[<j] => w ++ "!" ++ show (finToNat j))

main : IO ()
main = do
  w <- getLine
  let replaced = update (grid w) [< FS FZ] (row w)
  printLn (map toList (toList replaced))
