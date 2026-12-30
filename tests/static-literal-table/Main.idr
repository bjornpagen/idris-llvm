-- case: a	a	469\n
-- case: b	b	477\n
module Main

import Prelude

-- A table written as a literal list is static data: a definition of no
-- argument that holds it is a constant, and every reference to it names
-- the one list the compiler built, so a walk that looks an entry up at
-- each of its steps, the steps as many as a byte read from the input
-- says, acquires no memory, however long the table and however often it
-- is named, and neither does the program. A list no promised rebuild
-- takes apart is its content alone, so nothing tells the shared cells
-- from fresh ones. The table is the first 64 digits of pi; the run writes
-- the sum of the entries at each step's count modulo 64, down from the
-- byte read.

table : List Int
table =
  [ 3, 1, 4, 1, 5, 9, 2, 6, 5, 3, 5, 8, 9, 7, 9, 3
  , 2, 3, 8, 4, 6, 2, 6, 4, 3, 3, 8, 3, 2, 7, 9, 5
  , 0, 2, 8, 8, 4, 1, 9, 7, 1, 6, 9, 3, 9, 9, 3, 7
  , 5, 1, 0, 5, 8, 2, 0, 9, 7, 4, 9, 4, 4, 5, 9, 2 ]

entry : Int -> List Int -> Int
entry _ [] = 0
entry i (x :: xs) = if i == 0 then x else entry (i - 1) xs

walk : Int -> Int -> Int
walk k acc = if k <= 0 then acc else walk (k - 1) (acc + entry (mod k 64) table)

main : IO ()
main = do
  c <- getChar
  printLn (walk (cast (ord c)) 0)
