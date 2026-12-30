-- case: 0	0\n	0\n
-- case: 12	12\n	48\n
-- case: 5	5\n	20\n
-- case: no-input		0\n
module Main

-- An array of records a constructor's field holds is held whole, never as
-- its columns: the field holds the array's buffer, so columns would be
-- gathered into a fresh array at every constructor and taken apart at
-- every match. Cell is a record over an index its fields do not use, and
-- Board's one field an array of Cells at Board's own index, so the type
-- the field holds names the constructor's binder and a Board of 3 holds
-- Cells of 3. Whether a data type holds an array of a record is read off
-- its declaration, which names the record's member at every application,
-- so Cells are held whole wherever a Board holds them, and corner, which
-- takes a Board apart and reads two of its Cells, builds
-- nothing. corner steps down a count read at run time, adding one
-- per step, so it stays a function of its own.

import Prelude
import Array

record Cell (n : Nat) where
  constructor MkCell
  x : Int
  y : Int

data Board : Nat -> Type where
  MkBoard : Array [<4] (Cell n) -> Board n

corner : Nat -> Board 3 -> Int
corner Z (MkBoard a) = (a !! [<0]).x + (a !! [<3]).y
corner (S k) b = 1 + corner k b

board : Int -> Board 3
board k = MkBoard (tabulate [<4] (\_ => MkCell k (k * 2)))

main : IO ()
main = do
  line <- getLine
  let k = the Int (cast line)
  printLn (corner (cast k) (board k))
