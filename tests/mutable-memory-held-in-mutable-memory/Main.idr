-- case: none	0\n	0\n
-- case: one	1\n	100\n
-- case: three	3\n	133\n
module Main

-- Mutable memory holding mutable memory: a table of the primitives' own
-- arrays of Ints, each row made, filled and written into the table, then
-- read back through it. The table holds each row by its reference, as an
-- array holds every buffer it holds as an element, so a write gives back
-- the row its slot held and a read gives the one it holds; the row read
-- out of the table and written through is the one the table holds, which
-- the diagonal then reads. The checked runtime every program test runs on
-- ends a run that touches a freed cell, or returns with one still held. It
-- prints the sum of the diagonal of the n-by-n table whose cell (i, j) is
-- 10 i + j, its first cell written 100 through its row.

import Prelude
import Data.IOArray.Prims

readInt : IO Int
readInt = go 0
  where
    go : Int -> IO Int
    go acc = do
      c <- getChar
      if isDigit c then go (acc * 10 + cast (ord c - 48)) else pure acc

row : Int -> Int -> IO (ArrayData Int)
row n i = do
  a <- primIO (prim__newArray n 0)
  fill a 0
  pure a
  where
    fill : ArrayData Int -> Int -> IO ()
    fill a j =
      if j >= n
        then pure ()
        else do
          primIO (prim__arraySet a j (10 * i + j))
          fill a (j + 1)

table : Int -> IO (ArrayData (ArrayData Int))
table n = do
  first <- row n 0
  t <- primIO (prim__newArray n first)
  rows t 1
  pure t
  where
    rows : ArrayData (ArrayData Int) -> Int -> IO ()
    rows t i =
      if i >= n
        then pure ()
        else do
          r <- row n i
          primIO (prim__arraySet t i r)
          rows t (i + 1)

diagonal : ArrayData (ArrayData Int) -> Int -> Int -> Int -> IO Int
diagonal t n i acc =
  if i >= n
    then pure acc
    else do
      r <- primIO (prim__arrayGet t i)
      v <- primIO (prim__arrayGet r i)
      diagonal t n (i + 1) (acc + v)

main : IO ()
main = do
  n <- readInt
  if n <= 0
    then printLn 0
    else do
      t <- table n
      r <- primIO (prim__arrayGet t 0)
      primIO (prim__arraySet r 0 100)
      d <- diagonal t n 0 0
      printLn d
