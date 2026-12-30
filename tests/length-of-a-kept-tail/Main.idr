-- case: 0	0	[(0, (1, 0)), (1, (2, 2))]\n
-- case: 3	3	[(2, (3, 3)), (4, (5, 5))]\n
module Main

import Prelude

-- The length of a part of a value read again after it: each row's tail is
-- measured twice, then the row's head is read, so the tail is the row's
-- for both walks and `len` reads it as a view, counting nothing. The tail
-- is read out of the row once for each walk, two names for one slot: what
-- is lent is decided by the row, which is read after either walk, not by
-- how many names its tail has.

len : Int -> List Int -> Int
len acc [] = acc
len acc (_ :: xs) = len (acc + 1) xs

tl : List Int -> List Int
tl [] = []
tl (_ :: xs) = xs

hd : List Int -> Int
hd [] = 0
hd (x :: _) = x

measure : List (List Int) -> List (Int, Int, Int)
measure [] = []
measure (row :: rest) = (len 0 (tl row), len 1 (tl row), hd row) :: measure rest

countdown : Int -> List Int
countdown n = if n <= 0 then [] else n :: countdown (n - 1)

main : IO ()
main = do
  c <- getChar
  let n = cast (ord c - ord '0')
  printLn (measure [countdown n, countdown (n + 2)])
