-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Main

-- The longest Collatz sequence starting below n: integer division in loops.

import Prelude


steps : Int -> Int -> Int
steps 1 acc = acc
steps m acc = steps (if m `mod` 2 == 0 then m `div` 2 else 3 * m + 1) (acc + 1)

longest : Int -> Int -> Int -> Int -> Int
longest n i best at =
  if i >= n then at
  else let s = steps i 0 in
       if s > best then longest n (i + 1) s i else longest n (i + 1) best at

readInt : Int -> IO Int
readInt a = do c <- getChar; if isDigit c then readInt (a * 10 + cast (ord c - 48)) else pure a

main : IO ()
main = do
  n <- readInt 0
  printLn (longest n 1 0 1)
