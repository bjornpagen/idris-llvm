-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Main

-- Ackermann's function: deep recursion that is not a tail call, with a
-- recursion depth in the thousands.

import Prelude

ack : Int -> Int -> Int
ack 0 n = n + 1
ack m 0 = ack (m - 1) 1
ack m n = ack (m - 1) (ack m (n - 1))

readInt : Int -> IO Int
readInt a = do c <- getChar; if isDigit c then readInt (a * 10 + cast (ord c - 48)) else pure a

main : IO ()
main = do
  n <- readInt 0
  printLn (ack 3 n)
