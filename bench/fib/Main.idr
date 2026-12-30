-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Main

-- Doubly recursive Fibonacci: calls and returns, no loops.

import Prelude


fib : Int -> Int
fib n = if n < 2 then n else fib (n - 1) + fib (n - 2)

readInt : Int -> IO Int
readInt a = do c <- getChar; if isDigit c then readInt (a * 10 + cast (ord c - 48)) else pure a

main : IO ()
main = do
  n <- readInt 0
  printLn (fib n)
