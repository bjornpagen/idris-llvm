-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Main

import Concurrent.Parallel

%default total

times : Int -> Int -> Int
times k n = k * n

scaled : Int -> List Int -> List Int
scaled k xs = mapOrdered (times k) xs

partial
positive : Int -> Int
positive x = if x < 1 then idris_crash "positive input required" else x + 1

partial
checked : List Int -> List Int
checked xs = mapOrdered positive xs

dynamic : (Int -> Int) -> List Int -> List Int
dynamic f xs = mapOrdered f xs

partial
main : IO ()
main = do
  let xs = [0..131071]
  let ys = scaled 3 xs
  let zs = scaled 2 ys
  printLn (length zs, foldl (+) 0 zs, zs == map (*6) xs)
  printLn (checked [1, 2, 3])
  printLn (dynamic (times 5) [1, 2, 3])
