-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Main

-- Partial sums of the harmonic and alternating series: a tight
-- floating-point loop of divisions, formatted to 9 decimal places so all
-- compilers print byte-identical output.

import Prelude
import Data.List

series : Int -> Int -> Double -> Double -> (Double, Double)
series i n h a =
  if i > n then (h, a)
  else let x = 1.0 / cast i in
       series (i + 1) n (h + x) (if i `mod` 2 == 0 then a - x else a + x)

fixed : Nat -> Double -> String
fixed d x =
  let neg = x < 0.0
      ax : Double = if neg then negate x else x
      scale = cast {to = Int} (pow 10.0 (cast d))
      s = cast {to = Int} (ax * cast scale + 0.5)
      frac = show (s `mod` scale)
      body = show (s `div` scale) ++ "." ++ pack (replicate (minus d (length frac)) '0') ++ frac
  in if neg then "-" ++ body else body

readInt : IO Int
readInt = go 0
  where
    go : Int -> IO Int
    go acc = do
      c <- getChar
      if isDigit c then go (acc * 10 + cast (ord c - 48)) else pure acc

main : IO ()
main = do
  n <- readInt
  let (h, a) = series 1 n 0.0 0.0
  putStrLn (fixed 9 h)
  putStrLn (fixed 9 a)
