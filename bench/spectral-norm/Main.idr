-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Main

-- spectral-norm (the Benchmarks Game): the largest eigenvalue of an infinite
-- matrix by ten rounds of the power method over unboxed contiguous Double
-- buffers, each row summed in index order as the C entry sums it.

import Prelude
import Data.Bits
import Data.Buffer
import Data.List

a : Int -> Int -> Double
a i j = 1.0 / cast ((((i + j) * (i + j + 1)) `shiftR` 1) + i + 1)

dotA : Buffer -> Int -> Int -> Int -> Double -> IO Double
dotA v n i j acc =
  if j >= n then pure acc
  else do
    vj <- getDouble v (j `shiftL` 3)
    dotA v n i (j + 1) (acc + a i j * vj)

dotAt : Buffer -> Int -> Int -> Int -> Double -> IO Double
dotAt v n i j acc =
  if j >= n then pure acc
  else do
    vj <- getDouble v (j `shiftL` 3)
    dotAt v n i (j + 1) (acc + a j i * vj)

mulAv : Int -> Buffer -> Buffer -> Int -> IO ()
mulAv n v out i =
  if i >= n then pure ()
  else do
    s <- dotA v n i 0 0.0
    setDouble out (i `shiftL` 3) s
    mulAv n v out (i + 1)

mulAtv : Int -> Buffer -> Buffer -> Int -> IO ()
mulAtv n v out i =
  if i >= n then pure ()
  else do
    s <- dotAt v n i 0 0.0
    setDouble out (i `shiftL` 3) s
    mulAtv n v out (i + 1)

fillBuf : Buffer -> Int -> Int -> Double -> IO ()
fillBuf b n i val =
  if i >= n then pure ()
  else do
    setDouble b (i `shiftL` 3) val
    fillBuf b n (i + 1) val

rounds : Int -> Int -> Buffer -> Buffer -> Buffer -> IO ()
rounds 0 _ _ _ _ = pure ()
rounds k n u v tmp = do
  mulAv n u tmp 0
  mulAtv n tmp v 0
  mulAv n v tmp 0
  mulAtv n tmp u 0
  rounds (k - 1) n u v tmp

dots : Int -> Buffer -> Buffer -> Int -> Double -> Double -> IO Double
dots n u v i uv vv =
  if i >= n then pure (sqrt (uv / vv))
  else do
    ui <- getDouble u (i `shiftL` 3)
    vi <- getDouble v (i `shiftL` 3)
    dots n u v (i + 1) (uv + ui * vi) (vv + vi * vi)

fixed : Nat -> Double -> String
fixed d x =
  let scale = cast {to = Int} (pow 10.0 (cast d))
      s = cast {to = Int} (x * cast scale + 0.5)
      frac = show (s `mod` scale)
  in show (s `div` scale) ++ "." ++ pack (replicate (minus d (length frac)) '0') ++ frac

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
  let bytes = n `shiftL` 3
  Just u <- newBuffer bytes | Nothing => pure ()
  Just v <- newBuffer bytes | Nothing => pure ()
  Just tmp <- newBuffer bytes | Nothing => pure ()
  fillBuf u n 0 1.0
  rounds 10 n u v tmp
  ans <- dots n u v 0 0.0 0.0
  putStrLn (fixed 9 ans)
