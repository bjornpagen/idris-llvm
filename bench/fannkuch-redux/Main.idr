-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Main

-- fannkuch-redux (the Benchmarks Game): every permutation of 0..n-1, the
-- number of prefix reversals that brings 0 to the front, the largest such
-- count and an alternating checksum, over unboxed contiguous Int buffers.

import Prelude
import Data.Bits
import Data.Buffer

iota : Buffer -> Int -> Int -> IO ()
iota arr n i =
  if i >= n then pure ()
  else do
    setInt arr (i `shiftL` 3) i
    iota arr n (i + 1)

copyInts : Buffer -> Buffer -> Int -> Int -> IO ()
copyInts src dst n i =
  if i >= n then pure ()
  else do
    v <- getInt src (i `shiftL` 3)
    setInt dst (i `shiftL` 3) v
    copyInts src dst n (i + 1)

rev : Buffer -> Int -> Int -> IO ()
rev p i j =
  if i >= j then pure ()
  else do
    a <- getInt p (i `shiftL` 3)
    b <- getInt p (j `shiftL` 3)
    setInt p (i `shiftL` 3) b
    setInt p (j `shiftL` 3) a
    rev p (i + 1) (j - 1)

flips : Buffer -> Int -> IO Int
flips p k = do
  h <- getInt p 0
  if h == 0
    then pure k
    else do
      rev p 0 h
      flips p (k + 1)

shift : Buffer -> Int -> Int -> IO ()
shift p r i =
  if i >= r then pure ()
  else do
    v <- getInt p ((i + 1) `shiftL` 3)
    setInt p (i `shiftL` 3) v
    shift p r (i + 1)

rotate : Buffer -> Int -> IO ()
rotate p r = do
  p0 <- getInt p 0
  shift p r 0
  setInt p (r `shiftL` 3) p0

next : Int -> Buffer -> Buffer -> Int -> IO Int
next n perm1 count r =
  if r == n then pure (-1)
  else do
    rotate perm1 r
    c <- getInt count (r `shiftL` 3)
    let c' = c - 1
    setInt count (r `shiftL` 3) c'
    if c' > 0 then pure r else next n perm1 count (r + 1)

fillCount : Buffer -> Int -> IO ()
fillCount count r =
  if r == 1 then pure ()
  else do
    setInt count ((r - 1) `shiftL` 3) r
    fillCount count (r - 1)

loop : Int -> Buffer -> Buffer -> Buffer -> Int -> Int -> Int -> Int -> IO (Int, Int)
loop n perm1 perm count r idx checksum maxf = do
  fillCount count r
  copyInts perm1 perm n 0
  f <- flips perm 0
  let checksum' = if (idx .&. 1) == 0 then checksum + f else checksum - f
  let maxf' = if f > maxf then f else maxf
  r' <- next n perm1 count 1
  if r' < 0
    then pure (checksum', maxf')
    else loop n perm1 perm count r' (idx + 1) checksum' maxf'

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
  Just perm1 <- newBuffer bytes | Nothing => pure ()
  Just perm <- newBuffer bytes | Nothing => pure ()
  Just count <- newBuffer bytes | Nothing => pure ()
  iota perm1 n 0
  (checksum, maxf) <- loop n perm1 perm count n 0 0 0
  printLn checksum
  putStrLn ("Pfannkuchen(" ++ show n ++ ") = " ++ show maxf)
