-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Main

-- reverse-complement (the Benchmarks Game): each FASTA record's sequence
-- reversed and complemented, written 60 characters to a line using copyData
-- and a reusable 64 KiB output chunk buffer.

import Prelude
import Data.Buffer
import System.File

comp : Char -> Char
comp c = case toUpper c of
  'A' => 'T'
  'C' => 'G'
  'G' => 'C'
  'T' => 'A'
  'U' => 'A'
  'M' => 'K'
  'R' => 'Y'
  'Y' => 'R'
  'K' => 'M'
  'V' => 'B'
  'H' => 'D'
  'D' => 'H'
  'B' => 'V'
  u => u

nl : Bits8
nl = 10

gt : Bits8
gt = 62

chunkCap : Int
chunkCap = 61000

alloc : Int -> IO Buffer
alloc n = do
  Just buf <- newBuffer n | Nothing => emptyBuffer
  pure buf

buildComp : IO Buffer
buildComp = do
  t <- alloc 256
  fill t 0
  pure t
  where
    fill : Buffer -> Int -> IO ()
    fill t i =
      if i >= 256 then pure ()
      else do
        setBits8 t i (cast (ord (comp (chr i))))
        fill t (i + 1)

readAll : IO (Buffer, Int)
readAll = do
  buf <- alloc 1048576
  go buf 1048576 0
  where
    go : Buffer -> Int -> Int -> IO (Buffer, Int)
    go buf cap len = do
      Right n <- readBufferData stdin buf len (cap - len)
        | Left _ => pure (buf, len)
      let len' = len + n
      if n == 0 || len' < cap
        then pure (buf, len')
        else do
          let cap' = cap * 2
          bigger <- alloc cap'
          copyData buf 0 len' bigger 0
          go bigger cap' len'

rev : Buffer -> Int -> Int -> IO ()
rev buf i j =
  if i >= j then pure ()
  else do
    a <- getBits8 buf i
    b <- getBits8 buf j
    setBits8 buf i b
    setBits8 buf j a
    rev buf (i + 1) (j - 1)

putSequence : Buffer -> Buffer -> Int -> IO ()
putSequence seq outBuf slen =
  if slen <= 0 then pure ()
  else do
    rev seq 0 (slen - 1)
    pack 0 0
  where
    pack : Int -> Int -> IO ()
    pack si oi =
      if si >= slen
        then if oi > 0 then ignore (writeBufferData stdout outBuf 0 oi) else pure ()
        else if oi + 61 > chunkCap
          then do
            ignore (writeBufferData stdout outBuf 0 oi)
            pack si 0
          else do
            let m = if slen - si < 60 then slen - si else 60
            copyData seq si m outBuf oi
            setBits8 outBuf (oi + m) nl
            pack (si + m) (oi + m + 1)

findNl : Buffer -> Int -> Int -> IO Int
findNl buf len i =
  if i >= len then pure len
  else do
    b <- getBits8 buf i
    if b == nl then pure i else findNl buf len (i + 1)

process : Buffer -> Int -> Buffer -> Buffer -> Buffer -> IO ()
process input len table seq outBuf = go 0 0
  where
    go : Int -> Int -> IO ()
    go i slen =
      if i >= len then putSequence seq outBuf slen
      else do
        b <- getBits8 input i
        if b == gt
          then do
            putSequence seq outBuf slen
            j <- findNl input len i
            ignore (writeBufferData stdout input i (j - i))
            putChar '\n'
            go (j + 1) 0
          else if b == nl
            then go (i + 1) slen
            else do
              c <- getBits8 table (cast b)
              setBits8 seq slen c
              go (i + 1) (slen + 1)

main : IO ()
main = do
  (input, len) <- readAll
  table <- buildComp
  seq <- alloc len
  outBuf <- alloc chunkCap
  process input len table seq outBuf
