-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Main

-- fasta (the Benchmarks Game): a repeated ALU sequence and two random
-- sequences drawn from cumulative probability tables scanned in order by a
-- linear congruential generator, written 60 characters to a line through a
-- 64 KiB output buffer.

import Prelude
import Data.Buffer
import Data.List
import System.File

aluStr : String
aluStr = "GGCCGGGCGCGGTGGCTCACGCCTGTAATCCCAGCACTTTGG"
      ++ "GAGGCCGAGGCGGGCGGATCACCTGAGGTCAGGAGTTCGAGA"
      ++ "CCAGCCTGGCCAACATGGTGAAACCCCGTCTCTACTAAAAAT"
      ++ "ACAAAAATTAGCCGGGCGTGGTGGCGCGCGCCTGTAATCCCA"
      ++ "GCTACTCGGGAGGCTGAGGCAGGAGAATCGCTTGAACCCGGG"
      ++ "AGGCGGAGGTTGCAGTGAGCCGAGATCGCGCCACTGCACTCC"
      ++ "AGCCTGGGCGACAGAGCGAGACTCCGTCTCAAAAA"

aluLen : Int
aluLen = 287

lineLen : Int
lineLen = 60

bufCap : Int
bufCap = 61000

alloc : Int -> IO Buffer
alloc n = do
  Just buf <- newBuffer n | Nothing => emptyBuffer
  pure buf

buildAlu : IO Buffer
buildAlu = do
  let cs = unpack (aluStr ++ aluStr)
  buf <- alloc (aluLen * 2)
  fill buf cs 0
  pure buf
  where
    fill : Buffer -> List Char -> Int -> IO ()
    fill _ [] _ = pure ()
    fill b (c :: cs) i = do
      setBits8 b i (cast (ord c))
      fill b cs (i + 1)

-- Cumulative probabilities summed in exact table order (matching main.c);
-- scanned linearly as required by the Benchmarks Game fasta specification.
iub0 : Double; iub0 = 0.27
iub1 : Double; iub1 = iub0 + 0.12
iub2 : Double; iub2 = iub1 + 0.12
iub3 : Double; iub3 = iub2 + 0.27
iub4 : Double; iub4 = iub3 + 0.02
iub5 : Double; iub5 = iub4 + 0.02
iub6 : Double; iub6 = iub5 + 0.02
iub7 : Double; iub7 = iub6 + 0.02
iub8 : Double; iub8 = iub7 + 0.02
iub9 : Double; iub9 = iub8 + 0.02
iub10 : Double; iub10 = iub9 + 0.02
iub11 : Double; iub11 = iub10 + 0.02
iub12 : Double; iub12 = iub11 + 0.02
iub13 : Double; iub13 = iub12 + 0.02

pickIub : Double -> Bits8
pickIub r =
  if r < iub0 then 97       -- 'a'
  else if r < iub1 then 99  -- 'c'
  else if r < iub2 then 103 -- 'g'
  else if r < iub3 then 116 -- 't'
  else if r < iub4 then 66  -- 'B'
  else if r < iub5 then 68  -- 'D'
  else if r < iub6 then 72  -- 'H'
  else if r < iub7 then 75  -- 'K'
  else if r < iub8 then 77  -- 'M'
  else if r < iub9 then 78  -- 'N'
  else if r < iub10 then 82 -- 'R'
  else if r < iub11 then 83 -- 'S'
  else if r < iub12 then 86 -- 'V'
  else if r < iub13 then 87 -- 'W'
  else 89                   -- 'Y'

homo0 : Double; homo0 = 0.3029549426680
homo1 : Double; homo1 = homo0 + 0.1979883004921
homo2 : Double; homo2 = homo1 + 0.1975473066391

pickHomo : Double -> Bits8
pickHomo r =
  if r < homo0 then 97       -- 'a'
  else if r < homo1 then 99  -- 'c'
  else if r < homo2 then 103 -- 'g'
  else 116                   -- 't'

flushOut : Buffer -> Int -> IO ()
flushOut out pos =
  if pos <= 0 then pure ()
  else ignore (writeBufferData stdout out 0 pos)

repeatFasta : Buffer -> Buffer -> Int -> Int -> Int -> IO ()
repeatFasta alu out k n pos =
  if n <= 0
    then flushOut out pos
    else if pos + 61 > bufCap
      then do
        flushOut out pos
        repeatFasta alu out k n 0
      else do
        let m = if n < lineLen then n else lineLen
        copyData alu k m out pos
        setBits8 out (pos + m) 10
        let k' = k + m
        let k'' = if k' >= aluLen then k' - aluLen else k'
        repeatFasta alu out k'' (n - m) (pos + m + 1)

genLineIub : Buffer -> Int -> Int -> Int -> IO Int
genLineIub out s pos rem =
  if rem <= 0 then pure s
  else do
    let s' = (s * 3877 + 29573) `mod` 139968
    setBits8 out pos (pickIub (cast s' / 139968.0))
    genLineIub out s' (pos + 1) (rem - 1)

genLineHomo : Buffer -> Int -> Int -> Int -> IO Int
genLineHomo out s pos rem =
  if rem <= 0 then pure s
  else do
    let s' = (s * 3877 + 29573) `mod` 139968
    setBits8 out pos (pickHomo (cast s' / 139968.0))
    genLineHomo out s' (pos + 1) (rem - 1)

randomIub : Buffer -> Int -> Int -> Int -> IO Int
randomIub out seed n pos =
  if n <= 0
    then do
      flushOut out pos
      pure seed
    else if pos + 61 > bufCap
      then do
        flushOut out pos
        randomIub out seed n 0
      else do
        let m = if n < lineLen then n else lineLen
        seed' <- genLineIub out seed pos m
        setBits8 out (pos + m) 10
        randomIub out seed' (n - m) (pos + m + 1)

randomHomo : Buffer -> Int -> Int -> Int -> IO Int
randomHomo out seed n pos =
  if n <= 0
    then do
      flushOut out pos
      pure seed
    else if pos + 61 > bufCap
      then do
        flushOut out pos
        randomHomo out seed n 0
      else do
        let m = if n < lineLen then n else lineLen
        seed' <- genLineHomo out seed pos m
        setBits8 out (pos + m) 10
        randomHomo out seed' (n - m) (pos + m + 1)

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
  alu <- buildAlu
  out <- alloc bufCap
  putStrLn ">ONE Homo sapiens alu"
  repeatFasta alu out 0 (n * 2) 0
  putStrLn ">TWO IUB ambiguity codes"
  s <- randomIub out 42 (n * 3) 0
  putStrLn ">THREE Homo sapiens frequency"
  _ <- randomHomo out s (n * 5) 0
  pure ()
