-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Main

-- fasta-redux: the same three sequences as fasta, indexing a precomputed
-- residue lookup table and writing through a 64 KiB output buffer.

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

im : Int
im = 139968

lineLen : Int
lineLen = 60

bufCap : Int
bufCap = 61000

record Sym where
  constructor MkSym
  symbol : Char
  cum : Double

table : List (Char, Double) -> List Sym
table = go 0.0
  where
    go : Double -> List (Char, Double) -> List Sym
    go _ [] = []
    go acc ((c, p) :: rest) = let acc' = acc + p in MkSym c acc' :: go acc' rest

iub : List Sym
iub = table [ ('a', 0.27), ('c', 0.12), ('g', 0.12), ('t', 0.27)
            , ('B', 0.02), ('D', 0.02), ('H', 0.02), ('K', 0.02), ('M', 0.02), ('N', 0.02)
            , ('R', 0.02), ('S', 0.02), ('V', 0.02), ('W', 0.02), ('Y', 0.02) ]

homo : List Sym
homo = table [ ('a', 0.3029549426680), ('c', 0.1979883004921)
             , ('g', 0.1975473066391), ('t', 0.3015094502008) ]

pick : List Sym -> Double -> Char
pick [] _ = 'a'
pick [MkSym c _] _ = c
pick (MkSym c p :: rest) r = if r < p then c else pick rest r

alloc : Int -> IO Buffer
alloc n = do
  Just buf <- newBuffer n | Nothing => emptyBuffer
  pure buf

buildLookup : List Sym -> IO Buffer
buildLookup tbl = do
  arr <- alloc im
  fill arr 0
  pure arr
  where
    fill : Buffer -> Int -> IO ()
    fill arr s =
      if s >= im then pure ()
      else do
        setBits8 arr s (cast (ord (pick tbl (cast s / cast im))))
        fill arr (s + 1)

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

genLine : Buffer -> Buffer -> Int -> Int -> Int -> IO Int
genLine tbl out s pos rem =
  if rem <= 0 then pure s
  else do
    let s' = (s * 3877 + 29573) `mod` im
    c <- getBits8 tbl s'
    setBits8 out pos c
    genLine tbl out s' (pos + 1) (rem - 1)

randomFasta : Buffer -> Buffer -> Int -> Int -> Int -> IO Int
randomFasta tbl out seed n pos =
  if n <= 0
    then do
      flushOut out pos
      pure seed
    else if pos + 61 > bufCap
      then do
        flushOut out pos
        randomFasta tbl out seed n 0
      else do
        let m = if n < lineLen then n else lineLen
        seed' <- genLine tbl out seed pos m
        setBits8 out (pos + m) 10
        randomFasta tbl out seed' (n - m) (pos + m + 1)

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
  iubTbl <- buildLookup iub
  homoTbl <- buildLookup homo
  out <- alloc bufCap
  putStrLn ">ONE Homo sapiens alu"
  repeatFasta alu out 0 (n * 2) 0
  putStrLn ">TWO IUB ambiguity codes"
  s <- randomFasta iubTbl out 42 (n * 3) 0
  putStrLn ">THREE Homo sapiens frequency"
  _ <- randomFasta homoTbl out s (n * 5) 0
  pure ()
