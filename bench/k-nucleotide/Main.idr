-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Main

-- k-nucleotide (the Benchmarks Game): nucleotide and fragment frequencies in
-- the third sequence of a FASTA input, counted in a dynamically resizing
-- open-addressed hash table backed by a single 16-byte interleaved Buffer
-- ([key+1, count] per slot; zero key marks empty).

import Prelude
import Data.Bits
import Data.Buffer
import Data.List
import System.File

codeOf : Bits8 -> Bits8
codeOf b = cast (((cast {to = Int} b) `shiftR` 1) .&. 3)

alloc : Int -> IO Buffer
alloc n = do
  Just buf <- newBuffer n | Nothing => emptyBuffer
  pure buf

readAll : IO (Buffer, Int)
readAll = go !(alloc 1048576) 1048576 0
  where
    go : Buffer -> Int -> Int -> IO (Buffer, Int)
    go buf cap len = do
      Right got <- readBufferData stdin buf len (cap - len)
        | Left _ => pure (buf, len)
      let len' = len + got
      if got == 0 || len' < cap then pure (buf, len') else do
        let cap' = cap * 2
        bigger <- alloc cap'
        copyData buf 0 len' bigger 0
        go bigger cap' len'

hasPrefix : Buffer -> Int -> Int -> List Bits8 -> IO Bool
hasPrefix _ _ _ [] = pure True
hasPrefix buf i end (x :: xs) =
  if i >= end then pure False
  else if !(getBits8 buf i) /= x then pure False
  else hasPrefix buf (i + 1) end xs

findThree : Buffer -> Int -> IO Int
findThree buf len = line 0 0
  where
    line : Int -> Int -> IO Int
    line i start =
      if i >= len then pure len
      else if !(getBits8 buf i) /= 10 then line (i + 1) start
      else if !(hasPrefix buf start i [62, 84, 72, 82, 69, 69]) then pure (i + 1)
      else line (i + 1) (i + 1)

codesOf : Buffer -> Int -> Int -> IO (Buffer, Int)
codesOf input len from = do
  out <- alloc (len - from)
  n <- go out from 0
  pure (out, n)
  where
    go : Buffer -> Int -> Int -> IO Int
    go out i used =
      if i >= len then pure used
      else do
        b <- getBits8 input i
        if b == 62 then pure used
          else if b == 10 then go out (i + 1) used
          else setBits8 out used (codeOf b) *> go out (i + 1) (used + 1)

pow4 : Int -> Int
pow4 k = if k <= 0 then 1 else 4 * pow4 (k - 1)

slotOf : Int -> Int -> Int
slotOf key mask =
  let h = key `xor` (key `shiftR` 17)
  in (h `xor` (h `shiftR` 7)) .&. mask

insertRehash : Buffer -> Int -> Int -> Int -> Int -> IO ()
insertRehash dst mask key1 cnt i = do
  let off = i `shiftL` 4
  k <- getInt dst off
  if k == 0 then setInt dst off key1 *> setInt dst (off + 8) cnt
    else insertRehash dst mask key1 cnt ((i + 1) .&. mask)

rehashLoop : Buffer -> Int -> Buffer -> Int -> Int -> IO ()
rehashLoop src oldCap dst newMask i =
  if i >= oldCap then pure ()
  else do
    let off = i `shiftL` 4
    k <- getInt src off
    when (k /= 0) $ do
      cnt <- getInt src (off + 8)
      insertRehash dst newMask k cnt (slotOf (k - 1) newMask)
    rehashLoop src oldCap dst newMask (i + 1)

growTable : Buffer -> Int -> IO (Buffer, Int)
growTable src oldCap = do
  let newCap = oldCap * 2
  dst <- alloc (newCap `shiftL` 4)
  rehashLoop src oldCap dst (newCap - 1) 0
  pure (dst, newCap)

bump : Buffer -> Int -> Int -> Int -> IO Int
bump tbl mask frag1 i = do
  let off = i `shiftL` 4
  k <- getInt tbl off
  if k == frag1 then do
    c <- getInt tbl (off + 8)
    setInt tbl (off + 8) (c + 1)
    pure 0
    else if k == 0 then do
      setInt tbl off frag1
      setInt tbl (off + 8) 1
      pure 1
    else bump tbl mask frag1 ((i + 1) .&. mask)

rollInit : Buffer -> Int -> Int -> Int -> IO Int
rollInit codes k i key =
  if i >= k - 1 then pure key
  else rollInit codes k (i + 1) ((key `shiftL` 2) .|. cast !(getBits8 codes i))

rollLoop : Buffer -> Int -> Buffer -> Int -> Int -> Int -> Int -> Int -> Int -> IO (Buffer, Int)
rollLoop codes len tbl cap mask used keyMask key i =
  if i >= len then pure (tbl, mask)
  else do
    b <- getBits8 codes i
    let key' = ((key `shiftL` 2) .|. cast b) .&. keyMask
    added <- bump tbl mask (key' + 1) (slotOf key' mask)
    let used' = used + added
    if used' * 2 >= cap then do
      (tbl', cap') <- growTable tbl cap
      rollLoop codes len tbl' cap' (cap' - 1) used' keyMask key' (i + 1)
      else rollLoop codes len tbl cap mask used' keyMask key' (i + 1)

tally : Buffer -> Int -> Int -> IO (Buffer, Int)
tally codes len k = do
  let initCap : Int = if k <= 2 then 32 else if k <= 4 then 512 else 8192
  tbl <- alloc (initCap `shiftL` 4)
  if len >= k
    then rollLoop codes len tbl initCap (initCap - 1) 0 (pow4 k - 1) !(rollInit codes k 0 0) (k - 1)
    else pure (tbl, initCap - 1)

found : Buffer -> Int -> Int -> IO Int
found tbl mask frag = go (slotOf frag mask)
  where
    frag1 : Int
    frag1 = frag + 1
    go : Int -> IO Int
    go i = do
      let off = i `shiftL` 4
      k <- getInt tbl off
      if k == 0 then pure 0
        else if k == frag1 then getInt tbl (off + 8)
        else go ((i + 1) .&. mask)

letter : Int -> Char
letter 0 = 'A'
letter 1 = 'C'
letter 2 = 'T'
letter _ = 'G'

name : Int -> Int -> String
name k key = pack (go k key [])
  where
    go : Int -> Int -> List Char -> List Char
    go 0 _ acc = acc
    go j rest acc = go (j - 1) (rest `shiftR` 2) (letter (rest .&. 3) :: acc)

packed : String -> Int
packed s = foldl (\key, c => key * 4 + ((ord c `shiftR` 1) .&. 3)) 0 (unpack s)

fixed : Nat -> Double -> String
fixed d x =
  let scale = cast {to = Int} (pow 10.0 (cast d))
      s = cast {to = Int} (x * cast scale + 0.5)
      frac = show (s `mod` scale)
  in show (s `div` scale) ++ "." ++ pack (replicate (minus d (length frac)) '0') ++ frac

byFrequency : (String, Int) -> (String, Int) -> Ordering
byFrequency (k1, c1) (k2, c2) = case compare c2 c1 of
  EQ => compare k1 k2
  o => o

collectFreqs : Buffer -> Int -> Int -> Int -> List (String, Int) -> IO (List (String, Int))
collectFreqs tbl mask k i acc =
  if i < 0 then pure acc
  else do
    c <- found tbl mask i
    collectFreqs tbl mask k (i - 1) ((name k i, c) :: acc)

frequencies : Buffer -> Int -> Int -> IO ()
frequencies codes len k = do
  (tbl, mask) <- tally codes len k
  xs <- collectFreqs tbl mask k (pow4 k - 1) []
  let denom = cast (len - k + 1)
  for_ (sortBy byFrequency xs) $ \(nm, c) =>
    putStrLn (nm ++ " " ++ fixed 3 (100.0 * cast c / denom))
  putStrLn ""

main : IO ()
main = do
  (input, len) <- readAll
  (codes, n) <- codesOf input len !(findThree input len)
  frequencies codes n 1
  frequencies codes n 2
  for_ ["GGT", "GGTA", "GGTATT", "GGTATTTTAATT", "GGTATTTTAATTTATAGT"] $ \frag => do
    (tbl, mask) <- tally codes n (cast (length frag))
    c <- found tbl mask (packed frag)
    putStrLn (show c ++ "\t" ++ frag)
