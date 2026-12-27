-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Native QTT reference for the packed gather and projection. Double is
||| the source arithmetic here. The strict binary32 device workload checks
||| its separate rounding and storage contract at every intermediate step.
module GemmaGather

import Concurrent.Shard
import Data.Bits
import Data.Fin
import Data.Buffer
import Data.Fin.Properties
import Control.WellFounded
import Data.List
import Data.Nat
import ValidatedIndices

%default total

-- 1. Pure-ALU Register NVFP4 E2M1 Decoder (Zero LUT, Exact Signed Zeros)

||| Compute `2 * |decode_e2m1(nib)|` as an exact `Bits32` integer in
||| `{0, 1, 2, 3, 4, 6, 8, 12}` using pure bitwise ALU (zero branches, zero LUT).
public export
decodeE2M1TwiceMag : Bits32 -> Bits32
decodeE2M1TwiceMag nib =
  let mag    : Bits32 = prim__and_Bits32 nib 7
      e      : Bits32 = prim__shr_Bits32 mag 1
      m      : Bits32 = prim__and_Bits32 mag 1
      hasExp : Bits32 = prim__and_Bits32 (prim__or_Bits32 e (prim__shr_Bits32 e 1)) 1
      mant   : Bits32 = prim__or_Bits32 (prim__shl_Bits32 hasExp 1) m
      sh     : Bits32 = e - hasExp
  in prim__shl_Bits32 mant sh

||| Machine-checked exactness proof for all 16 4-bit E2M1 codes (`0..15`).
public export
e2m1ExpectedTwiceMag : Fin 16 -> Bits32
e2m1ExpectedTwiceMag 0  = 0
e2m1ExpectedTwiceMag 1  = 1
e2m1ExpectedTwiceMag 2  = 2
e2m1ExpectedTwiceMag 3  = 3
e2m1ExpectedTwiceMag 4  = 4
e2m1ExpectedTwiceMag 5  = 6
e2m1ExpectedTwiceMag 6  = 8
e2m1ExpectedTwiceMag 7  = 12
e2m1ExpectedTwiceMag 8  = 0
e2m1ExpectedTwiceMag 9  = 1
e2m1ExpectedTwiceMag 10 = 2
e2m1ExpectedTwiceMag 11 = 3
e2m1ExpectedTwiceMag 12 = 4
e2m1ExpectedTwiceMag 13 = 6
e2m1ExpectedTwiceMag 14 = 8
e2m1ExpectedTwiceMag 15 = 12

public export
0 e2m1TwiceMagExact : (c : Fin 16) -> decodeE2M1TwiceMag (cast (finToNat c)) = e2m1ExpectedTwiceMag c
e2m1TwiceMagExact 0  = Refl
e2m1TwiceMagExact 1  = Refl
e2m1TwiceMagExact 2  = Refl
e2m1TwiceMagExact 3  = Refl
e2m1TwiceMagExact 4  = Refl
e2m1TwiceMagExact 5  = Refl
e2m1TwiceMagExact 6  = Refl
e2m1TwiceMagExact 7  = Refl
e2m1TwiceMagExact 8  = Refl
e2m1TwiceMagExact 9  = Refl
e2m1TwiceMagExact 10 = Refl
e2m1TwiceMagExact 11 = Refl
e2m1TwiceMagExact 12 = Refl
e2m1TwiceMagExact 13 = Refl
e2m1TwiceMagExact 14 = Refl
e2m1TwiceMagExact 15 = Refl

||| Decode one 4-bit NVFP4 E2M1 nibble (`0..15`) in registers to exact IEEE-754
||| floating point, preserving `-0.0` on code `8` and `+0.0` on code `0`.
export
decodeE2M1 : Bits32 -> Double
decodeE2M1 nib =
  let twice  : Bits32 = decodeE2M1TwiceMag nib
      valMag : Double = cast twice * 0.5
  in if prim__and_Bits32 nib 8 /= 0 then negate valMag else valMag

-- 2. Fused Quantized Row Gather + Projection Slice Kernel (Zero [M, H] Temp)

dotWordFused : Bits32 -> Double -> Bits32 -> Double -> Double
dotWordFused wWord ws pWord ps =
  let p0 = (decodeE2M1 (prim__and_Bits32 wWord 15) * ws) * (decodeE2M1 (prim__and_Bits32 pWord 15) * ps)
      p1 = (decodeE2M1 (prim__and_Bits32 (prim__shr_Bits32 wWord 4)  15) * ws) * (decodeE2M1 (prim__and_Bits32 (prim__shr_Bits32 pWord 4)  15) * ps)
      p2 = (decodeE2M1 (prim__and_Bits32 (prim__shr_Bits32 wWord 8)  15) * ws) * (decodeE2M1 (prim__and_Bits32 (prim__shr_Bits32 pWord 8)  15) * ps)
      p3 = (decodeE2M1 (prim__and_Bits32 (prim__shr_Bits32 wWord 12) 15) * ws) * (decodeE2M1 (prim__and_Bits32 (prim__shr_Bits32 pWord 12) 15) * ps)
      p4 = (decodeE2M1 (prim__and_Bits32 (prim__shr_Bits32 wWord 16) 15) * ws) * (decodeE2M1 (prim__and_Bits32 (prim__shr_Bits32 pWord 16) 15) * ps)
      p5 = (decodeE2M1 (prim__and_Bits32 (prim__shr_Bits32 wWord 20) 15) * ws) * (decodeE2M1 (prim__and_Bits32 (prim__shr_Bits32 pWord 20) 15) * ps)
      p6 = (decodeE2M1 (prim__and_Bits32 (prim__shr_Bits32 wWord 24) 15) * ws) * (decodeE2M1 (prim__and_Bits32 (prim__shr_Bits32 pWord 24) 15) * ps)
      p7 = (decodeE2M1 (prim__and_Bits32 (prim__shr_Bits32 wWord 28) 15) * ws) * (decodeE2M1 (prim__and_Bits32 (prim__shr_Bits32 pWord 28) 15) * ps)
  in ((p0 + p1) + (p2 + p3)) + ((p4 + p5) + (p6 + p7))

-- Static Fin selects a machine counter for each contiguous tile. Only
-- termination mentions Nat. Large matrices consume multiple such tiles.
Count : Type
Count = Fin 257

0 smaller : (n : Fin k) -> LT (finToNat (weaken n)) (S (finToNat n))
smaller n = rewrite finToNatWeakenNeutral {n} in reflexive

-- Even an empty reduction runs once: all output columns receive +0.0.
tiles : Nat -> (Int -> Count -> IO Bool) -> IO Bool
tiles extent emit = go (extent `div` 256) 0 extent
  where
    go : Nat -> Int -> Nat -> IO Bool
    go remaining first len = do
      Just size <- pure (natToFin (min 256 len) 257) | Nothing => pure False
      True <- emit first size | False => pure False
      case remaining of
        Z => pure True
        S n => if len <= 256 then pure True else go n (first + 256) (minus len 256)

-- A single borrowed row projection feeds the fused and independent routes.
-- All outputs remain rooted for the lifetime of each kernel.
record Slice (0 vocab, m : Nat) where
  constructor Checked
  row, src, cols, words, blocks : Int
  fused, scratch, ref : Buffer

fits : Int -> Int -> Int -> Bool
fits i len bytes = i >= 0 && i <= len && bytes <= len - i

write : Buffer -> Int -> Double -> PrimIO Bool
write buf i val w =
  let MkIORes len w1 = toPrim (rawSize buf) w in
  if fits i len 8
    then let MkIORes _ w2 = toPrim (setDouble buf i val) w1 in MkIORes True w2
    else MkIORes False w1

-- Carry the output location through the reduction. A failed read returns
-- False and cannot be mistaken for a numeric zero or a completed dot.
dotPacked : Buffer -> Buffer -> Buffer -> Buffer -> Slice v m ->
            Int -> Int -> Int -> Int -> Int -> Int ->
            (left : Count) -> (0 _ : Accessible LT (finToNat left)) -> Double -> PrimIO Bool
dotPacked _ _ _ _ y _ _ _ _ dst _ FZ _ acc w = write y.fused dst acc w
dotPacked x xs p ps y a b c d dst i (FS k) (Access rec) acc w =
  let MkIORes lx w1 = toPrim (rawSize x) w
      MkIORes ls w2 = toPrim (rawSize xs) w1
      MkIORes lp w3 = toPrim (rawSize p) w2
      MkIORes lt w4 = toPrim (rawSize ps) w3
      wi = i * 4
      si = prim__shr_Int i 1 * 8
  in if fits (a+wi) lx 4 && fits (b+si) ls 8 && fits (c+wi) lp 4 && fits (d+si) lt 8
    then let MkIORes word w5 = toPrim (getBits32 x (a+wi)) w4
             MkIORes sx w6 = toPrim (getDouble xs (b+si)) w5
             MkIORes proj w7 = toPrim (getBits32 p (c+wi)) w6
             MkIORes sp w8 = toPrim (getDouble ps (d+si)) w7
         in dotPacked x xs p ps y a b c d dst (i+1) (weaken k) (rec _ (smaller k))
                      (acc + dotWordFused word sx proj sp) w8
    else MkIORes False w4

-- A continuation tile resumes exactly the previous accumulator. A finite
-- non-empty dot starts at -0.0 to preserve a negative zero throughout.
initial : Buffer -> Int -> Int -> Int -> PrimIO Double
initial output dst base count w = if base == 0
  then MkIORes (if count == 0 then 0.0 else negate 0.0) w
  else toPrim (getDouble output dst) w

gemmaGatherProjSlicePrim : Buffer -> Buffer -> Buffer -> Buffer -> Slice v m -> Int -> Count ->
                           Int -> (left : Count) -> (0 _ : Accessible LT (finToNat left)) -> PrimIO Bool
gemmaGatherProjSlicePrim _ _ _ _ _ _ _ _ FZ _ w = MkIORes True w
gemmaGatherProjSlicePrim x xs p ps y base width col (FS k) (Access rec) w =
  let dst = (y.row*y.cols+col)*8
      MkIORes len w1 = toPrim (rawSize y.fused) w
  in if not (fits dst len 8) then MkIORes False w1 else
    let MkIORes seed w2 = initial y.fused dst base y.words w1
        MkIORes ok w3 = dotPacked x xs p ps y (y.src*y.words*4) (y.src*y.blocks*8)
                          (col*y.words*4) (col*y.blocks*8) dst base width (wellFounded _) seed w2
    in if ok then gemmaGatherProjSlicePrim x xs p ps y base width (col+1) (weaken k) (rec _ (smaller k)) w3
             else MkIORes False w3

gemmaDequantGatherSlicePrim : Buffer -> Buffer -> Slice v m -> Int ->
              (left : Count) -> (0 _ : Accessible LT (finToNat left)) -> PrimIO Bool
gemmaDequantGatherSlicePrim _ _ _ _ FZ _ w = MkIORes True w
gemmaDequantGatherSlicePrim x xs tmp i (FS k) (Access rec) w =
  let MkIORes lx w1 = toPrim (rawSize x) w
      MkIORes ls w2 = toPrim (rawSize xs) w1
      MkIORes lt w3 = toPrim (rawSize tmp.scratch) w2
      wi = (tmp.src*tmp.words+i)*4
      si = (tmp.src*tmp.blocks+prim__shr_Int i 1)*8
      t  = (tmp.row*tmp.words+i)*64
  in if fits wi lx 4 && fits si ls 8 && fits t lt 64
    then let MkIORes word w4 = toPrim (getBits32 x wi) w3
             MkIORes sx w5 = toPrim (getDouble xs si) w4
             val = \s => decodeE2M1 (prim__and_Bits32 (prim__shr_Bits32 word s) 15) * sx
             MkIORes _ w6 = toPrim (setDouble tmp.scratch t (val 0)) w5
             MkIORes _ w7 = toPrim (setDouble tmp.scratch (t+8) (val 4)) w6
             MkIORes _ w8 = toPrim (setDouble tmp.scratch (t+16) (val 8)) w7
             MkIORes _ w9 = toPrim (setDouble tmp.scratch (t+24) (val 12)) w8
             MkIORes _ wa = toPrim (setDouble tmp.scratch (t+32) (val 16)) w9
             MkIORes _ wb = toPrim (setDouble tmp.scratch (t+40) (val 20)) wa
             MkIORes _ wc = toPrim (setDouble tmp.scratch (t+48) (val 24)) wb
             MkIORes _ wd = toPrim (setDouble tmp.scratch (t+56) (val 28)) wc
         in gemmaDequantGatherSlicePrim x xs tmp (i+1) (weaken k) (rec _ (smaller k)) wd
    else MkIORes False w3

dotUnpacked : Buffer -> Buffer -> Buffer -> Slice v m -> Int -> Int -> Int -> Int -> Int ->
              (left : Count) -> (0 _ : Accessible LT (finToNat left)) -> Double -> PrimIO Bool
dotUnpacked _ _ _ y _ _ _ dst _ FZ _ acc w = write y.ref dst acc w
dotUnpacked tmp p ps y a c d dst i (FS k) (Access rec) acc w =
  let MkIORes lt w1 = toPrim (rawSize tmp) w
      MkIORes lp w2 = toPrim (rawSize p) w1
      MkIORes ls w3 = toPrim (rawSize ps) w2
      t  = a + i * 64
      wi = c + i * 4
      si = d + prim__shr_Int i 1 * 8
  in if fits t lt 64 && fits wi lp 4 && fits si ls 8
    then let MkIORes proj w4 = toPrim (getBits32 p wi) w3
             MkIORes sp w5 = toPrim (getDouble ps si) w4
             MkIORes w0 w6 = toPrim (getDouble tmp t) w5
             MkIORes w1v w7 = toPrim (getDouble tmp (t+8)) w6
             MkIORes w2v w8 = toPrim (getDouble tmp (t+16)) w7
             MkIORes w3v w9 = toPrim (getDouble tmp (t+24)) w8
             MkIORes w4v wa = toPrim (getDouble tmp (t+32)) w9
             MkIORes w5v wb = toPrim (getDouble tmp (t+40)) wa
             MkIORes w6v wc = toPrim (getDouble tmp (t+48)) wb
             MkIORes w7v wd = toPrim (getDouble tmp (t+56)) wc
             f = \x,s => x * (decodeE2M1 (prim__and_Bits32 (prim__shr_Bits32 proj s) 15) * sp)
             v = ((f w0 0 + f w1v 4) + (f w2v 8 + f w3v 12)) + ((f w4v 16 + f w5v 20) + (f w6v 24 + f w7v 28))
         in dotUnpacked tmp p ps y a c d dst (i+1) (weaken k) (rec _ (smaller k)) (acc + v) wd
    else MkIORes False w3

gemmaProjectFromTempSlicePrim : Buffer -> Buffer -> Slice v m -> Int -> Count ->
                           Int -> (left : Count) -> (0 _ : Accessible LT (finToNat left)) -> PrimIO Bool
gemmaProjectFromTempSlicePrim _ _ _ _ _ _ FZ _ w = MkIORes True w
gemmaProjectFromTempSlicePrim p ps y base width col (FS k) (Access rec) w =
  let dst = (y.row*y.cols+col)*8
      MkIORes len w1 = toPrim (rawSize y.ref) w
  in if not (fits dst len 8) then MkIORes False w1 else
    let MkIORes seed w2 = initial y.ref dst base y.words w1
        MkIORes ok w3 = dotUnpacked y.scratch p ps y (y.row*y.words*64)
                          (col*y.words*4) (col*y.blocks*8) dst base width (wellFounded _) seed w2
    in if ok then gemmaProjectFromTempSlicePrim p ps y base width (col+1) (weaken k) (rec _ (smaller k)) w3
             else MkIORes False w3

-- Compute byte maxima with unbounded arithmetic before narrowing. Validate
-- every backing store before the first mutation. A failed call cannot publish
-- a partial result as a completed dot.
export
compareSlice : (v, m, start, count, n, k : Nat) -> ReadOnlyIndices s v m ->
               Buffer -> Buffer -> Buffer -> Buffer -> Buffer -> Buffer -> Buffer -> IO Bool
compareSlice v m start count n k indices x xs p ps y tmp z = do
  let blocks = (k + 1) `div` 2
  if start + count > m || max m (max n k) > 9223372036854775807 then pure False else do
    True <- has x (v*k*4) | False => pure False
    True <- has xs (v*blocks*8) | False => pure False
    True <- has p (n*k*4) | False => pure False
    True <- has ps (n*blocks*8) | False => pure False
    True <- has y (m*n*8) | False => pure False
    True <- has z (m*n*8) | False => pure False
    True <- has tmp (m*k*64) | False => pure False
    rows (cast start) count (cast blocks)
  where
    has : Buffer -> Nat -> IO Bool
    has buf bytes = do
      len <- rawSize buf
      pure (len >= 0 && bytes <= cast len)

    run : Slice v m -> Int -> Count -> IO Bool
    run slice base width = do
      True <- primIO (gemmaDequantGatherSlicePrim x xs slice base width (wellFounded _)) | False => pure False
      tiles n $ \col, cols => do
        True <- primIO (gemmaGatherProjSlicePrim x xs p ps slice base width col cols (wellFounded _))
          | False => pure False
        primIO (gemmaProjectFromTempSlicePrim p ps slice base width col cols (wellFounded _))

    rows : Int -> Nat -> Int -> IO Bool
    rows _ Z _ = pure True
    rows row (S left) blocks = do
      i <- primIO (readOnlyIndexPrim indices row)
      let s = Checked {vocab=v} {m=m} row (cast i) (cast n) (cast k) blocks y tmp z
      True <- tiles k (run s) | False => pure False
      rows (row + 1) left blocks

-- 4. Standalone 2-Row Smoke Driver (Validates QTT Proof + Fused == Unfused)

checkTwoRowMain : IO ()
checkTwoRowMain = do
  -- V = 4 rows, H = 16 (nWords = 2, nBlks = 1), N = 3 output channels, M = 2 rows.
  let vRows : Nat = 4
      mRows : Nat = 2
      nCols : Nat = 3
      nWords : Nat = 2
  Just wPacked <- newBuffer 32 | Nothing => putStrLn "invalid weight bytes"
  Just wScale <- newBuffer 32 | Nothing => putStrLn "invalid weight scales"
  Just pPacked <- newBuffer 24 | Nothing => putStrLn "invalid projection bytes"
  Just pScale <- newBuffer 24 | Nothing => putStrLn "invalid projection scales"
  Just yFused <- newBuffer 48 | Nothing => putStrLn "invalid fused bytes"
  Just yUnfus <- newBuffer 48 | Nothing => putStrLn "invalid materialized bytes"
  Just tmpBuf <- newBuffer 256 | Nothing => putStrLn "invalid scratch"
  -- Populate W_packed with all 16 E2M1 codes across rows 1 and 3:
  -- row 1: codes 0..7 (0x76543210) and 8..15 (0xFEDCBA98), scale 1.5
  -- row 3: codes 8..8 (0x88888888, all -0.0) and 8..8, scale 1.0
  setBits32 wPacked 8 0x76543210
  setBits32 wPacked 12 0xFEDCBA98
  setDouble wScale 8 1.5
  setBits32 wPacked 24 0x88888888
  setBits32 wPacked 28 0x88888888
  setDouble wScale 24 1.0
  -- Populate P_packed:
  -- col 0: all +1.0 (0x22222222), scale 1.0
  -- col 1: +0.5, +1.0, +1.5, +2.0, +3.0, +4.0, +6.0, -0.5 (0x97654321), scale -0.5
  -- col 2: all +1.0 (0x22222222), scale 2.0
  setBits32 pPacked 0 0x22222222
  setBits32 pPacked 4 0x22222222
  setDouble pScale 0 1.0
  setBits32 pPacked 8 0x97654321
  setBits32 pPacked 12 0x12345678
  setDouble pScale 8 (-0.5)
  setBits32 pPacked 16 0x22222222
  setBits32 pPacked 20 0x22222222
  setDouble pScale 16 2.0
  -- First test OOB rejection: idx = [1, 4] with V = 4 must be rejected BEFORE dispatch.
  withMutableIndices mRows (\rawOob =>
    writeMutableIndex rawOob 0 1 (\raw1 =>
      writeMutableIndex raw1 1 4 (\raw2 =>
        withFrozenIndices vRows raw2
          (\inv, rawBack =>
            tapMutable rawBack
              (putStrLn ("oob_rejected max=" ++ show inv.maxObserved ++ " limit=" ++ show inv.rowLimit))
              (\rawBack1 =>
                -- Repair index 1 -> 3 using returned linear MutableIndices, then freeze!
                writeMutableIndex rawBack1 1 3 (\rawFixed =>
                  withFrozenIndices vRows rawFixed
                    (\_, rawBad =>
                      discardMutableThen rawBad (putStrLn "ERROR: valid indices unexpectedly rejected"))
                    (\snap =>
                      withFrozenReadOnly snap
                        (\_, idxBuf, _, _ =>
                          compareSlice vRows mRows 0 mRows nCols nWords idxBuf
                            wPacked wScale pPacked pScale yFused tmpBuf yUnfus)
                        (\snapBack, complete =>
                          let 1 rawEnd = thaw snapBack
                          in discardMutableThen rawEnd $ do
                            f0 <- getDouble yFused 0
                            f1 <- getDouble yFused 8
                            f2 <- getDouble yFused 16
                            f3 <- getDouble yFused 24
                            u0 <- getDouble yUnfus 0
                            u1 <- getDouble yUnfus 8
                            u2 <- getDouble yUnfus 16
                            u3 <- getDouble yUnfus 24
                            f4 <- getDouble yFused 32
                            f5 <- getDouble yFused 40
                            u4 <- getDouble yUnfus 32
                            u5 <- getDouble yUnfus 40
                            let ys = [f0,f1,f2,f3,f4,f5]
                                ok = complete && ys == [u0,u1,u2,u3,u4,u5] && ys == [0.0,-12.75,0.0,0.0,0.0,0.0]
                            putStrLn ("two_row_standalone ok=" ++ show ok
                                      ++ " y00=" ++ show f0 ++ " y01=" ++ show f1
                                      ++ " y02=" ++ show f2 ++ " y10=" ++ show f3))))))
          (\snapUnexpected =>
            discardFrozenThen snapUnexpected (putStrLn "ERROR: OOB index was not rejected")))))

-- Cross a column and reduction tile together. Distinguish lost carries, a
-- wrong scale at the ragged end, and writes outside the requested row.
checkTiles : IO Bool
checkTiles = do
  Just x <- newBuffer (257*4) | Nothing => pure False
  Just xs <- newBuffer (129*8) | Nothing => pure False
  Just p <- newBuffer (257*257*4) | Nothing => pure False
  Just ps <- newBuffer (257*129*8) | Nothing => pure False
  Just y <- newBuffer (2*257*8) | Nothing => pure False
  Just z <- newBuffer (2*257*8) | Nothing => pure False
  Just tmp <- newBuffer (2*257*64) | Nothing => pure False
  Just short <- newBuffer (257*257*4-1) | Nothing => pure False
  traverse_ (\i => do
    setBits32 x (4*i) 0x22222222
    traverse_ (\j => setBits32 p ((i*257+j)*4) 0x22222222) [0..256]
    traverse_ (\j => setDouble ps ((i*129+j)*8) (if i == 256 then 3.0 else 1.0)) [0..128]) [0..256]
  traverse_ (\i => setDouble xs (8*i) (if i == 128 then 2.0 else 1.0)) [0..128]
  setDouble y 0 99.0
  setDouble y (257*8) 21.0
  withMutableIndices 2 $ \raw =>
    withFrozenIndices 1 raw (\_, bad => discardMutableThen bad (pure False)) $ \frozen =>
      withFrozenReadOnly frozen
        (\_, idx, _, _ => do
          let run = \cols, words, projection => compareSlice 1 2 1 1 cols words idx x xs projection ps y tmp z
          False <- run 257 257 short | True => pure False
          first <- getDouble y (257*8)
          True <- run 257 257 p | False => pure False
          fused <- traverse (\i => getDouble y (8*(257+i))) [0..256]
          temp <- traverse (\i => getDouble z (8*(257+i))) [0..256]
          True <- run 257 0 p | False => pure False
          untouched <- getDouble y 0
          a <- getBits64 y (513*8)
          b <- getBits64 z (513*8)
          pure (first == 21.0 && untouched == 99.0 && a == 0 && b == 0 &&
                fused == temp && fused == replicate 256 2064.0 ++ [6192.0]))
        (\done, result => discardFrozenThen done (pure result))

-- The last home tests a real cross-worker request when width > 1.
-- No sequential answer may stand in for a refused physical operation.
probeWorkers : Nat -> IO String
probeWorkers extra = do
  result <- withPhysicalDomain extra $ \_, domain, gate =>
    atPhysicalHome domain (physicalHome domain Data.Fin.last) (close gate) OnPacked
                   (\word => dotWordFused word 1.0 0x22222222 1.0) 0x22222222
  pure $ "workers=" ++ show (S extra) ++ " " ++ case result of
    Left MissingCompilerLink => "MissingCompilerLink"
    Left Cancelled => "cancelled"
    Right answer => if answer == 8.0 then "dot=8" else "wrong dot"
    _ => "worker refused"

private
main : IO ()
main = do
  checkTwoRowMain
  ok <- checkTiles
  putStrLn ("ragged_and_empty ok=" ++ show ok)
  traverse_ (\extra => probeWorkers extra >>= putStrLn) [0,1,3,7]
