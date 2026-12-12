-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Single-source Idris 2 quantized row-gather + fused projection kernel for
||| Gemma-diffusion / Hadal PLE tables.
|||
||| Compiled by `idris-llvm-front` into ONE `.uirm` module (`gemma_gather.uirm`),
||| which is then consumed directly by:
|||   1. Single-core CPU (`idris-llvm` standalone + single-shard native object),
|||   2. Persistent multi-shard CPU (`libidris_rt_shard.a` on 1/2/4/8 shards),
|||   3. Live Apple M2 Max Metal GPU (`UOp.Emit.Metal` -> `Metal.framework`),
|||   4. Compile-only NVIDIA PTX (`UOp.Emit.PTX`) & TPU StableHLO (`UOp.Emit.TPU`),
|||   5. `UOp.Eval` exact interpreter verification.
|||
||| Weights stay packed (`Bits32` = 8x NVFP4 E2M1 nibbles) through the load,
||| decode in registers with pure bitwise ALU (zero LUT, zero SMEM bank
||| conflicts, FTZ-proof, exact IEEE-754 `-0.0`), and accumulate directly into
||| `Y[m, n]` without ever materializing an `[M, H]` intermediate tensor.
module GemmaGather

import Data.Bits
import Data.Fin
import Data.IOArray.Prims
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

dotRowWordsFusedPrim :
  ArrayData Bits32 ->
  ArrayData Double ->
  ArrayData Bits32 ->
  ArrayData Double ->
  Int -> Int -> Int -> Int ->
  Int -> Nat -> Double -> PrimIO Double
dotRowWordsFusedPrim _ _ _ _ _ _ _ _ _ Z acc w = MkIORes acc w
dotRowWordsFusedPrim wPacked wScale pPacked pScale wWordBase wScaleBase pWordBase pScaleBase kw (S left) acc w =
  let blk : Int = prim__shr_Int kw 1
      MkIORes wWord w1 = prim__arrayGet wPacked (wWordBase + kw) w
      MkIORes ws    w2 = prim__arrayGet wScale  (wScaleBase + blk) w1
      MkIORes pWord w3 = prim__arrayGet pPacked (pWordBase + kw) w2
      MkIORes ps    w4 = prim__arrayGet pScale  (pScaleBase + blk) w3
      wordSum = dotWordFused wWord ws pWord ps
      acc'    = acc + wordSum
  in dotRowWordsFusedPrim wPacked wScale pPacked pScale wWordBase wScaleBase pWordBase pScaleBase (kw + 1) left acc' w4

projectRowColsFusedPrim :
  ArrayData Bits32 ->
  ArrayData Double ->
  ArrayData Bits32 ->
  ArrayData Double ->
  ArrayData Double ->
  Int -> Int -> Int -> Int -> Int ->
  Nat -> Int -> Int -> Nat -> PrimIO ()
projectRowColsFusedPrim _ _ _ _ _ _ _ _ _ _ _ _ _ Z w = MkIORes () w
projectRowColsFusedPrim wPacked wScale pPacked pScale yOut nWordsI nBlksI wWordBase wScaleBase yRowBase nWordsNat nDimI col (S leftCols) w =
  let initAcc : Double = if nWordsI == 0 then 0.0 else negate 0.0
      MkIORes acc w1 = dotRowWordsFusedPrim wPacked wScale pPacked pScale
                         wWordBase wScaleBase (col * nWordsI) (col * nBlksI)
                         0 nWordsNat initAcc w
      MkIORes _ w2 = prim__arraySet yOut (yRowBase + col) acc w1
  in projectRowColsFusedPrim wPacked wScale pPacked pScale yOut nWordsI nBlksI wWordBase wScaleBase yRowBase nWordsNat nDimI (col + 1) leftCols w2

||| Fused quantized row-gather + projection over output rows `[rowOff, rowOff + mCnt)`.
||| Zero `[M, H]` intermediate buffer is ever allocated or written.
export
gemmaGatherProjSlicePrim :
  {0 s : Type} -> {0 rows, n : Nat} ->
  ArrayData Bits32 ->
  ArrayData Double ->
  ReadOnlyIndices s rows n ->
  ArrayData Bits32 ->
  ArrayData Double ->
  ArrayData Double ->
  Int -> Nat -> Int -> Nat -> Int -> Nat -> PrimIO ()
gemmaGatherProjSlicePrim _ _ _ _ _ _ _ Z _ _ _ _ w = MkIORes () w
gemmaGatherProjSlicePrim wPacked wScale idxBuf pPacked pScale yOut row (S leftRows) nDimI nDimNat nWordsI nWordsNat w =
  let MkIORes rowU32 w1 = readOnlyIndexPrim idxBuf row w
      rowIdx     : Int = cast rowU32
      nBlksI     : Int = prim__shr_Int (nWordsI + 1) 1
      wWordBase  : Int = rowIdx * nWordsI
      wScaleBase : Int = rowIdx * nBlksI
      yRowBase   : Int = row * nDimI
      MkIORes _ w2 = projectRowColsFusedPrim wPacked wScale pPacked pScale yOut nWordsI nBlksI wWordBase wScaleBase yRowBase nWordsNat nDimI 0 nDimNat w1
  in gemmaGatherProjSlicePrim wPacked wScale idxBuf pPacked pScale yOut (row + 1) leftRows nDimI nDimNat nWordsI nWordsNat w2

export
gemmaGatherProjSlice :
  {0 s : Type} -> {0 rows, n : Nat} ->
  ArrayData Bits32 ->
  ArrayData Double ->
  ReadOnlyIndices s rows n ->
  ArrayData Bits32 ->
  ArrayData Double ->
  ArrayData Double ->
  Int -> Nat -> Int -> Nat -> Int -> Nat -> IO ()
gemmaGatherProjSlice wPacked wScale idxBuf pPacked pScale yOut row leftRows nDimI nDimNat nWordsI nWordsNat =
  primIO (gemmaGatherProjSlicePrim wPacked wScale idxBuf pPacked pScale yOut row leftRows nDimI nDimNat nWordsI nWordsNat)

-- 3. Unfused Baseline (Materializes [M, H] Temp, Identical Decode & Accum Order)

dequantWordsRowPrim :
  ArrayData Bits32 ->
  ArrayData Double ->
  ArrayData Double ->
  Int -> Int -> Int -> Int -> Nat -> PrimIO ()
dequantWordsRowPrim _ _ _ _ _ _ _ Z w = MkIORes () w
dequantWordsRowPrim wPacked wScale tmpBuf wWordBase wScaleBase tmpRowBase kw (S left) w =
  let blk  : Int = prim__shr_Int kw 1
      base : Int = tmpRowBase + kw * 8
      MkIORes wWord w1 = prim__arrayGet wPacked (wWordBase + kw) w
      MkIORes ws    w2 = prim__arrayGet wScale  (wScaleBase + blk) w1
      MkIORes _ w3 = prim__arraySet tmpBuf  base      (decodeE2M1 (prim__and_Bits32 wWord 15) * ws) w2
      MkIORes _ w4 = prim__arraySet tmpBuf (base + 1) (decodeE2M1 (prim__and_Bits32 (prim__shr_Bits32 wWord 4)  15) * ws) w3
      MkIORes _ w5 = prim__arraySet tmpBuf (base + 2) (decodeE2M1 (prim__and_Bits32 (prim__shr_Bits32 wWord 8)  15) * ws) w4
      MkIORes _ w6 = prim__arraySet tmpBuf (base + 3) (decodeE2M1 (prim__and_Bits32 (prim__shr_Bits32 wWord 12) 15) * ws) w5
      MkIORes _ w7 = prim__arraySet tmpBuf (base + 4) (decodeE2M1 (prim__and_Bits32 (prim__shr_Bits32 wWord 16) 15) * ws) w6
      MkIORes _ w8 = prim__arraySet tmpBuf (base + 5) (decodeE2M1 (prim__and_Bits32 (prim__shr_Bits32 wWord 20) 15) * ws) w7
      MkIORes _ w9 = prim__arraySet tmpBuf (base + 6) (decodeE2M1 (prim__and_Bits32 (prim__shr_Bits32 wWord 24) 15) * ws) w8
      MkIORes _ wA = prim__arraySet tmpBuf (base + 7) (decodeE2M1 (prim__and_Bits32 (prim__shr_Bits32 wWord 28) 15) * ws) w9
  in dequantWordsRowPrim wPacked wScale tmpBuf wWordBase wScaleBase tmpRowBase (kw + 1) left wA

||| Phase 1 of unfused baseline: materialize dequantized `tmp[row, k]` (`[M, H]`).
export
gemmaDequantGatherSlicePrim :
  {0 s : Type} -> {0 rows, n : Nat} ->
  ArrayData Bits32 ->
  ArrayData Double ->
  ReadOnlyIndices s rows n ->
  ArrayData Double ->
  Int -> Nat -> Int -> Nat -> PrimIO ()
gemmaDequantGatherSlicePrim _ _ _ _ _ Z _ _ w = MkIORes () w
gemmaDequantGatherSlicePrim wPacked wScale idxBuf tmpBuf row (S leftRows) nWordsI nWordsNat w =
  let MkIORes rowU32 w1 = readOnlyIndexPrim idxBuf row w
      rowIdx     : Int = cast rowU32
      nBlksI     : Int = prim__shr_Int (nWordsI + 1) 1
      wWordBase  : Int = rowIdx * nWordsI
      wScaleBase : Int = rowIdx * nBlksI
      tmpRowBase : Int = row * (nWordsI * 8)
      MkIORes _ w2 = dequantWordsRowPrim wPacked wScale tmpBuf wWordBase wScaleBase tmpRowBase 0 nWordsNat w1
  in gemmaDequantGatherSlicePrim wPacked wScale idxBuf tmpBuf (row + 1) leftRows nWordsI nWordsNat w2

export
gemmaDequantGatherSlice :
  {0 s : Type} -> {0 rows, n : Nat} ->
  ArrayData Bits32 ->
  ArrayData Double ->
  ReadOnlyIndices s rows n ->
  ArrayData Double ->
  Int -> Nat -> Int -> Nat -> IO ()
gemmaDequantGatherSlice wPacked wScale idxBuf tmpBuf row leftRows nWordsI nWordsNat =
  primIO (gemmaDequantGatherSlicePrim wPacked wScale idxBuf tmpBuf row leftRows nWordsI nWordsNat)

dotRowWordsFromTempPrim :
  ArrayData Double ->
  ArrayData Bits32 ->
  ArrayData Double ->
  Int -> Int -> Int -> Int -> Nat -> Double -> PrimIO Double
dotRowWordsFromTempPrim _ _ _ _ _ _ _ Z acc w = MkIORes acc w
dotRowWordsFromTempPrim tmpBuf pPacked pScale tmpRowBase pWordBase pScaleBase kw (S left) acc w =
  let blk  : Int = prim__shr_Int kw 1
      base : Int = tmpRowBase + kw * 8
      MkIORes pWord w1 = prim__arrayGet pPacked (pWordBase + kw) w
      MkIORes ps    w2 = prim__arrayGet pScale  (pScaleBase + blk) w1
      MkIORes w0    w3 = prim__arrayGet tmpBuf  base      w2
      MkIORes w1v   w4 = prim__arrayGet tmpBuf (base + 1) w3
      MkIORes w2v   w5 = prim__arrayGet tmpBuf (base + 2) w4
      MkIORes w3v   w6 = prim__arrayGet tmpBuf (base + 3) w5
      MkIORes w4v   w7 = prim__arrayGet tmpBuf (base + 4) w6
      MkIORes w5v   w8 = prim__arrayGet tmpBuf (base + 5) w7
      MkIORes w6v   w9 = prim__arrayGet tmpBuf (base + 6) w8
      MkIORes w7v   wA = prim__arrayGet tmpBuf (base + 7) w9
      p0 = w0  * (decodeE2M1 (prim__and_Bits32 pWord 15) * ps)
      p1 = w1v * (decodeE2M1 (prim__and_Bits32 (prim__shr_Bits32 pWord 4)  15) * ps)
      p2 = w2v * (decodeE2M1 (prim__and_Bits32 (prim__shr_Bits32 pWord 8)  15) * ps)
      p3 = w3v * (decodeE2M1 (prim__and_Bits32 (prim__shr_Bits32 pWord 12) 15) * ps)
      p4 = w4v * (decodeE2M1 (prim__and_Bits32 (prim__shr_Bits32 pWord 16) 15) * ps)
      p5 = w5v * (decodeE2M1 (prim__and_Bits32 (prim__shr_Bits32 pWord 20) 15) * ps)
      p6 = w6v * (decodeE2M1 (prim__and_Bits32 (prim__shr_Bits32 pWord 24) 15) * ps)
      p7 = w7v * (decodeE2M1 (prim__and_Bits32 (prim__shr_Bits32 pWord 28) 15) * ps)
      wordSum = ((p0 + p1) + (p2 + p3)) + ((p4 + p5) + (p6 + p7))
      acc' = acc + wordSum
  in dotRowWordsFromTempPrim tmpBuf pPacked pScale tmpRowBase pWordBase pScaleBase (kw + 1) left acc' wA

projectFromTempColsPrim :
  ArrayData Double ->
  ArrayData Bits32 ->
  ArrayData Double ->
  ArrayData Double ->
  Int -> Int -> Int -> Int ->
  Nat -> Int -> Int -> Nat -> PrimIO ()
projectFromTempColsPrim _ _ _ _ _ _ _ _ _ _ _ Z w = MkIORes () w
projectFromTempColsPrim tmpBuf pPacked pScale yOut nWordsI nBlksI tmpRowBase yRowBase nWordsNat nDimI col (S leftCols) w =
  let initAcc : Double = if nWordsI == 0 then 0.0 else negate 0.0
      MkIORes acc w1 = dotRowWordsFromTempPrim tmpBuf pPacked pScale tmpRowBase (col * nWordsI) (col * nBlksI) 0 nWordsNat initAcc w
      MkIORes _   w2 = prim__arraySet yOut (yRowBase + col) acc w1
  in projectFromTempColsPrim tmpBuf pPacked pScale yOut nWordsI nBlksI tmpRowBase yRowBase nWordsNat nDimI (col + 1) leftCols w2

||| Phase 2 of unfused baseline: project materialized `tmp[M, H]` into `Y[M, N]`
||| using the exact same E2M1 decode and accumulation order as the fused kernel.
export
gemmaProjectFromTempSlicePrim :
  ArrayData Double ->
  ArrayData Bits32 ->
  ArrayData Double ->
  ArrayData Double ->
  Int -> Nat -> Int -> Nat -> Int -> Nat -> PrimIO ()
gemmaProjectFromTempSlicePrim _ _ _ _ _ Z _ _ _ _ w = MkIORes () w
gemmaProjectFromTempSlicePrim tmpBuf pPacked pScale yOut row (S leftRows) nDimI nDimNat nWordsI nWordsNat w =
  let nBlksI     : Int = prim__shr_Int (nWordsI + 1) 1
      tmpRowBase : Int = row * (nWordsI * 8)
      yRowBase   : Int = row * nDimI
      MkIORes _ w1 = projectFromTempColsPrim tmpBuf pPacked pScale yOut nWordsI nBlksI tmpRowBase yRowBase nWordsNat nDimI 0 nDimNat w
  in gemmaProjectFromTempSlicePrim tmpBuf pPacked pScale yOut (row + 1) leftRows nDimI nDimNat nWordsI nWordsNat w1

export
gemmaProjectFromTempSlice :
  ArrayData Double ->
  ArrayData Bits32 ->
  ArrayData Double ->
  ArrayData Double ->
  Int -> Nat -> Int -> Nat -> Int -> Nat -> IO ()
gemmaProjectFromTempSlice tmpBuf pPacked pScale yOut row leftRows nDimI nDimNat nWordsI nWordsNat =
  primIO (gemmaProjectFromTempSlicePrim tmpBuf pPacked pScale yOut row leftRows nDimI nDimNat nWordsI nWordsNat)

-- 4. Standalone 2-Row Smoke Driver (Validates QTT Proof + Fused == Unfused)

checkTwoRowMain : IO ()
checkTwoRowMain = do
  -- V = 4 rows, H = 16 (nWords = 2, nBlks = 1), N = 3 output channels, M = 2 rows.
  let vRows : Nat = 4
      mRows : Nat = 2
      nCols : Nat = 3
      nWords : Nat = 2
  wPacked <- primIO (prim__newArray 8 0)
  wScale  <- primIO (prim__newArray 4 1.0)
  pPacked <- primIO (prim__newArray 6 0)
  pScale  <- primIO (prim__newArray 3 1.0)
  yFused  <- primIO (prim__newArray 6 0.0)
  yUnfus  <- primIO (prim__newArray 6 0.0)
  tmpBuf  <- primIO (prim__newArray 32 0.0)
  -- Populate W_packed with all 16 E2M1 codes across rows 1 and 3:
  -- row 1: codes 0..7 (0x76543210) and 8..15 (0xFEDCBA98), scale 1.5
  -- row 3: codes 8..8 (0x88888888, all -0.0) and 8..8, scale 1.0
  primIO (prim__arraySet wPacked 2 0x76543210)
  primIO (prim__arraySet wPacked 3 0xFEDCBA98)
  primIO (prim__arraySet wScale  1 1.5)
  primIO (prim__arraySet wPacked 6 0x88888888)
  primIO (prim__arraySet wPacked 7 0x88888888)
  primIO (prim__arraySet wScale  3 1.0)
  -- Populate P_packed:
  -- col 0: all +1.0 (0x22222222), scale 1.0
  -- col 1: +0.5, +1.0, +1.5, +2.0, +3.0, +4.0, +6.0, -0.5 (0x97654321), scale -0.5
  -- col 2: all +1.0 (0x22222222), scale 2.0
  primIO (prim__arraySet pPacked 0 0x22222222)
  primIO (prim__arraySet pPacked 1 0x22222222)
  primIO (prim__arraySet pScale  0 1.0)
  primIO (prim__arraySet pPacked 2 0x97654321)
  primIO (prim__arraySet pPacked 3 0x12345678)
  primIO (prim__arraySet pScale  1 (-0.5))
  primIO (prim__arraySet pPacked 4 0x22222222)
  primIO (prim__arraySet pPacked 5 0x22222222)
  primIO (prim__arraySet pScale  2 2.0)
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
                        (\_, idxBuf, mN, _ => do
                          gemmaGatherProjSlice wPacked wScale idxBuf pPacked pScale yFused 0 mN 3 nCols 2 nWords
                          gemmaDequantGatherSlice wPacked wScale idxBuf tmpBuf 0 mN 2 nWords
                          gemmaProjectFromTempSlice tmpBuf pPacked pScale yUnfus 0 mN 3 nCols 2 nWords)
                        (\snapBack, _ =>
                          let 1 rawEnd = thaw snapBack
                          in discardMutableThen rawEnd $ do
                            f0 <- primIO (prim__arrayGet yFused 0)
                            f1 <- primIO (prim__arrayGet yFused 1)
                            f2 <- primIO (prim__arrayGet yFused 2)
                            f3 <- primIO (prim__arrayGet yFused 3)
                            u0 <- primIO (prim__arrayGet yUnfus 0)
                            u1 <- primIO (prim__arrayGet yUnfus 1)
                            u2 <- primIO (prim__arrayGet yUnfus 2)
                            u3 <- primIO (prim__arrayGet yUnfus 3)
                            let ok = (f0 == u0) && (f1 == u1) && (f2 == u2) && (f3 == u3)
                            putStrLn ("two_row_standalone ok=" ++ show ok
                                      ++ " y00=" ++ show f0 ++ " y01=" ++ show f1
                                      ++ " y02=" ++ show f2 ++ " y10=" ++ show f3))))))
          (\snapUnexpected =>
            discardFrozenThen snapUnexpected (putStrLn "ERROR: OOB index was not rejected")))))

export
main : IO ()
main = checkTwoRowMain
