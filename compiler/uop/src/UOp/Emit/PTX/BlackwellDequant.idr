-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Bit-exact NVIDIA Ampere `sm_86` register-level sub-byte dequantization:
||| - Marlin INT4 (`u4` biased `-8` -> 4x `half2`): exact 9 PTX instructions
||| - OCP MXFP4 (`E2M1` + `E8M0` -> 4x `half2`):
|||   * Shift + `lop3.b32` + fused scale `mul.rn.f16x2` (15 int + 4 FP muls, NO `.ftz`,
|||     preserving subnormal `+-0.5 * 2^-14` and `-0.0` bit-identically)
|||   * FTZ-safe zero-multiply `prmt.b32` 8-byte LUT (`LUT0 = 0x3E3C3800`,
|||     `LUT1 = 0x46444240`, low-byte-zero identity, 19 int insns, 0 FP muls)
||| - FP8 `E5M2` (2x `prmt.b32`, 0 muls) and `E4M3FN` (8 int + 2x `0x5C00` muls).
module UOp.Emit.PTX.BlackwellDequant

import Data.Bits
import Data.Vect
import UOp.Emit.PTX.Types

%default total

-- ============================================================================
-- 1. Single-Source Bit-Exact Constants & PTX Formatting Helpers
-- ============================================================================

public export
marlinMaskLo : Bits32
marlinMaskLo = 0x000F000F

public export
marlinMaskHi : Bits32
marlinMaskHi = 0x00F000F0

public export
marlinC6400 : Bits32
marlinC6400 = 0x64006400

public export
marlinC6408 : Bits32
marlinC6408 = 0x64086408

public export
marlinC2C00 : Bits32
marlinC2C00 = 0x2C002C00

public export
marlinCD480 : Bits32
marlinCD480 = 0xD480D480

public export
e2m1Lut0 : Bits32
e2m1Lut0 = 0x3E3C3800

public export
e2m1Lut1 : Bits32
e2m1Lut1 = 0x46444240

public export
e2m1Scale2p14 : Bits32
e2m1Scale2p14 = 0x74007400

public export
fp8E4M3Scale256 : Bits32
fp8E4M3Scale256 = 0x5C005C00

||| Truth-table immediate `(A & B) | C = (0xF0 & 0xCC) | 0xAA = 0xEA`.
public export
lop3OrAndImm : Bits8
lop3OrAndImm = 0xEA

-- Two packed FP16 lanes with zero low bytes.
halfSigns, highMagnitudes : String
halfSigns = "0x80008000"
highMagnitudes = "0x7F007F00"

-- ============================================================================
-- 2. Marlin INT4 (8x `u4` biased `-8` -> 4x `half2`) — Exact 9 PTX Insns
-- ============================================================================

public export
record MarlinConsts where
  constructor MkMarlinConsts
  c6400 : String
  c6408 : String
  c2c00 : String
  cd480 : String

||| Hoist Marlin `.f16x2` constant registers once outside the K-loop.
public export
initMarlinConsts : PtxState -> (MarlinConsts, PtxState)
initMarlinConsts st0 =
  let ([r0, r1, r2, r3], s4) = allocN 4 RC_B32 st0
      s5 = mov ".b32" r3 (hex32 marlinCD480)
         $ mov ".b32" r2 (hex32 marlinC2C00)
         $ mov ".b32" r1 (hex32 marlinC6408)
         $ mov ".b32" r0 (hex32 marlinC6400) s4
  in (MkMarlinConsts r0 r1 r2 r3, s5)

||| Exact 9-instruction Marlin INT4 inner unpack (`lop3` 0xEA + `sub.f16x2` + `fma.rn.f16x2`).
public export
emitMarlinInt4Core : MarlinConsts -> String -> PtxState -> (Vect 4 String, PtxState)
emitMarlinInt4Core cs q st0 =
  let ([h0, h1, q2, h2, h3], st) = allocN 5 RC_B32 st0
      mLo = hex32 marlinMaskLo
      mHi = hex32 marlinMaskHi
      unpack = \src, lo, hi, s =>
        insn ("fma.rn.f16x2 " ++ hi ++ ", " ++ hi ++ ", " ++ cs.c2c00 ++ ", " ++ cs.cd480 ++ ";")
          $ lop3 hi src mHi cs.c6400 lop3OrAndImm
          $ op3 "sub.f16x2" lo lo cs.c6408
          $ lop3 lo src mLo cs.c6400 lop3OrAndImm s
  in ([h0, h1, h2, h3], unpack q2 h2 h3 $ op3 "shr.u32" q2 q "8" $ unpack q h0 h1 st)

public export
emitMarlinInt4ToF16x2 : String -> PtxState -> (Vect 4 String, PtxState)
emitMarlinInt4ToF16x2 q st0 =
  let (cs, st1) = initMarlinConsts st0
  in emitMarlinInt4Core cs q st1

-- ============================================================================
-- 3. OCP MXFP4 (`E2M1` + `E8M0` -> 4x `half2`) — Both Shift+Scale & `prmt` LUT
-- ============================================================================

public export
data Mxf4DequantMode = Mxf4ShiftFusedScale | Mxf4PrmtLutFtzSafe

-- Each magnitude producer writes one half2 temporary. Both encodings use
-- the same sign lanes, with the final pair already aligned in q.
mxf4Pairs : String -> String -> Vect 4 (String -> PtxState -> PtxState) ->
            PtxState -> (Vect 4 String, PtxState)
mxf4Pairs q mask [a, b, c, d] st =
  let ([h0, h1, h2, h3, t0, t1, t2, t3, s0, s1, s2], next) = allocN 11 RC_B32 st
  in ([h0, h1, h2, h3], pair h0 s0 t0 a $ op3 "shl.b32" s0 q "12"
                      $ pair h1 s1 t1 b $ op3 "shl.b32" s1 q "8"
                      $ pair h2 s2 t2 c $ op3 "shl.b32" s2 q "4"
                      $ pair h3 q t3 d next)
  where
    pair : String -> String -> String -> (String -> PtxState -> PtxState) -> PtxState -> PtxState
    pair dst sign tmp magnitude s =
      lop3 dst sign halfSigns tmp lop3OrAndImm $ op3 "and.b32" tmp tmp mask $ magnitude tmp s

||| Shift + `lop3.b32` + fused scale `mul.rn.f16x2` (15 int + 4 FP muls, NO `.ftz`).
||| Preserves subnormal `+-0.5 * 2^-14` and `-0.0` bit-identically across all 16 E2M1 codes.
public export
emitMxf4ShiftToF16x2 : String -> String -> PtxState -> (Vect 4 String, PtxState)
emitMxf4ShiftToF16x2 q scaleF16x2 st0 =
  let shl = \n, t => op3 "shl.b32" t q n
      (hs, st) = mxf4Pairs q "0x0E000E00"
        [shl "9", shl "5", shl "1", \t => op3 "shr.u32" t q "3"] st0
  in (hs, foldl (\s, h => op3 "mul.rn.f16x2" h h scaleF16x2 s) st hs)

||| Hoist the 8-byte positive FP16 high-byte LUT (`0x3E3C3800`, `0x46444240`).
public export
initMxf4LutRegs : PtxState -> ((String, String), PtxState)
initMxf4LutRegs st0 =
  let ([l0, l1], s2) = allocN 2 RC_B32 st0
  in ((l0, l1), mov ".b32" l1 (hex32 e2m1Lut1) (mov ".b32" l0 (hex32 e2m1Lut0) s2))

||| FTZ-safe zero-multiply OCP MXFP4 `prmt.b32` LUT unpack (exact 19 int insns, 0 FP muls).
public export
emitMxf4PrmtLutCore : (String, String) -> String -> PtxState -> (Vect 4 String, PtxState)
emitMxf4PrmtLutCore (lut0, lut1) q st0 =
  let ([mag, mag2, hi0, hi1], st) = allocN 4 RC_B32 st0
      pick = \sel, t => prmt t hi0 hi1 sel
  in mxf4Pairs q highMagnitudes [pick "0x4000", pick "0x5010", pick "0x6020", pick "0x7030"]
     $ prmt hi1 lut0 lut1 mag2
     $ prmt hi0 lut0 lut1 mag
     $ op3 "shr.u32" mag2 mag "16"
     $ op3 "and.b32" mag q "0x77777777" st

public export
emitMxf4PrmtLutToF16x2 : String -> PtxState -> (Vect 4 String, PtxState)
emitMxf4PrmtLutToF16x2 q st0 =
  let (luts, st1) = initMxf4LutRegs st0
  in emitMxf4PrmtLutCore luts q st1

public export
emitMxf4Dequant : Mxf4DequantMode -> String -> String -> PtxState -> (Vect 4 String, PtxState)
emitMxf4Dequant Mxf4ShiftFusedScale q sc st = emitMxf4ShiftToF16x2 q sc st
emitMxf4Dequant Mxf4PrmtLutFtzSafe  q _  st = emitMxf4PrmtLutToF16x2 q st

-- ============================================================================
-- 4. FP8 (`E5M2` in 2x `prmt.b32`; `E4M3FN` in 8 int + 2x `0x5C00` muls)
-- ============================================================================

public export
data Fp8Format = Fp8E5M2 | Fp8E4M3FN

-- Place each byte in the high half of its lane. E5M2 is already aligned.
fp8Pairs : String -> (String -> PtxState -> (String, PtxState)) -> PtxState -> (Vect 2 String, PtxState)
fp8Pairs w convert st =
  let place = \sel, s => let (t, next) = rB32 s in convert t (prmt t w "0" sel next)
      (h0, s1) = place "0x1404" st
      (h1, s2) = place "0x3424" s1
  in ([h0, h1], s2)

||| Exact 8-int + 2-mul FP8 `E4M3FN` -> 2x `half2` (hoisted `c5c00 = 0x5C005C00`, NO `.ftz`).
public export
emitFp8E4M3Core : String -> String -> PtxState -> (Vect 2 String, PtxState)
emitFp8E4M3Core c5c00 w = fp8Pairs w $ \t, st =>
  let ([m, h], next) = allocN 2 RC_B32 st
  in (h, op3 "mul.rn.f16x2" h h c5c00
       $ lop3 h t halfSigns m lop3OrAndImm
       $ op3 "shr.u32" m m "1" $ op3 "and.b32" m t highMagnitudes next)

public export
emitFp8ToF16x2 : Fp8Format -> String -> PtxState -> (Vect 2 String, PtxState)
emitFp8ToF16x2 Fp8E5M2 w st0 = fp8Pairs w (\h, s => (h, s)) st0
emitFp8ToF16x2 Fp8E4M3FN w st0 =
  let (c5c, s1) = rB32 st0
  in emitFp8E4M3Core c5c w (mov ".b32" c5c (hex32 fp8E4M3Scale256) s1)
