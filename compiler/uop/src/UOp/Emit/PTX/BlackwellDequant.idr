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

hexDigit : Bits32 -> Char
hexDigit n =
  case n .&. 0xF of
    0  => '0'; 1  => '1'; 2  => '2'; 3  => '3'
    4  => '4'; 5  => '5'; 6  => '6'; 7  => '7'
    8  => '8'; 9  => '9'; 10 => 'A'; 11 => 'B'
    12 => 'C'; 13 => 'D'; 14 => 'E'; _  => 'F'

public export
hex32 : Bits32 -> String
hex32 w =
  "0x" ++ pack
    [ hexDigit (shiftR w 28), hexDigit (shiftR w 24)
    , hexDigit (shiftR w 20), hexDigit (shiftR w 16)
    , hexDigit (shiftR w 12), hexDigit (shiftR w 8)
    , hexDigit (shiftR w 4),  hexDigit w
    ]

public export
hex8 : Bits8 -> String
hex8 b =
  let w : Bits32 = cast b
  in "0x" ++ pack [hexDigit (shiftR w 4), hexDigit w]

public export
lop3 : String -> String -> String -> String -> Bits8 -> PtxState -> PtxState
lop3 d a b c imm =
  insn ("lop3.b32 " ++ d ++ ", " ++ a ++ ", " ++ b ++ ", " ++ c ++ ", " ++ hex8 imm ++ ";")

public export
prmt : String -> String -> String -> String -> PtxState -> PtxState
prmt d a b sel =
  insn ("prmt.b32 " ++ d ++ ", " ++ a ++ ", " ++ b ++ ", " ++ sel ++ ";")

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
  let (r0, s1) = rB32 st0; (r1, s2) = rB32 s1; (r2, s3) = rB32 s2; (r3, s4) = rB32 s3
      s5 = mov ".b32" r3 (hex32 marlinCD480)
         $ mov ".b32" r2 (hex32 marlinC2C00)
         $ mov ".b32" r1 (hex32 marlinC6408)
         $ mov ".b32" r0 (hex32 marlinC6400) s4
  in (MkMarlinConsts r0 r1 r2 r3, s5)

||| Exact 9-instruction Marlin INT4 inner unpack (`lop3` 0xEA + `sub.f16x2` + `fma.rn.f16x2`).
public export
emitMarlinInt4Core : MarlinConsts -> String -> PtxState -> (Vect 4 String, PtxState)
emitMarlinInt4Core cs q st0 =
  let (h0, s1) = rB32 st0; (h1, s2) = rB32 s1
      (q2, s3) = rB32 s2;  (h2, s4) = rB32 s3; (h3, s5) = rB32 s4
      mLo = hex32 marlinMaskLo
      mHi = hex32 marlinMaskHi
      s6 = insn ("fma.rn.f16x2 " ++ h3 ++ ", " ++ h3 ++ ", " ++ cs.c2c00 ++ ", " ++ cs.cd480 ++ ";")
         $ lop3 h3 q2 mHi cs.c6400 lop3OrAndImm
         $ op3 "sub.f16x2" h2 h2 cs.c6408
         $ lop3 h2 q2 mLo cs.c6400 lop3OrAndImm
         $ op3 "shr.u32" q2 q "8"
         $ insn ("fma.rn.f16x2 " ++ h1 ++ ", " ++ h1 ++ ", " ++ cs.c2c00 ++ ", " ++ cs.cd480 ++ ";")
         $ lop3 h1 q mHi cs.c6400 lop3OrAndImm
         $ op3 "sub.f16x2" h0 h0 cs.c6408
         $ lop3 h0 q mLo cs.c6400 lop3OrAndImm s5
  in ([h0, h1, h2, h3], s6)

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

||| Shift + `lop3.b32` + fused scale `mul.rn.f16x2` (15 int + 4 FP muls, NO `.ftz`).
||| Preserves subnormal `+-0.5 * 2^-14` and `-0.0` bit-identically across all 16 E2M1 codes.
public export
emitMxf4ShiftToF16x2 : String -> String -> PtxState -> (Vect 4 String, PtxState)
emitMxf4ShiftToF16x2 q scaleF16x2 st0 =
  let (h0, s1) = rB32 st0; (h1, s2) = rB32 s1; (h2, s3) = rB32 s2; (h3, s4) = rB32 s3
      (t0, s5) = rB32 s4;  (t1, s6) = rB32 s5; (t2, s7) = rB32 s6; (t3, s8) = rB32 s7
      (rS0, s9) = rB32 s8; (rS1, s10) = rB32 s9; (rS2, s11) = rB32 s10
      sgn = "0x80008000"
      mag = "0x0E000E00"
      s12 = op3 "mul.rn.f16x2" h3 h3 scaleF16x2
          $ op3 "mul.rn.f16x2" h2 h2 scaleF16x2
          $ op3 "mul.rn.f16x2" h1 h1 scaleF16x2
          $ op3 "mul.rn.f16x2" h0 h0 scaleF16x2
          $ lop3 h0 rS0 sgn t0 lop3OrAndImm
          $ op3 "and.b32" t0 t0 mag $ op3 "shl.b32" t0 q "9" $ op3 "shl.b32" rS0 q "12"
          $ lop3 h1 rS1 sgn t1 lop3OrAndImm
          $ op3 "and.b32" t1 t1 mag $ op3 "shl.b32" t1 q "5" $ op3 "shl.b32" rS1 q "8"
          $ lop3 h2 rS2 sgn t2 lop3OrAndImm
          $ op3 "and.b32" t2 t2 mag $ op3 "shl.b32" t2 q "1" $ op3 "shl.b32" rS2 q "4"
          $ lop3 h3 q sgn t3 lop3OrAndImm
          $ op3 "and.b32" t3 t3 mag $ op3 "shr.u32" t3 q "3" s11
  in ([h0, h1, h2, h3], s12)

||| Hoist the 8-byte positive FP16 high-byte LUT (`0x3E3C3800`, `0x46444240`).
public export
initMxf4LutRegs : PtxState -> ((String, String), PtxState)
initMxf4LutRegs st0 =
  let (l0, s1) = rB32 st0; (l1, s2) = rB32 s1
  in ((l0, l1), mov ".b32" l1 (hex32 e2m1Lut1) (mov ".b32" l0 (hex32 e2m1Lut0) s2))

||| FTZ-safe zero-multiply OCP MXFP4 `prmt.b32` LUT unpack (exact 19 int insns, 0 FP muls).
public export
emitMxf4PrmtLutCore : (String, String) -> String -> PtxState -> (Vect 4 String, PtxState)
emitMxf4PrmtLutCore (lut0, lut1) q st0 =
  let (mag, s1) = rB32 st0; (mag2, s2) = rB32 s1; (hi0, s3) = rB32 s2; (hi1, s4) = rB32 s3
      (h0, s5) = rB32 s4;   (h1, s6) = rB32 s5;   (h2, s7) = rB32 s6;  (h3, s8) = rB32 s7
      (t0, s9) = rB32 s8;   (t1, s10) = rB32 s9;  (t2, s11) = rB32 s10; (t3, s12) = rB32 s11
      (rS0, s13) = rB32 s12; (rS1, s14) = rB32 s13; (rS2, s15) = rB32 s14
      sgn = "0x80008000"
      loZ = "0x7F007F00"
      s16 = lop3 h0 rS0 sgn t0 lop3OrAndImm
          $ op3 "and.b32" t0 t0 loZ $ prmt t0 hi0 hi1 "0x4000" $ op3 "shl.b32" rS0 q "12"
          $ lop3 h1 rS1 sgn t1 lop3OrAndImm
          $ op3 "and.b32" t1 t1 loZ $ prmt t1 hi0 hi1 "0x5010" $ op3 "shl.b32" rS1 q "8"
          $ lop3 h2 rS2 sgn t2 lop3OrAndImm
          $ op3 "and.b32" t2 t2 loZ $ prmt t2 hi0 hi1 "0x6020" $ op3 "shl.b32" rS2 q "4"
          $ lop3 h3 q sgn t3 lop3OrAndImm
          $ op3 "and.b32" t3 t3 loZ $ prmt t3 hi0 hi1 "0x7030"
          $ prmt hi1 lut0 lut1 mag2
          $ prmt hi0 lut0 lut1 mag
          $ op3 "shr.u32" mag2 mag "16"
          $ op3 "and.b32" mag q "0x77777777" s15
  in ([h0, h1, h2, h3], s16)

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

||| Exact 8-int + 2-mul FP8 `E4M3FN` -> 2x `half2` (hoisted `c5c00 = 0x5C005C00`, NO `.ftz`).
public export
emitFp8E4M3Core : String -> String -> PtxState -> (Vect 2 String, PtxState)
emitFp8E4M3Core c5c00 w st0 =
  let (t0, s1) = rB32 st0; (m0, s2) = rB32 s1; (h0, s3) = rB32 s2
      (t1, s4) = rB32 s3;  (m1, s5) = rB32 s4; (h1, s6) = rB32 s5
      s7 = op3 "mul.rn.f16x2" h1 h1 c5c00
         $ lop3 h1 t1 "0x80008000" m1 lop3OrAndImm
         $ op3 "shr.u32" m1 m1 "1" $ op3 "and.b32" m1 t1 "0x7F007F00" $ prmt t1 w "0" "0x3424"
         $ op3 "mul.rn.f16x2" h0 h0 c5c00
         $ lop3 h0 t0 "0x80008000" m0 lop3OrAndImm
         $ op3 "shr.u32" m0 m0 "1" $ op3 "and.b32" m0 t0 "0x7F007F00" $ prmt t0 w "0" "0x1404" s6
  in ([h0, h1], s7)

public export
emitFp8ToF16x2 : Fp8Format -> String -> PtxState -> (Vect 2 String, PtxState)
emitFp8ToF16x2 Fp8E5M2 w st0 =
  let (h0, s1) = rB32 st0; (h1, s2) = rB32 s1
  in ([h0, h1], prmt h1 w "0" "0x3424" (prmt h0 w "0" "0x1404" s2))
emitFp8ToF16x2 Fp8E4M3FN w st0 =
  let (c5c, s1) = rB32 st0
  in emitFp8E4M3Core c5c w (mov ".b32" c5c (hex32 fp8E4M3Scale256) s1)
