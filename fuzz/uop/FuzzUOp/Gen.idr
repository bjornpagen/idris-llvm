-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Swarm-driven, harness-invariant-typed generative 45-op `UOp` IR program
||| generator covering scalar/ALU/DivConst/hardware bit ops, FP FMA strict vs
||| contract, ADTs/FBIP reuse/DropSpec/ExpandReuse, closures/Defunc, loops/TRMC,
||| FrameCycles, pull-arrays/Rangeify/SoAUnbox, DBM Zone guards, and hardware
||| MMA/Shuffle/AsyncCopy/TVec(TPacked4) nodes.
module FuzzUOp.Gen

import Data.Bits
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Data.Vect
import Test.Search
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Wire
import FuzzUOp.Model

%default total

------------------------------------------------------------------------------
-- 1. Corner-Case Constant & Operand Pools (harness-safe, edge-case-rich)
------------------------------------------------------------------------------

i64MinVal, i64MaxVal, i32MinVal, i32MaxVal, i16MinVal, i8MinVal : Integer
i64MinVal = -9223372036854775808
i64MaxVal =  9223372036854775807
i32MinVal = -2147483648
i32MaxVal =  2147483647
i16MinVal = -32768
i8MinVal  = -128

pickFromVect : {n : Nat} -> Vect (S n) a -> Gen a
pickFromVect {n} xs = map (\i => index i xs) (genFin (S n))

pickFromList : a -> List a -> Gen a
pickFromList def [] = pure def
pickFromList _ (x :: xs) =
  let v = fromList (x :: xs)
  in pickFromVect v

||| Byte-decomposed random integers (every decision in `[0, 255]`), covering the
||| full 16/32/64-bit domains uniformly while avoiding Peano `decEq Nat` blowups
||| in `Test.Search.Shrink.checkLexSuffix` on 64-bit choice values.
genByte : Gen Integer
genByte = map cast (pickRange (mkRange 0 255))

genRandU16 : Gen Integer
genRandU16 = do
  b0 <- genByte
  b1 <- genByte
  pure (b0 + b1 * 256)

genRandU32 : Gen Integer
genRandU32 = do
  lo <- genRandU16
  hi <- genRandU16
  pure (lo + hi * 65536)

genRandU64 : Gen Integer
genRandU64 = do
  lo <- genRandU32
  hi <- genRandU32
  pure (lo + hi * 4294967296)

genCornerI64 : Gen Integer
genCornerI64 = genFreq
  [ (3, pickFromVect
          [ 0, 1, -1, 2, -2, 3, -3, 7, -7, 16, -16, 42, -42, 127, 128, -128
          , 255, 256, -256, 1000, -1000, i32MinVal, i32MaxVal, i64MinVal, i64MaxVal
          , i64MinVal + 1, i64MaxVal - 1 ])
  , (2, map (toSigned W64) genRandU64)
  ]

genCornerU64 : Gen Integer
genCornerU64 = genFreq
  [ (3, pickFromVect
          [ 0, 1, 2, 3, 4, 7, 8, 15, 16, 31, 32, 63, 64, 127, 128, 255, 256
          , 65535, 65536, 4294967295, 4294967296, 9223372036854775808, 18446744073709551615 ])
  , (2, map (maskBits W64) genRandU64)
  ]

genCornerWidth : Gen Width
genCornerWidth = pickFromVect [W8, W16, W32, W64]

genCornerBits : Width -> Signedness -> Gen Integer
genCornerBits W8 Signed = genFreq
  [ (3, pickFromVect [0, 1, -1, 2, -2, 7, -7, 15, -16, 63, -64, 127, -128, -127])
  , (1, map (toSigned W8) genByte)
  ]
genCornerBits W8 Unsigned = genFreq
  [ (3, pickFromVect [0, 1, 2, 3, 7, 8, 15, 16, 64, 127, 128, 254, 255])
  , (1, genByte)
  ]
genCornerBits W16 Signed = genFreq
  [ (3, pickFromVect [0, 1, -1, 2, -3, 7, -8, 127, -128, 256, -256, 32767, -32768, -32767])
  , (1, map (toSigned W16) genRandU16)
  ]
genCornerBits W16 Unsigned = genFreq
  [ (3, pickFromVect [0, 1, 2, 3, 7, 8, 10, 255, 256, 32767, 32768, 65534, 65535])
  , (1, genRandU16)
  ]
genCornerBits W32 Signed = genFreq
  [ (3, pickFromVect [0, 1, -1, 2, -2, 3, -3, 7, -7, 16, -16, 1000, -1000, i32MaxVal, i32MinVal, i32MinVal + 1])
  , (1, map (toSigned W32) genRandU32)
  ]
genCornerBits W32 Unsigned = genFreq
  [ (3, pickFromVect [0, 1, 2, 3, 5, 7, 8, 10, 16, 255, 65535, 2147483647, 2147483648, 4294967294, 4294967295])
  , (1, genRandU32)
  ]
genCornerBits W64 Signed   = genCornerI64
genCornerBits W64 Unsigned = genCornerU64

||| Nonzero signed divisor paired with its `DivCorner` category.
genSignedDivisor : Width -> Gen (Integer, DivCorner)
genSignedDivisor w =
  let minV = negate (widthSignBit w)
  in pickFromVect
       [ (-1,   DCNegOne)
       , (-2,   DCNegPow2)
       , (-4,   DCNegPow2)
       , (-8,   DCNegPow2)
       , (-3,   DCNegOdd)
       , (-5,   DCNegOdd)
       , (-7,   DCNegOdd)
       , (-10,  DCNegOdd)
       , (-13,  DCNegOdd)
       , (1,    DCPosPow2)
       , (2,    DCPosPow2)
       , (4,    DCPosPow2)
       , (8,    DCPosPow2)
       , (3,    DCPosOdd)
       , (5,    DCPosOdd)
       , (7,    DCPosOdd)
       , (9,    DCPosOdd)
       , (13,   DCPosOdd)
       , (6,    DCPosEvenNonPow2)
       , (10,   DCPosEvenNonPow2)
       , (12,   DCPosEvenNonPow2)
       , (minV, DCIntMin)
       ]

||| Nonzero unsigned divisor paired with its `DivCorner` category.
genUnsignedDivisor : Width -> Gen (Integer, DivCorner)
genUnsignedDivisor w =
  let hi = widthMod w - 1
  in pickFromVect
       [ (1,  DCPosPow2)
       , (2,  DCPosPow2)
       , (4,  DCPosPow2)
       , (8,  DCPosPow2)
       , (16, DCPosPow2)
       , (3,  DCPosOdd)
       , (5,  DCPosOdd)
       , (7,  DCPosOdd)
       , (9,  DCPosOdd)
       , (11, DCPosOdd)
       , (13, DCPosOdd)
       , (6,  DCPosEvenNonPow2)
       , (10, DCPosEvenNonPow2)
       , (12, DCPosEvenNonPow2)
       , (14, DCPosEvenNonPow2)
       , (hi, DCPosOdd)
       ]

genLop3Imm : Gen Bits8
genLop3Imm = genFreq
  [ (2, pickFromVect [0x00, 0xFF, 0xCA, 0x96, 0xE8, 0xAC, 0xF0, 0xCC, 0xAA, 0x1E, 0x78, 0xB8])
  , (1, map cast (pickRange (mkRange 0 255)))
  ]

genPrmtSel : Gen Integer
genPrmtSel = genFreq
  [ (2, pickFromVect [0x3210, 0x7654, 0x0123, 0x4567, 0x9810, 0xBA32, 0xFFFF, 0x0000, 0x5410, 0x89AB])
  , (1, genRandU16)
  ]

------------------------------------------------------------------------------
-- 2. Scalar, Algebraic, DivConst, Hardware BitOp & DBM Zone Function Generator
------------------------------------------------------------------------------

||| Convert any `TInt w s` SSA node to `i64Ty` via valid `CastSExt`/`CastZExt`/`CastBitcast`.
widenToI64 : Width -> Signedness -> RegionId -> UOpId -> ArenaBuilder -> (UOpId, ArenaBuilder)
widenToI64 W64 Signed   _ u b = (u, b)
widenToI64 W64 Unsigned r u b = addNode OpCast i64Ty r [u] (ArgCast CastBitcast) b
widenToI64 _   Signed   r u b = addNode OpCast i64Ty r [u] (ArgCast CastSExt) b
widenToI64 _   Unsigned r u b = addNode OpCast i64Ty r [u] (ArgCast CastZExt) b

||| Narrow `i64Ty` SSA node to any `TInt w s`.
narrowFromI64 : Width -> Signedness -> RegionId -> UOpId -> ArenaBuilder -> (UOpId, ArenaBuilder)
narrowFromI64 W64 Signed   _ u b = (u, b)
narrowFromI64 W64 Unsigned r u b = addNode OpCast u64Ty r [u] (ArgCast CastBitcast) b
narrowFromI64 w   s        r u b = addNode OpCast (TInt w s) r [u] (ArgCast CastTrunc) b

boolToI64 : RegionId -> UOpId -> ArenaBuilder -> (UOpId, ArenaBuilder)
boolToI64 r cond b0 =
  let (c1, b1) = addNode OpConst i64Ty r [] (ArgConst (CBits W64 Signed 1)) b0
      (c0, b2) = addNode OpConst i64Ty r [] (ArgConst (CBits W64 Signed 0)) b1
  in addNode OpWhere i64Ty r [cond, c1, c0] ArgNone b2

record ScalarState where
  constructor MkScalarState
  bldr       : ArenaBuilder
  i64Pool    : List UOpId
  boolPool   : List UOpId
  divCorners : List DivCorner
  usedBitOps : Bool

pushI64 : UOpId -> ScalarState -> ScalarState
pushI64 u st = { i64Pool := u :: st.i64Pool } st

pushBool : UOpId -> ScalarState -> ScalarState
pushBool u st = { boolPool := u :: st.boolPool } st

||| Emit one random well-typed scalar/ALU/DivConst/BitOp/Where/Cast step.
genScalarStep : Swarm SwarmKnob -> RegionId -> UOpId -> ScalarState -> Gen ScalarState
genScalarStep sw r fallback st = do
  let pool = st.i64Pool
  x <- pickFromList fallback pool
  y <- pickFromList fallback pool
  z <- pickFromList fallback pool
  -- Choose step family steered by swarm weights
  let wantsArith = weightNat (weightOf sw KArithCancel)
      wantsDiv   = weightNat (weightOf sw KDivConst)
      wantsBits  = weightNat (weightOf sw KHwBitOps)
  choice <- weigh [S wantsArith, S (wantsDiv * 2), S (wantsBits * 2), 1]
  case choice of
    -- Arm 0: Algebraic cancellation / strength reduction / GVN / OpWhere / Cast roundtrip
    FZ => do
      pat <- genFin 8
      case pat of
        FZ => do
          -- (x + c) - c and duplicate (x + c)
          c <- genCornerI64
          let (kc, b1) = addNode OpConst i64Ty r [] (ArgConst (CBits W64 Signed (maskBits W64 c))) st.bldr
              (a1, b2) = addNode OpAlu i64Ty r [x, kc] (ArgAlu AluAdd) b1
              (a2, b3) = addNode OpAlu i64Ty r [x, kc] (ArgAlu AluAdd) b2
              (s1, b4) = addNode OpAlu i64Ty r [a1, kc] (ArgAlu AluSub) b3
              (o1, b5) = addNode OpAlu i64Ty r [s1, a2] (ArgAlu AluXor) b4
          pure (pushI64 o1 ({ bldr := b5 } st))
        FS FZ => do
          -- Phase-ordering strength reduction: (x * 2) * 4 + (x * 3 + x * 5)
          let (k2, b1) = addNode OpConst i64Ty r [] (ArgConst (CBits W64 Signed 2)) st.bldr
              (k4, b2) = addNode OpConst i64Ty r [] (ArgConst (CBits W64 Signed 4)) b1
              (k3, b3) = addNode OpConst i64Ty r [] (ArgConst (CBits W64 Signed 3)) b2
              (k5, b4) = addNode OpConst i64Ty r [] (ArgConst (CBits W64 Signed 5)) b3
              (m1, b5) = addNode OpAlu i64Ty r [x, k2] (ArgAlu AluMul) b4
              (m2, b6) = addNode OpAlu i64Ty r [m1, k4] (ArgAlu AluMul) b5
              (m3, b7) = addNode OpAlu i64Ty r [x, k3] (ArgAlu AluMul) b6
              (m4, b8) = addNode OpAlu i64Ty r [x, k5] (ArgAlu AluMul) b7
              (s1, b9) = addNode OpAlu i64Ty r [m3, m4] (ArgAlu AluAdd) b8
              (o1, b10) = addNode OpAlu i64Ty r [m2, s1] (ArgAlu AluSub) b9
          pure (pushI64 o1 ({ bldr := b10 } st))
        FS (FS FZ) => do
          -- De Morgan + absorption + double-negation: (~x & ~y) + (x & (x | y)) + neg(neg(y))
          let (nx, b1) = addNode OpAlu i64Ty r [x] (ArgAlu AluBitNot) st.bldr
              (ny, b2) = addNode OpAlu i64Ty r [y] (ArgAlu AluBitNot) b1
              (dm, b3) = addNode OpAlu i64Ty r [nx, ny] (ArgAlu AluAnd) b2
              (ox, b4) = addNode OpAlu i64Ty r [x, y] (ArgAlu AluOr) b3
              (ab, b5) = addNode OpAlu i64Ty r [x, ox] (ArgAlu AluAnd) b4
              (n1, b6) = addNode OpAlu i64Ty r [y] (ArgAlu AluNeg) b5
              (n2, b7) = addNode OpAlu i64Ty r [n1] (ArgAlu AluNeg) b6
              (t1, b8) = addNode OpAlu i64Ty r [dm, ab] (ArgAlu AluAdd) b7
              (t2, b9) = addNode OpAlu i64Ty r [t1, n2] (ArgAlu AluAdd) b8
          pure (pushI64 t2 ({ bldr := b9 } st))
        FS (FS (FS FZ)) => do
          -- Branchless OpWhere -> Min / Max / Not-flip
          let (lt, b1)  = addNode OpAlu TBool r [x, y] (ArgAlu AluSLt) st.bldr
              (mn, b2)  = addNode OpWhere i64Ty r [lt, x, y] ArgNone b1
              (nlt, b3) = addNode OpAlu TBool r [lt] (ArgAlu AluNot) b2
              (mx, b4)  = addNode OpWhere i64Ty r [nlt, x, y] ArgNone b3
              (sm, b5)  = addNode OpAlu i64Ty r [mn, mx] (ArgAlu AluAdd) b4
          pure (pushBool lt (pushI64 sm ({ bldr := b5 } st)))
        FS (FS (FS (FS FZ))) => do
          -- Branchless abs: where (x < 0) (-x) x (triggers DivConst abs idiom + tests INT64_MIN!)
          let (kz, b1)  = addNode OpConst i64Ty r [] (ArgConst (CBits W64 Signed 0)) st.bldr
              (lt, b2)  = addNode OpAlu TBool r [x, kz] (ArgAlu AluSLt) b1
              (nx, b3)  = addNode OpAlu i64Ty r [x] (ArgAlu AluNeg) b2
              (ab, b4)  = addNode OpWhere i64Ty r [lt, nx, x] ArgNone b3
          pure (pushBool lt (pushI64 ab ({ bldr := b4 } st)))
        FS (FS (FS (FS (FS FZ)))) => do
          -- Unsigned monus + bitmask select: (x & m) | (y & ~m)
          let (ux, b1)  = addNode OpCast u64Ty r [x] (ArgCast CastBitcast) st.bldr
              (uy, b2)  = addNode OpCast u64Ty r [y] (ArgCast CastBitcast) b1
              (uz, b3)  = addNode OpConst u64Ty r [] (ArgConst (CBits W64 Unsigned 0)) b2
              (lt, b4)  = addNode OpAlu TBool r [ux, uy] (ArgAlu AluULt) b3
              (df, b5)  = addNode OpAlu u64Ty r [ux, uy] (ArgAlu AluSub) b4
              (mo, b6)  = addNode OpWhere u64Ty r [lt, uz, df] ArgNone b5
              (mi, b7)  = addNode OpCast i64Ty r [mo] (ArgCast CastBitcast) b6
              (nm, b8)  = addNode OpAlu i64Ty r [z] (ArgAlu AluBitNot) b7
              (a1, b9)  = addNode OpAlu i64Ty r [x, z] (ArgAlu AluAnd) b8
              (a2, b10) = addNode OpAlu i64Ty r [y, nm] (ArgAlu AluAnd) b9
              (ms, b11) = addNode OpAlu i64Ty r [a1, a2] (ArgAlu AluOr) b10
              (o1, b12) = addNode OpAlu i64Ty r [mi, ms] (ArgAlu AluXor) b11
          pure (pushI64 o1 ({ bldr := b12 } st))
        FS (FS (FS (FS (FS (FS FZ))))) => do
          -- Range check idiom: where (lo <=/< x) (x </<= hi) false + extreme INT64_MIN/MAX corners + zext-where idiom
          loV <- pickFromVect [0, -10, 5, -128, 100, i64MinVal, i64MinVal + 1, i64MaxVal - 1, i64MaxVal]
          hiV <- pickFromVect [10, 0, 255, 1000, -5, i64MinVal, i64MinVal + 1, i64MaxVal - 1, i64MaxVal]
          loStrict <- genBool
          hiStrict <- genBool
          let loCmp = if loStrict then AluSLt else AluSLe
              hiCmp = if hiStrict then AluSLt else AluSLe
              (kLo, b1) = addNode OpConst i64Ty r [] (ArgConst (CBits W64 Signed (maskBits W64 loV))) st.bldr
              (kHi, b2) = addNode OpConst i64Ty r [] (ArgConst (CBits W64 Signed (maskBits W64 hiV))) b1
              (c1, b3)  = addNode OpAlu TBool r [kLo, x] (ArgAlu loCmp) b2
              (c2, b4)  = addNode OpAlu TBool r [x, kHi] (ArgAlu hiCmp) b3
              (kf, b5)  = addNode OpConst TBool r [] (ArgConst (CBool False)) b4
              (rc, b6)  = addNode OpWhere TBool r [c1, c2, kf] ArgNone b5
              (ri, b7)  = boolToI64 r rc b6
              -- CastTrunc + CastZExt + (y & 1 != 0 ? 1 : 0)
              (u8v, b8) = addNode OpCast u8Ty r [y] (ArgCast CastTrunc) b7
              (k1, b9)  = addNode OpConst u8Ty r [] (ArgConst (CBits W8 Unsigned 1)) b8
              (k0, b10) = addNode OpConst u8Ty r [] (ArgConst (CBits W8 Unsigned 0)) b9
              (a1, b11) = addNode OpAlu u8Ty r [u8v, k1] (ArgAlu AluAnd) b10
              (ne, b12) = addNode OpAlu TBool r [a1, k0] (ArgAlu AluNe) b11
              (zi, b13) = boolToI64 r ne b12
              (o1, b14) = addNode OpAlu i64Ty r [ri, zi] (ArgAlu AluAdd) b13
          pure (pushBool rc (pushI64 o1 ({ bldr := b14 } st)))
        FS (FS (FS (FS (FS (FS (FS FZ)))))) => do
          -- Cast chains: trunc(zext(u8)), bitcast(bitcast(i64 -> f64 -> i64)), CastSExt
          let (u8v, b1) = addNode OpCast u8Ty r [x] (ArgCast CastTrunc) st.bldr
              (zx, b2)  = addNode OpCast u32Ty r [u8v] (ArgCast CastZExt) b1
              (tr, b3)  = addNode OpCast u8Ty r [zx] (ArgCast CastTrunc) b2
              (w64, b4) = addNode OpCast i64Ty r [tr] (ArgCast CastZExt) b3
              (f64, b5) = addNode OpCast TF64 r [y] (ArgCast CastBitcast) b4
              (fn1, b6) = addNode OpAlu TF64 r [f64] (ArgAlu AluFNeg) b5
              (bk, b7)  = addNode OpCast i64Ty r [fn1] (ArgCast CastBitcast) b6
              (o1, b8)  = addNode OpAlu i64Ty r [w64, bk] (ArgAlu AluXor) b7
          pure (pushI64 o1 ({ bldr := b8 } st))

    -- Arm 1: DivConst stress (signed Euclidean div/mod + unsigned div/rem + divisibility)
    FS FZ => do
      w <- genCornerWidth
      isSigned <- genBool
      useCornerDividend <- genBool
      if isSigned
        then do
          (divV, corner) <- genSignedDivisor w
          isMod <- genBool
          let ty = TInt w Signed
              (xRaw, b1) = narrowFromI64 w Signed r x st.bldr
          (lhs, b2, extraC) <- if useCornerDividend
            then do
              dv <- genCornerBits w Signed
              let (cId, bTmp) = addNode OpConst ty r [] (ArgConst (CBits w Signed (maskBits w dv))) b1
                  -- Mix with dynamic x via Where so Aegraph does NOT trivial-const-fold away DivConst!
                  (cond, bTmp2) = addNode OpAlu TBool r [x, y] (ArgAlu AluSLt) bTmp
                  (sel, bTmp3)  = addNode OpWhere ty r [cond, cId, xRaw] ArgNone bTmp2
                  cList : List DivCorner
                  cList = if dv == negate (widthSignBit w) then [DCIntMin] else []
              pure (sel, bTmp3, cList)
            else pure (xRaw, b1, [])
          let (dId, b3) = addNode OpConst ty r [] (ArgConst (CBits w Signed (maskBits w divV))) b2
              op = if isMod then AluEuclidMod else AluEuclidDiv
              (qId, b4) = addNode OpAlu ty r [lhs, dId] (ArgAlu op) b3
              (o64, b5) = widenToI64 w Signed r qId b4
          pure (pushI64 o64 ({ bldr := b5, divCorners := corner :: extraC ++ st.divCorners } st))
        else do
          (divV, corner) <- genUnsignedDivisor w
          kind <- genFin 3 -- 0=udiv, 1=urem, 2=(urem == 0 / != 0) divisibility
          let ty = TInt w Unsigned
              (xRaw, b1) = narrowFromI64 w Unsigned r x st.bldr
              (dId, b2)  = addNode OpConst ty r [] (ArgConst (CBits w Unsigned (maskBits w divV))) b1
          case kind of
            FZ => do
              let (qId, b3) = addNode OpAlu ty r [xRaw, dId] (ArgAlu AluUDiv) b2
                  (o64, b4) = widenToI64 w Unsigned r qId b3
              pure (pushI64 o64 ({ bldr := b4, divCorners := corner :: st.divCorners } st))
            FS FZ => do
              let (rId, b3) = addNode OpAlu ty r [xRaw, dId] (ArgAlu AluURem) b2
                  (o64, b4) = widenToI64 w Unsigned r rId b3
              pure (pushI64 o64 ({ bldr := b4, divCorners := corner :: st.divCorners } st))
            FS (FS FZ) => do
              eqZ <- genBool
              let (rId, b3) = addNode OpAlu ty r [xRaw, dId] (ArgAlu AluURem) b2
                  (zId, b4) = addNode OpConst ty r [] (ArgConst (CBits w Unsigned 0)) b3
                  (cId, b5) = addNode OpAlu TBool r [rId, zId] (ArgAlu (if eqZ then AluEq else AluNe)) b4
                  (o64, b6) = boolToI64 r cId b5
              pure (pushBool cId (pushI64 o64 ({ bldr := b6, divCorners := corner :: st.divCorners } st)))

    -- Arm 2: Hardware bit ops (Lop3, Prmt, MulHi, Popcnt, Clz, Ctz, Bswap, Rotl, Total Shifts)
    FS (FS FZ) => do
      opIdx <- genFin 9
      case opIdx of
        FZ => do
          -- AluLop3 at random width
          w <- genCornerWidth
          s <- pickFromVect [Signed, Unsigned]
          imm <- genLop3Imm
          let ty = TInt w s
              (a1, b1) = narrowFromI64 w s r x st.bldr
              (a2, b2) = narrowFromI64 w s r y b1
              (a3, b3) = narrowFromI64 w s r z b2
              (lp, b4) = addNode OpAlu ty r [a1, a2, a3] (ArgAlu (AluLop3 imm)) b3
              (o64, b5) = widenToI64 w s r lp b4
          pure (pushI64 o64 ({ bldr := b5, usedBitOps := True } st))
        FS FZ => do
          -- AluPrmt (32-bit byte permute with sign-extend nibbles)
          s <- pickFromVect [Signed, Unsigned]
          selV <- genPrmtSel
          let ty = TInt W32 s
              (a1, b1) = narrowFromI64 W32 s r x st.bldr
              (a2, b2) = narrowFromI64 W32 s r y b1
              (sc, b3) = addNode OpConst ty r [] (ArgConst (CBits W32 s (maskBits W32 selV))) b2
              (pr, b4) = addNode OpAlu ty r [a1, a2, sc] (ArgAlu AluPrmt) b3
              (o64, b5) = widenToI64 W32 s r pr b4
          pure (pushI64 o64 ({ bldr := b5, usedBitOps := True } st))
        FS (FS FZ) => do
          -- AluMulHi (signed & unsigned across W8..W64)
          w <- genCornerWidth
          s <- pickFromVect [Signed, Unsigned]
          let ty = TInt w s
              (a1, b1) = narrowFromI64 w s r x st.bldr
              (a2, b2) = narrowFromI64 w s r y b1
              (mh, b3) = addNode OpAlu ty r [a1, a2] (ArgAlu AluMulHi) b2
              (o64, b4) = widenToI64 w s r mh b3
          pure (pushI64 o64 ({ bldr := b4, usedBitOps := True } st))
        FS (FS (FS FZ)) => do
          -- AluPopcnt
          w <- genCornerWidth
          s <- pickFromVect [Signed, Unsigned]
          let ty = TInt w s
              (a1, b1) = narrowFromI64 w s r x st.bldr
              (pc, b2) = addNode OpAlu ty r [a1] (ArgAlu AluPopcnt) b1
              (o64, b3) = widenToI64 w s r pc b2
          pure (pushI64 o64 ({ bldr := b3, usedBitOps := True } st))
        FS (FS (FS (FS FZ))) => do
          -- AluClz + AluCtz
          w <- genCornerWidth
          s <- pickFromVect [Signed, Unsigned]
          let ty = TInt w s
              (a1, b1) = narrowFromI64 w s r x st.bldr
              (lz, b2) = addNode OpAlu ty r [a1] (ArgAlu AluClz) b1
              (tz, b3) = addNode OpAlu ty r [a1] (ArgAlu AluCtz) b2
              (sm, b4) = addNode OpAlu ty r [lz, tz] (ArgAlu AluAdd) b3
              (o64, b5) = widenToI64 w s r sm b4
          pure (pushI64 o64 ({ bldr := b5, usedBitOps := True } st))
        FS (FS (FS (FS (FS FZ)))) => do
          -- AluBswap
          w <- genCornerWidth
          s <- pickFromVect [Signed, Unsigned]
          let ty = TInt w s
              (a1, b1) = narrowFromI64 w s r x st.bldr
              (bs, b2) = addNode OpAlu ty r [a1] (ArgAlu AluBswap) b1
              (o64, b3) = widenToI64 w s r bs b2
          pure (pushI64 o64 ({ bldr := b3, usedBitOps := True } st))
        FS (FS (FS (FS (FS (FS FZ))))) => do
          -- AluRotl
          w <- genCornerWidth
          s <- pickFromVect [Signed, Unsigned]
          let ty = TInt w s
              (a1, b1) = narrowFromI64 w s r x st.bldr
              (a2, b2) = narrowFromI64 w s r y b1
              (rl, b3) = addNode OpAlu ty r [a1, a2] (ArgAlu AluRotl) b2
              (o64, b4) = widenToI64 w s r rl b3
          pure (pushI64 o64 ({ bldr := b4, usedBitOps := True } st))
        FS (FS (FS (FS (FS (FS (FS FZ)))))) => do
          -- Total signed shifts (negative, zero, positive, >= bw, INT_MIN)
          shAmt <- pickFromVect [-64, -63, -7, -1, 0, 1, 5, 31, 63, 64, 128, i64MinVal]
          isLeft <- genBool
          let (kS, b1) = addNode OpConst i64Ty r [] (ArgConst (CBits W64 Signed (maskBits W64 shAmt))) st.bldr
              op = if isLeft then AluShlS else AluShrS
              (sh, b2) = addNode OpAlu i64Ty r [x, kS] (ArgAlu op) b1
          pure (pushI64 sh ({ bldr := b2, usedBitOps := True } st))
        FS (FS (FS (FS (FS (FS (FS (FS FZ))))))) => do
          -- Total unsigned shifts
          shAmt <- pickFromVect [0, 1, 3, 7, 31, 63, 64, 100, 18446744073709551615]
          isLeft <- genBool
          let (ux, b1) = addNode OpCast u64Ty r [x] (ArgCast CastBitcast) st.bldr
              (kS, b2) = addNode OpConst u64Ty r [] (ArgConst (CBits W64 Unsigned (maskBits W64 shAmt))) b1
              op = if isLeft then AluShlU else AluShrU
              (sh, b3) = addNode OpAlu u64Ty r [ux, kS] (ArgAlu op) b2
              (o64, b4) = addNode OpCast i64Ty r [sh] (ArgCast CastBitcast) b3
          pure (pushI64 o64 ({ bldr := b4, usedBitOps := True } st))

    -- Arm 3: General binary arithmetic & comparisons
    FS (FS (FS FZ)) => do
      op <- pickFromVect [AluAdd, AluSub, AluMul, AluAnd, AluOr, AluXor, AluMin, AluMax]
      let (res, b1) = addNode OpAlu i64Ty r [x, y] (ArgAlu op) st.bldr
      pure (pushI64 res ({ bldr := b1 } st))

||| Generate a randomized scalar+ALU+DivConst+BitOps helper function `scalar_work(a, b, c) -> i64`.
export
genScalarWorkFn : Swarm SwarmKnob -> Nat -> Gen (FnGraph, List DivCorner, Bool)
genScalarWorkFn sw nSteps = withSpan (CustomSpan "scalar-work") $ do
  let (r0, b0) = allocRgn emptyBuilder
      (p0, b1) = addNode OpParam i64Ty r0 [] (ArgParamSlot 0 Borrow) b0
      (p1, b2) = addNode OpParam i64Ty r0 [] (ArgParamSlot 1 Borrow) b1
      (p2, b3) = addNode OpParam i64Ty r0 [] (ArgParamSlot 2 Borrow) b2
      st0 = MkScalarState b3 [p0, p1, p2] [] [] False
  stF <- go nSteps r0 p0 st0
  -- Combine top values in pool so none are dead!
  let (accId, bComb) = combinePool r0 (take 4 stF.i64Pool) p0 stF.bldr
      (retId, bEnd)  = addNode OpReturn TUnit r0 [accId] ArgNone bComb
      bDone = addRgn r0 Nothing RgnFnBody [p0, p1, p2] [] retId bEnd
      fg = finishFn "scalar_work" [(i64Ty, Borrow), (i64Ty, Borrow), (i64Ty, Borrow)] i64Ty r0 bDone
  pure (fg, stF.divCorners, stF.usedBitOps)
  where
    go : Nat -> RegionId -> UOpId -> ScalarState -> Gen ScalarState
    go Z _ _ st = pure st
    go (S k) r fb st = do
      st1 <- withSpan ElementSpan (genScalarStep sw r fb st)
      go k r fb st1

    combinePool : RegionId -> List UOpId -> UOpId -> ArenaBuilder -> (UOpId, ArenaBuilder)
    combinePool _ [] def b = (def, b)
    combinePool _ [u] _ b = (u, b)
    combinePool r (u :: us) def b =
      let (rest, b1) = combinePool r us def b
      in addNode OpAlu i64Ty r [u, rest] (ArgAlu AluXor) b1

------------------------------------------------------------------------------
-- 3. DBM Zone Guard Function Generator (`zone_checked(x, idx) -> i64`)
------------------------------------------------------------------------------

genZoneGuardFn : Gen FnGraph
genZoneGuardFn = withSpan (CustomSpan "zone-guard") $ do
  byteV <- map cast (pickRange (mkRange 0 255))
  limV  <- pickFromVect [4, 8, 16, 32]
  let (r0, b0)   = allocRgn emptyBuilder
      (r1, b1)   = allocRgn b0
      (r2, b2)   = allocRgn b1
      (r3, b3)   = allocRgn b2
      (r4, b4)   = allocRgn b3
      (pX, b5)   = addNode OpParam i64Ty r0 [] (ArgParamSlot 0 Borrow) b4
      (pI, b6)   = addNode OpParam i64Ty r0 [] (ArgParamSlot 1 Borrow) b5
      (c0, b7)   = addNode OpConst i64Ty r0 [] (ArgConst (CBits W64 Signed 0)) b6
      (eqZ, b8)  = addNode OpAlu TBool r0 [pX, c0] (ArgAlu AluEq) b7
      (sw0, b9)  = addNode OpSwitch TUnit r0 [eqZ] (ArgSwitch [(1, r1)] r2) b8
      -- r1: x == 0 -> return byteV
      (kb, b10)  = addNode OpConst i64Ty r1 [] (ArgConst (CBits W64 Signed byteV)) b9
      (rt1, b11) = addNode OpReturn TUnit r1 [kb] ArgNone b10
      -- r2: x /= 0 -> GuardNonZero(x) (eliminated by Zone!) + GuardFitsByte(zext u8) (eliminated!)
      (gNz, b12) = addNode OpGuard i64Ty r2 [pX] (ArgGuard GuardNonZero CrashDivisionByZero locFuzz) b11
      (ku8, b13) = addNode OpConst u8Ty r2 [] (ArgConst (CBits W8 Unsigned byteV)) b12
      (zx, b14)  = addNode OpCast i64Ty r2 [ku8] (ArgCast CastZExt) b13
      (gFb, b15) = addNode OpGuard i64Ty r2 [zx] (ArgGuard GuardFitsByte CrashExitStatusOutOfRange locFuzz) b14
      -- Check 0 <= idx < limV -> GuardInBounds(idx, limV)
      (kLim, b16) = addNode OpConst i64Ty r2 [] (ArgConst (CBits W64 Signed limV)) b15
      (ge0, b17)  = addNode OpAlu TBool r2 [c0, pI] (ArgAlu AluSLe) b16
      (ltL, b18)  = addNode OpAlu TBool r2 [pI, kLim] (ArgAlu AluSLt) b17
      (kf, b19)   = addNode OpConst TBool r2 [] (ArgConst (CBool False)) b18
      (inB, b20)  = addNode OpWhere TBool r2 [ge0, ltL, kf] ArgNone b19
      (sw1, b21)  = addNode OpSwitch TUnit r2 [inB] (ArgSwitch [(1, r3)] r4) b20
      -- r3: in bounds -> GuardInBounds(pI, kLim) + add
      (gIb, b22)  = addNode OpGuard i64Ty r3 [pI, kLim] (ArgGuard GuardInBounds CrashIndexOutOfBounds locFuzz) b21
      (s1, b23)   = addNode OpAlu i64Ty r3 [gNz, gFb] (ArgAlu AluAdd) b22
      (s2, b24)   = addNode OpAlu i64Ty r3 [s1, gIb] (ArgAlu AluXor) b23
      (rt3, b25)  = addNode OpReturn TUnit r3 [s2] ArgNone b24
      -- r4: out of bounds -> return gNz + gFb
      (s3, b26)   = addNode OpAlu i64Ty r4 [gNz, gFb] (ArgAlu AluAdd) b25
      (rt4, b27)  = addNode OpReturn TUnit r4 [s3] ArgNone b26
      bDone = addRgn r0 Nothing RgnFnBody [pX, pI] [] sw0
            $ addRgn r1 (Just r0) RgnSwitchArm [] [] rt1
            $ addRgn r2 (Just r0) RgnSwitchArm [] [gNz, gFb] sw1
            $ addRgn r3 (Just r2) RgnSwitchArm [] [gIb] rt3
            $ addRgn r4 (Just r2) RgnSwitchArm [] [] rt4 b27
  pure (finishFn "zone_checked" [(i64Ty, Borrow), (i64Ty, Borrow)] i64Ty r0 bDone)

------------------------------------------------------------------------------
-- 4. Floating-Point FpStrict vs FpAllowContract Function Generator
------------------------------------------------------------------------------

genFpFn : Gen FnGraph
genFpFn = withSpan (CustomSpan "fp-fma") $ do
  rightOrder <- genBool
  explicitFma <- genBool
  let (r0, b0) = allocRgn emptyBuilder
      (pa, b1) = addNode OpParam TF64 r0 [] (ArgParamSlot 0 Borrow) b0
      (pb, b2) = addNode OpParam TF64 r0 [] (ArgParamSlot 1 Borrow) b1
      (pc, b3) = addNode OpParam TF64 r0 [] (ArgParamSlot 2 Borrow) b2
  if explicitFma
    then
      let (fm, b4)  = addNode OpAlu TF64 r0 [pa, pb, pc] (ArgAlu AluFma) b3
          (ml, b5)  = addNode OpAlu TF64 r0 [pa, pb] (ArgAlu AluFMul) b4
          (ad, b6)  = addNode OpAlu TF64 r0 (if rightOrder then [pc, ml] else [ml, pc]) (ArgAlu AluFAdd) b5
          (sm, b7)  = addNode OpAlu TF64 r0 [fm, ad] (ArgAlu AluFAdd) b6
          (rt, b8)  = addNode OpReturn TUnit r0 [sm] ArgNone b7
          bDone     = addRgn r0 Nothing RgnFnBody [pa, pb, pc] [] rt b8
      in pure (finishFn "fp_fma_test" [(TF64, Borrow), (TF64, Borrow), (TF64, Borrow)] TF64 r0 bDone)
    else
      let (ml, b4)  = addNode OpAlu TF64 r0 [pa, pb] (ArgAlu AluFMul) b3
          (ad, b5)  = addNode OpAlu TF64 r0 (if rightOrder then [pc, ml] else [ml, pc]) (ArgAlu AluFAdd) b4
          (rt, b6)  = addNode OpReturn TUnit r0 [ad] ArgNone b5
          bDone     = addRgn r0 Nothing RgnFnBody [pa, pb, pc] [] rt b6
      in pure (finishFn "fp_fma_test" [(TF64, Borrow), (TF64, Borrow), (TF64, Borrow)] TF64 r0 bDone)

------------------------------------------------------------------------------
-- 5. New 45-Op Hardware Nodes Generator (MMA, Shuffle, AsyncCopy+Wait, TVec(TPacked4))
------------------------------------------------------------------------------

genHw45KernelFn : Gen FnGraph
genHw45KernelFn = withSpan (CustomSpan "hw45-kernel") $ do
  mmaSh  <- pickFromVect [Mma8x8x8, Mma16x8x16, Mma16x8x64, Mma32x32, Mma256x256]
  mmaDt  <- pickFromVect [MmaF16F32, MmaBF16F32, MmaF32, MmaF8E4M3F32, MmaMxf4F32, MmaS8S32]
  shMode <- pickFromVect [ShflXor, ShflDown, ShflUp, ShflIdx, ShflBroadcast]
  cpKind <- pickFromVect [CopyGlobalToShared, CopyTma2D, CopyVmemDma, CopyIciSend, CopyPeerStore]
  let vecP4 = TVec 16 (TPacked4 P4E2M1)
      (r0, b0)  = allocRgn emptyBuilder
      (rRes, b1) = allocRgn b0
      (rCan, b2) = allocRgn b1
      (pA, b3)  = addNode OpParam vecP4 r0 [] (ArgParamSlot 0 Borrow) b2
      (pB, b4)  = addNode OpParam vecP4 r0 [] (ArgParamSlot 1 Borrow) b3
      (pAcc, b5) = addNode OpParam TF32 r0 [] (ArgParamSlot 2 Borrow) b4
      (pScA, b6) = addNode OpParam TF8E4M3 r0 [] (ArgParamSlot 3 Borrow) b5
      (pScB, b7) = addNode OpParam TF8E4M3 r0 [] (ArgParamSlot 4 Borrow) b6
      (pLane, b8) = addNode OpParam i32Ty r0 [] (ArgParamSlot 5 Borrow) b7
      mmaSrcs   = case mmaDt of
                    MmaMxf4F32 => [pA, pB, pAcc, pScA, pScB]
                    _          => [pA, pB, pAcc]
      (mm, b9)  = addNode OpMma TF32 r0 mmaSrcs (ArgMma mmaSh mmaDt) b8
      (sh, b10) = addNode OpShuffle TF32 r0 [mm, pLane] (ArgShuffle shMode) b9
      (cLen, b11) = addNode OpConst i64Ty r0 [] (ArgConst (CBits W64 Signed 64)) b10
      (cp, b12) = addNode OpAsyncCopy THandle r0 [pA, pB, cLen] (ArgAsyncCopy cpKind) b11
      (wt, b13) = addNode OpWait TUnit r0 [cp] (ArgWait rRes rCan) b12
      -- Resume region rRes(v : TUnit) -> return sh
      (pV, b14) = addNode OpParam TUnit rRes [] (ArgParamSlot 0 Owned) b13
      (rt1, b15) = addNode OpReturn TUnit rRes [sh] ArgNone b14
      -- Cancel region rCan() -> return pAcc
      (rt2, b16) = addNode OpReturn TUnit rCan [pAcc] ArgNone b15
      bDone = addRgn r0 Nothing RgnFnBody [pA, pB, pAcc, pScA, pScB, pLane] [mm, sh, cp] wt
            $ addRgn rRes (Just r0) RgnWaitResume [pV] [] rt1
            $ addRgn rCan (Just r0) RgnWaitCancel [] [] rt2 b16
  pure (finishFn "hw45_kernel"
          [ (vecP4, Borrow), (vecP4, Borrow), (TF32, Borrow)
          , (TF8E4M3, Borrow), (TF8E4M3, Borrow), (i32Ty, Borrow) ]
          TF32 r0 bDone)

||| Executable `i64`-typed 45-op hardware node helper (runs in both `runMiddleEnd` & `UOp.Eval`!).
genHw45ExecFn : Gen FnGraph
genHw45ExecFn = withSpan (CustomSpan "hw45-exec") $ do
  mmaSh  <- pickFromVect [Mma8x8x8, Mma16x8x16, Mma16x8x64]
  mmaDt  <- pickFromVect [MmaF16F32, MmaMxf4F32, MmaS8S32]
  shMode <- pickFromVect [ShflXor, ShflDown, ShflUp, ShflIdx, ShflBroadcast]
  cpKind <- pickFromVect [CopyGlobalToShared, CopyPeerStore, CopyTma2D]
  let (r0, b0)   = allocRgn emptyBuilder
      (rRes, b1) = allocRgn b0
      (rCan, b2) = allocRgn b1
      (pA, b3)   = addNode OpParam i64Ty r0 [] (ArgParamSlot 0 Borrow) b2
      (pB, b4)   = addNode OpParam i64Ty r0 [] (ArgParamSlot 1 Borrow) b3
      (pAcc, b5) = addNode OpParam i64Ty r0 [] (ArgParamSlot 2 Borrow) b4
      (c1, b6)   = addNode OpConst i32Ty r0 [] (ArgConst (CBits W32 Signed 1)) b5
      mmaSrcs    = case mmaDt of
                     MmaMxf4F32 => [pA, pB, pAcc, pA, pB]
                     _          => [pA, pB, pAcc]
      (mm, b7)   = addNode OpMma i64Ty r0 mmaSrcs (ArgMma mmaSh mmaDt) b6
      (sh, b8)   = addNode OpShuffle i64Ty r0 [mm, c1] (ArgShuffle shMode) b7
      (cp, b9)   = addNode OpAsyncCopy THandle r0 [pA, pB, pAcc] (ArgAsyncCopy cpKind) b8
      (wt, b10)  = addNode OpWait TUnit r0 [cp] (ArgWait rRes rCan) b9
      (pV, b11)  = addNode OpParam TUnit rRes [] (ArgParamSlot 0 Owned) b10
      (rt1, b12) = addNode OpReturn TUnit rRes [sh] ArgNone b11
      (rt2, b13) = addNode OpReturn TUnit rCan [pAcc] ArgNone b12
      bDone = addRgn r0 Nothing RgnFnBody [pA, pB, pAcc] [mm, sh, cp] wt
            $ addRgn rRes (Just r0) RgnWaitResume [pV] [] rt1
            $ addRgn rCan (Just r0) RgnWaitCancel [] [] rt2 b13
  pure (finishFn "hw45_exec" [(i64Ty, Borrow), (i64Ty, Borrow), (i64Ty, Borrow)] i64Ty r0 bDone)

------------------------------------------------------------------------------
-- 6. ADT, FBIP Reset/Reuse, DropSpec & ExpandReuse Subsystem Generator
------------------------------------------------------------------------------

||| Generate `transform_opt(o : Owned Opt, delta : i64) -> Opt` and `read_opt(o : Owned Opt) -> i64`:
||| - `transform_opt` switches on `sum#5` (`None | SomeA(i64, Box) | SomeB(i64, Box)`):
|||   either same-ctor reuse (`SomeA -> SomeA` with unchanged `Box` field -> `nfReuseSameCtor`!)
|||   or cross-ctor same-size reuse (`SomeA -> SomeB`, `SomeB -> SomeA`) or replacing `Box` (triggers `DropSpec` on dead `Box`!).
genAdtReuseFns : (allowStaticCell : Bool) -> (allowWhereHeap : Bool) -> Gen (List FnGraph, String)
genAdtReuseFns allowStaticCell allowWhereHeap = withSpan (CustomSpan "adt-reuse") $ do
  crossCtor <- genBool
  replaceBox <- genBool
  sharedCase <- genBool
  useStatic <- if allowStaticCell then genBool else pure False
  useWhere  <- if allowWhereHeap && not useStatic then genBool else pure False
  deltaOp <- pickFromVect [AluAdd, AluXor, AluSub]
  -- 1. transform_opt(o : Owned Opt, d : Borrow i64) -> Opt
  let (r0, b0)  = allocRgn emptyBuilder
      (rN, b1)  = allocRgn b0
      (rA, b2)  = allocRgn b1
      (rB, b3)  = allocRgn b2
      (pO, b4)  = addNode OpParam optTy r0 [] (ArgParamSlot 0 Owned) b3
      (pD, b5)  = addNode OpParam i64Ty r0 [] (ArgParamSlot 1 Borrow) b4
      (tg, b6)  = addNode OpTag u32Ty r0 [pO] ArgNone b5
      (sw, b7)  = addNode OpSwitch TUnit r0 [tg] (ArgSwitch [(0, rN), (1, rA)] rB) b6
      -- rN: None -> None
      (cN, b8)  = addNode OpConst optTy rN [] (ArgConst (CAtom 5 0)) b7
      (rtN, b9) = addNode OpReturn TUnit rN [cN] ArgNone b8
      -- rA: SomeA(x, bx) -> SomeA/SomeB(x `op` d, bx or fresh Box)
      (fAx, b10) = addNode OpField i64Ty rA [pO] (ArgField 5 1 0) b9
      (fAb, b11) = addNode OpField boxTy rA [pO] (ArgField 5 1 1) b10
      (nxA, b12) = addNode OpAlu i64Ty rA [fAx, pD] (ArgAlu deltaOp) b11
      dstCtorA = the Nat (if crossCtor then 2 else 1)
      (newBoxA, stmtsA, b13) =
        if replaceBox
          then let (bv, bt1) = addNode OpField i64Ty rA [fAb] (ArgField 2 0 0) b12
                   (bv2, bt2) = addNode OpAlu i64Ty rA [bv, pD] (ArgAlu AluAdd) bt1
                   (nb, bt3) = addNode OpCon boxTy rA [bv2] (ArgCon 2 0 0) bt2
               in (nb, the (List UOpId) [fAx, fAb, bv, nb], bt3)
          else (fAb, the (List UOpId) [fAx, fAb], b12)
      (conA, b14) = addNode OpCon optTy rA [nxA, newBoxA] (ArgCon 5 dstCtorA 0) b13
      (rtA, b15)  = addNode OpReturn TUnit rA [conA] ArgNone b14
      -- rB: SomeB(x, bx) -> SomeA(x + boxVal, bx)
      (fBx, b16) = addNode OpField i64Ty rB [pO] (ArgField 5 2 0) b15
      (fBb, b17) = addNode OpField boxTy rB [pO] (ArgField 5 2 1) b16
      (bVal, b18) = addNode OpField i64Ty rB [fBb] (ArgField 2 0 0) b17
      (nxB, b19) = addNode OpAlu i64Ty rB [fBx, bVal] (ArgAlu AluAdd) b18
      (conB, b20) = addNode OpCon optTy rB [nxB, fBb] (ArgCon 5 1 0) b19
      (rtB, b21)  = addNode OpReturn TUnit rB [conB] ArgNone b20
      bTr = addRgn r0 Nothing RgnFnBody [pO, pD] [tg] sw
          $ addRgn rN (Just r0) RgnSwitchArm [] [] rtN
          $ addRgn rA (Just r0) RgnSwitchArm [] (stmtsA ++ [conA]) rtA
          $ addRgn rB (Just r0) RgnSwitchArm [] [fBx, fBb, bVal, conB] rtB b21
      trFg = finishFn "transform_opt" [(optTy, Owned), (i64Ty, Borrow)] optTy r0 bTr

  -- 2. read_opt(o : Owned Opt) -> i64 (borrows o, reads fields -> drops if owned!)
  let (q0, c0)  = allocRgn emptyBuilder
      (qN, c1)  = allocRgn c0
      (qA, c2)  = allocRgn c1
      (qB, c3)  = allocRgn c2
      (qo, c4)  = addNode OpParam optTy q0 [] (ArgParamSlot 0 Owned) c3
      (qt, c5)  = addNode OpTag u32Ty q0 [qo] ArgNone c4
      (qs, c6)  = addNode OpSwitch TUnit q0 [qt] (ArgSwitch [(0, qN), (1, qA)] qB) c5
      (z0, c7)  = addNode OpConst i64Ty qN [] (ArgConst (CBits W64 Signed 0)) c6
      (qr0, c8) = addNode OpReturn TUnit qN [z0] ArgNone c7
      (qa1, c9) = addNode OpField i64Ty qA [qo] (ArgField 5 1 0) c8
      (qa2, c10) = addNode OpField boxTy qA [qo] (ArgField 5 1 1) c9
      (qa3, c11) = addNode OpField i64Ty qA [qa2] (ArgField 2 0 0) c10
      (qaS, c12) = addNode OpAlu i64Ty qA [qa1, qa3] (ArgAlu AluAdd) c11
      (qr1, c13) = addNode OpReturn TUnit qA [qaS] ArgNone c12
      (qb1, c14) = addNode OpField i64Ty qB [qo] (ArgField 5 2 0) c13
      (qb2, c15) = addNode OpField boxTy qB [qo] (ArgField 5 2 1) c14
      (qb3, c16) = addNode OpField i64Ty qB [qb2] (ArgField 2 0 0) c15
      (qbS, c17) = addNode OpAlu i64Ty qB [qb1, qb3] (ArgAlu AluXor) c16
      (qr2, c18) = addNode OpReturn TUnit qB [qbS] ArgNone c17
      cRd = addRgn q0 Nothing RgnFnBody [qo] [qt] qs
          $ addRgn qN (Just q0) RgnSwitchArm [] [] qr0
          $ addRgn qA (Just q0) RgnSwitchArm [] [qa1, qa2, qa3] qr1
          $ addRgn qB (Just q0) RgnSwitchArm [] [qb1, qb2, qb3] qr2 c18
      rdFg = finishFn "read_opt" [(optTy, Owned)] i64Ty q0 cRd

  -- 3. read_box_rec(n : i64, bx : Borrow Box) -> i64 (self-recursive so Inline preserves StaticPromote cell!)
  let (rb0, g0) = allocRgn emptyBuilder
      (rb1, g1) = allocRgn g0
      (rb2, g2) = allocRgn g1
      (rn, g3)  = addNode OpParam i64Ty rb0 [] (ArgParamSlot 0 Borrow) g2
      (rbx, g4) = addNode OpParam boxTy rb0 [] (ArgParamSlot 1 Borrow) g3
      (rz, g5)  = addNode OpConst i64Ty rb0 [] (ArgConst (CBits W64 Signed 0)) g4
      (rle, g6) = addNode OpAlu TBool rb0 [rn, rz] (ArgAlu AluSLe) g5
      (rsw, g7) = addNode OpSwitch TUnit rb0 [rle] (ArgSwitch [(1, rb1)] rb2) g6
      (rfv, g8) = addNode OpField i64Ty rb1 [rbx] (ArgField 2 0 0) g7
      (rr1, g9) = addNode OpReturn TUnit rb1 [rfv] ArgNone g8
      (rk1, g10) = addNode OpConst i64Ty rb2 [] (ArgConst (CBits W64 Signed 1)) g9
      (rn1, g11) = addNode OpAlu i64Ty rb2 [rn, rk1] (ArgAlu AluSub) g10
      (rcl, g12) = addNode OpCall i64Ty rb2 [rn1, rbx] (ArgCall 2 "read_box_rec") g11
      (ra1, g13) = addNode OpAlu i64Ty rb2 [rcl, rk1] (ArgAlu AluAdd) g12
      (rr2, g14) = addNode OpReturn TUnit rb2 [ra1] ArgNone g13
      rbFg = finishFn "read_box_rec" [(i64Ty, Borrow), (boxTy, Borrow)] i64Ty rb0
               (addRgn rb0 Nothing RgnFnBody [rn, rbx] [] rsw
               $ addRgn rb1 (Just rb0) RgnSwitchArm [] [rfv] rr1
               $ addRgn rb2 (Just rb0) RgnSwitchArm [] [rcl] rr2 g14)

  -- 4. adt_driver(x : i64, y : i64) -> i64
  -- Builds fresh Box + SomeA (or closed-constant static cell when `useStatic`), runs transform_opt
  -- under EITHER unique (rc==1) or shared (rc==2) ownership!
  let (d0, e0)  = allocRgn emptyBuilder
      (dx, e1)  = addNode OpParam i64Ty d0 [] (ArgParamSlot 0 Borrow) e0
      (dy, e2)  = addNode OpParam i64Ty d0 [] (ArgParamSlot 1 Borrow) e1
      (drStmts, drRet, eEnd) =
        if useWhere
          then -- Two DYNAMIC Box cells selected via `OpWhere boxTy` (pure tracked-operand op
               -- anchored into `stmts[]` by `PerceusLive.anchorFloatingHeapReadsST`,
               -- independent of `StaticPromote`).
               let (k1, s1)   = addNode OpConst i64Ty d0 [] (ArgConst (CBits W64 Signed 1)) e2
                   (nDy, s2)  = addNode OpAlu i64Ty d0 [dy, k1] (ArgAlu AluAnd) s1
                   (bit, s3)  = addNode OpAlu TBool d0 [dx, k1] (ArgAlu AluSLt) s2
                   (b1, s4)   = addNode OpCon boxTy d0 [dx] (ArgCon 2 0 0) s3
                   (b2, s5)   = addNode OpCon boxTy d0 [dy] (ArgCon 2 0 0) s4
                   (sel, s6)  = addNode OpWhere boxTy d0 [bit, b1, b2] ArgNone s5
                   (fv, s7)   = addNode OpCall i64Ty d0 [nDy, sel] (ArgCall 2 "read_box_rec") s6
                   (sm, s8)   = addNode OpAlu i64Ty d0 [fv, dx] (ArgAlu AluAdd) s7
                   (rt, s9)   = addNode OpReturn TUnit d0 [sm] ArgNone s8
               in (the (List UOpId) [b1, b2, fv], rt, s9)
          else if useStatic
          then -- Two closed-constant cells joined into a Borrow RgnJoin param (`ArgParamSlot 0 Borrow`),
               -- surviving Rewrite/Inline constructor-specialization so StaticPromote marks both
               -- with `nfStaticCell = 1` and Perceus emits ZERO `OpDrop`!
               let (dJ, s1)   = allocRgn e2
                   (dT, s2)   = allocRgn s1
                   (dF, s3)   = allocRgn s2
                   (pBx, s4)  = addNode OpParam boxTy dJ [] (ArgParamSlot 0 Borrow) s3
                   (k1m, s5)  = addNode OpConst i64Ty dJ [] (ArgConst (CBits W64 Signed 1)) s4
                   (nDy, s6)  = addNode OpAlu i64Ty dJ [dy, k1m] (ArgAlu AluAnd) s5
                   (fv, s7)   = addNode OpCall i64Ty dJ [nDy, pBx] (ArgCall 2 "read_box_rec") s6
                   (sm, s8)   = addNode OpAlu i64Ty dJ [fv, dx] (ArgAlu AluAdd) s7
                   (rtJ, s9)  = addNode OpReturn TUnit dJ [sm] ArgNone s8
                   (jn, s10)  = addNode OpJoin TUnit d0 [] (ArgRegion dJ) s9
                   (k1, s11)  = addNode OpConst i64Ty d0 [] (ArgConst (CBits W64 Signed 1)) s10
                   (bit, s12) = addNode OpAlu i64Ty d0 [dx, k1] (ArgAlu AluAnd) s11
                   (sw, s13)  = addNode OpSwitch TUnit d0 [bit] (ArgSwitch [(1, dT)] dF) s12
                   (c42, s14) = addNode OpConst i64Ty dT [] (ArgConst (CBits W64 Signed 42)) s13
                   (b42, s15) = addNode OpCon boxTy dT [c42] (ArgCon 2 0 0) s14
                   (jmT, s16) = addNode OpJump TUnit dT [b42] (ArgJump dJ) s15
                   (c99, s17) = addNode OpConst i64Ty dF [] (ArgConst (CBits W64 Signed 99)) s16
                   (b99, s18) = addNode OpCon boxTy dF [c99] (ArgCon 2 0 0) s17
                   (jmF, s19) = addNode OpJump TUnit dF [b99] (ArgJump dJ) s18
                   s20 = addRgn dJ (Just d0) RgnJoin [pBx] [fv] rtJ
                       $ addRgn dT (Just d0) RgnSwitchArm [] [b42] jmT
                       $ addRgn dF (Just d0) RgnSwitchArm [] [b99] jmF s19
               in (the (List UOpId) [jn], sw, s20)
          else
            let (bx, e3)  = addNode OpCon boxTy d0 [dy] (ArgCon 2 0 0) e2
                (op1, e4) = addNode OpCon optTy d0 [dx, bx] (ArgCon 5 1 0) e3
            in if sharedCase
              then -- Shared path: read_opt(op1) AND transform_opt(op1, dy) AND read_opt(op2)!
                let (op2, t1) = addNode OpCall optTy d0 [op1, dy] (ArgCall 0 "transform_opt") e4
                    (v1, t2)  = addNode OpCall i64Ty d0 [op1] (ArgCall 1 "read_opt") t1
                    (v2, t3)  = addNode OpCall i64Ty d0 [op2] (ArgCall 1 "read_opt") t2
                    (sm, t4)  = addNode OpAlu i64Ty d0 [v1, v2] (ArgAlu AluAdd) t3
                    (rt, t5)  = addNode OpReturn TUnit d0 [sm] ArgNone t4
                in (the (List UOpId) [bx, op1, op2, v1, v2], rt, t5)
              else -- Unique path: transform_opt(transform_opt(op1, dy), dx) -> read_opt
                let (op2, t1) = addNode OpCall optTy d0 [op1, dy] (ArgCall 0 "transform_opt") e4
                    (op3, t2) = addNode OpCall optTy d0 [op2, dx] (ArgCall 0 "transform_opt") t1
                    (v2, t3)  = addNode OpCall i64Ty d0 [op3] (ArgCall 1 "read_opt") t2
                    (rt, t4)  = addNode OpReturn TUnit d0 [v2] ArgNone t3
                in (the (List UOpId) [bx, op1, op2, op3, v2], rt, t4)
      eDr = addRgn d0 Nothing RgnFnBody [dx, dy] drStmts drRet eEnd
      drFg = finishFn "adt_driver" [(i64Ty, Borrow), (i64Ty, Borrow)] i64Ty d0 eDr
  pure ([trFg, rdFg, rbFg, drFg], if useWhere then "adt(where-heap)" else if useStatic then "adt(static)" else if sharedCase then "adt(shared)" else "adt(uniq)")

||| Generate a binary-tree TRMC (`TrmcSplitWorker`) + nested `Box` (`DropSpec`) +
||| mutual tail-recursion (`musttail`) helper pair.
export
genTreeAndMutualFns : Gen (List FnGraph)
genTreeAndMutualFns = withSpan (CustomSpan "tree-trmc-mutual") $ do
  delta <- pickFromVect [1, 3, -2, 7]
  -- 1. tree_map(t : Owned Tree, d : Borrow i64) -> Tree
  --    Leaf(x) -> Leaf(x + d)
  --    Node(l, bx, r) -> Node(tree_map(l, d), bx, tree_map(r, d))  (triggers TrmcSplitWorker!)
  let (r0, b0)  = allocRgn emptyBuilder
      (rL, b1)  = allocRgn b0
      (rN, b2)  = allocRgn b1
      (pT, b3)  = addNode OpParam treeTy r0 [] (ArgParamSlot 0 Owned) b2
      (pD, b4)  = addNode OpParam i64Ty r0 [] (ArgParamSlot 1 Borrow) b3
      (tg, b5)  = addNode OpTag u32Ty r0 [pT] ArgNone b4
      (sw, b6)  = addNode OpSwitch TUnit r0 [tg] (ArgSwitch [(0, rL)] rN) b5
      -- rL: Leaf(x) -> Leaf(x + d)
      (fx, b7)  = addNode OpField i64Ty rL [pT] (ArgField 3 0 0) b6
      (nx, b8)  = addNode OpAlu i64Ty rL [fx, pD] (ArgAlu AluAdd) b7
      (cl, b9)  = addNode OpCon treeTy rL [nx] (ArgCon 3 0 0) b8
      (rl, b10) = addNode OpReturn TUnit rL [cl] ArgNone b9
      -- rN: Node(l, bx, r) -> Node(tree_map(l, d), bx, tree_map(r, d))
      (fl, b11) = addNode OpField treeTy rN [pT] (ArgField 3 1 0) b10
      (fb, b12) = addNode OpField boxTy rN [pT] (ArgField 3 1 1) b11
      (fr, b13) = addNode OpField treeTy rN [pT] (ArgField 3 1 2) b12
      (ml, b14) = addNode OpCall treeTy rN [fl, pD] (ArgCall 0 "tree_map") b13
      (mr, b15) = addNode OpCall treeTy rN [fr, pD] (ArgCall 0 "tree_map") b14
      (cn, b16) = addNode OpCon treeTy rN [ml, fb, mr] (ArgCon 3 1 0) b15
      (rn, b17) = addNode OpReturn TUnit rN [cn] ArgNone b16
      tMapFg = finishFn "tree_map" [(treeTy, Owned), (i64Ty, Borrow)] treeTy r0
                 (addRgn r0 Nothing RgnFnBody [pT, pD] [tg] sw
                 $ addRgn rL (Just r0) RgnSwitchArm [] [fx, cl] rl
                 $ addRgn rN (Just r0) RgnSwitchArm [] [fl, fb, fr, ml, mr, cn] rn b17)

  -- 2. tree_sum(t : Owned Tree) -> i64
  let (s0, c0)  = allocRgn emptyBuilder
      (sL, c1)  = allocRgn c0
      (sN, c2)  = allocRgn c1
      (st, c3)  = addNode OpParam treeTy s0 [] (ArgParamSlot 0 Owned) c2
      (stg, c4) = addNode OpTag u32Ty s0 [st] ArgNone c3
      (ssw, c5) = addNode OpSwitch TUnit s0 [stg] (ArgSwitch [(0, sL)] sN) c4
      (sfx, c6) = addNode OpField i64Ty sL [st] (ArgField 3 0 0) c5
      (srl, c7) = addNode OpReturn TUnit sL [sfx] ArgNone c6
      (sfl, c8) = addNode OpField treeTy sN [st] (ArgField 3 1 0) c7
      (sfb, c9) = addNode OpField boxTy sN [st] (ArgField 3 1 1) c8
      (sfr, c10) = addNode OpField treeTy sN [st] (ArgField 3 1 2) c9
      (sbv, c11) = addNode OpField i64Ty sN [sfb] (ArgField 2 0 0) c10
      (slv, c12) = addNode OpCall i64Ty sN [sfl] (ArgCall 1 "tree_sum") c11
      (srv, c13) = addNode OpCall i64Ty sN [sfr] (ArgCall 1 "tree_sum") c12
      (sa1, c14) = addNode OpAlu i64Ty sN [slv, sbv] (ArgAlu AluAdd) c13
      (sa2, c15) = addNode OpAlu i64Ty sN [sa1, srv] (ArgAlu AluAdd) c14
      (srn, c16) = addNode OpReturn TUnit sN [sa2] ArgNone c15
      tSumFg = finishFn "tree_sum" [(treeTy, Owned)] i64Ty s0
                 (addRgn s0 Nothing RgnFnBody [st] [stg] ssw
                 $ addRgn sL (Just s0) RgnSwitchArm [] [sfx] srl
                 $ addRgn sN (Just s0) RgnSwitchArm [] [sfl, sfb, sfr, sbv, slv, srv] srn c16)

  -- 3. tree_driver(x : i64) -> i64: builds 3-node tree, runs tree_map + tree_sum
  let (d0, e0)  = allocRgn emptyBuilder
      (dx, e1)  = addNode OpParam i64Ty d0 [] (ArgParamSlot 0 Borrow) e0
      (kd, e2)  = addNode OpConst i64Ty d0 [] (ArgConst (CBits W64 Signed (maskBits W64 delta))) e1
      (k1, e3)  = addNode OpConst i64Ty d0 [] (ArgConst (CBits W64 Signed 1)) e2
      (x1, e4)  = addNode OpAlu i64Ty d0 [dx, k1] (ArgAlu AluAdd) e3
      (lf1, e5) = addNode OpCon treeTy d0 [dx] (ArgCon 3 0 0) e4
      (lf2, e6) = addNode OpCon treeTy d0 [x1] (ArgCon 3 0 0) e5
      (bx1, e7) = addNode OpCon boxTy d0 [x1] (ArgCon 2 0 0) e6
      (nd1, e8) = addNode OpCon treeTy d0 [lf1, bx1, lf2] (ArgCon 3 1 0) e7
      (tm, e9)  = addNode OpCall treeTy d0 [nd1, kd] (ArgCall 0 "tree_map") e8
      (ts, e10) = addNode OpCall i64Ty d0 [tm] (ArgCall 1 "tree_sum") e9
      (rt, e11) = addNode OpReturn TUnit d0 [ts] ArgNone e10
      tDrvFg = finishFn "tree_driver" [(i64Ty, Borrow)] i64Ty d0
                 (addRgn d0 Nothing RgnFnBody [dx] [lf1, lf2, bx1, nd1, tm, ts] rt e11)

  -- 4. Mutual tail recursion: mut_even / mut_odd (tests NF_MUST_TAIL!)
  let (e0a, g0) = allocRgn emptyBuilder
      (e1a, g1) = allocRgn g0
      (e2a, g2) = allocRgn g1
      (ep, g3)  = addNode OpParam i64Ty e0a [] (ArgParamSlot 0 Borrow) g2
      (ez, g4)  = addNode OpConst i64Ty e0a [] (ArgConst (CBits W64 Signed 0)) g3
      (ele, g5) = addNode OpAlu TBool e0a [ep, ez] (ArgAlu AluSLe) g4
      (esw, g6) = addNode OpSwitch TUnit e0a [ele] (ArgSwitch [(1, e1a)] e2a) g5
      (ek1, g7) = addNode OpConst i64Ty e1a [] (ArgConst (CBits W64 Signed 1)) g6
      (ert, g8) = addNode OpReturn TUnit e1a [ek1] ArgNone g7
      (ec1, g9) = addNode OpConst i64Ty e2a [] (ArgConst (CBits W64 Signed 1)) g8
      (en1, g10) = addNode OpAlu i64Ty e2a [ep, ec1] (ArgAlu AluSub) g9
      (etc, g11) = addNode OpTailCall TUnit e2a [en1] (ArgCall 4 "mut_odd") g10
      evFg = finishFn "mut_even" [(i64Ty, Borrow)] i64Ty e0a
               (addRgn e0a Nothing RgnFnBody [ep] [] esw
               $ addRgn e1a (Just e0a) RgnSwitchArm [] [] ert
               $ addRgn e2a (Just e0a) RgnSwitchArm [] [] etc g11)

  let (o0a, h0) = allocRgn emptyBuilder
      (o1a, h1) = allocRgn h0
      (o2a, h2) = allocRgn h1
      (op, h3)  = addNode OpParam i64Ty o0a [] (ArgParamSlot 0 Borrow) h2
      (oz, h4)  = addNode OpConst i64Ty o0a [] (ArgConst (CBits W64 Signed 0)) h3
      (ole, h5) = addNode OpAlu TBool o0a [op, oz] (ArgAlu AluSLe) h4
      (osw, h6) = addNode OpSwitch TUnit o0a [ole] (ArgSwitch [(1, o1a)] o2a) h5
      (ort, h7) = addNode OpReturn TUnit o1a [oz] ArgNone h6
      (oc1, h8) = addNode OpConst i64Ty o2a [] (ArgConst (CBits W64 Signed 1)) h7
      (on1, h9) = addNode OpAlu i64Ty o2a [op, oc1] (ArgAlu AluSub) h8
      (ocl, h10) = addNode OpCall i64Ty o2a [on1] (ArgCall 3 "mut_even") h9
      (or2, h11) = addNode OpReturn TUnit o2a [ocl] ArgNone h10
      odFg = finishFn "mut_odd" [(i64Ty, Borrow)] i64Ty o0a
               (addRgn o0a Nothing RgnFnBody [op] [] osw
               $ addRgn o1a (Just o0a) RgnSwitchArm [] [] ort
               $ addRgn o2a (Just o0a) RgnSwitchArm [] [ocl] or2 h11)

  pure [tMapFg, tSumFg, tDrvFg, evFg, odFg]

||| Mutable `TLArray` + `OpStore` barrier eviction + `OpExchange` + `OpArrayUpdate` +
||| `StrWriter` + `MemoDelay`/`MemoForce` helper function.
export
genMutableMemBarrierFn : Gen FnGraph
genMutableMemBarrierFn = withSpan (CustomSpan "mutable-barrier") $ do
  delta <- pickFromVect [3, 7, -5, 11]
  let lArrTy = TLArray 1 i64Ty
      (r0, b0)   = allocRgn emptyBuilder
      (rUpd, b1) = allocRgn b0
      (rMem, b2) = allocRgn b1
      (pX, b3)   = addNode OpParam i64Ty r0 [] (ArgParamSlot 0 Borrow) b2
      (pY, b4)   = addNode OpParam i64Ty r0 [] (ArgParamSlot 1 Borrow) b3
      (k2, b5)   = addNode OpConst i64Ty r0 [] (ArgConst (CBits W64 Signed 2)) b4
      (k0, b6)   = addNode OpConst i64Ty r0 [] (ArgConst (CBits W64 Signed 0)) b5
      (k1, b7)   = addNode OpConst i64Ty r0 [] (ArgConst (CBits W64 Signed 1)) b6
      -- Alloc TLArray(2), store x at 0, load twice (CSE!), store y at 0 (MUST evict load!), load again!
      (arr, b8)  = addNode OpAlloc lArrTy r0 [k2] (ArgAlloc AllocHeapObject) b7
      (st1, b9)  = addNode OpStore TUnit r0 [arr, k0, pX] (ArgStore StoreRaw) b8
      (ld1, b10) = addNode OpLoad i64Ty r0 [arr, k0] (ArgLoad LoadBorrow) b9
      (ld2, b11) = addNode OpLoad i64Ty r0 [arr, k0] (ArgLoad LoadBorrow) b10
      (st2, b12) = addNode OpStore TUnit r0 [arr, k0, pY] (ArgStore StoreRaw) b11
      (ld3, b13) = addNode OpLoad i64Ty r0 [arr, k0] (ArgLoad LoadBorrow) b12
      -- Exchange slot 1 with pX, then ArrayUpdate slot 1 (+ delta), then Load slot 1
      (ex1, b14) = addNode OpExchange i64Ty r0 [arr, k1, pX] (ArgAtomic ScopeThread CacheDefault) b13
      (pu, b15)  = addNode OpParam i64Ty rUpd [] (ArgParamSlot 0 Owned) b14
      (kd, b16)  = addNode OpConst i64Ty rUpd [] (ArgConst (CBits W64 Signed (maskBits W64 delta))) b15
      (uAdd, b17) = addNode OpAlu i64Ty rUpd [pu, kd] (ArgAlu AluAdd) b16
      (rtU, b18) = addNode OpReturn TUnit rUpd [uAdd] ArgNone b17
      (au, b19)  = addNode OpArrayUpdate TUnit r0 [arr, k1] (ArgArrayUpdate rUpd) b18
      (ld4, b20) = addNode OpLoad i64Ty r0 [arr, k1] (ArgLoad LoadBorrow) b19
      -- MemoDelay (MemoConsume)
      (pm, b21)  = addNode OpParam i64Ty rMem [] (ArgParamSlot 0 Owned) b20
      (rtM, b22) = addNode OpReturn TUnit rMem [pm] ArgNone b21
      (md, b23)  = addNode OpMemoDelay (TMemo i64Ty) r0 [ld3] (ArgMemoDelay False rMem) b22
      (mf, b24)  = addNode OpMemoForce i64Ty r0 [md] (ArgMemoForce MemoConsume locFuzz) b23
      -- Combine all values so none are dead
      (s1, b25)  = addNode OpAlu i64Ty r0 [ld1, ld2] (ArgAlu AluAdd) b24
      (s2, b26)  = addNode OpAlu i64Ty r0 [s1, mf] (ArgAlu AluAdd) b25
      (s3, b27)  = addNode OpAlu i64Ty r0 [s2, ex1] (ArgAlu AluXor) b26
      (s4, b28)  = addNode OpAlu i64Ty r0 [s3, ld4] (ArgAlu AluAdd) b27
      (rt0, b29) = addNode OpReturn TUnit r0 [s4] ArgNone b28
      bDone = addRgn r0 Nothing RgnFnBody [pX, pY]
                [arr, st1, ld1, ld2, st2, ld3, ex1, au, ld4, md, mf] rt0
            $ addRgn rUpd (Just r0) RgnUpdateBody [pu] [] rtU
            $ addRgn rMem (Just r0) RgnMemo [pm] [] rtM b29
  pure (finishFn "mut_barrier_work" [(i64Ty, Borrow), (i64Ty, Borrow)] i64Ty r0 bDone)

------------------------------------------------------------------------------
-- 7. Closures & Defunctionalization Generator (`clos_work(flag, a, b, x) -> i64`)
------------------------------------------------------------------------------

genClosureFn : Gen FnGraph
genClosureFn = withSpan (CustomSpan "closures") $ do
  op1 <- pickFromVect [AluAdd, AluSub, AluXor]
  op2 <- pickFromVect [AluMul, AluAdd, AluXor]
  cLit <- pickFromVect [1, 3, 7, 13, -5]
  capHeapBox <- genBool
  applyTwice <- genBool
  let (r0, b0)  = allocRgn emptyBuilder
      (rJ, b1)  = allocRgn b0
      (rT, b2)  = allocRgn b1
      (rL1, b3) = allocRgn b2
      (rF, b4)  = allocRgn b3
      (rL2, b5) = allocRgn b4
      (pFl, b6) = addNode OpParam TBool r0 [] (ArgParamSlot 0 Borrow) b5
      (pA, b7)  = addNode OpParam i64Ty r0 [] (ArgParamSlot 1 Borrow) b6
      (pB, b8)  = addNode OpParam i64Ty r0 [] (ArgParamSlot 2 Borrow) b7
      (pX, b9)  = addNode OpParam i64Ty r0 [] (ArgParamSlot 3 Borrow) b8
      -- Join rJ(clos : TClosure 0): apply once or twice!
      (pCl, b10) = addNode OpParam (TClosure 0) rJ [] (ArgParamSlot 0 Owned) b9
      (app, b11) = addNode OpApply i64Ty rJ [pCl, pX] ArgNone b10
      (kL, b12)  = addNode OpConst i64Ty rJ [] (ArgConst (CBits W64 Signed (maskBits W64 cLit))) b11
      (jStmts, res, b13) =
        if applyTwice
          then let (app2, t1) = addNode OpApply i64Ty rJ [pCl, pA] ArgNone b12
                   (s1, t2)   = addNode OpAlu i64Ty rJ [app, app2] (ArgAlu AluAdd) t1
                   (s2, t3)   = addNode OpAlu i64Ty rJ [s1, kL] (ArgAlu AluAdd) t2
               in (the (List UOpId) [app, app2], s2, t3)
          else let (s1, t1) = addNode OpAlu i64Ty rJ [app, kL] (ArgAlu AluAdd) b12
               in (the (List UOpId) [app], s1, t1)
      (rtJ, b14) = addNode OpReturn TUnit rJ [res] ArgNone b13
      (jn, b15)  = addNode OpJoin TUnit r0 [] (ArgRegion rJ) b14
      -- Arm True rT: 0-capture lambda rL1(\u => u `op1` cLit)
      (lu1, b16) = addNode OpParam i64Ty rL1 [] (ArgParamSlot 0 Owned) b15
      (lk1, b17) = addNode OpConst i64Ty rL1 [] (ArgConst (CBits W64 Signed (maskBits W64 cLit))) b16
      (lo1, b18) = addNode OpAlu i64Ty rL1 [lu1, lk1] (ArgAlu op1) b17
      (lr1, b19) = addNode OpReturn TUnit rL1 [lo1] ArgNone b18
      (lm1, b20) = addNode OpLambda (TClosure 0) rT [] (ArgLambda 0 rL1) b19
      (jm1, b21) = addNode OpJump TUnit rT [lm1] (ArgJump rJ) b20
      -- Arm False rF: 2-capture lambda (either 2x i64 OR heap Box + i64!)
      armF : (List UOpId, List UOpId, List UOpId, UOpId, UOpId, ArenaBuilder)
      armF =
        if capHeapBox
          then let (bxCap, t1) = addNode OpCon boxTy rF [pA] (ArgCon 2 0 0) b21
                   (lu2, t2)   = addNode OpParam i64Ty rL2 [] (ArgParamSlot 0 Owned) t1
                   (lcBx, t3)  = addNode OpParam boxTy rL2 [] (ArgParamSlot 1 Owned) t2
                   (lcB, t4)   = addNode OpParam i64Ty rL2 [] (ArgParamSlot 2 Owned) t3
                   (bVal, t5)  = addNode OpField i64Ty rL2 [lcBx] (ArgField 2 0 0) t4
                   (lo2, t6)   = addNode OpAlu i64Ty rL2 [lu2, bVal] (ArgAlu op2) t5
                   (lo3, t7)   = addNode OpAlu i64Ty rL2 [lo2, lcB] (ArgAlu AluAdd) t6
                   (lr2', t8)  = addNode OpReturn TUnit rL2 [lo3] ArgNone t7
                   (lm2', t9)  = addNode OpLambda (TClosure 0) rF [bxCap, pB] (ArgLambda 0 rL2) t8
               in ([bxCap, lm2'], [lu2, lcBx, lcB], [bVal], lm2', lr2', t9)
          else let (lu2, t1)  = addNode OpParam i64Ty rL2 [] (ArgParamSlot 0 Owned) b21
                   (lcA, t2)  = addNode OpParam i64Ty rL2 [] (ArgParamSlot 1 Owned) t1
                   (lcB, t3)  = addNode OpParam i64Ty rL2 [] (ArgParamSlot 2 Owned) t2
                   (lo2, t4)  = addNode OpAlu i64Ty rL2 [lu2, lcA] (ArgAlu op2) t3
                   (lo3, t5)  = addNode OpAlu i64Ty rL2 [lo2, lcB] (ArgAlu AluAdd) t4
                   (lr2', t6) = addNode OpReturn TUnit rL2 [lo3] ArgNone t5
                   (lm2', t7) = addNode OpLambda (TClosure 0) rF [pA, pB] (ArgLambda 0 rL2) t6
               in ([lm2'], [lu2, lcA, lcB], [], lm2', lr2', t7)
  case armF of
       (rFStmts, rL2Params, rL2Stmts, lm2, lr2, b28) =>
         let (jm2, b29) = addNode OpJump TUnit rF [lm2] (ArgJump rJ) b28
             (sw, b30)  = addNode OpSwitch TUnit r0 [pFl] (ArgSwitch [(1, rT)] rF) b29
             bDone = addRgn r0 Nothing RgnFnBody [pFl, pA, pB, pX] [jn] sw
                   $ addRgn rJ (Just r0) RgnJoin [pCl] jStmts rtJ
                   $ addRgn rT (Just r0) RgnSwitchArm [] [lm1] jm1
                   $ addRgn rL1 (Just rT) RgnLambda [lu1] [] lr1
                   $ addRgn rF (Just r0) RgnSwitchArm [] rFStmts jm2
                   $ addRgn rL2 (Just rF) RgnLambda rL2Params rL2Stmts lr2 b30
         in pure (finishFn "clos_work"
                    [(TBool, Borrow), (i64Ty, Borrow), (i64Ty, Borrow), (i64Ty, Borrow)]
                    i64Ty r0 bDone)

------------------------------------------------------------------------------
-- 8. Loops, TRMC List/Tree Builders & AccumLoop Generator
------------------------------------------------------------------------------

genTrmcLoopFns : Gen (List FnGraph, Integer)
genTrmcLoopFns = withSpan (CustomSpan "trmc-loops") $ do
  listLen <- pickFromVect [2, 3, 4, 5, 6]
  mapDelta <- pickFromVect [1, 3, 5, -2, 7]
  accOp <- pickFromVect [AluAdd, AluXor]
  filterMode <- genBool
  -- 1. build_list(n : i64, acc : Owned List) -> List (Self-TailCall -> OpLoop!)
  let (r0, b0)  = allocRgn emptyBuilder
      (r1, b1)  = allocRgn b0
      (r2, b2)  = allocRgn b1
      (pN, b3)  = addNode OpParam i64Ty r0 [] (ArgParamSlot 0 Borrow) b2
      (pA, b4)  = addNode OpParam listTy r0 [] (ArgParamSlot 1 Owned) b3
      (c0, b5)  = addNode OpConst i64Ty r0 [] (ArgConst (CBits W64 Signed 0)) b4
      (le, b6)  = addNode OpAlu TBool r0 [pN, c0] (ArgAlu AluSLe) b5
      (sw, b7)  = addNode OpSwitch TUnit r0 [le] (ArgSwitch [(1, r1)] r2) b6
      (rt1, b8) = addNode OpReturn TUnit r1 [pA] ArgNone b7
      (cn, b9)  = addNode OpCon listTy r2 [pN, pA] (ArgCon 1 1 0) b8
      (c1, b10) = addNode OpConst i64Ty r2 [] (ArgConst (CBits W64 Signed 1)) b9
      (n1, b11) = addNode OpAlu i64Ty r2 [pN, c1] (ArgAlu AluSub) b10
      (tc, b12) = addNode OpTailCall TUnit r2 [n1, cn] (ArgCall 0 "build_list") b11
      buildFg   = finishFn "build_list" [(i64Ty, Borrow), (listTy, Owned)] listTy r0
                    (addRgn r0 Nothing RgnFnBody [pN, pA] [] sw
                    $ addRgn r1 (Just r0) RgnSwitchArm [] [] rt1
                    $ addRgn r2 (Just r0) RgnSwitchArm [] [cn] tc b12)

  -- 2. map_list(xs : Borrow List) -> List (TRMC: OpHole + OpLoop!)
  let (m0, c0)  = allocRgn emptyBuilder
      (m1, c1)  = allocRgn c0
      (m2, c2)  = allocRgn c1
      (mp, c3)  = addNode OpParam listTy m0 [] (ArgParamSlot 0 Borrow) c2
      (mt, c4)  = addNode OpTag u32Ty m0 [mp] ArgNone c3
      (ms, c5)  = addNode OpSwitch TUnit m0 [mt] (ArgSwitch [(0, m1)] m2) c4
      (mn, c6)  = addNode OpConst listTy m1 [] (ArgConst (CAtom 1 0)) c5
      (mr1, c7) = addNode OpReturn TUnit m1 [mn] ArgNone c6
      (fh, c8)  = addNode OpField i64Ty m2 [mp] (ArgField 1 1 0) c7
      (ft, c9)  = addNode OpField listTy m2 [mp] (ArgField 1 1 1) c8
      (kd, c10) = addNode OpConst i64Ty m2 [] (ArgConst (CBits W64 Signed (maskBits W64 mapDelta))) c9
      (nh, c11) = addNode OpAlu i64Ty m2 [fh, kd] (ArgAlu AluAdd) c10
      mapFg =
        if filterMode
          then let (m3, t1) = allocRgn c11
                   (m4, t2) = allocRgn t1
                   (k1, t3) = addNode OpConst i64Ty m2 [] (ArgConst (CBits W64 Signed 1)) t2
                   (od, t4) = addNode OpAlu i64Ty m2 [fh, k1] (ArgAlu AluAnd) t3
                   (sw2, t5) = addNode OpSwitch TUnit m2 [od] (ArgSwitch [(1, m3)] m4) t4
                   (rc, t6) = addNode OpCall listTy m3 [ft] (ArgCall 1 "map_list") t5
                   (cn, t7) = addNode OpCon listTy m3 [nh, rc] (ArgCon 1 1 0) t6
                   (rt3, t8) = addNode OpReturn TUnit m3 [cn] ArgNone t7
                   (tc4, t9) = addNode OpTailCall TUnit m4 [ft] (ArgCall 1 "map_list") t8
               in finishFn "map_list" [(listTy, Borrow)] listTy m0
                    (addRgn m0 Nothing RgnFnBody [mp] [mt] ms
                    $ addRgn m1 (Just m0) RgnSwitchArm [] [] mr1
                    $ addRgn m2 (Just m0) RgnSwitchArm [] [fh, ft] sw2
                    $ addRgn m3 (Just m2) RgnSwitchArm [] [rc, cn] rt3
                    $ addRgn m4 (Just m2) RgnSwitchArm [] [] tc4 t9)
          else let (rc, t1) = addNode OpCall listTy m2 [ft] (ArgCall 1 "map_list") c11
                   (cn, t2) = addNode OpCon listTy m2 [nh, rc] (ArgCon 1 1 0) t1
                   (rt2, t3) = addNode OpReturn TUnit m2 [cn] ArgNone t2
               in finishFn "map_list" [(listTy, Borrow)] listTy m0
                    (addRgn m0 Nothing RgnFnBody [mp] [mt] ms
                    $ addRgn m1 (Just m0) RgnSwitchArm [] [] mr1
                    $ addRgn m2 (Just m0) RgnSwitchArm [] [fh, ft, rc, cn] rt2 t3)

  -- 3. fold_list(xs : Owned List) -> i64 (Borrow -> Borrow + Tail AccumLoop!)
  let (s0, d0)  = allocRgn emptyBuilder
      (s1, d1)  = allocRgn d0
      (s2, d2)  = allocRgn d1
      (sp, d3)  = addNode OpParam listTy s0 [] (ArgParamSlot 0 Owned) d2
      (st, d4)  = addNode OpTag u32Ty s0 [sp] ArgNone d3
      (ss, d5)  = addNode OpSwitch TUnit s0 [st] (ArgSwitch [(0, s1)] s2) d4
      (sz, d6)  = addNode OpConst i64Ty s1 [] (ArgConst (CBits W64 Signed 0)) d5
      (sr1, d7) = addNode OpReturn TUnit s1 [sz] ArgNone d6
      (sh, d8)  = addNode OpField i64Ty s2 [sp] (ArgField 1 1 0) d7
      (sl, d9)  = addNode OpField listTy s2 [sp] (ArgField 1 1 1) d8
      (sc, d10) = addNode OpCall i64Ty s2 [sl] (ArgCall 2 "fold_list") d9
      (sa, d11) = addNode OpAlu i64Ty s2 [sh, sc] (ArgAlu accOp) d10
      (sr2, d12) = addNode OpReturn TUnit s2 [sa] ArgNone d11
      foldFg = finishFn "fold_list" [(listTy, Owned)] i64Ty s0
                 (addRgn s0 Nothing RgnFnBody [sp] [st] ss
                 $ addRgn s1 (Just s0) RgnSwitchArm [] [] sr1
                 $ addRgn s2 (Just s0) RgnSwitchArm [] [sh, sl, sc] sr2 d12)

  pure ([buildFg, mapFg, foldFg], listLen)

------------------------------------------------------------------------------
-- 9. Non-Tail Recursive Frame-Cycle Function (`rec_fib(n : i64) -> i64`)
------------------------------------------------------------------------------

genFrameCycleFn : Gen (FnGraph, Integer)
genFrameCycleFn = withSpan (CustomSpan "frame-cycle") $ do
  nVal <- pickFromVect [3, 4, 5, 6]
  combOp <- pickFromVect [AluAdd, AluXor]
  baseBump <- pickFromVect [0, 1, 2]
  let (r0, b0)  = allocRgn emptyBuilder
      (r1, b1)  = allocRgn b0
      (r2, b2)  = allocRgn b1
      (pN, b3)  = addNode OpParam i64Ty r0 [] (ArgParamSlot 0 Borrow) b2
      (k1, b4)  = addNode OpConst i64Ty r0 [] (ArgConst (CBits W64 Signed 1)) b3
      (le, b5)  = addNode OpAlu TBool r0 [pN, k1] (ArgAlu AluSLe) b4
      (sw, b6)  = addNode OpSwitch TUnit r0 [le] (ArgSwitch [(1, r1)] r2) b5
      (kb, b7)  = addNode OpConst i64Ty r1 [] (ArgConst (CBits W64 Signed baseBump)) b6
      (br, b8)  = addNode OpAlu i64Ty r1 [pN, kb] (ArgAlu AluAdd) b7
      (rt1, b9) = addNode OpReturn TUnit r1 [br] ArgNone b8
      (n1, b10) = addNode OpAlu i64Ty r2 [pN, k1] (ArgAlu AluSub) b9
      (c1, b11) = addNode OpCall i64Ty r2 [n1] (ArgCall 0 "rec_fib") b10
      (k2, b12) = addNode OpConst i64Ty r2 [] (ArgConst (CBits W64 Signed 2)) b11
      (n2, b13) = addNode OpAlu i64Ty r2 [pN, k2] (ArgAlu AluSub) b12
      (c2, b14) = addNode OpCall i64Ty r2 [n2] (ArgCall 0 "rec_fib") b13
      (sm, b15) = addNode OpAlu i64Ty r2 [c1, c2] (ArgAlu combOp) b14
      (rt2, b16) = addNode OpReturn TUnit r2 [sm] ArgNone b15
      fg = finishFn "rec_fib" [(i64Ty, Borrow)] i64Ty r0
             (addRgn r0 Nothing RgnFnBody [pN] [] sw
             $ addRgn r1 (Just r0) RgnSwitchArm [] [] rt1
             $ addRgn r2 (Just r0) RgnSwitchArm [] [c1, c2] rt2 b16)
  pure (fg, nVal)

------------------------------------------------------------------------------
-- 10. Pull-Arrays, Rangeify, OpReduce & SoAUnbox Generators
------------------------------------------------------------------------------

genArrayFuseFn : Bool -> Gen FnGraph
genArrayFuseFn allowView = withSpan (CustomSpan "array-fuse") $ do
  ext <- pickFromVect [0, 1, 2, 3, 4, 5, 6]
  scale <- pickFromVect [2, 3, 5, -1]
  bias <- pickFromVect [1, 7, 10, -3]
  acOp <- pickFromVect [AcAdd, AcMin, AcMax, AcXor, AcOr]
  useView <- if allowView then genBool else pure False
  let arrTy = TArray 1 i64Ty
      (r0, b0)  = allocRgn emptyBuilder
      (rA, b1)  = allocRgn b0
      (rB, b2)  = allocRgn b1
      (rRed, b3) = allocRgn b2
      (pSeed, b4) = addNode OpParam i64Ty r0 [] (ArgParamSlot 0 Borrow) b3
      (kExt, b5)  = addNode OpConst i64Ty r0 [] (ArgConst (CBits W64 Signed ext)) b4
      -- rA: a[i] = i * scale + pSeed
      (paI, b6)  = addNode OpParam i64Ty rA [] (ArgParamSlot 0 Borrow) b5
      (kSc, b7)  = addNode OpConst i64Ty rA [] (ArgConst (CBits W64 Signed (maskBits W64 scale))) b6
      (am1, b8)  = addNode OpAlu i64Ty rA [paI, kSc] (ArgAlu AluMul) b7
      (aa1, b9)  = addNode OpAlu i64Ty rA [am1, pSeed] (ArgAlu AluAdd) b8
      (rtA, b10) = addNode OpReturn TUnit rA [aa1] ArgNone b9
      (arrA, b11) = addNode OpArrayBuild arrTy r0 [kExt] (ArgArrayBuild 1 rA) b10
      -- rB: b[j] = a[j] + bias (producer-consumer pull-array fusion!)
      (pbJ, b12) = addNode OpParam i64Ty rB [] (ArgParamSlot 0 Borrow) b11
      (ai, b13)  = addNode OpArrayIndex i64Ty rB [arrA, pbJ] ArgNone b12
      (kBi, b14) = addNode OpConst i64Ty rB [] (ArgConst (CBits W64 Signed (maskBits W64 bias))) b13
      (ba1, b15) = addNode OpAlu i64Ty rB [ai, kBi] (ArgAlu AluAdd) b14
      (rtB, b16) = addNode OpReturn TUnit rB [ba1] ArgNone b15
      (arrB, b17) = addNode OpArrayBuild arrTy r0 [kExt] (ArgArrayBuild 1 rB) b16
      -- Optional OpArrayView (stride 1, offset 0, extent ext) or direct arrB
      (srcArr, b18) =
        if useView
          then let (k0, t1) = addNode OpConst i64Ty r0 [] (ArgConst (CBits W64 Signed 0)) b17
                   (k1, t2) = addNode OpConst i64Ty r0 [] (ArgConst (CBits W64 Signed 1)) t1
               in addNode OpArrayView arrTy r0 [arrB, k0, kExt, k1] (ArgArrayView 1) t2
          else (arrB, b17)
      -- OpReduce over srcArr
      (kInit, b19) = addNode OpConst i64Ty r0 [] (ArgConst (CBits W64 Signed 0)) b18
      (prI, b20)  = addNode OpParam i64Ty rRed [] (ArgParamSlot 0 Borrow) b19
      (ri, b21)   = addNode OpArrayIndex i64Ty rRed [srcArr, prI] ArgNone b20
      (rtR, b22)  = addNode OpReturn TUnit rRed [ri] ArgNone b21
      (red, b23)  = addNode OpReduce i64Ty r0 [kExt, kInit] (ArgReduce acOp rRed) b22
      -- When ext > 0, also read element 0 and last element directly; when ext == 0, return red
      (r0Stmts, retVal, b29) =
        if ext > 0
          then let (k0, t1)    = addNode OpConst i64Ty r0 [] (ArgConst (CBits W64 Signed 0)) b23
                   (kLast, t2) = addNode OpConst i64Ty r0 [] (ArgConst (CBits W64 Signed (ext - 1))) t1
                   (e0, t3)    = addNode OpArrayIndex i64Ty r0 [arrB, k0] ArgNone t2
                   (eL, t4)    = addNode OpArrayIndex i64Ty r0 [arrB, kLast] ArgNone t3
                   (s1, t5)    = addNode OpAlu i64Ty r0 [e0, eL] (ArgAlu AluAdd) t4
                   (s2, t6)    = addNode OpAlu i64Ty r0 [s1, red] (ArgAlu AluXor) t5
               in (the (List UOpId) [arrA, arrB, red, e0, eL], s2, t6)
          else (the (List UOpId) [arrA, arrB, red], red, b23)
      (rt0, b30) = addNode OpReturn TUnit r0 [retVal] ArgNone b29
      bDone = addRgn r0 Nothing RgnFnBody [pSeed] r0Stmts rt0
            $ addRgn rA (Just r0) RgnArrayBody [paI] [] rtA
            $ addRgn rB (Just r0) RgnArrayBody [pbJ] [ai] rtB
            $ addRgn rRed (Just r0) RgnReduceBody [prI] [ri] rtR b30
  pure (finishFn "array_fuse_work" [(i64Ty, Borrow)] i64Ty r0 bDone)

||| Generate `StrWriter` Pass 1 (tail-recursive `SymStrConcat` accumulator) and
||| Pass 2 (self-recursive `pre ++ wrap(n-1) ++ post`) + `str_driver(n) -> i64`.
export
genStrWriterFns : Gen (List FnGraph)
genStrWriterFns = withSpan (CustomSpan "str-writer") $ do
  reps <- pickFromVect [0, 1, 2, 3, 4]
  tok  <- pickFromVect ["a", "xy", "012"]
  initS <- pickFromVect ["", "Z"]
  prependMode <- genBool
  -- 1. rep_tail(n : i64, s : Borrow TStr, acc : Owned TStr) -> TStr
  let (r0, b0)  = allocRgn emptyBuilder
      (r1, b1)  = allocRgn b0
      (r2, b2)  = allocRgn b1
      (pN, b3)  = addNode OpParam i64Ty r0 [] (ArgParamSlot 0 Borrow) b2
      (pS, b4)  = addNode OpParam TStr r0 [] (ArgParamSlot 1 Borrow) b3
      (pA, b5)  = addNode OpParam TStr r0 [] (ArgParamSlot 2 Owned) b4
      (c0, b6)  = addNode OpConst i64Ty r0 [] (ArgConst (CBits W64 Signed 0)) b5
      (le, b7)  = addNode OpAlu TBool r0 [pN, c0] (ArgAlu AluSLe) b6
      (sw, b8)  = addNode OpSwitch TUnit r0 [le] (ArgSwitch [(1, r1)] r2) b7
      (rt1, b9) = addNode OpReturn TUnit r1 [pA] ArgNone b8
      catArgs   = if prependMode then the (List UOpId) [pS, pA] else the (List UOpId) [pA, pS]
      (cat, b10) = addNode OpExtCall TStr r2 catArgs (extArg SymStrConcat) b9
      (c1, b11)  = addNode OpConst i64Ty r2 [] (ArgConst (CBits W64 Signed 1)) b10
      (n1, b12)  = addNode OpAlu i64Ty r2 [pN, c1] (ArgAlu AluSub) b11
      (tc, b13)  = addNode OpTailCall TUnit r2 [n1, pS, cat] (ArgCall 0 "rep_tail") b12
      repFg = finishFn "rep_tail" [(i64Ty, Borrow), (TStr, Borrow), (TStr, Owned)] TStr r0
                (addRgn r0 Nothing RgnFnBody [pN, pS, pA] [] sw
                $ addRgn r1 (Just r0) RgnSwitchArm [] [] rt1
                $ addRgn r2 (Just r0) RgnSwitchArm [] [cat] tc b13)
  -- 2. wrap_rec(n : i64) -> TStr
  let (w0, c0)  = allocRgn emptyBuilder
      (w1, c1)  = allocRgn c0
      (w2, c2)  = allocRgn c1
      (wp, c3)  = addNode OpParam i64Ty w0 [] (ArgParamSlot 0 Borrow) c2
      (wz, c4)  = addNode OpConst i64Ty w0 [] (ArgConst (CBits W64 Signed 0)) c3
      (wl, c5)  = addNode OpAlu TBool w0 [wp, wz] (ArgAlu AluSLe) c4
      (ws, c6)  = addNode OpSwitch TUnit w0 [wl] (ArgSwitch [(1, w1)] w2) c5
      (ws0, c7) = addNode OpConst TStr w1 [] (ArgConst (CStr "*")) c6
      (wr1, c8) = addNode OpReturn TUnit w1 [ws0] ArgNone c7
      (w1k, c9) = addNode OpConst i64Ty w2 [] (ArgConst (CBits W64 Signed 1)) c8
      (wn1, c10) = addNode OpAlu i64Ty w2 [wp, w1k] (ArgAlu AluSub) c9
      (wcl, c11) = addNode OpCall TStr w2 [wn1] (ArgCall 1 "wrap_rec") c10
      (wlp, c12) = addNode OpConst TStr w2 [] (ArgConst (CStr "(")) c11
      (wrp, c13) = addNode OpConst TStr w2 [] (ArgConst (CStr ")")) c12
      (wct, c14) = addNode OpExtCall TStr w2 [wlp, wcl, wrp] (extArg SymStrConcat) c13
      (wr2, c15) = addNode OpReturn TUnit w2 [wct] ArgNone c14
      wrapFg = finishFn "wrap_rec" [(i64Ty, Borrow)] TStr w0
                 (addRgn w0 Nothing RgnFnBody [wp] [] ws
                 $ addRgn w1 (Just w0) RgnSwitchArm [] [] wr1
                 $ addRgn w2 (Just w0) RgnSwitchArm [] [wcl, wct] wr2 c15)
  -- 3. str_driver() -> i64 (verifies BOTH lengths AND content order via SymStrCmp!)
  let (d0, e0)  = allocRgn emptyBuilder
      (kn, e1)  = addNode OpConst i64Ty d0 [] (ArgConst (CBits W64 Signed reps)) e0
      (kt, e2)  = addNode OpConst TStr d0 [] (ArgConst (CStr tok)) e1
      (ke, e3)  = addNode OpConst TStr d0 [] (ArgConst (CStr initS)) e2
      (s1, e4)  = addNode OpCall TStr d0 [kn, kt, ke] (ArgCall 0 "rep_tail") e3
      (s2, e5)  = addNode OpCall TStr d0 [kn] (ArgCall 1 "wrap_rec") e4
      (l1, e6)  = addNode OpExtCall i64Ty d0 [s1] (extArg SymStrLength) e5
      (l2, e7)  = addNode OpExtCall i64Ty d0 [s2] (extArg SymStrLength) e6
      (cm32, e8) = addNode OpExtCall i32Ty d0 [s1, s2] (extArg SymStrCmp) e7
      (cm, e8b)  = addNode OpCast i64Ty d0 [cm32] (ArgCast CastSExt) e8
      (sm0, e9)  = addNode OpAlu i64Ty d0 [l1, l2] (ArgAlu AluAdd) e8b
      (sm, e10)  = addNode OpAlu i64Ty d0 [sm0, cm] (ArgAlu AluXor) e9
      (dr, e11)  = addNode OpReturn TUnit d0 [sm] ArgNone e10
      drvFg = finishFn "str_driver" [] i64Ty d0
                (addRgn d0 Nothing RgnFnBody [] [s1, s2, l1, l2, cm32] dr e11)
  pure [repFg, wrapFg, drvFg]

||| Generate a 0-param pure CAF (`pure_caf() -> i64`) called twice in `idris_main`
||| to exercise `memoizePureCafs`.
export
genPureCafFns : Gen (List FnGraph)
genPureCafFns = withSpan (CustomSpan "pure-caf") $ do
  baseV <- pickFromVect [17, 21, 42, -9]
  let (w0, b0)  = allocRgn emptyBuilder
      (wp, b1)  = addNode OpParam i64Ty w0 [] (ArgParamSlot 0 Borrow) b0
      (k3, b2)  = addNode OpConst i64Ty w0 [] (ArgConst (CBits W64 Signed 3)) b1
      (k7, b3)  = addNode OpConst i64Ty w0 [] (ArgConst (CBits W64 Signed 7)) b2
      (m1, b4)  = addNode OpAlu i64Ty w0 [wp, k3] (ArgAlu AluMul) b3
      (a1, b5)  = addNode OpAlu i64Ty w0 [m1, k7] (ArgAlu AluAdd) b4
      (wr, b6)  = addNode OpReturn TUnit w0 [a1] ArgNone b5
      workFg = finishFn "caf_work" [(i64Ty, Borrow)] i64Ty w0
                 (addRgn w0 Nothing RgnFnBody [wp] [] wr b6)
      (c0, d0)  = allocRgn emptyBuilder
      (kb, d1)  = addNode OpConst i64Ty c0 [] (ArgConst (CBits W64 Signed (maskBits W64 baseV))) d0
      (cl, d2)  = addNode OpCall i64Ty c0 [kb] (ArgCall 0 "caf_work") d1
      (cr, d3)  = addNode OpReturn TUnit c0 [cl] ArgNone d2
      cafFg = finishFn "pure_caf" [] i64Ty c0
                (addRgn c0 Nothing RgnFnBody [] [cl] cr d3)
  pure [workFg, cafFg]

||| Generate a flat-product `TArray 1 pairTy` function exercising `SoAUnbox` + `ArraysFuse` + `Rangeify`.
genSoAUnboxFn : Gen FnGraph
genSoAUnboxFn = withSpan (CustomSpan "soa-unbox") $ do
  ext <- pickFromVect [2, 3, 4, 5]
  kA  <- pickFromVect [2, 3, 5]
  kB  <- pickFromVect [7, 11, -3]
  let pArrTy = TArray 1 pairTy
      (r0, b0)   = allocRgn emptyBuilder
      (rB, b1)   = allocRgn b0
      (pSeed, b2) = addNode OpParam i64Ty r0 [] (ArgParamSlot 0 Borrow) b1
      (kExt, b3) = addNode OpConst i64Ty r0 [] (ArgConst (CBits W64 Signed ext)) b2
      -- Array body: \i => MkPair(i * kA + pSeed, i + kB)
      (pi0, b4)  = addNode OpParam i64Ty rB [] (ArgParamSlot 0 Borrow) b3
      (cA, b5)   = addNode OpConst i64Ty rB [] (ArgConst (CBits W64 Signed kA)) b4
      (cB, b6)   = addNode OpConst i64Ty rB [] (ArgConst (CBits W64 Signed (maskBits W64 kB))) b5
      (m1, b7)   = addNode OpAlu i64Ty rB [pi0, cA] (ArgAlu AluMul) b6
      (v0, b8)   = addNode OpAlu i64Ty rB [m1, pSeed] (ArgAlu AluAdd) b7
      (v1, b9)   = addNode OpAlu i64Ty rB [pi0, cB] (ArgAlu AluAdd) b8
      (pc, b10)  = addNode OpCon pairTy rB [v0, v1] (ArgCon 4 0 0) b9
      (rtB, b11) = addNode OpReturn TUnit rB [pc] ArgNone b10
      (arr, b12) = addNode OpArrayBuild pArrTy r0 [kExt] (ArgArrayBuild 1 rB) b11
      -- Read first and last pair fields via OpField(OpArrayIndex arr idx)
      (i0, b13)  = addNode OpConst i64Ty r0 [] (ArgConst (CBits W64 Signed 0)) b12
      (iL, b14)  = addNode OpConst i64Ty r0 [] (ArgConst (CBits W64 Signed (ext - 1))) b13
      (el0, b15) = addNode OpArrayIndex pairTy r0 [arr, i0] ArgNone b14
      (f00, b16) = addNode OpField i64Ty r0 [el0] (ArgField 4 0 0) b15
      (f01, b17) = addNode OpField i64Ty r0 [el0] (ArgField 4 0 1) b16
      (elL, b18) = addNode OpArrayIndex pairTy r0 [arr, iL] ArgNone b17
      (fL0, b19) = addNode OpField i64Ty r0 [elL] (ArgField 4 0 0) b18
      (fL1, b20) = addNode OpField i64Ty r0 [elL] (ArgField 4 0 1) b19
      (s0, b21)  = addNode OpAlu i64Ty r0 [f00, f01] (ArgAlu AluAdd) b20
      (s1, b22)  = addNode OpAlu i64Ty r0 [fL0, fL1] (ArgAlu AluAdd) b21
      (tot, b23) = addNode OpAlu i64Ty r0 [s0, s1] (ArgAlu AluXor) b22
      (rt0, b24) = addNode OpReturn TUnit r0 [tot] ArgNone b23
      bDone = addRgn r0 Nothing RgnFnBody [pSeed] [arr, el0, f00, f01, elL, fL0, fL1] rt0
            $ addRgn rB (Just r0) RgnArrayBody [pi0] [pc] rtB b24
  pure (finishFn "soa_unbox_work" [(i64Ty, Borrow)] i64Ty r0 bDone)

------------------------------------------------------------------------------
-- 11. Whole-Module Swarm Generator (`genFuzzProgram`)
------------------------------------------------------------------------------

||| Steer a drawn `Swarm SwarmKnob` during the deterministic `Witness` phase
||| ONLY when `Pending PipeFeat` names an unreached required situation.
applyPendingSteer : Maybe (Pending PipeFeat) -> Swarm SwarmKnob -> Swarm SwarmKnob
applyPendingSteer Nothing sw = sw
applyPendingSteer (Just pend) (MkSwarm ws) = MkSwarm (mapWithIdx boost ws)
  where
    mapWithIdx : {n : Nat} -> (Fin n -> a -> a) -> Vect n a -> Vect n a
    mapWithIdx _ [] = []
    mapWithIdx f (x :: xs) = f FZ x :: mapWithIdx (\i => f (FS i)) xs

    boostKnob : SwarmKnob -> Bool
    boostKnob KArithCancel = pend.names HitAegraphElim
    boostKnob KDivConst    = pend.names HitDivConstNeg || pend.names HitDivConstPow2
                          || pend.names HitDivConstOdd || pend.names HitDivConstIntMin
    boostKnob KHwBitOps    = pend.names HitHwBitOps
    boostKnob KFpFma       = pend.names HitFpStrictFma
    boostKnob KAdtReuse    = pend.names HitReusePair || pend.names HitDropSpec
    boostKnob KClosures    = pend.names HitDefuncLambda
    boostKnob KTrmcLoops   = pend.names HitTrmcLoop || pend.names HitSelfOrAccumLoop
    boostKnob KFrameCycles = pend.names HitFrameCycle
    boostKnob KArrayFuse   = pend.names HitArrayFuse
    boostKnob KSoAUnbox    = pend.names HitSoAUnbox
    boostKnob KZoneGuards  = pend.names HitZoneGuardElim
    boostKnob KHw45Nodes   = pend.names HitMmaShflAsync

    boost : Fin 12 -> SwarmWeight -> SwarmWeight
    boost i w = if boostKnob (fromFin i) then Always else w

||| Build `idris_main() -> TUnit` calling all active subsystem helpers, combining
||| their `i64` outputs into one checksum, and printing it via `SymIoPutS`.
buildMainFn : Integer -> Integer -> Integer -> Bool
           -> Bool -> Bool -> Bool -> Bool -> Bool -> Bool -> Bool -> Bool
           -> Bool -> Bool -> Bool -> Bool
           -> Integer -> Integer
           -> FnGraph
buildMainFn seedA seedB seedC flag
            hasZone hasAdt hasClos hasTrmc hasTree hasFrame hasArr hasMutBar hasSoa hasStr hasCaf hasHwExec
            listLen fibN =
  let (r0, b0) = allocRgn emptyBuilder
      (cA, b1) = addNode OpConst i64Ty r0 [] (ArgConst (CBits W64 Signed (maskBits W64 seedA))) b0
      (cB, b2) = addNode OpConst i64Ty r0 [] (ArgConst (CBits W64 Signed (maskBits W64 seedB))) b1
      (cC, b3) = addNode OpConst i64Ty r0 [] (ArgConst (CBits W64 Signed (maskBits W64 seedC))) b2
      (cF, b4) = addNode OpConst TBool r0 [] (ArgConst (CBool flag)) b3
      -- Always call scalar_work(cA, cB, cC)
      (rSc, b5) = addNode OpCall i64Ty r0 [cA, cB, cC] (ArgCall 0 "scalar_work") b4
      st0 : (UOpId, List UOpId, ArenaBuilder)
      st0 = (rSc, [rSc], b5)

      addTerm : UOpId -> (UOpId, List UOpId, ArenaBuilder) -> (UOpId, List UOpId, ArenaBuilder)
      addTerm v (acc, ss, b) =
        let (acc', b1) = addNode OpAlu i64Ty r0 [acc, v] (ArgAlu AluAdd) b
        in (acc', ss ++ [v], b1)

      st1 = if hasZone
              then let (acc, ss, b) = st0
                       (cIdx, b1) = addNode OpConst i64Ty r0 [] (ArgConst (CBits W64 Signed 2)) b
                       (v, b2) = addNode OpCall i64Ty r0 [cA, cIdx] (ArgCall 0 "zone_checked") b1
                   in addTerm v (acc, ss, b2)
              else st0

      st2 = if hasAdt
              then let (acc, ss, b) = st1
                       (v, b1) = addNode OpCall i64Ty r0 [cA, cB] (ArgCall 0 "adt_driver") b
                   in addTerm v (acc, ss, b1)
              else st1

      st3 = if hasClos
              then let (acc, ss, b) = st2
                       (v, b1) = addNode OpCall i64Ty r0 [cF, cA, cB, cC] (ArgCall 0 "clos_work") b
                   in addTerm v (acc, ss, b1)
              else st2

      st4 = if hasTrmc
              then let (acc, ss, b) = st3
                       (kLen, b1) = addNode OpConst i64Ty r0 [] (ArgConst (CBits W64 Signed listLen)) b
                       (kNil, b2) = addNode OpConst listTy r0 [] (ArgConst (CAtom 1 0)) b1
                       (l1, b3)   = addNode OpCall listTy r0 [kLen, kNil] (ArgCall 0 "build_list") b2
                       (l2, b4)   = addNode OpCall listTy r0 [l1] (ArgCall 0 "map_list") b3
                       (v1, b5)   = addNode OpCall i64Ty r0 [l2] (ArgCall 0 "fold_list") b4
                       (v2, b6)   = addNode OpCall i64Ty r0 [l1] (ArgCall 0 "fold_list") b5
                       (sm, b7)   = addNode OpAlu i64Ty r0 [v1, v2] (ArgAlu AluAdd) b6
                       (acc', b8) = addNode OpAlu i64Ty r0 [acc, sm] (ArgAlu AluXor) b7
                   in (acc', ss ++ [l1, l2, v1, v2], b8)
              else st3

      st4b = if hasTree
               then let (acc, ss, b) = st4
                        (k5, b1) = addNode OpConst i64Ty r0 [] (ArgConst (CBits W64 Signed 5)) b
                        (vt, b2) = addNode OpCall i64Ty r0 [cA] (ArgCall 0 "tree_driver") b1
                        (ve, b3) = addNode OpCall i64Ty r0 [k5] (ArgCall 0 "mut_even") b2
                        (sm, b4) = addNode OpAlu i64Ty r0 [vt, ve] (ArgAlu AluAdd) b3
                        (acc', b5) = addNode OpAlu i64Ty r0 [acc, sm] (ArgAlu AluXor) b4
                    in (acc', ss ++ [vt, ve], b5)
               else st4

      st5 = if hasFrame
              then let (acc, ss, b) = st4b
                       (kN, b1) = addNode OpConst i64Ty r0 [] (ArgConst (CBits W64 Signed fibN)) b
                       (v, b2)  = addNode OpCall i64Ty r0 [kN] (ArgCall 0 "rec_fib") b1
                   in addTerm v (acc, ss, b2)
              else st4b

      st6 = if hasArr
              then let (acc, ss, b) = st5
                       (v, b1) = addNode OpCall i64Ty r0 [cA] (ArgCall 0 "array_fuse_work") b
                   in addTerm v (acc, ss, b1)
              else st5

      st6b = if hasMutBar
               then let (acc, ss, b) = st6
                        (v, b1) = addNode OpCall i64Ty r0 [cA, cB] (ArgCall 0 "mut_barrier_work") b
                    in addTerm v (acc, ss, b1)
               else st6

      st7 = if hasSoa
              then let (acc, ss, b) = st6b
                       (v, b1) = addNode OpCall i64Ty r0 [cB] (ArgCall 0 "soa_unbox_work") b
                   in addTerm v (acc, ss, b1)
              else st6b

      st7b = if hasStr
               then let (acc, ss, b) = st7
                        (v, b1) = addNode OpCall i64Ty r0 [] (ArgCall 0 "str_driver") b
                    in addTerm v (acc, ss, b1)
               else st7

      st7c = if hasCaf
               then let (acc, ss, b) = st7b
                        (v1, b1) = addNode OpCall i64Ty r0 [] (ArgCall 0 "pure_caf") b
                        (v2, b2) = addNode OpCall i64Ty r0 [] (ArgCall 0 "pure_caf") b1
                        (sm, b3) = addNode OpAlu i64Ty r0 [v1, v2] (ArgAlu AluAdd) b2
                        (acc', b4) = addNode OpAlu i64Ty r0 [acc, sm] (ArgAlu AluXor) b3
                    in (acc', ss ++ [v1, v2], b4)
               else st7b

      st8 = if hasHwExec
              then let (acc, ss, b) = st7c
                       (v, b1) = addNode OpCall i64Ty r0 [cA, cB, cC] (ArgCall 0 "hw45_exec") b
                   in addTerm v (acc, ss, b1)
              else st7c

  in case st8 of
       (finalAcc, allStmts, bF) =>
         let (pPut, bP1)  = addNode OpExtCall TUnit r0 [finalAcc] (extArg SymIoPutS) bF
             (cNl, bP2)   = addNode OpConst TChar r0 [] (ArgConst (CChar '\n')) bP1
             (pNl, bP3)   = addNode OpExtCall TUnit r0 [cNl] (extArg SymIoPutChar) bP2
             (cU, bP4)    = addNode OpConst TUnit r0 [] (ArgConst CUnit) bP3
             (rt, bP5)    = addNode OpReturn TUnit r0 [cU] ArgNone bP4
             bDone        = addRgn r0 Nothing RgnFnBody [] (allStmts ++ [pPut, pNl]) rt bP5
         in finishFn "idris_main" [] TUnit r0 bDone

||| Optional bug-isolation probes toggled per property so core exploration stays
||| green while each discovered `compiler/uop/` bug gets its own dedicated
||| property and pinned `minimal` shrunk `ReplayToken`.
public export
record GenProbes where
  constructor MkGenProbes
  probeArrayView  : Bool
  probeStaticCell : Bool
  probeWhereHeap  : Bool

public export
coreProbes : GenProbes
coreProbes = MkGenProbes False False False

||| Main swarm-driven 45-op `FuzzProgram` generator (with optional Witness-only steering).
public export
genFuzzProgramWith : GenProbes -> Maybe (Pending PipeFeat) -> Gen FuzzProgram
genFuzzProgramWith probes mPend = do
  swRaw <- genSwarm {f = SwarmKnob}
  let sw = applyPendingSteer mPend swRaw
  seedA <- genCornerI64
  seedB <- genCornerI64
  seedC <- genCornerI64
  flag  <- genBool
  nSteps <- pickNatRange 3 10
  (scFg, divC, usedBits) <- genScalarWorkFn sw nSteps
  doZone  <- swarmKeep sw KZoneGuards
  doAdt   <- swarmKeep sw KAdtReuse
  doClos  <- swarmKeep sw KClosures
  doTrmc  <- swarmKeep sw KTrmcLoops
  doTree  <- if doTrmc then genBool else pure False
  doFrame <- swarmKeep sw KFrameCycles
  doArr   <- swarmKeep sw KArrayFuse
  doMut   <- if doArr then genBool else pure False
  doSoa   <- swarmKeep sw KSoAUnbox
  doStr   <- genBool
  doCaf   <- genBool
  doFp    <- swarmKeep sw KFpFma
  doHw45  <- swarmKeep sw KHw45Nodes
  mZoneFg <- if doZone  then map Just genZoneGuardFn else pure Nothing
  (adtFgs, adtTag) <- if doAdt then genAdtReuseFns probes.probeStaticCell probes.probeWhereHeap else pure ([], "")
  mClosFg <- if doClos  then map Just genClosureFn else pure Nothing
  (trmcFgs, listLen) <- if doTrmc then genTrmcLoopFns else pure ([], 0)
  treeFgs <- if doTree  then genTreeAndMutualFns else pure []
  (mFrameFg, fibN) <- if doFrame then do (f, n) <- genFrameCycleFn; pure (Just f, n) else pure (Nothing, 0)
  mArrFg  <- if doArr   then map Just (genArrayFuseFn probes.probeArrayView) else pure Nothing
  mMutFg  <- if doMut   then map Just genMutableMemBarrierFn else pure Nothing
  mSoaFg  <- if doSoa   then map Just genSoAUnboxFn else pure Nothing
  strFgs  <- if doStr   then genStrWriterFns else pure []
  cafFgs  <- if doCaf   then genPureCafFns else pure []
  mFpFg   <- if doFp    then map Just genFpFn else pure Nothing
  mHwK    <- if doHw45  then map Just genHw45KernelFn else pure Nothing
  mHwEx   <- if doHw45  then map Just genHw45ExecFn else pure Nothing
  let mainFg = buildMainFn seedA seedB seedC flag
                 doZone doAdt doClos doTrmc doTree doFrame doArr doMut doSoa doStr doCaf doHw45
                 listLen fibN
      optList : Maybe a -> List a
      optList Nothing  = []
      optList (Just x) = [x]
      allFns = [scFg] ++ optList mZoneFg ++ adtFgs ++ optList mClosFg
               ++ trmcFgs ++ treeFgs ++ optList mFrameFg ++ optList mArrFg
               ++ optList mMutFg ++ optList mSoaFg ++ strFgs ++ cafFgs ++ optList mHwEx ++ [mainFg]
      rawTags : List String
      rawTags =
        [ "sc(" ++ show nSteps ++ ")"
        , if doZone then "zone" else ""
        , adtTag
        , if doClos then "clos" else ""
        , if doTrmc then "trmc" else ""
        , if doTree then "tree" else ""
        , if doFrame then "frame" else ""
        , if doArr then "arr" else ""
        , if doMut then "mut" else ""
        , if doSoa then "soa" else ""
        , if doStr then "str" else ""
        , if doCaf then "caf" else ""
        , if doFp then "fp" else ""
        , if doHw45 then "hw45" else ""
        ]
      tags = filter (/= "") rawTags
      desc = "FuzzProg[" ++ fastConcat (intersperse "," tags)
             ++ "; a=" ++ show seedA ++ ",b=" ++ show seedB ++ ",c=" ++ show seedC ++ "]"
  pure (MkFuzzProgram desc (MkUIRModule "idris_main" fuzzSums allFns)
          doFp mFpFg doHw45 mHwK divC usedBits (doFrame || doTree))

public export
genFuzzProgram : Maybe (Pending PipeFeat) -> Gen FuzzProgram
genFuzzProgram = genFuzzProgramWith coreProbes

||| Steered space exploring all 45-op passes without the 3 isolated known compiler bugs.
public export
fuzzProgramCoreSpace : Steered PipeFeat FuzzProgram
fuzzProgramCoreSpace = steered (genFuzzProgramWith coreProbes)

||| Steered space exercising `OpArrayView` over `OpArrayBuild` (Bug #1: `ArraysFuse`).
public export
fuzzProgramArrayViewSpace : Steered PipeFeat FuzzProgram
fuzzProgramArrayViewSpace = steered (genFuzzProgramWith (MkGenProbes True False False))

||| Steered space exercising closed-constant `StaticPromote` cells in `UOp.Eval` (Bug #3).
public export
fuzzProgramStaticSpace : Steered PipeFeat FuzzProgram
fuzzProgramStaticSpace = steered (genFuzzProgramWith (MkGenProbes False True False))

||| Steered space exercising tracked-type `OpWhere` anchored by `PerceusLive` in `UOp.Eval` (Bug #4).
public export
fuzzProgramWhereHeapSpace : Steered PipeFeat FuzzProgram
fuzzProgramWhereHeapSpace = steered (genFuzzProgramWith (MkGenProbes False False True))

------------------------------------------------------------------------------
-- 12. Native-Executable Differential Generator (`genNativeCase`)
------------------------------------------------------------------------------

||| Generate executable multi-function `UIRModule`s targeting native 4-way
||| differential compilation (`UOp.Eval` vs `--cgu=1` vs `--cgu=4` vs `--no-opt`).
||| Excludes GPU-only `OpMma`/`OpShuffle`/`OpAsyncCopy` nodes so every case
||| links cleanly into an ARM64 Mach-O binary under `libidris_rt_checked.a`.
public export
genNativeCase : Maybe (Pending NativeFeat) -> Gen NativeCase
genNativeCase mPend = do
  swRaw <- genSwarm {f = SwarmKnob}
  let sw = steerNative mPend swRaw
  seedA <- genCornerI64
  seedB <- genCornerI64
  seedC <- genCornerI64
  flag  <- genBool
  nSteps <- pickNatRange 4 8
  (scFg, divC, usedBits) <- genScalarWorkFn sw nSteps
  doZone  <- swarmKeep sw KZoneGuards
  doAdt   <- swarmKeep sw KAdtReuse
  doClos  <- swarmKeep sw KClosures
  doTrmc  <- swarmKeep sw KTrmcLoops
  doTree  <- if doTrmc then genBool else pure False
  doFrame <- swarmKeep sw KFrameCycles
  doArr   <- swarmKeep sw KArrayFuse
  doMut   <- if doArr then genBool else pure False
  doSoa   <- swarmKeep sw KSoAUnbox
  doStr   <- genBool
  doCaf   <- genBool
  mZoneFg <- if doZone then map Just genZoneGuardFn else pure Nothing
  (adtFgs, _) <- if doAdt then genAdtReuseFns False False else pure ([], "")
  mClosFg <- if doClos then map Just genClosureFn else pure Nothing
  (trmcFgs, listLen) <- if doTrmc then genTrmcLoopFns else pure ([], 0)
  treeFgs <- if doTree then genTreeAndMutualFns else pure []
  (mFrameFg, fibN) <- if doFrame then do (f, n) <- genFrameCycleFn; pure (Just f, n) else pure (Nothing, 0)
  mArrFg  <- if doArr then map Just (genArrayFuseFn False) else pure Nothing
  mMutFg  <- if doMut then map Just genMutableMemBarrierFn else pure Nothing
  mSoaFg  <- if doSoa then map Just genSoAUnboxFn else pure Nothing
  strFgs  <- if doStr then genStrWriterFns else pure []
  cafFgs  <- if doCaf then genPureCafFns else pure []
  let mainFg = buildMainFn seedA seedB seedC flag
                 doZone doAdt doClos doTrmc doTree doFrame doArr doMut doSoa doStr doCaf False
                 listLen fibN
      optL : Maybe a -> List a
      optL Nothing = []
      optL (Just x) = [x]
      allFns = [scFg] ++ optL mZoneFg ++ adtFgs ++ optL mClosFg ++ trmcFgs ++ treeFgs
               ++ optL mFrameFg ++ optL mArrFg ++ optL mMutFg ++ optL mSoaFg
               ++ strFgs ++ cafFgs ++ [mainFg]
      feats : List NativeFeat
      feats = (if not (null divC) then [NFDivConstScalar] else [])
           ++ (if usedBits then [NFHwBitOps] else [])
           ++ (if doAdt then [NFAdtReuseDrop] else [])
           ++ (if doClos then [NFClosureDefunc] else [])
           ++ (if doTrmc then [NFTrmcAndLoops] else [])
           ++ (if doArr then [NFArrayFuseRange] else [])
           ++ (if doSoa then [NFSoAUnbox] else [])
           ++ (if doFrame then [NFFrameCycle] else [])
      desc = "NativeCase[" ++ fastConcat (intersperse "," (map show feats))
             ++ "; a=" ++ show seedA ++ ",b=" ++ show seedB ++ "]"
  pure (MkNativeCase desc (MkUIRModule "idris_main" fuzzSums allFns) feats)
  where
    steerNative : Maybe (Pending NativeFeat) -> Swarm SwarmKnob -> Swarm SwarmKnob
    steerNative Nothing sw = sw
    steerNative (Just p) (MkSwarm ws) = MkSwarm (mapIdx boost ws)
      where
        mapIdx : {n : Nat} -> (Fin n -> a -> a) -> Vect n a -> Vect n a
        mapIdx _ [] = []
        mapIdx f (x :: xs) = f FZ x :: mapIdx (\i => f (FS i)) xs

        wants : SwarmKnob -> Bool
        wants KDivConst    = p.names NFDivConstScalar
        wants KHwBitOps    = p.names NFHwBitOps
        wants KAdtReuse    = p.names NFAdtReuseDrop
        wants KClosures    = p.names NFClosureDefunc
        wants KTrmcLoops   = p.names NFTrmcAndLoops
        wants KArrayFuse   = p.names NFArrayFuseRange
        wants KSoAUnbox    = p.names NFSoAUnbox
        wants KFrameCycles = p.names NFFrameCycle
        wants _            = False

        boost : Fin 12 -> SwarmWeight -> SwarmWeight
        boost i w = if wants (fromFin i) then Always else w
