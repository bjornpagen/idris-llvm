-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Mechanized hardware safety and architectural-floor proofs parameterized
||| directly over `UOp.TargetProofs`'s single source of truth (`ConcreteTarget`
||| and `targetCaps`), plus 64-bit AArch64 EMTE top-byte bit-layout theorems.
module UOp.Proof.Targets

import Data.Bits
import Data.Fin
import Data.Nat
import UOp.TargetProofs

%default total

-- 1. 64-Bit AArch64 EMTE Top-Byte Tag Layout & Guard-Page Disjointness Proofs

pow2Int : Nat -> Integer
pow2Int Z     = 1
pow2Int (S k) = 2 * pow2Int k

||| Exact 64-bit AArch64 EMTE tag word (`tag << 56 = tag * 2^56`) in TBI bits [59:56].
public export
mteTagWord64 : Fin 16 -> Bits64
mteTagWord64 tag = (cast {to = Bits64} (finToNat tag)) `shiftL` 56

||| O(1) `Integer` witness confirming `2^56 = 8 * 2^53 = 72057594037927936`.
public export
0 mteTagStrideExactI :
  ( pow2Int 56 = 72057594037927936
  , the Integer 8 * pow2Int 53 = 72057594037927936 )
mteTagStrideExactI = (Refl, Refl)

||| Exhaustive 64-bit EMTE bit-layout proof over all 16 4-bit tags (`Fin 16`):
||| `tag << 56` equals `tag * 2^56`, touches ZERO low-56-bit virtual address bits,
||| and sits strictly inside TBI bits `[59:56]`.
public export
0 mteTagWordBitsExact :
  (tag : Fin 16) ->
  ( mteTagWord64 tag = cast (finToNat tag) * 72057594037927936
  , mteTagWord64 tag .&. 0x00FFFFFFFFFFFFFF = 0
  , mteTagWord64 tag .&. 0xF000000000000000 = 0 )
mteTagWordBitsExact 0  = (Refl, Refl, Refl); mteTagWordBitsExact 1  = (Refl, Refl, Refl); mteTagWordBitsExact 2  = (Refl, Refl, Refl); mteTagWordBitsExact 3  = (Refl, Refl, Refl)
mteTagWordBitsExact 4  = (Refl, Refl, Refl); mteTagWordBitsExact 5  = (Refl, Refl, Refl); mteTagWordBitsExact 6  = (Refl, Refl, Refl); mteTagWordBitsExact 7  = (Refl, Refl, Refl)
mteTagWordBitsExact 8  = (Refl, Refl, Refl); mteTagWordBitsExact 9  = (Refl, Refl, Refl); mteTagWordBitsExact 10 = (Refl, Refl, Refl); mteTagWordBitsExact 11 = (Refl, Refl, Refl)
mteTagWordBitsExact 12 = (Refl, Refl, Refl); mteTagWordBitsExact 13 = (Refl, Refl, Refl); mteTagWordBitsExact 14 = (Refl, Refl, Refl); mteTagWordBitsExact 15 = (Refl, Refl, Refl)

||| Tagged address `tag * stride + low56` (holds parametrically for all `stride`, incl. `2^56`).
public export
mteTaggedAddr : (stride : Nat) -> (tag : Fin 16) -> (low56 : Nat) -> Nat
mteTaggedAddr stride tag low56 = finToNat tag * stride + low56

0 lteAddLeft : (k, a : Nat) -> LTE a (k + a)
lteAddLeft Z     _ = reflexive
lteAddLeft (S k) a = lteSuccRight (lteAddLeft k a)

0 topByteDisjointAbove :
  (minAddr, stride : Nat) -> (tag : Fin 16) -> (low56 : Nat) ->
  (0 geMin : LTE minAddr low56) ->
  ( LTE minAddr (mteTaggedAddr stride tag low56)
  , (niche : Nat) -> (0 ltMin : LTE (S niche) minAddr) ->
    mteTaggedAddr stride tag low56 = niche -> Void )
topByteDisjointAbove minAddr stride tag low56 geMin =
  let geTagged : LTE minAddr (mteTaggedAddr stride tag low56)
      geTagged = transitive geMin (lteAddLeft (finToNat tag * stride) low56)
  in ( geTagged
     , \niche, ltMin, eq => succNotLTEpred (transitive ltMin (rewrite sym eq in geTagged)) )

||| Any 4-bit M5/M6/A20 Pro EMTE top-byte tag (`tag * stride`, `stride = 2^56`,
||| `0 <= tag < 16`) on a guard-page-cleared heap pointer (`low56 >= 16384`) keeps the
||| tagged address `>= 16384` — 100% disjoint from null (`0`), small-tag (`< 8`),
||| 4 KiB guard-page (`< 4096`), and 16 KiB guard-page (`< 16384`) niches.
public export
0 mteTopByteDisjointFromNiches :
  (stride : Nat) -> (tag : Fin 16) -> (low56 : Nat) ->
  (0 gePage : LTE (pageSizeBytes Page16K) low56) ->
  ( LTE (pageSizeBytes Page16K) (mteTaggedAddr stride tag low56)
  , (niche : Nat) -> (0 ltPage : LTE (S niche) (pageSizeBytes Page16K)) ->
    mteTaggedAddr stride tag low56 = niche -> Void )
mteTopByteDisjointFromNiches = topByteDisjointAbove (pageSizeBytes Page16K)

0 mul8Factor : (t, s, q : Nat) -> t * (8 * s) + 8 * q = 8 * (t * s + q)
mul8Factor t s q =
  let step1 : (t * (8 * s) = 8 * (t * s))
      step1 = trans (multAssociative t 8 s)
                    (trans (cong (* s) (multCommutative t 8)) (sym (multAssociative 8 t s)))
  in trans (cong (+ (8 * q)) step1) (sym (multDistributesOverPlusRight 8 (t * s) q))

||| Any 8-byte-aligned tag stride (`8 * strideDiv8`, e.g. `2^56 = 8 * 2^53`) preserves
||| 8-byte alignment (`8 | low56 => 8 | tagged`), staying disjoint from odd-tagged BigInts.
public export
0 mtePreservesAlign8 :
  (strideDiv8 : Nat) -> (tag : Fin 16) -> (q : Nat) ->
  mteTaggedAddr (8 * strideDiv8) tag (8 * q) = 8 * (finToNat tag * strideDiv8 + q)
mtePreservesAlign8 strideDiv8 tag q = mul8Factor (finToNat tag) strideDiv8 q

-- 2. Universal Architectural-Floor Proofs Directly Over `UOp.TargetProofs`

||| All 26 concrete targets satisfy their machine-checked hardware geometry invariants.
public export
0 all26TargetsGeomValid : (t : ConcreteTarget) -> TargetGeomValid (targetCaps t)
all26TargetsGeomValid = targetGeomValid

||| Zen 3 (`znver3`) architectural floor strictly forbids AVX-512 (`hasAvx512 = False`).
public export
0 zen3NoAvx512Proof : (x86Caps Zen3).hasAvx512 = False
zen3NoAvx512Proof = Refl

||| Full Zen 3 floor contract directly over `UOp.TargetProofs.x86Caps Zen3`.
public export
0 zen3FloorContract :
  ( (x86Caps Zen3).hasAvx512 = False
  , (x86Caps Zen3).vectorBits = 256
  , (x86Caps Zen3).hasFma = True
  , (x86Caps Zen3).hasFastBmi2 = True
  , pageKiB (x86Caps Zen3).pageSize = 4 )
zen3FloorContract = (Refl, Refl, Refl, Refl, Refl)

||| ALL Metal tiers (M1..M6) forbid cross-TG spinlocks.
public export
0 metalForbidsCrossTgSpin : (t : MetalTier) -> metalAllowsCrossTgSpin t = False
metalForbidsCrossTgSpin MetalM1 = Refl
metalForbidsCrossTgSpin MetalM2 = Refl
metalForbidsCrossTgSpin MetalM3 = Refl
metalForbidsCrossTgSpin MetalM4 = Refl
metalForbidsCrossTgSpin MetalM5 = Refl
metalForbidsCrossTgSpin MetalM6 = Refl

||| ALL Metal tiers guarantee 32-wide SIMDgroups, 32 KiB TG SRAM, ICB, and unified memory.
public export
0 allMetalFloorGeometry :
  (t : MetalTier) ->
  ( (metalCaps t).warpWidth = 32
  , (metalCaps t).sharedMemBytes = 32768
  , (metalCaps t).hasUnifiedMemory = True
  , metalHasIcb t = True )
allMetalFloorGeometry MetalM1 = (Refl, Refl, Refl, Refl)
allMetalFloorGeometry MetalM2 = (Refl, Refl, Refl, Refl)
allMetalFloorGeometry MetalM3 = (Refl, Refl, Refl, Refl)
allMetalFloorGeometry MetalM4 = (Refl, Refl, Refl, Refl)
allMetalFloorGeometry MetalM5 = (Refl, Refl, Refl, Refl)
allMetalFloorGeometry MetalM6 = (Refl, Refl, Refl, Refl)

||| EVERY supported Google TPU tier (`tpu-v6e` Trillium and `tpu-v7` Ironwood+)
||| has a `256x256` systolic MXU and `(8, 128)` VREG geometry.
public export
0 allTpuProfiles256Mxu :
  (t : TpuTier) ->
  ( (tpuCaps t).mxuDim = 256
  , (tpuCaps t).vregSublanes = 8
  , (tpuCaps t).vregLanes = 128 )
allTpuProfiles256Mxu TpuTierV6e = (Refl, Refl, Refl)
allTpuProfiles256Mxu TpuTierV7  = (Refl, Refl, Refl)

||| Apple Silicon macOS & iOS floor across ALL Mac and iOS tiers:
||| 16 KiB pages, DMP raw ptrs, PAC/BTI, TBI-clean.
public export
0 appleSiliconFloorContract :
  ( (t : MacTier) ->
    ( (macCaps t).pageSize = Page16K, (macCaps t).hasDmp = True
    , (macCaps t).hasPacBti = True,   (macCaps t).isTbiClean = True )
  , (t : IosTier) ->
    ( (iosCaps t).pageSize = Page16K, (iosCaps t).hasDmp = True
    , (iosCaps t).hasPacBti = True,   (iosCaps t).isTbiClean = True ) )
appleSiliconFloorContract =
  ( \case MacHost => (Refl, Refl, Refl, Refl); MacM1 => (Refl, Refl, Refl, Refl)
          MacM2   => (Refl, Refl, Refl, Refl); MacM3 => (Refl, Refl, Refl, Refl)
          MacM4   => (Refl, Refl, Refl, Refl); MacM5 => (Refl, Refl, Refl, Refl)
          MacM6   => (Refl, Refl, Refl, Refl)
  , \case IosIPad        => (Refl, Refl, Refl, Refl)
          IosIPhone18Pro => (Refl, Refl, Refl, Refl) )

||| Blackwell PTX tiers (`sm_120a` and `sm_100a`) enable TMA and native `kind::mxf4`,
||| with `sm_100a` adding TMEM, `tcgen05.mma.kind::mxf4`, 232448B SMEM, and NVLink 5.
public export
0 blackwellNativeMxf4Proof :
  ( ptxHasTma PtxSm120a = True,    ptxMxf4Mode PtxSm120a = Mxf4NativeSm120
  , ptxHasTma PtxSm100a = True,    ptxHasTmem PtxSm100a = True
  , ptxMxf4Mode PtxSm100a = Mxf4Tcgen05Sm100, ptxNvlink PtxSm100a = Nvlink5
  , (ptxCaps PtxSm100a).sharedMemBytes = 232448 )
blackwellNativeMxf4Proof = (Refl, Refl, Refl, Refl, Refl, Refl, Refl)
