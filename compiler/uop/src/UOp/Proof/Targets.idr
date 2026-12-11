-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Locked 7-family architectural-floor target matrix and mechanized hardware
||| safety proofs (Apple macOS, Apple iOS/iPadOS, ARM64 Linux, x86-64 Linux,
||| Apple Metal, NVIDIA PTX, and Google TPU StableHLO+Mosaic/PJRT).
module UOp.Proof.Targets

import Data.Bits
import Data.Fin
import Data.Nat

%default total

-- 1. Closed Architectural Enums & 7-Family Discriminators

public export data PageSize = Page4K | Page16K

public export
pageKiB : PageSize -> Nat
pageKiB Page4K  = 4
pageKiB Page16K = 16

public export
pageBytes : PageSize -> Nat
pageBytes Page4K  = 4096
pageBytes Page16K = 16384

public export
data TargetFamily
  = FamAppleMacOS | FamAppleIOS | FamArm64Linux | FamX86_64Linux
  | FamAppleMetal | FamNvidiaPtx | FamGoogleTpu

public export
allTargetFamilies : List TargetFamily
allTargetFamilies =
  [ FamAppleMacOS, FamAppleIOS, FamArm64Linux, FamX86_64Linux
  , FamAppleMetal, FamNvidiaPtx, FamGoogleTpu ]

public export
sevenTargetFamilies : length UOp.Proof.Targets.allTargetFamilies = 7
sevenTargetFamilies = Refl

public export data AppleMacTier   = MacM1 | MacM4 | MacM5 | MacM6
public export data AppleIosTier   = IpadProM1 | IphoneA17Pro | Iphone18ProA20
public export data Arm64LinuxTier = Arm64Linux4K | Arm64Linux16K
public export data X86LinuxTier   = Zen3 | Zen4 | Zen5
public export data MetalTier      = MetalM1 | MetalM3 | MetalM5 | MetalM6 | MetalIpadM1 | MetalIphone18ProA20
public export data PtxTier        = PtxSm86 | PtxSm120a | PtxSm100a
public export data TpuTier        = TpuV6e | TpuV7

public export
data TargetId
  = TgtAppleMac AppleMacTier | TgtAppleIos AppleIosTier | TgtArm64Linux Arm64LinuxTier
  | TgtX86Linux X86LinuxTier | TgtMetal MetalTier | TgtPtx PtxTier | TgtTpu TpuTier

public export
targetFamily : TargetId -> TargetFamily
targetFamily (TgtAppleMac _)   = FamAppleMacOS;  targetFamily (TgtAppleIos _) = FamAppleIOS
targetFamily (TgtArm64Linux _) = FamArm64Linux;  targetFamily (TgtX86Linux _) = FamX86_64Linux
targetFamily (TgtMetal _)      = FamAppleMetal;  targetFamily (TgtPtx _)      = FamNvidiaPtx
targetFamily (TgtTpu _)        = FamGoogleTpu

public export data MslGen       = Msl32 | Msl40
public export data NvlinkGen    = NvlinkNone | Nvlink3 | Nvlink5
public export data Mxf4Mode     = Mxf4SwUnpack | Mxf4NativeSm120 | Mxf4Tcgen05Sm100
public export data TpuPrecision = TpuBf16Int8 | TpuNativeFp8

-- 2. Family-Specific Profile Records (Only Legal Hardware Fields Per Family)

public export
record Arm64CpuProfile where
  constructor MkArm64CpuProfile
  name, triple, cpu, features : String
  pageSize                    : PageSize
  cacheLineBytes, svlBits     : Nat
  hasNeon, hasLse2, hasDmp    : Bool
  hasSme2, hasPacBti          : Bool
  hasEmte, isTbiClean         : Bool

public export
record X86CpuProfile where
  constructor MkX86CpuProfile
  name, triple, cpu, features : String
  pageSize                    : PageSize
  cacheLineBytes, vecBits     : Nat
  hasAvx2, hasAvx512, hasFma  : Bool
  hasFastBmi2, hasLzcntPopcnt : Bool
  hasCrc32Adx, dsoLocal       : Bool

public export
record MetalProfile where
  constructor MkMetalProfile
  name, triple                         : String
  msl                                  : MslGen
  simdWidth, simdgroupMmaDim           : Nat
  tgSramKiB                            : Nat
  hasIcb, hasDynamicCaching, hasBfloat : Bool
  hasMetal4Matmul2d, hasTb5JacclRdma   : Bool
  allowsCrossTgSpin                    : Bool

public export
record PtxProfile where
  constructor MkPtxProfile
  name, triple, arch    : String
  warpWidth, smemBytesI : Integer
  hasCpAsync, hasTma    : Bool
  hasTmem               : Bool
  mxf4Mode              : Mxf4Mode
  nvlink                : NvlinkGen

public export
record TpuProfile where
  constructor MkTpuProfile
  name, lowering                  : String
  mxuDim, vregSublanes, vregLanes : Nat
  vmemPerTcMiB, tensorCores       : Nat
  sparseCores                     : Nat
  precision                       : TpuPrecision
  peakDenseTflopsI, iciBwGBsI     : Integer

public export
ArchProfile : TargetFamily -> Type
ArchProfile FamAppleMacOS  = Arm64CpuProfile
ArchProfile FamAppleIOS    = Arm64CpuProfile
ArchProfile FamArm64Linux  = Arm64CpuProfile
ArchProfile FamX86_64Linux = X86CpuProfile
ArchProfile FamAppleMetal  = MetalProfile
ArchProfile FamNvidiaPtx   = PtxProfile
ArchProfile FamGoogleTpu   = TpuProfile

-- 3. Canonical Locked 7-Family Architectural-Floor Table

public export
appleMacProfile : AppleMacTier -> Arm64CpuProfile
appleMacProfile MacM1 = MkArm64CpuProfile "apple-m1" "aarch64-apple-darwin" "apple-m1"
  "+fp-armv8,+neon,+crc,+fullfp16,+dotprod,+rcpc,+lse,+lse2" Page16K 128 128 True True True False True False True
appleMacProfile MacM4 = MkArm64CpuProfile "apple-m4" "aarch64-apple-darwin" "apple-m4"
  "+fp-armv8,+neon,+crc,+fullfp16,+dotprod,+rcpc,+lse,+lse2,+cssc,+faminmax,+sme,+sme2,+i8mm,+bf16,+sha3" Page16K 128 512 True True True True True False True
appleMacProfile MacM5 = MkArm64CpuProfile "apple-m5" "aarch64-apple-darwin" "apple-m5"
  "+fp-armv8,+neon,+crc,+fullfp16,+dotprod,+rcpc,+lse,+lse2,+cssc,+faminmax,+sme,+sme2,+i8mm,+bf16,+sha3,+mte" Page16K 128 512 True True True True True True True
appleMacProfile MacM6 = MkArm64CpuProfile "apple-m6" "aarch64-apple-darwin" "apple-m6"
  "+fp-armv8,+neon,+crc,+fullfp16,+dotprod,+rcpc,+lse,+lse2,+cssc,+faminmax,+sme,+sme2,+i8mm,+bf16,+sha3,+mte" Page16K 128 512 True True True True True True True

public export
appleIosProfile : AppleIosTier -> Arm64CpuProfile
appleIosProfile IpadProM1 = MkArm64CpuProfile "ipad-pro-m1" "arm64e-apple-ios" "apple-m1"
  "+fp-armv8,+neon,+crc,+fullfp16,+dotprod,+rcpc,+lse,+lse2,+pauth" Page16K 128 128 True True True False True False True
appleIosProfile IphoneA17Pro = MkArm64CpuProfile "iphone-a17-pro" "arm64e-apple-ios" "apple-a17"
  "+fp-armv8,+neon,+crc,+fullfp16,+dotprod,+rcpc,+lse,+lse2,+bf16,+i8mm,+pauth" Page16K 128 128 True True True False True False True
appleIosProfile Iphone18ProA20 = MkArm64CpuProfile "iphone-18-pro-a20" "arm64e-apple-ios" "apple-a20"
  "+fp-armv8,+neon,+crc,+fullfp16,+dotprod,+rcpc,+lse,+lse2,+cssc,+faminmax,+i8mm,+bf16,+sha3,+pauth,+mte" Page16K 128 128 True True True False True True True

public export
iosMetalCompanion : AppleIosTier -> MetalTier
iosMetalCompanion IpadProM1      = MetalIpadM1
iosMetalCompanion IphoneA17Pro   = MetalM3
iosMetalCompanion Iphone18ProA20 = MetalIphone18ProA20

public export
arm64LinuxProfile : Arm64LinuxTier -> Arm64CpuProfile
arm64LinuxProfile Arm64Linux4K = MkArm64CpuProfile "aarch64-linux-4k" "aarch64-unknown-linux-gnu" "neoverse-n1"
  "+v8.2a,+fp-armv8,+neon,+lse,+crc,+dotprod,+pauth,+bti" Page4K 64 128 True False False False True False True
arm64LinuxProfile Arm64Linux16K = MkArm64CpuProfile "aarch64-linux-16k" "aarch64-unknown-linux-gnu" "neoverse-n2"
  "+v8.2a,+fp-armv8,+neon,+lse,+lse2,+crc,+dotprod,+pauth,+bti" Page16K 64 128 True True False False True False True

public export
x86Profile : X86LinuxTier -> X86CpuProfile
x86Profile Zen3 = MkX86CpuProfile "zen3" "x86_64-unknown-linux-gnu" "znver3"
  "+avx2,+fma,+bmi,+bmi2,+lzcnt,+popcnt,+f16c,+crc32,+adx,-avx512f" Page4K 64 256 True False True True True True True
x86Profile Zen4 = MkX86CpuProfile "zen4" "x86_64-unknown-linux-gnu" "znver4"
  "+avx2,+avx512f,+fma,+bmi,+bmi2,+lzcnt,+popcnt,+f16c,+crc32,+adx" Page4K 64 512 True True True True True True True
x86Profile Zen5 = MkX86CpuProfile "zen5" "x86_64-unknown-linux-gnu" "znver5"
  "+avx2,+avx512f,+fma,+bmi,+bmi2,+lzcnt,+popcnt,+f16c,+crc32,+adx" Page4K 64 512 True True True True True True True

public export
metalProfile : MetalTier -> MetalProfile
metalProfile MetalM1             = MkMetalProfile "metal-m1" "air64-apple-macos" Msl32 32 8 32 True False False False False False
metalProfile MetalM3             = MkMetalProfile "metal-m3" "air64-apple-macos" Msl32 32 8 32 True True  True  False False False
metalProfile MetalM5             = MkMetalProfile "metal-m5" "air64-apple-macos" Msl40 32 8 32 True True  True  True  True  False
metalProfile MetalM6             = MkMetalProfile "metal-m6" "air64-apple-macos" Msl40 32 8 32 True True  True  True  True  False
metalProfile MetalIpadM1         = MkMetalProfile "metal-ipad-m1" "air64-apple-ios" Msl32 32 8 32 True False False False False False
metalProfile MetalIphone18ProA20 = MkMetalProfile "metal-iphone-18-pro-a20" "air64-apple-ios" Msl40 32 8 32 True True True True False False

public export
ptxProfile : PtxTier -> PtxProfile
ptxProfile PtxSm86   = MkPtxProfile "ptx-sm86"   "nvptx64-nvidia-cuda" "sm_86"   32 102400 True False False Mxf4SwUnpack     Nvlink3
ptxProfile PtxSm120a = MkPtxProfile "ptx-sm120a" "nvptx64-nvidia-cuda" "sm_120a" 32 102400 True True  False Mxf4NativeSm120  NvlinkNone
ptxProfile PtxSm100a = MkPtxProfile "ptx-sm100a" "nvptx64-nvidia-cuda" "sm_100a" 32 232448 True True  True  Mxf4Tcgen05Sm100 Nvlink5

public export
tpuProfile : TpuTier -> TpuProfile
tpuProfile TpuV6e = MkTpuProfile "tpu-v6e" "stablehlo+mosaic->pjrt" 256 8 128 32 1 0 TpuBf16Int8  918  400
tpuProfile TpuV7  = MkTpuProfile "tpu-v7"  "stablehlo+mosaic->pjrt" 256 8 128 64 2 4 TpuNativeFp8 4614 1200

public export
targetProfile : (tid : TargetId) -> ArchProfile (targetFamily tid)
targetProfile (TgtAppleMac t)   = appleMacProfile t;   targetProfile (TgtAppleIos t)   = appleIosProfile t
targetProfile (TgtArm64Linux t) = arm64LinuxProfile t; targetProfile (TgtX86Linux t)   = x86Profile t
targetProfile (TgtMetal t)      = metalProfile t;      targetProfile (TgtPtx t)        = ptxProfile t
targetProfile (TgtTpu t)        = tpuProfile t

-- 4. Mechanized Compile-Time Safety & Architectural-Floor Proofs

pow2Int : Nat -> Integer
pow2Int Z     = 1
pow2Int (S k) = 2 * pow2Int k

||| Exact 64-bit AArch64 EMTE tag word (`tag << 56 = tag * 2^56`) in TBI bits [59:56].
public export
mteTagWord64 : Fin 16 -> Bits64
mteTagWord64 tag = (cast {to = Bits64} (finToNat tag)) `shiftL` 56

||| O(1) `Integer` witness confirming `2^56 = 8 * 2^53 = 72057594037927936`.
public export
mteTagStrideExactI :
  ( pow2Int 56 = 72057594037927936
  , the Integer 8 * pow2Int 53 = 72057594037927936 )
mteTagStrideExactI = (Refl, Refl)

||| Exhaustive 64-bit EMTE bit-layout proof over all 16 4-bit tags (`Fin 16`):
||| `tag << 56` equals `tag * 2^56`, touches ZERO low-56-bit virtual address bits,
||| and sits strictly inside TBI bits `[59:56]`.
public export
mteTagWordBitsExact :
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

lteAddLeft : (k, a : Nat) -> LTE a (k + a)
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
  (0 gePage : LTE (pageBytes Page16K) low56) ->
  ( LTE (pageBytes Page16K) (mteTaggedAddr stride tag low56)
  , (niche : Nat) -> (0 ltPage : LTE (S niche) (pageBytes Page16K)) ->
    mteTaggedAddr stride tag low56 = niche -> Void )
mteTopByteDisjointFromNiches = topByteDisjointAbove (pageBytes Page16K)

mul8Factor : (t, s, q : Nat) -> t * (8 * s) + 8 * q = 8 * (t * s + q)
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

||| Zen 3 (`znver3`) architectural floor strictly forbids AVX-512 (`hasAvx512 = False`).
public export
zen3NoAvx512Proof : (x86Profile Zen3).hasAvx512 = False
zen3NoAvx512Proof = Refl

||| Full Zen 3 floor contract: no AVX-512, AVX2/FMA/fast-BMI2/LZCNT/POPCNT/CRC32/ADX, `dso_local`, 4K pages.
public export
zen3FloorContract :
  ( (x86Profile Zen3).hasAvx512 = False, (x86Profile Zen3).hasAvx2 = True
  , (x86Profile Zen3).hasFma = True,     (x86Profile Zen3).hasFastBmi2 = True
  , (x86Profile Zen3).dsoLocal = True,   pageKiB (x86Profile Zen3).pageSize = 4 )
zen3FloorContract = (Refl, Refl, Refl, Refl, Refl, Refl)

||| ALL Metal profiles (M1..M6 + iPad Pro M1 + iPhone 18 Pro A20 Pro) forbid cross-TG spinlocks.
public export
metalForbidsCrossTgSpin : (t : MetalTier) -> (metalProfile t).allowsCrossTgSpin = False
metalForbidsCrossTgSpin MetalM1             = Refl; metalForbidsCrossTgSpin MetalM3             = Refl
metalForbidsCrossTgSpin MetalM5             = Refl; metalForbidsCrossTgSpin MetalM6             = Refl
metalForbidsCrossTgSpin MetalIpadM1         = Refl; metalForbidsCrossTgSpin MetalIphone18ProA20 = Refl

||| ALL Metal profiles guarantee 32-wide SIMDgroups, 8x8 `simdgroup_matrix`, 32 KiB TG SRAM, and ICB.
public export
allMetalFloorGeometry :
  (t : MetalTier) ->
  ( (metalProfile t).simdWidth = 32, (metalProfile t).simdgroupMmaDim = 8
  , (metalProfile t).tgSramKiB = 32, (metalProfile t).hasIcb = True )
allMetalFloorGeometry MetalM1 = (Refl, Refl, Refl, Refl); allMetalFloorGeometry MetalM3 = (Refl, Refl, Refl, Refl)
allMetalFloorGeometry MetalM5 = (Refl, Refl, Refl, Refl); allMetalFloorGeometry MetalM6 = (Refl, Refl, Refl, Refl)
allMetalFloorGeometry MetalIpadM1 = (Refl, Refl, Refl, Refl); allMetalFloorGeometry MetalIphone18ProA20 = (Refl, Refl, Refl, Refl)

||| EVERY supported Google TPU profile (`tpu-v6e` Trillium and `tpu-v7` Ironwood+)
||| has a `256x256` systolic MXU and `(8, 128)` VREG geometry.
public export
allTpuProfiles256Mxu :
  (t : TpuTier) ->
  ( (tpuProfile t).mxuDim = 256, (tpuProfile t).vregSublanes = 8, (tpuProfile t).vregLanes = 128 )
allTpuProfiles256Mxu TpuV6e = (Refl, Refl, Refl)
allTpuProfiles256Mxu TpuV7  = (Refl, Refl, Refl)

||| Apple Silicon macOS & iOS/iPadOS floor: 16 KiB pages, DMP raw ptrs, PAC/BTI, TBI-clean.
public export
appleSiliconFloorContract :
  ( (t : AppleMacTier) ->
    ( (appleMacProfile t).pageSize = Page16K, (appleMacProfile t).hasDmp = True
    , (appleMacProfile t).hasPacBti = True,   (appleMacProfile t).isTbiClean = True )
  , (t : AppleIosTier) ->
    ( (appleIosProfile t).pageSize = Page16K, (appleIosProfile t).hasDmp = True
    , (appleIosProfile t).hasPacBti = True,   (appleIosProfile t).isTbiClean = True ) )
appleSiliconFloorContract =
  ( \case MacM1 => (Refl, Refl, Refl, Refl); MacM4 => (Refl, Refl, Refl, Refl)
          MacM5 => (Refl, Refl, Refl, Refl); MacM6 => (Refl, Refl, Refl, Refl)
  , \case IpadProM1 => (Refl, Refl, Refl, Refl); IphoneA17Pro => (Refl, Refl, Refl, Refl)
          Iphone18ProA20 => (Refl, Refl, Refl, Refl) )

||| Blackwell PTX profiles (`sm_120a` and `sm_100a`) enable TMA and native `kind::mxf4`,
||| with `sm_100a` adding TMEM, `tcgen05.mma.kind::mxf4`, and NVLink 5.
public export
blackwellNativeMxf4Proof :
  ( (ptxProfile PtxSm120a).hasTma = True,  (ptxProfile PtxSm120a).mxf4Mode = Mxf4NativeSm120
  , (ptxProfile PtxSm100a).hasTma = True,  (ptxProfile PtxSm100a).hasTmem = True
  , (ptxProfile PtxSm100a).mxf4Mode = Mxf4Tcgen05Sm100, (ptxProfile PtxSm100a).nvlink = Nvlink5 )
blackwellNativeMxf4Proof = (Refl, Refl, Refl, Refl, Refl, Refl)
