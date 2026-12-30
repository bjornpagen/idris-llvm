-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Erased checks on the target tables used to admit programs.
module UOp.Proof.Targets

import Data.Maybe
import UOp.TargetProofs

%default total

||| Full Zen 3 floor contract directly over `UOp.TargetProofs.x86Caps Zen3`.
public export
0 zen3FloorContract :
  ( (x86Caps Zen3).hasAvx512 = False
  , (x86Caps Zen3).vectorBits = 256
  , (x86Caps Zen3).hasFma = True
  , (x86Caps Zen3).hasFastBmi2 = True
  , pageKiB (x86Caps Zen3).pageSize = 4 )
zen3FloorContract = (Refl, Refl, Refl, Refl, Refl)

||| All Metal profiles forbid cross-TG spinlocks.
public export
0 metalForbidsCrossTgSpin : (t : MetalTier) -> (gpuLimits (ProfMetal t)).group.allowsCrossBlockSpin = False
metalForbidsCrossTgSpin MetalM2               = Refl
metalForbidsCrossTgSpin (MetalFamily Apple10) = Refl
metalForbidsCrossTgSpin (MetalFamily Apple11) = Refl

||| ALL Metal tiers guarantee 32-wide SIMDgroups, 32 KiB TG SRAM, and unified memory.
public export
0 allMetalFloorGeometry :
  (t : MetalTier) ->
  ( (gpuCapsOfProfile (ProfMetal t)).warpWidth = 32
  , (gpuCapsOfProfile (ProfMetal t)).sharedMemBytes = 32768
  , (gpuCapsOfProfile (ProfMetal t)).hasUnifiedMemory = True )
allMetalFloorGeometry MetalM2               = (Refl, Refl, Refl)
allMetalFloorGeometry (MetalFamily Apple10) = (Refl, Refl, Refl)
allMetalFloorGeometry (MetalFamily Apple11) = (Refl, Refl, Refl)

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

public export
0 blackwellNativeMxf4Proof : (a : BlackwellArch) ->
  ( isJust (gpuLimits (ProfPtx (PtxBlackwell a))).tmem = True
  , maxBlockSharedOf (gpuLimits (ProfPtx (PtxBlackwell a))).shared = 232448
  , (gpuCapsOfProfile (ProfPtx (PtxBlackwell a))).sharedMemBytes = 232448 )
blackwellNativeMxf4Proof Sm100a = (Refl, Refl, Refl)
blackwellNativeMxf4Proof Sm103a = (Refl, Refl, Refl)
