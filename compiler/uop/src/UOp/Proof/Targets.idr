-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Erased checks on the target tables used to admit programs.
module UOp.Proof.Targets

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
0 metalForbidsCrossTgSpin : (t : MetalTier) -> metalAllowsCrossTgSpin t = False
metalForbidsCrossTgSpin _ = Refl

||| ALL Metal tiers guarantee 32-wide SIMDgroups, 32 KiB TG SRAM, ICB, and unified memory.
public export
0 allMetalFloorGeometry :
  (t : MetalTier) ->
  ( (metalCaps t).warpWidth = 32
  , (metalCaps t).sharedMemBytes = 32768
  , (metalCaps t).hasUnifiedMemory = True
  , metalHasIcb t = True )
allMetalFloorGeometry _ = (Refl, Refl, Refl, Refl)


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
  ( ptxHasTma (PtxBlackwell a) = True, ptxHasTmem (PtxBlackwell a) = True
  , ptxMxf4Mode (PtxBlackwell a) = Mxf4Tcgen05
  , (ptxCaps (PtxBlackwell a)).sharedMemBytes = 232448 )
blackwellNativeMxf4Proof _ = (Refl, Refl, Refl, Refl)
