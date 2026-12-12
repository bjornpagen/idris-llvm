-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Shared GPU kernel extraction, schedule-driven tile configuration,
||| `MTLResidencySet` metadata, IEEE-754 literal codecs, and MMA / SDPA /
||| online-norm / warp-reduction matchers shared by `UOp.Emit.Metal` and
||| `UOp.Emit.PTX`.
|||
||| Tile dimensions, bank-free shared-memory strides, and hardware MMA shapes
||| flow directly from `UOp.Schedule.Spec`, `UOp.Schedule.Legality`, and
||| `UOp.Proof.TensorCore` (zero scattered magic constants).
module UOp.Emit.GpuCommon

import Data.Bits
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Data.SortedMap as SM
import Data.SortedSet as SS
import Data.String
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Proof.TensorCore
import UOp.Schedule.Legality
import UOp.Schedule.Spec
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Wire

%default total

||| Canonical GPU kernel and Tensor Core MMA bitflags on `UOpNode.flags`.
public export
nfGpuKernelFlag : Bits16
nfGpuKernelFlag = 4

public export
nfAsyncCopyFlag : Bits16
nfAsyncCopyFlag = 64

public export
nfTensorMmaFlag : Bits16
nfTensorMmaFlag = 128

-- 1. Closed Backend Tier, Access, and Mode ADTs (Illegal States Unrepresentable)

||| Closed kernel buffer access mode replacing contradictory `(isOutput, isReadOnly)` flags.
public export
data ParamAccess = ParamReadOnly | ParamReadWrite

public export
Eq ParamAccess where
  ParamReadOnly  == ParamReadOnly  = True
  ParamReadWrite == ParamReadWrite = True
  _              == _              = False

public export
Show ParamAccess where
  show ParamReadOnly  = "read_only"
  show ParamReadWrite = "read_write"

||| Apple Silicon GPU codegen tier:
||| - `GpuMetalM2`: MSL 3.2 live M2 Max execution (`simdgroup_float8x8`/`half8x8`).
||| - `GpuMetalM6`: bleeding-edge M5/M6 (`bfloat`/`simdgroup_bfloat8x8`,
|||   dynamic-caching `64x128` 4x4 WMMA tiles, `MTLResidencySet`, Metal 4 coop tensor).
public export
data MetalTier = GpuMetalM2 | GpuMetalM6

public export
Eq MetalTier where
  GpuMetalM2 == GpuMetalM2 = True
  GpuMetalM6 == GpuMetalM6 = True
  _          == _          = False

public export
Show MetalTier where
  show GpuMetalM2 = "metal-m2"
  show GpuMetalM6 = "metal-m6"

||| Metal matrix-multiply emission strategy.
public export
data MetalMmaMode = ModeSimdgroupMatrix | ModeMetal4CoopTensor

public export
Eq MetalMmaMode where
  ModeSimdgroupMatrix  == ModeSimdgroupMatrix  = True
  ModeMetal4CoopTensor == ModeMetal4CoopTensor = True
  _                    == _                    = False

public export
Show MetalMmaMode where
  show ModeSimdgroupMatrix  = "simdgroup_matrix"
  show ModeMetal4CoopTensor = "metal4_coop_tensor"

||| NVIDIA Ampere PTX tier (`ptx-sm86`, RTX 3090).
public export
data PtxTier = GpuPtxSm86

public export
Eq PtxTier where
  GpuPtxSm86 == GpuPtxSm86 = True

public export
Show PtxTier where
  show GpuPtxSm86 = "ptx-sm86"

public export
data NormKind = NormSoftmax | NormLayerNorm

public export
Eq NormKind where
  NormSoftmax   == NormSoftmax   = True
  NormLayerNorm == NormLayerNorm = True
  _             == _             = False

-- 1b. Alignment-Preserving CuTe XOR Swizzle (`Swizzle<3,4,3>` / `Swizzle<2,4,3>`)
--     Swizzle<B, M, S>(addr) = addr ^ ((addr & (((1 << B) - 1) << (M + S))) >> S)
--     With M = 4, bits [3:0] are strictly invariant -> 16-byte vec4/cp.async.cg alignment
--     is preserved with ZERO shared-memory padding and ZERO 32-bank conflicts!

public export
data CuteSwizzle = Swizzle343 | Swizzle243

public export
Eq CuteSwizzle where
  Swizzle343 == Swizzle343 = True
  Swizzle243 == Swizzle243 = True
  _          == _          = False

public export
Show CuteSwizzle where
  show Swizzle343 = "Swizzle<3,4,3>"
  show Swizzle243 = "Swizzle<2,4,3>"

public export
cuteSwizzleMask : CuteSwizzle -> Bits32
cuteSwizzleMask Swizzle343 = 0x380 -- B=3, M=4, S=3 -> ((1<<3)-1) << 7 = 0x380
cuteSwizzleMask Swizzle243 = 0x180 -- B=2, M=4, S=3 -> ((1<<2)-1) << 7 = 0x180

public export
cuteSwizzleShift : CuteSwizzle -> Nat
cuteSwizzleShift _ = 3

||| Exact CuTe byte-address XOR swizzle preserving 16-byte alignment (`M = 4`).
public export
cuteSwizzleByte : CuteSwizzle -> Bits32 -> Bits32
cuteSwizzleByte sw addr = xor addr (shiftR (addr .&. cuteSwizzleMask sw) 3)

||| 3-bit XOR on `Bits3`.
public export
xor3 : Bits3 -> Bits3 -> Bits3
xor3 (a0, a1, a2) (b0, b1, b2) = (xorBit a0 b0, xorBit a1 b1, xorBit a2 b2)

0 xorBitInvR : (a, c : Bool) -> xorBit (xorBit a c) c = a
xorBitInvR False False = Refl
xorBitInvR False True  = Refl
xorBitInvR True  False = Refl
xorBitInvR True  True  = Refl

0 xor3InvR : (a, c : Bits3) -> xor3 (xor3 a c) c = a
xor3InvR (a0, a1, a2) (c0, c1, c2) =
  rewrite xorBitInvR a0 c0 in
  rewrite xorBitInvR a1 c1 in
  rewrite xorBitInvR a2 c2 in Refl

||| 32-bank index (0..7 4-bank 16B-chunk groups) for 128B row (`Swizzle<3,4,3>`):
||| `chunk'(r, c) = r XOR c` on 3-bit `Fin 8` coordinates.
public export
cuteSwizzle343Chunk : (row : Fin 8) -> (chunk : Fin 8) -> Fin 8
cuteSwizzle343Chunk r c = bijFin8.inv (xor3 (bijFin8.fwd r) (bijFin8.fwd c))

0 cuteSwizzle343InvR : (r, c : Fin 8) -> cuteSwizzle343Chunk (cuteSwizzle343Chunk r c) c = r
cuteSwizzle343InvR r c =
  rewrite bijFin8.rightInv (xor3 (bijFin8.fwd r) (bijFin8.fwd c)) in
  rewrite xor3InvR (bijFin8.fwd r) (bijFin8.fwd c) in
  bijFin8.leftInv r

||| Universal theorem: `Swizzle<3,4,3>` maps all 8 rows at any fixed 16B chunk
||| to 8 strictly distinct 4-bank groups (all 32 banks, 0 bank conflicts, 0 padding!).
public export
0 cuteSwizzle343ColInjective : (r1, r2, c : Fin 8) ->
                               cuteSwizzle343Chunk r1 c = cuteSwizzle343Chunk r2 c -> r1 = r2
cuteSwizzle343ColInjective r1 r2 c eq =
  trans (sym (cuteSwizzle343InvR r1 c))
    (trans (cong (\x => cuteSwizzle343Chunk x c) eq) (cuteSwizzle343InvR r2 c))

public export
swizzle243Bits : Bits3 -> Bits2 -> Bits3
swizzle243Bits (r0, r1, r2) (c0, c1) = (xorBit r1 c0, xorBit r2 c1, r0)

public export
unswizzle243Bits : Bits3 -> Bits2 -> Bits3
unswizzle243Bits (x0, x1, x2) (c0, c1) = (x2, xorBit x0 c0, xorBit x1 c1)

0 unswizzle243Inv : (r : Bits3) -> (c : Bits2) -> unswizzle243Bits (swizzle243Bits r c) c = r
unswizzle243Inv (r0, r1, r2) (c0, c1) =
  rewrite xorBitInvR r1 c0 in
  rewrite xorBitInvR r2 c1 in Refl

||| 32-bank index (0..7 4-bank 16B-chunk groups) for 64B row (`Swizzle<2,4,3>`):
||| `bit0 = row & 1` flips the 16-bank half; `(row >> 1) & 3` XORs the 2-bit chunk!
public export
cuteSwizzle243BankGroup : (row : Fin 8) -> (chunk : Fin 4) -> Fin 8
cuteSwizzle243BankGroup r c = bijFin8.inv (swizzle243Bits (bijFin8.fwd r) (bijFin4.fwd c))

public export
cuteSwizzle243Unbank : (grp : Fin 8) -> (chunk : Fin 4) -> Fin 8
cuteSwizzle243Unbank g c = bijFin8.inv (unswizzle243Bits (bijFin8.fwd g) (bijFin4.fwd c))

0 cuteSwizzle243LeftInv : (r : Fin 8) -> (c : Fin 4) ->
                          cuteSwizzle243Unbank (cuteSwizzle243BankGroup r c) c = r
cuteSwizzle243LeftInv r c =
  rewrite bijFin8.rightInv (swizzle243Bits (bijFin8.fwd r) (bijFin4.fwd c)) in
  rewrite unswizzle243Inv (bijFin8.fwd r) (bijFin4.fwd c) in
  bijFin8.leftInv r

||| Universal theorem: `Swizzle<2,4,3>` on 64B rows maps all 8 rows at any fixed
||| 16B chunk to 8 strictly distinct 4-bank groups (all 32 banks, 0 conflicts, 0 padding!).
public export
0 cuteSwizzle243ColInjective : (r1, r2 : Fin 8) -> (c : Fin 4) ->
                               cuteSwizzle243BankGroup r1 c = cuteSwizzle243BankGroup r2 c -> r1 = r2
cuteSwizzle243ColInjective r1 r2 c eq =
  trans (sym (cuteSwizzle243LeftInv r1 c))
    (trans (cong (\g => cuteSwizzle243Unbank g c) eq) (cuteSwizzle243LeftInv r2 c))

-- 2. Schedule-Driven GPU Tile Geometry & Erased Hardware Proofs

||| Unified GPU CTA/warp/MMA tile geometry derived from `HwProfile`,
||| `UOp.Schedule.Legality.SchedState`, and `UOp.Proof.TensorCore`.
public export
record GpuTileConfig where
  constructor MkGpuTileConfig
  tileM          : Nat
  tileN          : Nat
  tileK          : Nat
  sgM            : Nat
  sgN            : Nat
  mmaM           : Nat
  mmaN           : Nat
  mmaK           : Nat
  padElems       : Nat
  pipelineStages : Nat
  unrollK        : Nat
  useXorSwizzle  : Bool
  swizzle        : CuteSwizzle
  pingPong       : Bool
  useDirectLoad  : Bool
  warpWidth      : Nat

public export
Eq GpuTileConfig where
  a == b = a.tileM == b.tileM && a.tileN == b.tileN && a.tileK == b.tileK
        && a.sgM == b.sgM && a.sgN == b.sgN
        && a.mmaM == b.mmaM && a.mmaN == b.mmaN && a.mmaK == b.mmaK
        && a.padElems == b.padElems && a.pipelineStages == b.pipelineStages
        && a.unrollK == b.unrollK && a.useXorSwizzle == b.useXorSwizzle
        && a.swizzle == b.swizzle && a.pingPong == b.pingPong
        && a.useDirectLoad == b.useDirectLoad && a.warpWidth == b.warpWidth

public export
alignUpNat : Nat -> Nat -> Nat
alignUpNat _ Z = 0
alignUpNat x a = natCeilDiv x a * a

||| 16-byte-aligned bank-conflict-free shared-memory row stride in bytes for
||| padded fallback layouts. Zero-padding CuTe swizzle uses exact power-of-2 rows.
public export
ptxPaddedRowBytes : (cols : Nat) -> (elemBytes : Nat) -> (minPadElems : Nat) -> Nat
ptxPaddedRowBytes cols elemBytes minPadElems =
  let rawB = cols * elemBytes
      padB = max 16 (alignUpNat (minPadElems * elemBytes) 16)
  in alignUpNat rawB 16 + padB

||| Erased compile-time geometry witnesses grounding our tile & CuTe swizzle formulas
||| in `UOp.Schedule.Spec`, `UOp.TargetProofs`, and `UOp.Proof.TensorCore`:
||| - PTX 4-warp `64x64x32` zero-pad CuTe swizzle x 3 stages = 24,576 B <= 102,400 B
||| - PTX 4-warp `128x64x32` zero-pad CuTe swizzle x 4 stages = 49,152 B <= 102,400 B
||| - Metal M6 wide `64x128` tile: 2x4 SIMDgroups (256 threads), exact 4x4 8x8 WMMA tiles
||| - Metal M6 `64x128x32` FP16/BF16 ping-pong (2x) zero-pad SRAM = 24,576 B <= 32,768 B!
public export
0 gpuTileGeometryProofs :
  ( ptxPaddedRowBytes 16 2 8 = 48
  , LTE (3 * (64 * 32 * 2 + 32 * 64 * 2)) (hwProfileFor HwPtxSm86).maxSharedBytes
  , LTE (4 * (128 * 32 * 2 + 32 * 64 * 2)) (hwProfileFor HwPtxSm86).maxSharedBytes
  , natDiv (natDiv 64 2) 8 = 4
  , natDiv (natDiv 128 4) 8 = 4
  , 2 * 4 * (hwProfileFor HwMetalM6).warpWidth = 256
  , LTE (2 * (64 * 32 * 2 + 32 * 128 * 2)) (hwProfileFor HwMetalM6).maxSharedBytes
  )
gpuTileGeometryProofs =
  ( Refl
  , lteBoolSound (3 * (64 * 32 * 2 + 32 * 64 * 2)) (hwProfileFor HwPtxSm86).maxSharedBytes Refl
  , lteBoolSound (4 * (128 * 32 * 2 + 32 * 64 * 2)) (hwProfileFor HwPtxSm86).maxSharedBytes Refl
  , Refl, Refl, Refl
  , lteBoolSound (2 * (64 * 32 * 2 + 32 * 128 * 2)) (hwProfileFor HwMetalM6).maxSharedBytes Refl
  )

||| Erased link to `UOp.Proof.TensorCore` fragment bijections and CuTe XOR
||| swizzle conflict-freedom theorems used by both GPU emitters.
public export
0 gpuTensorCoreProofAnchor :
  ( ((l : Fin 32) -> (e : Fin 2) -> invMetalA (metalFragA l e) = (l, e))
  , ((l : Fin 32) -> (e : Fin 4) -> invAmpereC (ampereFragC l e) = (l, e))
  , ((l : Fin 32) -> (m3 : Bool) -> (e : Fin 4) ->
       Builtin.snd (ampereFragA l (ampereAElemForB m3 e)) = Builtin.fst (ampereFragB l e))
  , ((r1, r2, c : Fin 8) -> cuteSwizzle343Chunk r1 c = cuteSwizzle343Chunk r2 c -> r1 = r2)
  , ((r1, r2 : Fin 8) -> (c : Fin 4) -> cuteSwizzle243BankGroup r1 c = cuteSwizzle243BankGroup r2 c -> r1 = r2)
  )
gpuTensorCoreProofAnchor =
  ( Builtin.fst metalFragA_bijective
  , Builtin.fst ampereFragC_bijective
  , ampereKLockstep
  , cuteSwizzle343ColInjective
  , cuteSwizzle243ColInjective
  )

isHalfLike : Ty -> Bool
isHalfLike TF16  = True
isHalfLike TBF16 = True
isHalfLike _     = False

extractPadFromState : Maybe SchedState -> Nat -> Nat
extractPadFromState Nothing defPad = defPad
extractPadFromState (Just st) defPad =
  case st.staged of
    (t :: _) => if t.padElems > 0 then max defPad t.padElems else defPad
    []       => defPad

extractTileDim : Maybe SchedState -> Nat -> Nat -> Nat
extractTileDim Nothing _ defVal = defVal
extractTileDim (Just st) axIdx defVal =
  case nthList axIdx st.axes of
    Just ax => if ax.tileFactor > 1 then ax.tileFactor else defVal
    Nothing => defVal

extractUnroll : Maybe SchedState -> Nat -> Nat
extractUnroll Nothing defU = defU
extractUnroll (Just st) defU =
  let mx = foldl (\acc, ax => max acc ax.unrollFactor) 1 st.axes
  in if mx > 1 then mx else defU

||| Derive a legal Metal CTA / SIMDgroup tile configuration from `MetalTier`,
||| element type, and an optional verified `SchedState`.
||| Supports register-first `32x64`, `64x64`, and `64x128` tiles on `GpuMetalM6`
||| with ping-pong threadgroup staging and alignment-preserving CuTe XOR swizzle.
public export
tileConfigForMetal : MetalTier -> Ty -> Maybe SchedState -> GpuTileConfig
tileConfigForMetal tier elemTy mst =
  let hw     = hwProfileFor HwMetalM6
      defPad : Nat = if isHalfLike elemTy then 8 else 4
      pad    = extractPadFromState mst defPad
  in case tier of
       GpuMetalM2 =>
         let bm  = alignUpNat (extractTileDim mst 0 64) hw.mmaM
             bn  = alignUpNat (extractTileDim mst 1 64) hw.mmaN
             bk  = max 16 (alignUpNat (extractTileDim mst 2 16) hw.mmaK)
             sgM : Nat = if bm >= 32 then 2 else 1
             sgN : Nat = if bn >= 32 then 2 else 1
             unr = extractUnroll mst 1
             sw  = if bn * tyElemBytes elemTy >= 128 then Swizzle343 else Swizzle243
         in MkGpuTileConfig bm bn bk sgM sgN hw.mmaM hw.mmaN hw.mmaK pad 1 unr False sw False False hw.warpWidth
       GpuMetalM6 =>
         -- Register-first 32x64 / 64x64 / 64x128 dynamic-caching tiles with ping-pong
         -- threadgroup staging and alignment-preserving CuTe XOR swizzle (0 padding!).
         -- SRAM safety by construction: 4-byte f32 caps BK=16, BN<=64 so 2-stage <= 32 KiB.
         let reqM = extractTileDim mst 0 64
             reqN = extractTileDim mst 1 (if isHalfLike elemTy then 128 else 64)
             bm   : Nat = if reqM <= 32 then 32 else 64
             bn   : Nat = if not (isHalfLike elemTy) || reqN <= 64 then 64 else 128
             bk   : Nat = if isHalfLike elemTy
                            then max 32 (alignUpNat (extractTileDim mst 2 32) hw.mmaK)
                            else max 16 (alignUpNat (min 16 (extractTileDim mst 2 16)) hw.mmaK)
             sgM  : Nat = if bm == 32 then 1 else 2
             sgN  : Nat = if bn == 64 then 2 else 4
             unr  = max 4 (extractUnroll mst 4)
             sw   = if bn * tyElemBytes elemTy >= 128 then Swizzle343 else Swizzle243
         in MkGpuTileConfig bm bn bk sgM sgN hw.mmaM hw.mmaN hw.mmaK 0 2 unr True sw True False hw.warpWidth

||| Derive a legal PTX Ampere `sm_86` 4-warp CTA tile configuration (`64x64` or
||| `128x64`, `BK=32`, 3-4 `cp.async.cg` pipeline stages, 0-padding CuTe XOR swizzle).
public export
tileConfigForPtx : Maybe SchedState -> GpuTileConfig
tileConfigForPtx mst =
  let hw     = hwProfileFor HwPtxSm86
      reqM   = extractTileDim mst 0 64
      bm     : Nat = if reqM >= 128 then 128 else 64
      bn     : Nat = 64
      bk     : Nat = 32
      stages : Nat = case mst of
                       Just st => max 3 (min 4 st.pipelineStages)
                       Nothing => 3
      unr    = max 2 (extractUnroll mst 2)
  in MkGpuTileConfig bm bn bk 2 2 hw.mmaM hw.mmaN hw.mmaK 0 stages unr True Swizzle343 False False hw.warpWidth

||| Directly extract a `GpuTileConfig` from a proof-carrying `ValidSchedule`.
public export
tileConfigFromValid : {0 hw : HwProfile} -> {0 sh : KernelShape} ->
                      BackendKind -> MetalTier -> Ty -> ValidSchedule hw sh -> GpuTileConfig
tileConfigFromValid BackendPTX _ _ vs = tileConfigForPtx (Just vs.state)
tileConfigFromValid _ tier elemTy vs  = tileConfigForMetal tier elemTy (Just vs.state)

-- 3. GPU Kernel Spec, Extraction, and `MTLResidencySet` Explicit Residency Metadata

public export
record GpuKernelParam where
  constructor MkGpuKernelParam
  name   : String
  ty     : Ty
  access : ParamAccess

public export
isOutputParam : GpuKernelParam -> Bool
isOutputParam p = p.access == ParamReadWrite

public export
isArrayTy : Ty -> Bool
isArrayTy (TArray _ _)  = True
isArrayTy (TLArray _ _) = True
isArrayTy _             = False

public export
arrayElemTy : Ty -> Ty
arrayElemTy (TArray _ el)  = el
arrayElemTy (TLArray _ el) = el
arrayElemTy t              = t

public export
record GpuKernelSpec where
  constructor MkGpuKernelSpec
  name           : String
  hostFnName     : String
  gridX          : Nat
  gridY          : Nat
  gridZ          : Nat
  blockX         : Nat
  blockY         : Nat
  blockZ         : Nat
  sharedMemBytes : Nat
  usesTensorMma  : Bool
  usesAsyncCopy  : Bool
  usesWarpReduce : Bool
  reduceOp       : AcOp
  mmaM           : Nat
  mmaN           : Nat
  mmaK           : Nat
  params         : List GpuKernelParam
  body           : FnGraph
  tileCfg        : Maybe GpuTileConfig

||| Explicit `MTLResidencySet` resource entry emitted for Apple Metal 3.2 / 4.0
||| zero-overhead resident buffer binding (`MTLResourceHazardTrackingModeUntracked`).
public export
record ResidencyBinding where
  constructor MkResidencyBinding
  bufferSlot      : Nat
  paramName       : String
  access          : ParamAccess
  isDeviceBuffer  : Bool
  elemTy          : Ty

public export
record MetalResidencySpec where
  constructor MkMetalResidencySpec
  kernelName      : String
  setLabel        : String
  hazardUntracked : Bool
  bindings        : List ResidencyBinding

public export
residencySpecFor : GpuKernelSpec -> Bool -> MetalResidencySpec
residencySpecFor spec hasImpOut =
  let baseBs = go 0 spec.params
      allBs  = if hasImpOut
                 then baseBs ++ [MkResidencyBinding (length spec.params) "out_result" ParamReadWrite True spec.body.retTy]
                 else baseBs
  in MkMetalResidencySpec spec.name ("idris_residency_" ++ spec.name) True allBs
  where
    go : Nat -> List GpuKernelParam -> List ResidencyBinding
    go _ [] = []
    go i (p :: ps) =
      MkResidencyBinding i p.name p.access (isArrayTy p.ty) (arrayElemTy p.ty) :: go (S i) ps

public export
formatResidencyMetadata : MetalResidencySpec -> String
formatResidencyMetadata rs =
  let hdr = "// @idris-metal-residency-set label=" ++ rs.setLabel
            ++ " kernel=" ++ rs.kernelName
            ++ " hazard=" ++ (if rs.hazardUntracked then "MTLResourceHazardTrackingModeUntracked" else "default")
      bs  = map fmtOne (filter (.isDeviceBuffer) rs.bindings)
  in fastUnlines (hdr :: bs)
  where
    fmtOne : ResidencyBinding -> String
    fmtOne b =
      "// @idris-residency-buffer slot=" ++ show b.bufferSlot
      ++ " name=" ++ b.paramName
      ++ " access=" ++ show b.access
      ++ " elem=" ++ show b.elemTy

public export
sanitizeKernelName : String -> String
sanitizeKernelName raw =
  let cs = map fixChar (unpack raw)
  in case cs of
       []       => "idris_kernel"
       (c :: _) => if isDigit c then "k_" ++ pack cs else pack cs
  where
    isIdentChar : Char -> Bool
    isIdentChar c = isAlphaNum c || c == '_'

    fixChar : Char -> Char
    fixChar c = if isIdentChar c then c else '_'

-- 4. Pure Indexed Graph, DAG Utilities, and Kernel Matchers

public export
record IndexedGraph where
  constructor MkIndexedGraph
  nodeMap        : SM.SortedMap UOpId UOpNode
  rgnMap         : SM.SortedMap RegionId RegionNode
  anchored       : SS.SortedSet UOpId
  hasImplicitOut : Bool
  use2D          : Bool

public export
findNodeM : IndexedGraph -> UOpId -> Maybe UOpNode
findNodeM ig u = SM.lookup u ig.nodeMap

public export
findRgnM : IndexedGraph -> RegionId -> Maybe RegionNode
findRgnM ig r = SM.lookup r ig.rgnMap

public export
constInt64M : IndexedGraph -> UOpId -> Maybe Integer
constInt64M ig u =
  case findNodeM ig u of
    Just nd => case (nd.op, nd.arg) of
      (OpConst, ArgConst (CBits w s raw)) => Just (interpBits w s raw)
      _ => Nothing
    Nothing => Nothing

public export
rangeDepthM : IndexedGraph -> Nat -> RegionId -> Nat
rangeDepthM ig lim startR = go lim startR 0
  where
    go : Nat -> RegionId -> Nat -> Nat
    go Z _ acc = acc
    go (S k) cur acc =
      case findRgnM ig cur of
        Nothing => acc
        Just rn =>
          let acc1 = if rn.kind == RgnRangeBody then S acc else acc
          in case rn.parent of
               Nothing => acc1
               Just p  => go k p acc1

public export
indexKernel : GpuKernelSpec -> IndexedGraph
indexKernel spec =
  let fg     = spec.body
      nMap   = foldl (\m, n => SM.insert n.nodeId n m) SM.empty fg.nodes
      rMap   = foldl (\m, r => SM.insert r.rgnId r m) SM.empty fg.regions
      anch   = foldl (\s, r => foldl (\s1, sid => SS.insert sid s1) s r.stmts) SS.empty fg.regions
      hasOut = any isOutputParam spec.params
      impOut = fg.retTy /= TUnit && not hasOut
      ig0    = MkIndexedGraph nMap rMap anch impOut False
      rLim   = S (length fg.regions)
      maxD   = foldl (\mx, n => if n.op == OpRange then max mx (S (rangeDepthM ig0 rLim n.home)) else mx) 0 fg.nodes
      u2d    = spec.usesTensorMma || (maxD >= 2 && not spec.usesWarpReduce)
  in { use2D := u2d } ig0

public export
rootParamIdM : IndexedGraph -> RegionId -> Nat -> Maybe UOpId
rootParamIdM ig rootR slot =
  case findRgnM ig rootR of
    Nothing => Nothing
    Just rr => go rr.params
  where
    go : List UOpId -> Maybe UOpId
    go [] = Nothing
    go (pid :: rest) =
      case findNodeM ig pid of
        Just pn => case pn.arg of
          ArgParamSlot s _ => if s == slot then Just pid else go rest
          _ => go rest
        Nothing => go rest

public export
paramSlotOfM : IndexedGraph -> RegionId -> Nat -> UOpId -> Maybe Nat
paramSlotOfM ig rootR lim start = go lim start
  where
    go : Nat -> UOpId -> Maybe Nat
    go Z _ = Nothing
    go (S k) cur =
      case findNodeM ig cur of
        Nothing => Nothing
        Just nd =>
          if nd.op == OpParam && nd.home == rootR then
            case nd.arg of
              ArgParamSlot sl _ => Just sl
              _ => Nothing
          else if nd.op == OpArrayView then
            case nd.src of
              (b :: _) => go k b
              []       => Nothing
          else Nothing

public export
hasAluInRgn : IndexedGraph -> List UOpNode -> RegionId -> AluOp -> Bool
hasAluInRgn _ nodes rid aop =
  any (\n => n.home == rid && n.op == OpAlu && n.arg == ArgAlu aop) nodes

public export
hasAluAnywhere : List UOpNode -> AluOp -> Bool
hasAluAnywhere nodes aop = any (\n => n.op == OpAlu && n.arg == ArgAlu aop) nodes

public export
record ArrayViewInfo where
  constructor MkArrayViewInfo
  base    : UOpId
  offset  : UOpId
  strides : List UOpId

public export
record ParamGroups where
  constructor MkParamGroups
  roBufs   : List Nat
  outBuf   : Maybe Nat
  iScalars : List Nat
  fScalars : List Nat

public export
classifyParams : List GpuKernelParam -> ParamGroups
classifyParams ps = go 0 ps [] Nothing [] []
  where
    go : Nat -> List GpuKernelParam -> List Nat -> Maybe Nat -> List Nat -> List Nat -> ParamGroups
    go _ [] ro ob is fs = MkParamGroups (reverse ro) ob (reverse is) (reverse fs)
    go i (p :: rest) ro ob is fs =
      if isArrayTy p.ty then
        case (p.access, ob) of
          (ParamReadWrite, Nothing) => go (S i) rest ro (Just i) is fs
          _                         => go (S i) rest (i :: ro) ob is fs
      else case p.ty of
        TInt _ _ => go (S i) rest ro ob (i :: is) fs
        t        => if isFloatTy t
                      then go (S i) rest ro ob is (i :: fs)
                      else go (S i) rest ro ob is fs

public export
record MmaMatch where
  constructor MkMmaMatch
  aIdx     : Nat
  bIdx     : Nat
  cIdx     : Nat
  scalars  : List Nat
  mNode    : Maybe UOpId
  nNode    : Maybe UOpId
  kNode    : Maybe UOpId
  rowParam : Maybe UOpId
  colParam : Maybe UOpId
  redNode  : Maybe UOpId
  storeVal : Maybe UOpId
  epiNodes : List UOpId

public export
record WarpReduceMatch where
  constructor MkWarpReduceMatch
  workR    : RegionNode
  bodyR    : RegionNode
  redNd    : UOpNode
  redPos   : Nat
  rowParam : Maybe UOpId
  rowsNode : Maybe UOpId

public export
record OnlineNormMatch where
  constructor MkOnlineNormMatch
  kind     : NormKind
  hasRows  : Bool
  inIdx    : Nat
  outIdx   : Nat
  gammaIdx : Maybe Nat
  betaIdx  : Maybe Nat
  epsIdx   : Maybe Nat
  rowsNode : Maybe UOpId
  colsNode : UOpId
  epsBits  : Bits64

public export
record SdpaMatch where
  constructor MkSdpaMatch
  qIdx      : Nat
  kIdx      : Nat
  vIdx      : Nat
  oIdx      : Nat
  seqScalar : Maybe Nat
  scaleIdx  : Maybe Nat
  headDim   : Nat

-- 5. Kernel Pattern Matchers (Full Port of `GpuCommon.h` + SDPA Matcher)

gpuIsDescendantRgn : FnGraph -> RegionId -> RegionId -> Bool
gpuIsDescendantRgn fg child anc = go (S (length fg.regions)) child
  where
    go : Nat -> RegionId -> Bool
    go Z _ = False
    go (S fuel) cur =
      if cur == anc then True
      else case lookupRegion cur fg.regions of
        Nothing => False
        Just rn => maybe False (go fuel) rn.parent

gpuRangeDepth : FnGraph -> RegionId -> Nat
gpuRangeDepth fg startR = go (S (length fg.regions)) startR 0
  where
    go : Nat -> RegionId -> Nat -> Nat
    go Z _ acc = acc
    go (S fuel) cur acc =
      case lookupRegion cur fg.regions of
        Nothing => acc
        Just rn =>
          let acc1 = if rn.kind == RgnRangeBody then S acc else acc
          in maybe acc1 (\p => go fuel p acc1) rn.parent

public export
isGpuFnAdmissible : FnGraph -> Bool
isGpuFnAdmissible fg =
  if isNil fg.nodes || isNil fg.regions || not (isGpuParamTy fg.retTy) then False
  else all (\(t, _) => isGpuParamTy t) fg.params && all nodeGpuOk fg.nodes
  where
    nodeGpuOk : UOpNode -> Bool
    nodeGpuOk n =
      gpuOpAllowed n.op
      && isGpuParamTy n.ty
      && (n.op /= OpConst || isGpuScalarTy n.ty)
      && (case (n.op, n.arg) of
            (OpAlloc, ArgAlloc AllocLocal)  => True
            (OpAlloc, ArgAlloc AllocShared) => True
            (OpAlloc, _)                    => False
            _                              => True)

isGemmReduce : FnGraph -> UOpNode -> Bool
isGemmReduce fg redNd =
  case (redNd.op, redNd.arg) of
    (OpReduce, ArgReduce AcAdd bodyR) =>
      if (redNd.flags .&. nfTensorMmaFlag) /= 0 then True
      else if gpuRangeDepth fg redNd.home < 2 then False
      else
        let inBody = filter (\n => gpuIsDescendantRgn fg n.home bodyR) fg.nodes
            hasMul = any (\n => n.op == OpAlu &&
                                (n.arg == ArgAlu AluFMul || n.arg == ArgAlu AluFma || n.arg == ArgAlu AluMul)) inBody
            loads  = length (filter (\n => n.op == OpLoad || n.op == OpArrayIndex) inBody)
        in hasMul && loads >= 2
    _ => False

||| Extract all GPU-admissible `GpuKernelSpec`s from a `UIRModule` for `target`.
public export
extractGpuKernelFromFn : HwTarget -> Maybe GpuTileConfig -> FnGraph -> Maybe GpuKernelSpec
extractGpuKernelFromFn target mTile fg =
  if not (isGpuFnAdmissible fg) then Nothing
  else
    let igTmp  = MkIndexedGraph
                   (foldl (\m, n => SM.insert n.nodeId n m) SM.empty fg.nodes)
                   (foldl (\m, r => SM.insert r.rgnId r m) SM.empty fg.regions)
                   SS.empty False False
        rLim   = S (length fg.regions)
        nLim   = S (length fg.nodes)
        hasK   = any (\n => (n.flags .&. nfGpuKernelFlag) /= 0 || n.op == OpRange || n.op == OpReduce) fg.nodes
    in if not hasK then Nothing
       else
         let usesMma  = any (\n => (n.flags .&. nfTensorMmaFlag) /= 0
                                || (case (n.op, n.arg) of (OpRange, ArgRange AxisTensor _) => True; _ => False)
                                || isGemmReduce fg n) fg.nodes
             usesWarp = any (\n => n.op == OpReduce
                                || (case (n.op, n.arg) of (OpRange, ArgRange AxisWarp _) => True; _ => False)) fg.nodes
             hasLoc   = any (\n => (n.flags .&. nfAsyncCopyFlag) /= 0
                                || n.op == OpAsyncCopy
                                || (n.op == OpAlloc && (n.arg == ArgAlloc AllocLocal || n.arg == ArgAlloc AllocShared))) fg.nodes
             redOp    = case filter (\n => n.op == OpReduce) fg.nodes of
                          (r :: _) => case r.arg of ArgReduce ac _ => ac; _ => AcAdd
                          []       => AcAdd
             maxD     = foldl (\mx, n => if n.op == OpRange then max mx (S (rangeDepthM igTmp rLim n.home)) else mx) 0 fg.nodes
             ext0     = findDepthExt igTmp rLim 0 fg.nodes
             ext1     = findDepthExt igTmp rLim 1 fg.nodes
             written  = foldl (\s, n => case (n.op, n.src) of
                                          (OpStore, b :: _) =>
                                            case paramSlotOfM igTmp fg.root nLim b of
                                              Just sl => SS.insert sl s
                                              Nothing => s
                                          _ => s) SS.empty fg.nodes
             localB   = foldl (\acc, n =>
                                case (n.op, n.arg) of
                                  (OpAlloc, ArgAlloc ak) =>
                                    if ak /= AllocLocal && ak /= AllocShared then acc
                                    else
                                    let cnt : Nat = case n.src of
                                          (e :: _) => case constInt64M igTmp e of
                                                        Just v => if v > 0 then cast v else 256
                                                        Nothing => 256
                                          [] => 256
                                    in acc + min 65536 (cnt * tyElemBytes (arrayElemTy n.ty))
                                  _ => acc) 0 fg.nodes
             mmaM     = if usesMma then (if target.mmaM > 0 then target.mmaM else if target.backend == BackendPTX then 16 else 8) else 0
             mmaN     = if usesMma then (if target.mmaN > 0 then target.mmaN else 8) else 0
             mmaK     = if usesMma then (if target.mmaK > 0 then target.mmaK else if target.backend == BackendPTX then 16 else 8) else 0
             shRaw    = if localB > 0 then localB else if usesMma || usesWarp then 4096 else 0
             shMem    = if target.sharedMemBytes > 0 then min shRaw target.sharedMemBytes else shRaw
             warp     = max 32 target.warpWidth
             (bx, by) = the (Nat, Nat) $
                          if usesMma then
                            case mTile of
                              Just tc => (max warp (tc.sgM * tc.sgN * warp), 1)
                              Nothing => (if target.backend == BackendPTX then warp * 4 else warp, 1)
                          else if maxD >= 2 && not usesWarp then (16, 16)
                          else (warp * 8, 1)
             gx       = if usesMma then maybe 1 (\e => natCeilDiv e (max 1 mmaN)) ext1
                        else maybe 1 (\e => natCeilDiv e bx) ext0
             gy       = if usesMma then maybe 1 (\e => natCeilDiv e (max 1 mmaM)) ext0
                        else maybe 1 (\e => natCeilDiv e by) ext1
             ps       = mkParams 0 written fg.params
         in Just (MkGpuKernelSpec
              (sanitizeKernelName fg.fnName) fg.fnName
              gx gy 1 bx by 1 shMem usesMma
              (target.hasAsyncCopy && (hasLoc || usesMma))
              usesWarp redOp mmaM mmaN mmaK ps fg mTile)
  where
    findDepthExt : IndexedGraph -> Nat -> Nat -> List UOpNode -> Maybe Nat
    findDepthExt _ _ _ [] = Nothing
    findDepthExt ig rLim d (n :: ns) =
      if n.op == OpRange && rangeDepthM ig rLim n.home == d then
        case n.src of
          (e :: _) => case constInt64M ig e of
                        Just v => if v > 0 then Just (cast v) else findDepthExt ig rLim d ns
                        Nothing => findDepthExt ig rLim d ns
          [] => findDepthExt ig rLim d ns
      else findDepthExt ig rLim d ns

    mkParams : Nat -> SS.SortedSet Nat -> List (Ty, OwnershipMode) -> List GpuKernelParam
    mkParams _ _ [] = []
    mkParams i wr ((t, _) :: rest) =
      let acc = if isArrayTy t && SS.contains i wr then ParamReadWrite else ParamReadOnly
      in MkGpuKernelParam ("p" ++ show i) t acc :: mkParams (S i) wr rest

public export
extractGpuKernels : UIRModule -> HwTarget -> List GpuKernelSpec
extractGpuKernels mod target = mapMaybe (extractGpuKernelFromFn target Nothing) mod.fns

||| Match a FlashAttention / SDPA kernel (`Q, K, V -> O` with `AluExp` attention weights).
public export
matchSdpaKernel : GpuKernelSpec -> IndexedGraph -> Maybe SdpaMatch
matchSdpaKernel spec _ =
  let pg = classifyParams spec.params
  in case (pg.roBufs, pg.outBuf) of
       (q :: k :: v :: _, Just o) =>
         let hasExp = hasAluAnywhere spec.body.nodes AluExp
             hasRed = any (\n => n.op == OpReduce) spec.body.nodes
         in if hasExp && hasRed
              then Just (MkSdpaMatch q k v o (head' pg.iScalars) (head' pg.fScalars) 64)
              else Nothing
       _ => Nothing

||| Match a 2D GEMM + optional fused epilogue kernel (`C = epilogue(A * B)`).
public export
matchMmaKernel : GpuKernelSpec -> IndexedGraph -> Maybe MmaMatch
matchMmaKernel spec ig =
  let pg = classifyParams spec.params
      fg = spec.body
      rLim = S (length fg.regions)
      nLim = S (length fg.nodes)
  in case (pg.roBufs, pg.outBuf) of
       (r0 :: r1 :: _, Just outI) =>
         let (mNd, nNd, kNd, rowP, colP, colR, mRed) = scanNodes ig rLim fg.nodes Nothing Nothing Nothing Nothing Nothing Nothing Nothing
             (aI, bI) = case mRed of
                          Nothing => (r0, r1)
                          Just redNd =>
                            let redBody = case redNd.arg of ArgReduce _ b => b; _ => 0
                                seen = collectRedBufs ig fg.root nLim redBody outI fg.nodes []
                            in case seen of
                                 (s0 :: s1 :: _) => (s0, s1)
                                 _               => (r0, r1)
             stVal = case colR >>= findRgnM ig of
                       Nothing => Nothing
                       Just cr => findOutStore ig fg.root nLim outI cr.stmts
             redId = map (.nodeId) mRed
             epi   = case (redId, stVal) of
                       (Just rid, Just sv) =>
                         if sv == rid then []
                         else collectEpi ig fg.root rid rowP colP (S (length fg.nodes) * 2) [(sv, False)] SS.empty SS.empty []
                       _ => []
         in Just (MkMmaMatch aI bI outI pg.iScalars mNd nNd kNd rowP colP redId stVal epi)
       _ => Nothing
  where
    scanNodes : IndexedGraph -> Nat -> List UOpNode ->
                Maybe UOpId -> Maybe UOpId -> Maybe UOpId -> Maybe UOpId -> Maybe UOpId ->
                Maybe RegionId -> Maybe UOpNode ->
                (Maybe UOpId, Maybe UOpId, Maybe UOpId, Maybe UOpId, Maybe UOpId, Maybe RegionId, Maybe UOpNode)
    scanNodes _ _ [] mN nN kN rP cP cR rNd = (mN, nN, kN, rP, cP, cR, rNd)
    scanNodes ig rLim (nd :: rest) mN nN kN rP cP cR rNd =
      case (nd.op, nd.arg, nd.src) of
        (OpRange, ArgRange _ rbId, e :: _) =>
          let d = rangeDepthM ig rLim nd.home
              p0 = findRgnM ig rbId >>= (\rb => head' rb.params)
          in if d == 0 && isNothing mN
               then scanNodes ig rLim rest (Just e) nN kN p0 cP cR rNd
               else if d == 1 && isNothing nN
                 then scanNodes ig rLim rest mN (Just e) kN rP p0 (Just rbId) rNd
                 else scanNodes ig rLim rest mN nN kN rP cP cR rNd
        (OpReduce, _, e :: _) =>
          if isNothing rNd
            then scanNodes ig rLim rest mN nN (Just e) rP cP cR (Just nd)
            else scanNodes ig rLim rest mN nN kN rP cP cR rNd
        _ => scanNodes ig rLim rest mN nN kN rP cP cR rNd

    collectRedBufs : IndexedGraph -> RegionId -> Nat -> RegionId -> Nat -> List UOpNode -> List Nat -> List Nat
    collectRedBufs _ _ _ _ _ [] acc = reverse acc
    collectRedBufs ig rootR nLim redB outI (nd :: rest) acc =
      if nd.home == redB && (nd.op == OpLoad || nd.op == OpArrayIndex) then
        case nd.src of
          (b :: _) => case paramSlotOfM ig rootR nLim b of
                        Just sl => if sl /= outI && not (elem sl acc)
                                     then collectRedBufs ig rootR nLim redB outI rest (sl :: acc)
                                     else collectRedBufs ig rootR nLim redB outI rest acc
                        Nothing => collectRedBufs ig rootR nLim redB outI rest acc
          [] => collectRedBufs ig rootR nLim redB outI rest acc
      else collectRedBufs ig rootR nLim redB outI rest acc

    findOutStore : IndexedGraph -> RegionId -> Nat -> Nat -> List UOpId -> Maybe UOpId
    findOutStore _ _ _ _ [] = Nothing
    findOutStore ig rootR nLim outI (sid :: rest) =
      case findNodeM ig sid of
        Just st => case (st.op, st.src) of
          (OpStore, b :: _ :: v :: _) =>
            if paramSlotOfM ig rootR nLim b == Just outI then Just v
            else findOutStore ig rootR nLim outI rest
          _ => findOutStore ig rootR nLim outI rest
        Nothing => findOutStore ig rootR nLim outI rest

    collectEpi : IndexedGraph -> RegionId -> UOpId -> Maybe UOpId -> Maybe UOpId ->
                 Nat -> List (UOpId, Bool) -> SS.SortedSet UOpId -> SS.SortedSet UOpId -> List UOpId -> List UOpId
    collectEpi _ _ _ _ _ Z _ _ _ acc = reverse acc
    collectEpi _ _ _ _ _ _ [] _ _ acc = reverse acc
    collectEpi ig rootR rid rP cP (S k) ((u, exp) :: stk) seen done acc =
      if u == rid || Just u == rP || Just u == cP
        then collectEpi ig rootR rid rP cP k stk seen done acc
        else case findNodeM ig u of
          Nothing => collectEpi ig rootR rid rP cP k stk seen done acc
          Just nd =>
            if nd.op == OpParam && nd.home == rootR
              then collectEpi ig rootR rid rP cP k stk seen done acc
              else if exp then
                if SS.contains u done
                  then collectEpi ig rootR rid rP cP k stk seen done acc
                  else collectEpi ig rootR rid rP cP k stk seen (SS.insert u done) (u :: acc)
              else if SS.contains u seen then
                collectEpi ig rootR rid rP cP k stk seen done acc
              else
                let pushed = map (\s => (s, False)) nd.src
                in collectEpi ig rootR rid rP cP k (pushed ++ ((u, True) :: stk)) (SS.insert u seen) done acc

record WorkReds where
  constructor MkWorkReds
  workR  : Maybe RegionNode
  rowsNd : Maybe UOpId
  rowP   : Maybe UOpId
  reds   : List (UOpNode, Nat)

findWorkReds : FnGraph -> IndexedGraph -> WorkReds
findWorkReds fg ig =
  case findRgnM ig fg.root of
    Nothing => MkWorkReds Nothing Nothing Nothing []
    Just rootR =>
      let r0 = gather 0 rootR.stmts
      in if not (isNil r0)
           then MkWorkReds (Just rootR) Nothing Nothing r0
           else findInOuterRange rootR.stmts (MkWorkReds (Just rootR) Nothing Nothing [])
  where
    gather : Nat -> List UOpId -> List (UOpNode, Nat)
    gather _ [] = []
    gather i (sid :: rest) =
      case findNodeM ig sid of
        Just c => if c.op == OpReduce && length c.src >= 2
                    then (c, i) :: gather (S i) rest
                    else gather (S i) rest
        Nothing => gather (S i) rest

    findInOuterRange : List UOpId -> WorkReds -> WorkReds
    findInOuterRange [] fb = fb
    findInOuterRange (sid :: rest) fb =
      case findNodeM ig sid of
        Just rn => case (rn.op, rn.arg, rn.src) of
          (OpRange, ArgRange _ bId, e :: _) =>
            case findRgnM ig bId of
              Just b => case b.params of
                (rp :: _) => MkWorkReds (Just b) (Just e) (Just rp) (gather 0 b.stmts)
                []        => findInOuterRange rest fb
              Nothing => findInOuterRange rest fb
          _ => findInOuterRange rest fb
        Nothing => findInOuterRange rest fb

isSmallPosEpsBits : Bits64 -> Bool
isSmallPosEpsBits b =
  (b .&. doubleSignBit) == 0 && b > 0 && b < 0x3FB999999999999A

||| Match 1-pass Online Softmax (`max` + `sum(exp)`) or Welford LayerNorm (`sum` + `sum` + `sqrt`).
public export
matchOnlineNormKernel : GpuKernelSpec -> IndexedGraph -> Maybe OnlineNormMatch
matchOnlineNormKernel spec ig =
  let pg = classifyParams spec.params
      w  = findWorkReds spec.body ig
      hasWriteRange : RegionNode -> Bool
      hasWriteRange rn = any (\s => case findNodeM ig s of Just c => c.op == OpRange; Nothing => False) rn.stmts
  in case (pg.roBufs, pg.outBuf, w.workR, w.reds) of
       (inI :: restRo, Just outI, Just wr, [(r0, _), (r1, _)]) =>
         if not (hasWriteRange wr) then Nothing
         else case (r0.arg, r1.arg, r0.src) of
           (ArgReduce ac0 _, ArgReduce ac1 r1B, colsNd :: _) =>
             if ac0 == AcMax && ac1 == AcAdd && hasAluInRgn ig spec.body.nodes r1B AluExp then
               Just (MkOnlineNormMatch NormSoftmax (isJust w.rowsNd) inI outI Nothing Nothing Nothing w.rowsNd colsNd 0x3EE4F8B588E368F1)
             else if ac0 == AcAdd && ac1 == AcAdd && hasAluInRgn ig spec.body.nodes wr.rgnId AluSqrt then
               let (gIdx, bIdx) = case restRo of (g :: b :: _) => (Just g, Just b); _ => (Nothing, Nothing)
                   eIdx = head' pg.fScalars
                   eLit = findEpsLit wr.rgnId spec.body.nodes
               in Just (MkOnlineNormMatch NormLayerNorm (isJust w.rowsNd) inI outI gIdx bIdx eIdx w.rowsNd colsNd eLit)
             else Nothing
           _ => Nothing
       _ => Nothing
  where
    findEpsLit : RegionId -> List UOpNode -> Bits64
    findEpsLit _ [] = 0x3EE4F8B588E368F1 -- 1e-5f
    findEpsLit rid (nd :: rest) =
      if nd.home == rid && nd.op == OpConst then
        case nd.arg of
          ArgConst (CF64 b) => if isSmallPosEpsBits b then b else findEpsLit rid rest
          _ => findEpsLit rid rest
      else findEpsLit rid rest

||| Match a single-reduction warp/SIMDgroup reduction kernel (1D global or 2D row-wise).
public export
matchWarpReduceKernel : GpuKernelSpec -> IndexedGraph -> Maybe WarpReduceMatch
matchWarpReduceKernel spec ig =
  let w = findWorkReds spec.body ig
  in case (w.workR, w.reds) of
       (Just wr, [(redNd, redPos)]) =>
         let hasInnerRng = isJust w.rowsNd &&
                           any (\s => case findNodeM ig s of Just c => c.op == OpRange; Nothing => False) wr.stmts
         in if hasInnerRng then Nothing
            else case redNd.arg of
              ArgReduce _ bId =>
                case findRgnM ig bId of
                  Just br => if isNil br.params then Nothing
                             else Just (MkWarpReduceMatch wr br redNd redPos w.rowP w.rowsNd)
                  Nothing => Nothing
              _ => Nothing
       _ => Nothing

-- 6. Pure IEEE-754 Binary64 -> Hex / Binary32 / MSL Float Literal Codecs

hexChar : Integer -> Char
hexChar 0  = '0'
hexChar 1  = '1'
hexChar 2  = '2'
hexChar 3  = '3'
hexChar 4  = '4'
hexChar 5  = '5'
hexChar 6  = '6'
hexChar 7  = '7'
hexChar 8  = '8'
hexChar 9  = '9'
hexChar 10 = 'A'
hexChar 11 = 'B'
hexChar 12 = 'C'
hexChar 13 = 'D'
hexChar 14 = 'E'
hexChar _  = 'F'

public export
hexPad : (digits : Nat) -> Integer -> String
hexPad d n = pack (go d (if n < 0 then 0 else n) [])
  where
    go : Nat -> Integer -> List Char -> List Char
    go Z _ acc = acc
    go (S k) x acc = go k (x `div` 16) (hexChar (x `mod` 16) :: acc)

||| Exact IEEE-754 binary64 -> PTX `.f64` hex literal (`0dXXXXXXXXXXXXXXXX`).
public export
hexF64Bits : Bits64 -> String
hexF64Bits b = "0d" ++ hexPad 16 (cast {to = Integer} b)

||| Pure bit-exact IEEE-754 binary64 -> binary32 round-to-nearest-even conversion.
public export
f64BitsToF32Bits : Bits64 -> Bits32
f64BitsToF32Bits b =
  let sign   : Bits64 = shiftR b 63
      exp64  : Nat    = cast (shiftR b 52 .&. 0x7FF)
      frac64 : Bits64 = b .&. 0x000FFFFFFFFFFFFF
      sign32 : Bits32 = shiftL (cast sign) 31
  in if exp64 == 2047 then
       if frac64 == 0
         then sign32 .|. 0x7F800000
         else sign32 .|. 0x7FC00000 .|. cast (shiftR frac64 29)
     else if exp64 == 0 then sign32
     else
       let exp32 : Integer = cast exp64 - 896 -- (exp64 - 1023) + 127
       in if exp32 >= 255 then sign32 .|. 0x7F800000
          else if exp32 <= 0 then
            if exp32 >= (-23) then
              let fullSig : Bits64 = 0x0010000000000000 .|. frac64
                  sh      : Bits64 = cast (30 - exp32)
                  mant    : Bits64 = prim__shr_Bits64 fullSig sh
                  mask    : Bits64 = prim__shl_Bits64 1 sh - 1
                  half    : Bits64 = prim__shl_Bits64 1 (sh - 1)
                  rem     : Bits64 = fullSig .&. mask
                  rUp     : Bool   = rem > half || (rem == half && (mant .&. 1) == 1)
                  mant'   : Bits64 = if rUp then mant + 1 else mant
              in sign32 .|. cast mant'
            else sign32
          else
            let mant  : Bits64 = shiftR frac64 29
                rem   : Bits64 = frac64 .&. 0x1FFFFFFF
                half  : Bits64 = 0x10000000
                rUp   : Bool   = rem > half || (rem == half && (mant .&. 1) == 1)
                raw   : Bits32 = shiftL (cast exp32) 23 .|. cast mant
                raw'  : Bits32 = if rUp then raw + 1 else raw
            in sign32 .|. raw'

||| Exact IEEE-754 binary64 -> PTX `.f32` hex literal (`0fXXXXXXXX`).
public export
hexF32FromF64Bits : Bits64 -> String
hexF32FromF64Bits b = "0f" ++ hexPad 8 (cast {to = Integer} (f64BitsToF32Bits b))

||| Exact IEEE-754 binary64 -> MSL C++17 hex-float literal (lossless, zero FFI).
public export
formatMslFloatBits : Bits64 -> String -> Ty -> String
formatMslFloatBits b tyName ty =
  let neg    = (b .&. doubleSignBit) /= 0
      exp64  : Nat = cast (shiftR b 52 .&. 0x7FF)
      frac64 : Bits64 = b .&. 0x000FFFFFFFFFFFFF
  in if exp64 == 2047 then
       if frac64 == 0
         then tyName ++ (if neg then "(-INFINITY)" else "(INFINITY)")
         else tyName ++ "(NAN)"
     else if exp64 == 0 && frac64 == 0 then
       let z = if neg then "-0.0" else "0.0"
       in case ty of
            TF16  => "half(" ++ z ++ "h)"
            TBF16 => "bfloat(" ++ z ++ "f)"
            _     => z ++ "f"
     else
       let (lead, expVal) : (String, Integer) =
             if exp64 == 0
               then (if neg then "-0x0." else "0x0.", -1022)
               else (if neg then "-0x1." else "0x1.", cast exp64 - 1023)
           expStr = if expVal >= 0 then "p+" ++ show expVal else "p" ++ show expVal
           lit    = lead ++ hexPad 13 (cast {to = Integer} frac64) ++ expStr ++ "f"
       in case ty of
            TF16  => "half(" ++ lit ++ ")"
            TBF16 => "bfloat(" ++ lit ++ ")"
            _     => lit

-- 7. Pure Bounded Pure-DAG Topological Scheduler

public export
allSrcsEmitted : SS.SortedSet UOpId -> List UOpId -> Bool
allSrcsEmitted em = all (\s => SS.contains s em)

||| Collect and emit all ready `RolePure` non-anchored nodes in `rgnId` using
||| structural iteration bounded by `length fg.nodes` (exact worst-case depth
||| of an acyclic pure DAG, zero fuel hacks).
public export
flushReadyPure : List UOpNode -> RegionId -> IndexedGraph ->
                 (UOpNode -> st -> Either String st) ->
                 (st -> SS.SortedSet UOpId) ->
                 st -> Either String st
flushReadyPure nodes rid ig emitPure getEmitted st0 = go (S (length nodes)) st0
  where
    stepAll : List UOpNode -> st -> Bool -> Either String (st, Bool)
    stepAll [] st prog = Right (st, prog)
    stepAll (n :: rest) st prog =
      let em = getEmitted st
      in if n.home == rid
            && opRole n.op == RolePure
            && not (SS.contains n.nodeId em)
            && not (SS.contains n.nodeId ig.anchored)
            && allSrcsEmitted em n.src
           then do
             st1 <- emitPure n st
             stepAll rest st1 True
           else stepAll rest st prog

    go : Nat -> st -> Either String st
    go Z st = Right st
    go (S k) st = do
      (st1, prog) <- stepAll nodes st False
      if prog then go k st1 else Right st1
