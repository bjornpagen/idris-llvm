-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Shared GPU kernel extraction, schedule-driven tile configuration,
||| `MTLResidencySet` metadata, IEEE-754 literal codecs, and MMA /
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
import UOp.Pass.Rangeify
import UOp.Proof.TensorCore
import UOp.Schedule.Legality
import UOp.Schedule.Search
import UOp.Schedule.Spec
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Wire

%default total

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

-- 1c. Reduction Reassociation Flag & Predicate
--     Permission to contract multiply-adds (`nfFpContract = 512`) does NOT
--     authorize reordering a floating-point reduction across threads or SIMD
--     lanes; parallel/online/warp reduction rewriting requires explicit
--     `nfReduceReassoc` (bit 12, unused on `OpReduce`).

public export
nfReduceReassoc : Bits16
nfReduceReassoc = 4096

||| True iff `nd` is an `OpReduce` whose reduction order may be reassociated
||| across cooperative lanes/threadgroups. Integer/bitwise reductions are
||| associative by algebra; floating-point reductions require explicit
||| `nfReduceReassoc` (never implied by `nfFpContract`).
public export
reduceAllowsReassoc : UOpNode -> Bool
reduceAllowsReassoc nd =
  nd.op == OpReduce && (not (isFloatTy nd.ty) || (nd.flags .&. nfReduceReassoc) /= 0)

-- 3. GPU Kernel Spec, Closed Launch Representation, and `MTLResidencySet` Metadata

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

||| Closed execution kind for a scheduled GPU contraction.
public export
data CheckedContractionKind : Type where
  CkDenseSingle : CheckedContractionKind
  ||| Column offset (normal B) or row offset (transposed B) for the `up` half.
  CkGateUpGeGlu : (rhsUpOff : Nat) -> CheckedContractionKind

public export
Eq CheckedContractionKind where
  CkDenseSingle   == CkDenseSingle   = True
  CkGateUpGeGlu a == CkGateUpGeGlu b = a == b
  _               == _               = False

public export
Show CheckedContractionKind where
  show CkDenseSingle         = "dense_single"
  show (CkGateUpGeGlu upOff) = "gate_up_geglu(off=" ++ show upOff ++ ")"

||| Boundary-checked GPU contraction carrying the verified `ContractionDesc`,
||| the legality-proved `ValidContractionSchedule hw desc` (erased `0` proofs,
||| zero runtime overhead), statically resolved positive dimensions & strides,
||| and closed epilogue kind. Zero duplicated buffer indices or transpose flags.
public export
record CheckedContraction where
  constructor MkCheckedContraction
  0 hw      : HwProfile
  desc      : ContractionDesc
  valid     : ValidContractionSchedule hw desc
  rows      : Nat
  cols      : Nat
  inner     : Nat
  lhsStride : Nat
  rhsStride : Nat
  outStride : Nat
  kind      : CheckedContractionKind

||| Authoritative checked schedule (convenience projection over `valid.sched`).
public export
(.sched) : CheckedContraction -> ContractionSchedule
(.sched) c = c.valid.sched

||| True iff RHS is stored transposed `[N, K]` (derived once from `desc.rhs.repr`).
public export
(.rhsTrans) : CheckedContraction -> Bool
(.rhsTrans) c = reprIsTransposed c.desc.rhs.repr

public export
Eq CheckedContraction where
  a == b = a.desc == b.desc
        && a.sched == b.sched
        && a.rows == b.rows
        && a.cols == b.cols
        && a.inner == b.inner
        && a.lhsStride == b.lhsStride
        && a.rhsStride == b.rhsStride
        && a.outStride == b.outStride
        && a.kind == b.kind

||| Maximum 32-bit unsigned GPU grid/thread coordinate (`2^32 - 1`).
public export
maxGpuUint32 : Nat
maxGpuUint32 = 4294967295

||| Resolved extent of a GPU launch axis, distinguishing static constants
||| (including `0` for empty dispatches), root integer parameter slots, and
||| unresolvable expressions that must be rejected at dispatch time.
public export
data GridExtent
  = ExtentConst Nat
  | ExtentParam Nat
  | ExtentUnresolved

public export
Eq GridExtent where
  ExtentConst a    == ExtentConst b    = a == b
  ExtentParam a    == ExtentParam b    = a == b
  ExtentUnresolved == ExtentUnresolved = True
  _                == _                = False

public export
Show GridExtent where
  show (ExtentConst n)  = "const:" ++ show n
  show (ExtentParam sl) = "param:" ++ show sl
  show ExtentUnresolved = "unresolved"

||| Dispatch rule for one grid axis: static dimension (including `0`),
||| `ceilDiv arg[slot] divisor`, or explicitly unresolved.
public export
data GridAxisRule
  = AxisConst Nat
  | AxisParamDiv Nat Nat
  | AxisUnresolved

public export
Eq GridAxisRule where
  AxisConst a        == AxisConst b        = a == b
  AxisParamDiv s1 d1 == AxisParamDiv s2 d2 = s1 == s2 && d1 == d2
  AxisUnresolved     == AxisUnresolved     = True
  _                  == _                  = False

public export
formatGridAxisRule : GridAxisRule -> String
formatGridAxisRule (AxisConst n)       = "const:" ++ show n
formatGridAxisRule (AxisParamDiv sl d) = "param:" ++ show sl ++ ":div:" ++ show d
formatGridAxisRule AxisUnresolved      = "unresolved"

public export
Show GridAxisRule where
  show = formatGridAxisRule

||| Closed typed launch mapping carrying only the extents and block shape
||| legal for each kernel execution strategy.
public export
data LaunchMapping
  = MapTiledMma CheckedContraction
  | MapGroupPerRow GridExtent Nat
  | MapSingleGroup Nat
  | MapWarpPerRow GridExtent Nat Nat
  | MapGlobalReduce GridExtent Nat
  | MapElement1D GridExtent Nat
  | MapElement2D GridExtent GridExtent Nat Nat
  | MapScalar

public export
Eq LaunchMapping where
  MapTiledMma a            == MapTiledMma b            = a == b
  MapGroupPerRow e1 b1     == MapGroupPerRow e2 b2     = e1 == e2 && b1 == b2
  MapSingleGroup b1        == MapSingleGroup b2        = b1 == b2
  MapWarpPerRow e1 b1 w1   == MapWarpPerRow e2 b2 w2   = e1 == e2 && b1 == b2 && w1 == w2
  MapGlobalReduce e1 b1    == MapGlobalReduce e2 b2    = e1 == e2 && b1 == b2
  MapElement1D e1 b1       == MapElement1D e2 b2       = e1 == e2 && b1 == b2
  MapElement2D r1 c1 x1 y1 == MapElement2D r2 c2 x2 y2 = r1 == r2 && c1 == c2 && x1 == x2 && y1 == y2
  MapScalar                == MapScalar                = True
  _                        == _                        = False

public export
launchModeName : LaunchMapping -> String
launchModeName (MapTiledMma _)        = "tiled_mma"
launchModeName (MapGroupPerRow _ _)   = "group_per_row"
launchModeName (MapSingleGroup _)     = "single_group"
launchModeName (MapWarpPerRow _ _ _)  = "warp_per_row"
launchModeName (MapGlobalReduce _ _)  = "global_reduce"
launchModeName (MapElement1D _ _)     = "element_1d"
launchModeName (MapElement2D _ _ _ _) = "element_2d"
launchModeName MapScalar              = "scalar"

ruleForExtent : GridExtent -> Nat -> GridAxisRule
ruleForExtent (ExtentConst n)  d = AxisConst (if n == 0 then 0 else natCeilDiv n (max 1 d))
ruleForExtent (ExtentParam sl) d = AxisParamDiv sl (max 1 d)
ruleForExtent ExtentUnresolved _ = AxisUnresolved

public export
launchGridRules : LaunchMapping -> (GridAxisRule, GridAxisRule, GridAxisRule)
launchGridRules (MapTiledMma plan) =
  (AxisConst (natCeilDiv plan.cols plan.sched.tileN), AxisConst (natCeilDiv plan.rows plan.sched.tileM), AxisConst 1)
launchGridRules (MapGroupPerRow ext _)      = (ruleForExtent ext 1, AxisConst 1, AxisConst 1)
launchGridRules (MapSingleGroup _)          = (AxisConst 1, AxisConst 1, AxisConst 1)
launchGridRules (MapWarpPerRow ext _ wpg)   = (ruleForExtent ext (max 1 wpg), AxisConst 1, AxisConst 1)
launchGridRules (MapGlobalReduce ext bx)    = (ruleForExtent ext (max 1 bx), AxisConst 1, AxisConst 1)
launchGridRules (MapElement1D ext bx)       = (ruleForExtent ext (max 1 bx), AxisConst 1, AxisConst 1)
launchGridRules (MapElement2D rExt cExt bx by) =
  (ruleForExtent cExt (max 1 bx), ruleForExtent rExt (max 1 by), AxisConst 1)
launchGridRules MapScalar                   = (AxisConst 1, AxisConst 1, AxisConst 1)

public export
launchBlockDims : LaunchMapping -> (Nat, Nat, Nat)
launchBlockDims (MapTiledMma plan)      = (plan.sched.threadsX, plan.sched.threadsY, 1)
launchBlockDims (MapGroupPerRow _ bx)   = (bx, 1, 1)
launchBlockDims (MapSingleGroup bx)     = (bx, 1, 1)
launchBlockDims (MapWarpPerRow _ bx _)  = (bx, 1, 1)
launchBlockDims (MapGlobalReduce _ bx)  = (bx, 1, 1)
launchBlockDims (MapElement1D _ bx)     = (bx, 1, 1)
launchBlockDims (MapElement2D _ _ bx by) = (bx, by, 1)
launchBlockDims MapScalar               = (1, 1, 1)

public export
formatLaunchDescriptor : LaunchMapping -> String
formatLaunchDescriptor lm =
  let (rx, ry, rz) = launchGridRules lm
      (bx, by, bz) = launchBlockDims lm
  in "mode=" ++ launchModeName lm
     ++ " grid_x=" ++ formatGridAxisRule rx
     ++ " grid_y=" ++ formatGridAxisRule ry
     ++ " grid_z=" ++ formatGridAxisRule rz
     ++ " block=" ++ show bx ++ "x" ++ show by ++ "x" ++ show bz

public export
Show LaunchMapping where
  show = formatLaunchDescriptor

public export
data LaunchError
  = ErrUnresolvedExtent String
  | ErrMissingParam Nat
  | ErrNegativeExtent Nat Integer
  | ErrGridOverflow String Nat
  | ErrInvalidBlock Nat Nat Nat

public export
Eq LaunchError where
  ErrUnresolvedExtent a    == ErrUnresolvedExtent b    = a == b
  ErrMissingParam a        == ErrMissingParam b        = a == b
  ErrNegativeExtent s1 v1  == ErrNegativeExtent s2 v2  = s1 == s2 && v1 == v2
  ErrGridOverflow a1 n1    == ErrGridOverflow a2 n2    = a1 == a2 && n1 == n2
  ErrInvalidBlock x1 y1 z1 == ErrInvalidBlock x2 y2 z2 = x1 == x2 && y1 == y2 && z1 == z2
  _                        == _                        = False

public export
Show LaunchError where
  show (ErrUnresolvedExtent ax) = "unresolved grid extent on axis " ++ ax
  show (ErrMissingParam sl)     = "missing launch parameter slot " ++ show sl
  show (ErrNegativeExtent sl v) = "negative extent " ++ show v ++ " at parameter slot " ++ show sl
  show (ErrGridOverflow ax n)   = "grid overflow on axis " ++ ax ++ ": " ++ show n ++ " > " ++ show maxGpuUint32
  show (ErrInvalidBlock x y z)  = "invalid block dims " ++ show x ++ "x" ++ show y ++ "x" ++ show z

public export
data DispatchGrid
  = DispatchEmpty
  | DispatchRun Nat Nat Nat Nat Nat Nat

public export
Eq DispatchGrid where
  DispatchEmpty == DispatchEmpty = True
  DispatchRun gx1 gy1 gz1 bx1 by1 bz1 == DispatchRun gx2 gy2 gz2 bx2 by2 bz2 =
    gx1 == gx2 && gy1 == gy2 && gz1 == gz2 && bx1 == bx2 && by1 == by2 && bz1 == bz2
  _ == _ = False

public export
Show DispatchGrid where
  show DispatchEmpty = "empty"
  show (DispatchRun gx gy gz bx by bz) =
    "grid=" ++ show gx ++ "x" ++ show gy ++ "x" ++ show gz
    ++ " block=" ++ show bx ++ "x" ++ show by ++ "x" ++ show bz

||| Evaluate a `LaunchMapping` against runtime integer parameter values once
||| at the dispatch boundary, validating block dims, unresolved/missing/negative
||| extents, empty zero-sized launches, and 32-bit GPU thread-grid bounds.
public export
evalLaunchGrid : LaunchMapping -> (Nat -> Maybe Integer) -> Either LaunchError DispatchGrid
evalLaunchGrid lm lookupParam =
  let (bx, by, bz) = launchBlockDims lm
      (rx, ry, rz) = launchGridRules lm
  in if bx == 0 || by == 0 || bz == 0
       then Left (ErrInvalidBlock bx by bz)
       else do
         gx <- evalAxis "x" rx
         gy <- evalAxis "y" ry
         gz <- evalAxis "z" rz
         if gx == 0 || gy == 0 || gz == 0
           then Right DispatchEmpty
           else do
             checkThreads "x" gx bx
             checkThreads "y" gy by
             checkThreads "z" gz bz
             Right (DispatchRun gx gy gz bx by bz)
  where
    maxI : Integer
    maxI = cast maxGpuUint32

    evalAxis : String -> GridAxisRule -> Either LaunchError Nat
    evalAxis ax AxisUnresolved = Left (ErrUnresolvedExtent ax)
    evalAxis _  (AxisConst n)  = Right n
    evalAxis ax (AxisParamDiv sl d) =
      case lookupParam sl of
        Nothing => Left (ErrMissingParam sl)
        Just v  =>
          if v < 0 then Left (ErrNegativeExtent sl v)
          else if v == 0 then Right 0
          else if v > maxI then Left (ErrGridOverflow ax (cast v))
          else Right (natCeilDiv (cast v) (max 1 d))

    checkThreads : String -> Nat -> Nat -> Either LaunchError ()
    checkThreads ax g b =
      let tot : Integer = cast g * cast b
      in if tot > maxI
           then Left (ErrGridOverflow ax (cast tot))
           else Right ()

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
  usesAsyncCopy  : Bool
  usesWarpReduce : Bool
  reduceOp       : AcOp
  mmaM           : Nat
  mmaN           : Nat
  mmaK           : Nat
  params         : List GpuKernelParam
  body           : FnGraph
  contraction    : Maybe CheckedContraction
  launch         : LaunchMapping

public export
(.usesTensorMma) : GpuKernelSpec -> Bool
(.usesTensorMma) spec = isJust spec.contraction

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
      u2d    = spec.usesTensorMma || spec.blockY > 1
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

||| Resolve an extent SSA node to a closed `GridExtent` (`ExtentConst`,
||| `ExtentParam`, or `ExtentUnresolved`). Preserves `0` as `ExtentConst 0`
||| so empty launches remain distinct from unresolved dynamic expressions.
public export
resolveGridExtent : IndexedGraph -> RegionId -> Nat -> UOpId -> GridExtent
resolveGridExtent _  _     Z       _ = ExtentUnresolved
resolveGridExtent ig rootR (S lim) u =
  case findNodeM ig u of
    Nothing => ExtentUnresolved
    Just nd =>
      case (nd.op, nd.arg, nd.src) of
        (OpConst, ArgConst (CBits w s raw), _) =>
          let v = interpBits w s raw
          in if v >= 0 then ExtentConst (cast v) else ExtentUnresolved
        (OpParam, ArgParamSlot sl _, _) =>
          if nd.home == rootR then
            case nd.ty of
              TInt _ _ => ExtentParam sl
              _        => ExtentUnresolved
          else ExtentUnresolved
        (OpCast, ArgCast CastNumWiden, [src]) =>
          resolveGridExtent ig rootR lim src
        (OpCast, ArgCast CastZExt, [src]) =>
          case (nd.ty, findNodeM ig src) of
            (TInt _ _, Just sn) =>
              case sn.ty of
                TInt _ Unsigned => resolveGridExtent ig rootR lim src
                _               => ExtentUnresolved
            _ => ExtentUnresolved
        (OpCast, ArgCast CastSExt, [src]) =>
          case (nd.ty, findNodeM ig src) of
            (TInt _ _, Just sn) =>
              case sn.ty of
                TInt _ Signed => resolveGridExtent ig rootR lim src
                _             => ExtentUnresolved
            _ => ExtentUnresolved
        (OpCast, ArgCast CastBitcast, [src]) =>
          -- Same-width integer sign bitcast (`BitcastIntSign` in `UOp.Types`).
          case (nd.ty, findNodeM ig src) of
            (TInt w2 s2, Just sn) =>
              case sn.ty of
                TInt w1 s1 =>
                  if w1 /= w2 then ExtentUnresolved
                  else if s1 == s2 then resolveGridExtent ig rootR lim src
                  else if w2 == W64 then
                    case (sn.op, sn.arg) of
                      (OpConst, ArgConst (CBits cw _ raw)) =>
                        if cw == W64 then
                          let v = interpBits W64 s2 raw
                          in if v >= 0 then ExtentConst (cast v) else ExtentUnresolved
                        else ExtentUnresolved
                      _ => resolveGridExtent ig rootR lim src
                  else ExtentUnresolved
                _ => ExtentUnresolved
            _ => ExtentUnresolved
        _ => ExtentUnresolved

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

matchOnlineNormGraph : FnGraph -> IndexedGraph -> List GpuKernelParam -> Maybe OnlineNormMatch
matchOnlineNormGraph fg ig params =
  let pg = classifyParams params
      w  = findWorkReds fg ig
      hasWriteRange : RegionNode -> Bool
      hasWriteRange rn = any (\s => case findNodeM ig s of Just c => c.op == OpRange; Nothing => False) rn.stmts
  in case (pg.roBufs, pg.outBuf, w.workR, w.reds) of
       (inI :: restRo, Just outI, Just wr, [(r0, _), (r1, _)]) =>
         if not (reduceAllowsReassoc r0 && reduceAllowsReassoc r1 && hasWriteRange wr) then Nothing
         else case (r0.arg, r1.arg, r0.src) of
           (ArgReduce ac0 _, ArgReduce ac1 r1B, colsNd :: _) =>
             if ac0 == AcMax && ac1 == AcAdd && hasAluInRgn ig fg.nodes r1B AluExp then
               Just (MkOnlineNormMatch NormSoftmax (isJust w.rowsNd) inI outI Nothing Nothing Nothing w.rowsNd colsNd 0x3EE4F8B588E368F1)
             else if ac0 == AcAdd && ac1 == AcAdd && hasAluInRgn ig fg.nodes wr.rgnId AluSqrt then
               let (gIdx, bIdx) = case restRo of (g :: b :: _) => (Just g, Just b); _ => (Nothing, Nothing)
                   eIdx = head' pg.fScalars
                   eLit = findEpsLit wr.rgnId fg.nodes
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

||| Match 1-pass Online Softmax (`max` + `sum(exp)`) or Welford LayerNorm (`sum` + `sum` + `sqrt`).
||| Requires `reduceAllowsReassoc` on both reductions so strict FP reductions stay serial.
public export
matchOnlineNormKernel : GpuKernelSpec -> IndexedGraph -> Maybe OnlineNormMatch
matchOnlineNormKernel spec ig = matchOnlineNormGraph spec.body ig spec.params

public export
record OnlineVocabMatch where
  constructor MkOnlineVocabMatch
  workR    : RegionNode
  rowParam : UOpId
  rowsNode : UOpId
  colsNode : UOpId
  inIdx    : Nat
  rMaxNd   : UOpNode
  rSumNd   : UOpNode
  rWNd     : UOpNode
  postS    : List UOpId

||| Single-source structural backward-SSA matcher for 1-pass Form-B Online
||| Vocabulary Reduction (shared by launch planning and `UOp.Emit.Metal.Reduce`):
||| `OpRange AxisGlobal (rows)` -> `[rMax: AcMax(x, -inf), rSum: AcAdd(exp(x - rMax), +0),`
||| `rW: AcAdd(exp(x - rMax) * (rMax - x), +0), postS...]` with verified root slots,
||| exact identities, row stores, and explicit `reduceAllowsReassoc` on all three reductions.
public export
matchOnlineVocabGraph : FnGraph -> IndexedGraph -> List GpuKernelParam -> Maybe OnlineVocabMatch
matchOnlineVocabGraph fg ig params = do
  rootR <- findRgnM ig fg.root
  guard (fg.retTy == TUnit && rootR.kind == RgnFnBody)
  matchUnitReturn rootR
  [rngId] <- pure rootR.stmts | _ => Nothing
  rngNd <- findNodeM ig rngId
  (InstRange AxisGlobal workId, [rowsNd]) <- pure (rngNd.instr, rngNd.src) | _ => Nothing
  matchExtent rootR rowsNd
  workR <- findRgnM ig workId
  guard (workR.kind == RgnRangeBody && workR.parent == Just fg.root)
  matchUnitReturn workR
  rowP <- loopIndex workR
  (s0 :: s1 :: s2 :: postS) <- pure workR.stmts | _ => Nothing
  guard (not (isNil postS))
  _ <- traverse (matchRowStore rootR rowP) postS
  (rMax, b0, cols0) <- matchVocabReduce workId AcMax f64NegInfBits s0
  (rSum, b1, cols1) <- matchVocabReduce workId AcAdd f64PosZeroBits s1
  (rW, b2, cols2) <- matchVocabReduce workId AcAdd f64PosZeroBits s2
  guard (cols0 == cols1 && cols0 == cols2)
  matchExtent rootR cols0
  in0 <- retValOf b0 >>= matchRowLoad rootR rowP cols0 b0
  in1 <- retValOf b1 >>= matchExpSub rMax.nodeId >>= matchRowLoad rootR rowP cols0 b1
  guard (in0 == in1)
  v2 <- retValOf b2
  mulNd <- findNodeM ig v2
  guard (mulNd.ty == TF32 && mulNd.arg == ArgAlu AluFMul)
  [ma, mb] <- pure mulNd.src | _ => Nothing
  (x2a, x2b) <- case (matchExpSub rMax.nodeId ma, matchSub mb) of
                  (Just xa, Just (m, xb)) => if m == rMax.nodeId then Just (xa, xb) else Nothing
                  _ => case (matchExpSub rMax.nodeId mb, matchSub ma) of
                         (Just xa, Just (m, xb)) => if m == rMax.nodeId then Just (xa, xb) else Nothing
                         _ => Nothing
  guard (x2a == x2b)
  in2 <- matchRowLoad rootR rowP cols0 b2 x2a
  guard (in0 == in2)
  pIn <- listNth in0 params
  guard ((pIn.ty == TLArray 1 TF32 || pIn.ty == TArray 1 TF32) && pIn.access == ParamReadOnly)
  pure (MkOnlineVocabMatch workR rowP rowsNd cols0 in0 rMax rSum rW postS)
  where
    -- The fused loop uses the original root bindings, with no view or stride.
    rootSlot : RegionNode -> OwnershipMode -> UOpId -> Maybe Nat
    rootSlot root mode u = do
      n <- findNodeM ig u
      (InstParam slot m, []) <- pure (n.instr, n.src) | _ => Nothing
      guard (n.home == root.rgnId && m == mode && listNth slot root.params == Just u)
      pure slot

    matchExtent : RegionNode -> UOpId -> Maybe ()
    matchExtent root u = do
      n <- findNodeM ig u
      guard (n.ty == TInt W64 Signed)
      case constInt64M ig u of
        Just c  => guard (c >= 0)
        Nothing => map (const ()) (rootSlot root Borrow u)

    loopIndex : RegionNode -> Maybe UOpId
    loopIndex body = do
      [u] <- pure body.params | _ => Nothing
      n <- findNodeM ig u
      InstParam 0 Borrow <- pure n.instr | _ => Nothing
      guard (n.ty == TInt W64 Signed && n.home == body.rgnId)
      pure u

    matchRowLoad : RegionNode -> UOpId -> UOpId -> RegionNode -> UOpId -> Maybe Nat
    matchRowLoad root rowP colsNd body ldId = do
      colP <- loopIndex body
      guard (body.stmts == [ldId])
      ld <- findNodeM ig ldId
      guard (ld.home == body.rgnId && ld.ty == TF32)
      (InstLoad LoadBorrow, [buf, ix]) <- pure (ld.instr, ld.src) | _ => Nothing
      addN <- findNodeM ig ix
      (InstAlu AluAdd, [a, b]) <- pure (addN.instr, addN.src) | _ => Nothing
      mulId <- if a == colP then Just b else if b == colP then Just a else Nothing
      mulN <- findNodeM ig mulId
      (InstAlu AluMul, [x, y]) <- pure (mulN.instr, mulN.src) | _ => Nothing
      guard (addN.ty == TInt W64 Signed && mulN.ty == addN.ty)
      guard ((x == rowP && y == colsNd) || (y == rowP && x == colsNd))
      rootSlot root Borrow buf

    matchSub : UOpId -> Maybe (UOpId, UOpId)
    matchSub u = do
      nd <- findNodeM ig u
      guard (nd.ty == TF32 && nd.arg == ArgAlu AluFSub)
      [a, b] <- pure nd.src | _ => Nothing
      pure (a, b)

    matchExpSub : UOpId -> UOpId -> Maybe UOpId
    matchExpSub rMaxId u = do
      nd <- findNodeM ig u
      guard (nd.ty == TF32 && nd.arg == ArgAlu AluExp)
      [arg] <- pure nd.src | _ => Nothing
      (x, m) <- matchSub arg
      guard (m == rMaxId)
      pure x

    -- Each reduction independently licenses reassociation (`nfReduceReassoc`,
    -- never `nfFpContract` alone) and starts at the identity hardwired into the loop.
    matchVocabReduce : RegionId -> AcOp -> Bits64 -> UOpId -> Maybe (UOpNode, RegionNode, UOpId)
    matchVocabReduce work op bits u = do
      n <- findNodeM ig u
      (InstReduce ac rid, [cols, seed]) <- pure (n.instr, n.src) | _ => Nothing
      guard (n.home == work && n.ty == TF32 && ac == op && reduceAllowsReassoc n)
      s <- findNodeM ig seed
      (InstCast CastNumNarrow, [v]) <- pure (s.instr, s.src) | _ => Nothing
      c <- findNodeM ig v
      guard (s.ty == TF32 && c.ty == TF64 && c.arg == ArgConst (CF64 bits) && isNil c.src)
      body <- findRgnM ig rid
      guard (body.kind == RgnReduceBody && body.parent == Just work)
      pure (n, body, cols)

    matchRowStore : RegionNode -> UOpId -> UOpId -> Maybe ()
    matchRowStore root rowP u = do
      n <- findNodeM ig u
      (InstStore StoreRaw, [buf, ix, val]) <- pure (n.instr, n.src) | _ => Nothing
      slot <- rootSlot root Unique buf
      out <- listNth slot params
      v <- findNodeM ig val
      guard (ix == rowP && v.ty == TF32 && out.ty == TLArray 1 TF32 && out.access == ParamReadWrite)

    retValOf : RegionNode -> Maybe UOpId
    retValOf rn = do
      t <- findNodeM ig rn.term
      guard (t.home == rn.rgnId && t.op == OpReturn)
      [v] <- pure t.src | _ => Nothing
      pure v

    matchUnitReturn : RegionNode -> Maybe ()
    matchUnitReturn rn = do
      n <- retValOf rn >>= findNodeM ig
      guard (n.ty == TUnit && n.arg == ArgConst CUnit && isNil n.src)

public export
matchOnlineVocabKernel : GpuKernelSpec -> IndexedGraph -> Maybe OnlineVocabMatch
matchOnlineVocabKernel spec ig = matchOnlineVocabGraph spec.body ig spec.params

matchWarpReduceGraph : FnGraph -> IndexedGraph -> Maybe WarpReduceMatch
matchWarpReduceGraph fg ig =
  let w = findWorkReds fg ig
  in case (w.workR, w.reds) of
       (Just wr, [(redNd, redPos)]) =>
         let hasInnerRng = isJust w.rowsNd &&
                           any (\s => case findNodeM ig s of Just c => c.op == OpRange; Nothing => False) wr.stmts
         in if hasInnerRng || not (reduceAllowsReassoc redNd) then Nothing
            else case redNd.arg of
              ArgReduce _ bId =>
                case findRgnM ig bId of
                  Just br => if isNil br.params then Nothing
                             else Just (MkWarpReduceMatch wr br redNd redPos w.rowP w.rowsNd)
                  Nothing => Nothing
              _ => Nothing
       _ => Nothing

||| Match a single-reduction warp/SIMDgroup reduction kernel (1D global or 2D row-wise).
||| Requires `reduceAllowsReassoc` on the participating reduction node.
public export
matchWarpReduceKernel : GpuKernelSpec -> IndexedGraph -> Maybe WarpReduceMatch
matchWarpReduceKernel spec ig = matchWarpReduceGraph spec.body ig

-- A cooperative launch changes the mapping from threads to outputs. Only
-- select it when the emitter implements the whole operation and the graph
-- licenses reordering. A store alone says nothing about disjointness.
public export
scheduledContraction : HwTarget -> FnGraph -> IndexedGraph -> Maybe CheckedContraction
scheduledContraction target fg ig = do
  Right vc <- pure (parseContractionGraph fg) | Left _ => Nothing
  let d = vc.desc
  (_, Unique) <- nthList d.outBufSlot fg.params | _ => Nothing
  guard (d.fpMode == FpAllowFmaReassoc)
  guard (isNothing d.rowOffSlot && d.kElemsPerIter == 1)
  m   <- constInt64M ig vc.mExtent
  n   <- constInt64M ig vc.nExtent
  k   <- constInt64M ig vc.kExtent
  ldA <- constInt64M ig vc.lhsStride
  ldB <- constInt64M ig vc.rhsStride
  ldC <- constInt64M ig vc.outStride
  guard (m > 0 && n > 0 && k > 0 && ldA >= k && ldC >= n)
  let rhsTrans = reprIsTransposed d.rhs.repr
  kind <- case vc.form of
    FormDenseSingle => do
      guard (ldB >= (if rhsTrans then k else n))
      pure CkDenseSingle
    FormGateUpGeGlu upNode _ => do
      upOff <- constInt64M ig upNode
      guard (upOff >= n)
      if rhsTrans then guard (ldB >= k) else guard (ldB >= upOff + n)
      pure (CkGateUpGeGlu (cast upOff))
  let hw = hwProfileForTarget target
  Right vs <- pure (selectVerifiedContractionSchedule hw d) | Left _ => Nothing
  let sc = vs.sched
  guard (sc.sharedBytes <= target.sharedMemBytes)
  case (target.backend, sc.tileKind) of
    (BackendMetal, TileSimdgroupMma) => do
      let inEl = reprElemTy d.lhs.repr
      guard (d.accTy == TF32 || d.accTy == TF16)
      guard (d.outTy == TF32 || d.outTy == TF16 || d.outTy == TBF16)
      guard (d.lhs.addr == AddrDirect && d.rhs.addr == AddrDirect)
      guard (not (isPackedRepr d.lhs.repr) && not (isPackedRepr d.rhs.repr))
      guard (not (reprIsTransposed d.lhs.repr))
      guard (inEl == reprElemTy d.rhs.repr && (inEl == TF32 || inEl == TF16 || inEl == TBF16))
      guard (case kind of
               CkDenseSingle   => d.epilogue == CEpiNone
               CkGateUpGeGlu _ => d.epilogue == CEpiGeGluHalf)
    (BackendPTX, TileAmpereMma) => do
      -- The Ampere emitter uses 16-byte loads, tight strides, and FP32 output.
      guard (kind == CkDenseSingle && d.epilogue == CEpiNone)
      guard (d.accTy == TF32 && d.outTy == TF32)
      guard (d.lhs.addr == AddrDirect && d.rhs.addr == AddrDirect)
      guard (d.lhs.repr == ReprDense TF16 False || d.lhs.repr == ReprDense TBF16 False)
      guard (d.rhs.repr == d.lhs.repr)
      guard (ldA == k && ldB == n && ldC == n)
      guard (mod k 8 == 0 && mod n 8 == 0)
    _ => Nothing
  pure (MkCheckedContraction hw d vs (cast m) (cast n) (cast k) (cast ldA) (cast ldB) (cast ldC) kind)

-- Loop and unroll axes run inside a thread. Counting them as grid axes
-- makes multiple threads execute the same stores.
isLaunchAxis : UOpNode -> Bool
isLaunchAxis n = case n.instr of
  InstRange AxisGlobal _ => True
  InstRange AxisLocal _ => True
  _ => False

staticGridDim : GridAxisRule -> Nat
staticGridDim (AxisConst n)      = n
staticGridDim (AxisParamDiv _ _) = 0
staticGridDim AxisUnresolved     = 0

launchSharedBytes : Nat -> Maybe Ty -> LaunchMapping -> Nat
launchSharedBytes _      _   (MapTiledMma plan)     = plan.sched.sharedBytes
launchSharedBytes localB _   (MapGroupPerRow _ _)   = max localB 384
launchSharedBytes localB _   (MapSingleGroup _)     = max localB 384
launchSharedBytes localB _   (MapWarpPerRow _ _ _)  = localB
launchSharedBytes localB mTy (MapGlobalReduce _ _)  =
  max localB (maybe 4096 (\t => 32 * tyElemBytes t) mTy)
launchSharedBytes localB _   (MapElement1D _ _)     = localB
launchSharedBytes localB _   (MapElement2D _ _ _ _) = localB
launchSharedBytes localB _   MapScalar              = localB

matchCoopLaunch : FnGraph -> IndexedGraph -> List GpuKernelParam -> Nat -> Nat ->
                  Maybe (LaunchMapping, Maybe Ty)
matchCoopLaunch fg ig params coopBx wpg =
  let nLim = S (length fg.nodes)
  in case matchOnlineNormGraph fg ig params of
       Just nm =>
         case (nm.hasRows, nm.rowsNode) of
           (True, Just rNd) =>
             Just (MapGroupPerRow (resolveGridExtent ig fg.root nLim rNd) coopBx, Nothing)
           _ =>
             Just (MapSingleGroup coopBx, Nothing)
       Nothing =>
         case matchOnlineVocabGraph fg ig params of
           Just vm =>
             Just (MapGroupPerRow (resolveGridExtent ig fg.root nLim vm.rowsNode) coopBx, Nothing)
           Nothing =>
             case matchWarpReduceGraph fg ig of
               Just wm =>
                 case (wm.rowParam, wm.rowsNode) of
                   (Just _, Just rNd) =>
                     Just (MapWarpPerRow (resolveGridExtent ig fg.root nLim rNd) coopBx wpg, Just wm.redNd.ty)
                   _ =>
                     let ext = maybe ExtentUnresolved (resolveGridExtent ig fg.root nLim) (head' wm.redNd.src)
                     in Just (MapGlobalReduce ext coopBx, Just wm.redNd.ty)
               Nothing => Nothing

public export
extractGpuKernelFromFn : HwTarget -> FnGraph -> Maybe GpuKernelSpec
extractGpuKernelFromFn target fg =
  if not (isGpuFnAdmissible fg) then Nothing
  else
    let igTmp  = MkIndexedGraph
                   (foldl (\m, n => SM.insert n.nodeId n m) SM.empty fg.nodes)
                   (foldl (\m, r => SM.insert r.rgnId r m) SM.empty fg.regions)
                   SS.empty False False
        rLim   = S (length fg.regions)
        nLim   = S (length fg.nodes)
        hasK   = any (\n => (n.flags .&. nfGpuKernel) /= 0 || n.op == OpRange || n.op == OpReduce) fg.nodes
    in if not hasK then Nothing
       else
         let mContr  = scheduledContraction target fg igTmp
             written = foldl (\s, n => case (n.op, n.src) of
                                         (OpStore, b :: _) =>
                                           case paramSlotOfM igTmp fg.root nLim b of
                                             Just sl => SS.insert sl s
                                             Nothing => s
                                         _ => s) SS.empty fg.nodes
             ps      = mkParams 0 written fg.params
             redOp   = case filter (\n => n.op == OpReduce) fg.nodes of
                         (r :: _) => case r.arg of ArgReduce ac _ => ac; _ => AcAdd
                         []       => AcAdd
         in case mContr of
              Just plan =>
                let launch       = MapTiledMma plan
                    (rx, ry, rz) = launchGridRules launch
                    (bx, by, bz) = launchBlockDims launch
                    shMem        = launchSharedBytes 0 Nothing launch
                in Just (MkGpuKernelSpec
                     (sanitizeKernelName fg.fnName) fg.fnName
                     (staticGridDim rx) (staticGridDim ry) (staticGridDim rz)
                     bx by bz shMem
                     (target.hasAsyncCopy && plan.sched.pipelineStages >= 2) False redOp
                     target.mmaM target.mmaN target.mmaK ps fg mContr launch)
              Nothing =>
                let axes     = sortBy (comparing (rangeDepthM igTmp rLim . (.home))) (filter isLaunchAxis fg.nodes)
                    maxD     = length axes
                    hasLoc   = any (\n => (n.flags .&. nfAsyncCopy) /= 0
                                       || n.op == OpAsyncCopy
                                       || (n.op == OpAlloc && (n.arg == ArgAlloc AllocLocal || n.arg == ArgAlloc AllocShared))) fg.nodes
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
                                           in acc + cnt * tyElemBytes (arrayElemTy n.ty)
                                         _ => acc) 0 fg.nodes
                    warp     = max 32 target.warpWidth
                    coopBx   = warp * 8
                    wpg      = max 1 (natDiv coopBx warp)
                    mCoop    = if maxD < 2 then matchCoopLaunch fg igTmp ps coopBx wpg else Nothing
                    (launch, usesWarp, mRedTy) : (LaunchMapping, Bool, Maybe Ty) =
                      case mCoop of
                        Just (lm, mTy) => (lm, True, mTy)
                        Nothing =>
                          case axes of
                            []           => (MapScalar, False, Nothing)
                            [a0]         => (MapElement1D (axisGridExtent igTmp fg.root nLim a0) coopBx, False, Nothing)
                            (a0 :: a1 :: _) =>
                              (MapElement2D (axisGridExtent igTmp fg.root nLim a0)
                                            (axisGridExtent igTmp fg.root nLim a1) 16 16, False, Nothing)
                    (rx, ry, rz) = launchGridRules launch
                    (bx, by, bz) = launchBlockDims launch
                    shMem        = launchSharedBytes localB mRedTy launch
                in Just (MkGpuKernelSpec
                     (sanitizeKernelName fg.fnName) fg.fnName
                     (staticGridDim rx) (staticGridDim ry) (staticGridDim rz)
                     bx by bz shMem
                     (target.hasAsyncCopy && hasLoc)
                     usesWarp redOp 0 0 0 ps fg Nothing launch)
  where
    axisGridExtent : IndexedGraph -> RegionId -> Nat -> UOpNode -> GridExtent
    axisGridExtent ig rootR lim n =
      maybe ExtentUnresolved (resolveGridExtent ig rootR lim) (head' n.src)

    mkParams : Nat -> SS.SortedSet Nat -> List (Ty, OwnershipMode) -> List GpuKernelParam
    mkParams _ _ [] = []
    mkParams i wr ((t, _) :: rest) =
      let acc = if isArrayTy t && SS.contains i wr then ParamReadWrite else ParamReadOnly
      in MkGpuKernelParam ("p" ++ show i) t acc :: mkParams (S i) wr rest

public export
extractGpuKernels : UIRModule -> HwTarget -> List GpuKernelSpec
extractGpuKernels mod target = mapMaybe (extractGpuKernelFromFn target) mod.fns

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
||| Re-exported from `UOp.Schedule.Spec` (single source of truth).
public export
f64BitsToF32Bits : Bits64 -> Bits32
f64BitsToF32Bits = UOp.Schedule.Spec.f64BitsToF32Bits

||| Exact IEEE-754 binary64 -> PTX `.f32` hex literal (`0fXXXXXXXX`).
public export
hexF32FromF64Bits : Bits64 -> String
hexF32FromF64Bits b = "0f" ++ hexPad 8 (cast {to = Integer} (UOp.Schedule.Spec.f64BitsToF32Bits b))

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
