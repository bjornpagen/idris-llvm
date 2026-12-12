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
import UOp.Schedule.CostModel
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

-- 1c. Reduction Arithmetic Permission Predicates (Single Source: `UOp.Schedule.Spec`)
--     Each permission bit is orthogonal: `nfFpContractFlag` (FMA contraction),
--     `nfReduceReassocFlag` (parallel reduction reordering), and
--     `nfApproxMathFlag` (online rescaling / approximate transcendentals).

public export
nfReduceReassoc : Bits16
nfReduceReassoc = UOp.Schedule.Spec.nfReduceReassocFlag

||| True iff `nd` is an `OpReduce` whose reduction order may be reassociated
||| across cooperative lanes/threadgroups. Integer/bitwise reductions are
||| associative by algebra; floating-point reductions require explicit
||| `nfReduceReassoc` (never implied by `nfFpContract`).
public export
reduceAllowsReassoc : UOpNode -> Bool
reduceAllowsReassoc nd =
  nd.op == OpReduce && (not (isFloatTy nd.ty) || (nd.flags .&. nfReduceReassoc) /= 0)

||| True iff `nd` is an `OpReduce` explicitly authorizing approximate
||| transcendentals and online rescaling (`nfApproxMathFlag`).
public export
reduceAllowsApprox : UOpNode -> Bool
reduceAllowsApprox nd =
  nd.op == OpReduce && (nd.flags .&. UOp.Schedule.Spec.nfApproxMathFlag) /= 0

||| True iff `nd` is an `OpReduce` explicitly authorizing FMA contraction
||| (`nfFpContractFlag`).
public export
reduceAllowsFma : UOpNode -> Bool
reduceAllowsFma nd =
  nd.op == OpReduce && (nd.flags .&. UOp.Schedule.Spec.nfFpContractFlag) /= 0

reduceAllowsOnline : UOpNode -> Bool
reduceAllowsOnline nd = reduceAllowsReassoc nd && reduceAllowsApprox nd

||| True iff `backend` provides complete cross-lane warp/SIMDgroup reduction
||| combiners for `ty` (all lanes combined with zero lane-0 partial truncation).
||| - `BackendMetal`: matches `UOp.Emit.Metal.Types.mslTyInfo.supportsSimdIntrinsic`
|||   for hardware-supported arithmetic scalar types (`TF32`, `TF16`, `TInt W32/W16/W8`);
|||   strictly `False` for `TF64` (Apple Silicon Metal has no hardware FP64 and demotes
|||   `TF64` to 32-bit `float` while `tyElemBytes TF64 = 8`), `TBool`, `TVec`, `TBF16`,
|||   `TInt W64`, and packed/FP8 bytes.
||| - `BackendPTX`: matches `UOp.Emit.PTX.Reduce.WarpRedTy` (`TF32`, `TF16`,
|||   `TBF16`, `TF64`, `TInt W64`, `TInt W32`).
||| - Other backends (`BackendLLVM`, etc.): `False`.
public export
tySupportsWarpSimdCombine : BackendKind -> Ty -> Bool
tySupportsWarpSimdCombine BackendMetal TF32         = True
tySupportsWarpSimdCombine BackendMetal TF16         = True
tySupportsWarpSimdCombine BackendMetal TF64         = False
tySupportsWarpSimdCombine BackendMetal (TInt W32 _) = True
tySupportsWarpSimdCombine BackendMetal (TInt W16 _) = True
tySupportsWarpSimdCombine BackendMetal (TInt W8  _) = True
tySupportsWarpSimdCombine BackendMetal _            = False
tySupportsWarpSimdCombine BackendPTX   TF32         = True
tySupportsWarpSimdCombine BackendPTX   TF16         = True
tySupportsWarpSimdCombine BackendPTX   TBF16        = True
tySupportsWarpSimdCombine BackendPTX   TF64         = True
tySupportsWarpSimdCombine BackendPTX   (TInt W64 _) = True
tySupportsWarpSimdCombine BackendPTX   (TInt W32 _) = True
tySupportsWarpSimdCombine BackendPTX   _            = False
tySupportsWarpSimdCombine _            _            = False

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

||| Closed resolved RHS storage layout carried by `CheckedContraction`.
||| - `CheckedRhsStrided transposed stride`: row-major `B[K, stride]` (`False`)
|||   or transposed `B[N, stride]` (`True`).
||| - `CheckedRhsBlockedN blockN`: N-blocked contiguous layout `B[ceil(N/blockN), K, blockN]`.
public export
data CheckedRhsStorage
  = CheckedRhsStrided Bool Nat
  | CheckedRhsBlockedN Nat

public export
Eq CheckedRhsStorage where
  CheckedRhsStrided t1 s1 == CheckedRhsStrided t2 s2 = t1 == t2 && s1 == s2
  CheckedRhsBlockedN b1   == CheckedRhsBlockedN b2   = b1 == b2
  _                       == _                       = False

public export
Show CheckedRhsStorage where
  show (CheckedRhsStrided False s) = "strided(ld=" ++ show s ++ ")"
  show (CheckedRhsStrided True  s) = "transposed(ld=" ++ show s ++ ")"
  show (CheckedRhsBlockedN bn)     = "blocked_n(" ++ show bn ++ ")"

||| Closed execution kind for a scheduled GPU contraction.
public export
data CheckedContractionKind : Type where
  CkDenseSingle       : CheckedContractionKind
  ||| Column offset (normal B) or row offset (transposed B) for the `up` half.
  CkGateUpGeGlu       : (rhsUpOff : Nat) -> CheckedContractionKind
  ||| Fused Stage-1 online vocabulary contraction over `numChunks` N-chunks writing
  ||| per-chunk partial `(max, sum, w, argmax)` outputs (`outBufSlot` holds `partMax`),
  ||| carrying `chunkAllowFma` from the chunk reductions' `nfFpContract` permission.
  CkOnlineVocabStage1 : (numChunks : Nat) -> (invTempSlot : Nat) -> (softcapSlot : Nat) ->
                        (maskSlot : Maybe Nat) -> (partSumSlot : Nat) -> (partWSlot : Nat) ->
                        (partArgmaxSlot : Nat) -> (chunkAllowFma : Bool) -> CheckedContractionKind

public export
Eq CheckedContractionKind where
  CkDenseSingle   == CkDenseSingle   = True
  CkGateUpGeGlu a == CkGateUpGeGlu b = a == b
  CkOnlineVocabStage1 nc1 it1 sc1 m1 ps1 pw1 pa1 f1 == CkOnlineVocabStage1 nc2 it2 sc2 m2 ps2 pw2 pa2 f2 =
    nc1 == nc2 && it1 == it2 && sc1 == sc2 && m1 == m2 && ps1 == ps2 && pw1 == pw2 && pa1 == pa2 && f1 == f2
  _               == _               = False

public export
Show CheckedContractionKind where
  show CkDenseSingle         = "dense_single"
  show (CkGateUpGeGlu upOff) = "gate_up_geglu(off=" ++ show upOff ++ ")"
  show (CkOnlineVocabStage1 nc it sc m ps pw pa fma) =
    "online_vocab_stage1(chunks=" ++ show nc
    ++ ",invTemp=p" ++ show it
    ++ ",softcap=p" ++ show sc
    ++ maybe "" (\ms => ",mask=p" ++ show ms) m
    ++ ",partSum=p" ++ show ps
    ++ ",partW=p" ++ show pw
    ++ ",partArgmax=p" ++ show pa
    ++ ",chunkAllowFma=" ++ show fma ++ ")"

||| Boundary-checked GPU contraction carrying the verified `ContractionDesc`,
||| the legality-proved `ValidContractionSchedule hw desc` (erased `0` proofs,
||| zero runtime overhead), statically resolved positive dimensions & strides,
||| closed epilogue kind, resolved RHS storage, and explicit input rounding mode.
public export
record CheckedContraction where
  constructor MkCheckedContraction
  0 hw          : HwProfile
  desc          : ContractionDesc
  valid         : ValidContractionSchedule hw desc
  rows          : Nat
  cols          : Nat
  inner         : Nat
  lhsStride     : Nat
  rhsStride     : Nat
  outStride     : Nat
  kind          : CheckedContractionKind
  rhsStorage    : CheckedRhsStorage
  inputRounding : MmaInputRounding

||| Authoritative checked schedule (convenience projection over `valid.sched`).
public export
(.sched) : CheckedContraction -> ContractionSchedule
(.sched) c = c.valid.sched

||| True iff RHS is stored transposed `[N, K]` (derived once from `rhsStorage`).
public export
(.rhsTrans) : CheckedContraction -> Bool
(.rhsTrans) c =
  case c.rhsStorage of
    CheckedRhsStrided tr _ => tr
    CheckedRhsBlockedN _   => False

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
        && a.rhsStorage == b.rhsStorage
        && a.inputRounding == b.inputRounding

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
  let gx = case plan.kind of
             CkOnlineVocabStage1 numChunks _ _ _ _ _ _ _ => numChunks
             _                                           => natCeilDiv plan.cols plan.sched.tileN
  in (AxisConst gx, AxisConst (natCeilDiv plan.rows plan.sched.tileM), AxisConst 1)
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
  allowFma : Bool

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

f32PosZeroBits : Bits32
f32PosZeroBits = 0x00000000

f32OneBits : Bits32
f32OneBits = 0x3F800000

f32NegInfBits : Bits32
f32NegInfBits = 0xFF800000

int32MaxVal : Integer
int32MaxVal = 2147483647

allDistinctNat : List Nat -> Bool
allDistinctNat []        = True
allDistinctNat (x :: xs) = not (elem x xs) && allDistinctNat xs

isPureScalarOp : Op -> Bool
isPureScalarOp op =
  opRole op == RolePure
  && op /= OpArrayIndex && op /= OpArrayView
  && op /= OpField && op /= OpTag

tryComm : (UOpId -> UOpId -> Maybe a) -> UOpId -> UOpId -> Maybe a
tryComm f a b = f a b <|> f b a

f32BinM : IndexedGraph -> AluOp -> UOpId -> Maybe (UOpId, UOpId)
f32BinM ig op u = do
  nd <- findNodeM ig u
  guard (nd.ty == TF32 && nd.instr == InstAlu op)
  [a, b] <- pure nd.src | _ => Nothing
  pure (a, b)

||| Lossless IEEE-754 binary32 -> binary64 bit widening (preserves sign, Inf/NaN, subnormals).
f32BitsToF64Bits : Bits32 -> Bits64
f32BitsToF64Bits b =
  let sign64 : Bits64 = shiftL (cast (shiftR b 31)) 63
      exp8   : Nat    = cast (shiftR b 23 .&. 0xFF)
      frac23 : Bits32 = b .&. 0x7FFFFF
  in if exp8 == 255 then
       let frac64 = shiftL (cast {to = Bits64} frac23) 29
       in sign64 .|. doubleExpMask .|. frac64
     else if exp8 == 0 then
       if frac23 == 0 then sign64
       else
         let (normF, exp64) = normSub 23 frac23 897
             frac64 = shiftL (cast {to = Bits64} (normF .&. 0x7FFFFF)) 29
         in sign64 .|. shiftL exp64 52 .|. frac64
     else
       let exp64  : Bits64 = cast exp8 + 896
           frac64 : Bits64 = shiftL (cast {to = Bits64} frac23) 29
       in sign64 .|. shiftL exp64 52 .|. frac64
  where
    normSub : Nat -> Bits32 -> Bits64 -> (Bits32, Bits64)
    normSub Z     f e = (f, e)
    normSub (S k) f e =
      if (f .&. 0x800000) /= 0 then (f, e)
      else normSub k (shiftL f 1) (e - 1)

||| Exact positive integer represented by an IEEE-754 binary32 bit pattern, if integral.
f32BitsToExactPosInt : Bits32 -> Maybe Integer
f32BitsToExactPosInt b =
  let sign = shiftR b 31
      exp8 : Integer = cast (shiftR b 23 .&. 0xFF)
      mant : Integer = cast (b .&. 0x7FFFFF)
  in if sign /= 0 || exp8 < 127 || exp8 >= 190 then Nothing
     else
       let uexp : Integer = exp8 - 127
           sig  : Integer = 0x800000 + mant
       in if uexp >= 23 then Just (sig * pow2 (cast (uexp - 23)))
          else
            let dv : Integer = pow2 (cast (23 - uexp))
            in if sig `mod` dv == 0 then Just (sig `div` dv) else Nothing
  where
    pow2 : Nat -> Integer
    pow2 Z     = 1
    pow2 (S k) = 2 * pow2 k

constF32BitsM : IndexedGraph -> UOpId -> Maybe Bits32
constF32BitsM ig u = do
  nd <- findNodeM ig u
  guard (nd.ty == TF32)
  case (nd.instr, nd.src) of
    (InstConst (CF64 b), []) =>
      pure (UOp.Schedule.Spec.f64BitsToF32Bits b)
    (InstCast CastNumNarrow, [v]) => do
      c <- findNodeM ig v
      guard (c.ty == TF64 && isNil c.src)
      InstConst (CF64 b) <- pure c.instr | _ => Nothing
      pure (UOp.Schedule.Spec.f64BitsToF32Bits b)
    (InstCast CastBitcast, [v]) => do
      c <- findNodeM ig v
      guard (isNil c.src)
      InstConst (CBits W32 _ raw) <- pure c.instr | _ => Nothing
      pure (cast {to = Bits32} (maskBits W32 raw))
    _ => Nothing

isF32RecipOfM : IndexedGraph -> UOpId -> UOpId -> Bool
isF32RecipOfM ig target u = fromMaybe False $ do
  nd <- findNodeM ig u
  guard (nd.ty == TF32)
  case (nd.instr, nd.src) of
    (InstAlu AluRecip, [x])    => pure (x == target)
    (InstAlu AluFDiv,  [o, x]) => pure (constF32BitsM ig o == Just f32OneBits && x == target)
    _                          => pure False

constI32M : IndexedGraph -> UOpId -> Maybe Integer
constI32M ig u = do
  nd <- findNodeM ig u
  guard (nd.ty == TInt W32 Signed && isNil nd.src)
  InstConst (CBits W32 Signed raw) <- pure nd.instr | _ => Nothing
  pure (interpBits W32 Signed raw)

sameExtentM : IndexedGraph -> UOpId -> UOpId -> Bool
sameExtentM ig a b =
  a == b || case (constInt64M ig a, constInt64M ig b) of
              (Just va, Just vb) => va == vb
              _                  => False

rootSlotM : IndexedGraph -> RegionNode -> OwnershipMode -> UOpId -> Maybe Nat
rootSlotM ig root mode u = do
  n <- findNodeM ig u
  (InstParam slot m, []) <- pure (n.instr, n.src) | _ => Nothing
  guard (n.home == root.rgnId && m == mode && listNth slot root.params == Just u)
  pure slot

matchExtentM : IndexedGraph -> RegionNode -> UOpId -> Maybe ()
matchExtentM ig root u = do
  n <- findNodeM ig u
  guard (n.ty == TInt W64 Signed)
  case constInt64M ig u of
    Just c  => guard (c >= 0)
    Nothing => map (const ()) (rootSlotM ig root Borrow u)

loopIndexM : IndexedGraph -> RegionNode -> Maybe UOpId
loopIndexM ig body = do
  [u] <- pure body.params | _ => Nothing
  n <- findNodeM ig u
  InstParam 0 Borrow <- pure n.instr | _ => Nothing
  guard (n.ty == TInt W64 Signed && n.home == body.rgnId)
  pure u

retValOfM : IndexedGraph -> RegionNode -> Maybe UOpId
retValOfM ig rn = do
  t <- findNodeM ig rn.term
  guard (t.home == rn.rgnId && t.op == OpReturn)
  [v] <- pure t.src | _ => Nothing
  pure v

matchUnitReturnM : IndexedGraph -> RegionNode -> Maybe ()
matchUnitReturnM ig rn = do
  n <- retValOfM ig rn >>= findNodeM ig
  guard (n.ty == TUnit && n.arg == ArgConst CUnit && isNil n.src)

data NormAddr
  = NormAddr1D
  | NormAddr2D UOpId -- rowParam

matchNormAddrM : IndexedGraph -> NormAddr -> UOpId -> UOpId -> UOpId -> Bool
matchNormAddrM _  NormAddr1D          _      colP ix = ix == colP
matchNormAddrM ig (NormAddr2D rowP)   colsNd colP ix = fromMaybe False $ do
  addN <- findNodeM ig ix
  (InstAlu AluAdd, [a, b]) <- pure (addN.instr, addN.src) | _ => Nothing
  mulId <- if a == colP then Just b else if b == colP then Just a else Nothing
  mulN <- findNodeM ig mulId
  (InstAlu AluMul, [x, y]) <- pure (mulN.instr, mulN.src) | _ => Nothing
  guard (addN.ty == TInt W64 Signed && mulN.ty == addN.ty)
  pure ((x == rowP && sameExtentM ig y colsNd) || (y == rowP && sameExtentM ig x colsNd))

matchIndexedLoadM : IndexedGraph -> RegionNode -> UOpId -> UOpId -> RegionNode -> UOpId -> Ty -> UOpId -> Maybe Nat
matchIndexedLoadM ig root rowP colsNd body colP elemTy ldId = do
  ld <- findNodeM ig ldId
  guard (ld.home == body.rgnId && ld.ty == elemTy)
  (InstLoad LoadBorrow, [buf, ix]) <- pure (ld.instr, ld.src) | _ => Nothing
  guard (matchNormAddrM ig (NormAddr2D rowP) colsNd colP ix)
  rootSlotM ig root Borrow buf

data TracedEps
  = EpsParam Nat
  | EpsConst Bits64

data TracedAffine
  = AffineNone
  | AffineGammaBeta Nat Nat

regionEffectStmts : IndexedGraph -> RegionNode -> Maybe (List UOpNode)
regionEffectStmts ig rgn = go rgn.stmts []
  where
    go : List UOpId -> List UOpNode -> Maybe (List UOpNode)
    go [] acc = Just (reverse acc)
    go (sid :: rest) acc = do
      nd <- findNodeM ig sid
      guard (nd.home == rgn.rgnId)
      if isPureScalarOp nd.op
        then go rest acc
        else go rest (nd :: acc)

arrayParamSlots : List GpuKernelParam -> (List Nat, List Nat)
arrayParamSlots ps = go 0 ps [] []
  where
    go : Nat -> List GpuKernelParam -> List Nat -> List Nat -> (List Nat, List Nat)
    go _ [] ro rw = (reverse ro, reverse rw)
    go i (p :: rest) ro rw =
      if isArrayTy p.ty then
        case p.access of
          ParamReadOnly  => go (S i) rest (i :: ro) rw
          ParamReadWrite => go (S i) rest ro (i :: rw)
      else go (S i) rest ro rw

matchPosExtentM : IndexedGraph -> RegionNode -> UOpId -> Maybe ()
matchPosExtentM ig root u = do
  n <- findNodeM ig u
  guard (n.ty == TInt W64 Signed)
  case constInt64M ig u of
    Just c  => guard (c > 0)
    Nothing => map (const ()) (rootSlotM ig root Borrow u)

record NormWorkOutline where
  constructor MkNormWorkOutline
  workR    : RegionNode
  normAddr : NormAddr
  rowsNdM  : Maybe UOpId
  red0     : UOpNode
  red1     : UOpNode
  writeRng : UOpNode

record NormWriteResult where
  constructor MkNormWriteResult
  outIdx  : Nat
  outEl   : Ty
  tracedE : TracedEps
  tracedA : TracedAffine

record AffineNormParts where
  constructor MkAffineNormParts
  xNode : UOpId
  eps   : TracedEps
  gNode : UOpId
  bNode : UOpId

||| Full backward-SSA store-to-load structural verifier for 1-pass Online
||| Softmax (`AcMax(-inf)` + `AcAdd(+0, exp(x - max))` + single `exp(x - max)/sum`
||| writeback) and Welford LayerNorm (`AcAdd(+0, x)` + `AcAdd(+0, (x - mean)^2)` +
||| single `(x - mean) * invStd` writeback with traced `eps` and optional traced
||| `* gamma[c] + beta[c]`).
||| Requires BOTH `reduceAllowsReassoc` and `reduceAllowsApprox` on both reductions
||| and enforces full region/statement/buffer closure so masks, temperatures,
||| softcaps, extra stores, or mismatched buffers cleanly fall back to general codegen.
matchOnlineNormGraph : FnGraph -> IndexedGraph -> List GpuKernelParam -> Maybe OnlineNormMatch
matchOnlineNormGraph fg ig params = do
  rootR <- findRgnM ig fg.root
  guard (fg.retTy == TUnit && rootR.kind == RgnFnBody && isNothing rootR.parent)
  matchUnitReturnM ig rootR
  rootEff <- regionEffectStmts ig rootR
  outline <-
    case rootEff of
      [outerRng] => do
        (InstRange AxisGlobal workId, [rowsNd]) <- pure (outerRng.instr, outerRng.src) | _ => Nothing
        matchExtentM ig rootR rowsNd
        wR <- findRgnM ig workId
        guard (wR.kind == RgnRangeBody && wR.parent == Just fg.root)
        matchUnitReturnM ig wR
        rowP <- loopIndexM ig wR
        [a, b, c] <- regionEffectStmts ig wR | _ => Nothing
        pure (MkNormWorkOutline wR (NormAddr2D rowP) (Just rowsNd) a b c)
      [a, b, c] =>
        pure (MkNormWorkOutline rootR NormAddr1D Nothing a b c)
      _ => Nothing
  let workR    = outline.workR
      normAddr = outline.normAddr
      rowsNdM  = outline.rowsNdM
      r0       = outline.red0
      r1       = outline.red1
      wRng     = outline.writeRng
  (InstReduce ac0 b0Id, [cols0, seed0]) <- pure (r0.instr, r0.src) | _ => Nothing
  (InstReduce ac1 b1Id, [cols1, seed1]) <- pure (r1.instr, r1.src) | _ => Nothing
  (InstRange axW bwId,  [colsW])        <- pure (wRng.instr, wRng.src) | _ => Nothing
  guard (case normAddr of
           NormAddr2D _ => axW == AxisLoop || axW == AxisUnroll
           NormAddr1D   => axW == AxisLoop || axW == AxisUnroll || axW == AxisGlobal || axW == AxisLocal)
  guard (r0.ty == TF32 && r1.ty == TF32 && reduceAllowsOnline r0 && reduceAllowsOnline r1)
  guard (sameExtentM ig cols0 cols1 && sameExtentM ig cols0 colsW)
  matchPosExtentM ig rootR cols0
  b0 <- findRgnM ig b0Id
  b1 <- findRgnM ig b1Id
  bw <- findRgnM ig bwId
  guard (b0.kind == RgnReduceBody && b0.parent == Just workR.rgnId)
  guard (b1.kind == RgnReduceBody && b1.parent == Just workR.rgnId)
  guard (bw.kind == RgnRangeBody  && bw.parent == Just workR.rgnId)
  matchUnitReturnM ig bw
  c0 <- loopIndexM ig b0
  c1 <- loopIndexM ig b1
  cw <- loopIndexM ig bw
  -- Verify b0 and b1 contain strictly one effectful statement (their input load).
  [ld0Nd] <- regionEffectStmts ig b0 | _ => Nothing
  [ld1Nd] <- regionEffectStmts ig b1 | _ => Nothing
  ret0 <- retValOfM ig b0
  (ld0Id, inI, inEl) <- matchNormLoadF32 rootR normAddr cols0 b0 c0 ret0
  guard (ld0Id == ld0Nd.nodeId)
  -- Full graph region & node closure over the exact 4 (1D) or 5 (2D) regions.
  let expRgns : List RegionId =
        case normAddr of
          NormAddr1D   => [fg.root, b0.rgnId, b1.rgnId, bw.rgnId]
          NormAddr2D _ => [fg.root, workR.rgnId, b0.rgnId, b1.rgnId, bw.rgnId]
      expRgnSet = foldl (\s, r => SS.insert r s) SS.empty expRgns
      accIds : List UOpId =
        rootR.params ++ (case normAddr of NormAddr1D => []; NormAddr2D _ => workR.params)
        ++ b0.params ++ b1.params ++ bw.params
        ++ rootR.stmts ++ (case normAddr of NormAddr1D => []; NormAddr2D _ => workR.stmts)
        ++ b0.stmts ++ b1.stmts ++ bw.stmts
        ++ [rootR.term, b0.term, b1.term, bw.term]
        ++ (case normAddr of NormAddr1D => []; NormAddr2D _ => [workR.term])
      accSet = foldl (\s, u => SS.insert u s) SS.empty accIds
  guard (allDistinctNat expRgns && length fg.regions == length expRgns && all (\r => SS.contains r.rgnId expRgnSet) fg.regions)
  guard (all (\nd => SS.contains nd.home expRgnSet && (isPureScalarOp nd.op || SS.contains nd.nodeId accSet)) fg.nodes)
  pIn <- listNth inI params
  guard (isArrayTy pIn.ty && arrayElemTy pIn.ty == inEl && pIn.access == ParamReadOnly)
  let (roBufs, rwBufs) = arrayParamSlots params
      allowFma         = reduceAllowsFma r0 && reduceAllowsFma r1
      hasRows          = isJust rowsNdM
  effW <- regionEffectStmts ig bw
  case (ac0, ac1) of
    (AcMax, AcAdd) => do
      -- Softmax: exact seeds (-inf, +0), zero extra RO buffers, exact exp(x - r0) / r1 store.
      guard (constF32BitsM ig seed0 == Just f32NegInfBits && constF32BitsM ig seed1 == Just f32PosZeroBits)
      guard (roBufs == [inI])
      ret1 <- retValOfM ig b1
      x1Id <- matchExpSub r0.nodeId ret1
      (ld1Id, in1, inEl1) <- matchNormLoadF32 rootR normAddr cols0 b1 c1 x1Id
      guard (ld1Id == ld1Nd.nodeId && in1 == inI && inEl1 == inEl)
      [ldWNd, stWNd] <- pure effW | _ => Nothing
      (outI, outEl, storedF32) <- matchNormStore rootR normAddr cols0 bw cw stWNd
      guard (outI /= inI && rwBufs == [outI])
      pOut <- listNth outI params
      guard (isArrayTy pOut.ty && arrayElemTy pOut.ty == outEl && pOut.access == ParamReadWrite)
      xWId <- matchSoftmaxVal r0.nodeId r1.nodeId storedF32
      (ldWId, inW, inElW) <- matchNormLoadF32 rootR normAddr cols0 bw cw xWId
      guard (ldWId == ldWNd.nodeId && inW == inI && inElW == inEl)
      pure (MkOnlineNormMatch NormSoftmax hasRows inI outI Nothing Nothing Nothing rowsNdM cols0 0 allowFma)
    (AcAdd, AcAdd) => do
      -- LayerNorm: exact seeds (+0, +0), sum((x - mean)^2), traced eps & optional (gamma, beta).
      guard (constF32BitsM ig seed0 == Just f32PosZeroBits && constF32BitsM ig seed1 == Just f32PosZeroBits)
      ret1 <- retValOfM ig b1
      (da, db) <- f32BinM ig AluFMul ret1
      (x1a, polA) <- matchCenteredSqOperand r0.nodeId cols0 da
      (x1b, polB) <- matchCenteredSqOperand r0.nodeId cols0 db
      guard (x1a == x1b && polA == polB)
      (ld1Id, in1, inEl1) <- matchNormLoadF32 rootR normAddr cols0 b1 c1 x1a
      guard (ld1Id == ld1Nd.nodeId && in1 == inI && inEl1 == inEl)
      wr <-
        case effW of
          [ldWNd, stWNd] => do
            (oI, oEl, storedF32) <- matchNormStore rootR normAddr cols0 bw cw stWNd
            guard (oI /= inI && rwBufs == [oI] && roBufs == [inI])
            pOut <- listNth oI params
            guard (isArrayTy pOut.ty && arrayElemTy pOut.ty == oEl && pOut.access == ParamReadWrite)
            (xWId, eps) <- matchLayerNormCore rootR r0.nodeId r1.nodeId cols0 storedF32
            (ldWId, inW, inElW) <- matchNormLoadF32 rootR normAddr cols0 bw cw xWId
            guard (ldWId == ldWNd.nodeId && inW == inI && inElW == inEl)
            pure (MkNormWriteResult oI oEl eps AffineNone)
          [l0, l1, l2, stWNd] => do
            (oI, oEl, storedF32) <- matchNormStore rootR normAddr cols0 bw cw stWNd
            guard (rwBufs == [oI])
            pOut <- listNth oI params
            guard (isArrayTy pOut.ty && arrayElemTy pOut.ty == oEl && pOut.access == ParamReadWrite)
            affP <- matchAffineNorm rootR r0.nodeId r1.nodeId cols0 storedF32
            (ldInId, inW, inElW) <- matchNormLoadF32 rootR normAddr cols0 bw cw affP.xNode
            (ldGId,  gSl, gEl)   <- matchNormLoadF32 rootR NormAddr1D cols0 bw cw affP.gNode
            (ldBId,  bSl, bEl)   <- matchNormLoadF32 rootR NormAddr1D cols0 bw cw affP.bNode
            guard (inW == inI && inElW == inEl)
            guard (allDistinctNat [ldInId, ldGId, ldBId])
            guard (allDistinctNat [l0.nodeId, l1.nodeId, l2.nodeId]
                   && all (\l => elem l.nodeId [ldInId, ldGId, ldBId]) [l0, l1, l2])
            guard (allDistinctNat [inI, gSl, bSl, oI])
            guard (length roBufs == 3 && elem inI roBufs && elem gSl roBufs && elem bSl roBufs)
            pG <- listNth gSl params
            pB <- listNth bSl params
            guard (isArrayTy pG.ty && arrayElemTy pG.ty == gEl && pG.access == ParamReadOnly)
            guard (isArrayTy pB.ty && arrayElemTy pB.ty == bEl && pB.access == ParamReadOnly)
            -- Metal vec4 fast path casts gamma/beta to `float4*` when input & output are both `TF32`.
            guard (not (inEl == TF32 && oEl == TF32) || (gEl == TF32 && bEl == TF32))
            pure (MkNormWriteResult oI oEl affP.eps (AffineGammaBeta gSl bSl))
          _ => Nothing
      let (gIdx, bIdx) = case wr.tracedA of
                           AffineNone          => (Nothing, Nothing)
                           AffineGammaBeta g b => (Just g, Just b)
          (eIdx, eLit) : (Maybe Nat, Bits64) =
            case wr.tracedE of
              EpsParam sl => (Just sl, f64PosZeroBits)
              EpsConst b  => (Nothing, b)
      pure (MkOnlineNormMatch NormLayerNorm hasRows inI wr.outIdx gIdx bIdx eIdx rowsNdM cols0 eLit allowFma)
    _ => Nothing
  where
    matchNormLoadF32 : RegionNode -> NormAddr -> UOpId -> RegionNode -> UOpId -> UOpId -> Maybe (UOpId, Nat, Ty)
    matchNormLoadF32 root addr colsNd body colP valId = do
      nd <- findNodeM ig valId
      guard (nd.ty == TF32)
      case (nd.instr, nd.src) of
        (InstLoad LoadBorrow, [buf, ix]) => do
          guard (nd.home == body.rgnId && matchNormAddrM ig addr colsNd colP ix)
          slot <- rootSlotM ig root Borrow buf
          pure (nd.nodeId, slot, TF32)
        (InstCast CastNumWiden, [ldId]) => do
          ld <- findNodeM ig ldId
          guard (ld.home == body.rgnId && (ld.ty == TF16 || ld.ty == TBF16))
          (InstLoad LoadBorrow, [buf, ix]) <- pure (ld.instr, ld.src) | _ => Nothing
          guard (matchNormAddrM ig addr colsNd colP ix)
          slot <- rootSlotM ig root Borrow buf
          pure (ld.nodeId, slot, ld.ty)
        _ => Nothing

    unwrapStoreF32 : UOpId -> Maybe (UOpId, Ty)
    unwrapStoreF32 valId = do
      nd <- findNodeM ig valId
      case nd.ty of
        TF32 => pure (valId, TF32)
        t => do
          guard (t == TF16 || t == TBF16)
          (InstCast CastNumNarrow, [inner]) <- pure (nd.instr, nd.src) | _ => Nothing
          inNd <- findNodeM ig inner
          guard (inNd.ty == TF32)
          pure (inner, t)

    matchNormStore : RegionNode -> NormAddr -> UOpId -> RegionNode -> UOpId -> UOpNode -> Maybe (Nat, Ty, UOpId)
    matchNormStore root addr colsNd body colP stNd = do
      guard (stNd.home == body.rgnId)
      (InstStore StoreRaw, [buf, ix, val]) <- pure (stNd.instr, stNd.src) | _ => Nothing
      guard (matchNormAddrM ig addr colsNd colP ix)
      slot <- rootSlotM ig root Unique buf
      (storedF32, outEl) <- unwrapStoreF32 val
      pure (slot, outEl, storedF32)

    matchExpSub : UOpId -> UOpId -> Maybe UOpId
    matchExpSub rMaxId u = do
      nd <- findNodeM ig u
      guard (nd.ty == TF32 && nd.instr == InstAlu AluExp)
      [arg] <- pure nd.src | _ => Nothing
      case f32BinM ig AluFSub arg of
        Just (x, m) => if m == rMaxId then Just x else Nothing
        Nothing => do
          negNd <- findNodeM ig arg
          guard (negNd.ty == TF32 && negNd.instr == InstAlu AluFNeg)
          [subId] <- pure negNd.src | _ => Nothing
          (m, x) <- f32BinM ig AluFSub subId
          guard (m == rMaxId)
          pure x

    matchSoftmaxVal : UOpId -> UOpId -> UOpId -> Maybe UOpId
    matchSoftmaxVal rMaxId rSumId u =
      (do (num, den) <- f32BinM ig AluFDiv u
          guard (den == rSumId)
          matchExpSub rMaxId num)
      <|> (do (a, b) <- f32BinM ig AluFMul u
              tryComm (\e, inv => do guard (isF32RecipOfM ig rSumId inv); matchExpSub rMaxId e) a b)

    isFloatCols : UOpId -> UOpId -> Bool
    isFloatCols colsNd u = fromMaybe False $ do
      nd <- findNodeM ig u
      guard (nd.ty == TF32)
      case (nd.instr, nd.src) of
        (InstCast CastSIToFP, [c]) => pure (sameExtentM ig c colsNd)
        (InstCast CastUIToFP, [c]) => pure (sameExtentM ig c colsNd)
        (InstCast CastNumNarrow, [f64Id]) => do
          f64Nd <- findNodeM ig f64Id
          guard (f64Nd.ty == TF64)
          case (f64Nd.instr, f64Nd.src) of
            (InstCast CastSIToFP, [c]) => pure (sameExtentM ig c colsNd)
            (InstCast CastUIToFP, [c]) => pure (sameExtentM ig c colsNd)
            _ => pure (case (constInt64M ig colsNd, constF32BitsM ig u >>= f32BitsToExactPosInt) of
                         (Just cc, Just fc) => cc > 0 && cc == fc
                         _                  => False)
        _ => pure (case (constInt64M ig colsNd, constF32BitsM ig u >>= f32BitsToExactPosInt) of
                     (Just cc, Just fc) => cc > 0 && cc == fc
                     _                  => False)

    isDivCols : UOpId -> UOpId -> UOpId -> Bool
    isDivCols numId colsNd u =
      case f32BinM ig AluFDiv u of
        Just (a, b) => a == numId && isFloatCols colsNd b
        Nothing => fromMaybe False $ do
          (a, b) <- f32BinM ig AluFMul u
          let isInvCols : UOpId -> Bool
              isInvCols v = fromMaybe False $ do
                vn <- findNodeM ig v
                guard (vn.ty == TF32)
                case (vn.instr, vn.src) of
                  (InstAlu AluRecip, [c])    => pure (isFloatCols colsNd c)
                  (InstAlu AluFDiv,  [o, c]) => pure (constF32BitsM ig o == Just f32OneBits && isFloatCols colsNd c)
                  _                          => pure False
          pure ((a == numId && isInvCols b) || (b == numId && isInvCols a))

    -- Returns `(x, True)` for `x - mean` and `(x, False)` for `mean - x`, so the
    -- caller rejects mixed-polarity products `(x - mean) * (mean - x) = -(x - mean)^2`.
    matchCenteredSqOperand : UOpId -> UOpId -> UOpId -> Maybe (UOpId, Bool)
    matchCenteredSqOperand r0Id colsNd u = do
      (a, b) <- f32BinM ig AluFSub u
      if isDivCols r0Id colsNd b
        then Just (a, True)
        else if isDivCols r0Id colsNd a
          then Just (b, False)
          else Nothing

    matchXMinusMean : UOpId -> UOpId -> UOpId -> Maybe UOpId
    matchXMinusMean r0Id colsNd u = do
      (x, m) <- f32BinM ig AluFSub u
      guard (isDivCols r0Id colsNd m)
      pure x

    matchTracedEps : RegionNode -> UOpId -> Maybe TracedEps
    matchTracedEps rootR u = paramCase u <|> constCase u
      where
        checkEpsParam : Nat -> Maybe TracedEps
        checkEpsParam slot = do
          p <- listNth slot params
          guard (not (isArrayTy p.ty) && isFloatTy p.ty && p.access == ParamReadOnly)
          pure (EpsParam slot)

        paramCase : UOpId -> Maybe TracedEps
        paramCase v = do
          nd <- findNodeM ig v
          guard (nd.ty == TF32)
          case (nd.instr, nd.src) of
            (InstParam _ _, []) => rootSlotM ig rootR Borrow v >>= checkEpsParam
            (InstCast CastNumNarrow, [p]) => do
              pn <- findNodeM ig p
              guard (pn.ty == TF64)
              rootSlotM ig rootR Borrow p >>= checkEpsParam
            (InstCast CastNumWiden, [p]) => do
              pn <- findNodeM ig p
              guard (pn.ty == TF16 || pn.ty == TBF16)
              rootSlotM ig rootR Borrow p >>= checkEpsParam
            _ => Nothing

        checkFiniteNonNegF64 : Bits64 -> Maybe TracedEps
        checkFiniteNonNegF64 b = do
          guard ((b .&. doubleSignBit) == 0 && isFiniteF64Bits b)
          pure (EpsConst b)

        constCase : UOpId -> Maybe TracedEps
        constCase v = do
          nd <- findNodeM ig v
          guard (nd.ty == TF32)
          case (nd.instr, nd.src) of
            (InstConst (CF64 b), []) => checkFiniteNonNegF64 b
            (InstCast CastNumNarrow, [c]) => do
              cn <- findNodeM ig c
              guard (cn.ty == TF64 && isNil cn.src)
              InstConst (CF64 b) <- pure cn.instr | _ => Nothing
              checkFiniteNonNegF64 b
            (InstCast CastBitcast, [c]) => do
              cn <- findNodeM ig c
              guard (isNil cn.src)
              InstConst (CBits W32 _ raw) <- pure cn.instr | _ => Nothing
              checkFiniteNonNegF64 (f32BitsToF64Bits (cast (maskBits W32 raw)))
            _ => Nothing

    matchLayerNormCore : RegionNode -> UOpId -> UOpId -> UOpId -> UOpId -> Maybe (UOpId, TracedEps)
    matchLayerNormCore rootR r0Id r1Id colsNd u = divForm u <|> mulForm u
      where
        matchVarPlusEps : UOpId -> Maybe TracedEps
        matchVarPlusEps v = do
          (a, b) <- f32BinM ig AluFAdd v
          tryComm (\vr, ep => do guard (isDivCols r1Id colsNd vr); matchTracedEps rootR ep) a b

        matchSqrtVarEps : UOpId -> Maybe TracedEps
        matchSqrtVarEps v = do
          nd <- findNodeM ig v
          guard (nd.ty == TF32 && nd.instr == InstAlu AluSqrt)
          [arg] <- pure nd.src | _ => Nothing
          matchVarPlusEps arg

        matchInvStd : UOpId -> Maybe TracedEps
        matchInvStd v =
          (do nd <- findNodeM ig v
              guard (nd.ty == TF32 && nd.instr == InstAlu AluRsqrt)
              [arg] <- pure nd.src | _ => Nothing
              matchVarPlusEps arg)
          <|> (do nd <- findNodeM ig v
                  guard (nd.ty == TF32)
                  case (nd.instr, nd.src) of
                    (InstAlu AluRecip, [sq])    => matchSqrtVarEps sq
                    (InstAlu AluFDiv,  [o, sq]) => do guard (constF32BitsM ig o == Just f32OneBits); matchSqrtVarEps sq
                    _                           => Nothing)

        divForm : UOpId -> Maybe (UOpId, TracedEps)
        divForm v = do
          (diff, std) <- f32BinM ig AluFDiv v
          x   <- matchXMinusMean r0Id colsNd diff
          eps <- matchSqrtVarEps std
          pure (x, eps)

        mulForm : UOpId -> Maybe (UOpId, TracedEps)
        mulForm v = do
          (a, b) <- f32BinM ig AluFMul v
          tryComm (\d, istd => do x <- matchXMinusMean r0Id colsNd d; eps <- matchInvStd istd; pure (x, eps)) a b

    matchAffineNorm : RegionNode -> UOpId -> UOpId -> UOpId -> UOpId -> Maybe AffineNormParts
    matchAffineNorm rootR r0Id r1Id colsNd u = do
      nd <- findNodeM ig u
      guard (nd.ty == TF32)
      case (nd.instr, nd.src) of
        (InstAlu AluFAdd, [p, q]) =>
          tryComm (\scaled, bVal => do
            (a, b) <- f32BinM ig AluFMul scaled
            tryComm (\nc, gVal => do
              (x, eps) <- matchLayerNormCore rootR r0Id r1Id colsNd nc
              pure (MkAffineNormParts x eps gVal bVal)) a b) p q
        (InstAlu AluFma, [a, b, bVal]) =>
          tryComm (\nc, gVal => do
            (x, eps) <- matchLayerNormCore rootR r0Id r1Id colsNd nc
            pure (MkAffineNormParts x eps gVal bVal)) a b
        _ => Nothing

||| Match 1-pass Online Softmax (`max` + `sum(exp)`) or Welford LayerNorm (`sum` + `sum` + `sqrt`/`rsqrt`)
||| via full backward-SSA store-to-load structural verification.
||| Requires BOTH `reduceAllowsReassoc` and `reduceAllowsApprox` on both reductions.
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
  allowFma : Bool

||| Single-source structural backward-SSA matcher for 1-pass Form-B Online
||| Vocabulary Reduction (shared by launch planning and `UOp.Emit.Metal.Reduce`):
||| `OpRange AxisGlobal (rows)` -> `[rMax: AcMax(x, -inf), rSum: AcAdd(exp(x - rMax), +0),`
||| `rW: AcAdd(exp(x - rMax) * (rMax - x), +0), postS...]` with verified root slots,
||| exact identities, row stores, and explicit `reduceAllowsReassoc && reduceAllowsApprox`
||| on all three online-rescaling reductions.
public export
matchOnlineVocabGraph : FnGraph -> IndexedGraph -> List GpuKernelParam -> Maybe OnlineVocabMatch
matchOnlineVocabGraph fg ig params = do
  rootR <- findRgnM ig fg.root
  guard (fg.retTy == TUnit && rootR.kind == RgnFnBody)
  matchUnitReturnM ig rootR
  [rngId] <- pure rootR.stmts | _ => Nothing
  rngNd <- findNodeM ig rngId
  (InstRange AxisGlobal workId, [rowsNd]) <- pure (rngNd.instr, rngNd.src) | _ => Nothing
  matchExtentM ig rootR rowsNd
  workR <- findRgnM ig workId
  guard (workR.kind == RgnRangeBody && workR.parent == Just fg.root)
  matchUnitReturnM ig workR
  rowP <- loopIndexM ig workR
  (s0 :: s1 :: s2 :: postS) <- pure workR.stmts | _ => Nothing
  guard (not (isNil postS))
  _ <- traverse (matchRowStore rootR rowP) postS
  (rMax, b0, cols0) <- matchVocabReduce workId AcMax f32NegInfBits s0
  (rSum, b1, cols1) <- matchVocabReduce workId AcAdd f32PosZeroBits s1
  (rW, b2, cols2) <- matchVocabReduce workId AcAdd f32PosZeroBits s2
  guard (cols0 == cols1 && cols0 == cols2)
  matchExtentM ig rootR cols0
  in0 <- retValOfM ig b0 >>= matchRowLoad rootR rowP cols0 b0
  in1 <- retValOfM ig b1 >>= matchExpSub rMax.nodeId >>= matchRowLoad rootR rowP cols0 b1
  guard (in0 == in1)
  v2 <- retValOfM ig b2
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
  pure (MkOnlineVocabMatch workR rowP rowsNd cols0 in0 rMax rSum rW postS
          (reduceAllowsFma rMax && reduceAllowsFma rSum && reduceAllowsFma rW))
  where
    matchRowLoad : RegionNode -> UOpId -> UOpId -> RegionNode -> UOpId -> Maybe Nat
    matchRowLoad root rowP colsNd body ldId = do
      colP <- loopIndexM ig body
      guard (body.stmts == [ldId])
      matchIndexedLoadM ig root rowP colsNd body colP TF32 ldId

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

    -- Each online-rescaling reduction independently licenses both reassociation
    -- (`nfReduceReassoc`) and approximate rescaling (`nfApproxMath`), starting
    -- at the exact identity hardwired into the loop.
    matchVocabReduce : RegionId -> AcOp -> Bits32 -> UOpId -> Maybe (UOpNode, RegionNode, UOpId)
    matchVocabReduce work op seedBits u = do
      n <- findNodeM ig u
      (InstReduce ac rid, [cols, seed]) <- pure (n.instr, n.src) | _ => Nothing
      guard (n.home == work && n.ty == TF32 && ac == op && reduceAllowsOnline n && constF32BitsM ig seed == Just seedBits)
      body <- findRgnM ig rid
      guard (body.kind == RgnReduceBody && body.parent == Just work)
      pure (n, body, cols)

    matchRowStore : RegionNode -> UOpId -> UOpId -> Maybe ()
    matchRowStore root rowP u = do
      n <- findNodeM ig u
      (InstStore StoreRaw, [buf, ix, val]) <- pure (n.instr, n.src) | _ => Nothing
      slot <- rootSlotM ig root Unique buf
      out <- listNth slot params
      v <- findNodeM ig val
      guard (ix == rowP && v.ty == TF32 && out.ty == TLArray 1 TF32 && out.access == ParamReadWrite)

public export
matchOnlineVocabKernel : GpuKernelSpec -> IndexedGraph -> Maybe OnlineVocabMatch
matchOnlineVocabKernel spec ig = matchOnlineVocabGraph spec.body ig spec.params

data MergeOutRole = MergeOutLse | MergeOutEnt | MergeOutMax | MergeOutArgmax

Eq MergeOutRole where
  MergeOutLse    == MergeOutLse    = True
  MergeOutEnt    == MergeOutEnt    = True
  MergeOutMax    == MergeOutMax    = True
  MergeOutArgmax == MergeOutArgmax = True
  _              == _              = False

public export
record OnlineVocabMergeMatch where
  constructor MkOnlineVocabMergeMatch
  workR         : RegionNode
  rowParam      : UOpId
  rowsNode      : UOpId
  chunksNode    : UOpId
  partMaxIdx    : Nat
  partSumIdx    : Nat
  partWIdx      : Nat
  partArgmaxIdx : Nat
  outLseIdx     : Nat
  outEntIdx     : Nat
  outMaxIdx     : Nat
  outArgmaxIdx  : Nat
  allowFma      : Bool

||| Single-source structural backward-SSA matcher for Stage-2 Cross-Group Online
||| Vocabulary Merge (shared by launch planning and `UOp.Emit.Metal.Reduce`):
||| verifies 4 chunk reductions (`rMax: AcMax TF32 -inf`, `rSum: AcAdd TF32 +0`,
||| `rW: AcAdd TF32 +0`, `rArgmax: AcMin i32 2147483647`) over the same `chunksNd`
||| with `reduceAllowsReassoc && reduceAllowsApprox` on all 3 float rescaling
||| reductions and `reduceAllowsReassoc` on integer argmax, guarded on
||| `partSum > 0.0f`, followed by 4 `OpStore StoreRaw` writes `(outLse, outEnt,
||| outMax, outArgmax)` at `rowP`.
public export
matchOnlineVocabMergeGraph : FnGraph -> IndexedGraph -> List GpuKernelParam -> Maybe OnlineVocabMergeMatch
matchOnlineVocabMergeGraph fg ig params = do
  rootR <- findRgnM ig fg.root
  guard (fg.retTy == TUnit && rootR.kind == RgnFnBody && isNothing rootR.parent)
  matchUnitReturnM ig rootR
  [rngId] <- pure rootR.stmts | _ => Nothing
  rngNd <- findNodeM ig rngId
  (InstRange AxisGlobal workId, [rowsNd]) <- pure (rngNd.instr, rngNd.src) | _ => Nothing
  guard (rngNd.home == fg.root)
  matchExtentM ig rootR rowsNd
  workR <- findRgnM ig workId
  guard (workR.kind == RgnRangeBody && workR.parent == Just fg.root)
  matchUnitReturnM ig workR
  rowP <- loopIndexM ig workR
  [s0, s1, s2, s3, st0, st1, st2, st3] <- pure workR.stmts | _ => Nothing
  (rMax, b0, chunks0, c0) <- matchF32Reduce workId AcMax f32NegInfBits s0
  (rSum, b1, chunks1, c1) <- matchF32Reduce workId AcAdd f32PosZeroBits s1
  (rW, b2, chunks2, c2) <- matchF32Reduce workId AcAdd f32PosZeroBits s2
  (rArgmax, b3, chunks3, c3) <- matchArgmaxReduce workId s3
  guard (sameExtentM ig chunks0 chunks1 && sameExtentM ig chunks0 chunks2 && sameExtentM ig chunks0 chunks3)
  matchExtentM ig rootR chunks0
  -- Body 0 (`rMax`): `where (partSum[row*C+c] > 0.0f) partMax[row*C+c] (-inf)`
  ret0 <- retValOfM ig b0
  (dId0, mId0, fb0) <- matchAnyGuarded ret0
  guard (isNegInf fb0)
  guard (b0.stmts == [mId0, dId0] || b0.stmts == [dId0, mId0])
  partMaxIdx <- matchIndexedLoadM ig rootR rowP chunks0 b0 c0 TF32 mId0
  partSumIdx <- matchIndexedLoadM ig rootR rowP chunks0 b0 c0 TF32 dId0
  guard (partMaxIdx /= partSumIdx)
  -- Body 1 (`rSum`): `partSum * exp(partMax - rMax)` guarded on `partSum > 0.0f`
  [l1a, l1b] <- pure b1.stmts | _ => Nothing
  s1a <- matchIndexedLoadM ig rootR rowP chunks0 b1 c1 TF32 l1a
  s1b <- matchIndexedLoadM ig rootR rowP chunks0 b1 c1 TF32 l1b
  (dId1, mId1) <- if s1a == partSumIdx && s1b == partMaxIdx then Just (l1a, l1b)
                  else if s1b == partSumIdx && s1a == partMaxIdx then Just (l1b, l1a)
                  else Nothing
  ret1 <- retValOfM ig b1
  matchSumRet rMax.nodeId dId1 mId1 ret1
  -- Body 2 (`rW`): `(partW + partSum * (rMax - partMax)) * exp(partMax - rMax)` guarded on `partSum > 0.0f`
  [l2a, l2b, l2c] <- pure b2.stmts | _ => Nothing
  s2a <- matchIndexedLoadM ig rootR rowP chunks0 b2 c2 TF32 l2a
  s2b <- matchIndexedLoadM ig rootR rowP chunks0 b2 c2 TF32 l2b
  s2c <- matchIndexedLoadM ig rootR rowP chunks0 b2 c2 TF32 l2c
  let pairs2 = [(l2a, s2a), (l2b, s2b), (l2c, s2c)]
  (mId2, _) <- find (\(_, s) => s == partMaxIdx) pairs2
  (dId2, _) <- find (\(_, s) => s == partSumIdx) pairs2
  (wId2, partWIdx) <- find (\(_, s) => s /= partMaxIdx && s /= partSumIdx) pairs2
  guard (allDistinctNat [mId2, dId2, wId2] && partWIdx /= partMaxIdx && partWIdx /= partSumIdx)
  ret2 <- retValOfM ig b2
  matchWRet rMax.nodeId dId2 mId2 wId2 ret2
  -- Body 3 (`rArgmax`): `where (partSum > 0.0f && partMax == rMax) partArgmax 2147483647`
  [l3a, l3b, l3c] <- pure b3.stmts | _ => Nothing
  t3s <- traverse (classifyLoad3 rootR rowP chunks0 b3 c3) [l3a, l3b, l3c]
  (mId3, _, _) <- find (\(_, s, ty) => ty == TF32 && s == partMaxIdx) t3s
  (dId3, _, _) <- find (\(_, s, ty) => ty == TF32 && s == partSumIdx) t3s
  (aId3, partArgmaxIdx, _) <- find (\(_, _, ty) => ty == TInt W32 Signed) t3s
  guard (allDistinctNat [mId3, dId3, aId3])
  ret3 <- retValOfM ig b3
  matchArgmaxRet rMax.nodeId dId3 mId3 aId3 ret3
  -- 4 output stores at `rowP` in any permutation of `(outLse, outEnt, outMax, outArgmax)`
  stRoles <- traverse (classifyStore workId rootR rowP rMax.nodeId rSum.nodeId rW.nodeId rArgmax.nodeId) [st0, st1, st2, st3]
  (outLseIdx, outEntIdx, outMaxIdx, outArgmaxIdx) <- extractOutSlots stRoles
  -- Full region & effectful-node closure (no extra hidden regions or unaccounted loads/stores)
  let expRgns : List RegionId = [fg.root, workId, b0.rgnId, b1.rgnId, b2.rgnId, b3.rgnId]
      expRgnSet = foldl (\s, r => SS.insert r s) SS.empty expRgns
      accIds : List UOpId =
        rootR.params ++ workR.params ++ b0.params ++ b1.params ++ b2.params ++ b3.params
        ++ rootR.stmts ++ workR.stmts ++ b0.stmts ++ b1.stmts ++ b2.stmts ++ b3.stmts
        ++ [rootR.term, workR.term, b0.term, b1.term, b2.term, b3.term]
      accSet = foldl (\s, u => SS.insert u s) SS.empty accIds
  guard (allDistinctNat expRgns && length fg.regions == 6 && all (\r => SS.contains r.rgnId expRgnSet) fg.regions)
  guard (all (\nd => SS.contains nd.home expRgnSet
                     && (isPureScalarOp nd.op || SS.contains nd.nodeId accSet)) fg.nodes)
  pMax <- listNth partMaxIdx params
  pSum <- listNth partSumIdx params
  pW   <- listNth partWIdx params
  pArg <- listNth partArgmaxIdx params
  guard (isF32RO pMax && isF32RO pSum && isF32RO pW && isI32RO pArg)
  guard (allDistinctNat [partMaxIdx, partSumIdx, partWIdx, partArgmaxIdx, outLseIdx, outEntIdx, outMaxIdx, outArgmaxIdx])
  pure (MkOnlineVocabMergeMatch workR rowP rowsNd chunks0
          partMaxIdx partSumIdx partWIdx partArgmaxIdx
          outLseIdx outEntIdx outMaxIdx outArgmaxIdx
          (reduceAllowsFma rMax && reduceAllowsFma rSum && reduceAllowsFma rW))
  where
    isF32Bits : Bits32 -> UOpId -> Bool
    isF32Bits bits u = constF32BitsM ig u == Just bits

    isPosZero : UOpId -> Bool
    isPosZero = isF32Bits f32PosZeroBits

    isNegInf : UOpId -> Bool
    isNegInf = isF32Bits f32NegInfBits

    isInt32Max : UOpId -> Bool
    isInt32Max u = constI32M ig u == Just int32MaxVal

    isF32RO : GpuKernelParam -> Bool
    isF32RO p = (p.ty == TLArray 1 TF32 || p.ty == TArray 1 TF32) && p.access == ParamReadOnly

    isI32RO : GpuKernelParam -> Bool
    isI32RO p = (p.ty == TLArray 1 (TInt W32 Signed) || p.ty == TArray 1 (TInt W32 Signed)) && p.access == ParamReadOnly

    f32Bin : AluOp -> UOpId -> Maybe (UOpId, UOpId)
    f32Bin = f32BinM ig

    matchNegatable : (UOpId -> Maybe a) -> (a -> a) -> UOpId -> Maybe a
    matchNegatable atom negFn condId =
      atom condId
      <|> (do nd <- findNodeM ig condId
              guard (nd.ty == TBool && nd.instr == InstAlu AluNot)
              [inner] <- pure nd.src | _ => Nothing
              map negFn (atom inner))

    matchGtZeroPred : UOpId -> Maybe (UOpId, Bool)
    matchGtZeroPred condId = matchNegatable atom (\(v, p) => (v, not p)) condId
      where
        atom : UOpId -> Maybe (UOpId, Bool)
        atom u = do
          nd <- findNodeM ig u
          guard (nd.ty == TBool)
          case (nd.instr, nd.src) of
            (InstAlu AluFLt, [a, b]) => if isPosZero a then Just (b, True)  else Nothing
            (InstAlu AluFLe, [a, b]) => if isPosZero b then Just (a, False) else Nothing
            _ => Nothing

    matchAnyGuarded : UOpId -> Maybe (UOpId, UOpId, UOpId)
    matchAnyGuarded u = do
      nd <- findNodeM ig u
      (InstWhere, [cond, tVal, fVal]) <- pure (nd.instr, nd.src) | _ => Nothing
      (v, pol) <- matchGtZeroPred cond
      pure (if pol then (v, tVal, fVal) else (v, fVal, tVal))

    matchGuardedOn : UOpId -> UOpId -> Maybe (UOpId, UOpId)
    matchGuardedOn target u = do
      (v, act, inact) <- matchAnyGuarded u
      guard (v == target)
      pure (act, inact)

    matchF32Reduce : RegionId -> AcOp -> Bits32 -> UOpId -> Maybe (UOpNode, RegionNode, UOpId, UOpId)
    matchF32Reduce work op seedBits u = do
      n <- findNodeM ig u
      (InstReduce ac rid, [chunks, seed]) <- pure (n.instr, n.src) | _ => Nothing
      guard (n.home == work && n.ty == TF32 && ac == op && reduceAllowsOnline n && isF32Bits seedBits seed)
      body <- findRgnM ig rid
      guard (body.kind == RgnReduceBody && body.parent == Just work)
      cP <- loopIndexM ig body
      pure (n, body, chunks, cP)

    matchArgmaxReduce : RegionId -> UOpId -> Maybe (UOpNode, RegionNode, UOpId, UOpId)
    matchArgmaxReduce work u = do
      n <- findNodeM ig u
      (InstReduce AcMin rid, [chunks, seed]) <- pure (n.instr, n.src) | _ => Nothing
      guard (n.home == work && n.ty == TInt W32 Signed && reduceAllowsReassoc n && isInt32Max seed)
      body <- findRgnM ig rid
      guard (body.kind == RgnReduceBody && body.parent == Just work)
      cP <- loopIndexM ig body
      pure (n, body, chunks, cP)

    matchDeltaMax : UOpId -> UOpId -> UOpId -> UOpId -> Bool
    matchDeltaMax rMaxId dId mId u =
      isRaw u || fromMaybe False (do (a, fb) <- matchGuardedOn dId u; pure (isRaw a && isPosZero fb))
      where
        isRaw : UOpId -> Bool
        isRaw x = f32Bin AluFSub x == Just (rMaxId, mId)

    matchNegDelta : UOpId -> UOpId -> UOpId -> UOpId -> Maybe Bool
    matchNegDelta rMaxId dId mId u =
      (if isRaw u then Just False else Nothing)
      <|> (do (act, fb) <- matchGuardedOn dId u
              guard (isRaw act)
              if isNegInf fb
                then Just True
                else if isPosZero fb
                  then Just False
                  else Nothing)
      where
        isRaw : UOpId -> Bool
        isRaw x = fromMaybe False $ do
          nd <- findNodeM ig x
          guard (nd.ty == TF32)
          case (nd.instr, nd.src) of
            (InstAlu AluFSub, [a, b]) => pure (a == mId && b == rMaxId)
            (InstAlu AluFNeg, [dm])   => pure (matchDeltaMax rMaxId dId mId dm)
            _                         => pure False

    matchExpScale : UOpId -> UOpId -> UOpId -> UOpId -> Maybe Bool
    matchExpScale rMaxId dId mId u =
      matchRaw u
      <|> (do (act, fb) <- matchGuardedOn dId u
              guard (isPosZero fb)
              _ <- matchRaw act
              pure True)
      where
        matchRaw : UOpId -> Maybe Bool
        matchRaw x = do
          nd <- findNodeM ig x
          guard (nd.ty == TF32 && nd.instr == InstAlu AluExp)
          [arg] <- pure nd.src | _ => Nothing
          matchNegDelta rMaxId dId mId arg

    matchMulWithScale : UOpId -> UOpId -> UOpId -> (UOpId -> Bool) -> UOpId -> Maybe Bool
    matchMulWithScale rMaxId dId mId lhsOk u = do
      (a, b) <- f32Bin AluFMul u
      tryComm (\x, y => do guard (lhsOk x); matchExpScale rMaxId dId mId y) a b

    matchSumRet : UOpId -> UOpId -> UOpId -> UOpId -> Maybe ()
    matchSumRet rMaxId dId mId retId =
      (do (act, fb) <- matchGuardedOn dId retId
          guard (isPosZero fb)
          _ <- matchMulWithScale rMaxId dId mId (== dId) act
          pure ())
      <|> (do guarded <- matchMulWithScale rMaxId dId mId (== dId) retId
              guard guarded)

    isDTimesDm : UOpId -> UOpId -> UOpId -> UOpId -> Bool
    isDTimesDm rMaxId dId mId u = fromMaybe False $ do
      (a, b) <- f32Bin AluFMul u
      pure ((a == dId && matchDeltaMax rMaxId dId mId b)
            || (b == dId && matchDeltaMax rMaxId dId mId a))

    isShiftSum : UOpId -> UOpId -> UOpId -> UOpId -> UOpId -> Bool
    isShiftSum rMaxId dId mId wId u = fromMaybe False $ do
      nd <- findNodeM ig u
      guard (nd.ty == TF32)
      case (nd.instr, nd.src) of
        (InstAlu AluFma, [a, b, c]) =>
          pure (c == wId && ((a == dId && matchDeltaMax rMaxId dId mId b)
                             || (b == dId && matchDeltaMax rMaxId dId mId a)))
        (InstAlu AluFAdd, [a, b]) =>
          pure ((a == wId && isDTimesDm rMaxId dId mId b) || (b == wId && isDTimesDm rMaxId dId mId a))
        _ => pure False

    matchDDmTimesSc : UOpId -> UOpId -> UOpId -> UOpId -> Maybe Bool
    matchDDmTimesSc rMaxId dId mId u = do
      (a, b) <- f32Bin AluFMul u
      tryComm (\x, y => (do guard (isDTimesDm rMaxId dId mId x); matchExpScale rMaxId dId mId y)
                    <|> (do guard (x == dId); matchMulWithScale rMaxId dId mId (matchDeltaMax rMaxId dId mId) y)
                    <|> (do guard (matchDeltaMax rMaxId dId mId x); matchMulWithScale rMaxId dId mId (== dId) y)) a b

    matchWExpr : UOpId -> UOpId -> UOpId -> UOpId -> UOpId -> Maybe Bool
    matchWExpr rMaxId dId mId wId u =
      factored u <|> distributed u <|> scGuarded u
      where
        factored : UOpId -> Maybe Bool
        factored = matchMulWithScale rMaxId dId mId (isShiftSum rMaxId dId mId wId)

        distributed : UOpId -> Maybe Bool
        distributed x = do
          nd <- findNodeM ig x
          guard (nd.ty == TF32)
          case (nd.instr, nd.src) of
            (InstAlu AluFAdd, [a, b]) =>
              tryComm (\p, q => do g1 <- matchMulWithScale rMaxId dId mId (== wId) p
                                   g2 <- matchDDmTimesSc rMaxId dId mId q
                                   pure (g1 && g2)) a b
            (InstAlu AluFma, [a, b, c]) =>
              (do gC <- matchMulWithScale rMaxId dId mId (== wId) c
                  gAB <- tryComm (\p, q => (do guard (isDTimesDm rMaxId dId mId p); matchExpScale rMaxId dId mId q)
                                       <|> (do guard (p == dId); matchMulWithScale rMaxId dId mId (matchDeltaMax rMaxId dId mId) q)) a b
                  pure (gC && gAB))
              <|> (do gC <- matchDDmTimesSc rMaxId dId mId c
                      gAB <- tryComm (\p, q => do guard (p == wId); matchExpScale rMaxId dId mId q) a b
                      pure (gC && gAB))
            _ => Nothing

        scGuarded : UOpId -> Maybe Bool
        scGuarded x = do
          (scNode, act, fb) <- matchAnyGuarded x
          guard (isPosZero fb)
          gSc <- matchExpScale rMaxId dId mId scNode
          gAct <- factored act <|> distributed act
          pure (gSc && gAct)

    matchWRet : UOpId -> UOpId -> UOpId -> UOpId -> UOpId -> Maybe ()
    matchWRet rMaxId dId mId wId retId =
      (do (act, fb) <- matchGuardedOn dId retId
          guard (isPosZero fb)
          _ <- matchWExpr rMaxId dId mId wId act
          pure ())
      <|> (do guarded <- matchWExpr rMaxId dId mId wId retId
              guard guarded)

    classifyLoad3 : RegionNode -> UOpId -> UOpId -> RegionNode -> UOpId -> UOpId -> Maybe (UOpId, Nat, Ty)
    classifyLoad3 root rowP chunksNd body colP lid =
      (do s <- matchIndexedLoadM ig root rowP chunksNd body colP TF32 lid; pure (lid, s, TF32))
      <|> (do s <- matchIndexedLoadM ig root rowP chunksNd body colP (TInt W32 Signed) lid; pure (lid, s, TInt W32 Signed))

    matchEqMaxPred : UOpId -> UOpId -> UOpId -> Maybe Bool
    matchEqMaxPred rMaxId mId condId = matchNegatable atom not condId
      where
        atom : UOpId -> Maybe Bool
        atom u = do
          nd <- findNodeM ig u
          guard (nd.ty == TBool)
          case (nd.instr, nd.src) of
            (InstAlu AluFEq, [a, b]) =>
              if (a == mId && b == rMaxId) || (b == mId && a == rMaxId) then Just True else Nothing
            (InstAlu AluFNe, [a, b]) =>
              if (a == mId && b == rMaxId) || (b == mId && a == rMaxId) then Just False else Nothing
            (InstAlu AluFLe, [a, b]) =>
              if a == rMaxId && b == mId then Just True else Nothing
            (InstAlu AluFLt, [a, b]) =>
              if a == mId && b == rMaxId then Just False else Nothing
            _ => Nothing

    matchEqMaxWhere : UOpId -> UOpId -> UOpId -> Maybe (UOpId, UOpId)
    matchEqMaxWhere rMaxId mId u = do
      nd <- findNodeM ig u
      (InstWhere, [cond, tVal, fVal]) <- pure (nd.instr, nd.src) | _ => Nothing
      pol <- matchEqMaxPred rMaxId mId cond
      pure (if pol then (tVal, fVal) else (fVal, tVal))

    matchArgmaxRet : UOpId -> UOpId -> UOpId -> UOpId -> UOpId -> Maybe ()
    matchArgmaxRet rMaxId dId mId aId retId =
      (do nd <- findNodeM ig retId
          (InstWhere, [cond, tVal, fVal]) <- pure (nd.instr, nd.src) | _ => Nothing
          cNd <- findNodeM ig cond
          guard (cNd.ty == TBool)
          let bothOk : Bool -> UOpId -> UOpId -> Bool
              bothOk pol p1 p2 =
                (matchGtZeroPred p1 == Just (dId, pol) && matchEqMaxPred rMaxId mId p2 == Just pol)
                || (matchGtZeroPred p2 == Just (dId, pol) && matchEqMaxPred rMaxId mId p1 == Just pol)
          case (cNd.instr, cNd.src) of
            (InstAlu AluAnd, [p1, p2]) => guard (tVal == aId && isInt32Max fVal && bothOk True p1 p2)
            (InstAlu AluOr,  [p1, p2]) => guard (fVal == aId && isInt32Max tVal && bothOk False p1 p2)
            (InstWhere, [p1, p2, fls]) =>
              case findNodeM ig fls of
                Just fn => guard (fn.ty == TBool && fn.instr == InstConst (CBool False)
                                  && tVal == aId && isInt32Max fVal && bothOk True p1 p2)
                Nothing => Nothing
            _ => Nothing)
      <|> (do (act, fb) <- matchGuardedOn dId retId
              guard (isInt32Max fb)
              (eqA, eqFb) <- matchEqMaxWhere rMaxId mId act
              guard (eqA == aId && isInt32Max eqFb))
      <|> (do (eqA, eqFb) <- matchEqMaxWhere rMaxId mId retId
              guard (isInt32Max eqFb)
              (act, fb) <- matchGuardedOn dId eqA
              guard (act == aId && isInt32Max fb))

    isLogOf : UOpId -> UOpId -> Bool
    isLogOf target u = fromMaybe False $ do
      nd <- findNodeM ig u
      pure (nd.ty == TF32 && nd.instr == InstAlu AluLog && nd.src == [target])

    isWDivSum : UOpId -> UOpId -> UOpId -> Bool
    isWDivSum wR sumR u =
      f32Bin AluFDiv u == Just (wR, sumR)
      || fromMaybe False (do
           (a, b) <- f32Bin AluFMul u
           pure ((a == wR && isF32RecipOfM ig sumR b) || (b == wR && isF32RecipOfM ig sumR a)))

    isLseCore : UOpId -> UOpId -> UOpId -> Bool
    isLseCore maxR sumR u = fromMaybe False $ do
      (a, b) <- f32Bin AluFAdd u
      pure ((a == maxR && isLogOf sumR b) || (b == maxR && isLogOf sumR a))

    isEntCore : UOpId -> UOpId -> UOpId -> Bool
    isEntCore sumR wR u = fromMaybe False $ do
      (a, b) <- f32Bin AluFAdd u
      pure ((isLogOf sumR a && isWDivSum wR sumR b) || (isLogOf sumR b && isWDivSum wR sumR a))

    matchesDirectOrGuarded : UOpId -> (UOpId -> Bool) -> (UOpId -> Bool) -> UOpId -> Bool
    matchesDirectOrGuarded sumR coreOk fbOk u =
      coreOk u || fromMaybe False (do (a, fb) <- matchGuardedOn sumR u; pure (coreOk a && fbOk fb))

    classifyStore : RegionId -> RegionNode -> UOpId -> UOpId -> UOpId -> UOpId -> UOpId -> UOpId ->
                    Maybe (MergeOutRole, Nat)
    classifyStore work root rowP maxR sumR wR argR stId = do
      stNd <- findNodeM ig stId
      guard (stNd.home == work)
      (InstStore StoreRaw, [buf, ix, val]) <- pure (stNd.instr, stNd.src) | _ => Nothing
      guard (ix == rowP)
      slot <- rootSlotM ig root Unique buf
      outP <- listNth slot params
      vNd  <- findNodeM ig val
      guard (outP.access == ParamReadWrite && (outP.ty == TLArray 1 vNd.ty || outP.ty == TArray 1 vNd.ty))
      role <-
        if vNd.ty == TInt W32 Signed then
          if matchesDirectOrGuarded sumR (== argR) (\fb => constI32M ig fb == Just (-1) || isInt32Max fb) val
            then Just MergeOutArgmax
            else Nothing
        else if vNd.ty == TF32 then
          if matchesDirectOrGuarded sumR (== maxR) isNegInf val then Just MergeOutMax
          else if matchesDirectOrGuarded sumR (isLseCore maxR sumR) isNegInf val then Just MergeOutLse
          else if matchesDirectOrGuarded sumR (isEntCore sumR wR) isPosZero val then Just MergeOutEnt
          else Nothing
        else Nothing
      pure (role, slot)

    extractOutSlots : List (MergeOutRole, Nat) -> Maybe (Nat, Nat, Nat, Nat)
    extractOutSlots pairs = do
      (_, lseI) <- find (\(r, _) => r == MergeOutLse) pairs
      (_, entI) <- find (\(r, _) => r == MergeOutEnt) pairs
      (_, maxI) <- find (\(r, _) => r == MergeOutMax) pairs
      (_, argI) <- find (\(r, _) => r == MergeOutArgmax) pairs
      pure (lseI, entI, maxI, argI)

public export
matchOnlineVocabMergeKernel : GpuKernelSpec -> IndexedGraph -> Maybe OnlineVocabMergeMatch
matchOnlineVocabMergeKernel spec ig = matchOnlineVocabMergeGraph spec.body ig spec.params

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
  guard (d.fpMode == FpAllowFmaReassoc && fpContractAllowsMma d.fpContract)
  guard (isNothing d.rowOffSlot && d.kElemsPerIter == 1)
  m   <- constInt64M ig vc.mExtent
  n   <- constInt64M ig vc.nExtent
  k   <- constInt64M ig vc.kExtent
  ldA <- constInt64M ig vc.lhsStride
  ldC <- constInt64M ig vc.outStride
  guard (m > 0 && n > 0 && k > 0 && ldA >= k && ldC > 0)
  (rhsStor, ldBNat) <- case vc.rhsStorage of
    RhsStrided tr strideNd => do
      ldB <- constInt64M ig strideNd
      guard (ldB > 0)
      let ldBN : Nat = cast ldB
      pure (CheckedRhsStrided tr ldBN, ldBN)
    RhsBlockedN bn => do
      guard (bn > 0)
      let ldB : Nat = case constInt64M ig vc.rhsStride of
                        Just v  => if v > 0 then cast v else bn
                        Nothing => bn
      pure (CheckedRhsBlockedN bn, ldB)
  kind <- case vc.form of
    FormDenseSingle => do
      guard (ldC >= n)
      case rhsStor of
        CheckedRhsStrided tr ldB => guard (ldB >= (if tr then cast k else cast n))
        CheckedRhsBlockedN _     => pure ()
      pure CkDenseSingle
    FormGateUpGeGlu upNode _ => do
      guard (ldC >= n)
      upOff <- constInt64M ig upNode
      guard (upOff >= n)
      case rhsStor of
        CheckedRhsStrided tr ldB =>
          if tr then guard (ldB >= cast k) else guard (ldB >= cast (upOff + n))
        CheckedRhsBlockedN bn =>
          guard (natMod (cast upOff) bn == 0)
      pure (CkGateUpGeGlu (cast upOff))
    FormOnlineVocabStage1 numChunksNd invT scSl mSl pSumSl pWSl pArgSl chkFma => do
      nc <- constInt64M ig numChunksNd
      guard (nc > 0 && ldC >= nc)
      case rhsStor of
        CheckedRhsStrided tr ldB => guard (ldB >= (if tr then cast k else cast n))
        CheckedRhsBlockedN _     => pure ()
      (pSumTy, Unique) <- nthList pSumSl fg.params | _ => Nothing
      (pWTy,   Unique) <- nthList pWSl   fg.params | _ => Nothing
      (pArgTy, Unique) <- nthList pArgSl fg.params | _ => Nothing
      guard (isArrayTy pSumTy && arrayElemTy pSumTy == TF32)
      guard (isArrayTy pWTy   && arrayElemTy pWTy   == TF32)
      guard (isArrayTy pArgTy && arrayElemTy pArgTy == TInt W32 Signed)
      (invTTy, _) <- nthList invT fg.params
      (scTy,   _) <- nthList scSl fg.params
      guard (invTTy == TF32 && scTy == TF32)
      case mSl of
        Nothing => pure ()
        Just ms => do
          (mTy, Borrow) <- nthList ms fg.params | _ => Nothing
          let mEl = arrayElemTy mTy
          guard (isArrayTy mTy && (mEl == TInt W8 Unsigned || mEl == TInt W32 Signed))
      let outSlots : List Nat
          outSlots = [d.outBufSlot, pSumSl, pWSl, pArgSl]
          inSlots  : List Nat
          inSlots  = d.lhs.bufSlot :: d.rhs.bufSlot :: maybe [] (\ms => [ms]) mSl
      guard (allDistinctNat outSlots && all (\o => not (elem o inSlots)) outSlots)
      pure (CkOnlineVocabStage1 (cast nc) invT scSl mSl pSumSl pWSl pArgSl chkFma)
  let hw = hwProfileForTarget target
  vs <- selectScheduleFor hw target.backend d kind rhsStor
  let sc = vs.sched
  guard (sc.sharedBytes <= target.sharedMemBytes)
  case (target.backend, sc.tileKind) of
    (BackendMetal, TileSimdgroupMma) => do
      let aEl = reprElemTy d.lhs.repr
          bEl = reprElemTy d.rhs.repr
      accPolicy <- resolveMmaAccumPolicy d.accTy d.fpContract
      guard (case accPolicy of
               AccExactF32        => True
               AccWidenedF16ToF32 => True
               AccExactF16        =>
                 kind == CkDenseSingle && aEl == TF16 && bEl == TF16
                 && d.outTy == TF16 && vc.inputRounding == InputExact)
      guard (d.outTy == TF32 || d.outTy == TF16 || d.outTy == TBF16)
      guard (d.lhs.addr == AddrDirect && d.rhs.addr == AddrDirect)
      guard (not (isPackedRepr d.lhs.repr) && not (isPackedRepr d.rhs.repr))
      guard (not (reprIsTransposed d.lhs.repr))
      guard (aEl == bEl && (aEl == TF32 || aEl == TF16 || aEl == TBF16))
      guard (case rhsStor of
               CheckedRhsStrided _ _ => True
               CheckedRhsBlockedN bn => bn > 0 && bn == sc.tileN)
      guard (case vc.inputRounding of
               InputExact  => True
               InputViaF16 => aEl == TBF16 && d.accTy == TF32)
      guard (case kind of
               CkDenseSingle                       => d.epilogue == CEpiNone
               CkGateUpGeGlu _                     => d.epilogue == CEpiGeGluHalf
               CkOnlineVocabStage1 _ _ _ _ _ _ _ _ =>
                 accPolicy == AccExactF32 && d.accTy == TF32 && d.outTy == TF32
                 && n <= int32MaxVal
                 && sc.tileM == 64 && sc.tileN == 64
                 && sc.sgM == 2 && sc.sgN == 2
                 && sc.threadsX == 128 && sc.threadsY == 1
                 && sc.tileM * 4 * 16 <= target.sharedMemBytes
                 && (case d.epilogue of
                       CEpiSoftcapOnlineVocab _ _ _ _ _ => True
                       CEpiNone                         => True
                       _                                => False))
    (BackendPTX, TileAmpereMma) => do
      -- The Ampere emitter uses 16-byte loads, tight strides, exact inputs, and FP32 output.
      guard (kind == CkDenseSingle && d.epilogue == CEpiNone)
      guard (rhsStor == CheckedRhsStrided False (cast n))
      guard (vc.inputRounding == InputExact)
      guard (d.accTy == TF32 && d.outTy == TF32)
      guard (d.lhs.addr == AddrDirect && d.rhs.addr == AddrDirect)
      guard (d.lhs.repr == ReprDense TF16 False || d.lhs.repr == ReprDense TBF16 False)
      guard (d.rhs.repr == d.lhs.repr)
      guard (ldA == k && ldBNat == cast n && ldC == n)
      guard (mod k 8 == 0 && mod n 8 == 0)
    _ => Nothing
  pure (MkCheckedContraction hw d vs (cast m) (cast n) (cast k) (cast ldA) ldBNat (cast ldC) kind rhsStor vc.inputRounding)
  where
    verifyMetalTile : (hw : HwProfile) -> (d : ContractionDesc) -> Nat -> Nat -> Nat -> Nat -> Nat ->
                      Maybe (ValidContractionSchedule hw d)
    verifyMetalTile hw d tm tn sm sn tx =
      let s0 = MkContractionSchedule tm tn 32 sm sn tx 1 False False 0 1 False TileSimdgroupMma False 0 0 0 0
          s1 = { regsPerThread := estimateContractionRegs hw d s0 } s0
          (_, decs, bytes) = estimateContractionCost hw d s1
          s2 = { estDecodeOps := decs, estBytesMoved := bytes } s1
      in case checkContractionSchedule hw d s2 of
           Right vs => Just vs
           Left _   => Nothing

    selectScheduleFor : (hw : HwProfile) -> BackendKind -> (d : ContractionDesc) ->
                        CheckedContractionKind -> CheckedRhsStorage ->
                        Maybe (ValidContractionSchedule hw d)
    selectScheduleFor hw BackendMetal d (CkOnlineVocabStage1 _ _ _ _ _ _ _ _) _ =
      -- Stage-1 online vocab partitions N in 64-col tiles across 2x2 simdgroups (128x1).
      verifyMetalTile hw d 64 64 2 2 128
    selectScheduleFor hw BackendMetal d _ (CheckedRhsBlockedN bn) =
      case selectVerifiedContractionSchedule hw d of
        Right vs =>
          if vs.sched.tileN == bn then Just vs
          else if bn == 64 then verifyMetalTile hw d 64 64 2 2 128
          else if bn == 32 then verifyMetalTile hw d 64 32 2 2 128
          else if bn == 128 then verifyMetalTile hw d 64 128 2 4 256
          else Nothing
        Left _ => Nothing
    selectScheduleFor hw _ d _ _ =
      case selectVerifiedContractionSchedule hw d of
        Right vs => Just vs
        Left _   => Nothing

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

launchSharedBytes : Nat -> Nat -> LaunchMapping -> Nat
launchSharedBytes _ _ (MapTiledMma plan) =
  case plan.kind of
    -- 4 simdgroups x tileM rows x 16B `(m, d, w, idx)` online reduction scratch.
    CkOnlineVocabStage1 _ _ _ _ _ _ _ _ => plan.sched.tileM * 4 * 16
    _                                   => plan.sched.sharedBytes
launchSharedBytes localB coopSh _ = max localB coopSh

matchCoopLaunch : HwTarget -> FnGraph -> IndexedGraph -> List GpuKernelParam -> Nat -> Nat ->
                  Maybe (LaunchMapping, Nat)
matchCoopLaunch target fg ig params coopBx wpg =
  let nLim = S (length fg.nodes)
  in case matchOnlineNormGraph fg ig params of
       Just nm =>
         case (nm.hasRows, nm.rowsNode) of
           (True, Just rNd) =>
             Just (MapGroupPerRow (resolveGridExtent ig fg.root nLim rNd) coopBx, 384)
           _ =>
             Just (MapSingleGroup coopBx, 384)
       Nothing =>
         case matchOnlineVocabGraph fg ig params of
           Just vm =>
             Just (MapGroupPerRow (resolveGridExtent ig fg.root nLim vm.rowsNode) coopBx, 384)
           Nothing =>
             case matchOnlineVocabMergeGraph fg ig params of
               Just mm =>
                 Just (MapGroupPerRow (resolveGridExtent ig fg.root nLim mm.rowsNode) coopBx, 512)
               Nothing =>
                 case matchWarpReduceGraph fg ig of
                   Just wm =>
                     let redTy   = wm.redNd.ty
                         hasSimd = tySupportsWarpSimdCombine target.backend redTy
                     in case (wm.rowParam, wm.rowsNode) of
                          (Just _, Just rNd) =>
                            -- Reject cooperative row-per-warp mapping when the backend lacks
                            -- complete cross-lane SIMD combine for `redTy`, so extraction falls
                            -- back honestly to `MapElement1D` (never serial math under warp geometry).
                            if hasSimd
                              then Just (MapWarpPerRow (resolveGridExtent ig fg.root nLim rNd) coopBx wpg, 0)
                              else Nothing
                          _ =>
                            let ext = maybe ExtentUnresolved (resolveGridExtent ig fg.root nLim) (head' wm.redNd.src)
                                shB = (if hasSimd then 32 else coopBx) * tyElemBytes redTy
                            in Just (MapGlobalReduce ext coopBx, shB)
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
                    shMem        = launchSharedBytes 0 0 launch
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
                    mCoop    = if maxD < 2 then matchCoopLaunch target fg igTmp ps coopBx wpg else Nothing
                    (launch, usesWarp, coopSh) : (LaunchMapping, Bool, Nat) =
                      case mCoop of
                        Just (lm, shB) => (lm, True, shB)
                        Nothing =>
                          case axes of
                            []           => (MapScalar, False, 0)
                            [a0]         => (MapElement1D (axisGridExtent igTmp fg.root nLim a0) coopBx, False, 0)
                            (a0 :: a1 :: _) =>
                              (MapElement2D (axisGridExtent igTmp fg.root nLim a0)
                                            (axisGridExtent igTmp fg.root nLim a1) 16 16, False, 0)
                    (rx, ry, rz) = launchGridRules launch
                    (bx, by, bz) = launchBlockDims launch
                    shMem        = launchSharedBytes localB coopSh launch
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
