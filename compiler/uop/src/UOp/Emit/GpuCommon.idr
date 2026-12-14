-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Shared GPU kernel extraction, schedule-driven tile configuration,
||| `MTLResidencySet` metadata, IEEE-754 literal codecs, and MMA /
||| cooperative reduction matchers shared by `UOp.Emit.Metal` and
||| `UOp.Emit.PTX`.
|||
||| Tile dimensions, bank-free shared-memory strides, and hardware MMA shapes
||| flow directly from `UOp.Schedule.Spec`, `UOp.Schedule.Legality`, and
||| `UOp.Proof.TensorCore` (zero scattered magic constants).
module UOp.Emit.GpuCommon

import Array.Core
import Data.Bits
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Data.So
import Data.SortedMap as SM
import Data.SortedSet as SS
import Data.String
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Request
import UOp.Proof.TensorCore
import UOp.Schedule.Contraction
import UOp.Schedule.Legality
import UOp.Schedule.Physical
import UOp.Schedule.Search
import UOp.Schedule.Spec
import UOp.TargetProofs
import UOp.Typed
import UOp.Types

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
  passing : OwnershipMode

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
  CkOnlineVocabStage1 : (numChunks, chunkCols : Nat) -> (invTempSlot : Nat) -> (softcapSlot : Nat) ->
                        (maskSlot : Maybe Nat) -> (partSumSlot : Nat) -> (partWSlot : Nat) ->
                        (partArgmaxSlot : Nat) -> (chunkAllowFma : Bool) -> CheckedContractionKind

public export
Eq CheckedContractionKind where
  CkDenseSingle   == CkDenseSingle   = True
  CkGateUpGeGlu a == CkGateUpGeGlu b = a == b
  CkOnlineVocabStage1 nc1 w1 it1 sc1 m1 ps1 pw1 pa1 f1 == CkOnlineVocabStage1 nc2 w2 it2 sc2 m2 ps2 pw2 pa2 f2 =
    nc1 == nc2 && w1 == w2 && it1 == it2 && sc1 == sc2 && m1 == m2 && ps1 == ps2 && pw1 == pw2 && pa1 == pa2 && f1 == f2
  _               == _               = False

public export
Show CheckedContractionKind where
  show CkDenseSingle         = "dense_single"
  show (CkGateUpGeGlu upOff) = "gate_up_geglu(off=" ++ show upOff ++ ")"
  show (CkOnlineVocabStage1 nc cc it sc m ps pw pa fma) =
    "online_vocab_stage1(chunks=" ++ show nc ++ ",chunkCols=" ++ show cc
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
        && a.outStride == b.outStride
        && a.kind == b.kind
        && a.rhsStorage == b.rhsStorage
        && a.inputRounding == b.inputRounding

||| Maximum 32-bit unsigned GPU grid/thread coordinate (`2^32 - 1`).
public export
maxGpuUint32 : Nat
maxGpuUint32 = 4294967295

||| A resolved launch axis is a constant or a root argument divided by the
||| group size. Empty axes are valid. Unknown axes fail during extraction.
public export
data GridAxisRule = AxisConst Nat | AxisParamDiv Nat Nat

public export
Eq GridAxisRule where
  AxisConst a        == AxisConst b        = a == b
  AxisParamDiv s1 d1 == AxisParamDiv s2 d2 = s1 == s2 && d1 == d2
  _                  == _                  = False

public export
formatGridAxisRule : GridAxisRule -> String
formatGridAxisRule (AxisConst n)       = "const:" ++ show n
formatGridAxisRule (AxisParamDiv sl d) = "param:" ++ show sl ++ ":div:" ++ show d

public export
Show GridAxisRule where
  show = formatGridAxisRule

public export
paddingOf : SM.SortedMap UOpId UOpNode -> Reduction -> Maybe FoldPadding
paddingOf nodes red =
  let getNode = \u => maybe (Left RejectNoContractionNest) Right (SM.lookup u nodes)
      bits = either (const Nothing) Just (floatOperand getNode red.seed)
  in foldPadding red bits

||| Reassociation covers one loop. Its operands and return expression stay
||| in the source region, including masks and references to earlier results.
public export
record CooperativeFold where
  constructor MkCooperativeFold
  bodyR  : RegionNode
  redId  : UOpId
  ivId   : UOpId
  red    : Reduction
  padding : FoldPadding
  0 sourceNodes : SM.SortedMap UOpId UOpNode
  0 validPadding : paddingOf sourceNodes red = Just padding

public export
record WarpReduceMatch where
  constructor MkWarpReduceMatch
  workR  : RegionNode
  reduction : CooperativeFold
  preS   : List UOpId
  postS  : List UOpId

-- Only one address family can write the result of a cooperative chain.
-- The leader owns a scalar row or all lanes partition one contiguous row.
public export
data RowWrite = LeaderStores (List UOpId) | ColumnLoop RegionNode UOpId UOpId

public export
record RowFoldPlan where
  constructor MkRowFoldPlan
  workR : RegionNode
  folds : List CooperativeFold
  output : RowWrite

public export
rowPartialCount : Nat -> Nat
rowPartialCount bx = natDiv bx 32

-- Keep the induction site with the bound it supplied. Rediscovering a
-- dimension from the enclosing region loses serial loops in the nest.
public export
record ElementAxis where
  constructor MkElementAxis
  site : UOpId
  bound : AffineBound
  width : Nat

||| The implementation and its grid are inseparable. A cooperative dispatch
||| carries the matched graph, so neither emitter can silently switch to
||| scalar code under a warp or threadgroup launch.
public export
data LaunchMapping
  = MapTiledMma CheckedContraction
  | MapGroupPerRow AffineBound Nat UOpId UOpId RowFoldPlan
  | MapSingleGroup Nat RowFoldPlan
  | MapWarpPerRow AffineBound Nat UOpId UOpId WarpReduceMatch
  | MapGlobalReduce Nat (Maybe UOpId) WarpReduceMatch
  | MapElement1D ElementAxis
  | MapElement2D ElementAxis ElementAxis
  | MapScalar

public export
launchModeName : LaunchMapping -> String
launchModeName (MapTiledMma _)        = "tiled_mma"
launchModeName (MapGroupPerRow {})    = "group_per_row"
launchModeName (MapSingleGroup {})    = "single_group"
launchModeName (MapWarpPerRow {})     = "warp_per_row"
launchModeName (MapGlobalReduce {})   = "global_reduce"
launchModeName (MapElement1D _)       = "element_1d"
launchModeName (MapElement2D _ _)     = "element_2d"
launchModeName MapScalar              = "scalar"

ruleForExtent : AffineBound -> Nat -> GridAxisRule
ruleForExtent (BoundNat n)  d = AxisConst (if n == 0 then 0 else natCeilDiv n (max 1 d))
ruleForExtent (BoundArg sl) d = AxisParamDiv sl (max 1 d)

public export
launchGridRules : LaunchMapping -> (GridAxisRule, GridAxisRule, GridAxisRule)
launchGridRules (MapTiledMma plan) =
  let gx = case plan.kind of
             CkOnlineVocabStage1 numChunks _ _ _ _ _ _ _ _ => numChunks
             _                                           => natCeilDiv plan.cols plan.sched.tileN
  in (AxisConst gx, AxisConst (natCeilDiv plan.rows plan.sched.tileM), AxisConst 1)
launchGridRules (MapGroupPerRow ext _ _ _ _)    = (ruleForExtent ext 1, AxisConst 1, AxisConst 1)
launchGridRules (MapSingleGroup {})         = (AxisConst 1, AxisConst 1, AxisConst 1)
launchGridRules (MapWarpPerRow ext wpg _ _ _) = (ruleForExtent ext wpg, AxisConst 1, AxisConst 1)
-- A single result needs one group even when the input is empty. Additional
-- groups would each produce a partial sum with no consumer to merge them.
launchGridRules (MapGlobalReduce {})        = (AxisConst 1, AxisConst 1, AxisConst 1)
launchGridRules (MapElement1D x) = (ruleForExtent x.bound x.width, AxisConst 1, AxisConst 1)
launchGridRules (MapElement2D y x) =
  (ruleForExtent x.bound x.width, ruleForExtent y.bound y.width, AxisConst 1)
launchGridRules MapScalar                   = (AxisConst 1, AxisConst 1, AxisConst 1)

public export
launchBlockDims : LaunchMapping -> (Nat, Nat, Nat)
launchBlockDims (MapTiledMma plan)      = (plan.sched.threadsX, plan.sched.threadsY, 1)
launchBlockDims (MapGroupPerRow _ bx _ _ _) = (bx, 1, 1)
launchBlockDims (MapSingleGroup bx _)   = (bx, 1, 1)
launchBlockDims (MapWarpPerRow _ wpg _ _ _) = (wpg * 32, 1, 1)
launchBlockDims (MapGlobalReduce bx _ _) = (bx, 1, 1)
launchBlockDims (MapElement1D x) = (x.width, 1, 1)
launchBlockDims (MapElement2D y x) = (x.width, y.width, 1)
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
  = ErrStorageDomain String
  | ErrMissingParam Nat
  | ErrNegativeExtent Nat Integer
  | ErrGridOverflow String Nat
  | ErrInvalidBlock Nat Nat Nat

public export
Eq LaunchError where
  ErrStorageDomain a       == ErrStorageDomain b       = a == b
  ErrMissingParam a        == ErrMissingParam b        = a == b
  ErrNegativeExtent s1 v1  == ErrNegativeExtent s2 v2  = s1 == s2 && v1 == v2
  ErrGridOverflow a1 n1    == ErrGridOverflow a2 n2    = a1 == a2 && n1 == n2
  ErrInvalidBlock x1 y1 z1 == ErrInvalidBlock x2 y2 z2 = x1 == x2 && y1 == y2 && z1 == z2
  _                        == _                        = False

public export
Show LaunchError where
  show (ErrStorageDomain msg)   = msg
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


public export
record IndexedGraph where
  constructor MkIndexedGraph
  nodeMap        : SM.SortedMap UOpId UOpNode
  argMap         : SM.SortedMap UOpId (RegionId, Nat, BlockArg)
  rgnMap         : SM.SortedMap RegionId RegionNode
  anchored       : SS.SortedSet UOpId
  views          : SM.SortedMap UOpId StridedView
  hasImplicitOut : Bool

public export
record SharedBuffer where
  constructor MkSharedBuffer
  node  : UOpId
  ty    : Ty
  count : Nat

-- Serial reductions and shifts can access more memory without changing
-- the launch grid. Keep their bounds until the scalar bindings are known.
data IndexValue = FixedIndex Integer | ScalarAt Nat
data Coordinate = Point IndexValue | Sweep IndexValue | Gather Nat Coordinate

-- A raw vector has one coordinate. An explicit view can also be
-- zero-dimensional, in which case its origin is the complete address.
data Access = VectorAt StoragePort Ty Coordinate
            | ViewAt Nat Ty (List IndexValue) (List (Coordinate, IndexValue, IndexValue))

-- Planning can emit device source without binding the data. A launch
-- requires coverage for every access inside a nonempty iteration domain.
data Footprint = OnTrips (List IndexValue) UOpId (Maybe Access)

checkFootprint : DomainEnv -> Footprint -> Either String ()
checkFootprint env (OnTrips trips u access) = do
  extents <- traverse value trips
  unless (any (<= 0) extents) $ case access of
    Nothing => Left ("unresolved GPU storage access v" ++ show u)
    Just (VectorAt port t ix) => do
      (lo, hi) <- range ix
      budget port t lo hi
    Just (ViewAt slot t starts axes) => do
      start <- sum <$> traverse value starts
      ds <- traverse project axes
      budget (AtSlot slot) t (start + sum (map fst ds)) (start + sum (map snd ds))
  where
    value : IndexValue -> Either String Integer
    value (FixedIndex n) = Right n
    value (ScalarAt i) = do
      Just n <- env.scalar i | Nothing => Left "unbound GPU coordinate"
      Right n

    range : Coordinate -> Either String (Integer, Integer)
    range (Point x) = map (\i => (i,i)) (value x)
    range (Sweep n) = map (\m => (0,m-1)) (value n)
    range (Gather slot positions) = do
      (lo, hi) <- range positions
      unless (lo >= 0 && lo <= hi) (Left "invalid GPU gather positions")
      Just keys <- env.indexBounds slot (cast lo) (S (cast hi)) | Nothing => Left "unbound GPU indices"
      Right (cast keys.low, cast keys.high)

    project : (Coordinate, IndexValue, IndexValue) -> Either String (Integer, Integer)
    project (index, extent, stride) = do
      (lo,hi) <- range index
      n <- value extent
      unless (lo >= 0 && hi < n) (Left "index outside GPU view extent")
      s <- value stride
      pure (if s < 0 then (hi*s, lo*s) else (lo*s, hi*s))

    -- Origins and products may cancel. Check the mathematical addresses
    -- before allowing the device to evaluate the low 64 bits.
    budget : StoragePort -> Ty -> Integer -> Integer -> Either String ()
    budget port t lo hi = when (hi >= lo) $ do
      unless (lo >= 0) (Left "negative GPU backing index")
      checkSpan env port "GPU backing" t (S (cast hi))

data LaunchStorage
  = ArrayDomains ArrayFootprint
  | ProductDomains VerifiedContraction DenseBounds ProductColumns
  | DirectDomains (List (Nat, Ty, StorageDomain)) (List Footprint)

||| Bind an entire allocation at its origin. A view supplies its own
||| element offset. Repeated identities must name the same read-only data.
public export
data LaunchArg : Type where
  IntArg : Width -> Signedness -> Integer -> LaunchArg
  ScalarArg : Ty -> LaunchArg
  BufferArg : (allocation : Nat) -> ParamAccess -> Ty -> (bytes : Nat) -> LaunchArg
  IndexArg : (allocation : Nat) -> Vector n Nat -> LaunchArg

bufferLayout : LaunchArg -> Maybe (Nat, ParamAccess, Ty, Nat)
bufferLayout (BufferArg key access t bytes) = Just (key, access, t, bytes)
bufferLayout (IndexArg key xs) =
  let [<len] = shape xs
  in Just (key, ParamReadOnly, TLArray 1 (TInt W64 Signed), 8 * len)
bufferLayout _ = Nothing

-- The snapshot stays tied to the allocation. Before submission, prove the
-- whole index window fits once, including the last row's terminal offset.
data Snapshot : Type where
  Indices : Vector n Nat -> Snapshot

observe : Snapshot -> Nat -> Nat -> Either String IndexBounds
observe (Indices xs) start endExclusive = do
  let [<len] = shape xs
  Left present <- pure (choose (start < endExclusive)) | _ => Left "empty GPU index window"
  Left fits <- pure (choose (endExclusive < S len)) | _ => Left "outside GPU index backing"
  let 0 lo = ltOpReflectsLT start endExclusive present
      0 hi = fromLteSucc (ltOpReflectsLT endExclusive (S len) fits)
      first = index1 xs (natToFinLT start {prf = transitive lo hi})
      0 stop = trans (plusCommutative (S start) (minus endExclusive (S start)))
                     (plusMinusLte (S start) endExclusive lo)
      bounds = loop xs (S start) (minus endExclusive (S start))
                    (replace {p = \m => LTE m len} (sym stop) hi) (Observed first first True)
  if bounds.high <= 0x7FFFFFFFFFFFFFFF then Right bounds else Left "GPU index exceeds signed i64"
  where
    loop : Vector n Nat -> (i, left : Nat) -> (0 fits : LTE (i + left) n) -> IndexBounds -> IndexBounds
    loop _ _ Z _ b = b
    loop v i (S left) fits b =
      let 0 next = replace {p = \m => LTE m n} (sym (plusSuccRightSucc i left)) fits
          0 inside : LT i n
          inside = transitive (lteAddRight (S i)) next
          x = index1 v (natToFinLT i {prf = inside})
      in loop v (S i) left next (Observed (min b.low x) (max b.high x) (b.nondecreasing && x >= b.high))

-- Other borrowed slots may refer to one immutable payload by identity and layout.
Backings : Type
Backings = SM.SortedMap Nat ((OwnershipMode, Ty, Nat), Maybe Snapshot)

-- The implicit scalar result is the last writable binding, exactly as
-- in both shader signatures. No scalar argument can stand for a buffer.
bindings : List GpuKernelParam -> List LaunchArg -> Either String DomainEnv
bindings ps args = do
  storage <- validate SM.empty ps args
  pure (Domains scalar require (indices storage))
  where
    validate : Backings -> List GpuKernelParam -> List LaunchArg -> Either String Backings
    validate seen [] [] = Right seen
    validate seen (p :: rest) (a :: more) = do
      let mismatch = "incorrect launch argument " ++ p.name
      case a of
        IntArg w s i => do
          unless (p.ty == TInt w s && interpBits w s i == i) (Left mismatch)
          validate seen rest more
        ScalarArg t => case t of
          TInt _ _ => Left mismatch
          _ => if t == p.ty && isGpuScalarTy t then validate seen rest more else Left mismatch
        _ => do
          Just (key, access, ty, bytes) <- pure (bufferLayout a) | Nothing => Left mismatch
          unless (isArrayTy ty && p.ty == ty && p.access == access && bytes <= 0x7FFFFFFFFFFFFFFF) (Left mismatch)
          let layout = (p.passing, arrayElemTy ty, bytes)
          previous <- case SM.lookup key seen of
            Nothing => Right Nothing
            Just (other, facts) => do
              unless (p.passing == Borrow && layout == other) (Left ("conflicting backing for " ++ p.name))
              Right facts
          observed <- case a of
            IndexArg _ xs => do
              unless (isNothing previous) (Left ("duplicate index payload for " ++ p.name))
              Right (Just (Indices xs))
            _ => Right previous
          validate (SM.insert key (layout, observed) seen) rest more
    validate _ _ _ = Left "incorrect GPU binding count"

    scalar : Nat -> Either String (Maybe Integer)
    scalar slot = case nthList slot args of
      Just (IntArg _ _ i) => Right (Just i)
      _ => Left ("missing GPU integer argument " ++ show slot)

    require : StoragePort -> Nat -> Either String ()
    require (ScratchBytes bytes) need = unless (need <= bytes) (Left "GPU scratch buffer too small")
    require (AtSlot slot) need = case nthList slot args >>= bufferLayout of
      Just (_, _, _, bytes) => unless (need <= bytes) (Left ("buffer too small at slot " ++ show slot))
      _ => Left ("missing GPU buffer " ++ show slot)
    require ResultBuffers need =
      traverse_ (\case BufferArg _ ParamReadWrite _ b => unless (need <= b) (Left "output buffer too small")
                       _ => Right ()) args

    indices : Backings -> Nat -> Nat -> Nat -> Either String (Maybe IndexBounds)
    indices storage slot start endExclusive = do
      Just (key, _, _, _) <- pure (nthList slot args >>= bufferLayout) | Nothing => Left "missing index buffer"
      Just (_, Just snapshot) <- pure (SM.lookup key storage)
        | _ => Left ("missing index snapshot at slot " ++ show slot)
      Just <$> observe snapshot start endExclusive

||| Extraction owns the constructor. In particular one cannot pair the
||| checked launch of one function with the body or bindings of another.
export
data GpuKernelSpec = MkGpuKernelSpec HwId FnGraph IndexedGraph (List GpuKernelParam)
                                     (LaunchMapping, LaunchStorage) (List SharedBuffer) Nat

||| A serial fold length or a strided origin is absent from the grid.
||| Resolve the planned domains with the actual arguments of this dispatch.
export
evalLaunchGrid : GpuKernelSpec -> List LaunchArg -> Either LaunchError DispatchGrid
evalLaunchGrid (MkGpuKernelSpec _ fg ig ps (lm, storage) _ _) args =
  let (bx, by, bz) = launchBlockDims lm
      (rx, ry, rz) = launchGridRules lm
  in if bx == 0 || by == 0 || bz == 0
       then Left (ErrInvalidBlock bx by bz)
       else do
         let out = MkGpuKernelParam "out_result" (TLArray 1 fg.retTy) ParamReadWrite Unique
         Right env <- pure (bindings (if ig.hasImplicitOut then ps ++ [out] else ps) args)
           | Left msg => Left (ErrStorageDomain msg)
         gx <- evalAxis "x" rx
         gy <- evalAxis "y" ry
         gz <- evalAxis "z" rz
         if gx == 0 || gy == 0 || gz == 0
           then Right DispatchEmpty
           else do
             checkThreads "x" gx bx
             checkThreads "y" gy by
             checkThreads "z" gz bz
             Right () <- pure (check env storage) | Left msg => Left (ErrStorageDomain msg)
             Right (DispatchRun gx gy gz bx by bz)
  where
    check : DomainEnv -> LaunchStorage -> Either String ()
    check env storage = do
      when ig.hasImplicitOut (env.requireBytes (AtSlot (length ps)) (deviceStride fg.retTy))
      case storage of
        ArrayDomains access => checkStorage env access
        ProductDomains vc bounds shape => checkProduct env vc bounds shape
        DirectDomains writes accesses => do
          traverse_ (\(i,t,s) => checkDomain env (AtSlot i) "output" t s) writes
          traverse_ (checkFootprint env) accesses

    maxI : Integer
    maxI = cast maxGpuUint32

    evalAxis : String -> GridAxisRule -> Either LaunchError Nat
    evalAxis _  (AxisConst n)  = Right n
    evalAxis ax (AxisParamDiv sl d) =
      case nthList sl args of
        Just (IntArg _ _ v) =>
          if v < 0 then Left (ErrNegativeExtent sl v)
          else if v == 0 then Right 0
          else if v > maxI then Left (ErrGridOverflow ax (cast v))
          else Right (natCeilDiv (cast v) (max 1 d))
        _ => Left (ErrMissingParam sl)

    checkThreads : String -> Nat -> Nat -> Either LaunchError ()
    checkThreads ax g b =
      let tot : Integer = cast g * cast b
      in if tot > maxI
           then Left (ErrGridOverflow ax (cast tot))
           else Right ()

export
(.profile) : GpuKernelSpec -> HwId
(.profile) (MkGpuKernelSpec hw _ _ _ _ _ _) = hw

export
(.body) : GpuKernelSpec -> FnGraph
(.body) (MkGpuKernelSpec _ fg _ _ _ _ _) = fg

export
indexKernel : GpuKernelSpec -> IndexedGraph
indexKernel (MkGpuKernelSpec _ _ ig _ _ _ _) = ig

export
(.params) : GpuKernelSpec -> List GpuKernelParam
(.params) (MkGpuKernelSpec _ _ _ ps _ _ _) = ps

export
(.launch) : GpuKernelSpec -> LaunchMapping
(.launch) (MkGpuKernelSpec _ _ _ _ (lm, _) _ _) = lm

export
(.buffers) : GpuKernelSpec -> List SharedBuffer
(.buffers) (MkGpuKernelSpec _ _ _ _ _ bs _) = bs

export
(.sharedMemBytes) : GpuKernelSpec -> Nat
(.sharedMemBytes) (MkGpuKernelSpec _ _ _ _ _ _ bytes) = bytes

public export
sanitizeKernelName : String -> String
sanitizeKernelName raw =
  let cs = map fixChar (unpack raw)
  in case cs of
       []       => "idris_kernel"
       (c :: _) => if isDigit c then "k_" ++ pack cs else pack cs
  where
    fixChar : Char -> Char
    fixChar c = if isAlphaNum c || c == '_' then c else '_'

export
(.name) : GpuKernelSpec -> String
(.name) spec = sanitizeKernelName spec.body.fnName

-- Symbol sanitization can merge distinct source names. Check the final
-- names once while collecting kernels in source order for either target.
export
emitKernelBatch : (GpuKernelSpec -> Either String a) -> List GpuKernelSpec -> Either String (List a)
emitKernelBatch emit = go SS.empty []
  where
    go : SS.SortedSet String -> List a -> List GpuKernelSpec -> Either String (List a)
    go _ acc [] = Right (reverse acc)
    go seen acc (k :: ks) =
      if SS.contains k.name seen then Left ("duplicate GPU kernel name " ++ k.name)
      else do
        result <- emit k
        go (SS.insert k.name seen) (result :: acc) ks

export
(.contraction) : GpuKernelSpec -> Maybe CheckedContraction
(.contraction) spec = case spec.launch of
  MapTiledMma c => Just c
  _ => Nothing

export
(.usesTensorMma) : GpuKernelSpec -> Bool
(.usesTensorMma) spec = isJust spec.contraction

export
(.usesWarpReduce) : GpuKernelSpec -> Bool
(.usesWarpReduce) spec = case spec.launch of
  MapGroupPerRow {} => True
  MapSingleGroup {} => True
  MapWarpPerRow {} => True
  MapGlobalReduce {} => True
  _ => False

-- Static manifest columns accompany the full rule, including parameter slots.
staticGridDim : GridAxisRule -> Nat
staticGridDim (AxisConst n)      = n
staticGridDim (AxisParamDiv _ _) = 0

export
(.gridX) : GpuKernelSpec -> Nat
(.gridX) spec = staticGridDim (fst (launchGridRules spec.launch))

export
(.gridY) : GpuKernelSpec -> Nat
(.gridY) spec = staticGridDim (fst (snd (launchGridRules spec.launch)))

export
(.gridZ) : GpuKernelSpec -> Nat
(.gridZ) spec = staticGridDim (snd (snd (launchGridRules spec.launch)))

export
(.blockX) : GpuKernelSpec -> Nat
(.blockX) spec = fst (launchBlockDims spec.launch)

export
(.blockY) : GpuKernelSpec -> Nat
(.blockY) spec = fst (snd (launchBlockDims spec.launch))

export
(.blockZ) : GpuKernelSpec -> Nat
(.blockZ) spec = snd (snd (launchBlockDims spec.launch))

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

-- 4. Pure Indexed Graph, DAG Utilities, and Kernel Matchers

public export
findNodeM : IndexedGraph -> UOpId -> Maybe UOpNode
findNodeM ig u = SM.lookup u ig.nodeMap

public export
findRgnM : IndexedGraph -> RegionId -> Maybe RegionNode
findRgnM ig r = SM.lookup r ig.rgnMap

public export
findValueTyM : IndexedGraph -> UOpId -> Maybe Ty
findValueTyM ig u = case findNodeM ig u of
  Just n => Just n.ty
  Nothing => do
    (_, _, a) <- SM.lookup u ig.argMap
    pure a.argTy

export
valueTyM : IndexedGraph -> UOpId -> Either String Ty
valueTyM ig u = maybe (Left ("missing GPU value v" ++ show u)) Right (findValueTyM ig u)

public export
data GpuSite = BindLabel RegionNode | EmitBinding UOpNode

export
gpuBinding : IndexedGraph -> UOpId -> Either String GpuSite
gpuBinding ig sid = maybe (Left ("missing GPU statement v" ++ show sid))
                         (Right . EmitBinding) (findNodeM ig sid)

export
gpuSpine : IndexedGraph -> RegionNode -> Either String (List GpuSite)
gpuSpine ig r = orderedSpine r >>= traverse resolve
  where
    resolve : SpineItem -> Either String GpuSite
    resolve (Execute sid) = gpuBinding ig sid
    resolve (Declare rid) = do
      Just child <- pure (findRgnM ig rid) | Nothing => Left "missing GPU label"
      unless (child.parent == Just r.rgnId && isLabelKind child.kind)
             (Left "invalid GPU label declaration")
      pure (BindLabel child)

-- A switch owns each destination once, even if several keys reach it.
-- The default body already handles every explicit edge to that label.
export
gpuArms : List (Integer, RegionId) -> RegionId -> List (RegionId, List Integer)
gpuArms arms def = SM.toList (foldr add SM.empty arms)
  where
    add : (Integer, RegionId) -> SM.SortedMap RegionId (List Integer) ->
          SM.SortedMap RegionId (List Integer)
    add (key, r) m = if r == def then m else SM.insert r (key :: fromMaybe [] (SM.lookup r m)) m

-- Keep argument positions, including repeated sources. Both targets must
-- read the entire old state before any destination receives a new value.
public export
record GpuJump where
  constructor MkGpuJump
  transfer : TransferClass
  moves    : List (BlockArg, UOpId)

-- A sibling arm or a later statement cannot provide a value to this
-- continuation. Persistent sets keep a declaration snapshot in O(1).
public export
PendingJoin : Type
PendingJoin = (RegionId, SS.SortedSet UOpId)

export
gpuJump : IndexedGraph -> RegionNode -> List RegionId -> List PendingJoin ->
          RegionId -> List UOpId -> Either String GpuJump
gpuJump ig source loops joins dest actuals = do
  Just target <- pure (findRgnM ig dest) | Nothing => Left "jump to missing region"
  Just kind <- pure (transferClass source.rgnId loops target)
    | Nothing => Left "jump outside active loop or owner"
  case kind of
    EnterJoin => unless (any ((== dest) . fst) joins) (Left "jump to invisible join")
    EnterLoop => unless (any ((== dest) . snd) source.decls) (Left "undeclared loop entry")
    RepeatLoop => Right ()
  moves <- pair target.args actuals
  pure (MkGpuJump kind moves)
  where
    pair : List BlockArg -> List UOpId -> Either String (List (BlockArg, UOpId))
    pair [] [] = Right []
    pair (a :: ps) (v :: vs) = do
      unless (findValueTyM ig v == Just a.argTy) (Left ("jump argument type mismatch at v" ++ show v))
      ((a, v) ::) <$> pair ps vs
    pair _ _ = Left "jump argument count mismatch"

public export
data ElementDim = ElementX | ElementY

public export
data ThreadIndex = BindGlobal ElementDim | BindLocal ElementDim | BindWarp

public export
data RangeBinding = PerThread ThreadIndex | BindSeqLoop Bool

-- The verifier binds one borrowed signed i64 for both kinds of index body.
induction : GpuKernelSpec -> RegionId -> Either String UOpId
induction spec body =
  maybe (Left ("missing induction variable in r" ++ show body)) Right
        (findRgnM (indexKernel spec) body >>= singleInduction)

export
plannedReduction : GpuKernelSpec -> UOpNode -> Either String (Reduction, UOpId)
plannedReduction spec n = do
  Just red <- pure (viewReduction n) | _ => Left "malformed reduction"
  pure (red, !(induction spec red.bodyId))

export
plannedRange : GpuKernelSpec -> UOpNode -> Either String (RangeBinding, UOpId, RegionId, UOpId)
plannedRange spec n = do
  (InstRange axis body, [ext]) <- pure (n.instr, n.src) | _ => Left "range requires one extent"
  iv <- induction spec body
  binding <- case axis of
    AxisLoop => Right (BindSeqLoop False)
    AxisUnroll => Right (BindSeqLoop True)
    AxisGlobal => PerThread . BindGlobal <$> dim spec.launch
    AxisLocal => PerThread . BindLocal <$> dim spec.launch
    AxisWarp => do
      ElementX <- dim spec.launch | _ => Left "warp axis must be innermost"
      Right (PerThread BindWarp)
    _ => Left ("unsupported range axis " ++ axisKindName axis)
  pure (binding, ext, body, iv)
  where
    dim : LaunchMapping -> Either String ElementDim
    dim mapping =
      let missing = Left ("unplanned parallel range v" ++ show n.nodeId)
          column = \x => if n.nodeId == x.site then Right ElementX else missing
      in case mapping of
        MapElement1D x => column x
        MapElement2D y x => if n.nodeId == y.site then Right ElementY else column x
        _ => missing

public export
rootParamIdM : IndexedGraph -> RegionId -> Nat -> Maybe UOpId
rootParamIdM ig rootR slot = do
  r <- findRgnM ig rootR
  map (.argId) (listNth slot r.args)

public export
hasAluInRgn : IndexedGraph -> List UOpNode -> RegionId -> AluOp -> Bool
hasAluInRgn _ nodes rid aop =
  any (\n => n.home == rid && n.instr == InstAlu aop) nodes

public export
hasAluAnywhere : List UOpNode -> AluOp -> Bool
hasAluAnywhere nodes aop = any (\n => n.instr == InstAlu aop) nodes

-- The inventory need not be topological. Resolve each parent once and
-- keep the shared view descriptors for planning and both emitters.
indexViews : IndexedGraph -> List UOpNode -> Maybe (SM.SortedMap UOpId StridedView)
indexViews ig nodes = foldlM (visit nodes) SM.empty nodes
  where
    visit : List UOpNode -> SM.SortedMap UOpId StridedView -> UOpNode ->
            Maybe (SM.SortedMap UOpId StridedView)
    visit [] _ _ = Nothing
    visit (_ :: rest) seen n = case n.instr of
      InstArrayView r => do
        Nothing <- pure (SM.lookup n.nodeId seen) | Just _ => Just seen
        u <- head' n.src
        parents <- case findNodeM ig u of
          Just p => visit rest seen p
          Nothing => pure seen
        Right view <- pure (viewLayout (SM.lookup u parents) r n.src) | Left _ => Nothing
        pure (SM.insert n.nodeId view parents)
      _ => pure seen

export
gpuView : IndexedGraph -> UOpId -> Either String StridedView
gpuView ig id = maybe (Left "missing GPU view") Right (SM.lookup id ig.views)

-- A read and its view have ordered definitions. They share the scalar
-- expression emitter, but only floating recipes can be demanded early.
export
gpuExpression : UOpNode -> Bool
gpuExpression n = case n.instr of
  InstArrayView _ => True
  InstArrayIndex => True
  _ => opRole n.op == RolePure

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

||| Preserve zero while rejecting an unresolvable grid axis.
export
resolveGridExtent : IndexedGraph -> RegionId -> Nat -> UOpId -> Maybe AffineBound
resolveGridExtent _  _     Z       _ = Nothing
resolveGridExtent ig rootR (S lim) u = do
  Just nd <- pure (findNodeM ig u)
    | Nothing => do
        (owner, slot, arg) <- SM.lookup u ig.argMap
        guard (owner == rootR)
        TInt _ _ <- pure arg.argTy | _ => Nothing
        pure (BoundArg slot)
  case (nd.instr, nd.src) of
    (InstConst (CBits w s raw), []) => literal w s raw
    (InstCast CastNumWiden, [src]) => resolveGridExtent ig rootR lim src
    (InstCast op, [src]) => do
      TInt w1 s1 <- findValueTyM ig src | _ => Nothing
      TInt w2 s2 <- pure nd.ty | _ => Nothing
      case op of
        CastZExt => guard (s1 == Unsigned) *> resolveGridExtent ig rootR lim src
        CastSExt => guard (s1 == Signed) *> resolveGridExtent ig rootR lim src
        CastBitcast => do
          guard (w1 == w2 && (s1 == s2 || w2 == W64))
          case map (.instr) (findNodeM ig src) of
            Just (InstConst (CBits w _ raw)) => literal w s2 raw
            _ => resolveGridExtent ig rootR lim src
        _ => Nothing
    _ => Nothing
  where
    literal : Width -> Signedness -> Integer -> Maybe AffineBound
    literal w s raw = do
      let v = interpBits w s raw
      guard (v >= 0)
      Just (BoundNat (cast v))

int32MaxVal : Integer
int32MaxVal = 2147483647

allDistinctNat : List Nat -> Bool
allDistinctNat []        = True
allDistinctNat (x :: xs) = not (elem x xs) && allDistinctNat xs

rootSlotM : IndexedGraph -> RegionNode -> OwnershipMode -> UOpId -> Maybe Nat
rootSlotM ig root mode u = do
  (home, slot, arg) <- SM.lookup u ig.argMap
  guard (home == root.rgnId && arg.argMode == mode)
  pure slot

-- A parallel output needs a single partition. Two different indices
-- into the same buffer could alias across invocations.
record OutputWrites where
  constructor Writes
  slot : Nat
  element : Ty
  common : Maybe UOpId

-- The grid need not cover a serial reduction or a leader's stores.
-- Retain the actual coordinates of every unpartitioned access.
footprints : FnGraph -> IndexedGraph -> RegionNode -> List SharedBuffer ->
             SM.SortedMap Nat OutputWrites -> LaunchMapping -> Bool -> List Footprint
footprints fg ig root scratch written launch partitioned =
  mapMaybe (plan (foldl count SM.empty fg.nodes)) fg.nodes
  where
    count : SM.SortedMap RegionId UOpId -> UOpNode -> SM.SortedMap RegionId UOpId
    count acc n = case (n.instr, n.src) of
      (InstRange _ rid, [e]) => SM.insert rid e acc
      (InstReduce _ rid, [e, _]) => SM.insert rid e acc
      _ => acc

    value : UOpId -> Maybe IndexValue
    value u = case constI64InMap ig.nodeMap u of
      Just n => Just (FixedIndex n)
      Nothing => do
        (rid, slot, _) <- SM.lookup u ig.argMap
        guard (rid == fg.root)
        pure (ScalarAt slot)

    trips : SM.SortedMap RegionId UOpId -> List RegionNode -> RegionId -> List IndexValue
    trips counts [] _ = []
    trips counts (_ :: rest) rid =
      let outer = maybe [] (trips counts rest) (findRgnM ig rid >>= parent)
      in maybe outer (:: outer) (SM.lookup rid counts >>= value)

    coord : SM.SortedMap RegionId UOpId -> UOpId -> Maybe Coordinate
    coord counts = follow fg.nodes
      where
        follow : List UOpNode -> UOpId -> Maybe Coordinate
        follow [] _ = Nothing
        follow (_ :: rest) u = case SM.lookup u ig.argMap of
          Just (rid, _, _) => if rid == fg.root then Point <$> value u
                              else Sweep <$> (SM.lookup rid counts >>= value)
          _ => case findNodeM ig u of
            Just (MkUOpNode _ _ (TInt W64 Signed) _ [src, pos] InstLoad) =>
              [| Gather (rootSlotM ig root Borrow src) (follow rest pos) |]
            _ => Point <$> value u

    immutable : SM.SortedMap RegionId UOpId -> UOpId -> List UOpId -> Maybe Access
    immutable counts buf ix = do
      let view = SM.lookup buf ig.views
      Right (Address raw off origins terms) <- pure (indexAddress view buf ix) | Left _ => Nothing
      slot <- rootSlotM ig root Borrow raw
      TArray _ t <- findValueTyM ig raw | _ => Nothing
      case view of
        Nothing => VectorAt (AtSlot slot) t <$> coord counts off
        Just v => do
          starts <- traverse value (off :: origins)
          axes <- traverse (\(e,i,s) => [| (,,) (coord counts i) (value e) (value s) |]) (zip v.extents terms)
          pure (ViewAt slot t starts axes)

    linear : SM.SortedMap RegionId UOpId -> UOpId -> UOpId -> Maybe Access
    linear counts buf ix = do
      c <- coord counts ix
      case find (\b => b.node == buf) scratch of
        Just b => pure (VectorAt (ScratchBytes (b.count * deviceStride b.ty)) b.ty c)
        Nothing => do
          slot <- rootSlotM ig root Borrow buf <|> rootSlotM ig root Unique buf
          TLArray 1 t <- findValueTyM ig buf | _ => Nothing
          -- An in-place load in a parallel kernel must use the caller's
          -- own cell. Distinct bindings are separated at launch.
          case (launch, SM.lookup slot written) of
            (MapScalar, _) => pure ()
            (_, Just w) => guard (w.common == Just ix)
            _ => pure ()
          pure (VectorAt (AtSlot slot) t c)

    plan : SM.SortedMap RegionId UOpId -> UOpNode -> Maybe Footprint
    plan counts n = case (n.instr, n.src) of
      (InstArrayIndex, buf :: ix) => need (immutable counts buf ix)
      (InstLoad, [buf, ix]) => need (linear counts buf ix)
      (InstStore, [buf, ix, _]) =>
        if partitioned && isJust (rootSlotM ig root Unique buf) then Nothing
        else need (linear counts buf ix)
      _ => Nothing
      where
        need : Maybe Access -> Maybe Footprint
        need = Just . OnTrips (trips counts fg.regions n.home) n.nodeId

matchExtentM : IndexedGraph -> RegionNode -> UOpId -> Maybe ()
matchExtentM ig root u = do
  guard (findValueTyM ig u == Just (TInt W64 Signed))
  case constI64InMap ig.nodeMap u of
    Just c  => guard (c >= 0)
    Nothing => map (const ()) (rootSlotM ig root Borrow u)

columnAddress : IndexedGraph -> Maybe UOpId -> UOpId -> UOpId -> UOpId -> Bool
columnAddress _ Nothing _ col ix = ix == col
columnAddress ig (Just row) width col ix = denseIndex ig.nodeMap row width col ix

-- A lane may duplicate a prelude or stripe a loop only over immutable
-- inputs. The postlude runs once and owns exactly the row it writes.
readOnlyStep : IndexedGraph -> RegionNode -> RegionId -> UOpId -> Maybe ()
readOnlyStep ig root rid u = do
  n <- findNodeM ig u
  guard (n.home == rid)
  case (n.instr, n.src) of
    (InstLoad, [buf, _]) => map (const ()) (rootSlotM ig root Borrow buf)
    (InstArrayView _, _) => borrowed u
    (InstArrayIndex, buf :: _) => borrowed buf
    _ => guard (opRole n.op == RolePure)
  where
    borrowed : UOpId -> Maybe ()
    borrowed buf = rootSlotM ig root Borrow (maybe buf (.base) (SM.lookup buf ig.views)) $> ()

rowPost : IndexedGraph -> RegionNode -> RegionId -> (UOpId -> Bool) -> UOpId -> Maybe ()
rowPost ig root rid owns u = do
  n <- findNodeM ig u
  case (n.instr, n.src) of
    (InstStore, [buf, ix, _]) => do
      guard (n.home == rid && owns ix)
      map (const ()) (rootSlotM ig root Unique buf)
    _ => readOnlyStep ig root rid u

-- Both levels of the tree can have idle lanes. Carry the evidence
-- authorizing their padding all the way to the backend.
admitFold : IndexedGraph -> RegionNode -> UOpId -> UOpId -> Reduction -> Maybe CooperativeFold
admitFold ig body owner iv red with (paddingOf ig.nodeMap red) proof valid
  admitFold ig body owner iv red | Nothing = Nothing
  admitFold ig body owner iv red | Just pad = Just (MkCooperativeFold body owner iv red pad ig.nodeMap valid)

matchFold : IndexedGraph -> RegionNode -> RegionId -> UOpNode -> Maybe CooperativeFold
matchFold ig root work n = do
  red <- viewReduction n
  guard (n.home == work)
  body <- findRgnM ig red.bodyId
  guard (body.kind == RgnReduceBody && body.parent == Just work)
  iv <- singleInduction body
  valueTy <- returnedValue ig.nodeMap body >>= findValueTyM ig
  guard (valueTy == red.accTy)
  _ <- traverse (readOnlyStep ig root red.bodyId) body.stmts
  admitFold ig body n.nodeId iv red

matchWarpReduceGraph : FnGraph -> IndexedGraph -> RegionNode -> RegionNode ->
                       Maybe UOpId -> Maybe WarpReduceMatch
matchWarpReduceGraph fg ig root work row = do
  [red] <- pure (filter (\n => n.op == OpReduce) fg.nodes) | _ => Nothing
  reduction <- matchFold ig root work.rgnId red
  let (before, rest) = break (== red.nodeId) work.stmts
  (_ :: after) <- pure rest | _ => Nothing
  _ <- traverse (readOnlyStep ig root work.rgnId) before
  _ <- traverse (rowPost ig root work.rgnId (maybe (const True) (==) row)) after
  pure (MkWarpReduceMatch work reduction before after)

-- Every lane reads immutable inputs. A single trailing loop may distribute
-- its stores across lanes only when the pitch is independent of the row.
matchRowWrite : IndexedGraph -> RegionNode -> RegionId -> Maybe UOpId ->
                List UOpNode -> Maybe RowWrite
matchRowWrite ig root wid row nodes = case nodes of
  [n] => case n.instr of
    InstRange axis bid => do
      guard (n.home == wid && (axis == AxisLoop || axis == AxisUnroll ||
               (isNothing row && (axis == AxisGlobal || axis == AxisLocal))))
      [width] <- pure n.src | _ => Nothing
      matchExtentM ig root width
      body <- findRgnM ig bid
      guard (body.kind == RgnRangeBody && body.parent == Just wid)
      guard (unitReturn ig.nodeMap body)
      col <- singleInduction body
      stores <- traverse (findNodeM ig) body.stmts
      guard (any (\s => s.op == OpStore) stores)
      _ <- traverse (rowPost ig root bid (columnAddress ig row width col)) body.stmts
      pure (ColumnLoop body col width)
    _ => leader
  _ => leader
  where
    leader : Maybe RowWrite
    leader = do
      guard (any (\s => s.op == OpStore) nodes)
      let post = map (.nodeId) nodes
      _ <- traverse (rowPost ig root wid (maybe (const True) (==) row)) post
      pure (LeaderStores post)

-- The original bodies consume earlier results in order. Every group
-- member sees the combined result before advancing to the next loop.
matchMetalGroup : FnGraph -> IndexedGraph -> Nat -> Maybe LaunchMapping
matchMetalGroup fg ig bx = do
  -- Each SIMD group reads every partial, including the last group.
  guard (bx > 0 && natMod bx 32 == 0 && rowPartialCount bx <= 32)
  root <- findRgnM ig fg.root
  guard (fg.retTy == TUnit && root.kind == RgnFnBody && isNothing root.parent)
  guard (unitReturn ig.nodeMap root)
  case root.stmts of
    [sid] => do
      rng <- findNodeM ig sid
      (InstRange AxisGlobal wid, [rows]) <- pure (rng.instr, rng.src) | _ => Nothing
      guard (rng.home == fg.root)
      matchExtentM ig root rows
      work <- findRgnM ig wid
      guard (work.kind == RgnRangeBody && work.parent == Just fg.root)
      guard (unitReturn ig.nodeMap work)
      row <- singleInduction work
      plan <- chain root work (Just row)
      ext <- resolveGridExtent ig fg.root (S (length fg.nodes)) rows
      pure (MapGroupPerRow ext bx row rows plan)
    _ => MapSingleGroup bx <$> chain root root Nothing
  where
    chain : RegionNode -> RegionNode -> Maybe UOpId -> Maybe RowFoldPlan
    chain root work row = do
      nodes <- traverse (findNodeM ig) work.stmts
      let (reds, post) = span (\n => n.op == OpReduce) nodes
      guard (length reds >= 2)
      folds <- traverse (matchFold ig root work.rgnId) reds
      guard (all (\f => tyElemBytes f.red.accTy == 4 && tySupportsWarpSimdCombine BackendMetal f.red.accTy) folds)
      write <- matchRowWrite ig root work.rgnId row post
      let outer = if isJust row then [root, work] else [root]
          last = case write of LeaderStores _ => []; ColumnLoop r _ _ => [r]
          regions = outer ++ map (.bodyR) folds ++ last
          ids = map (.rgnId) regions
          covered = foldl (\s, r => foldl (flip SS.insert) s (r.term :: r.stmts)) SS.empty regions
      guard (length fg.regions == length ids && allDistinctNat ids)
      guard (all (\n => opRole n.op == RolePure || SS.contains n.nodeId covered) fg.nodes)
      pure (MkRowFoldPlan work folds write)

fitsOutput : (Nat, Ty, StorageDomain) -> Maybe ()
fitsOutput (i,ty,shape) = do
  Right () <- pure (checkDomain planning (AtSlot i) "output" ty shape) | Left _ => Nothing
  pure ()

-- A cooperative launch changes the mapping from threads to outputs. Only
-- select it when the emitter implements the whole operation and the graph
-- licenses reordering. A store alone says nothing about disjointness.
scheduledContraction : HwTarget -> VerifiedKernel -> IndexedGraph -> Maybe CheckedContraction
scheduledContraction target kernel ig = do
  let ProductForm vc 0 _ = kernelForm kernel | _ => Nothing
  let fg = kernel.graph
      d = vc.desc
  (_, Unique) <- nthList d.outBufSlot fg.params | _ => Nothing
  guard (fpContractAllowsMma d.fpContract)
  guard (isNothing d.rowOffSlot)
  m   <- constI64InMap ig.nodeMap vc.mExtent
  n   <- constI64InMap ig.nodeMap vc.nExtent
  k   <- constI64InMap ig.nodeMap vc.kExtent
  ldA <- constI64InMap ig.nodeMap vc.lhsStride
  ldC <- constI64InMap ig.nodeMap vc.outStride
  guard (m > 0 && n > 0 && k > 0 && ldA >= k && ldC > 0)
  rhsStor <- case vc.rhsStorage of
    RhsStrided tr strideNd => do
      ldB <- constI64InMap ig.nodeMap strideNd
      guard (ldB > 0)
      pure (CheckedRhsStrided tr (cast ldB))
    RhsBlockedN bn => do
      guard (bn > 0)
      pure (CheckedRhsBlockedN bn)
  kind <- case vc.form of
    FormDenseSingle => do
      case rhsStor of
        CheckedRhsStrided tr ldB => guard (ldB >= (if tr then cast k else cast n))
        CheckedRhsBlockedN _     => pure ()
      pure CkDenseSingle
    FormGateUpGeGlu upNode _ => do
      upOff <- constI64InMap ig.nodeMap upNode
      guard (upOff >= n)
      case rhsStor of
        CheckedRhsStrided tr ldB =>
          if tr then guard (ldB >= cast k) else guard (ldB >= cast (upOff + n))
        CheckedRhsBlockedN bn =>
          guard (natMod (cast upOff) bn == 0)
      pure (CkGateUpGeGlu (cast upOff))
    FormOnlineVocabStage1 numChunksNd chunkColsNd invT scSl _ mask pSumSl pWSl pArgSl chkFma => do
      nc <- constI64InMap ig.nodeMap numChunksNd
      cc <- constI64InMap ig.nodeMap chunkColsNd
      guard (nc <= cast maxGpuUint32 && ldC == nc)
      case rhsStor of
        CheckedRhsStrided tr ldB => guard (ldB >= (if tr then cast k else cast n))
        CheckedRhsBlockedN _     => pure ()
      pure (CkOnlineVocabStage1 (cast nc) (cast cc) invT scSl (map fst mask) pSumSl pWSl pArgSl chkFma)
  let cols = case kind of
        CkOnlineVocabStage1 nc _ _ _ _ _ _ _ _ => nc
        _ => cast n
  Right part <- pure (rowPartition (BoundNat (cast m)) (BoundNat cols) (BoundNat (cast ldC)))
    | Left _ => Nothing
  let hw = hwProfileForTarget target
      blockN = case rhsStor of CheckedRhsBlockedN width => Just width; _ => Nothing
  Right vs <- pure (selectVerifiedContractionSchedule {blockN} hw d) | Left _ => Nothing
  -- Product verification already proves homogeneous direct loads, the
  -- conversion chain and every epilogue store. Check target limits here.
  let sc = vs.sched
      aEl = reprElemTy d.lhs.repr
  case (target.backend, sc.tileKind) of
    (BackendMetal, TileSimdgroupMma) => do
      accPolicy <- resolveMmaAccumPolicy d.accTy d.fpContract
      guard (case accPolicy of
               AccExactF32        => True
               AccWidenedF16ToF32 => True
               AccExactF16        =>
                 kind == CkDenseSingle && aEl == TF16
                 && d.outTy == TF16 && vc.inputRounding == InputExact)
      guard (d.outTy == TF32 || d.outTy == TF16 || d.outTy == TBF16)
      guard (aEl == TF32 || aEl == TF16 || aEl == TBF16)
      guard (case kind of
               CkOnlineVocabStage1 {} =>
                 accPolicy == AccExactF32 && d.accTy == TF32 && d.outTy == TF32
                 && n <= int32MaxVal
                 && sc.tileM == 64 && sc.tileN == 64
                 && sc.sgM == 2 && sc.sgN == 2
                 && sc.threadsX == 128 && sc.threadsY == 1
               _ => True)
    (BackendPTX, TileAmpereMma) => do
      -- The Ampere emitter uses 16-byte loads, tight strides, exact inputs, and FP32 output.
      guard (kind == CkDenseSingle)
      guard (rhsStor == CheckedRhsStrided False (cast n))
      guard (vc.inputRounding == InputExact)
      guard (d.accTy == TF32 && d.outTy == TF32)
      guard (aEl == TF16 || aEl == TBF16)
      guard (ldA == k && ldC == n)
      guard (mod k 8 == 0 && mod n 8 == 0)
    _ => Nothing
  pure (MkCheckedContraction hw d vs (cast m) (cast n) (cast k) (cast ldA) (cast ldC) kind rhsStor vc.inputRounding)

-- Loop and unroll axes run inside a thread. Counting them as grid axes
-- makes multiple threads execute the same stores.
isLaunchAxis : UOpNode -> Bool
isLaunchAxis n = case n.instr of
  InstRange AxisGlobal _ => True
  InstRange AxisLocal _ => True
  InstRange AxisWarp _ => True
  _ => False

launchSharedBytes : HwTarget -> LaunchMapping -> Nat
launchSharedBytes _ (MapTiledMma plan) = plan.sched.sharedBytes
launchSharedBytes _ (MapGroupPerRow _ bx _ _ _) = rowPartialCount bx * 4
launchSharedBytes _ (MapSingleGroup bx _) = rowPartialCount bx * 4
launchSharedBytes target (MapGlobalReduce bx _ wm) =
  case target.backend of
    BackendPTX => alignUpNat (natDiv bx target.warpWidth * tyElemBytes wm.reduction.red.accTy) 16
    _ => (if tySupportsWarpSimdCombine BackendMetal wm.reduction.red.accTy then 32 else bx) * tyElemBytes wm.reduction.red.accTy
launchSharedBytes _ _ = 0

matchWarpLaunch : HwTarget -> FnGraph -> IndexedGraph -> Nat -> Maybe LaunchMapping
matchWarpLaunch target fg ig bx = do
  root <- findRgnM ig fg.root
  guard (root.kind == RgnFnBody && isNothing root.parent)
  case root.stmts of
    [sid] => do
      s <- findNodeM ig sid
      case (s.instr, s.src) of
        (InstRange AxisGlobal bodyId, [rows]) => do
          guard (fg.retTy == TUnit && length fg.regions == 3)
          guard (unitReturn ig.nodeMap root)
          matchExtentM ig root rows
          work <- findRgnM ig bodyId
          guard (work.kind == RgnRangeBody && work.parent == Just fg.root)
          guard (unitReturn ig.nodeMap work)
          rp <- singleInduction work
          wm <- matchWarpReduceGraph fg ig root work (Just rp)
          guard (tySupportsWarpSimdCombine target.backend wm.reduction.red.accTy)
          ext <- resolveGridExtent ig fg.root (S (length fg.nodes)) rows
          pure (MapWarpPerRow ext (natDiv bx target.warpWidth) rp rows wm)
        _ => single root
    _ => single root
  where
    single : RegionNode -> Maybe LaunchMapping
    single root = do
      guard (length fg.regions == 2)
      wm <- matchWarpReduceGraph fg ig root root Nothing
      guard (target.backend == BackendMetal || tySupportsWarpSimdCombine target.backend wm.reduction.red.accTy)
      out <- if ig.hasImplicitOut
                then map Just (returnedValue ig.nodeMap root)
                else guard (unitReturn ig.nodeMap root) $> Nothing
      pure (MapGlobalReduce bx out wm)

onePerRow : AffineBound -> OutputWrites -> (Nat, Ty, StorageDomain)
onePerRow count write = (write.slot, write.element, rectangle count (BoundNat 1) (BoundNat 1))

outputDomain : FnGraph -> IndexedGraph -> AffineBound -> AffineBound -> OutputIndex -> Maybe StorageDomain
outputDomain fg ig rows cols (PitchedIndex r p c) = do
  Right pitch <- pure (affineBound fg p) | Left _ => Nothing
  pure (Pitched rows cols pitch !(shift r) !(shift c))
  where
    -- The index matcher only admits constants and root scalar arguments.
    shift : Maybe UOpId -> Maybe AffineBound
    shift Nothing = Just (BoundNat 0)
    shift (Just u) = resolveGridExtent ig fg.root 1 u
outputDomain _ _ rows cols (InterleavedIndex b) = Just (Interleaved rows cols b)

-- Unique separates bindings, not threads. Check the actual destinations
-- even when no specialized product matched. Different indices into one
-- output could alias across invocations despite passing individually.
checkRows : FnGraph -> IndexedGraph -> List OutputWrites -> UOpNode -> UOpNode -> Maybe (List (Nat, Ty, StorageDomain))
checkRows fg ig writes a b = do
  (InstRange _ outer, [m]) <- pure (a.instr, a.src) | _ => Nothing
  (InstRange _ inner, [n]) <- pure (b.instr, b.src) | _ => Nothing
  guard (b.home == outer && a.home == fg.root)
  i <- findRgnM ig outer >>= singleInduction
  j <- findRgnM ig inner >>= singleInduction
  Right rows <- pure (affineBound fg m) | Left _ => Nothing
  Right cols <- pure (affineBound fg n) | Left _ => Nothing
  if (isLaunchAxis a && rows == BoundNat 0) || (isLaunchAxis b && cols == BoundNat 0)
    then pure []
    else traverse (partition inner i j n rows cols) writes
  where
    partition : RegionId -> UOpId -> UOpId -> UOpId -> AffineBound -> AffineBound ->
                OutputWrites -> Maybe (Nat, Ty, StorageDomain)
    partition inner i j n rows cols write = do
      ix <- write.common
      -- One output can hold a scalar per launched index while another
      -- gets a row. Only a serial axis may be absent from an address.
      if ix == i && not (isLaunchAxis b) then Just (onePerRow rows write)
        else if ix == j && not (isLaunchAxis a) then Just (onePerRow cols write)
        else do
          layout <- outputIndex ig.nodeMap ig.rgnMap (S (length fg.regions)) fg.root inner i j n ix
          pure (write.slot, write.element, !(outputDomain fg ig rows cols layout))

-- A local index is only unique inside one block. A warp index is unique
-- only within one warp. Dynamic local extents need a proved upper bound.
elementLaunch : FnGraph -> IndexedGraph -> List OutputWrites -> Nat -> Maybe (LaunchMapping, List (Nat, Ty, StorageDomain))
elementLaunch fg ig writes bx = do
  ranked <- traverse rank (filter (\n => n.op == OpRange) fg.nodes)
  let ranges = map snd (sortBy (comparing fst) ranked)
  case filter isLaunchAxis ranges of
    [] => Just (MapScalar, [])
    [a] => do
      let width = case a.instr of InstRange AxisWarp _ => 32; _ => bx
      ext <- extent width a
      -- A serial inner loop owns a row. A lone index owns its own slot
      -- in each external output. Neither condition constrains reads.
      shapes <- case (ranges, writes) of
        (_, []) => pure []
        (x :: y :: _, _) => do
          guard (isLaunchAxis x || isLaunchAxis y)
          checkRows fg ig writes x y
        _ => do
          InstRange _ body <- pure a.instr | _ => Nothing
          i <- findRgnM ig body >>= singleInduction
          guard (all (\w => w.common == Just i) writes)
          pure (map (onePerRow ext) writes)
      pure (MapElement1D (MkElementAxis a.nodeId ext width), shapes)
    [a, b] => do
      shapes <- checkRows fg ig writes a b
      r <- extent 16 a
      c <- extent 16 b
      pure (MapElement2D (MkElementAxis a.nodeId r 16) (MkElementAxis b.nodeId c 16), shapes)
    _ => Nothing
  where
    rank : UOpNode -> Maybe (Nat, UOpNode)
    rank n = go (S (length fg.regions)) n.home 0
      where
        go : Nat -> RegionId -> Nat -> Maybe (Nat, UOpNode)
        go Z _ _ = Nothing
        go (S k) cur depth = do
          rn <- findRgnM ig cur
          guard (rn.kind /= RgnReduceBody || not (isLaunchAxis n))
          case rn.parent of
            Nothing => pure (depth, n)
            Just p => go k p (if rn.kind == RgnRangeBody then S depth else depth)

    extent : Nat -> UOpNode -> Maybe AffineBound
    extent width n = do
      [u] <- pure n.src | _ => Nothing
      ext <- resolveGridExtent ig fg.root (S (length fg.nodes)) u
      case (n.instr, ext) of
        (InstRange AxisGlobal _, _) => Just ext
        (InstRange AxisLocal _, BoundNat k) => guard (k <= width) $> ext
        (InstRange AxisWarp _, BoundNat k) => guard (width == 32 && k <= width) $> ext
        _ => Nothing

-- The two reads may share storage. Unique destinations, including all
-- partials, were established separately by writeSlots and the matcher.
productStorage : FnGraph -> IndexedGraph -> LaunchMapping -> VerifiedContraction ->
                 Either ContractionReject DenseBounds -> Maybe LaunchStorage
productStorage fg ig launch vc direct = do
  let bound = resolveGridExtent ig fg.root (S (length fg.nodes))
      borrowed = \i => do (t, Borrow) <- nthList i fg.params | _ => Nothing
                          pure (i, arrayElemTy t)
  _ <- borrowed vc.desc.lhs.bufSlot
  _ <- borrowed vc.desc.rhs.bufSlot
  -- The verified single-product form already checked these same bounds
  -- during classification. Rebind the dynamic operands only at launch.
  Left _ <- pure direct | Right b => pure (ProductDomains vc b SameWidth)
  bounds <- [| MkDenseBounds (bound vc.mExtent) (bound vc.nExtent) (bound vc.kExtent)
                             (bound vc.lhsStride) (bound vc.rhsStride) (bound vc.outStride) |]
  columns <- case vc.form of
    FormDenseSingle => Just SameWidth
    FormGateUpGeGlu offset _ => SecondSlice <$> bound offset
    FormOnlineVocabStage1 count width _ _ rhs mask _ _ _ _ => do
      -- Tiled vocabulary emission clips both the tile and mask read.
      -- Element launches evaluate the original graph, including padding.
      let actual = case launch of
            MapTiledMma _ => const LogicalColumns
            _ => id
      maskBinding <- traverse (\(i,r) => do (_, t) <- borrowed i
                                            pure (i, t, actual r)) mask
      [| Partials (bound count) (bound width) (pure (actual rhs)) (pure maskBinding) |]
  Right () <- pure (checkProduct planning vc bounds columns)
    | Left _ => Nothing
  pure (ProductDomains vc bounds columns)

public export
extractGpuKernelFromFn : VerifiedKernel -> Maybe GpuKernelSpec
extractGpuKernelFromFn kernel = do
  let target = kernelTarget kernel
      fg = kernel.graph
  let hw = hwProfileForTarget target
  guard (hw.isGpu && hw.warpWidth == 32)
  guard (targetKey target == targetKey (hwTargetOf hw.hwId))
  let base = MkIndexedGraph
        (foldl (\m, n => SM.insert n.nodeId n m) SM.empty fg.nodes)
        (indexArgs fg.regions)
        (foldl (\m, r => SM.insert r.rgnId r m) SM.empty fg.regions)
        (foldl (\s, r => foldl (flip SS.insert) s r.stmts) SS.empty fg.regions)
        SM.empty
        (fg.retTy /= TUnit)
  views <- indexViews base fg.nodes
  let indexed = { views := views } base
  root <- findRgnM indexed fg.root
  written <- writeSlots indexed root SM.empty fg.nodes
  let ps = mkParams 0 written fg.params
      width = min hw.maxThreadsPerGroup (8 * hw.warpWidth)
  guard (not (indexed.hasImplicitOut && any isOutputParam ps))
  bs <- traverse (buffer indexed) (filter (\n => n.op == OpAlloc) fg.nodes)
  let destinations = SM.values written
  -- Cooperative plans consume straight-line spans without a label stack.
  let special = do
        guard (all (null . (.decls)) fg.regions)
        (MapTiledMma <$> scheduledContraction target kernel indexed)
          <|> (guard (target.backend == BackendMetal) *> matchMetalGroup fg indexed width)
          <|> matchWarpLaunch target fg indexed width
  (lm, domains) <- case special of
    Nothing => elementLaunch fg indexed destinations width
    Just mapping => do
      shapes <- cooperative fg destinations mapping
      pure (mapping, shapes)
  -- The mapping identifies independent axes. The checked domains prove
  -- row separation and backing spans once the actual pitches are bound.
  storage <- case kernelForm kernel of
    ArrayForm op => pure (ArrayDomains op.storage)
    ProductForm vc _ direct => productStorage fg indexed lm vc direct
    OtherForm _ => do
      traverse_ fitsOutput domains
      pure (DirectDomains domains (footprints fg indexed root bs written lm (not (isNil domains))))
  let (x, y, z) = launchBlockDims lm
      bytes = launchSharedBytes target lm + sum (map (\b => alignUpNat (b.count * deviceStride b.ty) 16) bs)
  guard (x * y * z <= hw.maxThreadsPerGroup && bytes <= hw.maxSharedBytes)
  pure (MkGpuKernelSpec hw.hwId fg indexed ps (lm, storage) bs bytes)
  where
    -- Only a per-row launch constrains a leader to write its own row.
    -- A cooperative column loop always owns a contiguous rectangle.
    cooperative : FnGraph -> List OutputWrites -> LaunchMapping -> Maybe (List (Nat, Ty, StorageDomain))
    cooperative fg writes lm = case lm of
      MapGroupPerRow m _ _ _ plan => case plan.output of
        LeaderStores _ => pure (map (onePerRow m) writes)
        ColumnLoop _ _ width => columns m width
      MapWarpPerRow m _ _ _ _ => pure (map (onePerRow m) writes)
      MapSingleGroup _ plan => case plan.output of
        ColumnLoop _ _ width => columns (BoundNat 1) width
        LeaderStores _ => pure []
      _ => pure []
      where
        columns : AffineBound -> UOpId -> Maybe (List (Nat, Ty, StorageDomain))
        columns m width = do
          Right n <- pure (affineBound fg width) | Left _ => Nothing
          pure (map (\w => (w.slot, w.element, rectangle m n n)) writes)

    buffer : IndexedGraph -> UOpNode -> Maybe SharedBuffer
    buffer ig n = do
      [u] <- pure n.src | _ => Nothing
      count <- constI64InMap ig.nodeMap u
      guard (isArrayTy n.ty && count > 0)
      pure (MkSharedBuffer n.nodeId (arrayElemTy n.ty) (cast count))

    -- Checked stores write a linear buffer. Immutable array views are
    -- read-only. Only kernel-local scratch has no external binding.
    writeSlots : IndexedGraph -> RegionNode -> SM.SortedMap Nat OutputWrites -> List UOpNode ->
                 Maybe (SM.SortedMap Nat OutputWrites)
    writeSlots _ _ acc [] = Just acc
    writeSlots ig root acc (n :: ns) = case n.instr of
      InstStore => do
        [buf, ix, _] <- pure n.src | _ => Nothing
        case map (.instr) (findNodeM ig buf) of
          Just (InstAlloc _) => writeSlots ig root acc ns
          _ => do
            slot <- rootSlotM ig root Unique buf
            ty <- findValueTyM ig buf
            let site = case SM.lookup slot acc of
                  Nothing => Writes slot (arrayElemTy ty) (Just ix)
                  Just w => if w.common == Just ix then w else { common := Nothing } w
            writeSlots ig root (SM.insert slot site acc) ns
      _ => writeSlots ig root acc ns

    mkParams : Nat -> SM.SortedMap Nat OutputWrites -> List (Ty, OwnershipMode) -> List GpuKernelParam
    mkParams _ _ [] = []
    mkParams i wr ((t, mode) :: rest) =
      let acc = if isArrayTy t && isJust (SM.lookup i wr) then ParamReadWrite else ParamReadOnly
      in MkGpuKernelParam ("p" ++ show i) t acc mode :: mkParams (S i) wr rest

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

||| Materialize recipes where their operands are demanded. Only that
||| path is known to satisfy facts such as a nonzero integer divisor.
export
demandGpu : FnGraph -> IndexedGraph -> (st -> UOpId -> Bool) ->
            (UOpNode -> st -> Either String st) -> List UOpId -> st -> Either String st
demandGpu fg ig ready = foldRecipes fg.nodes recipe ready missing
  where
    recipe : UOpId -> Maybe UOpNode
    recipe u = if SS.contains u ig.anchored then Nothing else findNodeM ig u

    missing : UOpId -> String
    missing u = "GPU operand v" ++ show u ++ " unavailable at demand"
