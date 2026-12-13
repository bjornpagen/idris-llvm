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

||| The implementation and its grid are inseparable. A cooperative dispatch
||| carries the matched graph, so neither emitter can silently switch to
||| scalar code under a warp or threadgroup launch.
public export
data LaunchMapping
  = MapTiledMma CheckedContraction
  | MapGroupPerRow GridExtent Nat UOpId UOpId RowFoldPlan
  | MapSingleGroup Nat RowFoldPlan
  | MapWarpPerRow GridExtent Nat UOpId UOpId WarpReduceMatch
  | MapGlobalReduce Nat (Maybe UOpId) WarpReduceMatch
  | MapElement1D GridExtent Nat
  | MapElement2D GridExtent GridExtent Nat Nat
  | MapScalar

public export
launchModeName : LaunchMapping -> String
launchModeName (MapTiledMma _)        = "tiled_mma"
launchModeName (MapGroupPerRow {})    = "group_per_row"
launchModeName (MapSingleGroup {})    = "single_group"
launchModeName (MapWarpPerRow {})     = "warp_per_row"
launchModeName (MapGlobalReduce {})   = "global_reduce"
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
             CkOnlineVocabStage1 numChunks _ _ _ _ _ _ _ _ => numChunks
             _                                           => natCeilDiv plan.cols plan.sched.tileN
  in (AxisConst gx, AxisConst (natCeilDiv plan.rows plan.sched.tileM), AxisConst 1)
launchGridRules (MapGroupPerRow ext _ _ _ _)    = (ruleForExtent ext 1, AxisConst 1, AxisConst 1)
launchGridRules (MapSingleGroup {})         = (AxisConst 1, AxisConst 1, AxisConst 1)
launchGridRules (MapWarpPerRow ext wpg _ _ _) = (ruleForExtent ext wpg, AxisConst 1, AxisConst 1)
-- A single result needs one group even when the input is empty. Additional
-- groups would each produce a partial sum with no consumer to merge them.
launchGridRules (MapGlobalReduce {})        = (AxisConst 1, AxisConst 1, AxisConst 1)
launchGridRules (MapElement1D ext bx)       = (ruleForExtent ext (max 1 bx), AxisConst 1, AxisConst 1)
launchGridRules (MapElement2D rExt cExt bx by) =
  (ruleForExtent cExt (max 1 bx), ruleForExtent rExt (max 1 by), AxisConst 1)
launchGridRules MapScalar                   = (AxisConst 1, AxisConst 1, AxisConst 1)

public export
launchBlockDims : LaunchMapping -> (Nat, Nat, Nat)
launchBlockDims (MapTiledMma plan)      = (plan.sched.threadsX, plan.sched.threadsY, 1)
launchBlockDims (MapGroupPerRow _ bx _ _ _) = (bx, 1, 1)
launchBlockDims (MapSingleGroup bx _)   = (bx, 1, 1)
launchBlockDims (MapWarpPerRow _ wpg _ _ _) = (wpg * 32, 1, 1)
launchBlockDims (MapGlobalReduce bx _ _) = (bx, 1, 1)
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
record IndexedGraph where
  constructor MkIndexedGraph
  nodeMap        : SM.SortedMap UOpId UOpNode
  rgnMap         : SM.SortedMap RegionId RegionNode
  anchored       : SS.SortedSet UOpId
  hasImplicitOut : Bool
  use2D          : Bool

public export
record SharedBuffer where
  constructor MkSharedBuffer
  node  : UOpId
  ty    : Ty
  count : Nat

||| Extraction owns the constructor. In particular one cannot pair the
||| checked launch of one function with the body or bindings of another.
export
data GpuKernelSpec = MkGpuKernelSpec HwId FnGraph IndexedGraph (List GpuKernelParam)
                                     LaunchMapping (List SharedBuffer) Nat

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
(.launch) (MkGpuKernelSpec _ _ _ _ lm _ _) = lm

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
staticGridDim AxisUnresolved     = 0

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

columnAddress : IndexedGraph -> Maybe UOpId -> UOpId -> UOpId -> UOpId -> Bool
columnAddress _ Nothing _ col ix = ix == col
columnAddress ig (Just rowP) colsNd colP ix = fromMaybe False $ do
  addN <- findNodeM ig ix
  (InstAlu AluAdd, [a, b]) <- pure (addN.instr, addN.src) | _ => Nothing
  mulId <- if a == colP then Just b else if b == colP then Just a else Nothing
  mulN <- findNodeM ig mulId
  (InstAlu AluMul, [x, y]) <- pure (mulN.instr, mulN.src) | _ => Nothing
  guard (addN.ty == TInt W64 Signed && mulN.ty == addN.ty)
  pure ((x == rowP && sameExtentM ig y colsNd) || (y == rowP && sameExtentM ig x colsNd))

-- A lane may duplicate a prelude or stripe a loop only over immutable
-- inputs. The postlude runs once and owns exactly the row it writes.
readOnlyStep : IndexedGraph -> RegionNode -> RegionId -> UOpId -> Maybe ()
readOnlyStep ig root rid u = do
  n <- findNodeM ig u
  guard (n.home == rid)
  case (n.instr, n.src) of
    (InstLoad LoadBorrow, [buf, _]) => map (const ()) (rootSlotM ig root Borrow buf)
    _ => guard (isPureScalarOp n.op)

rowPost : IndexedGraph -> RegionNode -> RegionId -> (UOpId -> Bool) -> UOpId -> Maybe ()
rowPost ig root rid owns u = do
  n <- findNodeM ig u
  case (n.instr, n.src) of
    (InstStore StoreRaw, [buf, ix, _]) => do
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
  iv <- loopIndexM ig body
  value <- retValOfM ig body >>= findNodeM ig
  guard (value.ty == red.accTy)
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
      matchUnitReturnM ig body
      col <- loopIndexM ig body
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
  matchUnitReturnM ig root
  case root.stmts of
    [sid] => do
      rng <- findNodeM ig sid
      (InstRange AxisGlobal wid, [rows]) <- pure (rng.instr, rng.src) | _ => Nothing
      guard (rng.home == fg.root)
      matchExtentM ig root rows
      work <- findRgnM ig wid
      guard (work.kind == RgnRangeBody && work.parent == Just fg.root)
      matchUnitReturnM ig work
      row <- loopIndexM ig work
      plan <- chain root work (Just row)
      let ext = resolveGridExtent ig fg.root (S (length fg.nodes)) rows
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
          covered = foldl (\s, r => foldl (flip SS.insert) s (r.term :: r.params ++ r.stmts)) SS.empty regions
      guard (length fg.regions == length ids && allDistinctNat ids)
      guard (all (\n => isPureScalarOp n.op || SS.contains n.nodeId covered) fg.nodes)
      pure (MkRowFoldPlan work folds write)

-- Partitioning proves disjoint logical rows. The physical byte span must
-- also fit the address arithmetic for the element type being stored.
outputSpan : Ty -> AffineBound -> AffineBound -> AffineBound -> Nat -> Nat -> Maybe ()
outputSpan ty rows cols pitch step offset = do
  Right () <- pure (checkSpan "output" ty rows cols pitch step offset) | Left _ => Nothing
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
  m   <- constInt64M ig vc.mExtent
  n   <- constInt64M ig vc.nExtent
  k   <- constInt64M ig vc.kExtent
  ldA <- constInt64M ig vc.lhsStride
  ldC <- constInt64M ig vc.outStride
  guard (m > 0 && n > 0 && k > 0 && ldA >= k && ldC > 0)
  rhsStor <- case vc.rhsStorage of
    RhsStrided tr strideNd => do
      ldB <- constInt64M ig strideNd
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
      upOff <- constInt64M ig upNode
      guard (upOff >= n)
      case rhsStor of
        CheckedRhsStrided tr ldB =>
          if tr then guard (ldB >= cast k) else guard (ldB >= cast (upOff + n))
        CheckedRhsBlockedN bn =>
          guard (natMod (cast upOff) bn == 0)
      pure (CkGateUpGeGlu (cast upOff))
    FormOnlineVocabStage1 numChunksNd chunkColsNd invT scSl mSl pSumSl pWSl pArgSl chkFma => do
      nc <- constInt64M ig numChunksNd
      cc <- constInt64M ig chunkColsNd
      guard (nc <= cast maxGpuUint32 && ldC == nc)
      case rhsStor of
        CheckedRhsStrided tr ldB => guard (ldB >= (if tr then cast k else cast n))
        CheckedRhsBlockedN _     => pure ()
      pure (CkOnlineVocabStage1 (cast nc) (cast cc) invT scSl mSl pSumSl pWSl pArgSl chkFma)
  let cols = case kind of
        CkOnlineVocabStage1 nc _ _ _ _ _ _ _ _ => nc
        _ => cast n
  Right part <- pure (rowPartition (BoundNat (cast m)) (BoundNat cols) (BoundNat (cast ldC)))
    | Left _ => Nothing
  outputSpan d.outTy part.rows part.cols part.pitch 1 0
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
          matchUnitReturnM ig root
          matchExtentM ig root rows
          work <- findRgnM ig bodyId
          guard (work.kind == RgnRangeBody && work.parent == Just fg.root)
          matchUnitReturnM ig work
          rp <- loopIndexM ig work
          wm <- matchWarpReduceGraph fg ig root work (Just rp)
          guard (tySupportsWarpSimdCombine target.backend wm.reduction.red.accTy)
          let ext = resolveGridExtent ig fg.root (S (length fg.nodes)) rows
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
                then map Just (retValOfM ig root)
                else matchUnitReturnM ig root $> Nothing
      pure (MapGlobalReduce bx out wm)

-- Keep one entry per binding. Repeated stores to the same address have a
-- common index, while distinct addresses need a joint separation proof.
record OutputWrites where
  constructor Writes
  element : Ty
  common : Maybe UOpId

onePerRow : AffineBound -> OutputWrites -> Maybe ()
onePerRow count write = outputSpan write.element count (BoundNat 1) (BoundNat 1) 1 0

checkOutput : FnGraph -> IndexedGraph -> Ty -> AffineBound -> AffineBound -> OutputIndex -> Maybe ()
checkOutput fg ig ty rows cols (PitchedIndex r p c) = do
  Right pitch <- pure (affineBound fg p) | Left _ => Nothing
  Right part <- pure (rowPartition rows cols pitch) | Left _ => Nothing
  -- A valid binding has nonnegative origin. Even when an argument sets
  -- that origin, the distance between the first and last store must fit.
  let origin = case (part.pitch, shift r, shift c) of
        (BoundNat stride, Just i, Just j) => i * stride + j
        _ => 0
  outputSpan ty part.rows part.cols part.pitch 1 origin
  where
    -- The index matcher admits positive constants and root scalar arguments.
    shift : Maybe UOpId -> Maybe Nat
    shift Nothing = Just 0
    shift (Just u) = map cast (constInt64M ig u)
checkOutput _ _ ty (BoundNat (S i)) (BoundNat n) (InterleavedIndex b) =
  -- Division by b recovers the tile and column, the remainder its lane.
  -- The final tile may only be occupied through lane i % b.
  outputSpan ty (BoundNat (S (natDiv i b))) (BoundNat n) (BoundNat (n * b)) b (natMod i b)
checkOutput _ _ _ _ _ (InterleavedIndex _) = pure ()

-- Unique separates bindings, not threads. Check the actual destinations
-- even when no specialized product matched. Different indices into one
-- output could alias across invocations despite passing individually.
checkRows : FnGraph -> IndexedGraph -> List OutputWrites -> UOpNode -> UOpNode -> Maybe ()
checkRows fg ig writes a b = do
  (InstRange _ outer, [m]) <- pure (a.instr, a.src) | _ => Nothing
  (InstRange _ inner, [n]) <- pure (b.instr, b.src) | _ => Nothing
  guard (b.home == outer && a.home == fg.root)
  i <- findRgnM ig outer >>= loopIndexM ig
  j <- findRgnM ig inner >>= loopIndexM ig
  Right rows <- pure (affineBound fg m) | Left _ => Nothing
  Right cols <- pure (affineBound fg n) | Left _ => Nothing
  if (isLaunchAxis a && rows == BoundNat 0) || (isLaunchAxis b && cols == BoundNat 0)
    then pure ()
    else traverse_ (partition inner i j n rows cols) writes
  where
    partition : RegionId -> UOpId -> UOpId -> UOpId -> AffineBound -> AffineBound ->
                OutputWrites -> Maybe ()
    partition inner i j n rows cols write = do
      ix <- write.common
      -- One output can hold a scalar per launched index while another
      -- gets a row. Only a serial axis may be absent from an address.
      if ix == i && not (isLaunchAxis b) then onePerRow rows write
        else if ix == j && not (isLaunchAxis a) then onePerRow cols write
        else do
          layout <- outputIndex ig.nodeMap ig.rgnMap (S (length fg.regions)) fg.root inner i j n ix
          checkOutput fg ig write.element rows cols layout

-- A local index is only unique inside one block. A warp index is unique
-- only within one warp. Dynamic local extents need a proved upper bound.
elementLaunch : FnGraph -> IndexedGraph -> List OutputWrites -> Nat -> Maybe LaunchMapping
elementLaunch fg ig writes bx =
  let ranges = sortBy (comparing (rangeDepthM ig (S (length fg.regions)) . (.home)))
                      (filter (\n => n.op == OpRange) fg.nodes)
  in case filter isLaunchAxis ranges of
    [] => Just MapScalar
    [a] => do
      let width = case a.instr of InstRange AxisWarp _ => 32; _ => bx
      ext <- extent width a
      -- A serial inner loop owns a row. A lone index owns its own slot
      -- in each external output. Neither condition constrains reads.
      case (ranges, writes) of
        (_, []) => pure ()
        (x :: y :: _, _) => do
          guard (isLaunchAxis x || isLaunchAxis y)
          checkRows fg ig writes x y
        _ => do
          InstRange _ body <- pure a.instr | _ => Nothing
          i <- findRgnM ig body >>= loopIndexM ig
          guard (all (\w => w.common == Just i) writes)
          case ext of
            ExtentConst k => traverse_ (onePerRow (BoundNat k)) writes
            _ => pure ()
      pure (MapElement1D ext width)
    [a, b] => do
      checkRows fg ig writes a b
      r <- extent 16 a
      c <- extent 16 b
      pure (MapElement2D r c 16 16)
    _ => Nothing
  where
    extent : Nat -> UOpNode -> Maybe GridExtent
    extent width n = do
      [u] <- pure n.src | _ => Nothing
      let ext = resolveGridExtent ig fg.root (S (length fg.nodes)) u
      case (n.instr, ext) of
        (_, ExtentUnresolved) => Nothing
        (InstRange AxisGlobal _, _) => Just ext
        (InstRange AxisLocal _, ExtentConst k) => guard (k <= width) $> ext
        (InstRange AxisWarp _, ExtentConst k) => guard (width == 32 && k <= width) $> ext
        _ => Nothing

public export
extractGpuKernelFromFn : VerifiedKernel -> Maybe GpuKernelSpec
extractGpuKernelFromFn kernel = do
  let target = kernelTarget kernel
      fg = kernel.graph
  let hw = hwProfileForTarget target
  guard (hw.isGpu && hw.warpWidth == 32)
  guard (targetKey target == targetKey (hwTargetOf hw.hwId))
  guard (any (\n => (n.flags .&. nfGpuKernel) /= 0 || n.op == OpRange || n.op == OpReduce) fg.nodes)
  let indexed = MkIndexedGraph
        (foldl (\m, n => SM.insert n.nodeId n m) SM.empty fg.nodes)
        (foldl (\m, r => SM.insert r.rgnId r m) SM.empty fg.regions)
        (foldl (\s, r => foldl (flip SS.insert) s r.stmts) SS.empty fg.regions)
        (fg.retTy /= TUnit) False
  root <- findRgnM indexed fg.root
  written <- writeSlots indexed root SM.empty fg.nodes
  let ps = mkParams 0 written fg.params
      width = min hw.maxThreadsPerGroup (8 * hw.warpWidth)
  guard (not (indexed.hasImplicitOut && any isOutputParam ps))
  bs <- traverse (buffer indexed) (filter (\n => n.op == OpAlloc) fg.nodes)
  lm <- (MapTiledMma <$> scheduledContraction target kernel indexed)
        <|> (guard (target.backend == BackendMetal) *> matchMetalGroup fg indexed width)
        <|> matchWarpLaunch target fg indexed width
        <|> elementLaunch fg indexed (SM.values written) width
  -- A cooperative column loop bypasses elementLaunch. Its row matcher
  -- already established contiguous storage for each destination.
  case lm of
    MapGroupPerRow (ExtentConst m) _ _ _ plan => case plan.output of
      LeaderStores _ => traverse_ (onePerRow (BoundNat m)) (SM.values written)
      ColumnLoop _ _ width => columns fg written (BoundNat m) width
    MapWarpPerRow (ExtentConst m) _ _ _ _ => traverse_ (onePerRow (BoundNat m)) (SM.values written)
    MapSingleGroup _ plan => case plan.output of
      ColumnLoop _ _ width => columns fg written (BoundNat 1) width
      LeaderStores _ => pure ()
    _ => pure ()
  let (x, y, z) = launchBlockDims lm
      bytes = launchSharedBytes target lm + sum (map (\b => alignUpNat (b.count * tyElemBytes b.ty) 16) bs)
      twoDim = case lm of MapTiledMma _ => True; _ => y > 1
  guard (x * y * z <= hw.maxThreadsPerGroup && bytes <= hw.maxSharedBytes)
  pure (MkGpuKernelSpec hw.hwId fg ({ use2D := twoDim } indexed) ps lm bs bytes)
  where
    columns : FnGraph -> SM.SortedMap Nat OutputWrites -> AffineBound -> UOpId -> Maybe ()
    columns fg writes m width = do
      Right n <- pure (affineBound fg width) | Left _ => Nothing
      traverse_ (\w => outputSpan w.element m n n 1 0) (SM.values writes)

    buffer : IndexedGraph -> UOpNode -> Maybe SharedBuffer
    buffer ig n = do
      [u] <- pure n.src | _ => Nothing
      count <- constInt64M ig u
      guard (isArrayTy n.ty && count > 0)
      pure (MkSharedBuffer n.nodeId (arrayElemTy n.ty) (cast count))

    -- Checked stores write a linear buffer. Immutable array views are
    -- read-only. Only kernel-local scratch has no external binding.
    writeSlots : IndexedGraph -> RegionNode -> SM.SortedMap Nat OutputWrites -> List UOpNode ->
                 Maybe (SM.SortedMap Nat OutputWrites)
    writeSlots _ _ acc [] = Just acc
    writeSlots ig root acc (n :: ns) = case n.instr of
      InstStore _ => do
        [buf, ix, _] <- pure n.src | _ => Nothing
        dst <- findNodeM ig buf
        case dst.instr of
          InstAlloc _ => writeSlots ig root acc ns
          _ => do
            slot <- rootSlotM ig root Unique buf
            let site = case SM.lookup slot acc of
                  Nothing => Writes (arrayElemTy dst.ty) (Just ix)
                  Just w => if w.common == Just ix then w else { common := Nothing } w
            writeSlots ig root (SM.insert slot site acc) ns
      _ => writeSlots ig root acc ns

    mkParams : Nat -> SM.SortedMap Nat OutputWrites -> List (Ty, OwnershipMode) -> List GpuKernelParam
    mkParams _ _ [] = []
    mkParams i wr ((t, _) :: rest) =
      let acc = if isArrayTy t && isJust (SM.lookup i wr) then ParamReadWrite else ParamReadOnly
      in MkGpuKernelParam ("p" ++ show i) t acc :: mkParams (S i) wr rest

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
