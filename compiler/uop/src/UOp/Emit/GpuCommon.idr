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
import Data.DPair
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
import UOp.Pass.InlineUtil
import UOp.Proof.TensorCore
import UOp.Schedule.Contraction
import UOp.Schedule.Legality
import public UOp.Schedule.Physical
import UOp.Schedule.Search
import UOp.Schedule.Spec
import UOp.TargetProofs
import UOp.Typed
import UOp.Types

%default total

-- 1. Closed Backend Tier, Access, and Mode ADTs (Illegal States Unrepresentable)

||| Apple Silicon GPU codegen tier:
||| - `GpuMetalM2`: MSL 3.2 live M2 Max execution (`simdgroup_float8x8`/`half8x8`).
||| - `GpuMetalM6`: bleeding-edge M5/M6 (`bfloat`/`simdgroup_bfloat8x8`,
|||   dynamic-caching `64x128` 4x4 WMMA tiles, `MTLResidencySet`, Metal 4 coop tensor).
public export
data MetalCodegenTier = GpuMetalM2 | GpuMetalM6

public export
Eq MetalCodegenTier where
  GpuMetalM2 == GpuMetalM2 = True
  GpuMetalM6 == GpuMetalM6 = True
  _          == _          = False

public export
Show MetalCodegenTier where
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

-- Number of 16-byte copy lanes in a physical row, and its base-2 log.
public export
rowPackets : CuteSwizzle -> (Nat, Nat)
rowPackets Swizzle243 = (4, 2)
rowPackets Swizzle343 = (8, 3)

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
||| - PTX 4-warp `64x64x32` zero-pad CuTe swizzle x 3 stages = 24,576 B <= 49,152 B
||| - PTX 4-warp `128x64x32` zero-pad CuTe swizzle x 4 stages = 49,152 B <= 49,152 B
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

-- A scalar expression can share the fold's arithmetic without granting
-- permission to rearrange, pad or fuse any of its operations.
public export
data BinaryArithmetic = Combine ScalarStep | ShiftBits Width Signedness Bool

export
binaryArithmetic : AluOp -> Ty -> Maybe BinaryArithmetic
binaryArithmetic AluShlS (TInt w Signed)   = Just (ShiftBits w Signed True)
binaryArithmetic AluShlU (TInt w Unsigned) = Just (ShiftBits w Unsigned True)
binaryArithmetic AluShrS (TInt w Signed)   = Just (ShiftBits w Signed False)
binaryArithmetic AluShrU (TInt w Unsigned) = Just (ShiftBits w Unsigned False)
binaryArithmetic op ty = do
  ac <- case op of
    AluAdd  => Just AcAdd
    AluFAdd => Just AcAdd
    AluMul  => Just AcMul
    AluFMul => Just AcMul
    AluMin  => Just AcMin
    AluMax  => Just AcMax
    AluAnd  => Just AcAnd
    AluOr   => Just AcOr
    AluXor  => Just AcXor
    _ => Nothing
  Combine <$> scalarStep ac ty

||| True iff `backend` provides complete cross-lane warp/SIMDgroup reduction
||| combiners for `ty` (all lanes combined with zero lane-0 partial truncation).
||| - `BackendMetal`: matches `UOp.Emit.Metal.Types.mslTyInfo.supportsSimdIntrinsic`
|||   for hardware-supported arithmetic scalar types (`TF32`, `TF16`, `TInt W32/W16/W8`);
|||   strictly `False` for `TF64` (Apple Silicon Metal has no hardware FP64 and demotes
|||   `TF64` to 32-bit `float` while `tyElemBytes TF64 = 8`), `TBool`, `TVec`, `TBF16`,
|||   `TInt W64`, and packed/FP8 bytes.
||| - `BackendPTX`: matches `UOp.Emit.PTX.Reduce.WarpRedTy` (`TF32`, `TF16`,
|||   `TBF16`, `TF64`, `TInt W64`, `TInt W32`).
||| - Other backends (`BackendCpu`, `BackendWasm64`, `BackendTPU`): `False`.
public export
tySupportsWarpSimdCombine : BackendKind -> Ty -> Bool
tySupportsWarpSimdCombine BackendMetal  TF32         = True
tySupportsWarpSimdCombine BackendMetal  TF16         = True
tySupportsWarpSimdCombine BackendMetal  TF64         = False
tySupportsWarpSimdCombine BackendMetal  (TInt W32 _) = True
tySupportsWarpSimdCombine BackendMetal  (TInt W16 _) = True
tySupportsWarpSimdCombine BackendMetal  (TInt W8  _) = True
tySupportsWarpSimdCombine BackendMetal  _            = False
tySupportsWarpSimdCombine BackendPTX    TF32         = True
tySupportsWarpSimdCombine BackendPTX    TF16         = True
tySupportsWarpSimdCombine BackendPTX    TBF16        = True
tySupportsWarpSimdCombine BackendPTX    TF64         = True
tySupportsWarpSimdCombine BackendPTX    (TInt W64 _) = True
tySupportsWarpSimdCombine BackendPTX    (TInt W32 _) = True
tySupportsWarpSimdCombine BackendPTX    _            = False
tySupportsWarpSimdCombine BackendCpu    _            = False
tySupportsWarpSimdCombine BackendWasm64 _            = False
tySupportsWarpSimdCombine BackendTPU    _            = False

-- 3. GPU Kernel Spec, Closed Launch Representation, and `MTLResidencySet` Metadata

||| Closed execution kind for a scheduled GPU contraction.
public export
data CheckedContractionKind : Type where
  CkDenseSingle       : CheckedContractionKind
  ||| Column offset (normal B) or row offset (transposed B) for the `up` half.
  CkGateUpGeGlu       : (rhsUpOff : Nat) -> CheckedContractionKind
  ||| Fused Stage-1 online vocabulary contraction over `numChunks` N-chunks writing
  ||| per-chunk partial `(max, sum, w, argmax)` outputs (`outBufSlot` holds `partMax`),
  ||| carrying the common arithmetic permissions of the chunk reductions.
  CkOnlineVocabStage1 : (numChunks, chunkCols : Nat) -> (invTempSlot : Nat) -> (softcapSlot : Nat) ->
                        (maskSlot : Maybe Nat) -> (partSumSlot : Nat) -> (partWSlot : Nat) ->
                        (partArgmaxSlot : Nat) -> (chunkContract : FpContract) -> CheckedContractionKind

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
  show (CkOnlineVocabStage1 nc cc it sc m ps pw pa chunkContract) =
    "online_vocab_stage1(chunks=" ++ show nc ++ ",chunkCols=" ++ show cc
    ++ ",invTemp=p" ++ show it
    ++ ",softcap=p" ++ show sc
    ++ maybe "" (\ms => ",mask=p" ++ show ms) m
    ++ ",partSum=p" ++ show ps
    ++ ",partW=p" ++ show pw
    ++ ",partArgmax=p" ++ show pa
    ++ ",chunkContract=" ++ show chunkContract ++ ")"

-- A staged tile is executable only if its actual copy chunks cover both
-- operands. Decide this while ranking candidates, before committing to
-- a launch or charging storage. The emitter consumes these same pitches.
public export
data AmpereInputTy = AmpereF16 | AmpereBF16

public export
record AmperePacking where
  constructor PackedTile
  inTy : AmpereInputTy
  columnShift : Nat
  warpM, warpN, mTiles, nTiles, kSteps : Nat
  aRowsPerChunk, aChunks, bRowsPerChunk, bChunks : Nat
  stageBA, stageBB : Nat

public export
data MatrixEngine = AppleMatrix | AmpereMatrix AmperePacking

public export
matrixEngine : HwProfile -> ContractionSchedule -> MmaInputFmt -> Maybe MatrixEngine
matrixEngine hw s fmt = case (hwBackend hw.target, s.tileKind) of
  (BackendMetal, TileSimdgroupMma) =>
    guard (not (s.stageLhsSmem || s.stageRhsSmem) && s.threadsY == 1) $> AppleMatrix
  (BackendPTX, TileAmpereMma) => do
    t <- case fmt of
      FmtF16 => Just AmpereF16
      FmtBf16Native => Just AmpereBF16
      _ => Nothing
    -- The two XOR swizzles address 64-byte and 128-byte rows.
    guard (s.stageLhsSmem && s.stageRhsSmem && s.useXorSwizzle && s.smemPadElems == 0)
    let (aPackets, _) = rowPackets Swizzle243
        (bPackets, _) = rowPackets Swizzle343
    guard (s.tileK == aPackets * 8 && s.tileN == bPackets * 8 && s.threadsY == 1 && s.pipelineStages >= 2)
    shift <- case s.sgN of
      1 => Just 0
      2 => Just 1
      4 => Just 2
      8 => Just 3
      _ => Nothing
    let wm = natDiv s.tileM s.sgM
        wn = natDiv s.tileN s.sgN
        m = natDiv wm hw.mmaM
        n = natDiv wn hw.mmaN
        a = natDiv s.threadsX aPackets
        b = natDiv s.threadsX bPackets
        (ba,bb) = stageBytes 2 s
    guard (a > 0 && b > 0 && natMod s.tileM a == 0 && natMod s.tileK b == 0)
    guard (m * n * 4 + 48 <= hw.maxRegsPerThread)
    pure (AmpereMatrix (PackedTile t shift wm wn m n (natDiv s.tileK hw.mmaK)
                        a (natDiv s.tileM a) b (natDiv s.tileK b) ba bb))
  _ => Nothing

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
  rhsStorage    : RhsStorage Nat
  inputFormat   : MmaInputFmt
  0 selected    : mmaFragment hw.hwId desc = Just inputFormat
  engine        : MatrixEngine
  0 executable  : matrixEngine hw valid.sched inputFormat = Just engine
  accumulation  : MmaAccumPolicy
  0 accumulator : resolveMmaAccumPolicy desc.accTy desc.fpContract = Just accumulation

||| Authoritative checked schedule (convenience projection over `valid.sched`).
public export
(.sched) : CheckedContraction -> ContractionSchedule
(.sched) c = c.valid.sched

||| Maximum 32-bit unsigned GPU grid/thread coordinate (`2^32 - 1`).
public export
maxGpuUint32 : Nat
maxGpuUint32 = 4294967295

||| An empty range produces no array elements, but a scalar function
||| still returns through the leader of its first block.
public export
data EmptyAxis = SkipAxis | KeepLeader

emptyGroups : EmptyAxis -> Nat
emptyGroups SkipAxis = 0
emptyGroups KeepLeader = 1

public export
data GridAxisRule = AxisConst Nat | AxisParamDiv Nat Nat EmptyAxis

public export
Eq GridAxisRule where
  AxisConst a        == AxisConst b        = a == b
  AxisParamDiv s d x == AxisParamDiv t e y = s == t && d == e && emptyGroups x == emptyGroups y
  _                  == _                  = False

public export
formatGridAxisRule : GridAxisRule -> String
formatGridAxisRule (AxisConst n)       = "const:" ++ show n
formatGridAxisRule (AxisParamDiv sl d empty) =
  "param:" ++ show sl ++ ":div:" ++ show d ++ case empty of
    SkipAxis => ""
    KeepLeader => ":min:1"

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

-- Keep the induction site with the grid it supplied. Rediscovering a
-- dimension from the enclosing region loses serial loops in the nest.
public export
record ElementAxis where
  constructor MkElementAxis
  site : UOpId
  grid : GridAxisRule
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

-- A tiled launch carries its entire checked hardware profile. The two
-- group algorithms use Metal's group intrinsics. Element kernels and
-- warp reductions are implemented by both backends.
0 ForTarget : HwId -> LaunchMapping -> Type
ForTarget h (MapTiledMma tile) = tile.hw = hwProfileFor h
ForTarget h (MapGroupPerRow {}) = targetBackend (hwConcreteTarget h) = BackendMetal
ForTarget h (MapSingleGroup {}) = targetBackend (hwConcreteTarget h) = BackendMetal
ForTarget _ _ = ()

record Selection (0 profile : HwId) where
  constructor Choose
  mapping : LaunchMapping
  0 onTarget : ForTarget profile mapping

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

groupCount : EmptyAxis -> Nat -> Nat -> Nat
groupCount empty Z _ = emptyGroups empty
groupCount _ n d = natCeilDiv n (max 1 d)

ruleForExtent : EmptyAxis -> AffineBound -> Nat -> GridAxisRule
ruleForExtent empty (BoundNat n)  d = AxisConst (groupCount empty n d)
ruleForExtent empty (BoundArg sl) d = AxisParamDiv sl (max 1 d) empty

public export
launchGridRules : LaunchMapping -> (GridAxisRule, GridAxisRule, GridAxisRule)
launchGridRules (MapTiledMma plan) =
  let gx = case plan.kind of
             CkOnlineVocabStage1 numChunks _ _ _ _ _ _ _ _ => numChunks
             _                                           => natCeilDiv plan.cols plan.sched.tileN
  in (AxisConst gx, AxisConst (natCeilDiv plan.rows plan.sched.tileM), AxisConst 1)
launchGridRules (MapGroupPerRow ext _ _ _ _)    = (ruleForExtent SkipAxis ext 1, AxisConst 1, AxisConst 1)
launchGridRules (MapSingleGroup {})         = (AxisConst 1, AxisConst 1, AxisConst 1)
launchGridRules (MapWarpPerRow ext wpg _ _ _) = (ruleForExtent SkipAxis ext wpg, AxisConst 1, AxisConst 1)
-- A single result needs one group even when the input is empty. Additional
-- groups would each produce a partial sum with no consumer to merge them.
launchGridRules (MapGlobalReduce {})        = (AxisConst 1, AxisConst 1, AxisConst 1)
launchGridRules (MapElement1D x) = (x.grid, AxisConst 1, AxisConst 1)
launchGridRules (MapElement2D y x) =
  (x.grid, y.grid, AxisConst 1)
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
data GridDim = DimX | DimY | DimZ

public export
Eq GridDim where
  DimX == DimX = True
  DimY == DimY = True
  DimZ == DimZ = True
  _    == _    = False

public export
dimSuffix : GridDim -> String
dimSuffix DimX = ".x"
dimSuffix DimY = ".y"
dimSuffix DimZ = ".z"

-- Both literal block counts and runtime extents obey the launch limits
-- of the selected device and the emitter's unsigned coordinate width.
export
maxGroups : HwId -> GridDim -> Nat -> Nat
maxGroups hw dim width =
  let limit = case hw of
        HwPtxSm86 => if dim == DimX then sm86Limits.maxGridX else sm86Limits.maxGridYZ
        _ => maxGpuUint32
  in min limit (natDiv maxGpuUint32 width)

public export
data LaunchError
  = ErrNoSchedule String
  | ErrStorageDomain String
  | ErrMissingParam Nat
  | ErrNegativeExtent Nat Integer
  | ErrGridOverflow GridDim Nat Nat

public export
Eq LaunchError where
  ErrNoSchedule a          == ErrNoSchedule b          = a == b
  ErrStorageDomain a       == ErrStorageDomain b       = a == b
  ErrMissingParam a        == ErrMissingParam b        = a == b
  ErrNegativeExtent s1 v1  == ErrNegativeExtent s2 v2  = s1 == s2 && v1 == v2
  ErrGridOverflow a n l    == ErrGridOverflow b m r = a == b && n == m && l == r
  _                        == _                        = False

public export
Show LaunchError where
  show (ErrNoSchedule fn)     = "no legal device launch for " ++ fn
  show (ErrStorageDomain msg)   = msg
  show (ErrMissingParam sl)     = "missing launch parameter slot " ++ show sl
  show (ErrNegativeExtent sl v) = "negative extent " ++ show v ++ " at parameter slot " ++ show sl
  show (ErrGridOverflow ax n lim) = "grid" ++ dimSuffix ax ++ " overflow: " ++ show n ++ " > " ++ show lim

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

-- A private allocation is created at the statement, once per thread.
-- PTX reserves disjoint slices of a static block allocation for these.
public export
data ScratchSpace = BlockTile | LanePrivate | LaneSlices Nat

public export
record SharedBuffer where
  constructor MkSharedBuffer
  node  : UOpId
  ty    : Ty
  count : Nat
  space : ScratchSpace

public export
physicalSlots : SharedBuffer -> Nat
physicalSlots b = case b.space of
  LanePrivate => 0
  LaneSlices threads => b.count * threads
  BlockTile => b.count

-- Serial reductions, shifts, and index arithmetic can access memory without
-- changing the launch grid. Keep their bounds until scalar bindings are known.
data IndexValue = FixedIndex Integer | ScalarAt Nat

data CoordBinOp
  = CAdd
  | CSub
  | CMul
  | CMin
  | CMax
  | CEuclidDiv
  | CEuclidMod

data Coordinate
  = Point IndexValue
  | Sweep IndexValue
  | Gather Nat Coordinate
  | CoordBin CoordBinOp Coordinate Coordinate
  | CoordSelect Coordinate Coordinate

-- A raw vector has one coordinate. An explicit view can also be
-- zero-dimensional, in which case its origin is the complete address.
data Access = VectorAt StoragePort Ty Coordinate
            | ViewAt Nat Ty (List IndexValue) (List (Coordinate, IndexValue, IndexValue))
            | Published IndexValue Nat Coordinate
            | Collective (List (IndexValue, Nat)) (Maybe Coordinate)

-- Planning can emit device source without binding the data. A launch
-- requires coverage for every access inside a nonempty iteration domain.
data Footprint = OnTrips (List IndexValue) UOpId (Maybe Access)

checkFootprint : DomainEnv -> Footprint -> Either String ()
checkFootprint env (OnTrips trips u access) = do
  extents <- traverse value trips
  unless (any (<= 0) extents) $ case access of
    Nothing => Left ("unresolved GPU access or collective v" ++ show u)
    Just (Published width lanes ix) => do
      n <- value width
      (lo,hi) <- range ix
      unless (0 <= lo && hi < n && n <= cast lanes)
        (Left "shared read outside the prefix published in this block")
    Just (Collective axes lane) => do
      traverse_ complete axes
      traverse_ source lane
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

    complete : (IndexValue, Nat) -> Either String ()
    complete (bound, size) = do
      n <- value bound
      unless (natMod (cast n) size == 0) (Left "partial GPU collective")

    i64Min : Integer
    i64Min = -9223372036854775808

    i64Max : Integer
    i64Max = 9223372036854775807

    checkedI64Range : (Integer, Integer) -> Either String (Integer, Integer)
    checkedI64Range (lo, hi) =
      if lo >= i64Min && hi <= i64Max
        then Right (lo, hi)
        else Left "GPU coordinate arithmetic overflows signed i64"

    -- Exact Euclidean floor division for strictly positive divisor d > 0.
    -- Uses abs so semantics are independent of host Integer div rounding.
    euclidDivPos : Integer -> Integer -> Integer
    euclidDivPos a d =
      if a >= 0 then a `div` d
      else let aa = negate a
               q = aa `div` d
               r = aa `mod` d
           in if r == 0 then negate q else negate (q + 1)

    range : Coordinate -> Either String (Integer, Integer)
    range (Point x) = do
      i <- value x
      checkedI64Range (i, i)
    range (Sweep n) = do
      m <- value n
      unless (m > 0) (Left "non-positive GPU sweep extent")
      checkedI64Range (0, m - 1)
    range (Gather slot positions) = do
      (lo, hi) <- range positions
      unless (lo >= 0 && lo <= hi) (Left "invalid GPU gather positions")
      Just keys <- env.indexBounds slot (cast lo) (S (cast hi)) | Nothing => Left "unbound GPU indices"
      checkedI64Range (cast keys.low, cast keys.high)
    range (CoordSelect t f) = do
      (t0, t1) <- range t
      (f0, f1) <- range f
      Right (min t0 f0, max t1 f1)
    range (CoordBin op x y) = do
      (a0, a1) <- range x
      (b0, b1) <- range y
      case op of
        CAdd => checkedI64Range (a0 + b0, a1 + b1)
        CSub => checkedI64Range (a0 - b1, a1 - b0)
        CMul =>
          let p0 = a0 * b0
              p1 = a0 * b1
              p2 = a1 * b0
              p3 = a1 * b1
          in checkedI64Range (min (min p0 p1) (min p2 p3), max (max p0 p1) (max p2 p3))
        CMin => Right (min a0 b0, min a1 b1)
        CMax => Right (max a0 b0, max a1 b1)
        CEuclidDiv => do
          unless (b0 > 0) (Left "non-positive divisor in GPU coordinate")
          let q0 = euclidDivPos a0 b0
              q1 = euclidDivPos a0 b1
              q2 = euclidDivPos a1 b0
              q3 = euclidDivPos a1 b1
          checkedI64Range (min (min q0 q1) (min q2 q3), max (max q0 q1) (max q2 q3))
        CEuclidMod => do
          unless (b0 > 0) (Left "non-positive modulus in GPU coordinate")
          let hi = if a0 >= 0 then min a1 (b1 - 1) else b1 - 1
          Right (0, max 0 hi)

    source : Coordinate -> Either String ()
    source ix = do
      (lo,hi) <- range ix
      unless (lo >= 0 && hi < 32) (Left "shuffle source outside the SIMD group")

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
  = ArrayDomains ArrayKernel
  | ProductDomains ContractionDesc DenseBounds ProductColumns
  | DirectDomains (List (Nat, Ty, StorageDomain)) (List Footprint)

-- The opaque plan holds one launch shape. The bound applies to its
-- actual block and all declarations, including per-thread local slices.
blockFits : HwId -> LaunchMapping -> Nat -> Bool
blockFits profile launch bytes =
  let (x, y, z) = launchBlockDims launch
      hw = hwProfileFor profile
      dims = case profile of
        HwPtxSm86 => x <= sm86Limits.maxBlockXY && y <= sm86Limits.maxBlockXY && z <= sm86Limits.maxBlockZ
        _ => True
  in hw.isGpu && x > 0 && y > 0 && z > 0 && dims &&
     x*y*z <= hw.maxThreadsPerGroup && bytes <= hw.maxSharedBytes

export
data GpuKernelSpec : Type where
  MkGpuKernelSpec : (profile : HwId) -> FnGraph -> IndexedGraph -> List KernelParam ->
                    (pick : Selection profile) -> LaunchStorage -> SM.SortedMap UOpId SharedBuffer ->
                    (bytes : Nat) -> (0 fits : blockFits profile pick.mapping bytes = True) -> GpuKernelSpec

||| Resolve the grid before checking storage. A zero free axis may skip
||| the launch. An empty reduction alone still owes each output its seed.
export
evalLaunchGrid : GpuKernelSpec -> List LaunchArg -> Either LaunchError DispatchGrid
evalLaunchGrid (MkGpuKernelSpec hw fg ig ps (Choose lm _) storage _ _ _) args = do
  let (bx, by, bz) = launchBlockDims lm
      (rx, ry, rz) = launchGridRules lm
      out = MkKernelParam "out_result" (TLArray 1 fg.retTy) ParamReadWrite Unique
  Right env <- pure (bindArguments (if ig.hasImplicitOut then ps ++ [out] else ps) args)
    | Left msg => Left (ErrStorageDomain msg)
  gx <- evalAxis rx
  gy <- evalAxis ry
  gz <- evalAxis rz
  if gx == 0 || gy == 0 || gz == 0
    then Right DispatchEmpty
    else do
      groups DimX gx bx
      groups DimY gy by
      groups DimZ gz bz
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

    evalAxis : GridAxisRule -> Either LaunchError Nat
    evalAxis (AxisConst n) = Right n
    evalAxis (AxisParamDiv sl d empty) = case nthList sl args of
      Just (IntArg _ _ v) => if v < 0 then Left (ErrNegativeExtent sl v)
                             else Right (groupCount empty (cast v) d)
      _ => Left (ErrMissingParam sl)

    groups : GridDim -> Nat -> Nat -> Either LaunchError ()
    groups dim count width =
      let limit = maxGroups hw dim width
      in unless (count <= limit) (Left (ErrGridOverflow dim count limit))

export
(.profile) : GpuKernelSpec -> HwId
(.profile) (MkGpuKernelSpec hw _ _ _ _ _ _ _ _) = hw

export
(.body) : GpuKernelSpec -> FnGraph
(.body) (MkGpuKernelSpec _ fg _ _ _ _ _ _ _) = fg

export
indexKernel : GpuKernelSpec -> IndexedGraph
indexKernel (MkGpuKernelSpec _ _ ig _ _ _ _ _ _) = ig

export
(.params) : GpuKernelSpec -> List KernelParam
(.params) (MkGpuKernelSpec _ _ _ ps _ _ _ _ _) = ps

export
(.launch) : GpuKernelSpec -> LaunchMapping
(.launch) (MkGpuKernelSpec _ _ _ _ pick _ _ _ _) = pick.mapping

export
(.buffers) : GpuKernelSpec -> List SharedBuffer
(.buffers) (MkGpuKernelSpec _ _ _ _ _ _ bs _ _) = SM.values bs

export
scratchAt : GpuKernelSpec -> UOpId -> Either String SharedBuffer
scratchAt (MkGpuKernelSpec _ _ _ _ _ _ bs _ _) u = maybe (Left "missing scratch allocation") Right (SM.lookup u bs)

export
(.sharedMemBytes) : GpuKernelSpec -> Nat
(.sharedMemBytes) (MkGpuKernelSpec _ _ _ _ _ _ _ bytes _) = bytes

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
(.usesTensorMma) : GpuKernelSpec -> Bool
(.usesTensorMma) spec = case spec.launch of
  MapTiledMma _ => True
  _ => False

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
    go : Nat -> List KernelParam -> List ResidencyBinding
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
gpuSpine ig r = either (Left . show) (traverse resolve) (orderedSpine r)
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

elementAxis : LaunchMapping -> UOpId -> Maybe (ElementDim, ElementAxis)
elementAxis (MapElement1D x) u = guard (u == x.site) $> (ElementX,x)
elementAxis (MapElement2D y x) u =
  if u == y.site then Just (ElementY,y) else guard (u == x.site) $> (ElementX,x)
elementAxis _ _ = Nothing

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
    dim mapping = maybe (Left ("unplanned parallel range v" ++ show n.nodeId)) (Right . fst)
                        (elementAxis mapping n.nodeId)

public export
rootParamIdM : IndexedGraph -> RegionId -> Nat -> Maybe UOpId
rootParamIdM ig rootR slot = do
  r <- findRgnM ig rootR
  map (.argId) (listNth slot r.args)

-- The inventory need not be topological. Resolve each parent once and
-- keep the shared view descriptors for planning and both emitters.
indexViews : IndexedGraph -> List UOpNode -> Maybe (SM.SortedMap UOpId StridedView)
indexViews ig nodes = foldlM (visit nodes) SM.empty nodes
  where
    visit : List UOpNode -> SM.SortedMap UOpId StridedView -> UOpNode ->
            Maybe (SM.SortedMap UOpId StridedView)
    visit [] _ _ = Nothing
    visit (_ :: rest) seen n = case n.instr of
      InstArrayView _ => do
        Nothing <- pure (SM.lookup n.nodeId seen) | Just _ => Just seen
        view <- viewLayout n
        parents <- case findNodeM ig view.base of
          Just p => visit rest seen p
          Nothing => pure seen
        pure (SM.insert n.nodeId (attachParent view (SM.lookup view.base parents)) parents)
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

isLaunchAxis : UOpNode -> Bool
isLaunchAxis n = case n.instr of
  InstRange AxisGlobal _ => True
  InstRange AxisLocal _ => True
  InstRange AxisWarp _ => True
  _ => False

-- A collective under a predicate needs whole groups on every trip.
-- Serial extents have to be uniform, including those inside reductions.
-- A transfer into an unrelated label supplies no such fact.
record Trip where
  constructor Step
  site : UOpNode
  extent : UOpId

Spans : Type
Spans = SM.SortedMap RegionId Trip

-- The grid need not cover a serial reduction or a leader's stores.
-- Retain the actual coordinates of every unpartitioned access.
footprints : FnGraph -> IndexedGraph -> RegionNode -> SM.SortedMap UOpId SharedBuffer ->
             SM.SortedMap Nat OutputWrites -> LaunchMapping -> Bool -> List Footprint
footprints fg ig root scratch written launch partitioned =
  let (bounded, spans) = foldl count (True, SM.empty) fg.nodes
  in mapMaybe (plan bounded spans) fg.nodes
  where
    -- A verified transfer admitted without an active loop is a join
    -- or an entry. A backedge can strand peers before a later collective.
    count : (Bool, Spans) -> UOpNode -> (Bool, Spans)
    count acc@(ok, spans) n = case (n.instr, n.src) of
      (InstRange _ rid, [e]) => (ok, SM.insert rid (Step n e) spans)
      (InstReduce _ _ rid, [e, _]) => (ok, SM.insert rid (Step n e) spans)
      (InstJump dest, _) => (ok && isJust (findRgnM ig dest >>= transferClass n.home []), spans)
      _ => acc

    value : UOpId -> Maybe IndexValue
    value u = case constI64InMap ig.nodeMap u of
      Just n => Just (FixedIndex n)
      Nothing => do
        (rid, slot, _) <- SM.lookup u ig.argMap
        guard (rid == fg.root)
        pure (ScalarAt slot)

    trips : Spans -> List RegionNode -> RegionId -> List IndexValue
    trips counts [] _ = []
    trips counts (_ :: rest) rid =
      let outer = maybe [] (trips counts rest) (findRgnM ig rid >>= parent)
      in maybe outer (:: outer) (SM.lookup rid counts >>= (value . extent))

    coordBinOp : AluOp -> Maybe CoordBinOp
    coordBinOp AluAdd       = Just CAdd
    coordBinOp AluSub       = Just CSub
    coordBinOp AluMul       = Just CMul
    coordBinOp AluMin       = Just CMin
    coordBinOp AluMax       = Just CMax
    coordBinOp AluEuclidDiv = Just CEuclidDiv
    coordBinOp AluEuclidMod = Just CEuclidMod
    coordBinOp _            = Nothing

    coord : Spans -> UOpId -> Maybe Coordinate
    coord counts = follow fg.nodes
      where
        follow : List UOpNode -> UOpId -> Maybe Coordinate
        follow [] _ = Nothing
        follow (_ :: rest) u = case SM.lookup u ig.argMap of
          Just (rid, _, _) => if rid == fg.root then Point <$> value u
                              else Sweep <$> (SM.lookup rid counts >>= (value . extent))
          _ => case map viewNode (findNodeM ig u) of
            Just (TInt W64 Signed, [src, pos], InstLoad) =>
              [| Gather (rootSlotM ig root Borrow src) (follow rest pos) |]
            Just (TInt W64 Signed, [a, b], InstAlu op) => do
              cop <- coordBinOp op
              [| CoordBin (pure cop) (follow rest a) (follow rest b) |]
            Just (TInt W64 Signed, [_, t, f], InstWhere) =>
              [| CoordSelect (follow rest t) (follow rest f) |]
            _ => Point <$> value u

    immutable : Spans -> UOpId -> List UOpId -> Maybe Access
    immutable counts buf ix = do
      let view = SM.lookup buf ig.views
      Right (Address raw origins terms) <- pure (indexAddress view buf ix) | Left _ => Nothing
      slot <- rootSlotM ig root Borrow raw
      TArray _ t <- findValueTyM ig raw | _ => Nothing
      case view of
        Nothing => case origins of
          [] => Just (VectorAt (AtSlot slot) t (Point (FixedIndex 0)))
          [i] => VectorAt (AtSlot slot) t <$> coord counts i
          _ => Nothing
        Just v => do
          starts <- traverse value origins
          axes <- traverse (\(e,i,s) => [| (,,) (coord counts i) (value e) (value s) |]) (zip v.extents terms)
          pure (ViewAt slot t starts axes)

    -- Each active lane of a one-dimensional range writes a distinct
    -- cell. A serial reader after a root CTA barrier can then use the
    -- entire published prefix, provided a single block produced it.
    shared : Spans -> SharedBuffer -> UOpNode -> UOpId -> Coordinate -> Maybe Access
    shared counts b n ix c = do
      MapElement1D x <- pure launch | _ => Nothing
      writer <- findNodeM ig x.site
      guard (writer.home == fg.root)
      (InstRange _ rid, [lim]) <- pure (writer.instr, writer.src) | _ => Nothing
      body <- findRgnM ig rid
      iv <- singleInduction body
      let local = VectorAt (ScratchBytes (b.count * deviceStride b.ty)) b.ty c
      if n.op == OpStore then guard (n.home == rid && ix == iv) $> local
        else case under fg.regions rid n of
          Just site => guard (ix == iv && any stored (takeWhile (/= site) body.stmts)) $> local
          Nothing => do
            site <- under fg.regions fg.root n
            let before = takeWhile (/= site) root.stmts
            guard (any stored body.stmts && any barrier (dropWhile (/= x.site) before))
            pure (Published !(value lim) x.width c)
      where
        under : List RegionNode -> RegionId -> UOpNode -> Maybe UOpId
        under [] _ _ = Nothing
        under (_ :: rest) r stmt = if stmt.home == r then Just stmt.nodeId
          else do owner <- SM.lookup stmt.home counts; under rest r owner.site

        stored : UOpId -> Bool
        stored u = case map viewNode (findNodeM ig u) of
          Just (_, [buf,_,_], InstStore) => buf == b.node
          _ => False

        barrier : UOpId -> Bool
        barrier u = map (.instr) (findNodeM ig u) == Just (InstBarrier ScopeCta)

    linear : Spans -> UOpNode -> UOpId -> UOpId -> Maybe Access
    linear counts n buf ix = do
      c <- coord counts ix
      case SM.lookup buf scratch of
        Just b => case b.space of
          BlockTile => shared counts b n ix c
          _ => pure (VectorAt (ScratchBytes (b.count * deviceStride b.ty)) b.ty c)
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

    participation : Spans -> Bool -> List RegionNode -> RegionId -> Maybe (List (IndexValue,Nat))
    participation _ _ [] _ = Nothing
    participation counts warp (_ :: rest) r =
      if r == fg.root then Just [] else do
        step <- SM.lookup r counts
        bound <- value step.extent
        parents <- participation counts warp rest step.site.home
        if not (isLaunchAxis step.site) then pure parents else do
          (dim,axis) <- elementAxis launch step.site.nodeId
          let (bx,_,_) = launchBlockDims launch
              size = if not warp then axis.width else case dim of
                ElementX => min bx 32
                ElementY => max 1 (natDiv 32 bx)
          pure ((bound,size) :: parents)

    plan : Bool -> Spans -> UOpNode -> Maybe Footprint
    plan bounded counts n = case (n.instr, n.src) of
      (InstBarrier ScopeThread, []) => Nothing
      (InstBarrier scope, []) => need $ do
        guard bounded
        pure (Collective !(participation counts (scope == ScopeWarp) fg.regions n.home) Nothing)
      (InstShuffle mode, [_,lane]) => need $ do
        guard bounded
        src <- case mode of
          ShflBroadcast => map Point (value lane)
          _ => coord counts lane
        pure (Collective !(participation counts True fg.regions n.home) (Just src))
      (InstArrayIndex, buf :: ix) => need (immutable counts buf ix)
      (InstLoad, [buf, ix]) => need (linear counts n buf ix)
      (InstStore, [buf, ix, _]) =>
        if partitioned && isJust (rootSlotM ig root Unique buf) then Nothing
        else need (linear counts n buf ix)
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
matchMetalGroup : (profile : HwId) -> (0 metal : targetBackend (hwConcreteTarget profile) = BackendMetal) ->
                  FnGraph -> IndexedGraph -> Nat -> Maybe (Selection profile)
matchMetalGroup profile metal fg ig bx = do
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
      pure (Choose (MapGroupPerRow ext bx row rows plan) metal)
    _ => do
      plan <- chain root root Nothing
      pure (Choose (MapSingleGroup bx plan) metal)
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

groupFor : (profile : HwId) -> FnGraph -> IndexedGraph -> Nat -> Maybe (Selection profile)
groupFor profile fg ig bx with (targetBackend (hwConcreteTarget profile)) proof backend
  _ | BackendCpu    = Nothing
  _ | BackendWasm64 = Nothing
  _ | BackendPTX    = Nothing
  _ | BackendTPU    = Nothing
  _ | BackendMetal  = matchMetalGroup profile backend fg ig bx

fitsOutput : (Nat, Ty, StorageDomain) -> Maybe ()
fitsOutput (i,ty,shape) = do
  Right () <- pure (checkDomain planning (AtSlot i) "output" ty shape) | Left _ => Nothing
  pure ()

-- A cooperative launch changes the mapping from threads to outputs. Only
-- select it when the emitter implements the whole operation and the graph
-- licenses reordering. A store alone says nothing about disjointness.
decision : (choice : Maybe a) -> Maybe (Subset a (\x => choice = Just x))
decision Nothing = Nothing
decision (Just x) = Just (Element x Refl)

scheduleMma : (0 profile : HwId) -> (hw : HwProfile) -> (0 actual : hw = hwProfileFor profile) ->
              IndexedGraph -> (vc : ContractionDesc) ->
              ValidContractionSchedule hw vc -> Maybe (Selection profile)
scheduleMma profile hw actual ig d vs = do
    guard (isNothing d.rowOffSlot)
    Element fmt selected <- decision (mmaFragment hw.hwId d)
    Element engine executable <- decision (matrixEngine hw vs.sched fmt)
    Element accPolicy accumulator <- decision (resolveMmaAccumPolicy d.accTy d.fpContract)
    m   <- constI64InMap ig.nodeMap d.mExtent
    n   <- constI64InMap ig.nodeMap d.nExtent
    k   <- constI64InMap ig.nodeMap d.kExtent
    ldA <- constI64InMap ig.nodeMap d.lhsStride
    ldC <- constI64InMap ig.nodeMap d.outStride
    guard (m > 0 && n > 0 && k > 0 && ldA >= k && ldC > 0)
    rhsStor <- case d.rhsStorage of
      RhsStrided tr strideNd => do
        ldB <- constI64InMap ig.nodeMap strideNd
        guard (ldB > 0)
        pure (RhsStrided tr (cast ldB))
      RhsBlockedN bn => do
        guard (bn > 0 && bn == vs.sched.tileN)
        pure (RhsBlockedN bn)
    kind <- case d.form of
      FormDenseSingle => do
        case rhsStor of
          RhsStrided tr ldB => guard (ldB >= (if tr then cast k else cast n))
          RhsBlockedN _     => pure ()
        pure CkDenseSingle
      FormGateUpGeGlu upNode => do
        upOff <- constI64InMap ig.nodeMap upNode
        guard (upOff >= n)
        case rhsStor of
          RhsStrided tr ldB =>
            if tr then guard (ldB >= cast k) else guard (ldB >= cast (upOff + n))
          RhsBlockedN bn =>
            guard (natMod (cast upOff) bn == 0)
        pure (CkGateUpGeGlu (cast upOff))
      FormOnlineVocabStage1 numChunksNd chunkColsNd invT scSl _ mask pSumSl pWSl pArgSl chunkContract => do
        nc <- constI64InMap ig.nodeMap numChunksNd
        cc <- constI64InMap ig.nodeMap chunkColsNd
        guard (nc > 0 && cc > 0 && nc <= cast maxGpuUint32 && ldC == nc)
        case rhsStor of
          RhsStrided tr ldB => guard (ldB >= (if tr then cast k else cast n))
          RhsBlockedN _     => pure ()
        pure (CkOnlineVocabStage1 (cast nc) (cast cc) invT scSl (map fst mask) pSumSl pWSl pArgSl chunkContract)
    let cols = case kind of
          CkOnlineVocabStage1 nc _ _ _ _ _ _ _ _ => nc
          _ => cast n
    Right part <- pure (rowPartition (BoundNat (cast m)) (BoundNat cols) (BoundNat (cast ldC)))
      | Left _ => Nothing
    -- Product verification already proves homogeneous direct loads, the
    -- conversion chain and every epilogue store. Check target limits here.
    let sc = vs.sched
    case engine of
      AppleMatrix => do
        -- Lanes form their coordinates before applying the edge predicate.
        guard (alignUpNat (cast m) sc.tileM <= maxGpuUint32 &&
               alignUpNat (cast n) sc.tileN <= maxGpuUint32)
        guard (case accPolicy of
                 AccExactF32        => True
                 AccWidenedF16ToF32 => True
                 AccExactF16        =>
                   kind == CkDenseSingle && fmt == FmtF16 && d.outTy == TF16)
        guard (d.outTy == TF32 || d.outTy == TF16 || d.outTy == TBF16)
        guard (case kind of
                 CkOnlineVocabStage1 {} =>
                   accPolicy == AccExactF32 && d.accTy == TF32 && d.outTy == TF32
                   && n <= int32MaxVal
                   && sc.tileM == 64 && sc.tileN == 64
                   && sc.sgM == 2 && sc.sgN == 2
                   && sc.threadsX == 128 && sc.threadsY == 1
                 _ => True)
      AmpereMatrix _ => do
        -- The Ampere emitter uses 16-byte loads, tight strides, exact inputs, and FP32 output.
        guard (kind == CkDenseSingle)
        guard (rhsStor == RhsStrided False (cast n))
        guard (d.accTy == TF32 && d.outTy == TF32)
        guard (ldA == k && ldC == n)
        guard (mod k 8 == 0 && mod n 8 == 0)
    pure (Choose (MapTiledMma (MkCheckedContraction hw d vs (cast m) (cast n) (cast k)
                  (cast ldA) (cast ldC) kind rhsStor fmt selected engine executable
                  accPolicy accumulator)) actual)

-- Loop and unroll axes run inside a thread. Counting them as grid axes
-- makes multiple threads execute the same stores.
launchSharedBytes : HwTarget -> LaunchMapping -> Nat
launchSharedBytes _ (MapTiledMma plan) = plan.sched.sharedBytes
launchSharedBytes _ (MapGroupPerRow _ bx _ _ _) = rowPartialCount bx * 4
launchSharedBytes _ (MapSingleGroup bx _) = rowPartialCount bx * 4
launchSharedBytes target (MapGlobalReduce bx _ wm) =
  case hwCaps target of
    CapsPtx g => alignUpNat (natDiv bx g.warpWidth * tyElemBytes wm.reduction.red.accTy) 16
    _ => (if tySupportsWarpSimdCombine BackendMetal wm.reduction.red.accTy then 32 else bx) * tyElemBytes wm.reduction.red.accTy
launchSharedBytes _ _ = 0

matchWarpLaunch : (profile : HwId) -> FnGraph -> IndexedGraph -> Nat -> Maybe (Selection profile)
matchWarpLaunch profile fg ig bx = do
  let target = hwTargetOf profile
      bk     = hwBackend target
      warpW  = fromMaybe 32 (hwWarpWidth target)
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
          guard (tySupportsWarpSimdCombine bk wm.reduction.red.accTy)
          ext <- resolveGridExtent ig fg.root (S (length fg.nodes)) rows
          pure (Choose (MapWarpPerRow ext (natDiv bx warpW) rp rows wm) ())
        _ => single root
    _ => single root
  where
    single : RegionNode -> Maybe (Selection profile)
    single root = do
      let bk = hwBackend (hwTargetOf profile)
      guard (length fg.regions == 2)
      wm <- matchWarpReduceGraph fg ig root root Nothing
      guard (bk == BackendMetal || tySupportsWarpSimdCombine bk wm.reduction.red.accTy)
      out <- if ig.hasImplicitOut
                then map Just (returnedValue ig.nodeMap root)
                else guard (unitReturn ig.nodeMap root) $> Nothing
      pure (Choose (MapGlobalReduce bx out wm) ())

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

-- An empty range skips its body, not its siblings. Only nested range
-- headers, returns and pure recipes may be left outside the skipped body.
-- A collective, read, jump or any other statement still needs an invocation.
skippableAxis : FnGraph -> IndexedGraph -> UOpNode -> Bool
skippableAxis fg ig axis = case axis.instr of
  InstRange _ body =>
    let fuel = S (length fg.regions)
    in not ig.hasImplicitOut && all (\n => case n.instr of
         InstRange {} => True
         InstReturn => True
         _ => opRole n.op == RolePure || rgnIsDescOf ig.rgnMap fuel n.home body) fg.nodes
  _ => False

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
  if (isLaunchAxis a && rows == BoundNat 0 && skippableAxis fg ig a) ||
     (isLaunchAxis b && cols == BoundNat 0 && skippableAxis fg ig b)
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
elementLaunch : {0 profile : HwId} -> FnGraph -> IndexedGraph -> List OutputWrites -> Nat ->
                Maybe (Selection profile, List (Nat, Ty, StorageDomain))
elementLaunch fg ig writes bx = do
  ranked <- traverse rank (filter (\n => n.op == OpRange) fg.nodes)
  let ranges = map snd (sortBy (comparing fst) ranked)
  case filter isLaunchAxis ranges of
    [] => Just (Choose MapScalar (), [])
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
      pure (Choose (MapElement1D (axis a ext width)) (), shapes)
    [a, b] => do
      shapes <- checkRows fg ig writes a b
      r <- extent elementWidth a
      c <- extent elementWidth b
      pure (Choose (MapElement2D (axis a r elementWidth) (axis b c elementWidth)) (), shapes)
    _ => Nothing
  where
    axis : UOpNode -> AffineBound -> Nat -> ElementAxis
    axis n extent width =
      let empty = if skippableAxis fg ig n then SkipAxis else KeepLeader
      in MkElementAxis n.nodeId (ruleForExtent empty extent width) width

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
-- partials, were established separately by kernelBindings and the matcher.
productStorage : FnGraph -> IndexedGraph -> LaunchMapping -> ContractionDesc ->
                 Either ContractionReject DenseBounds -> Maybe LaunchStorage
productStorage fg ig launch vc direct = do
  let bound = resolveGridExtent ig fg.root (S (length fg.nodes))
      borrowed = \i => do (t, Borrow) <- nthList i fg.params | _ => Nothing
                          pure (i, arrayElemTy t)
  -- The verified single-product form already checked these same bounds
  -- during classification. Rebind the dynamic operands only at launch.
  Left _ <- pure direct | Right b => pure (ProductDomains vc b SameWidth)
  bounds <- productBounds bound vc
  columns <- case vc.form of
    FormDenseSingle => Just SameWidth
    FormGateUpGeGlu offset => SecondSlice <$> bound offset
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

chooseKernel : VerifiedKernel -> (profile : HwId) -> (hw : HwProfile) ->
               (0 actual : hw = hwProfileFor profile) -> Maybe GpuKernelSpec
chooseKernel kernel profile hw actual = do
  let target = kernelTarget kernel
      fg = kernel.graph
  guard (hw.isGpu && hw.warpWidth == 32)
  guard (target == hw.target)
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
  (ps, written) <- kernelBindings fg indexed.argMap (\u => case map (.instr) (findNodeM indexed u) of
    Just (InstAlloc _) => True
    _ => False)
  let width = min hw.maxThreadsPerGroup (8 * hw.warpWidth)
  guard (not (indexed.hasImplicitOut && any isOutputParam ps))
  let destinations = SM.values written
  -- Cooperative plans consume straight-line spans without a label stack.
  let special : Maybe (Selection profile)
      special = do
        guard (all (null . (.decls)) fg.regions)
        case kernelForm kernel of
          ProductForm vc seed _ => selectExecution hw vc $ \win => case win.sched.tileKind of
            TileScalarExact => do
              (pick, _) <- elementLaunch {profile} fg indexed destinations width
              let MapElement2D _ _ = pick.mapping | _ => Nothing
              guard (launchBlockDims pick.mapping == (win.sched.threadsX, win.sched.threadsY, 1))
              pure pick
            _ => do
              guard (seed == 0)
              scheduleMma profile hw actual indexed vc win
          _ => groupFor profile fg indexed width <|> matchWarpLaunch profile fg indexed width
  (choice, domains) <- case special of
    Nothing => elementLaunch {profile} fg indexed destinations width
    Just pick => do
      shapes <- cooperative fg destinations pick.mapping
      pure (pick, shapes)
  let lm = choice.mapping
      (x,y,z) = launchBlockDims lm
  guard (not (any warp fg.nodes) || natMod (x*y*z) 32 == 0)
  scratch <- traverse (buffer indexed (x*y*z)) (filter (\n => n.op == OpAlloc) fg.nodes)
  let bs = SM.fromList (map (\b => (b.node, b)) scratch)
  -- The mapping identifies independent axes. The checked domains prove
  -- row separation and backing spans once the actual pitches are bound.
  storage <- case kernelForm kernel of
    ArrayForm op => pure (ArrayDomains op)
    ProductForm vc _ direct => productStorage fg indexed lm vc direct
    OtherForm _ => do
      traverse_ fitsOutput domains
      pure (DirectDomains domains (footprints fg indexed root bs written lm (not (isNil domains))))
  let bytes = launchSharedBytes target lm + sum (map (\b => alignUpNat (physicalSlots b * deviceStride b.ty) 16) scratch)
  let IsTrue fits = decideBool (blockFits profile choice.mapping bytes) | IsFalse _ => Nothing
  pure (MkGpuKernelSpec profile fg indexed ps choice storage bs bytes fits)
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

    warp : UOpNode -> Bool
    warp n = n.op == OpShuffle || n.instr == InstBarrier ScopeWarp

    buffer : IndexedGraph -> Nat -> UOpNode -> Maybe SharedBuffer
    buffer ig threads n = do
      [u] <- pure n.src | _ => Nothing
      count <- constI64InMap ig.nodeMap u
      guard (count > 0)
      TLArray 1 t <- pure n.ty | _ => Nothing
      let privateSlot = if hwBackend (kernelTarget kernel) == BackendPTX then LaneSlices threads else LanePrivate
      space <- case n.instr of
        InstAlloc AllocLocal => Just privateSlot
        InstAlloc AllocShared => if threads == 1 then Just privateSlot
                                 else guard (n.home == kernel.graph.root) $> BlockTile
        _ => Nothing
      pure (MkSharedBuffer n.nodeId t (cast count) space)

public export
extractGpuKernelFromFn : VerifiedKernel -> Maybe GpuKernelSpec
extractGpuKernelFromFn kernel =
  let profile = profileId (kernelTarget kernel)
  in chooseKernel kernel profile (hwProfileFor profile) Refl

||| Retain the decision and its resolved grid together. Neither the
||| graph nor the allocation table needs to be copied into the receipt.
public export
record BoundLaunch (0 kernel : VerifiedKernel) (0 args : List LaunchArg) where
  constructor Submitted
  spec : GpuKernelSpec
  grid : DispatchGrid
  0 selected : extractGpuKernelFromFn kernel = Just spec
  0 physical : evalLaunchGrid spec args = Right grid

export
bindLaunch : (kernel : VerifiedKernel) -> (args : List LaunchArg) ->
             Either LaunchError (BoundLaunch kernel args)
bindLaunch kernel args with (extractGpuKernelFromFn kernel) proof sel
  _ | Nothing = Left (ErrNoSchedule kernel.graph.fnName)
  _ | Just spec with (evalLaunchGrid spec args) proof resolved
    _ | Left err = Left err
    _ | Right grid = Right (Submitted spec grid sel resolved)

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
