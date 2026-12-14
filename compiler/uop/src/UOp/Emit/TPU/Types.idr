-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Typed IR descriptors, closed error/collective/DMA/SparseCore ADTs, proof-carrying
||| `(8, 128)` VMEM references, widened `256x256` (2x2 `128x128` sub-tile) Ironwood+
||| MXU kernel specifications, and shared plain-text MLIR builder for Google TPU v7
||| (`TPU7x` ONLY — 2 TensorCores + 4 SparseCores, 64 MiB VMEM/core, 1.2 TB/s ICI).
|||
||| Zero legacy TPU v2/v3/v4/v5/v6 enums or fallbacks. Every `VmemRef` carries an
||| erased `AlignedVregTile` witness, every `TpuKernel` carries erased `MxuTileMode`
||| + `VerifiedVmemPlan` witnesses minted once at the boundary, and SparseCore
||| Push vs Pull semaphores are distinguished by type (`SemScPushSrc`,
||| `SemScPushWrite`, `SemScPull`).
module UOp.Emit.TPU.Types

import Data.List
import Data.Nat
import Data.String
import UOp.Bits
import UOp.Op
import UOp.Proof.TpuV7
import UOp.Schedule.Spec
import UOp.Types

%default total

-- 1. Ironwood+ Data Types & Explicit Memory Hierarchy

||| Closed Google TPU element data types (Ironwood+ compute + index/packed descriptors).
public export
data TpuDType
  = TpuF8E4M3FN
  | TpuF8E5M2
  | TpuBF16
  | TpuF32
  | TpuS32
  | TpuI4Packed
  | TpuS64
  | TpuU32
  | TpuF16

public export
tpuDTypeCode : TpuDType -> Nat
tpuDTypeCode TpuF8E4M3FN = 0
tpuDTypeCode TpuF8E5M2   = 1
tpuDTypeCode TpuBF16     = 2
tpuDTypeCode TpuF32      = 3
tpuDTypeCode TpuS32      = 4
tpuDTypeCode TpuI4Packed = 5
tpuDTypeCode TpuS64      = 6
tpuDTypeCode TpuU32      = 7
tpuDTypeCode TpuF16      = 8

public export
Eq TpuDType where
  a == b = tpuDTypeCode a == tpuDTypeCode b

public export
tpuDTypeName : TpuDType -> String
tpuDTypeName TpuF8E4M3FN = "f8E4M3FN"
tpuDTypeName TpuF8E5M2   = "f8E5M2"
tpuDTypeName TpuBF16     = "bf16"
tpuDTypeName TpuF16      = "f16"
tpuDTypeName TpuF32      = "f32"
tpuDTypeName TpuS32      = "i32"
tpuDTypeName TpuI4Packed = "i4"
tpuDTypeName TpuS64      = "i64"
tpuDTypeName TpuU32      = "ui32"

public export
Show TpuDType where
  show = tpuDTypeName

public export
tpuDTypeBits : TpuDType -> Nat
tpuDTypeBits TpuF8E4M3FN = 8
tpuDTypeBits TpuF8E5M2   = 8
tpuDTypeBits TpuBF16     = 16
tpuDTypeBits TpuF16      = 16
tpuDTypeBits TpuF32      = 32
tpuDTypeBits TpuS32      = 32
tpuDTypeBits TpuI4Packed = 4
tpuDTypeBits TpuS64      = 64
tpuDTypeBits TpuU32      = 32

public export
tpuDTypeZeroLit : TpuDType -> String
tpuDTypeZeroLit TpuF8E4M3FN = "0.000000e+00"
tpuDTypeZeroLit TpuF8E5M2   = "0.000000e+00"
tpuDTypeZeroLit TpuBF16     = "0.000000e+00"
tpuDTypeZeroLit TpuF16      = "0.000000e+00"
tpuDTypeZeroLit TpuF32      = "0.000000e+00"
tpuDTypeZeroLit TpuS32      = "0"
tpuDTypeZeroLit TpuI4Packed = "0"
tpuDTypeZeroLit TpuS64      = "0"
tpuDTypeZeroLit TpuU32      = "0"

public export
tpuDTypeIsFloat : TpuDType -> Bool
tpuDTypeIsFloat TpuF8E4M3FN = True
tpuDTypeIsFloat TpuF8E5M2   = True
tpuDTypeIsFloat TpuBF16     = True
tpuDTypeIsFloat TpuF16      = True
tpuDTypeIsFloat TpuF32      = True
tpuDTypeIsFloat TpuS32      = False
tpuDTypeIsFloat TpuI4Packed = False
tpuDTypeIsFloat TpuS64      = False
tpuDTypeIsFloat TpuU32      = False

public export
tpuDTypeIsMxuInput : TpuDType -> Bool
tpuDTypeIsMxuInput TpuF8E4M3FN = True
tpuDTypeIsMxuInput TpuF8E5M2   = True
tpuDTypeIsMxuInput TpuBF16     = True
tpuDTypeIsMxuInput _           = False

||| Exact storage footprint in bytes (accounts for 2-elements-per-byte `TpuI4Packed`).
public export
tpuTensorBytes : (elems : Nat) -> TpuDType -> Nat
tpuTensorBytes elems dt = natCeilDiv (elems * tpuDTypeBits dt) 8

||| Explicit TPU v7 memory spaces (64 MiB/core VMEM, zero hardware cache fallback).
public export
data TpuMemSpace = SpaceHbm | SpaceVmem | SpaceSmem | SpaceSem

public export
Eq TpuMemSpace where
  SpaceHbm  == SpaceHbm  = True
  SpaceVmem == SpaceVmem = True
  SpaceSmem == SpaceSmem = True
  SpaceSem  == SpaceSem  = True
  _         == _         = False

public export
memSpaceAttr : TpuMemSpace -> String
memSpaceAttr SpaceHbm  = "#tpu.memory_space<hbm>"
memSpaceAttr SpaceVmem = "#tpu.memory_space<vmem>"
memSpaceAttr SpaceSmem = "#tpu.memory_space<smem>"
memSpaceAttr SpaceSem  = "#tpu.memory_space<semaphore_mem>"

public export
Show TpuMemSpace where
  show = memSpaceAttr

-- 2. Closed Error ADT & Structured 4-Field Unsupported Refusal

||| Closed rule enum classifying why a UOp graph is refused by the TPU emitter.
public export
data TpuRefusalRule
  = RuleStrictFpOrder
  | RuleContractWithoutReassoc
  | RuleReassocWithoutContract
  | RulePackedQuantizedInput
  | RuleIndexedOperand
  | RuleUnsupportedDType
  | RuleUnsupportedEpilogue
  | RuleNonStaticShape
  | RuleMalformedIr

public export
tpuRefusalRuleCode : TpuRefusalRule -> Nat
tpuRefusalRuleCode RuleStrictFpOrder          = 0
tpuRefusalRuleCode RuleContractWithoutReassoc = 1
tpuRefusalRuleCode RuleReassocWithoutContract = 2
tpuRefusalRuleCode RulePackedQuantizedInput   = 3
tpuRefusalRuleCode RuleIndexedOperand         = 4
tpuRefusalRuleCode RuleUnsupportedDType       = 5
tpuRefusalRuleCode RuleUnsupportedEpilogue    = 6
tpuRefusalRuleCode RuleNonStaticShape         = 7
tpuRefusalRuleCode RuleMalformedIr            = 8

public export
Eq TpuRefusalRule where
  a == b = tpuRefusalRuleCode a == tpuRefusalRuleCode b

public export
tpuRefusalRuleName : TpuRefusalRule -> String
tpuRefusalRuleName RuleStrictFpOrder          = "strict-fp-order"
tpuRefusalRuleName RuleContractWithoutReassoc = "fp-contract-without-reduce-reassoc"
tpuRefusalRuleName RuleReassocWithoutContract = "reduce-reassoc-without-fp-contract"
tpuRefusalRuleName RulePackedQuantizedInput   = "packed-quantized-input"
tpuRefusalRuleName RuleIndexedOperand         = "indexed-operand"
tpuRefusalRuleName RuleUnsupportedDType       = "unsupported-dtype"
tpuRefusalRuleName RuleUnsupportedEpilogue    = "unsupported-epilogue"
tpuRefusalRuleName RuleNonStaticShape         = "non-static-shape"
tpuRefusalRuleName RuleMalformedIr            = "malformed-ir"

public export
Show TpuRefusalRule where
  show = tpuRefusalRuleName

||| Structured 4-field `unsupported` refusal (`what`, `where`, `why`, `guidance`).
public export
record TpuRefusal where
  constructor MkTpuRefusal
  what      : String
  whereSite : String
  why       : TpuRefusalRule
  guidance  : String

public export
Eq TpuRefusal where
  a == b = a.what == b.what && a.whereSite == b.whereSite
        && a.why == b.why && a.guidance == b.guidance

public export
Show TpuRefusal where
  show r = "unsupported[" ++ show r.why ++ "] at " ++ r.whereSite
        ++ ": " ++ r.what ++ " (guidance: " ++ r.guidance ++ ")"

public export
data TpuEmitErr
  = ErrMisalignedVregTile Nat Nat
  | ErrMxuDimNotMultiple128 Nat
  | ErrMxuDimNotMultiple256 Nat
  | ErrVmemOverflow Nat Nat
  | ErrZeroDim
  | ErrUnsupportedUOp Op
  | ErrMalformedGraph String
  | ErrUnsupported TpuRefusal

public export
Eq TpuEmitErr where
  ErrMisalignedVregTile r1 c1 == ErrMisalignedVregTile r2 c2 = r1 == r2 && c1 == c2
  ErrMxuDimNotMultiple128 d1  == ErrMxuDimNotMultiple128 d2  = d1 == d2
  ErrMxuDimNotMultiple256 d1  == ErrMxuDimNotMultiple256 d2  = d1 == d2
  ErrVmemOverflow u1 c1       == ErrVmemOverflow u2 c2       = u1 == u2 && c1 == c2
  ErrZeroDim                  == ErrZeroDim                  = True
  ErrUnsupportedUOp o1        == ErrUnsupportedUOp o2        = o1 == o2
  ErrMalformedGraph m1        == ErrMalformedGraph m2        = m1 == m2
  ErrUnsupported r1           == ErrUnsupported r2           = r1 == r2
  _                           == _                           = False

public export
Show TpuEmitErr where
  show (ErrMisalignedVregTile r c) =
    "VMEM tile (" ++ show r ++ ", " ++ show c ++ ") violates Ironwood (8, 128) VREG alignment"
  show (ErrMxuDimNotMultiple128 d) =
    "MXU sub-tile dimension " ++ show d ++ " is not a positive multiple of 128"
  show (ErrMxuDimNotMultiple256 d) =
    "widened Ironwood MXU dimension " ++ show d ++ " is not a positive multiple of 256"
  show (ErrVmemOverflow used cap) =
    "VMEM footprint " ++ show used ++ "B exceeds static SRAM capacity " ++ show cap ++ "B"
  show ErrZeroDim =
    "TPU tensor or tile dimension must be >= 1"
  show (ErrUnsupportedUOp o) =
    "unsupported UOp in TPU v7 lowering: " ++ opName o
  show (ErrMalformedGraph msg) =
    "malformed UOp graph for TPU v7 lowering: " ++ msg
  show (ErrUnsupported r) = show r

-- 3. Typed Hardware Semaphores, HBM & Proof-Carrying VMEM References

||| Typed hardware semaphore roles, explicitly separating SparseCore Push
||| source-completion (`SemScPushSrc`), Push receiver write-visibility
||| (`SemScPushWrite`), and Pull destination-visibility (`SemScPull`).
public export
data SemKind
  = SemDma
  | SemBarrier
  | SemIciRemote
  | SemScPushSrc
  | SemScPushWrite
  | SemScPull

public export
semKindCode : SemKind -> Nat
semKindCode SemDma         = 0
semKindCode SemBarrier     = 1
semKindCode SemIciRemote   = 2
semKindCode SemScPushSrc   = 3
semKindCode SemScPushWrite = 4
semKindCode SemScPull      = 5

public export
Eq SemKind where
  a == b = semKindCode a == semKindCode b

public export
semMlirType : SemKind -> String
semMlirType SemDma = "memref<!tpu.dma_semaphore, #tpu.memory_space<semaphore_mem>>"
semMlirType _      = "memref<!tpu.semaphore, #tpu.memory_space<semaphore_mem>>"

public export
record SemId where
  constructor MkSemId
  slot : Nat
  name : String
  kind : SemKind

public export
Eq SemId where
  a == b = a.slot == b.slot && a.name == b.name && a.kind == b.kind

public export
record HbmRef where
  constructor MkHbmRef
  refId : Nat
  name  : String
  rows  : Nat
  cols  : Nat
  dtype : TpuDType

public export
Eq HbmRef where
  a == b = a.refId == b.refId && a.name == b.name
        && a.rows == b.rows && a.cols == b.cols && a.dtype == b.dtype

||| Proof-carrying on-chip VMEM tile descriptor.
||| The erased `AlignedVregTile rows cols` witness makes `(8, 128)`-misaligned
||| VMEM buffers unrepresentable anywhere downstream.
public export
record VmemRef where
  constructor MkVmemRef
  refId     : Nat
  name      : String
  rows      : Nat
  cols      : Nat
  dtype     : TpuDType
  span      : VmemSpan
  phase     : PhaseLifetime
  0 aligned : AlignedVregTile rows cols

public export
Eq VmemRef where
  a == b = a.refId == b.refId && a.name == b.name
        && a.rows == b.rows && a.cols == b.cols
        && a.dtype == b.dtype && a.span == b.span && a.phase == b.phase

public export
vmemRefBytes : VmemRef -> Nat
vmemRefBytes v = tpuTensorBytes (v.rows * v.cols) v.dtype

||| Parse and mint an `(8, 128)`-aligned `VmemRef` once at the boundary.
public export
mkVmemRef : (refId : Nat) -> (name : String) -> (rows, cols : Nat) ->
            TpuDType -> (offsetBytes : Nat) -> PhaseLifetime -> Either TpuEmitErr VmemRef
mkVmemRef rid nm r c dt off ph =
  case parseAlignedVregTile r c of
    Nothing  => Left (ErrMisalignedVregTile r c)
    Just ok  =>
      let sz = tpuTensorBytes (r * c) dt
      in Right (MkVmemRef rid nm r c dt (MkVmemSpan off sz) ph ok)

-- 4. 3D-Torus ICI Collectives, Async DMA Ops, and Asymmetric SparseCore Ops

||| Ironwood+ 3D-torus Inter-Chip Interconnect (ICI) axes (`1.2 TB/s` total).
public export
data IciAxis = IciAxisX | IciAxisY | IciAxisZ

public export
Eq IciAxis where
  IciAxisX == IciAxisX = True
  IciAxisY == IciAxisY = True
  IciAxisZ == IciAxisZ = True
  _        == _        = False

public export
iciAxisName : IciAxis -> String
iciAxisName IciAxisX = "x"
iciAxisName IciAxisY = "y"
iciAxisName IciAxisZ = "z"

public export
Show IciAxis where
  show = iciAxisName

public export
data IciReduceOp = IciSum | IciMax | IciMin

public export
Eq IciReduceOp where
  IciSum == IciSum = True
  IciMax == IciMax = True
  IciMin == IciMin = True
  _      == _      = False

public export
iciReduceMlirOp : IciReduceOp -> String
iciReduceMlirOp IciSum = "stablehlo.add"
iciReduceMlirOp IciMax = "stablehlo.maximum"
iciReduceMlirOp IciMin = "stablehlo.minimum"

||| Closed cross-chip 3D-torus ICI collective descriptor (StableHLO + Mosaic RDMA).
public export
data IciCollective : Type where
  CollAllReduce         : (op : IciReduceOp) -> (axis : IciAxis) ->
                          (replicaGroups : List (List Nat)) -> (channelId : Nat) ->
                          IciCollective
  CollAllToAll          : (splitDim : Nat) -> (concatDim : Nat) -> (splitCount : Nat) ->
                          (axis : IciAxis) -> (replicaGroups : List (List Nat)) ->
                          (channelId : Nat) -> IciCollective
  CollCollectivePermute : (axis : IciAxis) -> (sourceTargetPairs : List (Nat, Nat)) ->
                          (channelId : Nat) -> IciCollective
  CollRemoteRdma        : (axis : IciAxis) -> (srcChip : Nat) -> (dstChip : Nat) ->
                          (sendSem : SemId) -> (recvSem : SemId) -> IciCollective

||| Typed async DMA transfer op (HBM <-> VMEM or cross-chip ICI RDMA).
public export
data DmaOp : Type where
  DmaHbmToVmem : (src : HbmRef) -> (rowIdx : String) -> (colIdx : String) ->
                 (dst : VmemRef) -> (sem : SemId) -> DmaOp
  DmaVmemToHbm : (src : VmemRef) -> (dst : HbmRef) -> (rowIdx : String) -> (colIdx : String) ->
                 (sem : SemId) -> DmaOp
  DmaIciRemote : (src : VmemRef) -> (dst : VmemRef) -> (axis : IciAxis) ->
                 (targetChip : Nat) -> (sendSem : SemId) -> (recvSem : SemId) -> DmaOp
  DmaWait      : (hbm : HbmRef) -> (vmem : VmemRef) -> (sem : SemId) -> DmaOp

||| Auxiliary SparseCore (4 per Ironwood chip) irregular ops carrying asymmetric
||| Push (`pushSrcSem` + receiver `pushWriteSem`) vs Pull (`pullSem`) semaphores.
public export
data SparseCoreOp : Type where
  ScMoETopKRoute    : (numTokens : Nat) -> (numExperts : Nat) -> (topK : Nat) ->
                      (logitsVmem : VmemRef) -> (indicesVmem : VmemRef) ->
                      (weightsVmem : VmemRef) ->
                      (pushSrcSem : SemId) -> (pushWriteSem : SemId) -> (pullSem : SemId) ->
                      SparseCoreOp
  ScPullGather      : (tableHbm : HbmRef) -> (indicesVmem : VmemRef) -> (outVmem : VmemRef) ->
                      (pullSem : SemId) -> SparseCoreOp
  ScPushScatter     : (updatesVmem : VmemRef) -> (indicesVmem : VmemRef) -> (tableHbm : HbmRef) ->
                      (pushSrcSem : SemId) -> (pushWriteSem : SemId) -> SparseCoreOp
  ScPagedKvIndirect : (kvCacheHbm : HbmRef) -> (pageTableVmem : VmemRef) -> (outKvVmem : VmemRef) ->
                      (pageSize : Nat) ->
                      (pushSrcSem : SemId) -> (pushWriteSem : SemId) -> (pullSem : SemId) ->
                      SparseCoreOp

-- 5. Closed Pipeline / Layer / MXU Mode / Epilogue & Proof-Carrying `TpuKernel`

public export
data PipelineMode = SingleStage | DoubleBuffered

public export
Eq PipelineMode where
  SingleStage    == SingleStage    = True
  DoubleBuffered == DoubleBuffered = True
  _              == _              = False

||| Layer execution mode (`0` layers is unrepresentable by construction).
public export
data LayerSchedule
  = SingleLayer
  | PersistentLayers Nat

public export
Eq LayerSchedule where
  SingleLayer        == SingleLayer        = True
  PersistentLayers a == PersistentLayers b = a == b
  _                  == _                  = False

public export
layerCount : LayerSchedule -> Nat
layerCount SingleLayer          = 1
layerCount (PersistentLayers k) = S (S k)

public export
layerScheduleFromNat : Nat -> LayerSchedule
layerScheduleFromNat Z         = SingleLayer
layerScheduleFromNat (S Z)     = SingleLayer
layerScheduleFromNat (S (S k)) = PersistentLayers k

||| Proof-carrying Ironwood MXU tiling mode:
||| - `Mxu256Native`: widened `256x256` Ironwood native MXU (composed of `2x2` `128x128` sub-tiles)
||| - `Mxu128SubTile`: `128x128` VREG-aligned sub-tile (single quadrant of the `256x256` MXU)
public export
data MxuTileMode : (m, n, k : Nat) -> Type where
  Mxu256Native  : (0 ok256 : Mxu256TileShape m n k) -> MxuTileMode m n k
  Mxu128SubTile : (0 ok128 : MxuTileShape m n k)    -> MxuTileMode m n k

public export
mxuModeIs256 : MxuTileMode m n k -> Bool
mxuModeIs256 (Mxu256Native _)  = True
mxuModeIs256 (Mxu128SubTile _) = False

public export
0 mxuModeToSubTile : MxuTileMode m n k -> MxuTileShape m n k
mxuModeToSubTile (Mxu256Native ok)  = mxu256ImpliesSubTile ok
mxuModeToSubTile (Mxu128SubTile ok) = ok

public export
0 mxuModeAlignedA : MxuTileMode m n k -> AlignedVregTile m k
mxuModeAlignedA (Mxu256Native ok)  = Builtin.fst (mxu256ImpliesVregAligned ok)
mxuModeAlignedA (Mxu128SubTile ok) = Builtin.fst (mxuImpliesVregAligned ok)

public export
0 mxuModeAlignedB : MxuTileMode m n k -> AlignedVregTile k n
mxuModeAlignedB (Mxu256Native ok)  = Builtin.fst (Builtin.snd (mxu256ImpliesVregAligned ok))
mxuModeAlignedB (Mxu128SubTile ok) = Builtin.fst (Builtin.snd (mxuImpliesVregAligned ok))

public export
0 mxuModeAlignedC : MxuTileMode m n k -> AlignedVregTile m n
mxuModeAlignedC (Mxu256Native ok)  = Builtin.snd (Builtin.snd (mxu256ImpliesVregAligned ok))
mxuModeAlignedC (Mxu128SubTile ok) = Builtin.snd (Builtin.snd (mxuImpliesVregAligned ok))

public export
data TpuEpilogue
  = TpuEpiNone
  | TpuEpiRelu
  | TpuEpiSilu
  | TpuEpiBiasAdd String
  | TpuEpiRmsNorm String

public export
Eq TpuEpilogue where
  TpuEpiNone      == TpuEpiNone      = True
  TpuEpiRelu      == TpuEpiRelu      = True
  TpuEpiSilu      == TpuEpiSilu      = True
  TpuEpiBiasAdd a == TpuEpiBiasAdd b = a == b
  TpuEpiRmsNorm a == TpuEpiRmsNorm b = a == b
  _               == _               = False

||| Complete proof-carrying Google TPU v7 Ironwood+ (`TPU7x`) kernel descriptor.
||| Carries erased witnesses for widened `256x256` (or `128x128` sub-tile) MXU
||| divisibility and static 64 MiB/core VMEM capacity (double-buffered stages +
||| persistent accum + phase overlays).
public export
record TpuKernel where
  constructor MkTpuKernel
  kernelName     : String
  profile        : TpuV7Profile
  layers         : LayerSchedule
  pipeline       : PipelineMode
  mDim           : Nat
  nDim           : Nat
  kDim           : Nat
  tileM          : Nat
  tileN          : Nat
  tileK          : Nat
  mxuMode        : MxuTileMode tileM tileN tileK
  inDType        : TpuDType
  accDType       : TpuDType
  outDType       : TpuDType
  vmemPlan       : VerifiedVmemPlan
  hbmInputs      : List HbmRef
  hbmOutputs     : List HbmRef
  vmemBuffers    : List VmemRef
  semaphores     : List SemId
  iciCollectives : List IciCollective
  sparseCoreOps  : List SparseCoreOp
  epilogue       : TpuEpilogue

||| Specification passed at the compiler boundary to construct a verified `TpuKernel`.
public export
record TpuKernelSpec where
  constructor MkTpuKernelSpec
  kernelName      : String
  numLayers       : Nat
  pipeline        : PipelineMode
  mDim            : Nat
  nDim            : Nat
  kDim            : Nat
  tileM           : Nat
  tileN           : Nat
  tileK           : Nat
  inDType         : TpuDType
  outDType        : TpuDType
  vmemCapBytes    : Nat
  phaseScratches  : List (String, Nat, Nat, TpuDType)
  iciCollectives  : List IciCollective
  enableSparseMoE : Bool
  moeExperts      : Nat
  moeTopK         : Nat
  epilogue        : TpuEpilogue

||| Boundary parser & verifier: validates `256x256` Ironwood native MXU (or
||| `128x128` sub-tile) divisibility, `(8, 128)` VREG alignment on every VMEM
||| buffer, and static VMEM SRAM capacity once, minting a proof-carrying `TpuKernel`.
public export
buildTpuKernel : TpuKernelSpec -> Either TpuEmitErr TpuKernel
buildTpuKernel sp = do
  if sp.mDim == 0 || sp.nDim == 0 || sp.kDim == 0
    then Left ErrZeroDim
    else Right ()
  if sp.inDType == TpuF16 || sp.outDType == TpuF16
    then Left (ErrUnsupported (MkTpuRefusal "native MXU lowering cannot directly consume or produce f16 storage"
           sp.kernelName RuleUnsupportedDType "use StableHLO with explicit f16 widening and f32 output"))
    else Right ()
  mxuM <- case parseMxu256TileShape sp.tileM sp.tileN sp.tileK of
            Just ok256 => Right (Mxu256Native ok256)
            Nothing =>
              case parseMxuTileShape sp.tileM sp.tileN sp.tileK of
                Just ok128 => Right (Mxu128SubTile ok128)
                Nothing =>
                  if natMod sp.tileM 128 /= 0 || sp.tileM == 0 then Left (ErrMxuDimNotMultiple128 sp.tileM)
                  else if natMod sp.tileN 128 /= 0 || sp.tileN == 0 then Left (ErrMxuDimNotMultiple128 sp.tileN)
                  else Left (ErrMxuDimNotMultiple128 sp.tileK)
  let bytesA     = tpuTensorBytes (sp.tileM * sp.tileK) sp.inDType
      bytesB     = tpuTensorBytes (sp.tileK * sp.tileN) sp.inDType
      stageBytes = bytesA + bytesB
      accumBytes = tpuTensorBytes (sp.tileM * sp.tileN) TpuF32
      scIdxBytes = tpuTensorBytes (sp.tileM * 128) TpuS32
      scWgtBytes = tpuTensorBytes (sp.tileM * 128) TpuF32
      scGatBytes = tpuTensorBytes (sp.tileM * sp.tileN) sp.inDType
      scPhaseSz  = if sp.enableSparseMoE then [scIdxBytes + scWgtBytes + scGatBytes] else []
      phaseSizes = map (\(_, r, c, dt) => tpuTensorBytes (r * c) dt) sp.phaseScratches ++ scPhaseSz
      rawPlan    = MkDoubleBufOverlayPlan stageBytes accumBytes phaseSizes sp.vmemCapBytes
  vPlan <- case parseVerifiedVmemPlan rawPlan of
             Just vp => Right vp
             Nothing => Left (ErrVmemOverflow (peakVmemBytes rawPlan) sp.vmemCapBytes)
  let vA0   = MkVmemRef 0 "vmem_a_s0" sp.tileM sp.tileK sp.inDType
                (MkVmemSpan 0 bytesA) Resident (mxuModeAlignedA mxuM)
      vB0   = MkVmemRef 1 "vmem_b_s0" sp.tileK sp.tileN sp.inDType
                (MkVmemSpan bytesA bytesB) Resident (mxuModeAlignedB mxuM)
      vA1   = MkVmemRef 2 "vmem_a_s1" sp.tileM sp.tileK sp.inDType
                (MkVmemSpan stageBytes bytesA) Resident (mxuModeAlignedA mxuM)
      vB1   = MkVmemRef 3 "vmem_b_s1" sp.tileK sp.tileN sp.inDType
                (MkVmemSpan (stageBytes + bytesA) bytesB) Resident (mxuModeAlignedB mxuM)
      vAcc  = MkVmemRef 4 "vmem_acc" sp.tileM sp.tileN TpuF32
                (MkVmemSpan (stageBytes + stageBytes) accumBytes) Resident (mxuModeAlignedC mxuM)
      ovBase = overlayBase rawPlan
      scPhaseId = length sp.phaseScratches
  phaseRefs <- buildPhaseRefs 5 0 ovBase sp.phaseScratches
  let hbmA     = MkHbmRef 0 "hbm_lhs" sp.mDim sp.kDim sp.inDType
      hbmB     = MkHbmRef 1 "hbm_rhs" sp.kDim sp.nDim sp.inDType
      hbmOut   = MkHbmRef 2 "hbm_out" sp.mDim sp.nDim sp.outDType
      hbmExp   = MkHbmRef 3 "hbm_moe_table" sp.kDim sp.nDim sp.inDType
      semD0    = MkSemId 0 "sem_dma_s0" SemDma
      semD1    = MkSemId 1 "sem_dma_s1" SemDma
      semOut   = MkSemId 2 "sem_dma_out" SemDma
      semPh    = MkSemId 3 "sem_phase_barrier" SemBarrier
      semIciS  = MkSemId 4 "sem_ici_send" SemIciRemote
      semIciR  = MkSemId 5 "sem_ici_recv" SemIciRemote
      semScSrc = MkSemId 6 "sem_sc_push_src" SemScPushSrc
      semScWr  = MkSemId 7 "sem_sc_push_write" SemScPushWrite
      semScPl  = MkSemId 8 "sem_sc_pull_done" SemScPull
  scOps <- if sp.enableSparseMoE
             then do
               -- Strictly non-overlapping sub-spans inside dedicated SparseCore phase `scPhaseId`
               idxRef <- mkVmemRef 100 "vmem_moe_idx" sp.tileM 128 TpuS32
                           ovBase (OnlyPhase scPhaseId)
               wgtRef <- mkVmemRef 101 "vmem_moe_wgt" sp.tileM 128 TpuF32
                           (ovBase + scIdxBytes) (OnlyPhase scPhaseId)
               gatRef <- mkVmemRef 102 "vmem_moe_gather" sp.tileM sp.tileN sp.inDType
                           (ovBase + scIdxBytes + scWgtBytes) (OnlyPhase scPhaseId)
               Right [ ScMoETopKRoute sp.tileM sp.moeExperts sp.moeTopK vAcc idxRef wgtRef semScSrc semScWr semScPl
                     , ScPullGather hbmExp idxRef gatRef semScPl
                     ]
             else Right []
  let hbmIns = if sp.enableSparseMoE then [hbmA, hbmB, hbmExp] else [hbmA, hbmB]
  Right (MkTpuKernel
    sp.kernelName
    tpuV7Ironwood
    (layerScheduleFromNat sp.numLayers)
    sp.pipeline
    sp.mDim sp.nDim sp.kDim
    sp.tileM sp.tileN sp.tileK
    mxuM
    sp.inDType TpuF32 sp.outDType
    vPlan
    hbmIns
    [hbmOut]
    ([vA0, vB0, vA1, vB1, vAcc] ++ phaseRefs)
    [semD0, semD1, semOut, semPh, semIciS, semIciR, semScSrc, semScWr, semScPl]
    sp.iciCollectives
    scOps
    sp.epilogue)
  where
    buildPhaseRefs : Nat -> Nat -> Nat -> List (String, Nat, Nat, TpuDType) -> Either TpuEmitErr (List VmemRef)
    buildPhaseRefs _ _ _ [] = Right []
    buildPhaseRefs rid ph baseOff ((nm, r, c, dt) :: rest) = do
      vr   <- mkVmemRef rid nm r c dt baseOff (OnlyPhase ph)
      more <- buildPhaseRefs (S rid) (S ph) baseOff rest
      Right (vr :: more)

-- 6. Shared Plain-Text MLIR Type Formatting & Builder (Zero C++ / Zero MLIR Libs)

public export
joinWith : String -> List String -> String
joinWith _   []        = ""
joinWith _   [x]       = x
joinWith sep (x :: xs) = x ++ sep ++ joinWith sep xs

public export
formatDims : List Nat -> String
formatDims [] = ""
formatDims ds = joinWith "x" (map show ds) ++ "x"

public export
formatTensorTy : List Nat -> TpuDType -> String
formatTensorTy dims dt = "tensor<" ++ formatDims dims ++ tpuDTypeName dt ++ ">"

public export
formatVectorTy : List Nat -> TpuDType -> String
formatVectorTy dims dt = "vector<" ++ formatDims dims ++ tpuDTypeName dt ++ ">"

public export
formatMemRefTy : List Nat -> TpuDType -> TpuMemSpace -> String
formatMemRefTy dims dt sp =
  "memref<" ++ formatDims dims ++ tpuDTypeName dt ++ ", " ++ memSpaceAttr sp ++ ">"

public export
formatReplicaGroups : List (List Nat) -> String
formatReplicaGroups gs =
  let rows  = map (\g => "[" ++ joinWith ", " (map show g) ++ "]") gs
      nRows = length gs
      nCols : Nat = case gs of [] => Z; (g :: _) => length g
  in "dense<[" ++ joinWith ", " rows ++ "]> : tensor<" ++ show nRows ++ "x" ++ show nCols ++ "xi64>"

public export
formatSourceTargetPairs : List (Nat, Nat) -> String
formatSourceTargetPairs ps =
  let rows = map (\(s, t) => "[" ++ show s ++ ", " ++ show t ++ "]") ps
  in "dense<[" ++ joinWith ", " rows ++ "]> : tensor<" ++ show (length ps) ++ "x2xi64>"

public export
indentMlir : Nat -> String
indentMlir Z     = ""
indentMlir (S k) = "  " ++ indentMlir k

public export
record MlirBuilder where
  constructor MkMlirBuilder
  linesRev : List String
  nextSsa  : Nat

public export
initMlirBuilder : MlirBuilder
initMlirBuilder = MkMlirBuilder [] 0

public export
emitMlirLine : Nat -> String -> MlirBuilder -> MlirBuilder
emitMlirLine ind txt b = { linesRev := (indentMlir ind ++ txt) :: b.linesRev } b

public export
emitMlirLines : Nat -> List String -> MlirBuilder -> MlirBuilder
emitMlirLines ind ls b = foldl (\acc, l => emitMlirLine ind l acc) b ls

public export
freshSsa : String -> MlirBuilder -> (String, MlirBuilder)
freshSsa pfx b = ("%" ++ pfx ++ "_" ++ show b.nextSsa, { nextSsa := S b.nextSsa } b)

public export
finishMlir : MlirBuilder -> String
finishMlir b = joinWith "\n" (reverse b.linesRev) ++ "\n"

-- 7. Arithmetic Permission Contract, Execution-Rung Tag & Device Binding Plan

||| A TPU dot may contract and reorder. A tree reduction only reorders.
public export
data TpuArithContract
  = ArithExactInt
  | ArithFpExactOrder
  | ArithFpContractOnly
  | ArithFpReassocOnly
  | ArithFpContractReassoc

public export
tpuArithContractCode : TpuArithContract -> Nat
tpuArithContractCode ArithExactInt          = 0
tpuArithContractCode ArithFpExactOrder      = 1
tpuArithContractCode ArithFpContractOnly    = 2
tpuArithContractCode ArithFpReassocOnly     = 3
tpuArithContractCode ArithFpContractReassoc = 4

public export
Eq TpuArithContract where
  a == b = tpuArithContractCode a == tpuArithContractCode b

public export
tpuArithContractName : TpuArithContract -> String
tpuArithContractName ArithExactInt          = "exact-int"
tpuArithContractName ArithFpExactOrder      = "fp-exact-order"
tpuArithContractName ArithFpContractOnly    = "fp-contract-only"
tpuArithContractName ArithFpReassocOnly     = "fp-reduce-reassoc-only"
tpuArithContractName ArithFpContractReassoc = "fp-contract-and-reduce-reassoc"

public export
Show TpuArithContract where
  show = tpuArithContractName

||| Only these two permissions affect the order of an exact row fold or dot.
public export
tpuFpArithmetic : FpContract -> TpuArithContract
tpuFpArithmetic fp =
  case (fp.allowFma, fp.allowReassoc) of
       (False, False) => ArithFpExactOrder
       (True,  False) => ArithFpContractOnly
       (False, True)  => ArithFpReassocOnly
       (True,  True)  => ArithFpContractReassoc

||| Floating-point TPU dots can fuse multiply-adds and reorder the reduction.
||| Each transformation needs its own permission.
export
requireDotArith : String -> Bool -> TpuArithContract -> Either TpuEmitErr TpuArithContract
requireDotArith _ False _ = Right ArithExactInt
requireDotArith site True arith =
  case arith of
    ArithExactInt => reject RuleStrictFpOrder
      "a floating-point dot requires a floating-point contract"
      "supply ArithFpContractReassoc"
    ArithFpExactOrder => reject RuleStrictFpOrder
      "an ordered dot forbids contraction and reassociation"
      "enable both FMA contraction and reassociation on the reduction"
    ArithFpContractOnly => reject RuleContractWithoutReassoc
      "the dot requires reduction reassociation"
      "also enable reassociation on the reduction"
    ArithFpReassocOnly => reject RuleReassocWithoutContract
      "the dot requires multiply-add contraction"
      "also enable FMA contraction on the reduction"
    ArithFpContractReassoc => Right ArithFpContractReassoc
  where
    reject : TpuRefusalRule -> String -> String -> Either TpuEmitErr TpuArithContract
    reject rule what guidance = Left (ErrUnsupported (MkTpuRefusal what site rule guidance))

||| Explicit serialized program format emitted by the pure Idris StableHLO backend.
||| Portable VHLO bytecode is intentionally omitted until a true VHLO serializer exists,
||| making mislabeling plain MLIR text as VHLO unrepresentable.
public export
data TpuProgramFormat = FormatStableHloTextV1

public export
Eq TpuProgramFormat where
  FormatStableHloTextV1 == FormatStableHloTextV1 = True

public export
tpuProgramFormatId : TpuProgramFormat -> String
tpuProgramFormatId FormatStableHloTextV1 = "stablehlo-text-v1"

public export
tpuPjrtFormatName : TpuProgramFormat -> String
tpuPjrtFormatName FormatStableHloTextV1 = "mlir"

public export
Show TpuProgramFormat where
  show = tpuProgramFormatId

||| Closed execution-rung evidence status. Pure emitters ONLY produce `RungEmitted`;
||| higher rungs require live PJRT plugin/device evidence from `runtime/Tpu/Pjrt.cc`.
public export
data TpuExecRung
  = RungEmitted
  | RungPjrtAccepted
  | RungPjrtLaunched
  | RungPjrtCompleted
  | RungPjrtTimed

public export
tpuExecRungCode : TpuExecRung -> Nat
tpuExecRungCode RungEmitted       = 0
tpuExecRungCode RungPjrtAccepted  = 1
tpuExecRungCode RungPjrtLaunched  = 2
tpuExecRungCode RungPjrtCompleted = 3
tpuExecRungCode RungPjrtTimed     = 4

public export
Eq TpuExecRung where
  a == b = tpuExecRungCode a == tpuExecRungCode b

public export
tpuExecRungName : TpuExecRung -> String
tpuExecRungName RungEmitted       = "emitted"
tpuExecRungName RungPjrtAccepted  = "accepted"
tpuExecRungName RungPjrtLaunched  = "launched"
tpuExecRungName RungPjrtCompleted = "completed"
tpuExecRungName RungPjrtTimed     = "timed"

public export
Show TpuExecRung where
  show = tpuExecRungName

||| Closed argument/buffer ownership role in a TPU device binding plan.
public export
data TpuArgRole
  = ReadOnlyWeight
  | MutableState
  | CallerInput
  | CallerOutput

public export
tpuArgRoleCode : TpuArgRole -> Nat
tpuArgRoleCode ReadOnlyWeight = 0
tpuArgRoleCode MutableState   = 1
tpuArgRoleCode CallerInput    = 2
tpuArgRoleCode CallerOutput   = 3

public export
Eq TpuArgRole where
  a == b = tpuArgRoleCode a == tpuArgRoleCode b

public export
tpuArgRoleName : TpuArgRole -> String
tpuArgRoleName ReadOnlyWeight = "ReadOnlyWeight"
tpuArgRoleName MutableState   = "MutableState"
tpuArgRoleName CallerInput    = "CallerInput"
tpuArgRoleName CallerOutput   = "CallerOutput"

public export
Show TpuArgRole where
  show = tpuArgRoleName

||| Explicit generation-agnostic MXU padding & masking note attached to each binding.
||| TPU MXU geometry varies by generation (e.g. 128x128 on v4/v5e/v5p, 256x256 via
||| 2x2 128x128 sub-tiles on v6e/v7); logical ABI shapes stay unpadded and XLA
||| inserts generation-specific MXU padding/masking internally.
public export
record TpuMxuPaddingNote where
  constructor MkTpuMxuPaddingNote
  logicalDims    : List Nat
  vregSublanes   : Nat
  vregLanes      : Nat
  zeroExtentSafe : Bool
  mxuNote        : String

public export
Eq TpuMxuPaddingNote where
  a == b = a.logicalDims == b.logicalDims
        && a.vregSublanes == b.vregSublanes
        && a.vregLanes == b.vregLanes
        && a.zeroExtentSafe == b.zeroExtentSafe
        && a.mxuNote == b.mxuNote

||| Construct a generation-agnostic MXU padding/masking note for a logical shape.
public export
mkTpuMxuPaddingNote : List Nat -> TpuMxuPaddingNote
mkTpuMxuPaddingNote dims =
  let hasZero = any (== 0) dims
      note =
        if hasZero
          then "zero-extent logical shape; no MXU tile execution or HBM payload transfer required"
          else "logical shape preserved unpadded at StableHLO boundary; MXU tile geometry varies by TPU generation (e.g. 128x128 or 256x256) and XLA applies target-specific padding/masking internally"
  in MkTpuMxuPaddingNote dims v7Sublanes v7Lanes True note

||| Single input or output argument binding inside a `TpuBindingPlan`.
public export
record TpuArgBinding where
  constructor MkTpuArgBinding
  argIndex      : Nat
  argName       : String
  role          : TpuArgRole
  logicalDType  : TpuDType
  physicalDType : TpuDType
  logicalShape  : List Nat
  physicalShape : List Nat
  aliasOf       : Maybe Nat
  alignBytes    : Nat
  paddingNote   : TpuMxuPaddingNote

public export
Eq TpuArgBinding where
  a == b = a.argIndex == b.argIndex
        && a.argName == b.argName
        && a.role == b.role
        && a.logicalDType == b.logicalDType
        && a.physicalDType == b.physicalDType
        && a.logicalShape == b.logicalShape
        && a.physicalShape == b.physicalShape
        && a.aliasOf == b.aliasOf
        && a.alignBytes == b.alignBytes
        && a.paddingNote == b.paddingNote

||| Explicit device binding plan emitted alongside every StableHLO text artifact.
public export
record TpuBindingPlan where
  constructor MkTpuBindingPlan
  moduleName    : String
  entryFunction : String
  programFormat : TpuProgramFormat
  pjrtFormat    : String
  execRung      : TpuExecRung
  arithContract : TpuArithContract
  numPartitions : Nat
  numReplicas   : Nat
  argBindings   : List TpuArgBinding
  outBindings   : List TpuArgBinding
  mxuPolicyNote : String

public export
Eq TpuBindingPlan where
  a == b = a.moduleName == b.moduleName
        && a.entryFunction == b.entryFunction
        && a.programFormat == b.programFormat
        && a.pjrtFormat == b.pjrtFormat
        && a.execRung == b.execRung
        && a.arithContract == b.arithContract
        && a.numPartitions == b.numPartitions
        && a.numReplicas == b.numReplicas
        && a.argBindings == b.argBindings
        && a.outBindings == b.outBindings
        && a.mxuPolicyNote == b.mxuPolicyNote

||| Default generation-agnostic MXU policy description for `TpuBindingPlan`.
public export
defaultTpuMxuPolicyNote : String
defaultTpuMxuPolicyNote =
  "MXU geometry varies across TPU generations (128x128 on v4/v5, 256x256 2x2 sub-tiles on v6e/v7); StableHLO preserves exact logical extents without hardcoded padding and relies on XLA target lowering for MXU padding/masking."

||| Combined StableHLO text artifact and device binding plan (`execRung = RungEmitted`).
public export
record TpuEmitArtifact where
  constructor MkTpuEmitArtifact
  stableHloText : String
  bindingPlan   : TpuBindingPlan

public export
Eq TpuEmitArtifact where
  a == b = a.stableHloText == b.stableHloText && a.bindingPlan == b.bindingPlan

formatShapeBracket : List Nat -> String
formatShapeBracket ds = "[" ++ joinWith ", " (map show ds) ++ "]"

formatBindingLine : String -> TpuArgBinding -> String
formatBindingLine tag b =
  tag ++ "[" ++ show b.argIndex ++ "] "
    ++ "name=" ++ b.argName
    ++ " role=" ++ show b.role
    ++ " logical_dtype=" ++ show b.logicalDType
    ++ " physical_dtype=" ++ show b.physicalDType
    ++ " logical_shape=" ++ formatShapeBracket b.logicalShape
    ++ " physical_shape=" ++ formatShapeBracket b.physicalShape
    ++ " alias_of=" ++ maybe "none" show b.aliasOf
    ++ " align_bytes=" ++ show b.alignBytes
    ++ " zero_extent_safe=" ++ (if b.paddingNote.zeroExtentSafe then "true" else "false")
    ++ " mxu_note=\"" ++ b.paddingNote.mxuNote ++ "\""

||| Deterministic human-readable serializer for `TpuBindingPlan`.
public export
emitTpuBindingPlan : TpuBindingPlan -> String
emitTpuBindingPlan p =
  let hdr =
        [ "tpu_binding_plan_v1"
        , "module=" ++ p.moduleName
        , "entry=" ++ p.entryFunction
        , "program_format=" ++ tpuProgramFormatId p.programFormat
        , "pjrt_format=" ++ p.pjrtFormat
        , "execution_rung=" ++ show p.execRung
        , "arith_contract=" ++ show p.arithContract
        , "num_partitions=" ++ show p.numPartitions
        , "num_replicas=" ++ show p.numReplicas
        , "mxu_policy=\"" ++ p.mxuPolicyNote ++ "\""
        ]
      ins  = map (formatBindingLine "arg") p.argBindings
      outs = map (formatBindingLine "out") p.outBindings
  in joinWith "\n" (hdr ++ ins ++ outs) ++ "\n"
