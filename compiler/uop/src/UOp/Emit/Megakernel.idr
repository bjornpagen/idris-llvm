-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Persistent megakernel planner, interval-graph scratchpad overlay allocator,
||| and linear tile-scoreboard / async stage-ring protocol verifier across our
||| three compute targets:
||| - `MegaPtxSm86`: 2x NVIDIA RTX 3090 (sm_86, 82 persistent CTAs, 99 KiB smem,
|||   Hazy Research 6x16 KiB = 96 KiB paged SMEM ring buffer OR phase overlay,
|||   Controller/Loader/Consumer/Storer warp specialization, .gpu tile scoreboards,
|||   .sys one-sided NVLink peer epoch stores)
||| - `MegaTpuV7`: Google TPU v7 Ironwood (`TPU7x`: 2 TensorCores + 4 SparseCores,
|||   64 MiB VMEM/TC, 256x256 FP8 MXU, (8, 128) tile alignment, 1.2 TB/s 3D-torus ICI,
|||   double-buffered HBM<->VMEM DMA, SparseCore Push [WaitWrite] vs Pull streams)
||| - `MegaMetalM6`: Apple Silicon M6 GPU (single-encoded MTLIndirectCommandBuffer /
|||   Metal 4 graph + intra-threadgroup fusion, 32 KiB TG SRAM, 64x128 WMMA tiles,
|||   statically forbidding cross-TG atomic spinlocks)
|||
||| All invariants are checked once at the boundary and carried as erased (`0`)
||| proofs inside `VerifiedOverlay`, `VerifiedSync`, and `VerifiedMegakernel`.
module UOp.Emit.Megakernel

import Data.List
import Data.Nat
import UOp.Schedule.Legality
import UOp.Schedule.Spec
import UOp.TargetProofs

%default total

-- ============================================================================
-- 1. Honest Asymmetric Target Models & Hardware Spec Table
-- ============================================================================

||| Closed three-target megakernel compute stack.
public export
data MegaTarget
  = MegaPtxSm86
  | MegaTpuV7
  | MegaMetalM6

public export
Eq MegaTarget where
  MegaPtxSm86 == MegaPtxSm86 = True
  MegaTpuV7   == MegaTpuV7   = True
  MegaMetalM6 == MegaMetalM6 = True
  _           == _           = False

public export
Show MegaTarget where
  show MegaPtxSm86 = "ptx-sm86"
  show MegaTpuV7   = "tpu-v7"
  show MegaMetalM6 = "metal-m6"

||| Named single-base scratchpad union arena for each target.
public export
data ScratchArenaKind
  = ScratchSmemUnion
  | ScratchVmemUnion
  | ScratchTgUnion

public export
Eq ScratchArenaKind where
  ScratchSmemUnion == ScratchSmemUnion = True
  ScratchVmemUnion == ScratchVmemUnion = True
  ScratchTgUnion   == ScratchTgUnion   = True
  _                == _                = False

public export
Show ScratchArenaKind where
  show ScratchSmemUnion = "smem_union"
  show ScratchVmemUnion = "vmem_union"
  show ScratchTgUnion   = "tg_sram_union"

||| Closed warp-specialization roles for persistent PTX megakernels (MPK / No Bubbles).
public export
data WarpRole
  = WarpController
  | WarpLoader
  | WarpConsumer
  | WarpStorer

public export
Eq WarpRole where
  WarpController == WarpController = True
  WarpLoader     == WarpLoader     = True
  WarpConsumer   == WarpConsumer   = True
  WarpStorer     == WarpStorer     = True
  _              == _              = False

public export
Show WarpRole where
  show WarpController = "controller"
  show WarpLoader     = "loader"
  show WarpConsumer   = "consumer"
  show WarpStorer     = "storer"

||| Explicit 4-role warp partition inside a persistent Ampere CTA.
public export
record WarpRoleSplit where
  constructor MkWarpRoleSplit
  controllerWarps : Nat
  loaderWarps     : Nat
  consumerWarps   : Nat
  storerWarps     : Nat

public export
Eq WarpRoleSplit where
  a == b = a.controllerWarps == b.controllerWarps
        && a.loaderWarps     == b.loaderWarps
        && a.consumerWarps   == b.consumerWarps
        && a.storerWarps     == b.storerWarps

public export
Show WarpRoleSplit where
  show w = "ctrl=" ++ show w.controllerWarps
        ++ ",load=" ++ show w.loaderWarps
        ++ ",cons=" ++ show w.consumerWarps
        ++ ",store=" ++ show w.storerWarps

public export
totalSplitWarps : WarpRoleSplit -> Nat
totalSplitWarps w = w.controllerWarps + w.loaderWarps + w.consumerWarps + w.storerWarps

||| Ampere SMEM organization: either pure phase overlay (`smem_union`) or
||| Hazy Research paged ring buffer (e.g. `6 x 16 KiB = 96 KiB`) plus residual
||| phase-overlaid control/reduction scratch inside the 99 KiB ceiling.
public export
data SmemLayoutMode : Type where
  SmemPhaseOverlay : SmemLayoutMode
  SmemPagedRing    : (numPages : Nat) -> (pageBytes : Nat) -> SmemLayoutMode

public export
Eq SmemLayoutMode where
  SmemPhaseOverlay    == SmemPhaseOverlay    = True
  SmemPagedRing n1 p1 == SmemPagedRing n2 p2 = n1 == n2 && p1 == p2
  _                   == _                   = False

public export
Show SmemLayoutMode where
  show SmemPhaseOverlay    = "phase-overlay"
  show (SmemPagedRing n p) = "paged-ring(" ++ show n ++ "x" ++ show p ++ "B)"

public export
pagedRingBytes : SmemLayoutMode -> Nat
pagedRingBytes SmemPhaseOverlay    = 0
pagedRingBytes (SmemPagedRing n p) = n * p

||| Single-source microarchitectural limits and sync capabilities per target.
||| PTX sm_86 and Metal M6 limits derive directly from `UOp.Schedule.Spec.hwProfileFor`.
public export
record MegaTargetSpec where
  constructor MkMegaTargetSpec
  target               : MegaTarget
  scratchKind          : ScratchArenaKind
  scratchCeilingBytes  : Nat
  minAlignBytes        : Nat
  maxPersistentUnits   : Nat   -- 82 SMs (sm_86), 2 TensorCores (TPU7x), 40 cores (Metal M6)
  sparseCoreCount      : Nat   -- 4 SparseCores/chip on Ironwood TPU7x; 0 elsewhere
  maxThreadsPerUnit    : Nat
  warpWidth            : Nat
  maxRegsPerThread     : Nat
  maxRegsPerUnit       : Nat
  mxuRows              : Nat   -- 256x256 FP8 MXU on TPU7x; 16x8 MMA on sm_86; 64x128 WMMA on M6
  mxuCols              : Nat
  tileAlignRows        : Nat   -- (8, 128) on TPU7x; (16, 8) on sm_86; (64, 128) on Metal M6
  tileAlignCols        : Nat
  iciBandwidthGBs      : Nat   -- 1200 GB/s (1.2 TB/s) 3D-torus ICI on TPU7x; 0 elsewhere
  maxAsyncStages       : Nat   -- 6 (paged ring) on sm_86, 4 on TPU7x, 2 (intra-TG) on M6
  allowsCrossGroupSpin : Bool
  supportsNvlinkPeer   : Bool
  supportsIciDma       : Bool
  supportsSparseCore   : Bool

||| Authoritative hardware profile for each megakernel target:
||| - `MegaPtxSm86`: 82 SMs, 99 KiB (101,376 B) usable dynamic smem ceiling out of
|||   100 KiB hw smem (accommodates 6x16 KiB = 96 KiB paged ring + 3 KiB control),
|||   16B cp.async alignment, 65,536 32-bit regs/SM, 255 regs/thread.
||| - `MegaTpuV7` (Ironwood `TPU7x`): 2 TensorCores + 4 SparseCores, 64 MiB VMEM/TC
|||   (67,108,864 B), 256x256 FP8 MXU, (8, 128) tile alignment (2048 B BF16),
|||   1.2 TB/s (1200 GB/s) 3D-torus ICI, Push/Pull SparseCore streams.
||| - `MegaMetalM6`: 32 KiB (32,768 B) TG SRAM, 64x128 dynamic-caching WMMA tile,
|||   cross-TG atomic spinlocks unconditionally forbidden (`allowsCrossGroupSpin = False`).
public export
megaSpec : MegaTarget -> MegaTargetSpec
megaSpec MegaPtxSm86 =
  let hw = hwProfileFor HwPtxSm86
  in MkMegaTargetSpec
       MegaPtxSm86 ScratchSmemUnion
       101376 16
       hw.smCount 0 hw.maxThreadsPerGroup hw.warpWidth
       hw.maxRegsPerThread 65536
       hw.mmaM hw.mmaN
       hw.mmaM hw.mmaN
       0 6
       True True False False
megaSpec MegaTpuV7 =
  MkMegaTargetSpec
    MegaTpuV7 ScratchVmemUnion
    67108864 2048
    2 4 1 128
    0 0
    256 256
    8 128
    1200 4
    True False True True
megaSpec MegaMetalM6 =
  let hw = hwProfileFor HwMetalM6
  in MkMegaTargetSpec
       MegaMetalM6 ScratchTgUnion
       hw.maxSharedBytes 16
       hw.smCount 0 hw.maxThreadsPerGroup hw.warpWidth
       hw.maxRegsPerThread 0
       64 128
       64 128
       0 2
       False False False False

||| Compile-time single-source consistency witnesses linking `megaSpec` to
||| `UOp.Schedule.Spec.hwProfileFor`, Hazy 6x16 KiB paged ring <= 99 KiB,
||| Ironwood TPU7x geometry (2 TC, 4 SC, 64 MiB VMEM, 256x256 FP8 MXU, (8,128) tile,
||| 1.2 TB/s ICI), and Metal M6's unconditional spinlock ban.
public export
0 megaSpecsConsistent :
  ( (megaSpec MegaPtxSm86).maxPersistentUnits = (hwProfileFor HwPtxSm86).smCount
  , LTE (megaSpec MegaPtxSm86).scratchCeilingBytes (hwProfileFor HwPtxSm86).maxSharedBytes
  , LTE (pagedRingBytes (SmemPagedRing 6 16384)) (megaSpec MegaPtxSm86).scratchCeilingBytes
  , (megaSpec MegaMetalM6).scratchCeilingBytes = (hwProfileFor HwMetalM6).maxSharedBytes
  , (megaSpec MegaMetalM6).allowsCrossGroupSpin = False
  , (megaSpec MegaTpuV7).maxPersistentUnits = 2
  , (megaSpec MegaTpuV7).sparseCoreCount = 4
  , (megaSpec MegaTpuV7).scratchCeilingBytes = 67108864
  , (megaSpec MegaTpuV7).mxuRows = 256
  , (megaSpec MegaTpuV7).mxuCols = 256
  , (megaSpec MegaTpuV7).tileAlignRows = 8
  , (megaSpec MegaTpuV7).tileAlignCols = 128
  , (megaSpec MegaTpuV7).iciBandwidthGBs = 1200
  )
megaSpecsConsistent =
  ( Refl
  , lteBoolSound (megaSpec MegaPtxSm86).scratchCeilingBytes (hwProfileFor HwPtxSm86).maxSharedBytes Refl
  , lteBoolSound (pagedRingBytes (SmemPagedRing 6 16384)) (megaSpec MegaPtxSm86).scratchCeilingBytes Refl
  , Refl
  , Refl
  , Refl
  , Refl
  , Refl
  , Refl
  , Refl
  , Refl
  , Refl
  , Refl
  )

||| Target-indexed execution model (essential asymmetry by construction:
||| PTX 4-role warp specialization + paged SMEM ring, TPU7x 2 TC + 4 SC + 256x256 MXU +
||| 3D-torus ICI, and Metal ICB/Metal 4 graph + 64x128 WMMA cannot be cross-wired).
public export
data ExecModel : MegaTarget -> Type where
  ExecPtxSm86 :
    (persistentCtas : Nat) ->
    (threadsPerCta  : Nat) ->
    (warpSplit      : WarpRoleSplit) ->
    (maxRegsPerThr  : Nat) ->
    (smemMode       : SmemLayoutMode) ->
    (cpAsyncStages  : Nat) ->
    (nvlinkPeers    : Nat) ->
    ExecModel MegaPtxSm86
  ExecTpuV7 :
    (tensorCores : Nat) ->
    (sparseCores : Nat) ->
    (dmaStages   : Nat) ->
    (mxuM        : Nat) ->
    (mxuN        : Nat) ->
    (tileRows    : Nat) ->
    (tileCols    : Nat) ->
    (iciLinks    : Nat) ->
    ExecModel MegaTpuV7
  ExecMetalM6 :
    (icbGraphPasses : Nat) ->
    (threadsPerTg   : Nat) ->
    (wmmaTileM      : Nat) ->
    (wmmaTileN      : Nat) ->
    (useMetal4Graph : Bool) ->
    ExecModel MegaMetalM6

||| Bytes statically reserved outside the phase overlay (e.g. PTX paged SMEM ring).
public export
reservedScratchBytes : {0 tgt : MegaTarget} -> ExecModel tgt -> Nat
reservedScratchBytes (ExecPtxSm86 _ _ _ _ mode _ _) = pagedRingBytes mode
reservedScratchBytes (ExecTpuV7 _ _ _ _ _ _ _ _)    = 0
reservedScratchBytes (ExecMetalM6 _ _ _ _ _)        = 0

-- ============================================================================
-- 2. Closed Phase, Memory Scope/Order, Sync Edge, and Error ADTs
-- ============================================================================

||| Closed fused megakernel phase taxonomy (zero string identities).
public export
data PhaseKind
  = PhaseRmsNorm
  | PhaseQkvProj
  | PhaseAttention
  | PhaseOutProj
  | PhaseAllReduceNvlink
  | PhaseAllReduceIci
  | PhaseRouterSparseCore
  | PhaseRouterDense
  | PhaseMoeExperts
  | PhaseResidualAdd
  | PhaseCustom Nat

public export
Eq PhaseKind where
  PhaseRmsNorm          == PhaseRmsNorm          = True
  PhaseQkvProj          == PhaseQkvProj          = True
  PhaseAttention        == PhaseAttention        = True
  PhaseOutProj          == PhaseOutProj          = True
  PhaseAllReduceNvlink  == PhaseAllReduceNvlink  = True
  PhaseAllReduceIci     == PhaseAllReduceIci     = True
  PhaseRouterSparseCore == PhaseRouterSparseCore = True
  PhaseRouterDense      == PhaseRouterDense      = True
  PhaseMoeExperts       == PhaseMoeExperts       = True
  PhaseResidualAdd      == PhaseResidualAdd      = True
  PhaseCustom a         == PhaseCustom b         = a == b
  _                     == _                     = False

public export
Show PhaseKind where
  show PhaseRmsNorm          = "RMSNorm"
  show PhaseQkvProj          = "QKV"
  show PhaseAttention        = "Attention"
  show PhaseOutProj          = "OutProj"
  show PhaseAllReduceNvlink  = "NVLinkReduce"
  show PhaseAllReduceIci     = "ICIReduce"
  show PhaseRouterSparseCore = "RouterSparseCore"
  show PhaseRouterDense      = "RouterDense"
  show PhaseMoeExperts       = "MoEExperts"
  show PhaseResidualAdd      = "ResidualAdd"
  show (PhaseCustom k)       = "Phase(" ++ show k ++ ")"

||| Hardware memory synchronization scope hierarchy.
public export
data SyncScope
  = ScopeThread
  | ScopeGroup
  | ScopeDevice
  | ScopeSystem

public export
Eq SyncScope where
  ScopeThread == ScopeThread = True
  ScopeGroup  == ScopeGroup  = True
  ScopeDevice == ScopeDevice = True
  ScopeSystem == ScopeSystem = True
  _           == _           = False

public export
Show SyncScope where
  show ScopeThread = "thread"
  show ScopeGroup  = "group"
  show ScopeDevice = "device"
  show ScopeSystem = "system"

||| Memory ordering semantics for scoreboards and peer epoch stores.
public export
data MemOrder
  = OrdRelaxed
  | OrdAcquire
  | OrdRelease

public export
Eq MemOrder where
  OrdRelaxed == OrdRelaxed = True
  OrdAcquire == OrdAcquire = True
  OrdRelease == OrdRelease = True
  _          == _          = False

public export
Show MemOrder where
  show OrdRelaxed = "relaxed"
  show OrdAcquire = "acquire"
  show OrdRelease = "release"

||| Ironwood TPU7x SparseCore stream transfer direction:
||| - `SparsePush`: remote/peer writes into receiver VMEM; receiver MUST execute
|||   `ActWaitWrite` before reading the pushed buffer.
||| - `SparsePull`: receiver issues pull DMA; data is destination-visible upon `ActWait`.
public export
data SparseStreamDir
  = SparsePush
  | SparsePull

public export
Eq SparseStreamDir where
  SparsePush == SparsePush = True
  SparsePull == SparsePull = True
  _          == _          = False

public export
Show SparseStreamDir where
  show SparsePush = "push"
  show SparsePull = "pull"

||| Closed synchronization edge vocabulary spanning PTX sm_86, TPU7x, and Metal M6.
public export
data SyncEdge : Type where
  StageRingEdge :
    (channelId : Nat) ->
    (stages    : Nat) ->
    (scope     : SyncScope) ->
    SyncEdge
  TileScoreboardEdge :
    (boardId   : Nat) ->
    (tileCount : Nat) ->
    (scope     : SyncScope) ->
    (prodOrder : MemOrder) ->
    (consOrder : MemOrder) ->
    SyncEdge
  PeerEpochEdge :
    (peerRank  : Nat) ->
    (epochId   : Nat) ->
    (scope     : SyncScope) ->
    (prodOrder : MemOrder) ->
    (consOrder : MemOrder) ->
    SyncEdge
  IciRemoteDmaEdge :
    (linkId    : Nat) ->
    (semId     : Nat) ->
    (scope     : SyncScope) ->
    SyncEdge
  SparseCoreStreamEdge :
    (streamId  : Nat) ->
    (semId     : Nat) ->
    (dir       : SparseStreamDir) ->
    (scope     : SyncScope) ->
    SyncEdge

public export
Eq SyncEdge where
  StageRingEdge c1 s1 sc1 == StageRingEdge c2 s2 sc2 =
    c1 == c2 && s1 == s2 && sc1 == sc2
  TileScoreboardEdge b1 t1 sc1 p1 c1 == TileScoreboardEdge b2 t2 sc2 p2 c2 =
    b1 == b2 && t1 == t2 && sc1 == sc2 && p1 == p2 && c1 == c2
  PeerEpochEdge r1 e1 sc1 p1 c1 == PeerEpochEdge r2 e2 sc2 p2 c2 =
    r1 == r2 && e1 == e2 && sc1 == sc2 && p1 == p2 && c1 == c2
  IciRemoteDmaEdge l1 s1 sc1 == IciRemoteDmaEdge l2 s2 sc2 =
    l1 == l2 && s1 == s2 && sc1 == sc2
  SparseCoreStreamEdge st1 s1 d1 sc1 == SparseCoreStreamEdge st2 s2 d2 sc2 =
    st1 == st2 && s1 == s2 && d1 == d2 && sc1 == sc2
  _ == _ = False

public export
Show SyncEdge where
  show (StageRingEdge c s sc) =
    "StageRing(ch=" ++ show c ++ ",stages=" ++ show s ++ ",scope=" ++ show sc ++ ")"
  show (TileScoreboardEdge b t sc p c) =
    "TileScoreboard(id=" ++ show b ++ ",tiles=" ++ show t ++ ",scope=" ++ show sc
    ++ "," ++ show p ++ "->" ++ show c ++ ")"
  show (PeerEpochEdge r e sc p c) =
    "PeerEpoch(peer=" ++ show r ++ ",epoch=" ++ show e ++ ",scope=" ++ show sc
    ++ "," ++ show p ++ "->" ++ show c ++ ")"
  show (IciRemoteDmaEdge l s sc) =
    "IciRemoteDma(link=" ++ show l ++ ",sem=" ++ show s ++ ",scope=" ++ show sc ++ ")"
  show (SparseCoreStreamEdge st s d sc) =
    "SparseCoreStream(stream=" ++ show st ++ ",sem=" ++ show s ++ ",dir=" ++ show d
    ++ ",scope=" ++ show sc ++ ")"

||| Ordered producer/consumer protocol step against a declared `SyncEdge`.
public export
data SyncAction : Type where
  ActIssue     : (edgeIdx : Nat) -> (slot : Nat) -> (phase : Nat) -> SyncAction
  ActWait      : (edgeIdx : Nat) -> (slot : Nat) -> (phase : Nat) -> SyncAction
  ActWaitWrite : (edgeIdx : Nat) -> (slot : Nat) -> (phase : Nat) -> SyncAction
  ActDrain     : (edgeIdx : Nat) -> (slot : Nat) -> (phase : Nat) -> SyncAction

public export
Eq SyncAction where
  ActIssue e1 s1 p1     == ActIssue e2 s2 p2     = e1 == e2 && s1 == s2 && p1 == p2
  ActWait  e1 s1 p1     == ActWait  e2 s2 p2     = e1 == e2 && s1 == s2 && p1 == p2
  ActWaitWrite e1 s1 p1 == ActWaitWrite e2 s2 p2 = e1 == e2 && s1 == s2 && p1 == p2
  ActDrain e1 s1 p1     == ActDrain e2 s2 p2     = e1 == e2 && s1 == s2 && p1 == p2
  _                     == _                     = False

public export
Show SyncAction where
  show (ActIssue e s p)     = "Issue(edge=" ++ show e ++ ",slot=" ++ show s ++ ",ph=" ++ show p ++ ")"
  show (ActWait  e s p)     = "Wait(edge="  ++ show e ++ ",slot=" ++ show s ++ ",ph=" ++ show p ++ ")"
  show (ActWaitWrite e s p) = "WaitWrite(edge=" ++ show e ++ ",slot=" ++ show s ++ ",ph=" ++ show p ++ ")"
  show (ActDrain e s p)     = "Drain(edge=" ++ show e ++ ",slot=" ++ show s ++ ",ph=" ++ show p ++ ")"

||| Structured closed error ADT covering every execution-model, overlay, and sync violation.
public export
data MegaErr
  = ErrEmptyLayers
  | ErrCtaCountInvalid Nat Nat
  | ErrThreadsInvalid Nat Nat Nat
  | ErrWarpSplitMismatch WarpRoleSplit Nat
  | ErrRegsPerThreadOverflow Nat Nat
  | ErrRegsPerCtaOverflow Nat Nat
  | ErrBadPagedRing Nat Nat Nat
  | ErrBadAsyncStages Nat Nat
  | ErrBadMxuGeometry Nat Nat Nat Nat
  | ErrBadTileGeometry Nat Nat Nat Nat
  | ErrCoreCountExceedsHw Nat Nat
  | ErrZeroCoreCount
  | ErrEmptyInterval Nat Nat Nat
  | ErrZeroBytes Nat
  | ErrZeroAlign Nat
  | ErrScratchOverflow MegaTarget Nat Nat
  | ErrScratchOverlap Nat Nat
  | ErrScratchMisaligned Nat Nat Nat
  | ErrMetalCrossTgSpinForbidden SyncEdge
  | ErrUnsupportedSyncEdge MegaTarget SyncEdge
  | ErrWeakSyncOrder SyncEdge
  | ErrInvalidSyncScope SyncEdge
  | ErrEdgeOutOfRange Nat Nat
  | ErrSlotOutOfRange Nat Nat Nat
  | ErrWaitBeforeIssue Nat Nat Nat
  | ErrOverwriteBeforeDrain Nat Nat Nat
  | ErrDrainBeforeWait Nat Nat Nat
  | ErrDoubleWait Nat Nat Nat
  | ErrPushRequiresWaitWrite Nat Nat Nat
  | ErrWaitWriteOnlyForPush Nat Nat Nat
  | ErrCausalOrderViolation Nat Nat Nat Nat
  | ErrUndrainedSlot Nat Nat

public export
Eq MegaErr where
  ErrEmptyLayers == ErrEmptyLayers = True
  ErrCtaCountInvalid a1 b1 == ErrCtaCountInvalid a2 b2 = a1 == a2 && b1 == b2
  ErrThreadsInvalid a1 b1 c1 == ErrThreadsInvalid a2 b2 c2 = a1 == a2 && b1 == b2 && c1 == c2
  ErrWarpSplitMismatch w1 t1 == ErrWarpSplitMismatch w2 t2 = w1 == w2 && t1 == t2
  ErrRegsPerThreadOverflow a1 b1 == ErrRegsPerThreadOverflow a2 b2 = a1 == a2 && b1 == b2
  ErrRegsPerCtaOverflow a1 b1 == ErrRegsPerCtaOverflow a2 b2 = a1 == a2 && b1 == b2
  ErrBadPagedRing a1 b1 c1 == ErrBadPagedRing a2 b2 c2 = a1 == a2 && b1 == b2 && c1 == c2
  ErrBadAsyncStages a1 b1 == ErrBadAsyncStages a2 b2 = a1 == a2 && b1 == b2
  ErrBadMxuGeometry a1 b1 c1 d1 == ErrBadMxuGeometry a2 b2 c2 d2 =
    a1 == a2 && b1 == b2 && c1 == c2 && d1 == d2
  ErrBadTileGeometry a1 b1 c1 d1 == ErrBadTileGeometry a2 b2 c2 d2 =
    a1 == a2 && b1 == b2 && c1 == c2 && d1 == d2
  ErrCoreCountExceedsHw a1 b1 == ErrCoreCountExceedsHw a2 b2 = a1 == a2 && b1 == b2
  ErrZeroCoreCount == ErrZeroCoreCount = True
  ErrEmptyInterval a1 b1 c1 == ErrEmptyInterval a2 b2 c2 = a1 == a2 && b1 == b2 && c1 == c2
  ErrZeroBytes a1 == ErrZeroBytes a2 = a1 == a2
  ErrZeroAlign a1 == ErrZeroAlign a2 = a1 == a2
  ErrScratchOverflow t1 a1 b1 == ErrScratchOverflow t2 a2 b2 = t1 == t2 && a1 == a2 && b1 == b2
  ErrScratchOverlap a1 b1 == ErrScratchOverlap a2 b2 = a1 == a2 && b1 == b2
  ErrScratchMisaligned a1 b1 c1 == ErrScratchMisaligned a2 b2 c2 = a1 == a2 && b1 == b2 && c1 == c2
  ErrMetalCrossTgSpinForbidden e1 == ErrMetalCrossTgSpinForbidden e2 = e1 == e2
  ErrUnsupportedSyncEdge t1 e1 == ErrUnsupportedSyncEdge t2 e2 = t1 == t2 && e1 == e2
  ErrWeakSyncOrder e1 == ErrWeakSyncOrder e2 = e1 == e2
  ErrInvalidSyncScope e1 == ErrInvalidSyncScope e2 = e1 == e2
  ErrEdgeOutOfRange a1 b1 == ErrEdgeOutOfRange a2 b2 = a1 == a2 && b1 == b2
  ErrSlotOutOfRange a1 b1 c1 == ErrSlotOutOfRange a2 b2 c2 = a1 == a2 && b1 == b2 && c1 == c2
  ErrWaitBeforeIssue a1 b1 c1 == ErrWaitBeforeIssue a2 b2 c2 = a1 == a2 && b1 == b2 && c1 == c2
  ErrOverwriteBeforeDrain a1 b1 c1 == ErrOverwriteBeforeDrain a2 b2 c2 = a1 == a2 && b1 == b2 && c1 == c2
  ErrDrainBeforeWait a1 b1 c1 == ErrDrainBeforeWait a2 b2 c2 = a1 == a2 && b1 == b2 && c1 == c2
  ErrDoubleWait a1 b1 c1 == ErrDoubleWait a2 b2 c2 = a1 == a2 && b1 == b2 && c1 == c2
  ErrPushRequiresWaitWrite a1 b1 c1 == ErrPushRequiresWaitWrite a2 b2 c2 = a1 == a2 && b1 == b2 && c1 == c2
  ErrWaitWriteOnlyForPush a1 b1 c1 == ErrWaitWriteOnlyForPush a2 b2 c2 = a1 == a2 && b1 == b2 && c1 == c2
  ErrCausalOrderViolation a1 b1 c1 d1 == ErrCausalOrderViolation a2 b2 c2 d2 =
    a1 == a2 && b1 == b2 && c1 == c2 && d1 == d2
  ErrUndrainedSlot a1 b1 == ErrUndrainedSlot a2 b2 = a1 == a2 && b1 == b2
  _ == _ = False

public export
Show MegaErr where
  show ErrEmptyLayers = "megakernel requires numLayers >= 1"
  show (ErrCtaCountInvalid got lim) =
    "persistent CTAs " ++ show got ++ " outside [1, " ++ show lim ++ "]"
  show (ErrThreadsInvalid got w lim) =
    "threads/unit " ++ show got ++ " invalid (must be nonzero multiple of " ++ show w ++ ", <= " ++ show lim ++ ")"
  show (ErrWarpSplitMismatch ws tot) =
    "warp specialization mismatch (" ++ show ws ++ ") for threads/CTA=" ++ show tot
  show (ErrRegsPerThreadOverflow got lim) =
    "maxnreg " ++ show got ++ " exceeds hardware ceiling " ++ show lim
  show (ErrRegsPerCtaOverflow got lim) =
    "CTA register footprint " ++ show got ++ " exceeds SM register file " ++ show lim
  show (ErrBadPagedRing pages pageB lim) =
    "paged SMEM ring " ++ show pages ++ "x" ++ show pageB ++ "B invalid or exceeds " ++ show lim ++ "B"
  show (ErrBadAsyncStages got lim) =
    "async ring stages " ++ show got ++ " outside target bounds [2, " ++ show lim ++ "]"
  show (ErrBadMxuGeometry r c er ec) =
    "MXU geometry (" ++ show r ++ "," ++ show c ++ ") != required (" ++ show er ++ "," ++ show ec ++ ")"
  show (ErrBadTileGeometry r c er ec) =
    "tile geometry (" ++ show r ++ "," ++ show c ++ ") != required (" ++ show er ++ "," ++ show ec ++ ")"
  show (ErrCoreCountExceedsHw got lim) =
    "requested core count " ++ show got ++ " exceeds hardware ceiling " ++ show lim
  show ErrZeroCoreCount = "megakernel requires positive core / link / pass count"
  show (ErrEmptyInterval rid s e) =
    "scratch req " ++ show rid ++ " has empty half-open phase interval [" ++ show s ++ "," ++ show e ++ ")"
  show (ErrZeroBytes rid) = "scratch req " ++ show rid ++ " has zero bytes"
  show (ErrZeroAlign rid) = "scratch req " ++ show rid ++ " has zero alignment"
  show (ErrScratchOverflow t peak lim) =
    show t ++ " scratchpad overflow: peak " ++ show peak ++ " B > ceiling " ++ show lim ++ " B"
  show (ErrScratchOverlap id1 id2) =
    "overlapping scratchpad placement between req " ++ show id1 ++ " and req " ++ show id2
  show (ErrScratchMisaligned rid off al) =
    "scratch req " ++ show rid ++ " offset " ++ show off ++ " not aligned to " ++ show al ++ " B"
  show (ErrMetalCrossTgSpinForbidden e) =
    "metal-m6 forbids cross-threadgroup atomic spinlocks (Apple GPU scheduler deadlock): " ++ show e
  show (ErrUnsupportedSyncEdge t e) =
    show t ++ " does not support sync edge " ++ show e
  show (ErrWeakSyncOrder e) =
    "sync edge requires Release->Acquire ordering: " ++ show e
  show (ErrInvalidSyncScope e) =
    "sync edge has invalid memory scope for its primitive: " ++ show e
  show (ErrEdgeOutOfRange idx n) =
    "sync action references edge " ++ show idx ++ " >= declared count " ++ show n
  show (ErrSlotOutOfRange e s cap) =
    "sync action on edge " ++ show e ++ " references slot " ++ show s ++ " >= capacity " ++ show cap
  show (ErrWaitBeforeIssue e s p) =
    "wait/drain before issue on edge " ++ show e ++ " slot " ++ show s ++ " at phase " ++ show p
  show (ErrOverwriteBeforeDrain e s p) =
    "overwrite before drain on edge " ++ show e ++ " slot " ++ show s ++ " at phase " ++ show p
  show (ErrDrainBeforeWait e s p) =
    "drain before wait on edge " ++ show e ++ " slot " ++ show s ++ " at phase " ++ show p
  show (ErrDoubleWait e s p) =
    "duplicate wait on already-acquired edge " ++ show e ++ " slot " ++ show s ++ " at phase " ++ show p
  show (ErrPushRequiresWaitWrite e s p) =
    "SparseCore Push edge " ++ show e ++ " slot " ++ show s ++ " at phase " ++ show p
    ++ " requires WaitWrite (plain Wait does not ensure pushed VMEM visibility)"
  show (ErrWaitWriteOnlyForPush e s p) =
    "WaitWrite on edge " ++ show e ++ " slot " ++ show s ++ " at phase " ++ show p
    ++ " is only valid on SparseCore Push stream edges"
  show (ErrCausalOrderViolation e s prev cur) =
    "non-monotonic phase on edge " ++ show e ++ " slot " ++ show s
    ++ ": " ++ show cur ++ " < " ++ show prev
  show (ErrUndrainedSlot e s) =
    "leaked undrained slot at end of megakernel: edge " ++ show e ++ " slot " ++ show s

-- ============================================================================
-- 3. Scratchpad Phase Overlay Allocator & Machine-Checked Non-Overlap Proofs
-- ============================================================================

||| A single phase's scratchpad demand over half-open phase range `[phaseStart, phaseEnd)`.
public export
record ScratchReq where
  constructor MkScratchReq
  reqId      : Nat
  kind       : PhaseKind
  phaseStart : Nat
  phaseEnd   : Nat
  bytes      : Nat
  align      : Nat

public export
Eq ScratchReq where
  a == b = a.reqId == b.reqId && a.kind == b.kind
        && a.phaseStart == b.phaseStart && a.phaseEnd == b.phaseEnd
        && a.bytes == b.bytes && a.align == b.align

||| A placed scratchpad slice `[offset, offset + allocSize)` inside the target's single union buffer.
public export
record PlacedScratch where
  constructor MkPlacedScratch
  req       : ScratchReq
  offset    : Nat
  allocSize : Nat

public export
Eq PlacedScratch where
  a == b = a.req == b.req && a.offset == b.offset && a.allocSize == b.allocSize

||| Round `x` up to a multiple of `a` (total, O(1) via `natCeilDiv`).
public export
alignUpBytes : Nat -> Nat -> Nat
alignUpBytes _ Z = 0
alignUpBytes x a = natCeilDiv x a * a

||| Effective alignment combining request alignment and target minimum alignment
||| (always a multiple of the target's `minAlignBytes`).
public export
effectiveAlign : MegaTarget -> ScratchReq -> Nat
effectiveAlign target r =
  let minA = (megaSpec target).minAlignBytes
  in alignUpBytes (max r.align minA) minA

||| Membership in a half-open interval `[lo, hi)`: `lo <= x < hi`.
public export
data InRange : (lo, hi, x : Nat) -> Type where
  MkInRange : LTE lo x -> LTE (S x) hi -> InRange lo hi x

||| Two half-open intervals `[lo1, hi1)` and `[lo2, hi2)` are disjoint iff `hi1 <= lo2` or `hi2 <= lo1`.
public export
data DisjointIntervals : (lo1, hi1, lo2, hi2 : Nat) -> Type where
  DisjointLeft  : {0 lo1, hi1, lo2, hi2 : Nat} -> LTE hi1 lo2 -> DisjointIntervals lo1 hi1 lo2 hi2
  DisjointRight : {0 lo1, hi1, lo2, hi2 : Nat} -> LTE hi2 lo1 -> DisjointIntervals lo1 hi1 lo2 hi2

||| Universal soundness theorem: disjoint half-open intervals share ZERO points.
public export
0 disjointNoCommonPoint :
  {0 lo1, hi1, lo2, hi2 : Nat} ->
  DisjointIntervals lo1 hi1 lo2 hi2 ->
  (x : Nat) ->
  InRange lo1 hi1 x ->
  InRange lo2 hi2 x ->
  Void
disjointNoCommonPoint (DisjointLeft hi1_le_lo2) x (MkInRange _ sx_le_hi1) (MkInRange lo2_le_x _) =
  succNotLTEpred (transitive sx_le_hi1 (transitive hi1_le_lo2 lo2_le_x))
disjointNoCommonPoint (DisjointRight hi2_le_lo1) x (MkInRange lo1_le_x _) (MkInRange _ sx_le_hi2) =
  succNotLTEpred (transitive sx_le_hi2 (transitive hi2_le_lo1 lo1_le_x))

||| Two placed buffers never conflict iff either their phase lifetimes or their
||| byte ranges are disjoint half-open intervals.
public export
data NonConflicting : PlacedScratch -> PlacedScratch -> Type where
  PhasesDisjoint :
    DisjointIntervals a.req.phaseStart a.req.phaseEnd b.req.phaseStart b.req.phaseEnd ->
    NonConflicting a b
  BytesDisjoint :
    DisjointIntervals a.offset (a.offset + a.allocSize) b.offset (b.offset + b.allocSize) ->
    NonConflicting a b

||| Universal safety corollary: two `NonConflicting` allocations can NEVER alias
||| the same byte address `addr` during any common active phase `t`.
public export
0 nonConflictingSafeAt :
  NonConflicting a b ->
  (t, addr : Nat) ->
  InRange a.req.phaseStart a.req.phaseEnd t ->
  InRange b.req.phaseStart b.req.phaseEnd t ->
  InRange a.offset (a.offset + a.allocSize) addr ->
  InRange b.offset (b.offset + b.allocSize) addr ->
  Void
nonConflictingSafeAt (PhasesDisjoint pd) t _ ha hb _ _ =
  disjointNoCommonPoint pd t ha hb
nonConflictingSafeAt (BytesDisjoint bd) _ addr _ _ ma mb =
  disjointNoCommonPoint bd addr ma mb

||| Pairwise conflict-freedom across a list of placed allocations.
public export
data AllNonConflictingWith : PlacedScratch -> List PlacedScratch -> Type where
  ANCWNil  : AllNonConflictingWith x []
  ANCWCons : NonConflicting x y -> AllNonConflictingWith x ys -> AllNonConflictingWith x (y :: ys)

public export
data PairwiseNonConflicting : List PlacedScratch -> Type where
  PNCNil  : PairwiseNonConflicting []
  PNCCons : AllNonConflictingWith x xs -> PairwiseNonConflicting xs -> PairwiseNonConflicting (x :: xs)

||| Every placed allocation lies within `[0, peak)`.
public export
data AllWithinPeak : (peak : Nat) -> List PlacedScratch -> Type where
  AWPNil  : AllWithinPeak peak []
  AWPCons : LTE (x.offset + x.allocSize) peak -> AllWithinPeak peak xs -> AllWithinPeak peak (x :: xs)

-- Zero-cost boolean predicates + erased soundness liftings

public export
intervalsDisjointBool : (a1, b1, a2, b2 : Nat) -> Bool
intervalsDisjointBool a1 b1 a2 b2 = (b1 <= a2) || (b2 <= a1)

public export
intervalsOverlapBool : (a1, b1, a2, b2 : Nat) -> Bool
intervalsOverlapBool a1 b1 a2 b2 = not (intervalsDisjointBool a1 b1 a2 b2)

orBoolSplit : (x, y : Bool) -> (x || y) = True -> Either (x = True) (y = True)
orBoolSplit True  _ _ = Left Refl
orBoolSplit False y h = Right h

andBoolSplit : (x, y : Bool) -> (x && y) = True -> (x = True, y = True)
andBoolSplit True  y h = (Refl, h)
andBoolSplit False _ h = absurd h

public export
0 intervalsDisjointSound :
  (a1, b1, a2, b2 : Nat) ->
  intervalsDisjointBool a1 b1 a2 b2 = True ->
  DisjointIntervals a1 b1 a2 b2
intervalsDisjointSound a1 b1 a2 b2 h =
  case orBoolSplit (b1 <= a2) (b2 <= a1) h of
    Left  h1 => DisjointLeft  (lteBoolSound b1 a2 h1)
    Right h2 => DisjointRight (lteBoolSound b2 a1 h2)

public export
nonConflictingBool : PlacedScratch -> PlacedScratch -> Bool
nonConflictingBool a b =
  intervalsDisjointBool a.req.phaseStart a.req.phaseEnd b.req.phaseStart b.req.phaseEnd
  || intervalsDisjointBool a.offset (a.offset + a.allocSize) b.offset (b.offset + b.allocSize)

public export
0 nonConflictingSound :
  (a, b : PlacedScratch) ->
  nonConflictingBool a b = True ->
  NonConflicting a b
nonConflictingSound a b h =
  case orBoolSplit
         (intervalsDisjointBool a.req.phaseStart a.req.phaseEnd b.req.phaseStart b.req.phaseEnd)
         (intervalsDisjointBool a.offset (a.offset + a.allocSize) b.offset (b.offset + b.allocSize))
         h of
    Left  hp => PhasesDisjoint (intervalsDisjointSound _ _ _ _ hp)
    Right hb => BytesDisjoint  (intervalsDisjointSound _ _ _ _ hb)

public export
allWithinPeakBool : Nat -> List PlacedScratch -> Bool
allWithinPeakBool _    []        = True
allWithinPeakBool peak (x :: xs) =
  (x.offset + x.allocSize <= peak) && allWithinPeakBool peak xs

public export
0 allWithinPeakSound :
  (peak : Nat) -> (xs : List PlacedScratch) ->
  allWithinPeakBool peak xs = True ->
  AllWithinPeak peak xs
allWithinPeakSound _    [] _ = AWPNil
allWithinPeakSound peak (x :: xs) h =
  let (h1, h2) = andBoolSplit (x.offset + x.allocSize <= peak) (allWithinPeakBool peak xs) h
  in AWPCons (lteBoolSound (x.offset + x.allocSize) peak h1) (allWithinPeakSound peak xs h2)

public export
singleAlignedBool : MegaTarget -> PlacedScratch -> Bool
singleAlignedBool target p =
  let al = effectiveAlign target p.req
  in (al > 0) && (natMod p.offset al == 0) && (natMod p.allocSize al == 0)
     && (p.req.bytes <= p.allocSize)

public export
allAlignedBool : MegaTarget -> List PlacedScratch -> Bool
allAlignedBool _      []        = True
allAlignedBool target (p :: ps) =
  singleAlignedBool target p && allAlignedBool target ps

||| Proof-carrying verified scratchpad phase overlay for `tgt`.
||| Holds erased (`0`) machine-checked proofs of pairwise non-overlap, peak bound,
||| and hardware ceiling compliance — zero runtime proof overhead.
public export
record VerifiedOverlay (tgt : MegaTarget) where
  constructor MkVerifiedOverlay
  placed          : List PlacedScratch
  peakBytes       : Nat
  naiveSumBytes   : Nat
  0 pairwiseOk    : PairwiseNonConflicting placed
  0 withinPeakOk  : AllWithinPeak peakBytes placed
  0 fitsCeilingOk : LTE peakBytes (megaSpec tgt).scratchCeilingBytes
  0 alignedOk     : allAlignedBool tgt placed = True

-- Total deterministic sorting & first-fit gap-packing interval allocator

insertSortedBy : (a -> a -> Bool) -> a -> List a -> List a
insertSortedBy _   x []        = [x]
insertSortedBy cmp x (y :: ys) =
  if cmp x y then x :: y :: ys else y :: insertSortedBy cmp x ys

sortByTotal : (a -> a -> Bool) -> List a -> List a
sortByTotal _   []        = []
sortByTotal cmp (x :: xs) = insertSortedBy cmp x (sortByTotal cmp xs)

reqOrder : ScratchReq -> ScratchReq -> Bool
reqOrder a b =
  if a.phaseStart /= b.phaseStart then a.phaseStart < b.phaseStart
  else if a.bytes /= b.bytes then a.bytes > b.bytes
  else a.reqId <= b.reqId

offsetOrder : PlacedScratch -> PlacedScratch -> Bool
offsetOrder a b =
  if a.offset /= b.offset then a.offset < b.offset
  else a.allocSize <= b.allocSize

findFirstGap : (cand : Nat) -> (sz : Nat) -> (al : Nat) -> List PlacedScratch -> Nat
findFirstGap cand _  _  []        = cand
findFirstGap cand sz al (p :: ps) =
  if cand + sz <= p.offset
    then cand
    else
      let nextCand = max cand (p.offset + p.allocSize)
          aligned  = alignUpBytes nextCand al
      in findFirstGap aligned sz al ps

placeOne : MegaTarget -> List PlacedScratch -> ScratchReq -> PlacedScratch
placeOne target placed r =
  let al       = effectiveAlign target r
      sz       = alignUpBytes r.bytes al
      overlap  = filter (\p => intervalsOverlapBool
                                 p.req.phaseStart p.req.phaseEnd
                                 r.phaseStart r.phaseEnd)
                        placed
      sorted   = sortByTotal offsetOrder overlap
      off      = findFirstGap 0 sz al sorted
  in MkPlacedScratch r off sz

placeAll : MegaTarget -> List PlacedScratch -> List ScratchReq -> List PlacedScratch
placeAll _      acc []        = reverse acc
placeAll target acc (r :: rs) =
  let p = placeOne target acc r
  in placeAll target (p :: acc) rs

validateReqs : List ScratchReq -> Either MegaErr ()
validateReqs []        = Right ()
validateReqs (r :: rs) =
  if r.phaseEnd <= r.phaseStart then Left (ErrEmptyInterval r.reqId r.phaseStart r.phaseEnd)
  else if r.bytes == 0          then Left (ErrZeroBytes r.reqId)
  else if r.align == 0          then Left (ErrZeroAlign r.reqId)
  else validateReqs rs

record AlignedOk (tgt : MegaTarget) (ps : List PlacedScratch) where
  constructor MkAlignedOk
  0 ok : allAlignedBool tgt ps = True

checkAllAligned : (tgt : MegaTarget) -> (ps : List PlacedScratch) -> Either MegaErr (AlignedOk tgt ps)
checkAllAligned _   []        = Right (MkAlignedOk Refl)
checkAllAligned tgt (p :: ps) =
  let al = effectiveAlign tgt p.req
  in case decideBool (singleAlignedBool tgt p) of
       IsFalse _ => Left (ErrScratchMisaligned p.req.reqId p.offset al)
       IsTrue h1 => do
         MkAlignedOk h2 <- checkAllAligned tgt ps
         Right (MkAlignedOk (rewrite h1 in h2))

record ConflictFreeWith (x : PlacedScratch) (ys : List PlacedScratch) where
  constructor MkConflictFreeWith
  0 ok : AllNonConflictingWith x ys

checkConflictFreeWith : (x : PlacedScratch) -> (ys : List PlacedScratch) -> Either MegaErr (ConflictFreeWith x ys)
checkConflictFreeWith _ []        = Right (MkConflictFreeWith ANCWNil)
checkConflictFreeWith x (y :: ys) =
  case decideBool (nonConflictingBool x y) of
    IsFalse _ => Left (ErrScratchOverlap x.req.reqId y.req.reqId)
    IsTrue h1 => do
      MkConflictFreeWith h2 <- checkConflictFreeWith x ys
      Right (MkConflictFreeWith (ANCWCons (nonConflictingSound x y h1) h2))

record PairwiseOk (ps : List PlacedScratch) where
  constructor MkPairwiseOk
  0 ok : PairwiseNonConflicting ps

checkPairwise : (ps : List PlacedScratch) -> Either MegaErr (PairwiseOk ps)
checkPairwise []        = Right (MkPairwiseOk PNCNil)
checkPairwise (x :: xs) = do
  MkConflictFreeWith h1 <- checkConflictFreeWith x xs
  MkPairwiseOk h2 <- checkPairwise xs
  Right (MkPairwiseOk (PNCCons h1 h2))

computePeak : List PlacedScratch -> Nat
computePeak = foldl (\acc, p => max acc (p.offset + p.allocSize)) 0

computeNaiveSum : List PlacedScratch -> Nat
computeNaiveSum = foldl (\acc, p => acc + p.allocSize) 0

||| Verify any candidate placement list at the boundary and mint a `VerifiedOverlay tgt`
||| carrying erased non-overlap, peak, ceiling, and alignment proofs.
public export
verifyPlacedOverlay : (tgt : MegaTarget) -> List PlacedScratch -> Either MegaErr (VerifiedOverlay tgt)
verifyPlacedOverlay tgt ps = do
  let peak  = computePeak ps
      naive = computeNaiveSum ps
  MkAlignedOk alignPrf <- checkAllAligned tgt ps
  MkPairwiseOk pairPrf <- checkPairwise ps
  case decideBool (allWithinPeakBool peak ps) of
    IsFalse _ => Left (ErrScratchOverflow tgt peak (megaSpec tgt).scratchCeilingBytes)
    IsTrue peakPrf =>
      case decideBool (peak <= (megaSpec tgt).scratchCeilingBytes) of
        IsFalse _ => Left (ErrScratchOverflow tgt peak (megaSpec tgt).scratchCeilingBytes)
        IsTrue ceilPrf =>
          Right (MkVerifiedOverlay
            ps peak naive
            pairPrf
            (allWithinPeakSound peak ps peakPrf)
            (lteBoolSound peak (megaSpec tgt).scratchCeilingBytes ceilPrf)
            alignPrf)

||| Allocate and verify a single-union phase-overlaid scratchpad layout for `tgt`.
public export
allocateScratchOverlay : (tgt : MegaTarget) -> List ScratchReq -> Either MegaErr (VerifiedOverlay tgt)
allocateScratchOverlay tgt reqs = do
  validateReqs reqs
  let ordered = sortByTotal reqOrder reqs
      placed  = placeAll tgt [] ordered
  verifyPlacedOverlay tgt placed

-- ============================================================================
-- 4. Linear Tile-Scoreboard, SparseCore Push/Pull & Async Stage-Ring Verifier
-- ============================================================================

||| Closed linear typestate per `(edgeIdx, slot)`:
||| distinguishes normal in-flight transfers (`SlotInFlight`, released by `ActWait`)
||| from Ironwood SparseCore Push writes (`SlotPushInFlight`, requiring `ActWaitWrite`).
public export
data SlotState : Type where
  SlotEmpty        : SlotState
  SlotInFlight     : (issuedAt : Nat) -> SlotState
  SlotPushInFlight : (issuedAt : Nat) -> SlotState
  SlotAcquired     : (waitedAt : Nat) -> SlotState

public export
Eq SlotState where
  SlotEmpty          == SlotEmpty          = True
  SlotInFlight a     == SlotInFlight b     = a == b
  SlotPushInFlight a == SlotPushInFlight b = a == b
  SlotAcquired a     == SlotAcquired b     = a == b
  _                  == _                  = False

||| Slot capacity of each synchronization edge.
public export
edgeCapacity : SyncEdge -> Nat
edgeCapacity (StageRingEdge _ stages _)         = stages
edgeCapacity (TileScoreboardEdge _ tiles _ _ _) = tiles
edgeCapacity (PeerEpochEdge _ _ _ _ _)          = 1
edgeCapacity (IciRemoteDmaEdge _ _ _)           = 1
edgeCapacity (SparseCoreStreamEdge _ _ _ _)     = 1

||| Whether an edge requires receiver `ActWaitWrite` (Ironwood SparseCore Push).
public export
edgeRequiresWaitWrite : SyncEdge -> Bool
edgeRequiresWaitWrite (SparseCoreStreamEdge _ _ SparsePush _) = True
edgeRequiresWaitWrite _                                       = False

||| Whether an edge uses a cross-threadgroup / cross-device atomic spinlock.
public export
isCrossGroupSpinEdge : SyncEdge -> Bool
isCrossGroupSpinEdge (TileScoreboardEdge _ _ ScopeDevice _ _) = True
isCrossGroupSpinEdge (TileScoreboardEdge _ _ ScopeSystem _ _) = True
isCrossGroupSpinEdge (PeerEpochEdge _ _ _ _ _)                = True
isCrossGroupSpinEdge _                                        = False

||| Validate a single `SyncEdge` against its target's honest hardware capabilities,
||| memory ordering rules, and Metal's explicit ban on cross-TG atomic spinlocks.
public export
checkSyncEdge : MegaTarget -> SyncEdge -> Either MegaErr ()
checkSyncEdge MegaMetalM6 e@(TileScoreboardEdge _ _ ScopeDevice _ _) =
  Left (ErrMetalCrossTgSpinForbidden e)
checkSyncEdge MegaMetalM6 e@(TileScoreboardEdge _ _ ScopeSystem _ _) =
  Left (ErrMetalCrossTgSpinForbidden e)
checkSyncEdge MegaMetalM6 e@(PeerEpochEdge _ _ _ _ _) =
  Left (ErrMetalCrossTgSpinForbidden e)
checkSyncEdge MegaMetalM6 e@(IciRemoteDmaEdge _ _ _) =
  Left (ErrUnsupportedSyncEdge MegaMetalM6 e)
checkSyncEdge MegaMetalM6 e@(SparseCoreStreamEdge _ _ _ _) =
  Left (ErrUnsupportedSyncEdge MegaMetalM6 e)
checkSyncEdge MegaMetalM6 e@(StageRingEdge _ stages scope) =
  if scope /= ScopeGroup
    then Left (ErrInvalidSyncScope e)
    else if stages == 0 || stages > (megaSpec MegaMetalM6).maxAsyncStages
      then Left (ErrBadAsyncStages stages (megaSpec MegaMetalM6).maxAsyncStages)
      else Right ()
checkSyncEdge MegaMetalM6 e@(TileScoreboardEdge _ tiles scope prod cons) =
  if scope /= ScopeGroup
    then Left (ErrInvalidSyncScope e)
    else if tiles == 0
      then Left ErrZeroCoreCount
      else if prod /= OrdRelease || cons /= OrdAcquire
        then Left (ErrWeakSyncOrder e)
        else Right ()
checkSyncEdge MegaPtxSm86 e@(StageRingEdge _ stages scope) =
  if scope /= ScopeGroup
    then Left (ErrInvalidSyncScope e)
    else if stages < 2 || stages > (megaSpec MegaPtxSm86).maxAsyncStages
      then Left (ErrBadAsyncStages stages (megaSpec MegaPtxSm86).maxAsyncStages)
      else Right ()
checkSyncEdge MegaPtxSm86 e@(TileScoreboardEdge _ tiles scope prod cons) =
  if scope /= ScopeGroup && scope /= ScopeDevice
    then Left (ErrInvalidSyncScope e)
    else if tiles == 0
      then Left ErrZeroCoreCount
      else if prod /= OrdRelease || cons /= OrdAcquire
        then Left (ErrWeakSyncOrder e)
        else Right ()
checkSyncEdge MegaPtxSm86 e@(PeerEpochEdge _ _ scope prod cons) =
  if scope /= ScopeSystem
    then Left (ErrInvalidSyncScope e)
    else if prod /= OrdRelease || cons /= OrdAcquire
      then Left (ErrWeakSyncOrder e)
      else Right ()
checkSyncEdge MegaPtxSm86 e@(IciRemoteDmaEdge _ _ _) =
  Left (ErrUnsupportedSyncEdge MegaPtxSm86 e)
checkSyncEdge MegaPtxSm86 e@(SparseCoreStreamEdge _ _ _ _) =
  Left (ErrUnsupportedSyncEdge MegaPtxSm86 e)
checkSyncEdge MegaTpuV7 e@(StageRingEdge _ stages scope) =
  if scope /= ScopeGroup && scope /= ScopeDevice
    then Left (ErrInvalidSyncScope e)
    else if stages < 2 || stages > (megaSpec MegaTpuV7).maxAsyncStages
      then Left (ErrBadAsyncStages stages (megaSpec MegaTpuV7).maxAsyncStages)
      else Right ()
checkSyncEdge MegaTpuV7 e@(TileScoreboardEdge _ tiles scope prod cons) =
  if scope /= ScopeDevice
    then Left (ErrInvalidSyncScope e)
    else if tiles == 0
      then Left ErrZeroCoreCount
      else if prod /= OrdRelease || cons /= OrdAcquire
        then Left (ErrWeakSyncOrder e)
        else Right ()
checkSyncEdge MegaTpuV7 e@(PeerEpochEdge _ _ _ _ _) =
  Left (ErrUnsupportedSyncEdge MegaTpuV7 e)
checkSyncEdge MegaTpuV7 e@(IciRemoteDmaEdge _ _ scope) =
  if scope /= ScopeSystem
    then Left (ErrInvalidSyncScope e)
    else Right ()
checkSyncEdge MegaTpuV7 e@(SparseCoreStreamEdge _ _ _ scope) =
  if scope /= ScopeDevice && scope /= ScopeSystem
    then Left (ErrInvalidSyncScope e)
    else Right ()

isRightBool : Either a b -> Bool
isRightBool (Right _) = True
isRightBool (Left _)  = False

public export
allSyncEdgesLegalBool : MegaTarget -> List SyncEdge -> Bool
allSyncEdgesLegalBool _      []        = True
allSyncEdgesLegalBool target (e :: es) =
  isRightBool (checkSyncEdge target e) && allSyncEdgesLegalBool target es

public export
noCrossGroupSpinBool : List SyncEdge -> Bool
noCrossGroupSpinBool []        = True
noCrossGroupSpinBool (e :: es) = not (isCrossGroupSpinEdge e) && noCrossGroupSpinBool es

||| Machine-checked theorem: any edge accepted for `MegaMetalM6` is provably NOT
||| a cross-threadgroup atomic spinlock.
public export
0 metalEdgeForbidsSpin :
  (e : SyncEdge) ->
  isRightBool (checkSyncEdge MegaMetalM6 e) = True ->
  isCrossGroupSpinEdge e = False
metalEdgeForbidsSpin (StageRingEdge _ _ _) _ = Refl
metalEdgeForbidsSpin (TileScoreboardEdge _ _ ScopeThread _ _) _ = Refl
metalEdgeForbidsSpin (TileScoreboardEdge _ _ ScopeGroup _ _) _ = Refl
metalEdgeForbidsSpin (TileScoreboardEdge _ _ ScopeDevice _ _) h = absurd h
metalEdgeForbidsSpin (TileScoreboardEdge _ _ ScopeSystem _ _) h = absurd h
metalEdgeForbidsSpin (PeerEpochEdge _ _ _ _ _) h = absurd h
metalEdgeForbidsSpin (IciRemoteDmaEdge _ _ _) h = absurd h
metalEdgeForbidsSpin (SparseCoreStreamEdge _ _ _ _) h = absurd h

||| Lift `metalEdgeForbidsSpin` across every edge list accepted on `MegaMetalM6`.
public export
0 metalAllEdgesForbidSpin :
  (es : List SyncEdge) ->
  allSyncEdgesLegalBool MegaMetalM6 es = True ->
  noCrossGroupSpinBool es = True
metalAllEdgesForbidSpin [] _ = Refl
metalAllEdgesForbidSpin (e :: es) h =
  let (h1, h2) = andBoolSplit (isRightBool (checkSyncEdge MegaMetalM6 e))
                              (allSyncEdgesLegalBool MegaMetalM6 es) h
  in rewrite metalEdgeForbidsSpin e h1 in
     metalAllEdgesForbidSpin es h2

-- Linear state-machine transition relation & executable checker

public export
SyncSlotTable : Type
SyncSlotTable = List (List SlotState)

initSlotTable : List SyncEdge -> SyncSlotTable
initSlotTable = map (\e => replicate (edgeCapacity e) SlotEmpty)

nthMaybe : Nat -> List a -> Maybe a
nthMaybe _     []        = Nothing
nthMaybe Z     (x :: _)  = Just x
nthMaybe (S k) (_ :: xs) = nthMaybe k xs

updateAt : Nat -> (a -> a) -> List a -> List a
updateAt _     _ []        = []
updateAt Z     f (x :: xs) = f x :: xs
updateAt (S k) f (x :: xs) = x :: updateAt k f xs

||| Single linear protocol step on slot `(e, s)` at phase `p`.
||| Enforces:
||| - zero wait-before-issue
||| - zero overwrite-before-drain
||| - zero drain-before-wait
||| - zero double-wait
||| - SparseCore Push streams require `ActWaitWrite` (not plain `ActWait`)
||| - SparseCore Pull and non-Push edges use `ActWait` (reject spurious `ActWaitWrite`)
||| - monotonic phase causality (`issuePhase <= waitPhase <= drainPhase`)
public export
stepSyncAction :
  (edges : List SyncEdge) ->
  SyncSlotTable ->
  SyncAction ->
  Either MegaErr SyncSlotTable
stepSyncAction edges tbl act =
  let (eIdx, sIdx, ph) = case act of
                           ActIssue e s p     => (e, s, p)
                           ActWait  e s p     => (e, s, p)
                           ActWaitWrite e s p => (e, s, p)
                           ActDrain e s p     => (e, s, p)
  in case (nthMaybe eIdx edges, nthMaybe eIdx tbl) of
       (Just edge, Just slots) =>
         case nthMaybe sIdx slots of
           Nothing => Left (ErrSlotOutOfRange eIdx sIdx (length slots))
           Just cur =>
             case (act, cur) of
               (ActIssue _ _ _, SlotEmpty) =>
                 let nextSt = if edgeRequiresWaitWrite edge
                                then SlotPushInFlight ph
                                else SlotInFlight ph
                 in Right (updateAt eIdx (updateAt sIdx (const nextSt)) tbl)
               (ActIssue _ _ _, SlotInFlight _) =>
                 Left (ErrOverwriteBeforeDrain eIdx sIdx ph)
               (ActIssue _ _ _, SlotPushInFlight _) =>
                 Left (ErrOverwriteBeforeDrain eIdx sIdx ph)
               (ActIssue _ _ _, SlotAcquired _) =>
                 Left (ErrOverwriteBeforeDrain eIdx sIdx ph)
               (ActWait _ _ _, SlotEmpty) =>
                 Left (ErrWaitBeforeIssue eIdx sIdx ph)
               (ActWait _ _ _, SlotPushInFlight _) =>
                 Left (ErrPushRequiresWaitWrite eIdx sIdx ph)
               (ActWait _ _ _, SlotInFlight issPh) =>
                 if ph < issPh
                   then Left (ErrCausalOrderViolation eIdx sIdx issPh ph)
                   else Right (updateAt eIdx (updateAt sIdx (const (SlotAcquired ph))) tbl)
               (ActWait _ _ _, SlotAcquired _) =>
                 Left (ErrDoubleWait eIdx sIdx ph)
               (ActWaitWrite _ _ _, SlotEmpty) =>
                 Left (ErrWaitBeforeIssue eIdx sIdx ph)
               (ActWaitWrite _ _ _, SlotInFlight _) =>
                 Left (ErrWaitWriteOnlyForPush eIdx sIdx ph)
               (ActWaitWrite _ _ _, SlotPushInFlight issPh) =>
                 if ph < issPh
                   then Left (ErrCausalOrderViolation eIdx sIdx issPh ph)
                   else Right (updateAt eIdx (updateAt sIdx (const (SlotAcquired ph))) tbl)
               (ActWaitWrite _ _ _, SlotAcquired _) =>
                 Left (ErrDoubleWait eIdx sIdx ph)
               (ActDrain _ _ _, SlotEmpty) =>
                 Left (ErrWaitBeforeIssue eIdx sIdx ph)
               (ActDrain _ _ _, SlotInFlight _) =>
                 Left (ErrDrainBeforeWait eIdx sIdx ph)
               (ActDrain _ _ _, SlotPushInFlight _) =>
                 Left (ErrDrainBeforeWait eIdx sIdx ph)
               (ActDrain _ _ _, SlotAcquired waitPh) =>
                 if ph < waitPh
                   then Left (ErrCausalOrderViolation eIdx sIdx waitPh ph)
                   else Right (updateAt eIdx (updateAt sIdx (const SlotEmpty)) tbl)
       _ => Left (ErrEdgeOutOfRange eIdx (length edges))

findUndrainedInSlots : Nat -> Nat -> List SlotState -> Maybe (Nat, Nat)
findUndrainedInSlots _    _    []                = Nothing
findUndrainedInSlots eIdx sIdx (SlotEmpty :: xs) = findUndrainedInSlots eIdx (S sIdx) xs
findUndrainedInSlots eIdx sIdx (_ :: _)          = Just (eIdx, sIdx)

findUndrained : Nat -> SyncSlotTable -> Maybe (Nat, Nat)
findUndrained _    []          = Nothing
findUndrained eIdx (row :: rs) =
  case findUndrainedInSlots eIdx 0 row of
    Just hit => Just hit
    Nothing  => findUndrained (S eIdx) rs

||| Inductive witness that an entire synchronization trace starts from all-empty
||| slots, obeys every linear transition, and terminates with every slot drained.
public export
data ValidSyncTrace : (edges : List SyncEdge) -> SyncSlotTable -> List SyncAction -> Type where
  TraceDone :
    (0 allDrained : findUndrained 0 tbl = Nothing) ->
    ValidSyncTrace edges tbl []
  TraceStep :
    (0 stepOk : stepSyncAction edges tbl act = Right tbl') ->
    ValidSyncTrace edges tbl' rest ->
    ValidSyncTrace edges tbl (act :: rest)

record TraceOk (edges : List SyncEdge) (tbl : SyncSlotTable) (acts : List SyncAction) where
  constructor MkTraceOk
  0 ok : ValidSyncTrace edges tbl acts

runSyncTraceChecked :
  (edges : List SyncEdge) ->
  (tbl : SyncSlotTable) ->
  (acts : List SyncAction) ->
  Either MegaErr (TraceOk edges tbl acts)
runSyncTraceChecked _ tbl [] with (findUndrained 0 tbl) proof eq
  _ | Nothing     = Right (MkTraceOk (TraceDone eq))
  _ | Just (e, s) = Left (ErrUndrainedSlot e s)
runSyncTraceChecked edges tbl (a :: as) with (stepSyncAction edges tbl a) proof eq
  _ | Left err   = Left err
  _ | Right tbl' = do
      MkTraceOk restPrf <- runSyncTraceChecked edges tbl' as
      Right (MkTraceOk (TraceStep eq restPrf))

record EdgesLegal (tgt : MegaTarget) (es : List SyncEdge) where
  constructor MkEdgesLegal
  0 ok : allSyncEdgesLegalBool tgt es = True

checkAllSyncEdges : (tgt : MegaTarget) -> (es : List SyncEdge) -> Either MegaErr (EdgesLegal tgt es)
checkAllSyncEdges _   []        = Right (MkEdgesLegal Refl)
checkAllSyncEdges tgt (e :: es) with (checkSyncEdge tgt e) proof eq
  _ | Left err = Left err
  _ | Right () = do
      MkEdgesLegal restPrf <- checkAllSyncEdges tgt es
      Right (MkEdgesLegal (rewrite eq in restPrf))

||| Proof-carrying verified synchronization protocol for `tgt`.
public export
record VerifiedSync (tgt : MegaTarget) where
  constructor MkVerifiedSync
  edges          : List SyncEdge
  actions        : List SyncAction
  0 edgesLegalOk : allSyncEdgesLegalBool tgt edges = True
  0 traceOk      : ValidSyncTrace edges (initSlotTable edges) actions

||| Boundary verifier for sync edges + linear action trace.
public export
verifySyncProtocol :
  (tgt : MegaTarget) ->
  List SyncEdge ->
  List SyncAction ->
  Either MegaErr (VerifiedSync tgt)
verifySyncProtocol tgt edges acts = do
  MkEdgesLegal legalPrf <- checkAllSyncEdges tgt edges
  MkTraceOk tracePrf <- runSyncTraceChecked edges (initSlotTable edges) acts
  Right (MkVerifiedSync edges acts legalPrf tracePrf)

-- ============================================================================
-- 5. Execution Model Checker & Full Unified Megakernel Planner
-- ============================================================================

checkSmemMode : SmemLayoutMode -> Nat -> Either MegaErr ()
checkSmemMode SmemPhaseOverlay _ = Right ()
checkSmemMode (SmemPagedRing pages pageB) ceiling =
  if pages < 2 || pageB < 16 || natMod pageB 16 /= 0 || pages * pageB > ceiling
    then Left (ErrBadPagedRing pages pageB ceiling)
    else Right ()

||| Validate target-specific execution geometry against `megaSpec tgt`.
public export
checkExecModel : {tgt : MegaTarget} -> ExecModel tgt -> Either MegaErr ()
checkExecModel (ExecPtxSm86 ctas threads ws maxRegs mode stages peers) =
  let sp = megaSpec MegaPtxSm86
  in if ctas == 0 || ctas > sp.maxPersistentUnits
       then Left (ErrCtaCountInvalid ctas sp.maxPersistentUnits)
     else if threads == 0 || threads > sp.maxThreadsPerUnit || natMod threads sp.warpWidth /= 0
       then Left (ErrThreadsInvalid threads sp.warpWidth sp.maxThreadsPerUnit)
     else if ws.loaderWarps == 0 || ws.consumerWarps == 0
          || totalSplitWarps ws * sp.warpWidth /= threads
       then Left (ErrWarpSplitMismatch ws threads)
     else if maxRegs == 0 || maxRegs > sp.maxRegsPerThread
       then Left (ErrRegsPerThreadOverflow maxRegs sp.maxRegsPerThread)
     else if threads * maxRegs > sp.maxRegsPerUnit
       then Left (ErrRegsPerCtaOverflow (threads * maxRegs) sp.maxRegsPerUnit)
     else if stages < 2 || stages > sp.maxAsyncStages
       then Left (ErrBadAsyncStages stages sp.maxAsyncStages)
     else if peers == 0
       then Left ErrZeroCoreCount
     else checkSmemMode mode sp.scratchCeilingBytes
checkExecModel (ExecTpuV7 tcs scs dmaStages mxuM mxuN rows cols links) =
  let sp = megaSpec MegaTpuV7
  in if tcs == 0 || scs == 0 || links == 0
       then Left ErrZeroCoreCount
     else if tcs > sp.maxPersistentUnits
       then Left (ErrCoreCountExceedsHw tcs sp.maxPersistentUnits)
     else if scs > sp.sparseCoreCount
       then Left (ErrCoreCountExceedsHw scs sp.sparseCoreCount)
     else if dmaStages < 2 || dmaStages > sp.maxAsyncStages
       then Left (ErrBadAsyncStages dmaStages sp.maxAsyncStages)
     else if mxuM /= sp.mxuRows || mxuN /= sp.mxuCols
       then Left (ErrBadMxuGeometry mxuM mxuN sp.mxuRows sp.mxuCols)
     else if rows /= sp.tileAlignRows || cols /= sp.tileAlignCols
       then Left (ErrBadTileGeometry rows cols sp.tileAlignRows sp.tileAlignCols)
     else Right ()
checkExecModel (ExecMetalM6 passes threads m n _) =
  let sp = megaSpec MegaMetalM6
  in if passes == 0
       then Left ErrZeroCoreCount
     else if threads == 0 || threads > sp.maxThreadsPerUnit || natMod threads sp.warpWidth /= 0
       then Left (ErrThreadsInvalid threads sp.warpWidth sp.maxThreadsPerUnit)
     else if m /= sp.tileAlignRows || n /= sp.tileAlignCols
       then Left (ErrBadTileGeometry m n sp.tileAlignRows sp.tileAlignCols)
     else Right ()

||| Complete input specification for a persistent megakernel across `numLayers` fused layers.
public export
record MegakernelPlan (tgt : MegaTarget) where
  constructor MkMegakernelPlan
  planName  : String
  numLayers : Nat
  execModel : ExecModel tgt
  requests  : List ScratchReq
  syncEdges : List SyncEdge
  syncTrace : List SyncAction

||| Proof-carrying compiled megakernel plan.
||| Carries erased proof that `reservedScratchBytes execModel + overlay.peakBytes <= ceiling`.
public export
record VerifiedMegakernel (tgt : MegaTarget) where
  constructor MkVerifiedMegakernel
  planName            : String
  numLayers           : Nat
  execModel           : ExecModel tgt
  overlay             : VerifiedOverlay tgt
  sync                : VerifiedSync tgt
  0 totalScratchFitOk : LTE (reservedScratchBytes execModel + overlay.peakBytes)
                            (megaSpec tgt).scratchCeilingBytes

||| Total combined scratchpad bytes (reserved paged ring + overlaid scratchpad union).
public export
totalScratchBytes : {0 tgt : MegaTarget} -> VerifiedMegakernel tgt -> Nat
totalScratchBytes vm = reservedScratchBytes vm.execModel + vm.overlay.peakBytes

||| Integer percentage reduction achieved by scratchpad phase overlaying:
||| `100 * (naive - peak) / naive`, or `0` when `naive == 0`.
public export
overlaySavingsPercent : {0 tgt : MegaTarget} -> VerifiedOverlay tgt -> Nat
overlaySavingsPercent ov =
  if ov.naiveSumBytes == 0
    then 0
    else natDiv (minus ov.naiveSumBytes ov.peakBytes * 100) ov.naiveSumBytes

||| Integer compression ratio scaled by 100 (`naive * 100 / peak`, e.g., `350` = 3.50x).
public export
overlayCompressionX100 : {0 tgt : MegaTarget} -> VerifiedOverlay tgt -> Nat
overlayCompressionX100 ov =
  if ov.peakBytes == 0
    then 100
    else natDiv (ov.naiveSumBytes * 100) ov.peakBytes

||| Top-level megakernel planner & verifier.
||| Checks execution model, allocates & proves non-overlapping scratchpad union,
||| checks combined `(reserved ring + overlay peak) <= target ceiling`, and
||| verifies linear sync protocol + SparseCore Push/Pull + Metal spinlock safety.
public export
planMegakernel :
  {tgt : MegaTarget} ->
  MegakernelPlan tgt ->
  Either MegaErr (VerifiedMegakernel tgt)
planMegakernel {tgt} plan = do
  if plan.numLayers == 0
    then Left ErrEmptyLayers
    else Right ()
  checkExecModel plan.execModel
  ov <- allocateScratchOverlay tgt plan.requests
  sy <- verifySyncProtocol tgt plan.syncEdges plan.syncTrace
  case decideBool (reservedScratchBytes plan.execModel + ov.peakBytes <= (megaSpec tgt).scratchCeilingBytes) of
    IsFalse _ => Left (ErrScratchOverflow tgt (reservedScratchBytes plan.execModel + ov.peakBytes) (megaSpec tgt).scratchCeilingBytes)
    IsTrue fitPrf =>
      Right (MkVerifiedMegakernel
        plan.planName plan.numLayers plan.execModel ov sy
        (lteBoolSound (reservedScratchBytes plan.execModel + ov.peakBytes)
                      (megaSpec tgt).scratchCeilingBytes fitPrf))

||| Concise human-readable plan summary for diagnostics and test output.
public export
renderPlanSummary : {tgt : MegaTarget} -> VerifiedMegakernel tgt -> String
renderPlanSummary {tgt} vm =
  let sp      = megaSpec tgt
      cx      = overlayCompressionX100 vm.overlay
      whole   = natDiv cx 100
      frac    = natMod cx 100
      fracStr = if frac < 10 then "0" ++ show frac else show frac
      resB    = reservedScratchBytes vm.execModel
      totB    = totalScratchBytes vm
  in vm.planName ++ " [" ++ show tgt ++ ", " ++ show vm.numLayers ++ " layers, "
     ++ show sp.scratchKind ++ "]: total=" ++ show totB ++ "B (ring=" ++ show resB
     ++ "B + overlay=" ++ show vm.overlay.peakBytes ++ "B) / limit="
     ++ show sp.scratchCeilingBytes ++ "B (naive=" ++ show vm.overlay.naiveSumBytes
     ++ "B, " ++ show whole ++ "." ++ fracStr ++ "x smaller, "
     ++ show (length vm.overlay.placed) ++ " slices, "
     ++ show (length vm.sync.edges) ++ " sync edges, "
     ++ show (length vm.sync.actions) ++ " sync ops)"
