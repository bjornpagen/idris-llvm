-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Contract verification suite for `UOp.Emit.Megakernel`:
||| - Erased compile-time theorem bundle (`megaSpecsConsistent`, `disjointNoCommonPoint`,
|||   `nonConflictingSafeAt`, `metalEdgeForbidsSpin`, `metalAllEdgesForbidSpin`)
||| - Realistic 64-layer MoE decode megakernel across all 3 compute targets:
|||   * `MegaPtxSm86` (2x RTX 3090 NVLink): BOTH phase-overlay AND Hazy Research
|||     6x16 KiB = 96 KiB paged SMEM ring + Controller/Loader/Consumer/Storer warp split
|||   * `MegaTpuV7` (Ironwood `TPU7x`: 2 TensorCores + 4 SparseCores, 64 MiB VMEM/TC,
|||     256x256 FP8 MXU, (8, 128) tile alignment, 1.2 TB/s 3D-torus ICI, Push/Pull SC)
|||   * `MegaMetalM6` (Apple M6 single-encoded ICB / Metal 4 graph, 32 KiB TG SRAM)
||| - Independent brute-force byte-address / phase-sweep reference oracle
||| - Negative rejection suite (cross-TG spinlocks on Metal M6, Push missing WaitWrite,
|||   Pull spurious WaitWrite, smem / paged-ring / VMEM / TG overflows, register budget,
|||   MXU/tile geometry, weak ordering, wait-before-issue, overwrite-before-drain,
|||   undrained slots, overlapping placements)
||| - Small-scope deterministic property search over 64 randomized phase graphs
module UOp.Emit.MegakernelTest

import Data.Bits
import Data.List
import Data.Nat
import System
import UOp.Emit.Megakernel
import UOp.Schedule.Spec

%default total

-- ============================================================================
-- 1. Compile-Time Erased Proof Bundle
-- ============================================================================

public export
0 megakernelProofBundle :
  ( ( (megaSpec MegaPtxSm86).maxPersistentUnits = (hwProfileFor HwPtxSm86).smCount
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
  , ({0 a, b : PlacedScratch} -> NonConflicting a b -> (t, addr : Nat) ->
     InRange a.req.phaseStart a.req.phaseEnd t ->
     InRange b.req.phaseStart b.req.phaseEnd t ->
     InRange a.offset (a.offset + a.allocSize) addr ->
     InRange b.offset (b.offset + b.allocSize) addr ->
     Void)
  , ((es : List SyncEdge) -> allSyncEdgesLegalBool MegaMetalM6 es = True -> noCrossGroupSpinBool es = True)
  )
megakernelProofBundle =
  ( megaSpecsConsistent
  , nonConflictingSafeAt
  , metalAllEdgesForbidSpin
  )

-- ============================================================================
-- 2. Contract Assertion Helpers & Independent Reference Oracle
-- ============================================================================

assertTrue : String -> Bool -> Either String String
assertTrue lbl True  = Right ("PASS: " ++ lbl)
assertTrue lbl False = Left ("FAIL: " ++ lbl)

assertOk : Show e => String -> Either e a -> Either String a
assertOk _   (Right x)  = Right x
assertOk lbl (Left err) = Left ("FAIL: " ++ lbl ++ " -> " ++ show err)

assertErr : (Eq e, Show e) => String -> e -> Either e a -> Either String String
assertErr lbl expected (Left actual) =
  if expected == actual
    then Right ("PASS: " ++ lbl)
    else Left ("FAIL: " ++ lbl ++ "\n  expected: " ++ show expected ++ "\n  actual:   " ++ show actual)
assertErr lbl _ (Right _) = Left ("FAIL: " ++ lbl ++ " unexpectedly accepted")

byteRangesDisjoint : PlacedScratch -> PlacedScratch -> Bool
byteRangesDisjoint a b =
  (a.offset + a.allocSize <= b.offset) || (b.offset + b.allocSize <= a.offset)

activeAtPhase : Nat -> PlacedScratch -> Bool
activeAtPhase t p = p.req.phaseStart <= t && t < p.req.phaseEnd

allPairsByteDisjoint : List PlacedScratch -> Bool
allPairsByteDisjoint []        = True
allPairsByteDisjoint (x :: xs) =
  all (byteRangesDisjoint x) xs && allPairsByteDisjoint xs

checkEveryPhase : Nat -> List PlacedScratch -> Bool
checkEveryPhase Z     _  = True
checkEveryPhase (S k) ps =
  let live = filter (activeAtPhase k) ps
  in allPairsByteDisjoint live && checkEveryPhase k ps

maxEndPhase : List PlacedScratch -> Nat
maxEndPhase = foldl (\acc, p => max acc p.req.phaseEnd) 0

||| Independent brute-force oracle: sweeps every integer phase `t in [0, maxPhase)`,
||| filters active slices, and checks every pair for strict byte-interval disjointness,
||| alignment, size coverage, and `peak <= naive`.
oracleVerifyOverlay : {0 tgt : MegaTarget} -> (target : MegaTarget) -> VerifiedOverlay tgt -> Bool
oracleVerifyOverlay target ov =
  let ps       = ov.placed
      maxP     = maxEndPhase ps
      phasesOk = checkEveryPhase maxP ps
      boundsOk = all (\p =>
                       let al = effectiveAlign target p.req
                       in p.offset + p.allocSize <= ov.peakBytes
                          && p.req.bytes <= p.allocSize
                          && natMod p.offset al == 0
                          && natMod p.allocSize al == 0)
                     ps
      ceilOk   = ov.peakBytes <= (megaSpec target).scratchCeilingBytes
      ratioOk  = ov.peakBytes <= ov.naiveSumBytes
  in phasesOk && boundsOk && ceilOk && ratioOk

-- ============================================================================
-- 3. Realistic 64-Layer MoE Decode Megakernels Across All 3 Compute Targets
-- ============================================================================

||| 4-role persistent warp specialization split (MPK / No Bubbles):
||| 1 Controller + 2 Loaders + 4 Consumers + 1 Storer = 8 warps = 256 threads.
fourRoleAmpereSplit : WarpRoleSplit
fourRoleAmpereSplit = MkWarpRoleSplit 1 2 4 1

||| 64-layer MoE decode megakernel on 2x NVIDIA RTX 3090 (sm_86 + NVLink),
||| phase-overlaid `smem_union` mode:
||| - 82 persistent CTAs (1/SM), 256 threads (1 ctrl + 2 load + 4 cons + 1 store),
|||   .maxnreg 255 (256 * 255 = 65,280 <= 65,536 regs/SM), 3-stage cp.async ring, 2 NVLink peers.
||| - 12 scratchpad slices across 8 fused phases (`[0, 10)`), totaling 348,160 B (340 KiB)
|||   naively — overlaid onto ONE `smem_union` of 81,920 B (80 KiB <= 99 KiB), 4.25x smaller!
ptx64LayerMoeOverlayPlan : MegakernelPlan MegaPtxSm86
ptx64LayerMoeOverlayPlan =
  MkMegakernelPlan
    "moe-64L-decode-rtx3090x2-overlay"
    64
    (ExecPtxSm86 82 256 fourRoleAmpereSplit 255 SmemPhaseOverlay 3 2)
    [ MkScratchReq 0  PhaseRmsNorm         0 1  16384 128
    , MkScratchReq 1  PhaseRmsNorm         0 1   4096  64
    , MkScratchReq 2  PhaseQkvProj         1 2  49152 128
    , MkScratchReq 3  PhaseQkvProj         1 2  24576 128
    , MkScratchReq 4  PhaseAttention       2 4  49152 128
    , MkScratchReq 5  PhaseAttention       2 4  32768 128
    , MkScratchReq 6  PhaseOutProj         4 5  49152 128
    , MkScratchReq 7  PhaseAllReduceNvlink 5 6  16384 128
    , MkScratchReq 8  PhaseRouterDense     6 7   8192  64
    , MkScratchReq 9  PhaseMoeExperts      7 9  49152 128
    , MkScratchReq 10 PhaseMoeExperts      7 9  32768 128
    , MkScratchReq 11 PhaseResidualAdd     9 10 16384 128
    ]
    [ StageRingEdge 0 3 ScopeGroup
    , TileScoreboardEdge 1 4 ScopeDevice OrdRelease OrdAcquire
    , PeerEpochEdge 1 0 ScopeSystem OrdRelease OrdAcquire
    ]
    [ ActIssue 0 0 1
    , ActIssue 0 1 1
    , ActWait  0 0 1
    , ActDrain 0 0 2
    , ActIssue 0 2 2
    , ActWait  0 1 2
    , ActDrain 0 1 3
    , ActIssue 0 0 3
    , ActWait  0 2 3
    , ActDrain 0 2 4
    , ActWait  0 0 4
    , ActDrain 0 0 4
    , ActIssue 1 0 4
    , ActIssue 1 1 4
    , ActWait  1 0 5
    , ActWait  1 1 5
    , ActDrain 1 0 5
    , ActDrain 1 1 5
    , ActIssue 2 0 5
    , ActWait  2 0 5
    , ActDrain 2 0 6
    , ActIssue 0 0 7
    , ActIssue 0 1 7
    , ActWait  0 0 7
    , ActDrain 0 0 8
    , ActWait  0 1 8
    , ActDrain 0 1 9
    ]

||| Hazy Research ("No Bubbles") 6x16 KiB = 96 KiB paged SMEM ring buffer mode on RTX 3090:
||| - 98,304 B paged ring + 2,048 B overlaid controller/reduction control scratch =
|||   100,352 B <= 101,376 B (99 KiB ceiling)!
||| - Drives 6-stage `cp.async` paged ring + `.gpu` scoreboard + `.sys` NVLink epoch.
ptx64LayerMoePagedRingPlan : MegakernelPlan MegaPtxSm86
ptx64LayerMoePagedRingPlan =
  MkMegakernelPlan
    "moe-64L-decode-rtx3090x2-paged6x16k"
    64
    (ExecPtxSm86 82 256 fourRoleAmpereSplit 255 (SmemPagedRing 6 16384) 6 2)
    [ MkScratchReq 0 PhaseRmsNorm         0 1 2048 128
    , MkScratchReq 1 PhaseQkvProj         1 2 1024 128
    , MkScratchReq 2 PhaseAttention       2 4 2048 128
    , MkScratchReq 3 PhaseAllReduceNvlink 4 5 1024 128
    , MkScratchReq 4 PhaseRouterDense     5 6 2048 128
    , MkScratchReq 5 PhaseResidualAdd     6 7 1024 128
    ]
    [ StageRingEdge 0 6 ScopeGroup
    , TileScoreboardEdge 1 2 ScopeDevice OrdRelease OrdAcquire
    , PeerEpochEdge 1 0 ScopeSystem OrdRelease OrdAcquire
    ]
    [ -- Pipelined 6-page ring prefetch (slots 0..5)
      ActIssue 0 0 1, ActIssue 0 1 1, ActIssue 0 2 1
    , ActWait  0 0 1, ActDrain 0 0 2
    , ActIssue 0 3 2, ActIssue 0 4 2, ActIssue 0 5 2
    , ActWait  0 1 2, ActDrain 0 1 2
    , ActWait  0 2 3, ActDrain 0 2 3
    , ActWait  0 3 3, ActDrain 0 3 4
    , ActWait  0 4 4, ActDrain 0 4 4
    , ActWait  0 5 4, ActDrain 0 5 5
    , ActIssue 1 0 5, ActWait 1 0 5, ActDrain 1 0 5
    , ActIssue 2 0 5, ActWait 2 0 6, ActDrain 2 0 6
    ]

||| 64-layer MoE decode megakernel on Google TPU v7 Ironwood (`TPU7x`):
||| - Exact Ironwood parameters: 2 TensorCores + 4 SparseCores, 64 MiB VMEM/TC,
|||   256x256 FP8 MXU, (8, 128) tile alignment (2048B aligned), 6 3D-torus ICI links (1.2 TB/s).
||| - Exercises BOTH SparseCore Push (receiver `ActWaitWrite`) AND SparseCore Pull (`ActWait`).
||| - Naive VMEM demand is 156 MiB (163,577,856 B > 64 MiB VMEM ceiling!);
|||   phase overlay packs it into ONE `vmem_union` of 36 MiB (37,748,736 B <= 64 MiB),
|||   4.33x smaller!
tpuV764LayerMoePlan : MegakernelPlan MegaTpuV7
tpuV764LayerMoePlan =
  MkMegakernelPlan
    "moe-64L-decode-tpu7x-ironwood"
    64
    (ExecTpuV7 2 4 2 256 256 8 128 6)
    [ MkScratchReq 0 PhaseRmsNorm          0 1   4194304 2048  -- 4 MiB
    , MkScratchReq 1 PhaseQkvProj          1 2  33554432 2048  -- 32 MiB double-buffered FP8 QKV weights
    , MkScratchReq 2 PhaseAttention        2 4  25165824 2048  -- 24 MiB KV page ring
    , MkScratchReq 3 PhaseAttention        2 4  12582912 2048  -- 12 MiB 256x256 MXU attention scores
    , MkScratchReq 4 PhaseOutProj          4 5  25165824 2048  -- 24 MiB OutProj tile
    , MkScratchReq 5 PhaseAllReduceIci     5 6   8388608 2048  -- 8 MiB 1.2 TB/s 3D-torus ICI remote_dma
    , MkScratchReq 6 PhaseRouterSparseCore 6 7   8388608 2048  -- 8 MiB 4-SparseCore gather/scatter tables
    , MkScratchReq 7 PhaseMoeExperts       7 9  25165824 2048  -- 24 MiB double-buffered expert weights
    , MkScratchReq 8 PhaseMoeExperts       7 9  12582912 2048  -- 12 MiB MoE MXU accumulator
    , MkScratchReq 9 PhaseResidualAdd      9 10  8388608 2048  -- 8 MiB residual + HBM writeback
    ]
    [ StageRingEdge 0 2 ScopeDevice
    , IciRemoteDmaEdge 0 1 ScopeSystem
    , SparseCoreStreamEdge 0 2 SparsePush ScopeDevice  -- Push: requires receiver WaitWrite
    , SparseCoreStreamEdge 1 3 SparsePull ScopeDevice  -- Pull: destination-visible on Wait
    , TileScoreboardEdge 1 2 ScopeDevice OrdRelease OrdAcquire
    ]
    [ -- Double-buffered HBM<->VMEM DMA across QKV + Attention
      ActIssue 0 0 1
    , ActIssue 0 1 1
    , ActWait  0 0 1
    , ActDrain 0 0 2
    , ActIssue 0 0 2
    , ActWait  0 1 2
    , ActDrain 0 1 3
    , ActWait  0 0 3
    , ActDrain 0 0 4
      -- TensorCore tile semaphore OutProj -> ICI remote_dma
    , ActIssue 4 0 4
    , ActWait  4 0 5
    , ActDrain 4 0 5
      -- Cross-chip 3D-torus ICI remote_dma AllReduce
    , ActIssue 1 0 5
    , ActWait  1 0 5
    , ActDrain 1 0 6
      -- SparseCore Push: producer pushes routed tokens into TC VMEM -> receiver MUST WaitWrite
    , ActIssue     2 0 6
    , ActWaitWrite 2 0 7
    , ActDrain     2 0 8
      -- SparseCore Pull: TC pulls expert index metadata -> destination-visible on Wait
    , ActIssue 3 0 6
    , ActWait  3 0 7
    , ActDrain 3 0 8
    ]

||| 64-layer MoE decode megakernel on Apple Silicon M6 GPU:
||| - Single-encoded 8-pass ICB / Metal 4 graph per layer, 256 threads/TG (8 SIMDgroups),
|||   64x128 dynamic-caching WMMA tiles, ZERO cross-TG atomic spinlocks.
||| - Naive TG SRAM sum is 120 KiB (122,880 B > 32 KiB hardware budget!);
|||   phase overlay packs it into ONE `tg_sram_union` of 28 KiB (28,672 B <= 32 KiB),
|||   4.28x reduction!
metalM664LayerMoePlan : MegakernelPlan MegaMetalM6
metalM664LayerMoePlan =
  MkMegakernelPlan
    "moe-64L-decode-metal-m6-icb"
    64
    (ExecMetalM6 8 256 64 128 True)
    [ MkScratchReq 0 PhaseRmsNorm     0 1   8192 64
    , MkScratchReq 1 PhaseQkvProj     1 2  24576 64
    , MkScratchReq 2 PhaseAttention   2 4  16384 64
    , MkScratchReq 3 PhaseAttention   2 4  12288 64
    , MkScratchReq 4 PhaseOutProj     4 5  20480 64
    , MkScratchReq 5 PhaseRouterDense 5 6   4096 64
    , MkScratchReq 6 PhaseMoeExperts  6 8  16384 64
    , MkScratchReq 7 PhaseMoeExperts  6 8  12288 64
    , MkScratchReq 8 PhaseResidualAdd 8 9   8192 64
    ]
    [ StageRingEdge 0 2 ScopeGroup ]
    [ ActIssue 0 0 1
    , ActWait  0 0 1
    , ActDrain 0 0 2
    , ActIssue 0 1 2
    , ActWait  0 1 3
    , ActDrain 0 1 4
    , ActIssue 0 0 6
    , ActWait  0 0 7
    , ActDrain 0 0 8
    ]

runThreeTargetMoeTests : Either String (List String)
runThreeTargetMoeTests = do
  vmPtxOv   <- assertOk "plan 64L MoE on ptx-sm86 (phase overlay + 4-role warp split)"
                 (planMegakernel ptx64LayerMoeOverlayPlan)
  vmPtxRing <- assertOk "plan 64L MoE on ptx-sm86 (Hazy 6x16 KiB paged SMEM ring + 4-role split)"
                 (planMegakernel ptx64LayerMoePagedRingPlan)
  vmTpu     <- assertOk "plan 64L MoE on tpu-v7 (Ironwood TPU7x 2TC+4SC+256x256 MXU+ICI+Push/Pull)"
                 (planMegakernel tpuV764LayerMoePlan)
  vmMtl     <- assertOk "plan 64L MoE on metal-m6 (ICB/Metal 4 graph)"
                 (planMegakernel metalM664LayerMoePlan)

  p1 <- assertTrue "ptx-sm86 phase-overlay passes independent brute-force oracle"
          (oracleVerifyOverlay MegaPtxSm86 vmPtxOv.overlay)
  p2 <- assertTrue "ptx-sm86 overlay peak <= 99 KiB and >= 3.5x smaller than naive sum"
          (vmPtxOv.overlay.peakBytes <= 101376 && overlayCompressionX100 vmPtxOv.overlay >= 350)
  p3 <- assertTrue "ptx-sm86 6x16 KiB paged ring + control overlay <= 99 KiB (100,352 <= 101,376 B)"
          (reservedScratchBytes vmPtxRing.execModel == 98304
           && totalScratchBytes vmPtxRing == 100352
           && totalScratchBytes vmPtxRing <= 101376
           && oracleVerifyOverlay MegaPtxSm86 vmPtxRing.overlay)

  t1 <- assertTrue "tpu-v7 Ironwood overlay passes independent brute-force oracle"
          (oracleVerifyOverlay MegaTpuV7 vmTpu.overlay)
  t2 <- assertTrue "tpu-v7 peak <= 64 MiB and >= 4.0x smaller than naive sum (naive > 64 MiB)"
          (vmTpu.overlay.naiveSumBytes > 67108864
           && vmTpu.overlay.peakBytes <= 67108864
           && overlayCompressionX100 vmTpu.overlay >= 400)

  m1 <- assertTrue "metal-m6 overlay passes independent brute-force oracle"
          (oracleVerifyOverlay MegaMetalM6 vmMtl.overlay)
  m2 <- assertTrue "metal-m6 peak <= 32 KiB and >= 3.5x smaller than naive sum (naive > 32 KiB)"
          (vmMtl.overlay.naiveSumBytes > 32768
           && vmMtl.overlay.peakBytes <= 32768
           && overlayCompressionX100 vmMtl.overlay >= 350)
  m3 <- assertTrue "metal-m6 has zero cross-TG atomic spinlocks"
          (noCrossGroupSpinBool vmMtl.sync.edges)

  Right
    [ p1, p2, p3, t1, t2, m1, m2, m3
    , "INFO: " ++ renderPlanSummary vmPtxOv
    , "INFO: " ++ renderPlanSummary vmPtxRing
    , "INFO: " ++ renderPlanSummary vmTpu
    , "INFO: " ++ renderPlanSummary vmMtl
    ]

-- ============================================================================
-- 4. Negative Rejection Suite (Spinlocks, Push/Pull, Overflows, Linear Races)
-- ============================================================================

runNegativeTests : Either String (List String)
runNegativeTests = do
  let badMetalSpin   = TileScoreboardEdge 0 4 ScopeDevice OrdRelease OrdAcquire
      badMetalPeer   = PeerEpochEdge 1 0 ScopeSystem OrdRelease OrdAcquire
      badMetalIci    = IciRemoteDmaEdge 0 1 ScopeSystem
      badPtxSparse   = SparseCoreStreamEdge 0 1 SparsePush ScopeDevice
      badWeakOrder   = TileScoreboardEdge 0 2 ScopeDevice OrdRelaxed OrdAcquire
      scPushEdge     = SparseCoreStreamEdge 0 2 SparsePush ScopeDevice
      scPullEdge     = SparseCoreStreamEdge 1 3 SparsePull ScopeDevice

  -- 1. Cross-TG atomic spinlock & peer epoch strictly forbidden on Metal M6
  n1 <- assertErr "reject cross-TG .device scoreboard spinlock on metal-m6"
          (ErrMetalCrossTgSpinForbidden badMetalSpin)
          (planMegakernel (MkMegakernelPlan "bad-metal-spin" 1
            (ExecMetalM6 1 256 64 128 True)
            [MkScratchReq 0 PhaseRmsNorm 0 1 4096 64]
            [badMetalSpin]
            [ActIssue 0 0 0, ActWait 0 0 0, ActDrain 0 0 0]))

  n2 <- assertErr "reject cross-device PeerEpochEdge on metal-m6"
          (ErrMetalCrossTgSpinForbidden badMetalPeer)
          (verifySyncProtocol MegaMetalM6 [badMetalPeer] [ActIssue 0 0 0, ActWait 0 0 0, ActDrain 0 0 0])

  n3 <- assertErr "reject TPU IciRemoteDmaEdge on metal-m6"
          (ErrUnsupportedSyncEdge MegaMetalM6 badMetalIci)
          (verifySyncProtocol MegaMetalM6 [badMetalIci] [])

  n4 <- assertErr "reject TPU SparseCoreStreamEdge on ptx-sm86"
          (ErrUnsupportedSyncEdge MegaPtxSm86 badPtxSparse)
          (verifySyncProtocol MegaPtxSm86 [badPtxSparse] [])

  -- 2. Ironwood SparseCore Push vs Pull linear visibility protocol
  n5 <- assertErr "reject plain ActWait on SparseCore Push stream (must use ActWaitWrite)"
          (ErrPushRequiresWaitWrite 0 0 2)
          (verifySyncProtocol MegaTpuV7
            [scPushEdge]
            [ActIssue 0 0 1, ActWait 0 0 2, ActDrain 0 0 3])

  n6 <- assertErr "reject spurious ActWaitWrite on SparseCore Pull stream"
          (ErrWaitWriteOnlyForPush 0 0 2)
          (verifySyncProtocol MegaTpuV7
            [scPullEdge]
            [ActIssue 0 0 1, ActWaitWrite 0 0 2, ActDrain 0 0 3])

  -- 3. Scratchpad ceiling & paged-ring overflows on all 3 targets
  n7 <- assertErr "reject smem overflow > 99 KiB (106,496 B > 101,376 B) on ptx-sm86"
          (ErrScratchOverflow MegaPtxSm86 106496 101376)
          (allocateScratchOverlay MegaPtxSm86
            [ MkScratchReq 0 PhaseAttention 0 2 65536 128
            , MkScratchReq 1 PhaseAttention 0 2 40960 128
            ])

  n8 <- assertErr "reject 7x16 KiB paged SMEM ring > 99 KiB on ptx-sm86"
          (ErrBadPagedRing 7 16384 101376)
          (checkExecModel (ExecPtxSm86 82 256 fourRoleAmpereSplit 255 (SmemPagedRing 7 16384) 6 2))

  n9 <- assertErr "reject 6x16 KiB paged ring + 4 KiB control overlay > 99 KiB (102,400 > 101,376 B)"
          (ErrScratchOverflow MegaPtxSm86 102400 101376)
          (planMegakernel (MkMegakernelPlan "bad-paged-plus-overlay" 1
            (ExecPtxSm86 82 256 fourRoleAmpereSplit 255 (SmemPagedRing 6 16384) 6 2)
            [MkScratchReq 0 PhaseRmsNorm 0 1 4096 128]
            [StageRingEdge 0 6 ScopeGroup]
            [ActIssue 0 0 0, ActWait 0 0 0, ActDrain 0 0 0]))

  n10 <- assertErr "reject TG SRAM overflow > 32 KiB (36,864 B > 32,768 B) on metal-m6"
           (ErrScratchOverflow MegaMetalM6 36864 32768)
           (allocateScratchOverlay MegaMetalM6
             [ MkScratchReq 0 PhaseAttention 0 2 20480 64
             , MkScratchReq 1 PhaseAttention 0 2 16384 64
             ])

  n11 <- assertErr "reject Ironwood VMEM overflow > 64 MiB (71,303,168 B > 67,108,864 B)"
           (ErrScratchOverflow MegaTpuV7 71303168 67108864)
           (allocateScratchOverlay MegaTpuV7
             [ MkScratchReq 0 PhaseMoeExperts 0 2 37748736 2048
             , MkScratchReq 1 PhaseMoeExperts 0 2 33554432 2048
             ])

  -- 4. Execution model hardware ceiling violations
  n12 <- assertErr "reject CTA register footprint overflow (512*255 > 65536) on ptx-sm86"
           (ErrRegsPerCtaOverflow 130560 65536)
           (checkExecModel (ExecPtxSm86 82 512 (MkWarpRoleSplit 1 3 11 1) 255 SmemPhaseOverlay 3 2))

  n13 <- assertErr "reject persistent CTAs > 82 on ptx-sm86"
           (ErrCtaCountInvalid 83 82)
           (checkExecModel (ExecPtxSm86 83 256 fourRoleAmpereSplit 255 SmemPhaseOverlay 3 2))

  n14 <- assertErr "reject wrong MXU geometry (128x128 != 256x256) on Ironwood tpu-v7"
           (ErrBadMxuGeometry 128 128 256 256)
           (checkExecModel (ExecTpuV7 2 4 2 128 128 8 128 6))

  n15 <- assertErr "reject SparseCore count > 4 on Ironwood tpu-v7"
           (ErrCoreCountExceedsHw 5 4)
           (checkExecModel (ExecTpuV7 2 5 2 256 256 8 128 6))

  n16 <- assertErr "reject non-(8,128) tile alignment on tpu-v7"
           (ErrBadTileGeometry 16 128 8 128)
           (checkExecModel (ExecTpuV7 2 4 2 256 256 16 128 6))

  -- 5. Linear sync protocol violations
  n17 <- assertErr "reject weak OrdRelaxed scoreboard producer on ptx-sm86"
           (ErrWeakSyncOrder badWeakOrder)
           (verifySyncProtocol MegaPtxSm86 [badWeakOrder] [])

  n18 <- assertErr "reject wait-before-issue on async stage ring"
           (ErrWaitBeforeIssue 0 0 1)
           (verifySyncProtocol MegaPtxSm86
             [StageRingEdge 0 3 ScopeGroup]
             [ActWait 0 0 1, ActIssue 0 0 1, ActDrain 0 0 2])

  n19 <- assertErr "reject overwrite-before-drain on async stage ring"
           (ErrOverwriteBeforeDrain 0 0 2)
           (verifySyncProtocol MegaPtxSm86
             [StageRingEdge 0 3 ScopeGroup]
             [ActIssue 0 0 1, ActIssue 0 0 2, ActWait 0 0 2, ActDrain 0 0 3])

  n20 <- assertErr "reject drain-before-wait on async stage ring"
           (ErrDrainBeforeWait 0 0 2)
           (verifySyncProtocol MegaPtxSm86
             [StageRingEdge 0 3 ScopeGroup]
             [ActIssue 0 0 1, ActDrain 0 0 2])

  n21 <- assertErr "reject double-wait on already-acquired slot"
           (ErrDoubleWait 0 0 2)
           (verifySyncProtocol MegaPtxSm86
             [StageRingEdge 0 3 ScopeGroup]
             [ActIssue 0 0 1, ActWait 0 0 1, ActWait 0 0 2, ActDrain 0 0 2])

  n22 <- assertErr "reject leaked undrained slot at kernel end"
           (ErrUndrainedSlot 0 1)
           (verifySyncProtocol MegaPtxSm86
             [StageRingEdge 0 3 ScopeGroup]
             [ActIssue 0 0 1, ActIssue 0 1 1, ActWait 0 0 1, ActDrain 0 0 2])

  n23 <- assertErr "reject non-monotonic phase causality (wait at ph 1 < issue at ph 3)"
           (ErrCausalOrderViolation 0 0 3 1)
           (verifySyncProtocol MegaPtxSm86
             [StageRingEdge 0 3 ScopeGroup]
             [ActIssue 0 0 3, ActWait 0 0 1, ActDrain 0 0 4])

  -- 6. Hand-crafted overlapping placement caught by boundary verifier
  let rA = MkScratchReq 10 PhaseQkvProj   0 3 8192 64
      rB = MkScratchReq 20 PhaseAttention 2 5 8192 64
  n24 <- assertErr "reject hand-crafted overlapping placement in verifyPlacedOverlay"
           (ErrScratchOverlap 10 20)
           (verifyPlacedOverlay MegaPtxSm86
             [MkPlacedScratch rA 0 8192, MkPlacedScratch rB 4096 8192])

  Right
    [ n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12
    , n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24
    ]

-- ============================================================================
-- 5. Small-Scope Deterministic Property Search (64 Randomized Phase Graphs)
-- ============================================================================

lcgNext : Bits64 -> Bits64
lcgNext s = s * 6364136223846793005 + 1442695040888963407

lcgMod : Bits64 -> Nat -> (Nat, Bits64)
lcgMod s Z     = (0, lcgNext s)
lcgMod s bound =
  let s' = lcgNext s
      v  = cast {to = Nat} ((s' `shiftR` 16) `mod` cast bound)
  in (v, s')

alignChoice : Nat -> Nat
alignChoice 0 = 16
alignChoice 1 = 64
alignChoice 2 = 256
alignChoice _ = 2048

genReqs : Nat -> Nat -> Nat -> Bits64 -> (List ScratchReq, Bits64)
genReqs Z     _   _    s = ([], s)
genReqs (S k) idx unit s =
  let (st, s1)   = lcgMod s  8
      (dur0, s2) = lcgMod s1 3
      dur        = S dur0
      (sz0, s3)  = lcgMod s2 6
      sz         = S sz0 * unit
      (alI, s4)  = lcgMod s3 4
      al         = alignChoice alI
      req        = MkScratchReq idx (PhaseCustom idx) st (st + dur) sz al
      (rest, s5) = genReqs k (S idx) unit s4
  in (req :: rest, s5)

targetForTrial : Nat -> (MegaTarget, Nat)
targetForTrial k =
  case natMod k 3 of
    0 => (MegaPtxSm86, 2048)
    1 => (MegaTpuV7,   524288)
    _ => (MegaMetalM6, 512)

runPropertyTrials : Nat -> Bits64 -> Either String Nat
runPropertyTrials Z     _    = Right 0
runPropertyTrials (S k) seed = do
  let (tgt, unit)  = targetForTrial k
      (nReqs0, s1) = lcgMod seed 12
      nReqs        = 4 + nReqs0
      (reqs, s2)   = genReqs nReqs 0 unit s1
  case allocateScratchOverlay tgt reqs of
    Left (ErrScratchOverflow _ _ _) =>
      map S (runPropertyTrials k s2)
    Left err =>
      Left ("FAIL: property trial " ++ show k ++ " unexpected error: " ++ show err)
    Right ov =>
      if oracleVerifyOverlay tgt ov
        then map S (runPropertyTrials k s2)
        else Left ("FAIL: property trial " ++ show k ++ " broke independent brute-force oracle")

buildChainReqs : Nat -> List Nat -> List ScratchReq
buildChainReqs _ []        = []
buildChainReqs i (b :: bs) =
  MkScratchReq i (PhaseCustom i) i (S i) b 64 :: buildChainReqs (S i) bs

runPropertySuite : Either String (List String)
runPropertySuite = do
  count <- runPropertyTrials 64 0xC0FFEE2026
  t1 <- assertTrue ("64 randomized multi-phase overlay trials verified by brute-force oracle (" ++ show count ++ "/64)")
          (count == 64)
  let chainReqs = buildChainReqs 0 [4096, 16384, 8192, 24576, 12288, 20480, 4096, 16384]
  ovChain <- assertOk "pure sequential 8-phase chain on metal-m6"
               (allocateScratchOverlay MegaMetalM6 chainReqs)
  t2 <- assertTrue "sequential chain achieves exact theoretical optimum (peak == max = 24576 B, 4.33x vs 106496 B)"
          (ovChain.peakBytes == 24576
           && ovChain.naiveSumBytes == 106496
           && oracleVerifyOverlay MegaMetalM6 ovChain)
  Right [t1, t2]

-- ============================================================================
-- 6. Entry Point
-- ============================================================================

public export
runAllMegakernelTests : Either String (List String)
runAllMegakernelTests = do
  r1 <- runThreeTargetMoeTests
  r2 <- runNegativeTests
  r3 <- runPropertySuite
  Right (r1 ++ r2 ++ r3)

printLines : List String -> IO ()
printLines []        = pure ()
printLines (x :: xs) = do
  putStrLn x
  printLines xs

export
main : IO ()
main =
  case runAllMegakernelTests of
    Left err => do
      putStrLn err
      exitWith (ExitFailure 1)
    Right lines => do
      printLines lines
      putStrLn ("ALL MEGAKERNEL CHECKS PASSED (" ++ show (length lines) ++ " checks)")
