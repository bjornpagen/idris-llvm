-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Comprehensive `%default total` contract verification suite for Google TPU v7
||| (Ironwood+, `TPU7x`):
||| - Compile-time erased witness bundle pinning every theorem in `UOp.Proof.TpuV7`
|||   with zero escape hatches (`believe_me` / `assert_total`)
||| - Exhaustive `(8, 128)` VREG bijection (`1,024/1,024`) & `2x2` `128x128` -> `256x256`
|||   MXU sub-tile composition runtime checks
||| - Small-scope boundary search verifying rejection of every misaligned VMEM tile,
|||   non-128 MXU dimension, and VMEM SRAM overflow (no silent hardware cache fallback)
||| - Structural MLIR contract oracles for StableHLO (FP8 `dot_general`, `reduce`,
|||   ICI `all_reduce` / `all_to_all` / `collective_permute`, `@tpu_custom_call`)
|||   and Mosaic persistent multi-layer megakernel (double-buffered HBM<->VMEM DMA,
|||   3D-torus ICI `enqueue_remote_dma` + hardware semaphores, `(8, 128)` aligned
|||   VREG loads/stores, `256x256` `2x2` FP8 MXU `vector.contract`, VMEM phase
|||   overlay, and asymmetric SparseCore Push-WaitWrite / Pull MoE gather)
||| - End-to-end `UOp.Arena.FnGraph` lowering to both StableHLO & Mosaic.
module UOp.Emit.TPU.Test

import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Data.SortedSet as SS
import Data.String
import System
import UOp.Arena
import UOp.Bits
import UOp.Emit.TPU.Mosaic
import UOp.Emit.TPU.StableHLO
import UOp.Emit.TPU.Types
import UOp.ExtSym
import UOp.Op
import UOp.Proof.TensorCore
import UOp.Proof.TpuV7
import UOp.Schedule.Apply
import UOp.Schedule.Contraction
import UOp.Schedule.Spec
import UOp.TargetProofs
import UOp.Typed
import UOp.Types

%default total

-- 1. Compile-Time Erased Proof Witness Bundle (`--total`, 0 Escape Hatches)

public export
0 tpuV7ProofBundle :
  ( ( UOp.Proof.TpuV7.v7Sublanes * UOp.Proof.TpuV7.v7Lanes = UOp.Proof.TpuV7.v7VregElems
    , UOp.Proof.TpuV7.v7SubTileDim = UOp.Proof.TpuV7.v7Lanes
    , UOp.Proof.TpuV7.v7MxuSubTilesPerAxis * UOp.Proof.TpuV7.v7SubTileDim = UOp.Proof.TpuV7.v7MxuDim
    , UOp.Proof.TpuV7.v7VregsPerSubTile * UOp.Proof.TpuV7.v7Sublanes = UOp.Proof.TpuV7.v7SubTileDim
    , 4 * UOp.Proof.TpuV7.v7VregsPerSubTile = UOp.Proof.TpuV7.v7VregsPerMxuTile
    , UOp.Proof.TpuV7.v7TensorCoresPerChip * UOp.Proof.TpuV7.v7VmemPerCoreMiB = UOp.Proof.TpuV7.v7VmemPerChipMiB
    , UOp.Proof.TpuV7.v7IciLinksPerChip = 2 * UOp.Proof.TpuV7.v7IciTorusAxes
    , 4 * UOp.Proof.TpuV7.v7Mxu128Fp8TileKiB = UOp.Proof.TpuV7.v7Mxu128F32AccumKiB
    , 4 * UOp.Proof.TpuV7.v7Mxu256Fp8TileKiB = UOp.Proof.TpuV7.v7Mxu256F32AccumKiB
    , 2 * UOp.Proof.TpuV7.v7Bf16TflopsI = UOp.Proof.TpuV7.v7Fp8TflopsI
    , 64 * 1024 * 1024 = UOp.Proof.TpuV7.v7VmemPerCoreBytesI
    , 2 * UOp.Proof.TpuV7.v7VmemPerCoreBytesI = UOp.Proof.TpuV7.v7VmemPerChipBytesI
    , 625 * UOp.Proof.TpuV7.v7HbmBwGBsI + 1500 = UOp.Proof.TpuV7.v7Fp8TflopsI * 1000
    , 6 * 200 = UOp.Proof.TpuV7.v7IciBwGBsI
    )
  , ((s : Fin 8) -> (l : Fin 128) -> vregDecode (vregEncode s l) = (s, l),
     (x : Fin 1024) -> vregEncode (Builtin.fst (vregDecode x)) (Builtin.snd (vregDecode x)) = x)
  , ((s1, s2 : Fin 8) -> (l1, l2 : Fin 128) -> vregEncode s1 l1 = vregEncode s2 l2 -> (s1 = s2, l1 = l2))
  , ((x : Fin 1024) -> (s : Fin 8 ** (l : Fin 128 ** vregEncode s l = x)))
  , ((m, n, k : Fin 256) ->
      ( Builtin.snd (mxu256FromVreg (Builtin.fst (mxu256ToVreg (m, k))) (Builtin.snd (mxu256ToVreg (m, k)))) = k
      , Builtin.fst (mxu256FromVreg (Builtin.fst (mxu256ToVreg (k, n))) (Builtin.snd (mxu256ToVreg (k, n)))) = k
      , mxu256FromVreg (Builtin.fst (mxu256ToVreg (m, n))) (Builtin.snd (mxu256ToVreg (m, n))) = (m, n)
      , mxu2x2Encode (Builtin.fst (mxu2x2Decode (m, n))) (Builtin.snd (mxu2x2Decode (m, n))) = (m, n)
      ))
  , ({0 n : Nat} -> Divides 256 n -> Divides 128 n)
  , ({0 n : Nat} -> Divides 128 n -> Divides 8 n)
  , ({0 a : Type} -> (mon : ReduceMonoid a) -> (kBlocks : Nat) -> (f : Nat -> a) ->
      ( foldBlocked mon 0 kBlocks 256 f = foldRange mon 0 (kBlocks * 256) f
      , foldBlocked mon 0 kBlocks 256 f = foldBlocked mon 0 (kBlocks * 2) 128 f
      ))
  , ((p : DoubleBufOverlayPlan) -> Disjoint (stage0Span p) (stage1Span p))
  , ((p : DoubleBufOverlayPlan) -> (sz : Nat) ->
      (Disjoint (stage0Span p) (phaseSpan p sz),
       Disjoint (stage1Span p) (phaseSpan p sz),
       Disjoint (accumSpan p)  (phaseSpan p sz)))
  , ((vp : VerifiedVmemPlan) ->
      ( LTE (spanEnd (stage0Span vp.plan)) vp.plan.vmemCap
      , LTE (spanEnd (stage1Span vp.plan)) vp.plan.vmemCap
      , LTE (spanEnd (accumSpan  vp.plan)) vp.plan.vmemCap
      , (sz : Nat) -> Elem sz vp.plan.phaseBytes ->
        LTE (spanEnd (phaseSpan vp.plan sz)) vp.plan.vmemCap
      ))
  , ({0 s' : DmaState} -> ValidDmaStep ActRead DmaInFlight s' -> Void)
  , ({0 s' : DmaState} -> ValidDmaStep ActEnqueue DmaInFlight s' -> Void)
  , ({0 s' : SemState} -> ValidSemStep ActSemWait SemUnsignaled s' -> Void)
  , (ValidDmaTrace DmaIdle DmaIdle)
  , ({0 nxt : (ScSrcState, ScDestState)} -> ValidScStep ScPush ActScReadDest (ScSrcFree, ScDestPending) nxt -> Void)
  , ({0 nxt : (ScSrcState, ScDestState)} -> ValidScStep ScPull ActScReadDest (ScSrcIdle, ScDestPending) nxt -> Void)
  , (ValidScStep ScPull ActScPullWait (ScSrcIdle, ScDestPending) (ScSrcIdle, ScDestReady))
  , (ValidScStep ScPush ActScPushWaitWrite (ScSrcFree, ScDestPending) (ScSrcFree, ScDestReady))
  )
tpuV7ProofBundle =
  ( v7HardwareIdentities
  , vregTileBijective
  , vregTileNoCollision
  , vregTileSurjective
  , mxu256SystolicKCoverage
  , div256ImpliesDiv128
  , div128ImpliesDiv8
  , mxu256KBlockAccumSound
  , doubleBufStagesDisjoint
  , overlayDisjointResident
  , verifiedPlanAllFitCap
  , readBeforeWaitImpossible
  , overwriteInFlightImpossible
  , waitBeforeSignalImpossible
  , dmaFullCycleTrace
  , scPushReadAfterSrcWaitImpossible
  , scPullReadBeforeWaitImpossible
  , scPullWaitGuaranteesDestVisible
  , scPushWaitWriteEnablesDestRead
  )

||| Compile-time linear QTT protocol check: exercises DMA double-buffer ping-pong,
||| ICI remote RDMA, and asymmetric SparseCore Push (`WaitWrite`) + Pull handles.
linearProtocolSmoke : ()
linearProtocolSmoke =
  let h0 = mkIdleDma 0 0
      h1 = mkIdleDma 1 1
      h0Inf = enqueueDmaH DirHbmToVmem h0
      h1Inf = enqueueDmaH DirHbmToVmem h1
      h0Rdy = waitDmaH h0Inf
      MkLinPair h0Inf2 h1Rdy = pingPongLinearStep DirHbmToVmem h0Rdy h1Inf
      () = closeDma (releaseDmaH (readVmemH (waitDmaH h0Inf2)))
      () = closeDma (releaseDmaH (readVmemH h1Rdy))
      -- Cross-chip ICI remote RDMA
      rBuf = mkIdleDma 2 4
      rSem = mkIciSem 5 0 1
      MkLinPair rBufInf rSemSig = enqueueRemoteDmaH rBuf rSem
      MkLinPair rBufRdy rSemClr = waitRemoteSemH rBufInf rSemSig
      () = closeDma (releaseDmaH (readVmemH rBufRdy))
      () = closeIciSem rSemClr
      -- SparseCore asymmetric Push (requires explicit `waitScPushWriteH` before read)
      p0 = mkScPushHandle 0 6 7
      p1 = enqueueScPushH p0
      p2 = waitScPushSrcDoneH p1
      p3 = reuseScPushSrcH p2
      p4 = waitScPushWriteH p3
      p5 = readScPushDestH p4
      () = closeScPushH (releaseScPushH p5)
      -- SparseCore Pull (wait directly certifies destination visible)
      q0 = mkScPullHandle 1 8
      q1 = enqueueScPullH q0
      q2 = waitScPullDoneH q1
      q3 = readScPullDestH q2
      () = closeScPullH (releaseScPullH q3)
  in ()

-- 2. Structural MLIR Contract Oracle & Assertion Helpers (Zero Brittle SSA Checks)

startsWithChars : List Char -> List Char -> Bool
startsWithChars []        _         = True
startsWithChars (_ :: _)  []        = False
startsWithChars (p :: ps) (c :: cs) = p == c && startsWithChars ps cs

hasSubstr : String -> String -> Bool
hasSubstr needle hay = go (unpack needle) (unpack hay)
  where
    go : List Char -> List Char -> Bool
    go [] _          = True
    go _  []         = False
    go ns (c :: cs)  = startsWithChars ns (c :: cs) || go ns cs

countSubstr : String -> String -> Nat
countSubstr needle hay = go (unpack needle) (unpack hay)
  where
    go : List Char -> List Char -> Nat
    go [] _         = 0
    go _  []        = 0
    go ns (c :: cs) = (if startsWithChars ns (c :: cs) then 1 else 0) + go ns cs

||| Verify balanced `{ }`, `( )`, `[ ]` delimiters across emitted MLIR text.
checkBalancedMlir : String -> Bool
checkBalancedMlir txt = go (unpack txt) 0 0 0 False
  where
    go : List Char -> Int -> Int -> Int -> Bool -> Bool
    go [] cb cp ck inStr = cb == 0 && cp == 0 && ck == 0 && not inStr
    go ('\\' :: _ :: rest) cb cp ck True = go rest cb cp ck True
    go ('"'  :: rest) cb cp ck inStr = go rest cb cp ck (not inStr)
    go (_    :: rest) cb cp ck True  = go rest cb cp ck True
    go ('{'  :: rest) cb cp ck False = go rest (cb + 1) cp ck False
    go ('}'  :: rest) cb cp ck False = if cb <= 0 then False else go rest (cb - 1) cp ck False
    go ('('  :: rest) cb cp ck False = go rest cb (cp + 1) ck False
    go (')'  :: rest) cb cp ck False = if cp <= 0 then False else go rest cb (cp - 1) ck False
    go ('['  :: rest) cb cp ck False = go rest cb cp (ck + 1) False
    go (']'  :: rest) cb cp ck False = if ck <= 0 then False else go rest cb cp (ck - 1) False
    go (_    :: rest) cb cp ck False = go rest cb cp ck False

assertTrue : String -> Bool -> Either String String
assertTrue lbl True  = Right ("  [PASS] " ++ lbl)
assertTrue lbl False = Left  ("  [FAIL] " ++ lbl)

assertEq : (Eq a, Show a) => String -> a -> a -> Either String String
assertEq lbl expected actual =
  if expected == actual
    then Right ("  [PASS] " ++ lbl)
    else Left  ("  [FAIL] " ++ lbl ++ "\n    expected: " ++ show expected ++ "\n    actual:   " ++ show actual)

assertOk : Show e => String -> Either e a -> Either String a
assertOk _   (Right x)  = Right x
assertOk lbl (Left err) = Left ("  [FAIL] " ++ lbl ++ " -> " ++ show err)

assertErrEq : (Eq e, Show e) => String -> e -> Either e a -> Either String String
assertErrEq lbl expected (Left actual) = assertEq lbl expected actual
assertErrEq lbl _        (Right _)     = Left ("  [FAIL] " ++ lbl ++ " unexpectedly succeeded")

checkAllPreds : List (String, Bool) -> Either String (List String)
checkAllPreds [] = Right []
checkAllPreds ((lbl, ok) :: rest) = do
  h <- assertTrue lbl ok
  t <- checkAllPreds rest
  Right (h :: t)

-- 3. Exhaustive `(8, 128)` VREG & `2x2` `256x256` MXU Runtime Bijection Search

enumFins : (n : Nat) -> List (Fin n)
enumFins Z     = []
enumFins (S k) = FZ :: map FS (enumFins k)

testExhaustiveVregBijection : Either String String
testExhaustiveVregBijection =
  let sublanes = enumFins 8
      lanes    = enumFins 128
      pairs    = concatMap (\s => map (\l => (s, l)) lanes) sublanes
      roundOk  = all (\(s, l) => vregDecode (vregEncode s l) == (s, l)) pairs
      encoded  = foldl (\acc, (s, l) => SS.insert (finToNat (vregEncode s l)) acc) SS.empty pairs
      uniqCnt  = length (Prelude.toList encoded)
  in assertTrue ("exhaustive (8, 128) VREG bijection roundtrip + 1024/1024 distinct slots")
                (roundOk && uniqCnt == 1024)

testMxu2x2SubTileSpotCheck : Either String String
testMxu2x2SubTileSpotCheck =
  let qs   : List (Fin 2, Fin 2)
      qs   = [(FZ, FZ), (FZ, FS FZ), (FS FZ, FZ), (FS FZ, FS FZ)]
      pts  : List (Fin 128, Fin 128)
      pts  = [(FZ, FZ), (FZ, last), (last, FZ), (last, last)]
      allC = concatMap (\q => map (\p => (q, p)) pts) qs
      ok   = all (\(q, p) => mxu2x2Decode (mxu2x2Encode q p) == (q, p)) allC
      uniq = length (Prelude.toList (foldl (\acc, (q, p) =>
               let (r, c) = mxu2x2Encode q p
               in SS.insert (finToNat r * 256 + finToNat c) acc) SS.empty allC))
  in assertTrue "2x2 128x128 -> 256x256 Ironwood MXU sub-tile composition bijection"
                (ok && uniq == length allC)

-- 4. Small-Scope Boundary Search (Alignment, MXU Divisibility, Static VMEM Cap)

testBoundarySearch : Either String (List String)
testBoundarySearch = do
  -- Grid of (rows, cols) verifying parseVmemRef rejects ALL misaligned and accepts ALL aligned
  let rowGrid : List Nat = [0, 1, 7, 8, 12, 16, 128, 256]
      colGrid : List Nat = [0, 64, 127, 128, 192, 256, 512]
      grid = concatMap (\r => map (\c => (r, c)) colGrid) rowGrid
      gridOk = all (\(r, c) =>
                 let expectOk = r > 0 && c > 0 && natMod r 8 == 0 && natMod c 128 == 0
                 in case mkVmemRef 0 "tile" r c TpuF8E4M3FN 0 Resident of
                      Right _ => expectOk
                      Left (ErrMisalignedVregTile er ec) => not expectOk && er == r && ec == c
                      Left _ => False) grid
  t1 <- assertTrue ("small-scope grid search (" ++ show (length grid) ++ " VMEM tile shapes) alignment boundary") gridOk
  -- Reject non-128 MXU tiles
  let badMxuSpec = MkTpuKernelSpec "bad_mxu" 1 DoubleBuffered 256 256 256 192 256 256
                     TpuF8E4M3FN TpuF32 v7VmemPerCoreBytes [] [] False 0 0 TpuEpiNone
  t2 <- assertErrEq "reject non-128 MXU tileM=192" (ErrMxuDimNotMultiple128 192) (buildTpuKernel badMxuSpec)
  -- Reject VMEM capacity overflow (zero hardware cache fallback!)
  -- 256x256 FP8: stageA=64KiB + stageB=64KiB => stage=128KiB; 2*stage=256KiB; accum(f32)=256KiB; phase0(f32)=256KiB => peak=768KiB = 786432B
  let tinyCap : Nat = 524288 -- 512 KiB < 768 KiB peak!
      ovfSpec = MkTpuKernelSpec "vmem_ovf" 4 DoubleBuffered 1024 1024 1024 256 256 256
                  TpuF8E4M3FN TpuF32 tinyCap
                  [("phase0", 256, 256, TpuF32)] [] False 0 0 TpuEpiNone
  t3 <- assertErrEq "reject VMEM overflow (768 KiB > 512 KiB cap)" (ErrVmemOverflow 786432 tinyCap) (buildTpuKernel ovfSpec)
  -- Verify phase overlay saves VMEM vs sum-of-phases:
  -- 3 phases of 256 KiB each have max = 256 KiB (peak = 768 KiB <= 800 KiB), whereas naive sum would be 1280 KiB!
  let tightCap : Nat = 819200 -- 800 KiB: fits with phase overlay (768 KiB), impossible without overlay (1280 KiB)!
      ovOkSpec = MkTpuKernelSpec "vmem_overlay_tight" 8 DoubleBuffered 1024 1024 1024 256 256 256
                   TpuF8E4M3FN TpuF32 tightCap
                   [("ph0", 256, 256, TpuF32), ("ph1", 256, 256, TpuF32), ("ph2", 256, 256, TpuF32)]
                   [] False 0 0 TpuEpiNone
  kTight <- assertOk "accept 3-phase VMEM overlay inside tight 800 KiB cap" (buildTpuKernel ovOkSpec)
  t4 <- assertEq "3-phase overlay peak equals 2*stage + accum + max(phases) = 786432B"
                 786432 (peakVmemBytes kTight.vmemPlan.plan)
  Right [t1, t2, t3, t4]

-- 5. StableHLO Contract Verification (FP8 GEMM + ICI `all_reduce` / `all_to_all` / `collective_permute` + `@tpu_custom_call`)

testStableHloEmission : Either String (List String)
testStableHloEmission = do
  let colls =
        [ CollAllReduce IciSum IciAxisX [[0, 1, 2, 3]] 1
        , CollAllToAll 0 0 4 IciAxisY [[0, 1, 2, 3]] 2
        , CollCollectivePermute IciAxisZ [(0, 1), (1, 2), (2, 3), (3, 0)] 3
        ]
      spec = MkTpuKernelSpec "ironwood_fp8_moe_layer" 32 DoubleBuffered
               2048 4096 2048 256 256 256
               TpuF8E4M3FN TpuBF16 v7VmemPerCoreBytes
               [("phase0_attn", 256, 256, TpuF32), ("phase1_moe", 256, 256, TpuF8E4M3FN)]
               colls True 64 2 TpuEpiSilu
  kern <- assertOk "build Ironwood FP8 MoE TpuKernel" (buildTpuKernel spec)
  let mlir = emitTpuKernelStableHlo kern
  checkAllPreds
    [ ("StableHLO balanced MLIR delimiters", checkBalancedMlir mlir)
    , ("StableHLO module header + Ironwood tpu-v7 target", hasSubstr "module @ironwood_fp8_moe_layer" mlir && hasSubstr "tpu-v7-ironwood" mlir)
    , ("StableHLO Ironwood hardware attrs (2 TC, 4 SC, 256 MXU, 64 MiB VMEM, 1200 GB/s ICI)",
        hasSubstr "tpu.tensor_cores = 2" mlir && hasSubstr "tpu.sparse_cores = 4" mlir
        && hasSubstr "tpu.mxu_dim = 256" mlir && hasSubstr "tpu.vmem_per_core_bytes = 67108864" mlir
        && hasSubstr "tpu.ici_bw_gbs = 1200" mlir)
    , ("StableHLO func.func @main present", hasSubstr "func.func public @main(" mlir)
    , ("StableHLO native FP8 dot_general -> f32 accum",
        hasSubstr "stablehlo.dot_general" mlir
        && hasSubstr "tensor<2048x2048xf8E4M3FN>" mlir
        && hasSubstr "tensor<2048x4096xf8E4M3FN>" mlir
        && hasSubstr "-> tensor<2048x4096xf32>" mlir)
    , ("StableHLO ICI all_reduce with replica_groups & channel_handle",
        hasSubstr "stablehlo.all_reduce" mlir && hasSubstr "use_global_device_ids" mlir)
    , ("StableHLO ICI all_to_all for MoE dispatch",
        hasSubstr "stablehlo.all_to_all" mlir && hasSubstr "split_count = 4" mlir)
    , ("StableHLO ICI collective_permute for 3D-torus ring",
        hasSubstr "stablehlo.collective_permute" mlir && hasSubstr "source_target_pairs" mlir)
    , ("StableHLO @tpu_custom_call Mosaic dispatch hook",
        hasSubstr "stablehlo.custom_call @tpu_custom_call" mlir)
    , ("StableHLO f32 -> bf16 output conversion",
        hasSubstr "stablehlo.convert" mlir && hasSubstr "-> tensor<2048x4096xbf16>" mlir)
    ]

-- 6. Mosaic Persistent Megakernel Contract Verification

testMosaicMegakernelEmission : Either String (List String)
testMosaicMegakernelEmission = do
  let semIS = MkSemId 4 "sem_ici_send" SemIciRemote
      semIR = MkSemId 5 "sem_ici_recv" SemIciRemote
      colls = [ CollRemoteRdma IciAxisX 0 1 semIS semIR ]
      spec  = MkTpuKernelSpec "ironwood_persistent_megakernel" 64 DoubleBuffered
                2048 2048 2048 256 256 256
                TpuF8E4M3FN TpuBF16 v7VmemPerCoreBytes
                [ ("vmem_phase0_attn", 256, 256, TpuF32)
                , ("vmem_phase1_moe",  256, 256, TpuF8E4M3FN)
                , ("vmem_phase2_ici",  256, 256, TpuF32)
                ]
                colls True 64 2 (TpuEpiRmsNorm "1.000000e-05")
  kern <- assertOk "build 64-layer persistent megakernel" (buildTpuKernel spec)
  let mlir     = emitMosaicMegakernel kern
      enqCount = countSubstr "tpu.enqueue_dma " mlir
      wCount   = countSubstr "tpu.wait_dma " mlir
      sigCount = countSubstr "tpu.semaphore_signal " mlir
      swCount  = countSubstr "tpu.semaphore_wait " mlir
  -- Verify zero VMEM aliasing across ALL buffers (including SparseCore Phase-3 sub-allocations)
  let scRefs : List VmemRef
      scRefs = concatMap (\op => case op of
                 ScMoETopKRoute _ _ _ _ i w _ _ _ => [i, w]
                 ScPullGather _ _ o _             => [o]
                 ScPushScatter u i _ _ _          => [u, i]
                 ScPagedKvIndirect _ p o _ _ _ _  => [p, o]) kern.sparseCoreOps
      allVmem = kern.vmemBuffers ++ scRefs
      spansDisj : VmemSpan -> VmemSpan -> Bool
      spansDisj a b = spanEnd a <= b.base || spanEnd b <= a.base
      phasesConflict : PhaseLifetime -> PhaseLifetime -> Bool
      phasesConflict Resident      _             = True
      phasesConflict _             Resident      = True
      phasesConflict (OnlyPhase a) (OnlyPhase b) = a == b
      noAlias : List VmemRef -> Bool
      noAlias []        = True
      noAlias (v :: vs) =
        spanEnd v.span <= kern.vmemPlan.plan.vmemCap
        && all (\w => not (phasesConflict v.phase w.phase) || spansDisj v.span w.span) vs
        && noAlias vs
  checkAllPreds
    [ ("Mosaic balanced MLIR delimiters", checkBalancedMlir mlir)
    , ("Mosaic zero VMEM aliasing & static cap bound across all resident + phase + SparseCore buffers", noAlias allVmem)
    , ("Mosaic TPU7x Ironwood+ arch header (2 TC, 4 SC, 64 MiB VMEM, 256x256 MXU, 8x128 VREG)",
        hasSubstr "tpu.arch = \"tpu7x\"" mlir
        && hasSubstr "tpu.tensor_cores = 2" mlir
        && hasSubstr "tpu.sparse_cores = 4" mlir
        && hasSubstr "tpu.vmem_per_core_bytes = 67108864" mlir
        && hasSubstr "tpu.mxu_shape = [256, 256]" mlir
        && hasSubstr "tpu.vreg_shape = [8, 128]" mlir)
    , ("Mosaic persistent 64-layer megakernel scf.for %layer loop",
        hasSubstr "tpu.persistent_megakernel = true" mlir
        && hasSubstr "tpu.num_layers = 64" mlir
        && hasSubstr "scf.for %layer = %c0 to %c_layers step %c1" mlir)
    , ("Mosaic double-buffered HBM<->VMEM DMA (balanced enqueue_dma == wait_dma >= 5)",
        enqCount >= 5 && enqCount == wCount
        && hasSubstr "tpu.memref_slice" mlir
        && hasSubstr "%vmem_a_s0" mlir && hasSubstr "%vmem_a_s1" mlir)
    , ("Mosaic (8, 128) VREG-aligned vector.load & vector.store",
        hasSubstr "vector<8x128xf8E4M3FN>" mlir && hasSubstr "vector<8x128xf32>" mlir
        && hasSubstr "vector.load" mlir && hasSubstr "vector.store" mlir)
    , ("Mosaic widened 256x256 MXU 2x2 128x128 FP8 vector.contract -> f32",
        hasSubstr "vector.contract" mlir
        && hasSubstr "vector<128x128xf8E4M3FN>, vector<128x128xf8E4M3FN> into vector<128x128xf32>" mlir
        && countSubstr "vector.contract" mlir == 16) -- 8 sub-tile contracts in loop + 8 in epilogue
    , ("Mosaic VMEM phase overlay (disjoint phases share overlayBase=524288B)",
        hasSubstr "tpu.vmem_phase = \"resident\"" mlir
        && hasSubstr "tpu.vmem_phase = \"phase_0\"" mlir
        && hasSubstr "tpu.vmem_phase = \"phase_1\"" mlir
        && hasSubstr "tpu.vmem_phase = \"phase_2\"" mlir
        && countSubstr "tpu.vmem_offset = 524288" mlir >= 3)
    , ("Mosaic cross-chip 3D-torus ICI enqueue_remote_dma + hardware semaphores",
        hasSubstr "tpu.enqueue_remote_dma" mlir
        && hasSubstr "ici_axis = \"x\"" mlir
        && hasSubstr "device_id(" mlir
        && sigCount >= 5 && swCount >= sigCount)
    , ("Mosaic auxiliary SparseCore asymmetric Push (wait_write) + Pull (pull_visible) MoE gather",
        hasSubstr "tpu.sparsecore_push_async" mlir
        && hasSubstr "sc_barrier = \"wait_write\"" mlir
        && hasSubstr "tpu.sparsecore_moe_topk" mlir
        && hasSubstr "tpu.sparsecore_pull_gather_async" mlir
        && hasSubstr "sc_barrier = \"pull_visible\"" mlir)
    ]

-- 7. Verified kernels keep their shape, bindings and arithmetic on both TPU paths.

verifyTpu : FnGraph -> Either String VerifiedKernel
verifyTpu = verifyKernel (targetHardware TgtTpuV7)

-- The scheduler's reference product borrows all three buffers. A device
-- call owns the result and states its arithmetic permissions on the fold.
checkedProduct : Nat -> Bits16 -> Either String VerifiedKernel
checkedProduct inner permissions =
  let fg = mkGemmGraph "uop_product" TF32 1024 2048 inner
      buf = TLArray 1 TF32
  in verifyTpu ({ params := [(buf, Borrow), (buf, Borrow), (buf, Unique)]
                   , nodes $= map bind } fg)
  where
    bind : UOpNode -> UOpNode
    bind n = case n.instr of
      InstParam 2 _ => { instr := InstParam 2 Unique } n
      InstReduce (MkScalarStep AcAdd _ _) _ => { flags := permissions } n
      _ => n

-- Emit the same row fold with different seeds and padding permissions.
rowMaximum : (t : Ty) -> {auto 0 ok : ReduceTyping AcMax t} ->
             Bits16 -> BuildM (Operand t) -> FnGraph
rowMaximum t flags initial =
  let buf = TLArray 1 t
      idx = TInt W64 Signed
  in buildFnGraph "uop_row_max" [(buf, Borrow), (buf, Unique)] TUnit $ do
    input <- emitParam 0 Borrow buf 0
    output <- emitParam 1 Unique buf 0
    rows <- emitI64 512 0
    cols <- extent 4096 0
    seed <- initial
    i <- emitParam 0 Borrow idx 1
    j <- reductionIndex 2
    offset <- emitAlu AluMul idx 2 [i, cols.ref]
    address <- emitAlu AluAdd idx 2 [offset, j.counter]
    value <- loadValue t 2 input address
    (result, body) <- emitReduce flags AcMax 1 cols seed 2 j [value.ref] value
    store <- emitStore 1 output i result.ref
    endRow <- emitUnitRet 1
    loop <- emitRange 0 AxisGlobal 0 rows 1
    done <- emitUnitRet 0
    pure [ MkRegionNode 0 Nothing RgnFnBody [input, output] [loop] done
         , MkRegionNode 1 (Just 0) RgnRangeBody [i] [result.ref, store] endRow
         , body ]

refuses : TpuRefusalRule -> Either TpuEmitErr a -> Bool
refuses rule (Left (ErrUnsupported r)) = r.why == rule
refuses _ _ = False

testUOpLowering : Either String (List String)
testUOpLowering = do
  let colls  = [ CollAllReduce IciSum IciAxisX [[0, 1, 2, 3]] 1
               , CollAllToAll 0 0 4 IciAxisY [[0, 1, 2, 3]] 2
               ]
  strict <- checkedProduct 512 0
  fma <- checkedProduct 512 nfFpContractFlag
  tree <- checkedProduct 512 nfReduceReassocFlag
  product <- checkedProduct 512 nfRelaxedMmaFlag
  mixed <- checkedProduct 384 nfRelaxedMmaFlag
  rows <- verifyTpu (rowMaximum i32T 0 (int32 (-7) 0))
  floats <- verifyTpu (rowMaximum TF32 nfReduceReassocFlag (floatValue TF32 f64PosZeroBits 0))
  dot <- assertOk "lower product" (lowerUOpWithBindingPlan product colls)
  fold <- assertOk "lower row maximum" (lowerUOpWithBindingPlan rows [])
  mos <- assertOk "lower product to Mosaic" (lowerUOpToMosaic product)
  small <- assertOk "lower mixed multiples to Mosaic" (lowerUOpToMosaic mixed)
  -- Byte arrays carry no FP8 encoding or activation. Both are explicit
  -- in the native kernel specification.
  fp8 <- assertOk "build FP8 ReLU" (buildTpuKernel (MkTpuKernelSpec "fp8_relu" 24 DoubleBuffered
           1024 2048 1024 256 256 256 TpuF8E4M3FN TpuF32 v7VmemPerCoreBytes [] colls True 64 2 TpuEpiRelu))
  let relu = emitTpuKernelStableHlo fp8
      aux = emitMosaicMegakernel fp8
      plain = emitMosaicMegakernel mos
      shloGemm = dot.stableHloText
      shloRed = fold.stableHloText
      rejectBoth : TpuRefusalRule -> VerifiedKernel -> Bool
      rejectBoth rule kernel = refuses rule (lowerUOpToStableHlo kernel [])
                            && refuses rule (lowerUOpToMosaic kernel)
  checkAllPreds
    [ ("Strict product refuses unordered TPU dots", rejectBoth RuleStrictFpOrder strict)
    , ("FMA alone preserves reduction order", rejectBoth RuleContractWithoutReassoc fma)
    , ("Reassociation alone preserves separate rounding", rejectBoth RuleReassocWithoutContract tree)
    , ("Explicit FP8 product emits ReLU in StableHLO and Mosaic",
        checkBalancedMlir relu && hasSubstr "xf8E4M3FN>" relu
        && hasSubstr "stablehlo.dot_general" relu && hasSubstr "stablehlo.maximum" relu
        && hasSubstr "arith.maximumf" aux)
    , ("Explicit 24-layer Mosaic kernel includes ICI and SparseCore",
        checkBalancedMlir aux && layerCount fp8.layers == 24
        && hasSubstr "tpu.enqueue_remote_dma" aux && hasSubstr "tpu.sparsecore_pull_gather_async" aux)
    , ("Verified F32 product emits dot_general and both collectives",
        checkBalancedMlir shloGemm
        && hasSubstr "stablehlo.dot_general" shloGemm
        && map logicalShape dot.bindingPlan.argBindings == [[1024,512], [512,2048]]
        && map logicalShape dot.bindingPlan.outBindings == [[1024,2048]]
        && dot.bindingPlan.arithContract == ArithFpContractReassoc
        && hasSubstr "-> tensor<1024x2048xf32>" shloGemm
        && hasSubstr "stablehlo.all_reduce" shloGemm
        && hasSubstr "stablehlo.all_to_all" shloGemm)
    , ("Floating maximum needs a legal padding value even with reassociation",
        refuses RuleUnsupportedEpilogue (lowerUOpToStableHlo floats []))
    , ("Integer row maximum applies the source seed separately from tree padding",
        checkBalancedMlir shloRed
        && map logicalShape fold.bindingPlan.argBindings == [[512,4096]]
        && map logicalShape fold.bindingPlan.outBindings == [[512]]
        && fold.bindingPlan.arithContract == ArithExactInt
        && hasSubstr "dense<-2147483648> : tensor<i32>" shloRed
        && hasSubstr "dense<-7> : tensor<512xi32>" shloRed
        && hasSubstr "dimensions = array<i64: 1>" shloRed
        && hasSubstr "stablehlo.reduce" shloRed
        && hasSubstr "stablehlo.maximum" shloRed)
    , ("Mosaic preserves the product axes and three-buffer interface",
        checkBalancedMlir plain && hasSubstr "vector.contract" plain
        && (mos.mDim, mos.nDim, mos.kDim) == (1024, 2048, 512)
        && length mos.hbmInputs == 2 && length mos.hbmOutputs == 1
        && null mos.sparseCoreOps && null mos.iciCollectives && mos.epilogue == TpuEpiNone
        && mxuModeIs256 mos.mxuMode && layerCount mos.layers == 1
        && peakVmemBytes mos.vmemPlan.plan <= v7VmemPerCoreBytes)
    , ("Mixed multiples fit a full MXU subtile on every axis",
        (small.tileM, small.tileN, small.tileK) == (128, 128, 128))
    ]

-- 8. Test Runner

printLines : List String -> IO ()
printLines []        = pure ()
printLines (x :: xs) = do
  putStrLn x
  printLines xs

runSuite : Either String (List String)
runSuite = do
  let () = linearProtocolSmoke
  vregPass <- testExhaustiveVregBijection
  mxuPass  <- testMxu2x2SubTileSpotCheck
  bndPass  <- testBoundarySearch
  shloPass <- testStableHloEmission
  mosPass  <- testMosaicMegakernelEmission
  uopPass  <- testUOpLowering
  Right (
    [ "  [PASS] Compile-time UOp.Proof.TpuV7 theorem bundle (--total, 0 escape hatches)"
    , "  [PASS] Linear QTT DMA ping-pong + ICI RDMA + asymmetric SparseCore Push/Pull protocol"
    , vregPass
    , mxuPass
    ] ++ bndPass ++ shloPass ++ mosPass ++ uopPass)

export
main : IO ()
main =
  case runSuite of
    Right ls => do
      putStrLn "=== Google TPU v7 (Ironwood+ TPU7x) Proofs & Pure-Idris StableHLO + Mosaic Suite ==="
      printLines ls
      putStrLn ("ALL TPU v7 CONTRACT TESTS PASSED (" ++ show (length ls) ++ " checks).")
    Left err => do
      putStrLn ("TPU v7 TEST SUITE FAILED:\n" ++ err)
      exitFailure
