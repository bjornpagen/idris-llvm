-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Comprehensive verification suite, machine-checked proof witness exports,
||| small-scope property search, 4-target x 6-workload roofline beam-search matrix,
||| and bit-exact `UOp.Eval` pre-vs-post scheduling differential parity tests.
|||
||| Compiles and passes under BOTH Chez (`idris2 --total`) and native
||| `idris-llvm-front --total` + `idris-llvm --checked` (zero leaks).
module UOp.Schedule.Test

import Data.Bits
import Data.List
import Data.Nat
import System
import UOp.Arena
import UOp.Bits
import UOp.Eval
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Pass.Rangeify
import UOp.Pass.TailLoop
import UOp.Schedule.Spec
import UOp.Schedule.Legality
import UOp.Schedule.CostModel
import UOp.Schedule.Apply
import UOp.Schedule.Search

%default total

-- 1. Compile-Time Proof Witnesses (Directly Licensing Scheduling, Tiling, Swizzle & Fusion)

||| Single-source consistency witness: every `HwProfile` matches `UOp.TargetProofs` exactly.
public export
0 hwProfilesConsistent :
  ( (hwProfileFor HwMetalM6).maxSharedBytes = UOp.TargetProofs.targetMetalM6.sharedMemBytes
  , (hwProfileFor HwPtxSm86).maxSharedBytes = UOp.TargetProofs.targetPtxSm86.sharedMemBytes
  , (hwProfileFor HwPtxSm86).supportsCpAsync = True
  , (hwProfileFor HwMetalM6).supportsCpAsync = False
  , (hwProfileFor HwAmdZen3).supportsTensorCore = False
  , (hwProfileFor HwAppleM6).mmaM = 16
  )
hwProfilesConsistent = (Refl, Refl, Refl, Refl, Refl, Refl)

||| Re-exported erased theorems directly checked under `--total`:
||| - `validScheduleFitsShared`   (zero SRAM overflow)
||| - `validScheduleFitsThreads`  (zero threadgroup overflow)
||| - `validScheduleFitsRegs`     (zero silent register spilling)
||| - `padStrideBankFree`         (zero 32-way bank conflicts for stride `32*k + 1`)
||| - `xorSwizzleBankFree`        (zero 32-way bank conflicts for 5-bit XOR swizzle)
||| - `onlineRescaleSound`        (exact 1-pass vs 2-pass online softmax rescaling)
public export
0 scheduleProofBundle :
  ( ({0 hw : HwProfile} -> {0 sh : KernelShape} -> (vs : ValidSchedule hw sh) -> LTE vs.state.sharedBytes hw.maxSharedBytes)
  , ({0 hw : HwProfile} -> {0 sh : KernelShape} -> (vs : ValidSchedule hw sh) -> LTE vs.state.threadsPerGroup hw.maxThreadsPerGroup)
  , ({0 hw : HwProfile} -> {0 sh : KernelShape} -> (vs : ValidSchedule hw sh) -> LTE vs.state.regsPerThread hw.maxRegsPerThread)
  , ((k, r1, r2 : Nat) -> LTE (S r1) 32 -> LTE (S r2) 32 -> paddedBank32 k r1 = paddedBank32 k r2 -> r1 = r2)
  , ((row, c1, c2 : BankIdx32) -> xorBank row c1 = xorBank row c2 -> c1 = c2)
  , ((xs : List Nat) -> onlineRun (0, 0, 0) xs = (length xs, maxList 0 xs, sumGaps (maxList 0 xs) xs))
  )
scheduleProofBundle =
  ( validScheduleFitsShared
  , validScheduleFitsThreads
  , validScheduleFitsRegs
  , padStrideBankFree
  , xorSwizzleBankFree
  , onlineRescaleSound
  )

-- 2. Contract Assertion Helpers

assertEq : (Eq a, Show a) => String -> a -> a -> Either String String
assertEq lbl expected actual =
  if expected == actual
    then Right ("PASS: " ++ lbl)
    else Left ("FAIL: " ++ lbl ++ "\n  expected: " ++ show expected ++ "\n  actual:   " ++ show actual)

assertTrue : String -> Bool -> Either String String
assertTrue lbl True  = Right ("PASS: " ++ lbl)
assertTrue lbl False = Left ("FAIL: " ++ lbl)

assertOk : Show e => String -> Either e a -> Either String a
assertOk _   (Right x)  = Right x
assertOk lbl (Left err) = Left ("FAIL: " ++ lbl ++ " -> " ++ show err)

assertErr : (Eq e, Show e) => String -> e -> Either e a -> Either String String
assertErr lbl expected (Left actual) = assertEq lbl expected actual
assertErr lbl _        (Right _)     = Left ("FAIL: " ++ lbl ++ " unexpectedly accepted")

assertAnyErr : String -> Either e a -> Either String String
assertAnyErr lbl (Left _)  = Right ("PASS: " ++ lbl)
assertAnyErr lbl (Right _) = Left ("FAIL: " ++ lbl ++ " unexpectedly accepted")

showStepList : List SchedStep -> String
showStepList []        = "[]"
showStepList (s :: ss) = "[" ++ go s ss ++ "]"
  where
    go : SchedStep -> List SchedStep -> String
    go x []        = show x
    go x (y :: ys) = show x ++ ", " ++ go y ys

countOp : Op -> FnGraph -> Nat
countOp o fg = length (filter (\n => n.op == o) fg.nodes)

hasFlagOnAny : Bits16 -> FnGraph -> Bool
hasFlagOnAny bit fg = any (\n => hasFlag n.flags bit) fg.nodes

-- 3. Negative Legality Rejection Suite (Every Hardware Constraint Fires Cleanly)

runNegativeLegalityTests : Either String (List String)
runNegativeLegalityTests = do
  let metal = hwProfileFor HwMetalM6
      ptx   = hwProfileFor HwPtxSm86
      m6    = hwProfileFor HwAppleM6
      zen3  = hwProfileFor HwAmdZen3
  -- Shared SRAM overflow on Metal (32 KiB limit): 128x64 FP16 A + 64x128 FP16 B with pad=1 => 33,152 B > 32,768 B
  t1 <- assertErr "reject Metal 32 KiB shared SRAM overflow"
          (ErrSharedOverflow 33152 32768)
          (checkSchedule metal shapeGemm
            [TileAxis 0 128, TileAxis 1 128, SplitReduce 2 64, StageShared 0 1, StageShared 1 1])
  -- Same 128x128x64 tile double-buffered (66,304 B) fits inside PTX sm_86 100 KiB SRAM!
  vsPtxBig <- assertOk "PTX sm_86 100 KiB SRAM accepts 128x128x64 double-buffered (66,304 B)"
                (checkSchedule ptx shapeGemm
                  [TileAxis 0 128, TileAxis 1 128, SplitReduce 2 64, StageShared 0 1, StageShared 1 1, DoubleBuffer 2])
  t2 <- assertEq "PTX double-buffered sharedBytes == 66304 <= 102400" 66304 vsPtxBig.state.sharedBytes
  -- Threadgroup > 1024 rejected
  t3 <- assertErr "reject GPU threadgroup overflow (64*32=2048 > 1024)"
          (ErrThreadsOverflow 2048 1024)
          (checkSchedule ptx shapeGemm
            [TileAxis 0 64, TileAxis 1 32, BindAxis 0 AxisLocal, BindAxis 1 AxisLocal])
  -- Non-warp-multiple threadgroup rejected on 32-wide GPU
  t4 <- assertErr "reject warp-misaligned GPU threadgroup (30 mod 32 /= 0)"
          (ErrWarpMisaligned 30 32)
          (checkSchedule metal shapeGemm [TileAxis 0 30, BindAxis 0 AxisLocal])
  -- Register spilling rejected on Zen 3 (16 YMM max) and GPU (255 regs max)
  t5 <- assertAnyErr "reject Zen 3 register spilling (> 16 YMM)"
          (checkSchedule zen3 shapeGemm [UnrollAxis 0 8, UnrollAxis 1 4])
  t6 <- assertAnyErr "reject GPU register spilling (> 255 regs/thread)"
          (checkSchedule ptx shapeGemm [UpcastAxis 1 16, UnrollAxis 0 8, UnrollAxis 1 8])
  -- Shared memory rejected on CPU targets
  t7 <- assertErr "reject StageShared on CPU (Apple M6)"
          ErrSharedUnsupported
          (checkSchedule m6 shapeGemm [StageShared 0 1])
  -- DoubleBuffer rejected on Metal (no cp.async) and without StageShared
  t8 <- assertErr "reject DoubleBuffer on Metal M6 (no cp.async)"
          ErrCpAsyncUnsupported
          (checkSchedule metal shapeGemm [TileAxis 0 32, SplitReduce 2 32, StageShared 0 1, DoubleBuffer 2])
  t9 <- assertErr "reject DoubleBuffer without StageShared on PTX"
          ErrDoubleBufferNeedsShared
          (checkSchedule ptx shapeGemm [DoubleBuffer 2])
  -- Tensor Core rejections: unsupported on Zen 3, wrong shape on Metal vs PTX, incompatible GEMV-b1
  t10 <- assertErr "reject UseTensorCore on AMD Zen 3"
           ErrTensorCoreUnsupported
           (checkSchedule zen3 shapeGemm [UseTensorCore 16 8 16])
  t11 <- assertErr "reject PTX 16x8x16 MMA shape on Metal 8x8x8"
           (ErrMmaShapeMismatch 16 8 16 8 8 8)
           (checkSchedule metal shapeGemm [UseTensorCore 16 8 16])
  t12 <- assertErr "reject UseTensorCore on batch=1 GEMV (M=1)"
           ErrKernelNotMmaCompatible
           (checkSchedule ptx shapeGemvBatch1 [UseTensorCore 16 8 16])
  -- Reduction dependency & axis role rejections
  t13 <- assertErr "reject SplitReduce on spatial axis 0"
           (ErrNotReduceAxis 0)
           (checkSchedule ptx shapeGemm [SplitReduce 0 32])
  t14 <- assertErr "reject SwapAxes across spatial/reduction boundary (0, 2)"
           (ErrIllegalAxisSwap 0 2)
           (checkSchedule ptx shapeGemm [SwapAxes 0 2])
  t15 <- assertErr "reject BindAxis reduction -> AxisGlobal"
           (ErrBadBindAxis 2 AxisGlobal)
           (checkSchedule ptx shapeGemm [BindAxis 2 AxisGlobal])
  t16 <- assertErr "reject OnlineReduceFusion on GEMM (PairNone)"
           ErrOnlineReduceInvalid
           (checkSchedule ptx shapeGemm [OnlineReduceFusion])
  Right [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16]

-- 4. Small-Scope Property Search Over Schedule Parameter Grid
--    Verifies that EVERY accepted schedule obeys all hardware invariants AND lowers
--    to a `verifyFn PhPostArrays`-valid `FnGraph`.

runPropertySearch : Either String String
runPropertySearch = do
  let baseG = buildKernelGraph shapeGemm
  (checked, accepted, rejected) <- goHws allHwIds baseG 0 0 0
  if checked > 0 && accepted > 0 && rejected > 0
    then Right ("PASS: small-scope property search (" ++ show checked
                ++ " cases: " ++ show accepted ++ " legal+verified, "
                ++ show rejected ++ " rejected)")
    else Left "FAIL: property search did not exercise both legal and illegal regions"
  where
    checkOne : HwProfile -> FnGraph -> Nat -> Nat -> Nat -> Bool -> Bool ->
               Either String Bool
    checkOne hw baseG tm tk pad doDb doMma =
      let steps : List SchedStep =
            [TileAxis 0 tm, TileAxis 1 tm, SplitReduce 2 tk]
            ++ (if hw.maxSharedBytes > 0 then [StageShared 0 pad, StageShared 1 pad] else [])
            ++ (if doDb then [DoubleBuffer 2] else [])
            ++ (if doMma then [UseTensorCore hw.mmaM hw.mmaN hw.mmaK] else [])
      in case checkSchedule hw shapeGemm steps of
        Left _ => Right False
        Right vs =>
          if vs.state.sharedBytes <= hw.maxSharedBytes
             && vs.state.threadsPerGroup <= hw.maxThreadsPerGroup
             && vs.state.regsPerThread <= hw.maxRegsPerThread
             && (not hw.isGpu || natMod vs.state.threadsPerGroup hw.warpWidth == 0)
            then do
              _ <- assertOk ("prop verifyFn " ++ show hw) (applyAndVerify hw shapeGemm vs baseG)
              Right True
            else Left ("FAIL: ValidSchedule violated hardware limit on " ++ show hw)

    goCases : HwProfile -> FnGraph -> List (Nat, Nat, Nat, Bool, Bool) ->
              Nat -> Nat -> Nat -> Either String (Nat, Nat, Nat)
    goCases _ _ [] c a r = Right (c, a, r)
    goCases hw bg ((tm, tk, pad, db, mma) :: rest) c a r = do
      ok <- checkOne hw bg tm tk pad db mma
      if ok then goCases hw bg rest (S c) (S a) r
            else goCases hw bg rest (S c) a (S r)

    grid : List (Nat, Nat, Nat, Bool, Bool)
    grid =
      [ (32,  16, 1, False, False)
      , (64,  32, 1, False, True)
      , (64,  32, 0, True,  True)
      , (128, 64, 1, False, True)
      , (128, 64, 1, True,  True)
      , (256, 64, 1, True,  True)
      ]

    goHws : List HwId -> FnGraph -> Nat -> Nat -> Nat -> Either String (Nat, Nat, Nat)
    goHws [] _ c a r = Right (c, a, r)
    goHws (h :: hs) bg c a r = do
      (c1, a1, r1) <- goCases (hwProfileFor h) bg grid c a r
      goHws hs bg c1 a1 r1

-- 5. Full 4-Target x 6-Workload Roofline Beam-Search Matrix + Contract Checks

hasMmaStep : List SchedStep -> Bool
hasMmaStep = any (\s => case s of UseTensorCore _ _ _ => True; _ => False)

hasSharedStep : List SchedStep -> Bool
hasSharedStep = any (\s => case s of StageShared _ _ => True; _ => False)

hasDoubleBufStep : List SchedStep -> Bool
hasDoubleBufStep = any (\s => case s of DoubleBuffer _ => True; _ => False)

hasUpcastStep : List SchedStep -> Bool
hasUpcastStep = any (\s => case s of UpcastAxis _ _ => True; _ => False)

hasEpilogueStep : List SchedStep -> Bool
hasEpilogueStep = any (\s => case s of FuseEpilogue _ => True; _ => False)

hasOnlineStep : List SchedStep -> Bool
hasOnlineStep = any (\s => case s of OnlineReduceFusion => True; _ => False)

checkWorkloadContract : (hid : HwId) -> (k : KernelKind) ->
                        SearchResult (hwProfileFor hid) (shapeForKind k) ->
                        Either String ()
checkWorkloadContract hid k res = do
  let hw    = hwProfileFor hid
      steps = res.winner.steps
      wc    = res.winnerCost
      bc    = res.baselineCost
  -- Universal contracts across ALL 24 (target, workload) pairs
  _ <- assertOk ("verifyFn PhPostArrays (" ++ show hid ++ ", " ++ show k ++ ")") res.verified
  _ <- assertTrue ("winner <= baseline latency (" ++ show hid ++ ", " ++ show k ++ ")")
         (wc.estimatedNs <= bc.estimatedNs)
  _ <- if hw.isGpu
         then assertTrue ("GPU admissible (" ++ show hid ++ ", " ++ show k ++ ")")
                (isFnGpuAdmissible res.loweredGraph)
         else Right ""
  -- Workload & hardware-specific physics contracts
  case k of
    KGemvBatch1 => do
      _ <- assertTrue ("GEMV-b1 avoids TensorCore on " ++ show hid) (not (hasMmaStep steps))
      _ <- assertTrue ("GEMV-b1 is MemoryBound or LaunchBound on " ++ show hid)
             (wc.bottleneck == MemoryBound || wc.bottleneck == LaunchBound)
      Right ()
    KGemm =>
      case hid of
        HwPtxSm86 => do
          _ <- assertTrue ("PTX GEMM selects TensorCore + Shared + DoubleBuffer (got: "
                           ++ showStepList steps ++ " | " ++ show wc ++ ")")
                 (hasMmaStep steps && hasSharedStep steps && hasDoubleBufStep steps)
          _ <- assertTrue "PTX GEMM marks nfTensorMma & nfAsyncCopy on UOp graph"
                 (hasFlagOnAny nfTensorMma res.loweredGraph && hasFlagOnAny nfAsyncCopy res.loweredGraph)
          Right ()
        HwMetalM6 => do
          _ <- assertTrue "Metal GEMM selects TensorCore + Shared (no DoubleBuffer)"
                 (hasMmaStep steps && hasSharedStep steps && not (hasDoubleBufStep steps))
          _ <- assertTrue "Metal GEMM marks nfTensorMma & nfGpuKernel on UOp graph"
                 (hasFlagOnAny nfTensorMma res.loweredGraph && hasFlagOnAny nfGpuKernel res.loweredGraph)
          Right ()
        HwAppleM6 => do
          _ <- assertTrue "Apple M6 GEMM selects SME2 TensorCore (no GPU shared)"
                 (hasMmaStep steps && not (hasSharedStep steps))
          Right ()
        HwAmdZen3 => do
          _ <- assertTrue "AMD Zen 3 GEMM selects Upcast SIMD (no TensorCore, no Shared)"
                 (hasUpcastStep steps && not (hasMmaStep steps) && not (hasSharedStep steps))
          Right ()
    KGemmBiasRelu => do
      _ <- assertTrue ("GEMM+Bias+ReLU fuses epilogue on " ++ show hid) (hasEpilogueStep steps)
      _ <- assertTrue ("GEMM+Bias+ReLU strictly beats unfused baseline on " ++ show hid)
             (wc.estimatedNs < bc.estimatedNs)
      Right ()
    KOnlineSoftmax => do
      _ <- assertTrue ("Online-Softmax selects OnlineReduceFusion on " ++ show hid) (hasOnlineStep steps)
      _ <- assertTrue ("Online-Softmax cuts globalBytes on " ++ show hid) (wc.globalBytes < bc.globalBytes)
      Right ()
    KLayerNorm => do
      _ <- assertTrue ("LayerNorm selects OnlineReduceFusion on " ++ show hid) (hasOnlineStep steps)
      _ <- assertTrue ("LayerNorm cuts globalBytes on " ++ show hid) (wc.globalBytes < bc.globalBytes)
      Right ()
    KFlashAttentionTile => do
      _ <- assertTrue ("FlashAttention selects OnlineReduceFusion on " ++ show hid) (hasOnlineStep steps)
      _ <- assertTrue ("FlashAttention cuts globalBytes via SRAM tiling on " ++ show hid) (wc.globalBytes < bc.globalBytes)
      Right ()

formatSearchLine : (hid : HwId) -> (k : KernelKind) ->
                   SearchResult (hwProfileFor hid) (shapeForKind k) -> String
formatSearchLine hid k res =
  let wc = res.winnerCost
      bc = res.baselineCost
      speedupX10 = natDiv (bc.estimatedNs * 10) (max 1 wc.estimatedNs)
      spStr = show (natDiv speedupX10 10) ++ "." ++ show (natMod speedupX10 10) ++ "x"
  in "  [" ++ show hid ++ "] " ++ show k
     ++ "\n    winner: " ++ showStepList res.winner.steps
     ++ "\n    roofline: " ++ show wc
     ++ " (speedup=" ++ spStr ++ ", explored=" ++ show res.candidatesExplored
     ++ ", legal=" ++ show res.legalCandidates ++ ", rejected=" ++ show res.rejectedCandidates ++ ")"

runBeamMatrix : Either String (List String)
runBeamMatrix = goHws allHwIds
  where
    goKinds : HwId -> List KernelKind -> Either String (List String)
    goKinds _ [] = Right []
    goKinds hid (k :: ks) = do
      res <- assertOk ("autotune " ++ show hid ++ "/" ++ show k) (autotune hid k)
      checkWorkloadContract hid k res
      rest <- goKinds hid ks
      Right (formatSearchLine hid k res :: rest)

    goHws : List HwId -> Either String (List String)
    goHws [] = Right []
    goHws (h :: hs) = do
      ls <- goKinds h allKernelKinds
      rest <- goHws hs
      Right (ls ++ rest)

-- 6. Differential `UOp.Eval.runFn` Numerical Parity (Pre vs Post Scheduling!)
--    Executes concrete small matrices/vectors on the checked 45-op UOp evaluator
--    BEFORE and AFTER `applySchedule` across ALL 6 ML workloads + odd remainder tiles!

i64Val : Integer -> Val
i64Val x = VBits W64 Signed (maskBits W64 x)

mkI64Array : List Integer -> Heap -> (Addr, Heap)
mkI64Array xs h = allocArray (map i64Val xs) h

readI64Array : Addr -> Heap -> Either String (List Integer)
readI64Array a h =
  case lookup a h.arrays of
    Just (ArrLive _ slots) => mapSlots slots
    _ => Left ("missing array @" ++ show a)
  where
    mapSlots : List ArraySlot -> Either String (List Integer)
    mapSlots [] = Right []
    mapSlots (SlotVal (VBits W64 Signed x) :: ss) = map (interpBits W64 Signed x ::) (mapSlots ss)
    mapSlots _ = Left "unexpected array slot"

evalKernelOut : String -> FnGraph -> List Val -> Addr -> Heap -> Either String (List Integer)
evalKernelOut lbl fg args outAddr h0 =
  case runFn 50000 [fg] fg args h0 of
    OutReturned _ h1 => readI64Array outAddr h1
    OutFault f _     => Left ("FAIL eval fault in " ++ lbl ++ ": " ++ show f)
    OutCrashed c _ _ => Left ("FAIL eval crash in " ++ lbl ++ ": " ++ show c)
    OutExited c _    => Left ("FAIL eval exit in " ++ lbl ++ ": " ++ show c)

evalShapeOf : KernelKind -> (Nat, Nat, Nat) -> KernelShape
evalShapeOf KGemm (m, n, k) = MkKernelShape
  KGemm (TInt W64 Signed)
  [MkAxisSpec m AxisSpatial False, MkAxisSpec n AxisSpatial True, MkAxisSpec k AxisReduction True]
  [MkOperandSpec 0 2 8 False, MkOperandSpec 2 1 8 True]
  [] PairNone 2 False True False
evalShapeOf KGemvBatch1 (m, n, k) = MkKernelShape
  KGemvBatch1 (TInt W64 Signed)
  [MkAxisSpec m AxisSpatial False, MkAxisSpec n AxisSpatial True, MkAxisSpec k AxisReduction True]
  [MkOperandSpec 0 2 8 False, MkOperandSpec 2 1 8 True]
  [] PairNone 2 False False False
evalShapeOf KGemmBiasRelu (m, n, k) = MkKernelShape
  KGemmBiasRelu (TInt W64 Signed)
  [MkAxisSpec m AxisSpatial False, MkAxisSpec n AxisSpatial True, MkAxisSpec k AxisReduction True]
  [MkOperandSpec 0 2 8 False, MkOperandSpec 2 1 8 True]
  [EpiBiasRelu] PairNone 2 False True False
evalShapeOf KOnlineSoftmax (r, c, _) = MkKernelShape
  KOnlineSoftmax (TInt W64 Signed)
  [MkAxisSpec r AxisSpatial False, MkAxisSpec c AxisReduction True]
  [MkOperandSpec 0 1 8 False]
  [] PairMaxSumExp 5 True False False
evalShapeOf KLayerNorm (r, c, _) = MkKernelShape
  KLayerNorm (TInt W64 Signed)
  [MkAxisSpec r AxisSpatial False, MkAxisSpec c AxisReduction True]
  [MkOperandSpec 0 1 8 False]
  [] PairMeanM2 6 True False False
evalShapeOf KFlashAttentionTile (m, n, k) = MkKernelShape
  KFlashAttentionTile (TInt W64 Signed)
  [MkAxisSpec m AxisSpatial False, MkAxisSpec n AxisSpatial True, MkAxisSpec k AxisReduction True]
  [MkOperandSpec 0 1 8 False, MkOperandSpec 2 1 8 True, MkOperandSpec 2 1 8 True]
  [EpiScaleMask] PairMaxSumExp 4 False True True

runDifferentialEvalParity : Either String (List String)
runDifferentialEvalParity = do
  let ptx   = hwProfileFor HwPtxSm86
      metal = hwProfileFor HwMetalM6
      zen3  = hwProfileFor HwAmdZen3

  -- 1. GEMM 4x4x4: SwapAxes + TileAxis + SplitReduce + StageShared(pad=1) + DoubleBuffer(2)
  let gemmBase  = buildEvalKernelGraph KGemm
      gemmShape = evalShapeOf KGemm (4, 4, 4)
      gemmSteps = [SwapAxes 0 1, TileAxis 0 2, TileAxis 1 2, SplitReduce 2 2,
                   StageShared 0 1, StageShared 1 1, DoubleBuffer 2]
  vsGemm <- assertOk "check eval GEMM schedule" (checkSchedule ptx gemmShape gemmSteps)
  let gemmSched = applySchedule ptx gemmShape vsGemm gemmBase
  _ <- assertOk "verify eval GEMM pre"  (verifyFn PhPostArrays emptyTypeEnv [] gemmBase)
  _ <- assertOk "verify eval GEMM post" (verifyFn PhPostArrays emptyTypeEnv [] gemmSched)
  let (a1, h0) = mkI64Array [1, 2, 3, 4,  5, 6, 7, 8,  2, 0, 1, 3,  4, 1, 0, 2] emptyHeap
      (b1, h1) = mkI64Array [2, 1, 0, 3,  1, 4, 2, 0,  3, 0, 1, 2,  0, 2, 3, 1] h0
      (c1, h2) = mkI64Array (replicate 16 0) h1
      args1    = [VArray a1, VArray b1, VArray c1]
  outGemmPre  <- evalKernelOut "GEMM pre"  gemmBase  args1 c1 h2
  outGemmPost <- evalKernelOut "GEMM post" gemmSched args1 c1 h2
  t1 <- assertEq "diff Eval parity: GEMM 4x4x4 (Swap+Tile+SplitK+Shared+DoubleBuf)" outGemmPre outGemmPost
  t1s <- assertTrue "GEMM post emits OpAlloc AllocLocal + OpBarrier + nfAsyncCopy"
           (countOp OpAlloc gemmSched >= 2 && countOp OpBarrier gemmSched >= 4 && hasFlagOnAny nfAsyncCopy gemmSched)

  -- 2. GEMV-batch1 1x8x8: UpcastAxis + SplitReduce + BindAxis(AxisWarp)
  let gemvBase  = buildEvalKernelGraph KGemvBatch1
      gemvShape = evalShapeOf KGemvBatch1 (1, 8, 8)
      gemvSteps = [UpcastAxis 1 4, SplitReduce 2 4, BindAxis 2 AxisWarp]
  vsGemv <- assertOk "check eval GEMV-b1 schedule" (checkSchedule metal gemvShape gemvSteps)
  let gemvSched = applySchedule metal gemvShape vsGemv gemvBase
  _ <- assertOk "verify eval GEMV-b1 post" (verifyFn PhPostArrays emptyTypeEnv [] gemvSched)
  let (vx, hv0) = mkI64Array [1, -2, 3, 4, -1, 2, 5, -3] emptyHeap
      (vw, hv1) = mkI64Array (concat (replicate 8 [1, 2, -1, 3, 0, 2, -2, 4])) hv0
      (vy, hv2) = mkI64Array (replicate 8 0) hv1
      argsV     = [VArray vx, VArray vw, VArray vy]
  outGemvPre  <- evalKernelOut "GEMV-b1 pre"  gemvBase  argsV vy hv2
  outGemvPost <- evalKernelOut "GEMV-b1 post" gemvSched argsV vy hv2
  t2 <- assertEq "diff Eval parity: GEMV-batch1 1x8x8 (Upcast+SplitK+Warp)" outGemvPre outGemvPost

  -- 3. GEMM+Bias+ReLU 4x4x4: FuseEpilogue + TileAxis + SplitReduce + UnrollAxis (2 loops -> 1!)
  let epiBase  = buildEvalKernelGraph KGemmBiasRelu
      epiShape = evalShapeOf KGemmBiasRelu (4, 4, 4)
      epiSteps = [FuseEpilogue 0, TileAxis 0 2, SplitReduce 2 2, UnrollAxis 1 2]
  vsEpi <- assertOk "check eval GEMM+Bias+ReLU schedule" (checkSchedule zen3 epiShape epiSteps)
  let epiSched = applySchedule zen3 epiShape vsEpi epiBase
  _ <- assertOk "verify eval GEMM+Bias+ReLU pre"  (verifyFn PhPostArrays emptyTypeEnv [] epiBase)
  _ <- assertOk "verify eval GEMM+Bias+ReLU post" (verifyFn PhPostArrays emptyTypeEnv [] epiSched)
  let (ea, he0) = mkI64Array [1, -3, 2, 0,  -2, 4, -1, 3,  0, 2, -5, 1,  3, 1, 2, -4] emptyHeap
      (eb, he1) = mkI64Array [2, -1, 1, 0,   1, 3, -2, 2,  0, 1,  4, -1, 2, 0, -1, 3] he0
      (ec, he2) = mkI64Array (replicate 16 0) he1
      (ebi,he3) = mkI64Array [-5, 3, -10, 7] he2
      argsE     = [VArray ea, VArray eb, VArray ec, VArray ebi]
  outEpiPre  <- evalKernelOut "GEMM+Bias+ReLU pre"  epiBase  argsE ec he3
  outEpiPost <- evalKernelOut "GEMM+Bias+ReLU post" epiSched argsE ec he3
  t3 <- assertEq "diff Eval parity: GEMM+Bias+ReLU 4x4x4 (FuseEpilogue+Tile+SplitK+Unroll)" outEpiPre outEpiPost
  let rootStmtsPre  = case lookupRegion epiBase.root epiBase.regions of Just r => length r.stmts; Nothing => 0
      rootStmtsPost = case lookupRegion epiSched.root epiSched.regions of Just r => length r.stmts; Nothing => 0
  t3s <- assertEq "FuseEpilogue collapses 2 top-level loop nests -> 1" (2, 1) (rootStmtsPre, rootStmtsPost)

  -- 4. Online-Softmax 2x8: OnlineReduceFusion (2 OpReduce passes -> 1 OpLoop with 50% fewer loads!)
  let smBase  = buildEvalKernelGraph KOnlineSoftmax
      smShape = evalShapeOf KOnlineSoftmax (2, 8, 1)
      smSteps = [OnlineReduceFusion, BindAxis 0 AxisGlobal]
  vsSm <- assertOk "check eval Online-Softmax schedule" (checkSchedule metal smShape smSteps)
  let smSched = applySchedule metal smShape vsSm smBase
  _ <- assertOk "verify eval Online-Softmax pre"  (verifyFn PhPostArrays emptyTypeEnv [] smBase)
  _ <- assertOk "verify eval Online-Softmax post" (verifyFn PhPostArrays emptyTypeEnv [] smSched)
  let (sx, hs0) = mkI64Array [3, 1, 7, 2, 9, 4, 5, 6,   10, 2, 15, 15, 0, 8, 3, 12] emptyHeap
      (so, hs1) = mkI64Array [0, 0] hs0
      argsS     = [VArray sx, VArray so]
  outSmPre  <- evalKernelOut "Online-Softmax pre"  smBase  argsS so hs1
  outSmPost <- evalKernelOut "Online-Softmax post" smSched argsS so hs1
  t4  <- assertEq "diff Eval parity: Online-Softmax 2x8 (2-pass -> 1-pass OnlineReduceFusion)" outSmPre outSmPost
  t4s <- assertEq "OnlineReduceFusion cuts OpReduce 2->0 & OpLoad 2->1 via 1 OpLoop"
           ([2, 2, 0], [0, 1, 1])
           ([countOp OpReduce smBase, countOp OpLoad smBase, countOp OpLoop smBase],
            [countOp OpReduce smSched, countOp OpLoad smSched, countOp OpLoop smSched])

  -- 5. FlashAttention-Tile 4x4x4: FuseEpilogue + TileAxis + SplitReduce + StageShared + DoubleBuffer
  let faBase  = buildEvalKernelGraph KFlashAttentionTile
      faShape = evalShapeOf KFlashAttentionTile (4, 4, 4)
      faSteps = [FuseEpilogue 0, TileAxis 0 2, TileAxis 1 2, SplitReduce 2 2, StageShared 0 1, DoubleBuffer 2]
  vsFa <- assertOk "check eval FlashAttention schedule" (checkSchedule ptx faShape faSteps)
  let faSched = applySchedule ptx faShape vsFa faBase
  _ <- assertOk "verify eval FlashAttention post" (verifyFn PhPostArrays emptyTypeEnv [] faSched)
  outFaPre  <- evalKernelOut "FlashAttention pre"  faBase  argsE ec he3
  outFaPost <- evalKernelOut "FlashAttention post" faSched argsE ec he3
  t5 <- assertEq "diff Eval parity: FlashAttention-Tile 4x4x4 (Fuse+Tile+SplitK+Shared+DoubleBuf)" outFaPre outFaPost

  -- 6. Non-divisible odd extent 5x5x5 tiled by 2 (exercises OpSwitch remainder predicates!)
  let oddBase  = mkGemmGraph "eval_gemm_odd5" (TInt W64 Signed) 5 5 5
      oddShape = evalShapeOf KGemm (5, 5, 5)
      oddSteps = [TileAxis 0 2, TileAxis 1 2, SplitReduce 2 2]
  vsOdd <- assertOk "check odd 5x5x5 tile-2 schedule" (checkSchedule zen3 oddShape oddSteps)
  let oddSched = applySchedule zen3 oddShape vsOdd oddBase
  _ <- assertOk "verify odd 5x5x5 post" (verifyFn PhPostArrays emptyTypeEnv [] oddSched)
  let (oa, ho0) = mkI64Array [1,2,3,4,5, 2,1,0,3,2, 4,0,1,2,3, 1,3,2,1,0, 5,2,1,0,4] emptyHeap
      (ob, ho1) = mkI64Array [2,0,1,3,1, 1,2,3,0,2, 0,1,2,4,1, 3,1,0,2,3, 1,4,2,1,0] ho0
      (oc, ho2) = mkI64Array (replicate 25 0) ho1
      argsO     = [VArray oa, VArray ob, VArray oc]
  outOddPre  <- evalKernelOut "Odd 5x5x5 pre"  oddBase  argsO oc ho2
  outOddPost <- evalKernelOut "Odd 5x5x5 post" oddSched argsO oc ho2
  t6 <- assertEq "diff Eval parity: odd 5x5x5 tiled by 2 (OpSwitch boundary guards)" outOddPre outOddPost
  t6s <- assertTrue "odd 5x5x5 tiling emits OpSwitch remainder guards" (countOp OpSwitch oddSched >= 3)

  -- 7. Pull-array `OpArrayBuild` -> `applySchedule` lowering + differential Eval parity!
  let arrTy = TArray 1 (TInt W64 Signed)
      pullBase = MkFnGraph "eval_pull_array" [] (TInt W64 Signed) 0
        [ MkUOpNode 0  OpConst      0 (TInt W64 Signed) 0 []     (ArgConst (CBits W64 Signed 8))
        , MkUOpNode 1  OpArrayBuild 0 arrTy             0 [0]    (ArgArrayBuild 1 1)
        , MkUOpNode 2  OpConst      0 (TInt W64 Signed) 0 []     (ArgConst (CBits W64 Signed 5))
        , MkUOpNode 3  OpArrayIndex 0 (TInt W64 Signed) 0 [1, 2] ArgNone
        , MkUOpNode 4  OpReturn     0 TUnit             0 [3]    ArgNone
        , MkUOpNode 5  OpParam      0 (TInt W64 Signed) 1 []     (ArgParamSlot 0 Borrow)
        , MkUOpNode 6  OpConst      0 (TInt W64 Signed) 1 []     (ArgConst (CBits W64 Signed 3))
        , MkUOpNode 7  OpAlu        0 (TInt W64 Signed) 1 [5, 6] (ArgAlu AluMul)
        , MkUOpNode 8  OpConst      0 (TInt W64 Signed) 1 []     (ArgConst (CBits W64 Signed 7))
        , MkUOpNode 9  OpAlu        0 (TInt W64 Signed) 1 [7, 8] (ArgAlu AluAdd)
        , MkUOpNode 10 OpReturn     0 TUnit             1 [9]    ArgNone
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody    []  [1, 3] 4
        , MkRegionNode 1 (Just 0) RgnArrayBody [5] []     10 ]
      pullShape = MkKernelShape KOnlineSoftmax (TInt W64 Signed)
                    [MkAxisSpec 8 AxisSpatial True] [] [] PairNone 2 False False False
  vsPull <- assertOk "check pull-array schedule" (checkSchedule zen3 pullShape [UpcastAxis 0 4])
  let pullSched = applySchedule zen3 pullShape vsPull pullBase
  _ <- assertOk "verify pull-array post PhPostArrays" (verifyFn PhPostArrays emptyTypeEnv [] pullSched)
  let resPullPre  = runFn 1000 [pullBase]  pullBase  [] emptyHeap
      resPullPost = runFn 1000 [pullSched] pullSched [] emptyHeap
  t7 <- case (resPullPre, resPullPost) of
          (OutReturned v1 _, OutReturned v2 _) =>
            assertEq "diff Eval parity: OpArrayBuild -> tiled OpRange(AxisUpcast) == 22" (i64Val 22, v1) (v1, v2)
          _ => Left "FAIL: pull-array Eval did not return"

  Right [t1, t1s, t2, t3, t3s, t4, t4s, t5, t6, t6s, t7]

-- 7. Top-Level Runner & Main Entrypoint (Runs on BOTH Chez and Native idris-llvm --checked!)

public export
runScheduleTestSuite : Either String (List String)
runScheduleTestSuite = do
  negLines  <- runNegativeLegalityTests
  propLine  <- runPropertySearch
  beamLines <- runBeamMatrix
  evalLines <- runDifferentialEvalParity
  Right (  ["--- Negative Legality Tests (16 hardware/dependency checks) ---"]
        ++ negLines
        ++ ["", "--- Small-Scope Property Search ---", propLine]
        ++ ["", "--- 4-Target x 6-Workload Roofline Beam Search Matrix (24 pairs) ---"]
        ++ beamLines
        ++ ["", "--- Differential UOp.Eval Parity (Pre vs Post Scheduling) ---"]
        ++ evalLines)

public export
main : IO ()
main = do
  putStrLn "=== idris-llvm Proof-Carrying Tensor Scheduling Language & Roofline Search ==="
  case runScheduleTestSuite of
    Left err => do
      putStrLn err
      putStrLn "FAILED"
      exitWith (ExitFailure 1)
    Right ls => do
      traverse_ putStrLn ls
      putStrLn ""
      putStrLn "ALL SCHEDULE LEGALITY, PROOFS, ROOFLINE BEAM SEARCH (24/24) & DIFF EVAL PARITY TESTS PASSED."
