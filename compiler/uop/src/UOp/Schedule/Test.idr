-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Exercise legality and pricing on the same contractions the emitters consume.
module UOp.Schedule.Test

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

||| Pin resource and instruction capabilities used by the schedule checks.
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

0 resourceProofs : {0 hw : HwProfile} -> {0 d : ContractionDesc} -> (v : ValidContractionSchedule hw d) ->
  ( LTE v.sched.sharedBytes hw.maxSharedBytes
  , LTE (v.sched.threadsX * v.sched.threadsY) hw.maxThreadsPerGroup
  , LTE v.sched.regsPerThread hw.maxRegsPerThread )
resourceProofs v = (v.fitsShared, v.fitsThreads, v.fitsRegs)

public export
0 scheduleProofBundle :
  ( ((k, r1, r2 : Nat) -> LTE (S r1) 32 -> LTE (S r2) 32 -> paddedBank32 k r1 = paddedBank32 k r2 -> r1 = r2)
  , ((row, c1, c2 : BankIdx32) -> xorBank row c1 = xorBank row c2 -> c1 = c2)
  , ((xs : List Nat) -> onlineRun (0, 0, 0) xs = (length xs, maxList 0 xs, sumGaps (maxList 0 xs) xs))
  )
scheduleProofBundle = (padStrideBankFree, xorSwizzleBankFree, onlineRescaleSound)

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

-- The reduction is the source of every arithmetic permission.
productDesc : Bits16 -> FnGraph -> Either String ContractionDesc
productDesc flags base = do
  let graph = { nodes $= map setFlags } base
  _ <- assertOk "verify product" (verifyFn PhPostArrays emptyTypeEnv [] graph)
  vc <- assertOk "recognize product" (parseContractionGraph graph)
  Right vc.desc
  where
    setFlags : UOpNode -> UOpNode
    setFlags v = case v.instr of
      InstReduce (MkScalarStep AcAdd _ _) _ => { flags := flags } v
      _ => v

-- Keep the product, sum and output at F32 and widen both F16 loads.
widenedProduct : Either String FnGraph
widenedProduct = do
  let fg = mkGemmGraph "widened" TF32 128 128 64
  Just mul <- pure (find (\n => n.instr == InstAlu AluFMul) fg.nodes)
    | Nothing => Left "missing product"
  [x,y] <- pure mul.src
    | _ => Left "expected two product operands"
  let half = TLArray 1 TF16
      a = nextNodeIdT fg
      b = S a
      widen = \nid, arg => (mkPureNode nid 0 TF32 mul.home [arg] (InstCast CastNumWiden)).node
      adjust : UOpNode -> UOpNode
      adjust n = case n.instr of
        InstParam i _ => if n.home == fg.root && i < 2 then { ty := half } n else n
        InstLoad _ => { ty := TF16 } n
        InstAlu AluFMul => { src := [a,b] } n
        _ => n
  Right ({ params := [(half,Borrow), (half,Borrow), (TLArray 1 TF32,Borrow)],
           nodes := map adjust fg.nodes ++ [widen a x, widen b y] } fg)

-- Compare the selected cost with a legal exact schedule. Tile dimensions
-- and the use of matrix instructions are free choices within the contract.
checkWinner : ContractionDesc -> HwId -> Either String (ContractionSchedule, Bool)
checkWinner d hid = do
  let hw = hwProfileFor hid
      regs = if hid == HwPtxSm86 then 96 else 48
      baseline = if hw.isGpu
        then MkContractionSchedule 16 16 8 1 1 16 16 False False 0 1 False TileScalarExact False 0 regs 0 0
        else MkContractionSchedule 1 (cpuLanes hw d.accTy) 1 1 1 1 1 False False 0 1 False TileCpuRegBlock False 0 4 0 0
  exact <- assertOk ("exact " ++ show hid) (checkContractionSchedule hw d baseline)
  best <- assertOk ("select " ++ show hid) (selectVerifiedContractionSchedule hw d)
  let s = best.sched
      (ns, decodes, bytes) = estimateContractionCost hw d s
      (limit, _, _) = estimateContractionCost hw d exact.sched
      threads = s.threadsX * s.threadsY
      inputs = d.mHint * tyElemBytes (reprElemTy d.lhs.repr) + d.nHint * tyElemBytes (reprElemTy d.rhs.repr)
      compulsory = inputs * d.kElemsHint + d.mHint * d.nHint * tyElemBytes d.outTy
  _ <- assertTrue ("hardware and arithmetic limits on " ++ show hid)
         (s.sharedBytes <= hw.maxSharedBytes && s.regsPerThread <= hw.maxRegsPerThread
          && threads > 0 && threads <= hw.maxThreadsPerGroup
          && (not hw.isGpu || natMod threads hw.warpWidth == 0)
          && (not (isMmaTileKind s.tileKind) || (d.fpContract.allowFma && d.fpContract.allowReassoc))
          && not s.factorGroupScale)
  _ <- assertTrue ("dense traffic and cost on " ++ show hid)
         (ns <= limit && decodes == 0 && s.estDecodeOps == decodes && s.estBytesMoved == bytes
          && bytes >= compulsory)
  Right (s, ns < limit)

-- Two padded half-input tiles occupy 128*(64+1) + 64*(128+1) elements.
-- Staging another pair doubles the required bytes.
runLegalityTests : Either String (List String)
runLegalityTests = do
  graph <- widenedProduct
  d <- productDesc nfRelaxedMmaFlag graph
  fma <- productDesc nfFpContractFlag graph
  reassoc <- productDesc nfReduceReassocFlag graph
  let metal = hwProfileFor HwMetalM6
      ptx = hwProfileFor HwPtxSm86
      cpu = hwProfileFor HwAmdZen3
      tile = MkContractionSchedule 128 128 64 2 2 128 1 True True 1 1 False TileSimdgroupMma False 0 64 0 0
      ampere = { tileKind := TileAmpereMma, pipelineStages := 2 } tile
      scalar = MkContractionSchedule 16 16 8 1 1 16 16 False False 0 1 False TileScalarExact False 0 32 0 0
      over = MkContractionSchedule 4 8 1 1 1 1 1 False False 0 1 False TileCpuRegBlock False 0 17 0 0
  staged <- assertOk "padded double buffering" (checkContractionSchedule ptx d ampere)
  (best, faster) <- checkWinner d HwPtxSm86
  traverse id
    [ assertEq "both padded stages count" 66304 staged.sched.sharedBytes
    , assertTrue "widened half inputs select staged PTX MMA"
        (faster && d.accTy == TF32 && d.outTy == TF32 && best.tileKind == TileAmpereMma
          && best.stageLhsSmem && best.stageRhsSmem && best.pipelineStages > 1)
    , assertErr "shared memory limit" (ErrSharedOverflow 33152 metal.maxSharedBytes)
        (checkContractionSchedule metal d tile)
    , assertErr "threadgroup limit" (ErrThreadsOverflow 2048 ptx.maxThreadsPerGroup)
        (checkContractionSchedule ptx d ({ tileM := 128, threadsY := 128 } scalar))
    , assertErr "partial warp" (ErrWarpMisaligned 16 metal.warpWidth)
        (checkContractionSchedule metal d ({ tileM := 1, threadsY := 1 } scalar))
    , assertErr "register limit" (ErrRegsOverflow 256 ptx.maxRegsPerThread)
        (checkContractionSchedule ptx d ({ regsPerThread := 256 } ampere))
    , assertErr "Zen3 register limit" (ErrRegsOverflow 17 cpu.maxRegsPerThread)
        (checkContractionSchedule cpu d over)
    , assertErr "Ampere MMA unavailable on Metal" (ErrContractionGeometry TileAmpereMma 128 1)
        (checkContractionSchedule metal d ({ pipelineStages := 1 } ampere))
    , assertErr "MMA unavailable" ErrTensorCoreUnsupported (checkContractionSchedule cpu d tile)
    , assertErr "CPU shared storage" ErrSharedUnsupported
        (checkContractionSchedule cpu d ({ tileKind := TileCpuRegBlock } tile))
    , assertErr "asynchronous staging unsupported" ErrCpAsyncUnsupported
        (checkContractionSchedule metal d ({ pipelineStages := 2 } tile))
    , assertErr "pipeline needs shared storage" ErrDoubleBufferNeedsShared
        (checkContractionSchedule ptx d ({ pipelineStages := 2 } scalar))
    , assertErr "invalid stage count" (ErrBadPipelineStages 0)
        (checkContractionSchedule ptx d ({ pipelineStages := 0 } ampere))
    , assertErr "zero tile" (ErrBadTileFactor 0) (checkContractionSchedule ptx d ({ tileN := 0 } scalar))
    , assertErr "wrong warp geometry" (ErrContractionGeometry TileAmpereMma 128 1)
        (checkContractionSchedule ptx d ({ sgM := 1 } ampere))
    , assertErr "MMA also needs reassociation" ErrFpContractRequired (checkContractionSchedule ptx fma ampere)
    , assertErr "MMA also needs contraction" ErrFpContractRequired (checkContractionSchedule ptx reassoc ampere)
    , assertErr "scale movement needs separate permission" ErrFpContractRequired
        (checkContractionSchedule ptx d ({ factorGroupScale := True } ampere))
    ]

runPropertySearch : Either String String
runPropertySearch = do
  let dims = [(1,8,8), (5,5,5), (17,37,53), (128,128,64)]
      permissions = [(0,False,False), (nfFpContractFlag,True,False),
                     (nfReduceReassocFlag,False,True), (nfRelaxedMmaFlag,True,True)]
  for_ dims $ \(m,n,k) =>
   for_ [mkGemmGraph "product" TF16 m n k, mkGemmGraph "product" TF32 m n k] $ \graph =>
    for_ permissions $ \(bits,fma,reassoc) => do
     d <- productDesc bits graph
     _ <- assertTrue "independent arithmetic permissions"
           (d.fpContract == MkFpContract fma reassoc False False False)
     for_ allHwIds (checkWinner d)
  Right ("PASS: checked contraction schedules for " ++ show (length allHwIds) ++ " named cost profiles")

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
evalKernelOut lbl fg args outAddr h0 = do
  _ <- assertOk ("verify " ++ lbl) (verifyFn PhPostArrays emptyTypeEnv [] fg)
  case runFn 50000 [fg] fg args h0 of
    OutReturned _ h1 => readI64Array outAddr h1
    OutFault f _     => Left ("FAIL eval fault in " ++ lbl ++ ": " ++ show f)
    OutCrashed c _ _ => Left ("FAIL eval crash in " ++ lbl ++ ": " ++ show c)
    OutExited code _ => Left ("FAIL eval exit in " ++ lbl ++ ": " ++ show code)

-- Use known results for the remaining graph builders. A schedule selects
-- an execution plan and no longer rewrites the source graph.
checkApplication : Either String (List String)
checkApplication = do
  let (a, h0) = mkI64Array [1,2,3,4,5, 2,1,0,3,2, 4,0,1,2,3, 1,3,2,1,0, 5,2,1,0,4] emptyHeap
      (b, h1) = mkI64Array [2,0,1,3,1, 1,2,3,0,2, 0,1,2,4,1, 3,1,0,2,2, 1,4,2,1,0] h0
      (c, h2) = mkI64Array (replicate 25 0) h1
      odd = mkGemmGraph "odd" (TInt W64 Signed) 5 5 5
  values <- evalKernelOut "odd product" odd [VArray a,VArray b,VArray c] c h2
  let (u, h5) = mkI64Array [1,-2,3,4,-1,2,5,-3] emptyHeap
      (w, h6) = mkI64Array (concat (replicate 8 [1,2,-1,3,0,2,-2,4])) h5
      (z, h7) = mkI64Array (replicate 8 0) h6
  mv <- evalKernelOut "matrix-vector" (buildEvalKernelGraph KGemvBatch1) [VArray u,VArray w,VArray z] z h7
  let (p, h8) = mkI64Array [2,-1] emptyHeap
      (q, h9) = mkI64Array [1,2,3,4,5,6] h8
      (r, h10) = mkI64Array [0,0,0] h9
      (bias, h11) = mkI64Array [5,-3,1] h10
      epilogue = mkGemmBiasReluGraph "bias" (TInt W64 Signed) 1 3 2
  relu <- evalKernelOut "bias and ReLU" epilogue [VArray p,VArray q,VArray r,VArray bias] r h11
  let (x, h3) = mkI64Array [3,1,7,2,9,4,5,6,10,2,15,15,0,8,3,12] emptyHeap
      (y, h4) = mkI64Array [0,0] h3
  sums <- evalKernelOut "row reductions" (buildEvalKernelGraph KOnlineSoftmax) [VArray x,VArray y] y h4
  let ty = TInt W64 Signed
      pull = MkFnGraph "pull" [] ty 0
        [ MkUOpNode 0 0 ty 0 [] (InstConst (CBits W64 Signed 8))
        , MkUOpNode 1 0 (TArray 1 ty) 0 [0] (InstArrayBuild 1 1)
        , MkUOpNode 2 0 ty 0 [] (InstConst (CBits W64 Signed 5))
        , MkUOpNode 3 0 ty 0 [1,2] InstArrayIndex
        , MkUOpNode 4 0 TUnit 0 [3] InstReturn
        , MkUOpNode 5 0 ty 1 [] (InstParam 0 Borrow)
        , MkUOpNode 6 0 ty 1 [] (InstConst (CBits W64 Signed 3))
        , MkUOpNode 7 0 ty 1 [5,6] (InstAlu AluMul)
        , MkUOpNode 8 0 ty 1 [] (InstConst (CBits W64 Signed 7))
        , MkUOpNode 9 0 ty 1 [7,8] (InstAlu AluAdd)
        , MkUOpNode 10 0 TUnit 1 [9] InstReturn ]
        [ MkRegionNode 0 Nothing RgnFnBody [] [1,3] 4
        , MkRegionNode 1 (Just 0) RgnArrayBody [5] [] 10 ]
      (lowered, stats) = runArraysOnFn pull
  OutReturned original _ <- pure (runFn 1000 [pull] pull [] emptyHeap)
    | _ => Left "source pull array did not return"
  _ <- assertOk "verify array lowering" (verifyFn PhPostArrays emptyTypeEnv [] lowered)
  OutReturned v _ <- pure (runFn 1000 [lowered] lowered [] emptyHeap)
    | _ => Left "pull array did not return"
  traverse id
    [ assertEq "odd product" [21,31,23,28,16,16,13,9,14,10,17,15,12,23,9,8,9,14,13,11,16,21,21,23,10] values
    , assertEq "matrix-vector" [9,18,-9,27,0,18,-18,36] mv
    , assertEq "bias and ReLU" [3,0,1] relu
    , assertEq "row max gap sums" [35,55] sums
    , assertEq "source array element" (i64Val 22) original
    , assertEq "one array build lowered" 1 stats.arrayBuildsLowered
    , assertEq "array element 5 * 3 + 7" (i64Val 22) v ]

public export
runScheduleTestSuite : Either String (List String)
runScheduleTestSuite = do
  legality <- runLegalityTests
  matrix <- runPropertySearch
  applications <- checkApplication
  Right (legality ++ [matrix] ++ applications)

public export
main : IO ()
main = case runScheduleTestSuite of
  Left err => putStrLn err *> exitFailure
  Right ls => traverse_ putStrLn ls
