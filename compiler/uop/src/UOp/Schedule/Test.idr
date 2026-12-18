-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Exercise legality and pricing on the same contractions the emitters consume.
module UOp.Schedule.Test

import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import UOp.Arena
import UOp.Bits
import UOp.Eval
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Pass.ArraysFuse
import UOp.Schedule.Spec
import UOp.Schedule.Legality
import UOp.Schedule.CostModel
import UOp.Schedule.Apply
import UOp.Schedule.Search

%default total

||| Pin resource and instruction capabilities used by the schedule checks.
public export
0 hwProfilesConsistent :
  ( (hwProfileFor HwMetalM6).maxSharedBytes = (metalCaps MetalM6).sharedMemBytes
  , (hwProfileFor HwPtxSm86).maxSharedBytes = UOp.Schedule.Spec.sm86Limits.maxStaticSharedBytes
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
  ( ((k : Nat) -> (r1, r2 : Fin 32) -> paddedBank32 k r1 = paddedBank32 k r2 -> r1 = r2)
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

address : RegionId -> UOpId -> UOpId -> UOpId -> BuildM UOpId
address r i stride j = do
  base <- emitAlu AluMul (TInt W64 Signed) r [i, stride]
  emitAlu AluAdd (TInt W64 Signed) r [base, j]

-- The fold determines both the arithmetic permissions and the type of the
-- output. Only the input loads change width in a widening multiplication.
product : (t : Ty) -> {auto 0 ok : ReduceTyping AcAdd t} ->
          Ty -> FpContract -> BuildM (Operand t) ->
          (UOpId -> UOpId -> BuildM (Operand t)) ->
          Bool -> Nat -> Nat -> Nat -> FnGraph
product t input contract initial multiply withBias m n k =
  buildFnGraph "product" TUnit $ do
    a <- blockParam (TLArray 1 input) Borrow
    b <- blockParam (TLArray 1 input) Borrow
    c <- blockParam (TLArray 1 t) Unique
    bias <- if withBias then Just <$> blockParam (TLArray 1 t) Borrow else pure Nothing
    rows <- extent m 0
    cols <- extent n 0
    depth <- extent k 0
    zero <- initial
    i <- blockParam (TInt W64 Signed) Borrow
    j <- blockParam (TInt W64 Signed) Borrow
    l <- reductionIndex 3
    ax <- address 3 i.argId depth.ref l.counter
    bx <- address 3 l.counter cols.ref j.argId
    x <- emitLoad input 3 a.argId ax
    y <- emitLoad input 3 b.argId bx
    xy <- multiply x y
    (acc, body) <- emitReduce contract AcAdd 2 depth zero 3 l [x,y] xy
    out <- address 2 i.argId cols.ref j.argId
    (value, extra) <- case bias of
      Nothing => pure (acc.ref, [])
      Just v => do
        z <- emitLoad t 2 v.argId j.argId
        shifted <- emitAlu AluAdd t 2 [acc.ref, z]
        active <- emitAlu AluMax t 2 [shifted, zero.ref]
        pure (active, [z])
    store <- emitStore 2 c.argId out value
    colEnd <- emitUnitRet 2
    col <- emitRange AxisGlobal 1 cols.ref 2
    rowEnd <- emitUnitRet 1
    row <- emitRange AxisGlobal 0 rows.ref 1
    end <- emitUnitRet 0
    pure [MkRegionNode 0 Nothing RgnFnBody ([a,b,c] ++ maybe [] pure bias) [] [row] end,
          MkRegionNode 1 (Just 0) RgnRangeBody [i] [] [col] rowEnd,
          MkRegionNode 2 (Just 1) RgnRangeBody [j] [] (acc.ref :: extra ++ [store]) colEnd,
          body]

export
floatProduct : (t : Ty) -> {auto 0 flt : IsArithFloat t} ->
               FpContract -> Nat -> Nat -> Nat -> FnGraph
floatProduct t contract = product t t contract (floatValue t 0 0)
  (\x, y => aluValue AluFMul t 3 [x,y]) False

intProduct : Bool -> Nat -> Nat -> Nat -> FnGraph
intProduct = product (TInt W64 Signed) (TInt W64 Signed) fpContractStrict (extent 0 0)
  (\x, y => aluValue AluMul (TInt W64 Signed) 3 [x,y])

productDesc : FnGraph -> Either String ContractionDesc
productDesc graph = do
  _ <- assertOk "verify product" (verifyFn PhPostArrays emptyTypeEnv [] [] graph)
  (desc, bits) <- assertOk "recognize product" (parseSeededContraction graph)
  _ <- assertEq "positive zero accumulator" 0 bits
  Right desc

widenedProduct : FpContract -> Either String ContractionDesc
widenedProduct contract = productDesc
  (product TF32 TF16 contract (floatValue TF32 0 0) widen False 128 128 64)
  where
    widen : UOpId -> UOpId -> BuildM (Operand TF32)
    widen x y = do
      a <- emitCast CastNumWiden TF32 3 x
      b <- emitCast CastNumWiden TF32 3 y
      aluValue AluFMul TF32 3 [a,b]

-- Compare the selected cost with a legal exact schedule. Tile dimensions
-- and the use of matrix instructions are free choices within the contract.
checkWinner : ContractionDesc -> HwId -> Either String (ContractionSchedule, Bool)
checkWinner d hid = do
  let hw = hwProfileFor hid
      regs : Nat = if hid == HwPtxSm86 then 96 else 48
      baseline = if hw.isGpu
        then MkContractionSchedule 16 16 8 1 1 16 16 False False 0 1 False TileScalarExact 0 regs
        else MkContractionSchedule 1 (cpuLanes hw d.accTy) 1 1 1 1 1 False False 0 1 False TileCpuRegBlock 0 4
  exact <- assertOk ("exact " ++ show hid) (checkContractionSchedule hw d baseline)
  Just best <- pure (selectExecution hw d Just)
    | Nothing => Left ("no legal schedule on " ++ show hid)
  let s = best.sched
      ns = estimateContractionCost hw d s
      limit = estimateContractionCost hw d exact.sched
      threads = s.threadsX * s.threadsY
  _ <- assertTrue ("hardware and arithmetic limits on " ++ show hid)
         (s.sharedBytes <= hw.maxSharedBytes && s.regsPerThread <= hw.maxRegsPerThread
          && threads > 0 && threads <= hw.maxThreadsPerGroup
          && (not hw.isGpu || natMod threads hw.warpWidth == 0)
          && (not (isMmaTileKind s.tileKind) || (d.fpContract.allowFma && d.fpContract.allowReassoc))
          && s.sharedBytes == contractionSharedBytes hw d s)
  _ <- assertTrue ("cost and admission on " ++ show hid)
         (ns > 0 && ns <= limit && isNothing (selectExecution hw d (\_ => the (Maybe ()) Nothing)))
  Right (s, ns < limit)

-- Two padded half-input tiles occupy 128*(64+1) + 64*(128+1) elements.
-- Double buffering exceeds the static PTX limit. Halving K admits it.
runLegalityTests : Either String (List String)
runLegalityTests = do
  d <- widenedProduct (MkFpContract True True False False False)
  fma <- widenedProduct (MkFpContract True False False False False)
  reassoc <- widenedProduct (MkFpContract False True False False False)
  let metal = hwProfileFor HwMetalM6
      ptx = hwProfileFor HwPtxSm86
      cpu = hwProfileFor HwAmdZen3
      tile = MkContractionSchedule 128 128 64 2 2 128 1 True True 1 1 False TileSimdgroupMma 0 64
      ampere = { tileKind := TileAmpereMma, tileK := 32, pipelineStages := 2 } tile
      scalar = MkContractionSchedule 16 16 8 1 1 16 16 False False 0 1 False TileScalarExact 0 32
      over = MkContractionSchedule 4 8 1 1 1 1 1 False False 0 1 False TileCpuRegBlock 0 17
  staged <- assertOk "padded double buffering" (checkContractionSchedule ptx d ampere)
  (best, faster) <- checkWinner d HwPtxSm86
  traverse id
    [ assertEq "both padded stages count" 33408 staged.sched.sharedBytes
    , assertErr "static PTX storage limit" (ErrSharedOverflow 66304 ptx.maxSharedBytes)
        (checkContractionSchedule ptx d ({ tileK := 64 } ampere))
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
    , assertErr "strict product forbids MMA" ErrFpContractRequired
        (checkContractionSchedule ptx ({ fpContract := fpContractStrict } d) ampere)
    ]

runPropertySearch : Either String String
runPropertySearch = do
  let dims : List (Nat, Nat, Nat) = [(1,8,8), (5,5,5), (17,37,53), (128,128,64)]
      permissions = [MkFpContract f r False False False | f <- [False,True], r <- [False,True]]
  for_ dims $ \(m,n,k) =>
   for_ permissions $ \contract =>
    for_ [floatProduct TF16 contract m n k, floatProduct TF32 contract m n k] $ \graph => do
     d <- productDesc graph
     _ <- assertTrue "independent arithmetic permissions"
           (d.fpContract == contract && (d.mHint, d.nHint, d.kElemsHint) == (m,n,k))
     for_ allHwIds (checkWinner d)
  Right ("PASS: checked contraction schedules for " ++ show (length allHwIds) ++ " named cost profiles")

i64Val : Integer -> Val
i64Val x = mkVBits W64 Signed x

mkI64Array : List Integer -> Heap -> (ArrAddr, Heap)
mkI64Array xs h = allocArray (map i64Val xs) h

readI64Array : ArrAddr -> Heap -> Either String (List Integer)
readI64Array a h =
  case lookup a h.arrays of
    Just (ArrLive _ slots) => mapSlots slots
    _ => Left ("missing array @" ++ show a)
  where
    mapSlots : List ArraySlot -> Either String (List Integer)
    mapSlots [] = Right []
    mapSlots (SlotVal (VBits W64 Signed x) :: ss) = map (interpWord W64 Signed x ::) (mapSlots ss)
    mapSlots _ = Left "unexpected array slot"

evalKernelOut : String -> FnGraph -> List Val -> ArrAddr -> Heap -> Either String (List Integer)
evalKernelOut lbl fg args outAddr h0 = do
  _ <- assertOk ("verify " ++ lbl) (verifyFn PhPostArrays emptyTypeEnv [] [] fg)
  case runFn 50000 [fg] fg args h0 of
    OutReturned _ h1 => readI64Array outAddr h1
    OutFault f _     => Left ("FAIL eval fault in " ++ lbl ++ ": " ++ show f)
    OutCrashed c _ _ => Left ("FAIL eval crash in " ++ lbl ++ ": " ++ show c)
    OutExited code _ => Left ("FAIL eval exit in " ++ lbl ++ ": " ++ show code)

rowGaps : FnGraph
rowGaps = buildFnGraph "row_gaps" TUnit $ do
  let t = TInt W64 Signed
  x <- blockParam (TLArray 1 t) Borrow
  y <- blockParam (TLArray 1 t) Unique
  rows <- extent 2 0
  cols <- extent 8 0
  zero <- extent 0 0
  row <- blockParam t Borrow
  j <- reductionIndex 2
  a <- address 2 row.argId cols.ref j.counter
  v <- loadValue (TInt W64 Signed) 2 x.argId a
  (hi, mx) <- emitReduce fpContractStrict AcMax 1 cols zero 2 j [v.ref] v
  k <- reductionIndex 3
  b <- address 3 row.argId cols.ref k.counter
  w <- emitLoad t 3 x.argId b
  gap <- aluValue AluSub (TInt W64 Signed) 3 [hi.ref,w]
  (totalGap, gaps) <- emitReduce fpContractStrict AcAdd 1 cols zero 3 k [w] gap
  store <- emitStore 1 y.argId row.argId totalGap.ref
  endRow <- emitUnitRet 1
  loop <- emitRange AxisGlobal 0 rows.ref 1
  done <- emitUnitRet 0
  pure [MkRegionNode 0 Nothing RgnFnBody [x,y] [] [loop] done,
        MkRegionNode 1 (Just 0) RgnRangeBody [row] [] [hi.ref,totalGap.ref,store] endRow, mx, gaps]

checkApplication : Either String (List String)
checkApplication = do
  let (a, h0) = mkI64Array [1,2,3,4,5, 2,1,0,3,2, 4,0,1,2,3, 1,3,2,1,0, 5,2,1,0,4] emptyHeap
      (b, h1) = mkI64Array [2,0,1,3,1, 1,2,3,0,2, 0,1,2,4,1, 3,1,0,2,2, 1,4,2,1,0] h0
      (c, h2) = mkI64Array (replicate 25 0) h1
      arrays = map (\a => VArray a LinearStorage)
  values <- evalKernelOut "odd product" (intProduct False 5 5 5) (arrays [a,b,c]) c h2
  let (u, h5) = mkI64Array [1,-2,3,4,-1,2,5,-3] emptyHeap
      (w, h6) = mkI64Array (concat (replicate 8 [1,2,-1,3,0,2,-2,4])) h5
      (z, h7) = mkI64Array (replicate 8 0) h6
  mv <- evalKernelOut "matrix-vector" (intProduct False 1 8 8) (arrays [u,w,z]) z h7
  let (p, h8) = mkI64Array [2,-1] emptyHeap
      (q, h9) = mkI64Array [1,2,3,4,5,6] h8
      (r, h10) = mkI64Array [0,0,0] h9
      (bias, h11) = mkI64Array [5,-3,1] h10
  relu <- evalKernelOut "bias and ReLU" (intProduct True 1 3 2) (arrays [p,q,r,bias]) r h11
  let (x, h3) = mkI64Array [3,1,7,2,9,4,5,6,10,2,15,15,0,8,3,12] emptyHeap
      (y, h4) = mkI64Array [0,0] h3
  sums <- evalKernelOut "row reductions" rowGaps (arrays [x,y]) y h4
  let ty = TInt W64 Signed
      pull = MkFnGraph "pull" ty 0
        [ recipeNode 0 0 (PKConst (CBits W64 Signed 8))
        , (mkStmtNode 1 (TArray 1 ty) 0 [0] (InstArrayBuild 1 1)).node
        , recipeNode 2 0 (PKConst (CBits W64 Signed 5))
        , (mkStmtNode 3 ty 0 [1,2] InstArrayIndex).node
        , (mkTermNode 4 0 [3] InstReturn).node
        , recipeNode 6 1 (PKConst (CBits W64 Signed 3))
        , recipeNode 7 1 (PKAlu AluMul ty [5,6])
        , recipeNode 8 1 (PKConst (CBits W64 Signed 7))
        , recipeNode 9 1 (PKAlu AluAdd ty [7,8])
        , (mkTermNode 10 1 [9] InstReturn).node ]
        [ MkRegionNode 0 Nothing RgnFnBody [] [] [1,3] 4
        , MkRegionNode 1 (Just 0) RgnArrayBody [MkBlockArg 5 ty Borrow] [] [] 10 ]
      (lowered, stats) = runArraysOnFn pull
  OutReturned original _ <- pure (runFn 1000 [pull] pull [] emptyHeap)
    | _ => Left "source pull array did not return"
  _ <- assertOk "verify array lowering" (verifyFn PhPostArrays emptyTypeEnv [] [] lowered)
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
