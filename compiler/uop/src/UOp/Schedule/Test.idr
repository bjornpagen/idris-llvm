-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Exercise legality and pricing on the same contractions the emitters consume.
module UOp.Schedule.Test

import Array.Core
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Data.Vect
import UOp.Arena
import UOp.Bits
import UOp.Eval
import UOp.ExtSym
import UOp.Id.Numbered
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
import UOp.Schedule.Contraction
import UOp.Emit.GpuCommon

%default total

0 hwProfilesConsistent :
  ( (gpuLimits ProfPtxSm86).supportsCpAsync = True
  , (gpuLimits ProfMetalM2Max).supportsCpAsync = False
  , (gpuLimits ProfMetalM2Max).mmaM = 8
  , (gpuLimits ProfMetalM5Ultra).supportsMetal4Coop = True
  , (gpuLimits ProfPtxSm100a).supportsTcgen05 = True
  , (gpuLimits ProfPtxSm120a).supportsTcgen05 = False )
hwProfilesConsistent = (Refl, Refl, Refl, Refl, Refl, Refl)

-- A padded stride maps each row to its own bank; hence no two rows collide.
0 paddedBankId : (k : Nat) -> (r : Fin 32) ->
  (divModTile 31 (finToNat r * (32 * k + 1))).laneIdx = r
paddedBankId k r =
  rewrite multDistributesOverPlusRight (finToNat r) (the Nat 32 * k) (the Nat 1) in
  rewrite multOneRightNeutral (finToNat r) in
  rewrite multCommutative (the Nat 32) k in
  rewrite multAssociative (finToNat r) k (the Nat 32) in
  Builtin.snd (tileSplitInverse 31 (finToNat r * k) r)

-- The XOR swizzle is its own inverse for any bank width, including 5 bits.
banks : Vect bits Bool -> Vect bits Bool -> Vect bits Bool
banks [] [] = []
banks (a :: row) (b :: col) = (a /= b) :: banks row col

0 unswizzle : (row, col : Vect bits Bool) -> banks row (banks row col) = col
unswizzle [] [] = Refl
unswizzle (a :: row) (b :: col) =
  rewrite involution a b in cong (b ::) (unswizzle row col)
  where
    0 involution : (x, y : Bool) -> (x /= (x /= y)) = y
    involution False False = Refl
    involution False True = Refl
    involution True False = Refl
    involution True True = Refl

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
      Nothing => pure (acc.ref, the (List UOpId) [])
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

widenedProduct : Nat -> FpContract -> FnGraph
widenedProduct n contract = product TF32 TF16 contract (floatValue TF32 0 0) widen False 128 n 64
  where
    widen : UOpId -> UOpId -> BuildM (Operand TF32)
    widen x y = do
      a <- emitCast CastNumWiden TF32 3 x
      b <- emitCast CastNumWiden TF32 3 y
      aluValue AluFMul TF32 3 [a,b]

relaxed : FpContract
relaxed = MkFpContract True True False False False

scalar : ContractionSchedule
scalar = MkContractionSchedule 16 16 8 1 1 16 16 False False 0 1 False False 0 1 1 TileScalarExact 0

checkWinner : FnGraph -> ContractionDesc -> Either String (List String)
checkWinner g d = do
  let p = ProfPtxSm86
      key = buildMeasuredKey ProfPtxSm86 SkuPtxSm86 g d 0 1 2 3 (defaultGpuSchedule p d)
      winner = MkMeasuredWinner key 211 9
      check = verifyMeasuredWinner p d 0 key
      same = \k => map (const ()) (verifyMeasuredWinner p d 0 k ({key := k} winner))
  v <- assertOk "measured schedule" (check winner)
  let best = (winnerSchedule v).sched
      alt = {schedule := withExactSharedBytes p d ({pipelineStages := 2} best)} key
  traverse id
    [ assertTrue "widened half inputs select staged PTX MMA"
        (d.accTy == TF32 && d.outTy == TF32 && best.tileKind == TileAmpereMma
          && best.stageLhsSmem && best.stageRhsSmem && best.pipelineStages > 1)
    , assertErr "wrong measurement source" ErrWinnerSourceDigest (check ({key.sourceDigest := 4} winner))
    , assertErr "wrong compiler" ErrWinnerCompilerDigest (check ({key.compilerDigest := 4} winner))
    , assertErr "wrong tool" ErrWinnerToolDigest (check ({key.toolDriverDigest := 4} winner))
    , assertErr "unknown workload extent" ErrWinnerShape (check ({key.shapes := (DimUnknown, DimExact 128, DimExact 64)} winner))
    , assertErr "stale pitch" ErrWinnerStride (check ({key.strides := (DimUnknown, RhsStrided False DimUnknown, DimUnknown)} winner))
    , assertErr "wrong target" (ErrWinnerProfile ProfPtxSm120a p) (check ({key.profile := ProfPtxSm120a} winner))
    , assertErr "unmeasured" ErrWinnerInvalidMetric (check ({samples := 0} winner))
    , assertErr "changed input conversion" ErrWinnerNumeric (check ({key.numericContract.inputEnc := (d.inputTy,InputViaF16)} winner))
    , assertErr "changed scale policy" ErrWinnerNumeric (check ({key.numericContract.permissions.allowScaleFactor $= not} winner))
    , assertErr "wrong arithmetic" ErrWinnerNumeric (check ({key.numericContract.seed := SeedNegZero} winner))
    , assertErr "stale legal tile" ErrWinnerSchedule (check ({key := alt} winner))
    , assertErr "same key, different seed" ErrWinnerNumeric (verifyMeasuredWinner p d 0x80000000 key winner)
    , assertEq "requalified alternate plan" (Right ()) (same alt)
    , assertErr "symbolic shape cannot authorize reuse" ErrWinnerShape (same ({shapes := (DimParam 0, DimExact 128, DimExact 64)} key))
    , assertErr "missing pitch on both sides" ErrWinnerStride (same ({strides := (DimExact 64,RhsStrided False DimUnknown,DimExact 128)} key))
    , assertErr "winner rechecked" (ErrWinnerIllegal (ErrBadTileFactor 0)) (same ({schedule.tileK := 0} key)) ]

-- Two padded half-input tiles occupy 128*(64+1) + 64*(128+1) elements.
-- Double buffering exceeds the static PTX limit. Halving K admits it.
runLegalityTests : Either String (List String)
runLegalityTests = do
  let g = widenedProduct 128 relaxed
  d <- productDesc g
  fma <- productDesc (widenedProduct 128 (MkFpContract True False False False False))
  reassoc <- productDesc (widenedProduct 128 (MkFpContract False True False False False))
  let metal = ProfMetalM2Max
      ptx = ProfPtxSm86
      ampere = withExactSharedBytes ptx d (MkContractionSchedule 128 128 32 2 2 128 1 True True 1 2 False False 0 1 1 TileAmpereMma 0)
      coop = { tileKind := TileMetal4Coop } (defaultGpuSchedule ProfMetalM5Ultra d)
      sm100 = defaultGpuSchedule ProfPtxSm100a d
      admit = checkContractionSchedule ptx d 0
      facts = MkPostCompileFacts (Known 32) (Known 33408) UnknownPostCompile (Known 0) (Known 32)
  staged <- assertOk "padded double buffering" (admit ampere)
  _ <- assertOk "compiled PTX facts" (clearForLaunch ptx staged.admitted facts)
  _ <- assertOk "Metal 4 supported" (checkContractionSchedule ProfMetalM5Ultra d 0 coop)
  _ <- assertOk "SM100a supported" (checkContractionSchedule ProfPtxSm100a d 0 sm100)
  wins <- checkWinner g d
  results <- traverse id
    [ assertEq "both padded stages count" 33408 staged.sched.sharedBytes
    , assertEq "TMEM control slab included" 6176 sm100.sharedBytes
    , assertErr "forged shared bill" (ErrSharedMismatch 0 33408) (admit ({sharedBytes := 0} ampere))
    , assertErr "static PTX storage limit" (ErrSharedOverflow 66304 49152)
        (admit (withExactSharedBytes ptx d ({ tileK := 64 } ampere)))
    , assertErr "shared memory limit" (ErrSharedOverflow 33152 32768)
        (admitStaticBill metal ({ staticSharedBytes := 33152 } staged.bill))
    , assertErr "threadgroup limit" (ErrThreadsOverflow 2048 1024) (admit ({ tileM := 128, threadsY := 128 } scalar))
    , assertErr "partial warp" (ErrWarpMisaligned 16 32) (admitStaticBill metal ({ blockX := 16 } staged.bill))
    , assertErr "register limit" (ErrRegsOverflow 256 255)
        (clearForLaunch ptx staged.admitted ({compiledRegsPerThread := Known 256} facts))
    , assertErr "unknown compile facts" (ErrUnknownPostCompile "subgroup width")
        (clearForLaunch ptx staged.admitted unknownPostCompile)
    , assertErr "wrong subgroup width" (ErrSubgroupMismatch 16 32)
        (clearForLaunch ptx staged.admitted ({observedSubgroupWidth := Known 16} facts))
    , assertErr "Zen3 register limit" (ErrRegsOverflow 18 16) (checkCpuSchedule (CpuX86 Zen3) d 8 8)
    , assertErr "CPU cannot admit GPU" (RefusedNonCpuTarget (TgtPtx PtxSm86)) (admitCpuProfile (TgtPtx PtxSm86))
    , assertErr "GPU cannot admit CPU" (RefusedNonGpuTarget (TgtX86 Zen3)) (admitGpuProfile (TgtX86 Zen3))
    , assertErr "wrong GPU engine" (ErrContractionGeometry TileMetal4Coop 128 1) (checkContractionSchedule metal d 0 coop)
    , assertErr "untested coop geometry" (ErrContractionGeometry TileMetal4Coop 128 1)
        (checkContractionSchedule ProfMetalM5Ultra d 0 ({ tileN := 96 } coop))
    , assertErr "wrong TMEM columns" (ErrContractionGeometry TileBlackwellTcgen05 128 1)
        (checkContractionSchedule ProfPtxSm100a d 0 ({ tmemCols := 32 } sm100))
    , assertErr "Ampere MMA unavailable on Metal" (ErrContractionGeometry TileAmpereMma 128 1)
        (checkContractionSchedule metal d 0 (withExactSharedBytes metal d ({ pipelineStages := 1 } ampere)))
    , assertErr "asynchronous staging unsupported" ErrCpAsyncUnsupported
        (checkContractionSchedule metal d 0 ampere)
    , assertErr "pipeline needs shared storage" ErrDoubleBufferNeedsShared
        (admit ({ pipelineStages := 2 } scalar))
    , assertErr "invalid stage count" (ErrBadPipelineStages 0) (admit ({ pipelineStages := 0 } ampere))
    , assertErr "zero tile" (ErrBadTileFactor 0) (admit ({ tileN := 0 } scalar))
    , assertErr "wrong warp geometry" (ErrContractionGeometry TileAmpereMma 128 1) (admit ({ sgM := 1 } ampere))
    , assertErr "MMA also needs reassociation" ErrFpContractRequired (checkContractionSchedule ptx fma 0 ampere)
    , assertErr "MMA also needs contraction" ErrFpContractRequired (checkContractionSchedule ptx reassoc 0 ampere)
    , assertErr "strict product forbids MMA" ErrFpContractRequired (checkContractionSchedule ptx ({ fpContract := fpContractStrict } d) 0 ampere)
    , assertErr "negative zero seed" (ErrSeedForbiddenMma 0x80000000) (checkContractionSchedule ptx d 0x80000000 ampere)
    , assertErr "NaN seed" (ErrSeedForbiddenMma 0x7fc00000) (checkContractionSchedule ptx d 0x7fc00000 ampere)
    , assertErr "no split-K protocol" (ErrSplitKForbidden 2) (admit ({splitK := 2} ampere)) ]
  Right (wins ++ results)

checkBinding : Either String (List String)
checkBinding = do
  let g = widenedProduct 128 relaxed
      p = ProfPtxSm100a
  kernel <- verifyKernel (gpuProfileTarget p) g
  ProductForm d seed _ <- pure (kernelForm kernel) | _ => Left "lost contraction at planning"
  let tile = defaultGpuSchedule p d
      key = buildMeasuredKey ProfPtxSm100a SkuPtxSm100a kernel.graph d seed 1 2 3 tile
      winner = MkMeasuredWinner key 211 9
      input = TLArray 1 TF16
      output = TLArray 1 TF32
      lhs = SliceArg 0 0 16384 98304 16 ParamReadOnly input
      rhs = SliceArg 0 16384 16384 98304 16 ParamReadOnly input
      out = SliceArg 0 32768 65536 98304 16 ParamReadWrite output
  spec <- assertOk "verified plan" (planGpuKernel ProfPtxSm100a (ReqMatrixWinner SkuPtxSm100a 1 2 3 tile winner) kernel)
  launch <- assertOk "adjacent slices" (bindLaunch spec [lhs,rhs,out])
  let facts = MkPostCompileFacts (Known 64) (Known 6176) UnknownPostCompile (Known 0) (Known 32)
  _ <- assertOk "matched compiled limits" (clearBoundLaunch launch facts)
  let slot = MkKernelParam "indices" (TLArray 1 (TInt W32 Signed)) ParamReadOnly Borrow
      index = IndexArg W32 0 (Array.Core.tabulate [<1] (const 2147483647))
      large = IndexArg W32 0 (Array.Core.tabulate [<1] (const 2147483648))
  ok <- bindArguments [slot] [index]
  Just keys <- ok.indexBounds 0 0 1 | _ => Left "lost valid index"
  bad <- bindArguments [slot] [large]
  let k0 = MkDenseBounds (BoundNat 1) (BoundNat 2) (BoundNat 0) (BoundNat 0)
                         (RhsStrided False (BoundNat 2)) (BoundNat 2)
      absent = {requireBytes := (\port, _ => case port of
                     AtSlot _ => Left "missing backing"
                     _ => Right ())} planning
  _ <- checkProduct planning d k0 SameWidth
  amp <- verifyKernel (gpuProfileTarget ProfPtxSm86) (widenedProduct 127 relaxed)
  black <- verifyKernel (gpuProfileTarget ProfPtxSm120a) (widenedProduct 127 relaxed)
  let packed = PlanStorageError "warp MMA requires tight ldB and N divisible by 8"
  traverse id
    [ assertEq "bound grid" (Just (2,1,1)) (boundBill launch).grid
    , assertErr "zero-K still binds inputs" "missing backing" (checkProduct absent d k0 SameWidth)
    , assertErr "zero-K still checks pitch" "rhs pitch smaller than row width"
        (checkProduct planning d ({rhs := RhsStrided False (BoundNat 1)} k0) SameWidth)
    , assertErr "SM86 packed N" packed (planGpuKernel ProfPtxSm86 ReqMatrixAuto amp)
    , assertErr "SM120a packed N" packed (planGpuKernel ProfPtxSm120a ReqMatrixAuto black)
    , assertEq "signed index maximum" 2147483647 keys.high
    , assertErr "sign extension must not wrap" "index exceeds signed storage width" (bad.indexBounds 0 0 1)
    , assertErr "snapshot substitution" "ambiguous duplicate index snapshots" (bindArguments [slot,slot] [index,large])
    , assertEq "bound TMEM columns" 64 (boundBill launch).tmemCols
    , assertErr "wrong profile" (PlanProfileError (RefusedProfileMismatch ProfPtxSm86 (TgtPtx PtxSm100a)))
        (planGpuKernel ProfPtxSm86 ReqElement kernel)
    , assertErr "no stale winner rescue" (PlanWinnerError ErrWinnerCompilerDigest)
        (planGpuKernel ProfPtxSm100a (ReqMatrixWinner SkuPtxSm100a 1 4 3 tile winner) kernel)
    , assertErr "altered pin does not replan" (PlanWinnerError ErrWinnerSchedule)
        (planGpuKernel ProfPtxSm100a (ReqMatrixWinner SkuPtxSm100a 1 2 3 scalar winner) kernel)
    , assertErr "overlapping output" (PlanStorageError "overlapping or conflicting backing slice for p2")
        (bindLaunch spec [lhs,rhs,SliceArg 0 32752 65536 98304 16 ParamReadWrite output])
    , assertErr "short input" (PlanStorageError "buffer too small at slot 0")
        (bindLaunch spec [SliceArg 0 0 16383 98304 16 ParamReadOnly input,rhs,out])
    , assertErr "misaligned input" (PlanStorageError "misaligned backing slice for p0")
        (bindLaunch spec [SliceArg 0 1 16384 98304 16 ParamReadOnly input,rhs,out])
    , assertErr "unknown launch fact" (PlanLegalityError (ErrUnknownPostCompile "subgroup width"))
        (clearBoundLaunch launch unknownPostCompile)
    , assertErr "strict request rejects relaxed matrix" "GPU arithmetic requires relaxed_mma, granted strict_order"
        (requireArithmetic fpContractStrict spec)
    , assertEq "matrix law stays narrow" (Right relaxed) (requireArithmetic ({allowApproxMath := True} relaxed) spec)
    , assertErr "intermediate multiply overflow" "GPU coordinate arithmetic overflows signed i64"
        (i64RangeMul (4,4) (4611686018427387904,4611686018427387904)) ]

runPropertySearch : Either String String
runPropertySearch = do
  let dims : List (Nat, Nat, Nat) = [(1,8,8), (5,5,5), (17,37,53), (128,128,64)]
      flags : List Bool = [False,True]
      permissions = [MkFpContract f r False False False | f <- flags, r <- flags]
  for_ dims $ \(m,n,k) =>
   for_ permissions $ \contract =>
    for_ (the (List FnGraph) [floatProduct TF16 contract m n k, floatProduct TF32 contract m n k]) $ \graph => do
     d <- productDesc graph
     let key = buildMeasuredKey ProfPtxSm86 SkuPtxSm86 graph d 0 1 2 3 scalar
     _ <- assertTrue "independent arithmetic permissions"
           (d.fpContract == contract && key.shapes == (DimExact m,DimExact n,DimExact k))
     for_ allGpuProfiles $ \p => do
       v <- assertOk "exact scalar" (checkContractionSchedule p d 0 scalar)
       assertEq "scalar law" True (v.numeric == key.numericContract)
  Right ("PASS: checked contraction schedules for " ++ show (length allGpuProfiles) ++ " device profiles")

i64Val : Integer -> Val
i64Val x = mkVBits W64 Signed x

mkI64Array : List Integer -> Heap -> (Addr (Arrays (TInt W64 Signed)), Heap)
mkI64Array xs h = allocArray (map (word W64 Signed) xs) h

readI64Array : Addr (Arrays (TInt W64 Signed)) -> Heap -> Either String (List Integer)
readI64Array a h =
  case stateAt a h of
    Right (Live _ (Slots slots)) => mapSlots slots
    _ => Left ("missing array @" ++ show a)
  where
    mapSlots : List (ArraySlot (TInt W64 Signed)) -> Either String (List Integer)
    mapSlots [] = Right []
    mapSlots (SlotVal v :: ss) = map (number v ::) (mapSlots ss)
    mapSlots _ = Left "unexpected array slot"

evalKernelOut : String -> FnGraph -> List Val -> Addr (Arrays (TInt W64 Signed)) -> Heap -> Either String (List Integer)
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
      arrays = map (\a => the Val (TLArray 1 (TInt W64 Signed) ** VArray OfArray a))
  values <- evalKernelOut "odd product" (intProduct False 5 5 5) (arrays [a,b,c]) c h2
  let (u, h5) = mkI64Array [1,-2,3,4,-1,2,5,-3] emptyHeap
      (w, h6) = mkI64Array (concat (Data.List.replicate 8 [1,2,-1,3,0,2,-2,4])) h5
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

checkArithmetic : Either String (List String)
checkArithmetic = do
  let sumLaw = MkFpContract False True False False False
      both = {allowApproxMath := True} sumLaw
      graph = buildFnGraph "chain" TUnit $ do
        x <- blockParam (TLArray 1 TF32) Borrow
        y <- blockParam (TLArray 1 TF32) Unique
        n <- extent 3 0
        i <- extent 0 0
        inf <- floatValue TF32 f64NegInfBits 0
        z <- floatValue TF32 f64NegZeroBits 0
        j <- reductionIndex 1
        a <- loadValue TF32 1 x.argId j.counter
        (hi, m) <- emitReduce both AcMax 0 n inf 1 j [a.ref] a
        k <- reductionIndex 2
        b <- loadValue TF32 2 x.argId k.counter
        c <- aluValue AluFSub TF32 2 [b.ref,hi.ref]
        (v, s) <- emitReduce sumLaw AcAdd 0 n z 2 k [b.ref] c
        st <- emitStore 0 y.argId i.ref v.ref
        end <- emitUnitRet 0
        pure [MkRegionNode 0 Nothing RgnFnBody [x,y] [] [hi.ref,v.ref,st] end,m,s]
  k <- verifyKernel (gpuProfileTarget ProfMetalM2Max) graph
  spec <- assertOk "group plan" (planGpuKernel ProfMetalM2Max ReqGroupReduce k)
  MapSingleGroup _ chain <- pure spec.launch | _ => Left "lost group folds"
  [mx, sm] <- pure chain.folds | _ => Left "lost reductions"
  BySeed <- pure mx.padding | _ => Left "max must pad with its seed"
  ByIdentity NegativeZero <- pure sm.padding | _ => Left "sum must pad with negative zero"
  traverse id [assertTrue "no extra permissions for sum" (foldArithmetic sm.red.permission == sumLaw),
               assertErr "reject omitted first fold rights" "GPU arithmetic requires reassoc+approx, granted reassoc_only"
                 (requireArithmetic sumLaw spec),
               assertEq "both arithmetic requirements" (Right both) (requireArithmetic both spec)]

public export
runScheduleTestSuite : Either String (List String)
runScheduleTestSuite = do
  legality <- runLegalityTests
  binding <- checkBinding
  matrix <- runPropertySearch
  applications <- checkApplication
  arithmetic <- checkArithmetic
  Right (legality ++ binding ++ [matrix] ++ applications ++ arithmetic)
