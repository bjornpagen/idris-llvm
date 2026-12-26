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
import UOp.Check
import UOp.Eval
import UOp.ExtSym
import UOp.Id.Numbered
import UOp.Op
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Pass.ArraysFuse
import UOp.Pass.Pipeline.Steps
import UOp.Schedule.Spec
import UOp.Schedule.Legality
import UOp.Schedule.CostModel
import UOp.Schedule.Apply
import UOp.Schedule.Search
import UOp.Schedule.Contraction
import UOp.Emit.GpuCommon

%default total

0 hwProfilesConsistent :
  ( (gpuLimits (ProfMetal MetalM2)).mmaM = 8
  , parseTargetSpec "sm_120a" = Nothing
  , parseTargetSpec "metal-m5-ultra" = Nothing )
hwProfilesConsistent = (Refl, Refl, Refl)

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

assertErr : Show e => String -> (e -> Bool) -> Either e a -> Tested String
assertErr lbl matches (Left e) = if matches e then Right ("PASS: " ++ lbl) else Left (Refused lbl e)
assertErr lbl _ (Right _) = Left (Broken (lbl ++ " unexpectedly accepted"))

denied : FpContract -> FpContract -> DeviceFault -> Bool
denied law grant (ArithmeticDenied required have) = required == law && have == grant
denied _ _ _ = False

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

productDesc : FnGraph -> Tested ContractionDesc
productDesc graph = do
  _ <- assertOk "verify product" (verifyFn PhPostArrays emptyTypeEnv [] [] graph)
  (desc, bits) <- assertOk "recognize product" (parseSeededContraction graph)
  expect "positive zero accumulator" 0 bits
  Right desc

widenedProduct : {default 64 k : Nat} -> Nat -> FpContract -> FnGraph
widenedProduct n contract = product TF32 TF16 contract (floatValue TF32 0 0) widen False 128 n k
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

checkWinner : FnGraph -> ContractionDesc -> Tested (List String)
checkWinner g d = do
  let p = ProfPtx PtxSm86
      key = buildMeasuredKey (ProfPtx PtxSm86) (MeasuredOn _ 1) g d 0 1 2 3 (defaultGpuSchedule p d)
      winner = MkMeasuredWinner key 211 9
      check = verifyMeasuredWinner p d 0 key
      same = \k => map (const ()) (verifyMeasuredWinner p d 0 k ({key := k} winner))
  v <- assertOk "measured schedule" (check winner)
  let best = (winnerSchedule v).sched
      alt = {schedule := withExactSharedBytes p d ({pipelineStages := 2} best)} key
  traverse id
    [ assertEq "widened half inputs select staged PTX MMA" True
        (d.accTy == TF32 && d.outTy == TF32 && best.tileKind == TileAmpereMma
          && best.stageLhsSmem && best.stageRhsSmem && best.pipelineStages > 1)
    , assertErr "unbound measurement source" (\case ErrZeroSourceDigest => True; _ => False) (same ({sourceDigest := 0} key))
    , assertErr "unbound compiler" (\case ErrZeroCompilerDigest => True; _ => False) (same ({compilerDigest := 0} key))
    , assertErr "unbound tool" (\case ErrZeroToolDigest => True; _ => False) (same ({toolDriverDigest := 0} key))
    , assertErr "wrong measurement source" (\case ErrWinnerSourceDigest => True; _ => False) (check ({key.sourceDigest := 4} winner))
    , assertErr "wrong compiler" (\case ErrWinnerCompilerDigest => True; _ => False) (check ({key.compilerDigest := 4} winner))
    , assertErr "wrong tool" (\case ErrWinnerToolDigest => True; _ => False) (check ({key.toolDriverDigest := 4} winner))
    , assertErr "unknown workload extent" (\case ErrWinnerShape => True; _ => False) (check ({key.shapes := (DimUnknown, DimExact 128, DimExact 64)} winner))
    , assertErr "stale pitch" (\case ErrWinnerStride => True; _ => False) (check ({key.strides := (DimUnknown, RhsStrided False DimUnknown, DimUnknown)} winner))
    , assertErr "wrong target" (\case ErrWinnerProfile (ProfPtx (PtxBlackwell Sm103a)) (ProfPtx PtxSm86) => True; _ => False) (check ({key.profile := ProfPtx (PtxBlackwell Sm103a)} winner))
    , assertErr "unmeasured" (\case ErrWinnerInvalidMetric => True; _ => False) (check ({samples := 0} winner))
    , assertErr "changed input conversion" (\case ErrWinnerNumeric => True; _ => False) (check ({key.numericContract.inputEnc := (d.inputTy,InputViaF16)} winner))
    , assertErr "changed scale policy" (\case ErrWinnerNumeric => True; _ => False) (check ({key.numericContract.permissions.allowScaleFactor $= not} winner))
    , assertErr "wrong arithmetic" (\case ErrWinnerNumeric => True; _ => False) (check ({key.numericContract.seed := SeedNegZero} winner))
    , assertErr "stale legal tile" (\case ErrWinnerSchedule => True; _ => False) (check ({key := alt} winner))
    , assertErr "same key, different seed" (\case ErrWinnerNumeric => True; _ => False) (verifyMeasuredWinner p d 0x80000000 key winner)
    , assertEq "requalified alternate plan" () !(assertOk "alternate plan" (same alt))
    , assertErr "symbolic shape cannot authorize reuse" (\case ErrWinnerShape => True; _ => False) (same ({shapes := (DimParam 0, DimExact 128, DimExact 64)} key))
    , assertErr "missing pitch on both sides" (\case ErrWinnerStride => True; _ => False) (same ({strides := (DimExact 64,RhsStrided False DimUnknown,DimExact 128)} key))
    , assertErr "winner rechecked" (\case ErrWinnerIllegal (ErrBadTileFactor 0) => True; _ => False) (same ({schedule.tileK := 0} key)) ]

familyChecks : ContractionDesc -> AppleFamily -> List (Tested String)
familyChecks d family =
  let p = ProfMetal (MetalFamily family)
      coop = defaultGpuSchedule p d
      check = \s => map (const ()) (checkContractionSchedule p d 0 s)
  in [ assertOk "Metal 4 supported" (check coop) *> assertEq (show p ++ " selects its coop tile") TileMetal4Coop coop.tileKind
     , assertErr (show p ++ " untested coop geometry") (\case ErrContractionGeometry TileMetal4Coop x y => x == 128 && y == 1; _ => False)
         (check ({ tileN := 96 } coop)) ]

blackwellChecks : ContractionDesc -> ContractionSchedule -> BlackwellArch -> List (Tested String)
blackwellChecks d ampere arch =
  let p = ProfPtx (PtxBlackwell arch)
      tile = defaultGpuSchedule p d
      check = \s => map (const ()) (checkContractionSchedule p d 0 s)
  in [ assertOk "tcgen05 supported" (check tile) *> assertEq (show p ++ " TMEM control slab included") 6176 tile.sharedBytes
     , assertErr (show p ++ " wrong TMEM columns") (\case ErrContractionGeometry TileBlackwellTcgen05 x y => x == 128 && y == 1; _ => False)
         (check ({ tmemCols := 32 } tile))
     , assertErr (show p ++ " has no warp MMA") (\case ErrContractionGeometry TileAmpereMma x y => x == 128 && y == 1; _ => False)
         (check (withExactSharedBytes p d ampere)) ]

-- Facts of two profiles that differ in nothing but the profile.
factsOf : GpuProfileId -> PostCompileFacts
factsOf (ProfMetal tier) = metalPipeline tier 32 6176 128
factsOf (ProfPtx tier) = ptxFunction tier 32 6176 128 64 UnknownPostCompile

-- Every profile admits this bill, so only the facts can refuse its launch.
compiledFactChecks : StaticBill -> Tested (List String)
compiledFactChecks staged = traverse id $
    [ loaded p q | p <- allGpuProfiles, q <- allGpuProfiles ]
    ++ [ assertErr (show p ++ " not compiled") (\case ErrUnknownPostCompile CompiledProfile => True; _ => False)
           (clear p bill unknownPostCompile) | p <- allGpuProfiles ]
    ++ [ assertErr (show p ++ " grid " ++ show g) (\case ErrUnboundGrid => True; _ => False)
           (clear p ({ grid := g } bill) (factsOf p))
       | p <- allGpuProfiles, g <- [Nothing, Just (0,1,1), Just (1,0,1), Just (1,1,0)] ]
    ++ [ assertErr (show p ++ " compiled width") (\case ErrSubgroupMismatch x y => x == 16 && y == 32; _ => False)
           (clear p bill facts) | (p, facts) <- [(m2, metalPipeline MetalM2 16 6176 128), (ptx, function 16 6176 128 64)] ]
    ++ [ assertErr (show p ++ " compiled thread cap") (\case ErrThreadsOverflow x y => x == 128 && y == 127; _ => False)
           (clear p bill facts) | (p, facts) <- [(m2, metalPipeline MetalM2 32 6176 127), (ptx, function 32 6176 127 64)] ]
    ++ [ assertErr (show p ++ " compiled scratch") (\case ErrSharedOverflow x y => x == 6177 && y == 6176; _ => False)
           (clear p bill facts) | (p, facts) <- [(m2, metalPipeline MetalM2 32 6177 128), (ptx, function 32 6177 128 64)] ]
    ++ [ cleared (show p ++ " with threads to spare") (clear p bill facts)
       | (p, facts) <- [(m2, metalPipeline MetalM2 32 6176 1024), (ptx, function 32 6176 1024 64)] ]
    ++ [ cleared "compiled PTX facts" (clear ptx ({ staticSharedBytes := 33408 } bill) (function 32 33408 128 32))
       , assertErr "register limit" (\case ErrRegsOverflow x y => x == 256 && y == 255; _ => False)
           (clear ptx bill (function 32 6176 128 256))
       , assertErr "driver opt-in unknown" (\case ErrUnknownPostCompile DynamicOptIn => True; _ => False) (optIn UnknownPostCompile)
       , assertErr "driver opt-in too small" (\case ErrDynamicSharedNotOptedIn x y => x == 60000 && y == 59999; _ => False) (optIn (Known 59999))
       , cleared "driver opt-in sufficient" (optIn (Known 60000))
       , assertEq "occupancy limited by shared memory" (Known 3) (deriveSmOccupancy ptx ({ staticSharedBytes := 33408 } bill) (function 32 33408 128 32))
       , assertEq "no occupancy without a grid" UnknownPostCompile (deriveSmOccupancy ptx ({ grid := Nothing } bill) (factsOf ptx)) ]
  where
    m2, ptx : GpuProfileId
    m2 = ProfMetal MetalM2
    ptx = ProfPtx PtxSm86

    bill : StaticBill
    bill = { staticSharedBytes := 6176, grid := Just (64,1,1) } staged

    function : (width, staticBytes, maxThreads, registers : Nat) -> PostCompileFacts
    function w s t r = ptxFunction PtxSm86 w s t r UnknownPostCompile

    clear : GpuProfileId -> StaticBill -> PostCompileFacts -> Either LegalErr ()
    clear p b facts = do
      admitted <- admitStaticBill p b
      () <$ clearForLaunch p admitted facts

    cleared : String -> Either LegalErr () -> Tested String
    cleared claim result = ("PASS: " ++ claim) <$ assertOk claim result

    optIn : CompileFact Nat -> Either LegalErr ()
    optIn = clear ptx ({ dynamicSharedBytes := 60000 } bill) . ptxFunction PtxSm86 32 6176 128 64

    -- 128 threads are 4 warps. With 64 registers a lane, 65536 registers hold 8 blocks.
    occupancy : GpuProfileId -> GpuProfileId -> CompileFact Nat
    occupancy p@(ProfPtx _) q = if p == q then Known 8 else UnknownPostCompile
    occupancy (ProfMetal _) _ = UnknownPostCompile

    loaded : GpuProfileId -> GpuProfileId -> Tested String
    loaded p q = do
      let claim = show p ++ " loads " ++ show q
      expect (claim ++ ", occupancy") (occupancy p q) (deriveSmOccupancy p bill (factsOf q))
      if p == q then cleared claim (clear p bill (factsOf q)) else
        assertErr claim (\case ErrCompiledProfileMismatch want got => want == p && got == q; _ => False)
          (clear p bill (factsOf q))

-- Two padded half-input tiles occupy 128*(64+1) + 64*(128+1) elements.
-- Double buffering exceeds the static PTX limit. Halving K admits it.
runLegalityTests : Tested (List String)
runLegalityTests = do
  let g = widenedProduct 128 relaxed
  d <- productDesc g
  fma <- productDesc (widenedProduct 128 (MkFpContract True False False False False))
  reassoc <- productDesc (widenedProduct 128 (MkFpContract False True False False False))
  let metal = ProfMetal MetalM2
      ptx = ProfPtx PtxSm86
      ampere = withExactSharedBytes ptx d (MkContractionSchedule 128 128 32 2 2 128 1 True True 1 2 False False 0 1 1 TileAmpereMma 0)
      coop = defaultGpuSchedule (ProfMetal (MetalFamily Apple10)) d
      sm100 = defaultGpuSchedule (ProfPtx (PtxBlackwell Sm100a)) d
      admit = checkContractionSchedule ptx d 0
  staged <- assertOk "padded double buffering" (admit ampere)
  compiled <- compiledFactChecks staged.bill
  wins <- checkWinner g d
  results <- traverse id $ concatMap (familyChecks d) (the (List AppleFamily) [Apple10,Apple11]) ++ concatMap (blackwellChecks d ampere) (the (List BlackwellArch) [Sm100a,Sm103a]) ++
    [ assertEq "both padded stages count" 33408 staged.sched.sharedBytes
    , assertErr "tcgen05 unavailable on Ampere" (\case ErrContractionGeometry TileBlackwellTcgen05 x y => x == 128 && y == 1; _ => False)
        (admit (withExactSharedBytes ptx d sm100))
    , assertErr "forged shared bill" (\case ErrSharedMismatch x y => x == 0 && y == 33408; _ => False) (admit ({sharedBytes := 0} ampere))
    , assertErr "static PTX storage limit" (\case ErrSharedOverflow x y => x == 66304 && y == 49152; _ => False)
        (admit (withExactSharedBytes ptx d ({ tileK := 64 } ampere)))
    , assertErr "shared memory limit" (\case ErrSharedOverflow x y => x == 33152 && y == 32768; _ => False)
        (admitStaticBill metal ({ staticSharedBytes := 33152 } staged.bill))
    , assertErr "threadgroup limit" (\case ErrThreadsOverflow x y => x == 2048 && y == 1024; _ => False) (admit ({ tileM := 128, threadsY := 128 } scalar))
    , assertErr "partial warp" (\case ErrWarpMisaligned x y => x == 16 && y == 32; _ => False) (admitStaticBill metal ({ blockX := 16 } staged.bill))
    , assertErr "Zen3 register limit" (\case ErrRegsOverflow x y => x == 18 && y == 16; _ => False) (checkCpuSchedule (CpuX86 Zen3) d 8 8)
    , assertErr "CPU cannot admit GPU" (\case RefusedNonCpuTarget (TgtGpu (ProfPtx PtxSm86)) => True; _ => False) (admitCpuProfile (TgtGpu (ProfPtx PtxSm86)))
    , assertErr "GPU cannot admit CPU" (\case RefusedNonGpuTarget (TgtX86 Zen3) => True; _ => False) (admitGpuProfile (TgtX86 Zen3))
    , assertErr "wrong GPU engine" (\case ErrContractionGeometry TileMetal4Coop x y => x == 128 && y == 1; _ => False) (checkContractionSchedule metal d 0 coop)
    , assertErr "Ampere MMA unavailable on Metal" (\case ErrContractionGeometry TileAmpereMma x y => x == 128 && y == 1; _ => False)
        (checkContractionSchedule metal d 0 (withExactSharedBytes metal d ({ pipelineStages := 1 } ampere)))
    , assertErr "asynchronous staging unsupported" (\case ErrCpAsyncUnsupported => True; _ => False)
        (checkContractionSchedule metal d 0 ampere)
    , assertErr "pipeline needs shared storage" (\case ErrDoubleBufferNeedsShared => True; _ => False)
        (admit ({ pipelineStages := 2 } scalar))
    , assertErr "invalid stage count" (\case ErrBadPipelineStages 0 => True; _ => False) (admit ({ pipelineStages := 0 } ampere))
    , assertErr "zero tile" (\case ErrBadTileFactor 0 => True; _ => False) (admit ({ tileN := 0 } scalar))
    , assertErr "wrong warp geometry" (\case ErrContractionGeometry TileAmpereMma x y => x == 128 && y == 1; _ => False) (admit ({ sgM := 1 } ampere))
    , assertErr "MMA also needs reassociation" (\case ErrFpContractRequired => True; _ => False) (checkContractionSchedule ptx fma 0 ampere)
    , assertErr "MMA also needs contraction" (\case ErrFpContractRequired => True; _ => False) (checkContractionSchedule ptx reassoc 0 ampere)
    , assertErr "strict product forbids MMA" (\case ErrFpContractRequired => True; _ => False) (checkContractionSchedule ptx ({ fpContract := fpContractStrict } d) 0 ampere)
    , assertErr "negative zero seed" (\case ErrSeedForbiddenMma bits => bits == 0x80000000; _ => False) (checkContractionSchedule ptx d 0x80000000 ampere)
    , assertErr "NaN seed" (\case ErrSeedForbiddenMma bits => bits == 0x7fc00000; _ => False) (checkContractionSchedule ptx d 0x7fc00000 ampere)
    , assertErr "no split-K protocol" (\case ErrSplitKForbidden 2 => True; _ => False) (admit ({splitK := 2} ampere)) ]
  Right (wins ++ compiled ++ results)

checkBinding : Tested (List String)
checkBinding = do
  let g = widenedProduct 128 relaxed
      p = ProfPtx (PtxBlackwell Sm100a)
      other = ProfPtx (PtxBlackwell Sm103a)
  kernel <- assertOk "kernel admission" $ verifyKernel (gpuProfileTarget p) g
  ProductForm d seed _ <- pure (kernelForm kernel) | _ => Left (Broken "lost contraction at planning")
  let tile = defaultGpuSchedule p d
      key = buildMeasuredKey (ProfPtx (PtxBlackwell Sm100a)) (MeasuredOn _ 1) kernel.graph d seed 1 2 3 tile
      winner = MkMeasuredWinner key 211 9
      input = TLArray 1 TF16
      output = TLArray 1 TF32
      lhs = SliceArg 0 0 16384 98304 16 ParamReadOnly input
      rhs = SliceArg 0 16384 16384 98304 16 ParamReadOnly input
      out = SliceArg 0 32768 65536 98304 16 ParamReadWrite output
  spec <- assertOk "verified plan" (planGpuKernel (ProfPtx (PtxBlackwell Sm100a)) (ReqMatrixWinner (MeasuredOn _ 1) 1 2 3 tile winner) kernel)
  launch <- assertOk "adjacent slices" (bindLaunch spec [lhs,rhs,out])
  _ <- assertOk "matched compiled limits" (clearBoundLaunch launch (factsOf p))
  spare <- assertOk "function with threads to spare" $
    clearBoundLaunch launch (ptxFunction (PtxBlackwell Sm100a) 32 6176 1024 64 UnknownPostCompile)
  let slot = MkKernelParam "indices" (TLArray 1 (TInt W32 Signed)) ParamReadOnly Borrow
      index = IndexArg W32 0 (Array.Core.tabulate [<1] (const 2147483647))
      large = IndexArg W32 0 (Array.Core.tabulate [<1] (const 2147483648))
  ok <- assertOk "bind arguments" $ bindArguments [slot] [index]
  Just keys <- assertOk "index window" $ ok.indexBounds 0 0 1 | _ => Left (Broken "lost valid index")
  bad <- assertOk "bind arguments" $ bindArguments [slot] [large]
  let dst = MkKernelParam "out" output ParamReadWrite Unique
      slice = \off, bytes => SliceArg 1 off bytes 12 4 ParamReadWrite output
  pair <- assertOk "bind output slices" (bindArguments [dst,dst] [slice 0 4, slice 4 8])
  assertOk "common output span" (pair.requireBytes ResultBuffers 4)
  let k0 = MkDenseBounds (BoundNat 1) (BoundNat 2) (BoundNat 0) (BoundNat 0)
                         (RhsStrided False (BoundNat 2)) (BoundNat 2)
      absent = {requireBytes := (\port, _ => case port of
                     AtSlot i => Left (MissingBuffer i)
                     _ => Right ())} planning
  _ <- assertOk "zero-K admission" $ checkProduct planning d k0 SameWidth
  amp <- assertOk "kernel admission" $ verifyKernel (gpuProfileTarget (ProfPtx PtxSm86)) (widenedProduct 127 relaxed)
  black <- assertOk "kernel admission" $ verifyKernel (gpuProfileTarget (ProfPtx (PtxBlackwell Sm103a))) (widenedProduct {k = 56} 128 relaxed)
  let packed : PlanFailure -> Bool = \case PlanUnsupported WarpPackedN => True; _ => False
  traverse id
    [ assertEq "bound grid" (Just (2,1,1)) (boundBill launch).grid
    , assertErr "zero-K still binds inputs" (\case MissingBuffer 0 => True; _ => False) (checkProduct absent d k0 SameWidth)
    , assertErr "zero-K still checks pitch" (\case PitchTooSmall (AtSlot 1) => True; _ => False)
        (checkProduct planning d ({rhs := RhsStrided False (BoundNat 1)} k0) SameWidth)
    , assertErr "zero-K still checks output span" (\case SpanOverflow ResultBuffers => True; _ => False)
        (checkProduct planning d ({rows := BoundNat 2, outPitch := BoundNat 0x2000000000000000} k0) SameWidth)
    , assertErr "shortest output slice" (\case ShortBuffer ResultBuffers => True; _ => False) (pair.requireBytes ResultBuffers 5)
    , assertErr "SM86 packed N" packed (planGpuKernel (ProfPtx PtxSm86) ReqMatrixAuto amp)
    , assertErr "SM103a unaligned K" (\case PlanUnsupported AlignK16 => True; _ => False) (planGpuKernel (ProfPtx (PtxBlackwell Sm103a)) ReqMatrixAuto black)
    , assertEq "signed index maximum" 2147483647 keys.high
    , assertErr "sign extension must not wrap" (\case IndexWidth W32 => True; _ => False) (bad.indexBounds 0 0 1)
    , assertErr "snapshot substitution" (\case DuplicateSnapshot 1 => True; _ => False) (bindArguments [slot,slot] [index,large])
    , assertEq "bound TMEM columns" 64 (boundBill launch).tmemCols
    , assertErr "wrong profile" (\case PlanProfileError (RefusedProfileMismatch (ProfPtx PtxSm86) (TgtGpu (ProfPtx (PtxBlackwell Sm100a)))) => True; _ => False)
        (planGpuKernel (ProfPtx PtxSm86) ReqElement kernel)
    , assertErr "SM103a refuses an SM100a kernel" (\case PlanProfileError (RefusedProfileMismatch (ProfPtx (PtxBlackwell Sm103a)) (TgtGpu (ProfPtx (PtxBlackwell Sm100a)))) => True; _ => False)
        (planGpuKernel (ProfPtx (PtxBlackwell Sm103a)) ReqElement kernel)
    , assertErr "SM100a refuses an SM103a winner" (\case PlanWinnerError (ErrWinnerProfile (ProfPtx (PtxBlackwell Sm103a)) (ProfPtx (PtxBlackwell Sm100a))) => True; _ => False)
        (planGpuKernel (ProfPtx (PtxBlackwell Sm100a)) (ReqMatrixWinner (MeasuredOn _ 1) 1 2 3 tile ({key.profile := ProfPtx (PtxBlackwell Sm103a)} winner)) kernel)
    , assertErr "no stale winner rescue" (\case PlanWinnerError ErrWinnerCompilerDigest => True; _ => False)
        (planGpuKernel (ProfPtx (PtxBlackwell Sm100a)) (ReqMatrixWinner (MeasuredOn _ 1) 1 4 3 tile winner) kernel)
    , assertErr "altered pin does not replan" (\case PlanWinnerError ErrWinnerSchedule => True; _ => False)
        (planGpuKernel (ProfPtx (PtxBlackwell Sm100a)) (ReqMatrixWinner (MeasuredOn _ 1) 1 2 3 scalar winner) kernel)
    , assertEq "a higher thread ceiling keeps the declared block" (the (Maybe (Nat,Nat,Nat)) (Just (128,1,1))) $ case boundGrid (clearedBound spare) of
        DispatchRun _ _ _ x y z => Just (x,y,z)
        DispatchEmpty => Nothing
    , assertErr "block of 1024 for the measured 128" (\case PlanWinnerError ErrWinnerSchedule => True; _ => False)
        (planGpuKernel p (ReqMatrixWinner (MeasuredOn _ 1) 1 2 3 ({ threadsX := 1024 } tile) winner) kernel)
    , assertErr "block of 1024 for a tile of 128" (\case PlanLegalityError (ErrContractionGeometry TileBlackwellTcgen05 x y) => x == 1024 && y == 1; _ => False)
        (planGpuKernel p (ReqMatrixFixed ({ threadsX := 1024 } tile)) kernel)
    , assertErr "overlapping output" (\case PlanStorageError (Overlap 2) => True; _ => False)
        (bindLaunch spec [lhs,rhs,SliceArg 0 32752 65536 98304 16 ParamReadWrite output])
    , assertErr "short input" (\case PlanStorageError (ShortBuffer (AtSlot 0)) => True; _ => False)
        (bindLaunch spec [SliceArg 0 0 16383 98304 16 ParamReadOnly input,rhs,out])
    , assertErr "misaligned input" (\case PlanStorageError (Misaligned 0) => True; _ => False)
        (bindLaunch spec [SliceArg 0 1 16384 98304 16 ParamReadOnly input,rhs,out])
    , assertErr "unknown launch fact" (\case PlanLegalityError (ErrUnknownPostCompile CompiledProfile) => True; _ => False)
        (clearBoundLaunch launch unknownPostCompile)
    , assertErr "launch with the other Blackwell's function" (\case PlanLegalityError (ErrCompiledProfileMismatch want got) => want == p && got == other; _ => False)
        (clearBoundLaunch launch (factsOf other))
    -- Equal occupancy does not make a measurement on one a measurement on the other.
    , assertEq "equal occupancy on both Blackwells" [Known 8, Known 8] [deriveSmOccupancy q (boundBill launch) (factsOf q) | q <- the (List GpuProfileId) [p, other]]
    , assertErr "strict request rejects relaxed matrix" (denied relaxed fpContractStrict)
        (requireArithmetic fpContractStrict spec)
    , assertEq "matrix law stays narrow" relaxed !(assertOk "arithmetic permission" $ requireArithmetic ({allowApproxMath := True} relaxed) spec)
    , assertErr "intermediate multiply overflow" (\case CoordOverflow => True; _ => False)
        (i64RangeMul (4,4) (4611686018427387904,4611686018427387904)) ]

runPropertySearch : Tested String
runPropertySearch = do
  let dims : List (Nat, Nat, Nat) = [(1,8,8), (5,5,5), (17,37,53), (128,128,64)]
      flags : List Bool = [False,True]
      permissions = [MkFpContract f r False False False | f <- flags, r <- flags]
  for_ dims $ \(m,n,k) =>
   for_ permissions $ \contract =>
    for_ (the (List FnGraph) [floatProduct TF16 contract m n k, floatProduct TF32 contract m n k]) $ \graph => do
     d <- productDesc graph
     let key = buildMeasuredKey (ProfPtx PtxSm86) (MeasuredOn _ 1) graph d 0 1 2 3 scalar
     _ <- assertEq "independent arithmetic permissions" True
           (d.fpContract == contract && key.shapes == (DimExact m,DimExact n,DimExact k))
     for_ allGpuProfiles $ \p => do
       v <- assertOk "exact scalar" (checkContractionSchedule p d 0 scalar)
       assertEq "scalar law" True (v.numeric == key.numericContract)
  Right ("PASS: checked contraction schedules for " ++ show (length allGpuProfiles) ++ " device profiles")

i64Val : Integer -> Val
i64Val x = mkVBits W64 Signed x

mkI64Array : List Integer -> Heap -> (Addr (Arrays (TInt W64 Signed)), Heap)
mkI64Array xs h = allocArray (map (word W64 Signed) xs) h

readI64Array : Addr (Arrays (TInt W64 Signed)) -> Heap -> Tested (List Integer)
readI64Array a h =
  case stateAt a h of
    Right (Live _ (Slots slots)) => mapSlots slots
    _ => Left (Broken ("missing array @" ++ show a))
  where
    mapSlots : List (ArraySlot (TInt W64 Signed)) -> Tested (List Integer)
    mapSlots [] = Right []
    mapSlots (SlotVal v :: ss) = map (number v ::) (mapSlots ss)
    mapSlots _ = Left (Broken "unexpected array slot")

evalKernelOut : String -> FnGraph -> List Val -> Addr (Arrays (TInt W64 Signed)) -> Heap -> Tested (List Integer)
evalKernelOut lbl fg args outAddr h0 = do
  _ <- assertOk ("verify " ++ lbl) (verifyFn PhPostArrays emptyTypeEnv [] [] fg)
  case runFn 50000 [fg] fg args h0 of
    OutReturned _ h1 => readI64Array outAddr h1
    OutFault f _     => Left (Refused ("eval fault in " ++ lbl) f)
    OutCrashed c _ _ => Left (Refused ("eval crash in " ++ lbl) c)
    OutExited code _ => Left (Refused ("eval exit in " ++ lbl) code)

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

checkApplication : Tested (List String)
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
      pull = loneGraph "pull" ty 0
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
      source = MkUIRModule pull.fnId (boundAt 1) [] [] [pull]
  OutReturned original _ <- pure (runFn 1000 [pull] pull [] emptyHeap)
    | _ => Left (Broken "source pull array did not return")
  input <- assertOk "admit array source" (verifyModule PhPostDefunc noImports source)
  let (out, stats) = runArraysPassWithStats (columns input)
  _ <- assertOk "verify array lowering" (verifyModule PhPostArrays noImports out)
  [lowered] <- pure out.fns | _ => Left (Broken "lost pull array")
  OutReturned v _ <- pure (runFn 1000 [lowered] lowered [] emptyHeap)
    | _ => Left (Broken "pull array did not return")
  traverse id
    [ assertEq "odd product" [21,31,23,28,16,16,13,9,14,10,17,15,12,23,9,8,9,14,13,11,16,21,21,23,10] values
    , assertEq "matrix-vector" [9,18,-9,27,0,18,-18,36] mv
    , assertEq "bias and ReLU" [3,0,1] relu
    , assertEq "row max gap sums" [35,55] sums
    , assertEq "source array element" (i64Val 22) original
    , assertEq "one array build lowered" 1 stats.arrayBuildsLowered
    , assertEq "array element 5 * 3 + 7" (i64Val 22) v ]

checkArithmetic : Tested (List String)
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
  k <- assertOk "kernel admission" $ verifyKernel (gpuProfileTarget (ProfMetal MetalM2)) graph
  spec <- assertOk "group plan" (planGpuKernel (ProfMetal MetalM2) ReqGroupReduce k)
  MapSingleGroup _ chain <- pure spec.launch | _ => Left (Broken "lost group folds")
  [mx, sm] <- pure chain.folds | _ => Left (Broken "lost reductions")
  BySeed <- pure mx.padding | _ => Left (Broken "max must pad with its seed")
  ByIdentity NegativeZero <- pure sm.padding | _ => Left (Broken "sum must pad with negative zero")
  traverse id [assertEq "no extra permissions for sum" True (foldArithmetic sm.red.permission == sumLaw),
               assertErr "reject omitted first fold rights" (denied both sumLaw)
                 (requireArithmetic sumLaw spec),
               assertEq "both arithmetic requirements" both !(assertOk "arithmetic permission" $ requireArithmetic both spec)]

public export
runScheduleTestSuite : Tested (List String)
runScheduleTestSuite = do
  legality <- runLegalityTests
  binding <- checkBinding
  matrix <- runPropertySearch
  applications <- checkApplication
  arithmetic <- checkArithmetic
  Right (legality ++ binding ++ [matrix] ++ applications ++ arithmetic)
