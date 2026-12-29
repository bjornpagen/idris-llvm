-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Exercise legality and pricing on the same contractions the emitters consume.
module UOp.Schedule.Test

import Array as Arr
import Array.Core
import Data.Fin
import Data.List
import Data.String
import Data.List1
import Data.Maybe
import Data.Nat
import Data.Vect
import Front
import UOp.Arena
import UOp.Bits
import UOp.Check
import UOp.Eval
import UOp.ExtSym
import UOp.Id.Numbered
import UOp.Op
import UOp.TargetProofs
import UOp.Proofs.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Pass.ArraysFuse
import UOp.Pass.Pipeline.Steps
import UOp.Schedule.Spec
import UOp.Schedule.Legality
import UOp.Schedule.Apply
import UOp.Schedule.Search
import UOp.Schedule.Contraction
import UOp.Emit.GpuCommon
import UOp.Emit.GpuBatch
import UOp.Emit.GpuBatch.Oracle

%default total

0 hwProfilesConsistent :
  ( (gpuLimits (ProfMetal MetalM2)).mma = MmaWarpAtom UOp.TargetProofs.metalMma
  , (gpuLimits (ProfPtx PtxSm86)).mma = MmaWarpAtom UOp.TargetProofs.ptxAmpereMma
  , parseTargetSpec "sm_120a" = Nothing
  , parseTargetSpec "metal-m5-ultra" = Nothing )
hwProfilesConsistent =
  (Refl, Refl, Refl, Refl)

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
  linked <- assertOk "verify product" (checkLinked PhPostArrays noImports (kernelModule graph []))
  let [cb] = linkedBodies linked | _ => Left (Broken "expected single checked body")
  (desc, bits) <- assertOk "recognize product" (parseSeededContraction cb)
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

ampereTile : GpuProfileId -> ContractionDesc -> ContractionSchedule
ampereTile p d = withExactSharedBytes p d $
  MkContractionSchedule 128 128 32 2 2 128 1 True True 0 2 True False 0 1 1 TileAmpereMma 0

coopTile : GpuProfileId -> ContractionDesc -> ContractionSchedule
coopTile p d = withExactSharedBytes p d $
  MkContractionSchedule 64 64 32 2 2 128 1 False False 0 1 False False 0 1 1 TileMetal4Coop 0

blackwellTile : GpuProfileId -> ContractionDesc -> ContractionSchedule
blackwellTile p d = withExactSharedBytes p d $
  MkContractionSchedule 128 64 16 2 2 128 1 True True 0 1 False False 64 1 1 TileBlackwellTcgen05 0

familyChecks : ContractionDesc -> AppleFamily -> List (Tested String)
familyChecks d family =
  let p = ProfMetal (MetalFamily family)
      coop = coopTile p d
      check = \s => map (const ()) (checkContractionSchedule p d 0 s)
      wide = { tileN := 128, sgN := 4, threadsX := 256 } coop
  in [ assertOk "Metal 4 supported" (check coop) *> assertEq (show p ++ " selects its coop tile") TileMetal4Coop coop.tileKind
     , ("PASS: " ++ show p ++ " cooperative tile shapes") <$ traverse_ (assertOk "cooperative descriptor" . check)
         (the (List ContractionSchedule) [{ tileM := 32, tileN := 32 } coop, wide, { tileM := 128 } wide])
     , assertErr (show p ++ " wrong cooperative group size") (\case ErrContractionGeometry TileMetal4Coop x y => x == 128 && y == 1; _ => False)
         (check ({ tileN := 128 } coop))
     , assertErr (show p ++ " untested coop geometry") (\case ErrContractionGeometry TileMetal4Coop x y => x == 128 && y == 1; _ => False)
         (check ({ tileN := 96 } coop)) ]

blackwellChecks : ContractionDesc -> ContractionSchedule -> BlackwellArch -> List (Tested String)
blackwellChecks d ampere arch =
  let p = ProfPtx (PtxBlackwell arch)
      tile = blackwellTile p d
      check = \s => map (const ()) (checkContractionSchedule p d 0 s)
  in [ assertOk "tcgen05 supported" (check tile) *> assertEq (show p ++ " TMEM control slab included") 6176 tile.sharedBytes
     , assertErr (show p ++ " wrong TMEM columns") (\case ErrContractionGeometry TileBlackwellTcgen05 x y => x == 128 && y == 1; _ => False)
         (check ({ tmemCols := 32 } tile))
     , assertErr (show p ++ " has no warp MMA") (\case ErrContractionGeometry TileAmpereMma x y => x == 128 && y == 1; _ => False)
         (check (withExactSharedBytes p d ampere)) ]

-- Verify static bill grid admission and profile-aware 2D subgroup uniformity
-- (Apple Metal forbids 2D row-major warp collectives; PTX permits them).
compiledFactChecks : StaticBill -> Tested (List String)
compiledFactChecks staged = traverse id $
    [ assertErr (show p ++ " empty grid " ++ show g) (\case ErrUnboundGrid => True; _ => False)
        (admitStaticBill p ({ grid := g } bill))
    | p <- allGpuProfiles, g <- [Just (0,1,1), Just (1,0,1), Just (1,1,0)] ]
    ++ [ ("PASS: " ++ show p ++ " spare threads") <$ assertOk "static bill admitted with threads to spare" (admitStaticBill p ({ blockX := 128, blockY := 1 } bill))
       | p <- allGpuProfiles ]
    ++ [ assertErr (show p ++ " rejects 2D warp-uniform block") (\case ErrWarpMisaligned _ 32 => True; _ => False)
           (admitStaticBill p ({ blockX := 16, blockY := 16, needsWarpAlign := True } bill))
       | p <- [ProfMetal MetalM2, ProfMetal (MetalFamily Apple10), ProfMetal (MetalFamily Apple11)] ]
    ++ [ ("PASS: " ++ show p ++ " accepts 2D warp-uniform block") <$ assertOk "PTX 2D warp-uniform"
           (admitStaticBill p ({ blockX := 16, blockY := 16, needsWarpAlign := True } bill))
       | p <- [ProfPtx PtxSm86, ProfPtx (PtxBlackwell Sm100a), ProfPtx (PtxBlackwell Sm103a)] ]
    ++ [ ("PASS: " ++ show p ++ " accepts unbound grid static bill") <$ assertOk "unbound grid"
           (admitStaticBill p ({ grid := Nothing } bill))
       | p <- allGpuProfiles ]
  where
    bill : StaticBill
    bill = { staticSharedBytes := 6176, grid := Just (64,1,1) } staged

-- The Ampere emitter XOR-swizzles unpadded tiles. Cost padded layouts
-- independently: a valid shared-memory bill alone cannot admit a layout.
runLegalityTests : Tested (List String)
runLegalityTests = do
  let g = widenedProduct 128 relaxed
  d <- productDesc g
  fma <- productDesc (widenedProduct 128 (MkFpContract True False False False False))
  reassoc <- productDesc (widenedProduct 128 (MkFpContract False True False False False))
  let metal = ProfMetal MetalM2
      ptx = ProfPtx PtxSm86
      ampere = ampereTile ptx d
      padded = withExactSharedBytes ptx d ({ smemPadElems := 1 } ampere)
      coop = coopTile (ProfMetal (MetalFamily Apple10)) d
      sm100 = blackwellTile (ProfPtx (PtxBlackwell Sm100a)) d
      admit = checkContractionSchedule ptx d 0
  staged <- assertOk "XOR double buffering" (admit ampere)
  _ <- assertOk "padded double buffering fits" (admitStaticBill ptx (contractionStaticBill ptx d padded))
  compiled <- compiledFactChecks staged.bill
  results <- traverse id $ concatMap (familyChecks d) (the (List AppleFamily) [Apple10,Apple11]) ++ concatMap (blackwellChecks d ampere) (the (List BlackwellArch) [Sm100a,Sm103a]) ++
    [ assertEq "both stages count" 32768 staged.sched.sharedBytes
    , assertEq "both padded stages count" 33408 padded.sharedBytes
    , assertErr "XOR forbids padding" (\case ErrContractionGeometry TileAmpereMma x y => x == 128 && y == 1; _ => False) (admit padded)
    , assertErr "Ampere requires XOR" (\case ErrContractionGeometry TileAmpereMma x y => x == 128 && y == 1; _ => False)
        (admit ({ useXorSwizzle := False } ampere))
    , assertErr "tcgen05 unavailable on Ampere" (\case ErrContractionGeometry TileBlackwellTcgen05 x y => x == 128 && y == 1; _ => False)
        (admit (withExactSharedBytes ptx d sm100))
    , assertErr "forged shared bill" (\case ErrSharedMismatch x y => x == 0 && y == 33408; _ => False) (admit ({sharedBytes := 0} padded))
    , assertErr "static PTX storage limit" (\case ErrSharedOverflow x y => x == 66304 && y == 49152; _ => False)
        (admitStaticBill ptx (contractionStaticBill ptx d ({ tileK := 64 } padded)))
    , assertErr "four XOR stages exceed static PTX storage" (\case ErrSharedOverflow x y => x == 65536 && y == 49152; _ => False)
        (admit (withExactSharedBytes ptx d ({ pipelineStages := 4 } ampere)))
    , assertErr "shared memory limit" (\case ErrSharedOverflow x y => x == 33152 && y == 32768; _ => False)
        (admitStaticBill metal ({ staticSharedBytes := 33152 } staged.bill))
    , assertErr "threadgroup limit" (\case ErrThreadsOverflow x y => x == 2048 && y == 1024; _ => False) (admit ({ tileM := 128, threadsY := 128 } scalar))
    , assertErr "partial warp" (\case ErrWarpMisaligned x y => x == 16 && y == 32; _ => False) (admitStaticBill metal ({ blockX := 16 } staged.bill))
    , assertErr "Zen3 register limit" (\case ErrRegsOverflow x y => x == 80 && y == 16; _ => False) (checkCpuSchedule (CpuX86 Zen3) d 8 8)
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
  Right (compiled ++ results)

checkBinding : Tested (List String)
checkBinding = do
  let slot = MkKernelParam "indices" (TLArray 1 (TInt W32 Signed)) ParamReadOnly Borrow
      index = IndexArg W32 0 (Array.Core.tabulate [<1] (const 2147483647))
      large = IndexArg W32 0 (Array.Core.tabulate [<1] (const 2147483648))
      output = TLArray 1 TF32
  ok <- assertOk "bind arguments" $ bindArguments [slot] [index]
  Just keys <- assertOk "index window" $ ok.indexBounds 0 0 1 | _ => Left (Broken "lost valid index")
  bad <- assertOk "bind arguments" $ bindArguments [slot] [large]
  let dst = MkKernelParam "out" output ParamReadWrite Unique
      slice = \off, bytes => SliceArg 1 off bytes 12 4 ParamReadWrite output
  pair <- assertOk "bind output slices" (bindArguments [dst,dst] [slice 0 4, slice 4 8])
  _ <- assertOk "common output span" (pair.requireBytes ResultBuffers 4)
  let g = widenedProduct 128 relaxed
  d <- productDesc g
  let k0 = MkDenseBounds (BoundNat 1) (BoundNat 2) (BoundNat 0) (BoundNat 0)
                         (RhsStrided False (BoundNat 2)) (BoundNat 2)
      absent = {requireBytes := (\port, _ => case port of
                     AtSlot i => Left (MissingBuffer i)
                     _ => Right ())} planning
  _ <- assertOk "zero-K admission" $ checkProduct planning d k0 SameWidth
  let cDense = ConstructDenseProduct "dense" (FixedRows 128) 128 64 PrecF16F32 RhsNormal relaxed 0
      cOver  = ConstructDenseProduct "over"  (FixedRows 0x8000000000000000) 4 4 PrecF32 RhsNormal fpContractStrict 0
  _ <- assertOk "constructed dense claim" (constructClaimed cDense)
  traverse id
    [ assertErr "zero-K still binds inputs" (\case MissingBuffer 0 => True; _ => False) (checkProduct absent d k0 SameWidth)
    , assertErr "zero-K still checks pitch" (\case PitchTooSmall (AtSlot 1) => True; _ => False)
        (checkProduct planning d ({rhs := RhsStrided False (BoundNat 1)} k0) SameWidth)
    , assertErr "zero-K still checks output span" (\case SpanOverflow ResultBuffers => True; _ => False)
        (checkProduct planning d ({rows := BoundNat 2, outPitch := BoundNat 0x2000000000000000} k0) SameWidth)
    , assertErr "shortest output slice" (\case ShortBuffer ResultBuffers => True; _ => False) (pair.requireBytes ResultBuffers 5)
    , assertEq "signed index maximum" 2147483647 keys.high
    , assertErr "sign extension must not wrap" (\case IndexWidth W32 => True; _ => False) (bad.indexBounds 0 0 1)
    , assertErr "snapshot substitution" (\case DuplicateSnapshot 1 => True; _ => False) (bindArguments [slot,slot] [index,large])
    , assertErr "intermediate multiply overflow" (\case CoordOverflow => True; _ => False)
        (i64RangeMul (4,4) (4611686018427387904,4611686018427387904))
    , assertErr "extent overflow rejected at construction" (\case RejectExtent _ => True; _ => False) (constructClaimed cOver) ]

runPropertySearch : Tested String
runPropertySearch = do
  let dims : List (Nat, Nat, Nat) = [(1,8,8), (5,5,5), (17,37,53), (128,128,64)]
      flags : List Bool = [False,True]
      permissions = [MkFpContract f r False False False | f <- flags, r <- flags]
  for_ dims $ \(m,n,k) =>
   for_ permissions $ \contract =>
    for_ (the (List FnGraph) [floatProduct TF16 contract m n k, floatProduct TF32 contract m n k]) $ \graph => do
     d <- productDesc graph
     _ <- assertEq "independent arithmetic permissions" True (d.fpContract == contract)
     for_ allGpuProfiles $ \p => do
       v <- assertOk "exact scalar" (checkContractionSchedule p d 0 scalar)
       let narrow = if d.outTy == d.accTy then NarrowNone else NarrowRneTo d.outTy
       assertEq "scalar law" True (v.numeric.accum == AccExact d.accTy && v.numeric.narrowing == narrow)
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
      source = MkUIRModule (pull.fnId ::: []) (boundAt 1) [] [] [pull]
  OutReturned original _ <- pure (runFn 1000 [pull] pull [] emptyHeap)
    | _ => Left (Broken "source pull array did not return")
  _ <- assertOk "admit array source" (verifyModule PhPostDefunc noImports source)
  traverse id
    [ assertEq "odd product" [21,31,23,28,16,16,13,9,14,10,17,15,12,23,9,8,9,14,13,11,16,21,21,23,10] values
    , assertEq "matrix-vector" [9,18,-9,27,0,18,-18,36] mv
    , assertEq "bias and ReLU" [3,0,1] relu
    , assertEq "row max gap sums" [35,55] sums
    , assertEq "source array element" (i64Val 22) original ]

checkArithmetic : Tested (List String)
checkArithmetic = do
  let sumLaw = MkFpContract False True False False False
      both = {allowApproxMath := True} sumLaw
  Just maxRed <- pure (viewReduction (mkReduction 4 both AcMax TF32 0 0 1 1))
    | _ => Left (Broken "missing max reduction")
  Just sumRed <- pure (viewReduction (mkReduction 4 sumLaw AcAdd TF32 0 0 1 2))
    | _ => Left (Broken "missing sum reduction")
  Just strictRed <- pure (viewReduction (mkReduction 4 fpContractStrict AcAdd TF32 0 0 1 3))
    | _ => Left (Broken "missing strict reduction")
  Just BySeed <- pure (foldPadding maxRed (Just f64NegInfBits)) | _ => Left (Broken "max must pad with its seed")
  Just (ByIdentity NegativeZero) <- pure (foldPadding sumRed (Just f64NegZeroBits)) | _ => Left (Broken "sum must pad with negative zero")
  Nothing <- pure (foldPadding strictRed (Just f64NegZeroBits)) | _ => Left (Broken "strict sum must not pad")
  traverse id
    [ assertEq "no extra permissions for sum" True (foldArithmetic sumRed.permission == sumLaw)
    , assertEq "combineRights preserves both grants" both (combineRights sumLaw both) ]

checkKernelProvenanceContract : Tested (List String)
checkKernelProvenanceContract = do
  let coulee = ConstructDenseProduct "coulee_qk" (FixedRows 319) 1476 64 PrecF32 RhsNormal fpContractStrict 0
      relaxed = ConstructDenseProduct "relaxed_gemm" (FixedRows 64) 64 32 PrecF16F32 RhsNormal (MkFpContract True True False False False) 0
      rowScale = ConstructRowScale "scale" (FixedRows 16) 32 32 1 0 0x3FF0000000000000
      badExtent = ConstructDenseProduct "bad_ext" (FixedRows 0x8000000000000000) 64 64 PrecF32 RhsNormal fpContractStrict 0
      seeded = \prec => ConstructDenseProduct "seeded" (FixedRows 64) 64 64 prec RhsNormal fpContractStrict 0x3FF0000000000000
      bare = generalKernel (sourceGraph (constructKernel coulee))
  _ <- assertOk "coulee 319x64x1476 strict claimed" (constructClaimed coulee)
  _ <- assertOk "relaxed dense claimed" (constructClaimed relaxed)
  Left (RejectExtent _) <- pure (constructClaimed badExtent) | _ => Left (Broken "extent overflow admitted")
  _ <- assertOk "f32 accumulation preserves a nonzero seed" (constructClaimed (seeded PrecF16F32))
  Left (RejectSeedBits 0x3FF0000000000000) <- pure (constructClaimed (seeded PrecF16)) | _ => Left (Broken "non-zero f16 seed admitted")
  Left _ <- pure (splitKernelSource bare) | _ => Left (Broken "bare generalKernel promoted to constructed")
  traverse id
    [ assertEq "coulee strict on MetalM2" True (kernelOrderMatchesSpec coulee (Grid (ProfMetal MetalM2) ReqElement fpContractStrict))
    , assertEq "coulee strict rejected on relaxed grant" False (kernelOrderMatchesSpec coulee (Grid (ProfMetal MetalM2) ReqElement (MkFpContract True True False False False)))
    , assertEq "dense rejected on warp reduce" False (kernelOrderMatchesSpec coulee (Grid (ProfMetal MetalM2) ReqWarpReduce fpContractStrict))
    , assertEq "rowScale strict accepted" True (kernelOrderMatchesSpec rowScale (Grid (ProfMetal MetalM2) ReqElement fpContractStrict))
    , assertEq "rowScale relaxed rejected" False (kernelOrderMatchesSpec rowScale (Grid (ProfMetal MetalM2) ReqElement (MkFpContract True True False False False)))
    , assertEq "relaxed dense rejected on strict grant" False (kernelOrderMatchesSpec relaxed (Grid (ProfPtx PtxSm86) ReqElement fpContractStrict)) ]

checkGpuBatchAndControls : Tested (List String)
checkGpuBatchAndControls = do
  -- Build two checked functions with IDENTICAL local UOpIds and OPPOSITE
  -- zero candidates (fn 1: rhs-zero -> code 1; fn 2: lhs-zero -> code 2)
  -- using only `UOp.Schedule.Apply` checked constructors.
  let mkAddZeroFn : String -> FnId -> Bool -> FnGraph
      mkAddZeroFn name fid rhsZero =
        { fnId := fid } $ arrayKernel name (FixedRows 4) [(TLArray 1 i32T, Borrow), (TLArray 1 i32T, Unique)] $
          \[inBuf, outBuf], nRows => do
            (r ** ix) <- gridAxis
            let i = ix.counter
            x   <- emitLoad i32T r inBuf i
            z   <- int32 0 r
            add <- if rhsZero then emitAlu AluAdd i32T r [x, z.ref]
                              else emitAlu AluAdd i32T r [z.ref, x]
            st  <- emitStore r outBuf i add
            globalRange rootId r nRows ix [x, st] []
      mkAddOneFn : String -> FnId -> FnGraph
      mkAddOneFn name fid =
        { fnId := fid } $ arrayKernel name (FixedRows 4) [(TLArray 1 i32T, Borrow), (TLArray 1 i32T, Unique)] $
          \[inBuf, outBuf], nRows => do
            (r ** ix) <- gridAxis
            let i = ix.counter
            x   <- emitLoad i32T r inBuf i
            c1  <- int32 1 r
            add <- emitAlu AluAdd i32T r [x, c1.ref]
            st  <- emitStore r outBuf i add
            globalRange rootId r nRows ix [x, st] []
      mkChainFn : String -> FnId -> FnGraph
      mkChainFn name fid =
        { fnId := fid } $ arrayKernel name (FixedRows 4) [(TLArray 1 i32T, Borrow), (TLArray 1 i32T, Unique)] $
          \[inBuf, outBuf], nRows => do
            (r ** ix) <- gridAxis
            let i = ix.counter
            x  <- emitLoad i32T r inBuf i
            z  <- int32 0 r
            a1 <- emitAlu AluAdd i32T r [x, z.ref]
            a2 <- emitAlu AluAdd i32T r [a1, z.ref]
            a3 <- emitAlu AluAdd i32T r [a2, z.ref]
            a4 <- emitAlu AluAdd i32T r [a3, z.ref]
            a5 <- emitAlu AluAdd i32T r [a4, z.ref]
            st <- emitStore r outBuf i a5
            globalRange rootId r nRows ix [x, st] []
      fn1 = mkAddZeroFn "add_zero_rhs" (idAt 1) True
      fn2 = mkAddZeroFn "add_zero_lhs" (idAt 2) False
      fn1Alt = mkAddZeroFn "add_zero_lhs_alt" (idAt 1) False
      fn3 = mkAddOneFn  "add_one_untouched" (idAt 3)
      fnChain = mkChainFn "add_zero_chain5" (idAt 4)
      mod3 = MkUIRModule (idAt 1 ::: [idAt 2, idAt 3]) (boundAt 4) [] [] [fn1, fn2, fn3]
      modAlt = MkUIRModule (idAt 1 ::: [idAt 2]) (boundAt 3) [] [] [fn1Alt, fn2]
      modPair = MkUIRModule (idAt 1 ::: [idAt 2]) (boundAt 3) [] [] [fn1, fn2]
      modChain = MkUIRModule (idAt 4 ::: []) (boundAt 5) [] [] [fnChain]
      batchAdd0 = addZeroBatchGraph 37
      batchUse  = useCountBatchGraph 37
  lnk1 <- assertOk "check fn1" (checkLinked PhPostArrays noImports (kernelModule fn1 []))
  lnk2 <- assertOk "check fn2" (checkLinked PhPostArrays noImports (kernelModule fn2 []))
  lnk1Alt <- assertOk "check fn1Alt" (checkLinked PhPostArrays noImports (kernelModule fn1Alt []))
  modLnk <- assertOk "check 3-fn module" (checkLinked PhPostArrays noImports mod3)
  pairLnk <- assertOk "check 2-fn module" (checkLinked PhPostArrays noImports modPair)
  altLnk <- assertOk "check alt 2-fn module" (checkLinked PhPostArrays noImports modAlt)
  chainLnk <- assertOk "check chain5 module" (checkLinked PhPostArrays noImports modChain)
  _    <- assertOk "check addZeroBatchGraph 37" (checkLinked PhPostArrays noImports (kernelModule batchAdd0 []))
  _    <- assertOk "check useCountBatchGraph 37" (checkLinked PhPostArrays noImports (kernelModule batchUse []))
  let ([(_, kc1)], [(_, kc2)], [(_, kc1Alt)]) = (batchBodies lnk1, batchBodies lnk2, batchBodies lnk1Alt)
        | _ => Left (Broken "expected single checked bodies")
      bodies = [(idAt 1, kc1), (idAt 2, kc2)]
      bodiesAlt = [(idAt 1, kc1Alt), (idAt 2, kc2)]
  batch <- assertOk "extract multi-fn column batch" (extractColumnBatch 42 bodies)
  batchAlt <- assertOk "extract same-rev different-input batch" (extractColumnBatch 42 bodiesAlt)
  batchRev43 <- assertOk "extract equal-size rev43 different-input batch" (extractColumnBatch 43 bodiesAlt)
  modBatch <- assertOk "extract linked 3-fn batch" (extractLinkedColumnBatch 42 modLnk)
  chainBatch <- assertOk "extract linked chain5 batch" (extractLinkedColumnBatch 42 chainLnk)
  let oracle = referenceAddZeroBatch batch
      oracleAlt = referenceAddZeroBatch batchAlt
      oracleRev43 = referenceAddZeroBatch batchRev43
      modOracle = referenceAddZeroBatch modBatch
      chainOracle = referenceAddZeroBatch chainBatch
  [p1, p2] <- pure oracle | _ => Left (Broken ("expected 2 proposals, got " ++ show (length oracle)))
  [a1, a2] <- pure oracleAlt | _ => Left (Broken ("expected 2 alt proposals, got " ++ show (length oracleAlt)))
  [mp1, mp2] <- pure modOracle | _ => Left (Broken ("expected 2 mod proposals, got " ++ show (length modOracle)))
  let planHex = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
      reqHex  = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"
      bldHex  = "cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc"
      job     = expectedAddZeroJob (ProfMetal MetalM2) 1 planHex reqHex bldHex batch
      jobAlt  = expectedAddZeroJob (ProfMetal MetalM2) 1 planHex reqHex bldHex batchAlt
      jobRev43 = expectedAddZeroJob (ProfMetal MetalM2) 1 planHex reqHex bldHex batchRev43
      modJob  = expectedAddZeroJob (ProfMetal MetalM2) 1 planHex reqHex bldHex modBatch
      chainJob = expectedAddZeroJob (ProfMetal MetalM2) 1 planHex reqHex bldHex chainBatch
      rowRange : Nat -> List Nat
      rowRange Z = []
      rowRange (S n) = [0 .. n]
      rawFor : Nat -> Int32
      rawFor r = if r == p1.row then cast p1.candidateBits else if r == p2.row then cast p2.candidateBits else 0
      rawAltFor : Nat -> Int32
      rawAltFor r = if r == a1.row then cast a1.candidateBits else if r == a2.row then cast a2.candidateBits else 0
      rawOk   = map rawFor (rowRange batch.defCount)
      rawAlt  = map rawAltFor (rowRange batchAlt.defCount)
      rawSent = map (\r => if r == p1.row then noWriteSentinel else rawFor r) (rowRange batch.defCount)
      rawBad  = map (\r => if r == p1.row then the Int32 9 else rawFor r) (rowRange batch.defCount)
      modRaw : List Int32
      modRaw  = map (\r => if r == mp1.row then cast mp1.candidateBits else if r == mp2.row then cast mp2.candidateBits else 0)
                    (rowRange modBatch.defCount)
      chainRaw = map (\r => maybe (the Int32 0) (cast . (.candidateBits)) (find (\p => p.row == r) chainOracle))
                     (rowRange chainBatch.defCount)
      completedOk    = observeBatchOutput rawOk
      completedAlt   = observeBatchOutput rawAlt
      completedSent  = observeBatchOutput rawSent
      completedMod   = observeBatchOutput modRaw
      completedChain = observeBatchOutput chainRaw
      obsOk  = MkObservedDispatchReceipt (ProfMetal MetalM2) 1 planHex reqHex bldHex 1 1 10.0 10.5
                 job.h2dBytes job.d2hBytes 1 1 job.inputsHash completedOk.outputsHash
      obsAlt = MkObservedDispatchReceipt (ProfMetal MetalM2) 1 planHex reqHex bldHex 4 1 13.0 13.5
                 jobRev43.h2dBytes jobRev43.d2hBytes 1 1 jobRev43.inputsHash completedAlt.outputsHash
      obsSent : ObservedDispatchReceipt
      obsSent = { outputsHash := completedSent.outputsHash } obsOk
      obsMod = MkObservedDispatchReceipt (ProfMetal MetalM2) 1 planHex reqHex bldHex 2 1 11.0 11.5
                 modJob.h2dBytes modJob.d2hBytes 1 1 modJob.inputsHash completedMod.outputsHash
      obsChain = MkObservedDispatchReceipt (ProfMetal MetalM2) 1 planHex reqHex bldHex 3 1 12.0 12.5
                   chainJob.h2dBytes chainJob.d2hBytes 1 1 chainJob.inputsHash completedChain.outputsHash
      zeroOrd : ObservedDispatchReceipt
      zeroOrd = { dispatchOrdinal := 0 } obsOk
      badTime : ObservedDispatchReceipt
      badTime = { gpuEndSec := 9.0 } obsOk
      badDev : ObservedDispatchReceipt
      badDev = { deviceTarget := ProfPtx PtxSm86 } obsOk
      forgedFn : AddZeroProposal
      forgedFn = { fnId := idAt 2 } p1
      forgedBits : AddZeroProposal
      forgedBits = { candidateBits := 2 } p1
      forgedNode : AddZeroProposal
      forgedNode = { nodeId := idAt 99 } p1
      crossBatch : ColumnBatch
      crossBatch = case Arr.checkIndex (S batch.defCount) p1.row of
        Nothing => batch
        Just fi => { lhsRow := Array.Core.update batch.lhsRow [<fi] (cast p2.row) } batch
      rcptLine = "[receipt] phase=execute target=metal-m2-max registry_id=0x1 plan=" ++ planHex
                   ++ " requests=" ++ reqHex ++ " build=" ++ bldHex
                   ++ " dispatch_ordinal=1 dispatches=1 skipped_empty=0"
                   ++ " gpu_start_s=10.000000 gpu_end_s=10.500000 gpu_ms=500.000 wall_ms=510.000"
                   ++ " h2d=" ++ show job.h2dBytes ++ " d2h=" ++ show job.d2hBytes
                   ++ " allocs=6 compiles=1 outputs=1/1"
                   ++ " inputs_hash=" ++ hex16 job.inputsHash
                   ++ " outputs_hash=" ++ hex16 completedOk.outputsHash
      rcptMissingHash = "[receipt] phase=execute target=metal-m2-max registry_id=0x1 plan=" ++ planHex
                          ++ " requests=" ++ reqHex ++ " build=" ++ bldHex
                          ++ " dispatch_ordinal=1 dispatches=1 skipped_empty=0"
                          ++ " gpu_start_s=10.000000 gpu_end_s=10.500000 gpu_ms=500.000 wall_ms=510.000"
                          ++ " h2d=" ++ show job.h2dBytes ++ " d2h=" ++ show job.d2hBytes
                          ++ " allocs=6 compiles=1 outputs=1/1"
      prepOnlyLine = "[receipt] phase=prepare target=metal-m2-max registry_id=0x1 plan=" ++ planHex
                       ++ " requests=" ++ reqHex ++ " build=" ++ bldHex
                       ++ " dispatch_ordinal=0 dispatches=0 skipped_empty=0"
                       ++ " gpu_start_s=0.000000 gpu_end_s=0.000000 gpu_ms=0.000 wall_ms=1.000"
                       ++ " h2d=0 d2h=0 allocs=6 compiles=1 outputs=0/1"
                       ++ " inputs_hash=0x0000000000000000 outputs_hash=0x0000000000000000"
      zeroDspLine = "[receipt] phase=execute target=metal-m2-max registry_id=0x1 plan=" ++ planHex
                      ++ " requests=" ++ reqHex ++ " build=" ++ bldHex
                      ++ " dispatch_ordinal=1 dispatches=0 skipped_empty=1"
                      ++ " gpu_start_s=10.000000 gpu_end_s=10.500000 gpu_ms=0.000 wall_ms=1.000"
                      ++ " h2d=0 d2h=0 allocs=0 compiles=0 outputs=1/1"
                      ++ " inputs_hash=" ++ hex16 job.inputsHash
                      ++ " outputs_hash=" ++ hex16 completedOk.outputsHash
      prepMeta = preparedBatchMeta (ProfMetal MetalM2) batch
      badPrepMeta = unlines
        [ preparedMetaHeader
        , joinBy "\t" [ show prepMeta.revisionId, show prepMeta.deviceTarget, show prepMeta.rowCount
                      , show prepMeta.h2dBytes, show prepMeta.d2hBytes, hex16 prepMeta.inputsHash
                      , hex16 prepMeta.batchDigest, "ReqElement", "strict", "EXECUTED" ] ]
      sample  = MkCrossoverSample 37 True 100.0 10.0 25000.0 150.0 20.0 10.0 50.0 30.0
  decoded <- assertOk "decode valid add-zero proposals" (decodeProposals batch completedOk.rawSlots)
  decodedAlt <- assertOk "decode alt add-zero proposals" (decodeProposals batchAlt completedAlt.rawSlots)
  modDecoded <- assertOk "decode linked 3-fn proposals" (decodeProposals modBatch completedMod.rawSlots)
  validated <- assertOk "A5 validate multi-fn proposals" (validateProposalsForEditor pairLnk job obsOk completedOk batch decoded)
  modVal <- assertOk "A5 validate linked 3-fn proposals" (validateProposalsForEditor modLnk modJob obsMod completedMod modBatch modDecoded)
  chainVal <- assertOk "A5 validate chain5 proposals" (validateProposalsForEditor chainLnk chainJob obsChain completedChain chainBatch chainOracle)
  (editedMod ** _) <- assertOk "applyValidatedAddZero 3-fn module" (applyValidatedAddZero mod3 modLnk modVal)
  (editedChainMod ** _) <- assertOk "applyValidatedAddZero chain5 module" (applyValidatedAddZero modChain chainLnk chainVal)
  [efn1, efn2, efn3] <- pure editedMod.fns | _ => Left (Broken "expected 3 edited functions")
  [efnChain] <- pure editedChainMod.fns | _ => Left (Broken "expected 1 edited chain function")
  parsedRcpt <- assertOk "parse valid runner receipt" (parseRunnerReceipt (prepOnlyLine ++ "\n" ++ rcptLine ++ "\n"))
  parsedJob <- assertOk "roundtrip expected job TSV" (parseExpectedJobTsv (formatExpectedJobTsv job))
  parsedMeta <- assertOk "roundtrip prepared batch meta TSV" (parsePreparedMetaTsv (formatPreparedMetaTsv prepMeta))
  diffEq <- assertOk "linear merge equal" (compareProposals decoded oracle)
  diffSameRow <- assertOk "linear merge same-row disagreement" (compareProposals [forgedNode, p2] oracle)
  diffOm <- assertOk "linear merge omission" (compareProposals (drop 1 decoded) oracle)
  let chainRoot = map (.survivingOperand) (head' chainOracle)
      chainAllFlat = case validatedForFn chainVal (idAt 4) of
        Nothing => False
        Just c  => c.substCount == 5 && all (\p => lookupFinalSurvivor c p.nodeId == chainRoot) chainOracle
  traverse id
    [ assertEq "two functions keep distinct fnIds and opposite codes" (idAt 1, 1, idAt 2, 2, True) (p1.fnId, p1.candidateBits, p2.fnId, p2.candidateBits, p1.nodeId == p2.nodeId)
    , assertEq "oracle matches decoded multi-fn add-zero batch" oracle decoded
    , assertEq "A5 validated count matches" 2 (validatedCount validated)
    , assertEq "chain5 oracle found all 5 add-zero nodes" 5 (length chainOracle)
    , assertEq "chain5 resolveChainST flattened all 5 survivors directly to x" True chainAllFlat
    , assertEq "checked editor drops 5 chained AluAdds in one pass" (minus (length fnChain.nodes) 5) (length efnChain.nodes)
    , assertEq "checked editor drops 1 AluAdd from fn1" (minus (length fn1.nodes) 1) (length efn1.nodes)
    , assertEq "checked editor drops 1 AluAdd from fn2" (minus (length fn2.nodes) 1) (length efn2.nodes)
    , assertEq "checked editor preserves untouched fn3" (length fn3.nodes) (length efn3.nodes)
    , assertErr "validateProposalsForEditor rejects zero dispatch" (\case BatchMissingDispatch => True; _ => False)
        (validateProposalsForEditor modLnk modJob ({ dispatchOrdinal := 0 } obsMod) completedMod modBatch modDecoded)
    , assertErr "validateProposalsForEditor rejects wrong device" (\case BatchWrongDevice _ _ => True; _ => False)
        (validateProposalsForEditor modLnk modJob ({ deviceTarget := ProfPtx PtxSm86 } obsMod) completedMod modBatch modDecoded)
    , assertErr "validateProposalsForEditor rejects stale revision" (\case BatchStaleRevision 42 41 => True; _ => False)
        (validateProposalsForEditor modLnk modJob obsMod completedMod ({ revisionId := 41 } modBatch) modDecoded)
    , assertErr "validateProposalsForEditor rejects forged candidateBits" (\case BatchInvalidProposal _ _ => True; _ => False)
        (validateProposalsForEditor modLnk modJob obsMod completedMod modBatch [{ candidateBits := 2 } mp1])
    , assertErr "validateProposalsForEditor rejects non-canonical row order" (\case BatchNonCanonicalRow _ _ => True; _ => False)
        (validateProposalsForEditor pairLnk job obsOk completedOk batch [p2, p1])
    , assertEq "zero false positives" [] diffEq.falsePositives
    , assertEq "zero omissions" [] diffEq.omissions
    , assertEq "same-row false positive surfaced" 1 (length diffSameRow.falsePositives)
    , assertEq "same-row omission surfaced" 1 (length diffSameRow.omissions)
    , assertEq "omission surfaced" 1 (length diffOm.omissions)
    , assertErr "linear merge rejects duplicate row" (\case BatchDuplicateRow _ => True; _ => False)
        (compareProposals (forgedNode :: decoded) oracle)
    , assertErr "linear merge rejects non-canonical row order" (\case BatchNonCanonicalRow _ _ => True; _ => False)
        (compareProposals [p2, p1] oracle)
    , "PASS: parsed runner fixture satisfies completion contract" <$ assertOk "parsed runner receipt passes verifyDispatchCompletion" (verifyDispatchCompletion job batch parsedRcpt completedOk)
    , assertErr "runner receipt missing inputs_hash/outputs_hash rejected" (\case BatchMalformedReceipt _ => True; _ => False)
        (parseRunnerReceipt rcptMissingHash)
    , assertErr "prepare-only runner receipt rejected" (\case BatchMissingDispatch => True; _ => False)
        (parseRunnerReceipt prepOnlyLine)
    , assertErr "dispatches=0 runner receipt rejected" (\case BatchMissingDispatch => True; _ => False)
        (parseRunnerReceipt zeroDspLine)
    , assertErr "ambiguous multi-execute runner receipt rejected" (\case BatchMalformedReceipt _ => True; _ => False)
        (parseRunnerReceipt (rcptLine ++ "\n" ++ rcptLine))
    , assertEq "prepared batch meta TSV round-trips revisionId deviceTarget rowCount" (prepMeta.revisionId, prepMeta.deviceTarget, prepMeta.rowCount) (parsedMeta.revisionId, parsedMeta.deviceTarget, parsedMeta.rowCount)
    , assertEq "prepared batch meta TSV round-trips h2dBytes d2hBytes" (prepMeta.h2dBytes, prepMeta.d2hBytes) (parsedMeta.h2dBytes, parsedMeta.d2hBytes)
    , assertEq "prepared batch meta TSV round-trips inputsHash batchDigest" (prepMeta.inputsHash, prepMeta.batchDigest) (parsedMeta.inputsHash, parsedMeta.batchDigest)
    , assertErr "prepared meta TSV rejects EXECUTED status" (\case BatchMalformedJob _ => True; _ => False)
        (parsePreparedMetaTsv badPrepMeta)
    , assertEq "expected job TSV round-trips revisionId deviceTarget registryId" (job.revisionId, job.deviceTarget, job.registryId) (parsedJob.revisionId, parsedJob.deviceTarget, parsedJob.registryId)
    , assertEq "expected job TSV round-trips rowCount h2dBytes d2hBytes" (job.rowCount, job.h2dBytes, job.d2hBytes) (parsedJob.rowCount, parsedJob.h2dBytes, parsedJob.d2hBytes)
    , assertEq "expected job TSV round-trips inputsHash batchDigest" (job.inputsHash, job.batchDigest) (parsedJob.inputsHash, parsedJob.batchDigest)
    , assertEq "expected job TSV round-trips planDigest requestsDigest buildDigest" (job.planDigest, job.requestsDigest, job.buildDigest) (parsedJob.planDigest, parsedJob.requestsDigest, parsedJob.buildDigest)
    , assertErr "malformed job TSV rejected" (\case BatchMalformedJob _ => True; _ => False)
        (parseExpectedJobTsv "bad\theader\n")
    , assertErr "duplicate FnId rejected" (\case BatchDuplicateFn _ => True; _ => False) (extractColumnBatch 42 [(idAt 1, kc1), (idAt 1, kc1)])
    , assertErr "cross-function operand row rejected" (\case BatchCrossFunctionRow _ _ => True; _ => False) (decodeProposals crossBatch rawOk)
    , assertErr "forged fnId rejected" (\case BatchWrongFunction _ _ => True; _ => False) (validateProposalsForEditor pairLnk job obsOk completedOk batch [forgedFn])
    , assertErr "forged candidateBits rejected" (\case BatchInvalidProposal _ _ => True; _ => False) (validateProposalsForEditor pairLnk job obsOk completedOk batch [forgedBits])
    , assertErr "forged nodeId rejected" (\case BatchForgedRow _ => True; _ => False) (validateProposalsForEditor pairLnk job obsOk completedOk batch [forgedNode])
    , assertErr "duplicate row rejected" (\case BatchDuplicateRow _ => True; _ => False) (validateProposalsForEditor pairLnk job obsOk completedOk batch [p1, p1])
    , assertErr "no-write sentinel rejected" (\case BatchSentinelUncleared _ => True; _ => False) (decodeProposals batch rawSent)
    , assertErr "invalid proposal code rejected" (\case BatchInvalidCode _ 9 => True; _ => False) (decodeProposals batch rawBad)
    , "PASS: dispatch fixture satisfies completion contract" <$ assertOk "valid dispatch fixture" (verifyDispatchCompletion job batch obsOk completedOk)
    , assertEq "equal-size different-revision jobs match size" (job.rowCount, job.h2dBytes, job.d2hBytes) (jobRev43.rowCount, jobRev43.h2dBytes, jobRev43.d2hBytes)
    , assertErr "swapped completed output rejected (BatchOutputMismatch)" (\case BatchOutputMismatch _ _ => True; _ => False)
        (verifyDispatchCompletion job batch obsOk completedAlt)
    , assertErr "validateProposalsForEditor rejects swapped completed output" (\case BatchOutputMismatch _ _ => True; _ => False)
        (validateProposalsForEditor pairLnk job obsOk completedAlt batch decodedAlt)
    , assertErr "equal-size diff-rev swapped receipt+output rejected" (\case BatchInputMismatch _ _ => True; _ => False)
        (verifyDispatchCompletion job batch obsAlt completedAlt)
    , assertErr "validateProposalsForEditor rejects equal-size diff-rev swapped receipt+output" (\case BatchInputMismatch _ _ => True; _ => False)
        (validateProposalsForEditor pairLnk job obsAlt completedAlt batch decodedAlt)
    , assertErr "equal-size diff-rev stale revision rejected" (\case BatchStaleRevision 43 42 => True; _ => False)
        (verifyDispatchCompletion jobRev43 batch obsOk completedOk)
    , assertErr "same-rev different-input receipt cross-replay rejected" (\case BatchInputMismatch _ _ => True; _ => False)
        (verifyDispatchCompletion jobAlt batchAlt obsOk completedAlt)
    , assertErr "validateProposalsForEditor rejects cross-replay receipt" (\case BatchInputMismatch _ _ => True; _ => False)
        (validateProposalsForEditor altLnk jobAlt obsOk completedAlt batchAlt oracleAlt)
    , assertErr "wrong rowCount rejected" (\case BatchRowCountMismatch _ _ => True; _ => False)
        (verifyDispatchCompletion job batch obsOk ({ observedRowCount := S batch.defCount } completedOk))
    , assertErr "zero registryId rejected" (\case BatchWrongRegistry _ _ => True; _ => False)
        (verifyDispatchCompletion ({ registryId := 0 } job) batch ({ registryId := 0 } obsOk) completedOk)
    , assertErr "mismatched registryId rejected" (\case BatchWrongRegistry _ _ => True; _ => False)
        (verifyDispatchCompletion job batch ({ registryId := 99 } obsOk) completedOk)
    , assertErr "wrong h2dBytes rejected" (\case BatchTransferBytesMismatch _ _ _ _ => True; _ => False)
        (verifyDispatchCompletion job batch ({ h2dBytes := 0 } obsOk) completedOk)
    , assertErr "wrong d2hBytes rejected" (\case BatchTransferBytesMismatch _ _ _ _ => True; _ => False)
        (verifyDispatchCompletion job batch ({ d2hBytes := 0 } obsOk) completedOk)
    , assertErr "non-64-hex planDigest rejected" (\case BatchBadDigest PlanDigest => True; _ => False)
        (verifyDispatchCompletion ({ planDigest := "abc" } job) batch ({ planDigest := "abc" } obsOk) completedOk)
    , assertErr "mismatched requestsDigest rejected" (\case BatchBadDigest RequestsDigest => True; _ => False)
        (verifyDispatchCompletion job batch ({ requestsDigest := planHex } obsOk) completedOk)
    , assertErr "mismatched buildDigest rejected" (\case BatchBadDigest BuildDigest => True; _ => False)
        (verifyDispatchCompletion job batch ({ buildDigest := planHex } obsOk) completedOk)
    , assertErr "prepared-only zero dispatch rejected" (\case BatchMissingDispatch => True; _ => False) (verifyDispatchCompletion job batch zeroOrd completedOk)
    , assertErr "invalid GPU timestamp rejected" (\case BatchInvalidTimestamps _ _ => True; _ => False) (verifyDispatchCompletion job batch badTime completedOk)
    , assertErr "stale revision rejected" (\case BatchStaleRevision 42 41 => True; _ => False) (verifyDispatchCompletion job ({ revisionId := 41 } batch) obsOk completedOk)
    , assertErr "wrong device rejected" (\case BatchWrongDevice _ _ => True; _ => False) (verifyDispatchCompletion job batch badDev completedOk)
    , assertErr "uncleared sentinel derived from output buffer rejected" (\case BatchSentinelUncleared _ => True; _ => False)
        (verifyDispatchCompletion job batch obsSent completedSent)
    , assertEq "Unicode fα != fβ" False (sanitizeKernelName "fα" == sanitizeKernelName "fβ")
    , assertEq "0 != k_0" False (sanitizeKernelName "0" == sanitizeKernelName "k_0")
    , assertEq "empty != U+000E" False (sanitizeKernelName "" == sanitizeKernelName (singleton (chr 14)))
    , assertEq "empty != idris_kernel" False (sanitizeKernelName "" == sanitizeKernelName "idris_kernel")
    , assertEq "reserved keyword escaped" False (sanitizeKernelName "kernel" == "kernel")
    , assertEq "helper prefix escaped" False (sanitizeKernelName "idris_add" == "idris_add")
    , assertEq "smem prefix escaped" False (sanitizeKernelName "smem_a" == "smem_a")
    , assertEq "WriteOnly refused for ReadWrite kernel" False (accessPermits ParamReadWrite ParamWriteOnly)
    , assertEq "ReadWrite permitted for WriteOnly kernel" True (accessPermits ParamWriteOnly ParamReadWrite)
    , assertEq "Metal refuses W8 SIMD combine" False (tySupportsWarpSimdCombine BackendMetal (TInt W8 Signed))
    , assertEq "Metal permits W16/W32 SIMD combine" True (tySupportsWarpSimdCombine BackendMetal (TInt W16 Signed) && tySupportsWarpSimdCombine BackendMetal (TInt W32 Signed))
    , assertEq "cold single-pass add-zero does not beat CPU" False (gpuBeatsCpu sample)
    , assertEq "add-zero batch graph has odd-extent safe dense rows" 35 (length batchAdd0.nodes)
    , assertEq "use-count growth graph has dense rows" 17 (length batchUse.nodes) ]

export
scheduleSuites : List (Lazy (Tested (List String)))
scheduleSuites =
  [ Delay runLegalityTests, Delay checkBinding, Delay (map (\s => [s]) runPropertySearch)
  , Delay checkApplication, Delay checkArithmetic, Delay checkKernelProvenanceContract
  , Delay checkGpuBatchAndControls ]
