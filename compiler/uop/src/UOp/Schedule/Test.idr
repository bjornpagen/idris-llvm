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
import UOp.Pass.Body
import UOp.Schedule.Spec
import UOp.Schedule.Legality
import UOp.Schedule.Apply
import UOp.Schedule.Search
import UOp.Schedule.Contraction
import UOp.Emit.GpuCommon
import UOp.Emit.GpuBatch
import UOp.Emit.GpuBatch.Oracle
import UOp.Wire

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

-- Every fixture maps four elements. The expression alone varies.
vectorFn : Ty -> String -> FnId -> (RegionId -> UOpId -> BuildM UOpId) -> FnGraph
vectorFn ty name fid expr =
  { fnId := fid } $ arrayKernel name (FixedRows 4) [(TLArray 1 ty, Borrow), (TLArray 1 ty, Unique)] $
    \[inBuf, outBuf], nRows => do
      (r ** ix) <- gridAxis
      x <- emitLoad ty r inBuf ix.counter
      y <- expr r x
      st <- emitStore r outBuf ix.counter y
      globalRange rootId r nRows ix [x, st] []

mkAddZeroFn : String -> FnId -> Bool -> FnGraph
mkAddZeroFn name fid rhsZero = vectorFn i32T name fid $ \r, x => do
  z <- int32 0 r
  if rhsZero then emitAlu AluAdd i32T r [x, z.ref]
             else emitAlu AluAdd i32T r [z.ref, x]

addOneFn : FnGraph
addOneFn = vectorFn i32T "add_one_untouched" (idAt 3) $ \r, x => do
  c <- int32 1 r
  emitAlu AluAdd i32T r [x, c.ref]

mkChainNFn : String -> FnId -> Nat -> FnGraph
mkChainNFn name fid more = vectorFn i32T name fid $ \r, x => do
  z <- int32 0 r
  let buildChain : Nat -> UOpId -> BuildM UOpId
      buildChain Z cur = pure cur
      buildChain (S k) cur = emitAlu AluAdd i32T r [cur, z.ref] >>= buildChain k
  firstAdd <- emitAlu AluAdd i32T r [x, z.ref]
  lastAdd <- buildChain more firstAdd
  -- Exercise multiple uses of the first result as well as a deep chain.
  emitAlu AluAdd i32T r [firstAdd, lastAdd]

planHex, reqHex, bldHex : String
planHex = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
reqHex  = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"
bldHex  = "cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc"

planHexAlt, reqHexAlt, bldHexAlt, testDst : String
planHexAlt = "1111111111111111111111111111111111111111111111111111111111111111"
reqHexAlt  = "2222222222222222222222222222222222222222222222222222222222222222"
bldHexAlt  = "3333333333333333333333333333333333333333333333333333333333333333"
testDst    = "/tmp/add_zero_out.uirm"

mkPlanPin :
  GpuProfileId -> FpContract -> String -> String -> String ->
  Nat -> Nat -> String -> Tested InstalledPlanPin
mkPlanPin prof grant pHex rHex bHex dispatches rowCount dst =
  assertOk "verifyInstalledPlanPin"
    (verifyInstalledPlanPin prof grant pHex rHex bHex dispatches rowCount
       (expectedAddZeroH2dBytes rowCount) (expectedAddZeroD2hBytes rowCount) dst)

mkExecReceipt :
  GpuProfileId -> FpContract -> Bits64 -> String -> String -> String ->
  Nat -> Nat -> Nat -> Double -> Double -> Nat -> Nat -> Bits64 -> Bits64 -> String
mkExecReceipt tgt grant reg pHex rHex bHex ord dsp skip stSec enSec h2d d2h inH outH =
  "[receipt] phase=execute target=" ++ show tgt
    ++ " registry_id=" ++ hex16 reg
    ++ " plan=" ++ pHex ++ " requests=" ++ rHex ++ " build=" ++ bHex
    ++ " grant=" ++ show (fpCode grant)
    ++ " dispatch_ordinal=" ++ show ord
    ++ " dispatches=" ++ show dsp
    ++ " skipped_empty=" ++ show skip
    ++ " gpu_start_s=" ++ show stSec ++ " gpu_end_s=" ++ show enSec
    ++ " compile_ms=0.100 h2d_ms=0.200 gpu_ms=500.000 d2h_ms=0.300 wall_ms=510.000"
    ++ " h2d=" ++ show h2d ++ " d2h=" ++ show d2h
    ++ " allocs=6 compiles=1 outputs=1/1"
    ++ " inputs_hash=" ++ hex16 inH
    ++ " outputs_hash=" ++ hex16 outH

mkPrepReceipt :
  GpuProfileId -> FpContract -> Bits64 -> String -> String -> String ->
  Nat -> Nat -> Nat -> Nat -> Nat -> Bits64 -> Bits64 -> String
mkPrepReceipt tgt grant reg pHex rHex bHex ord dsp skip h2d d2h inH outH =
  "[receipt] phase=prepare target=" ++ show tgt
    ++ " registry_id=" ++ hex16 reg
    ++ " plan=" ++ pHex ++ " requests=" ++ rHex ++ " build=" ++ bHex
    ++ " grant=" ++ show (fpCode grant)
    ++ " dispatch_ordinal=" ++ show ord
    ++ " dispatches=" ++ show dsp
    ++ " skipped_empty=" ++ show skip
    ++ " gpu_start_s=0.000000 gpu_end_s=0.000000"
    ++ " compile_ms=0.100 h2d_ms=0.000 gpu_ms=0.000 d2h_ms=0.000 wall_ms=1.000"
    ++ " h2d=" ++ show h2d ++ " d2h=" ++ show d2h
    ++ " allocs=6 compiles=1 outputs=0/1"
    ++ " inputs_hash=" ++ hex16 inH
    ++ " outputs_hash=" ++ hex16 outH

rowRange : Nat -> List Nat
rowRange Z = []
rowRange (S n) = [0 .. n]

toTuple : AddZeroProposal -> (FnId, UOpId, UOpId, Bits32)
toTuple p = (p.fnId, p.nodeId, p.survivingOperand, p.candidateBits)

-- Keep each completion, proof and revision indexed by the same input and plan.
record BatchTrial where
  constructor Trial
  source : UIRModule
  link : LinkedProof PhPostArrays UOp.ExtSym.noImports source
  cols : ColumnBatch 42 source
  planPin : InstalledPlanPin
  expected : ExpectedDispatchJob planPin 42 source
  observed : ObservedDispatchReceipt
  output : CompletedBatchOutput
  completion : CheckedCompletion planPin 42 (planProfile planPin) source cols
  edit : ValidatedAddZeroBatch UOp.ExtSym.noImports 42 (planProfile planPin) source

trial : String -> Nat -> UIRModule -> Tested BatchTrial
trial label ord source = do
  lp <- assertOk (label ++ " link") (checkLinked PhPostArrays noImports source)
  cols <- assertOk (label ++ " extract") (extractLinkedColumnBatch 42 lp)
  slots <- evalAddZeroKernel cols
  pin <- mkPlanPin (ProfMetal MetalM2) fpContractStrict planHex reqHex bldHex 1 (batchDefCount cols) testDst
  job <- assertOk (label ++ " job") (expectedAddZeroJob pin 1 ord cols)
  let completed = observeBatchOutput slots
  obs <- assertOk (label ++ " receipt")
           (parseRunnerReceipt (mkExecReceipt (ProfMetal MetalM2) fpContractStrict 1 planHex reqHex bldHex
                                  ord 1 0 10.0 10.5 (planH2dBytes pin) (planD2hBytes pin)
                                  (jobInputsHash job) (completedOutputsHash completed)))
  checked <- assertOk (label ++ " complete") (checkCompletion job cols obs completed)
  let decoded = checkedProposals checked
  expect (label ++ " column oracle") (referenceAddZeroBatch cols) decoded
  expect (label ++ " graph oracle") (referenceModuleAddZero lp) (map toTuple decoded)
  edit <- assertOk (label ++ " validate") (validateProposalsForEditor source lp checked)
  pure (Trial source lp cols pin job obs completed checked edit)

edited : BatchTrial -> List FnGraph
edited t = let (change ** _) = applyValidatedAddZero t.edit in (revisedModule t.source change).fns

singleEdit : BatchTrial -> Tested FnGraph
singleEdit t = case edited t of
  [fg] => Right fg
  _ => Left (Broken "expected a single edited function")

forgedTrial : (t : BatchTrial) -> List Int32 ->
              Tested (CheckedCompletion t.planPin 42 (planProfile t.planPin) t.source t.cols)
forgedTrial t raws = do
  let pin = t.planPin
      job = t.expected
      output = observeBatchOutput raws
  obs <- assertOk "forged receipt"
           (parseRunnerReceipt (mkExecReceipt (planProfile pin) (planGrant pin) (jobRegistryId job)
                                  (planPlanDigest pin) (planRequestsDigest pin) (planBuildDigest pin)
                                  (jobExpectedOrdinal job) 1 0 10.0 10.5
                                  (planH2dBytes pin) (planD2hBytes pin)
                                  (jobInputsHash job) (completedOutputsHash output)))
  assertOk "forgery decodes structurally" (checkCompletion job t.cols obs output)

compareI32 : String -> FnGraph -> FnGraph -> Tested String
compareI32 label before after = do
  x <- run before
  y <- run after
  assertEq ("eval equivalence " ++ label ++ " A/B") x y
  where
    run : FnGraph -> Tested (List Integer, List Integer)
    run fn = [| MkPair (evalI32ArrayKernel fn [0, 1, -2147483648, 2147483647])
                       (evalI32ArrayKernel fn [-1, 42, -42, 7]) |]

checkMulti : Tested (List String)
checkMulti = do
  let fn1 = mkAddZeroFn "add_zero_rhs" (idAt 1) True
      fn2 = mkAddZeroFn "add_zero_lhs" (idAt 2) False
  let fn3 = addOneFn
  let mod3 = MkUIRModule (idAt 1 ::: [idAt 2, idAt 3]) (boundAt 4) [] [] [fn1, fn2, fn3]
  let modEmpty = MkUIRModule (idAt 3 ::: []) (boundAt 4) [] [] [fn3]
  m3 <- trial "3-fn" 2 mod3
  e <- trial "empty" 5 modEmpty
  let modAcc = validatedAccounting m3.edit
      emptyAcc = validatedAccounting e.edit
      modBodyRev = validatedRevision m3.edit
      emptyBodyRev = validatedRevision e.edit
  [efn1, efn2, efn3] <- pure (edited m3) | _ => Left (Broken "expected 3 edited functions")
  efnEmpty <- singleEdit e
  let i32VecA : List Integer = [0, 1, -2147483648, 2147483647]
  ev1BeforeA <- evalI32ArrayKernel fn1 i32VecA
  ev3BeforeA <- evalI32ArrayKernel fn3 i32VecA
  traverse id
    [ assertEq "independent graph oracle matches 3-fn batch" 2 (length (checkedProposals m3.completion))
    , assertEq "independent graph oracle matches empty-result batch" [] (checkedProposals e.completion)
    , assertEq "valid empty result yields 0 proposals and preserves function" (0, length fn3.nodes) ((validatedAccounting e.edit).inputEdges, length efnEmpty.nodes)
    , assertEq "mod3 accounting separates edges, visits, rebuilds, untouched, pending, and node delta"
        (the (List Nat) [2, 2, 2, 1, 2, minus modAcc.inputNodeCount 2])
        [modAcc.inputEdges, modAcc.editMetrics.inputEdgeVisits, modAcc.editMetrics.bodyRebuilds, modAcc.untouchedBodies, length modBodyRev.pending, modAcc.outputNodeCount]
    , assertEq "modEmpty accounting records 0 edges, 0 visits, 0 rebuilds, 1 untouched, 0 pending"
        (the (List Nat) [0, 0, 0, 1, 0, emptyAcc.inputNodeCount])
        [emptyAcc.inputEdges, emptyAcc.editMetrics.inputEdgeVisits, emptyAcc.editMetrics.bodyRebuilds, emptyAcc.untouchedBodies, length emptyBodyRev.pending, emptyAcc.outputNodeCount]
    , compareI32 "fn1" fn1 efn1
    , compareI32 "fn2" fn2 efn2
    , compareI32 "fn3" fn3 efn3
    , assertEq "eval negative oracle: fn3 differs from fn1 on i32VecA" False (ev3BeforeA == ev1BeforeA)
    , assertEq "BodyLaw editor drops 1 AluAdd from fn1" (minus (length fn1.nodes) 1) (length efn1.nodes)
    , assertEq "BodyLaw editor drops 1 AluAdd from fn2" (minus (length fn2.nodes) 1) (length efn2.nodes)
    , assertEq "BodyLaw editor preserves untouched fn3" (length fn3.nodes) (length efn3.nodes) ]

checkTypes : Tested (List String)
checkTypes = do
  let fnFloat = vectorFn TF64 "fadd_zero_unsafe" (idAt 5) $ \r, x => do
        z <- emitFloatBits TF64 f64PosZeroBits r
        emitAlu AluFAdd TF64 r [x, z]
      fnU32 = vectorFn (TInt W32 Unsigned) "add_zero_u32" (idAt 6) $ \r, x => do
        z <- emitU32 0 r
        emitAlu AluAdd (TInt W32 Unsigned) r [x, z]
  let modFloat = MkUIRModule (idAt 5 ::: []) (boundAt 6) [] [] [fnFloat]
      modU32 = MkUIRModule (idAt 6 ::: []) (boundAt 7) [] [] [fnU32]
      u32Vec  : List Integer = [0, 1, 2147483647, 4294967295]
      f64Vec  : List Bits64  = [f64NegZeroBits, f64PosZeroBits, 0x3FF0000000000000, 0xBFF0000000000000]
  f <- trial "float" 6 modFloat
  u <- trial "unsigned" 7 modU32
  efnU32 <- singleEdit u
  -- Forge just the actual floating add's slot. Other nodes and arguments
  -- must stay untouched so the completion reaches the semantic validator.
  [add] <- pure (filter (\n => n.instr == InstAlu AluFAdd) fnFloat.nodes)
    | _ => Left (Broken "expected a single floating add")
  let slot : Nat -> Int32
      slot r = case vecAt r (batchRowMeta f.cols) of
        Just row => if row.defId == add.nodeId then 1 else 0
        Nothing => 0
  forgedFloat <- forgedTrial f (map slot (rowRange (batchDefCount f.cols)))
  [p] <- pure (checkedProposals forgedFloat) | _ => Left (Broken "expected one forged floating add")
  expect "forged slot selects the floating add" add.nodeId p.nodeId
  evU32Before  <- evalU32ArrayKernel fnU32 u32Vec
  evU32After   <- evalU32ArrayKernel efnU32 u32Vec
  evFloatOut   <- evalF64ArrayKernel fnFloat f64Vec
  floatSlot0   <- maybe (Left (Broken "missing float output slot 0")) Right (head' evFloatOut)
  traverse id
    [ assertEq "float fadd +0.0 produces 0 proposals across column and graph oracles" ([], 0) ((checkedProposals f.completion), (validatedAccounting f.edit).inputEdges)
    , assertEq "independent graph oracle matches u32 add-zero batch" 1 (length (checkedProposals u.completion))
    , assertEq "u32 BodyLaw editor drops 1 unsigned AluAdd" (minus (length fnU32.nodes) 1) (length efnU32.nodes)
    , assertEq "eval equivalence fnU32" evU32Before evU32After
    , assertEq "eval TF64 -0.0 + +0.0 yields +0.0 (not -0.0)" (f64PosZeroBits, False) (floatSlot0, floatSlot0 == f64NegZeroBits)
    , assertErr "forged float fadd proposal rejected by CheckedBody issuer" (\case BatchVerify _ => True; _ => False)
        (validateProposalsForEditor f.source f.link forgedFloat) ]

checkParallel : Tested (List String)
checkParallel = do
  let fnPar = vectorFn i32T "add_zero_parallel" (idAt 7) $ \r, x => do
        z <- int32 0 r
        u <- emitAlu AluAdd i32T r [x, z.ref]
        v <- emitAlu AluAdd i32T r [x, z.ref]
        emitAlu AluAdd i32T r [u, v]
  let modPar = MkUIRModule (idAt 7 ::: []) (boundAt 8) [] [] [fnPar]
  t <- trial "parallel" 8 modPar
  Just cbPar <- pure (linkedBody t.link (idAt 7)) | Nothing => Left (Broken "missing checked parallel body")
  efnPar <- singleEdit t
  let parDecoded = checkedProposals t.completion
  [parU, parV] <- pure (checkedProposals t.completion) | _ => Left (Broken ("expected 2 parallel proposals, got " ++ show (length (checkedProposals t.completion))))
  let parUId = parU.nodeId
      parVId = parV.nodeId
      parXId = parU.survivingOperand
      parReqValid   = [MkAddZeroRequest parUId parXId, MkAddZeroRequest parVId parXId]
      parReqStale1  = [MkAddZeroRequest parUId parXId, MkAddZeroRequest parVId parUId]
      parReqStale2  = [MkAddZeroRequest parVId parUId, MkAddZeroRequest parUId parXId]
      parWrongSideRaw = map (\r => if r == parV.row then the Int32 2 else if r == parU.row then the Int32 1 else 0)
                            (rowRange (batchDefCount t.cols))
  checkedParWrong <- forgedTrial t parWrongSideRaw
  parIssuerOk <- assertOk "admitAddZeroBatch parallel valid [(u,x),(v,x)]" (admitAddZeroBatch cbPar parReqValid)
  (parEditRev ** _) <- assertOk "editAddZeroBatch parallel valid [(u,x),(v,x)]" (editAddZeroBatch PhPostArrays t.source t.link (\_ => parReqValid))
  let parSumRewritten = any (\nd => nd.instr == InstAlu AluAdd && nd.src == [parXId, parXId]) efnPar.nodes
      parIssuerSumRewritten = any (\nd => nd.instr == InstAlu AluAdd && nd.src == [parXId, parXId]) parIssuerOk.after.nodes
      parEditSumRewritten = case parEditRev.bodies of
        [fg] => any (\nd => nd.instr == InstAlu AluAdd && nd.src == [parXId, parXId]) fg.nodes
        _    => False
  traverse id
    [ compareI32 "fnPar" fnPar efnPar
    , assertEq "parallel both u and v add x" (parXId, parXId) (parU.survivingOperand, parV.survivingOperand)
    , assertEq "parallel GPU raw pairs match [(u,x),(v,x)]" [(parUId, parXId), (parVId, parXId)] (map (\p => (p.nodeId, p.survivingOperand)) parDecoded)
    , assertEq "parallel single-pass issuer and GPU editor rewrite s to [x,x]" (True, True, True) (parIssuerSumRewritten, parEditSumRewritten, parSumRewritten)
    , assertEq "parallel editor drops 2 nodes" (minus (length fnPar.nodes) 2) (length efnPar.nodes)
    , assertErr "admitAddZeroBatch rejects parallel stale [(u,x),(v,u)]" (const True) (admitAddZeroBatch cbPar parReqStale1)
    , assertErr "admitAddZeroBatch rejects parallel stale [(v,u),(u,x)]" (const True) (admitAddZeroBatch cbPar parReqStale2)
    , assertErr "editAddZeroBatch rejects parallel stale [(u,x),(v,u)]" (const True) (editAddZeroBatch PhPostArrays t.source t.link (\_ => parReqStale1))
    , assertErr "editAddZeroBatch rejects parallel stale [(v,u),(u,x)]" (const True) (editAddZeroBatch PhPostArrays t.source t.link (\_ => parReqStale2))
    , assertErr "GPU validator rejects parallel wrong-side slot" (\case BatchVerify _ => True; _ => False)
        (validateProposalsForEditor t.source t.link checkedParWrong) ]

checkChain2 : Tested (List String)
checkChain2 = do
  let fnChain2 = vectorFn i32T "add_zero_chain2" (idAt 8) $ \r, x => do
        z <- int32 0 r
        u <- emitAlu AluAdd i32T r [x, z.ref]
        emitAlu AluAdd i32T r [u, z.ref]
  let modChain2 = MkUIRModule (idAt 8 ::: []) (boundAt 9) [] [] [fnChain2]
  t <- trial "chain2" 9 modChain2
  Just cbChain2 <- pure (linkedBody t.link (idAt 8)) | Nothing => Left (Broken "missing checked chain2 body")
  efnChain2 <- singleEdit t
  let chain2Decoded = checkedProposals t.completion
  [c2U, c2V] <- pure (checkedProposals t.completion) | _ => Left (Broken ("expected 2 chain2 proposals, got " ++ show (length (checkedProposals t.completion))))
  let c2UId  = c2U.nodeId
      c2VId  = c2V.nodeId
      c2XId  = c2U.survivingOperand
      c2ReqFwd      = [MkAddZeroRequest c2UId c2XId, MkAddZeroRequest c2VId c2UId]
      c2ReqRev      = [MkAddZeroRequest c2VId c2UId, MkAddZeroRequest c2UId c2XId]
      c2ReqPrem1    = [MkAddZeroRequest c2VId c2XId]
      c2ReqPrem2    = [MkAddZeroRequest c2UId c2XId, MkAddZeroRequest c2VId c2XId]
  c2IssuerFwd <- assertOk "admitAddZeroBatch chain2 raw forward [(u,x),(v,u)]" (admitAddZeroBatch cbChain2 c2ReqFwd)
  c2IssuerRev <- assertOk "admitAddZeroBatch chain2 raw reversed [(v,u),(u,x)]" (admitAddZeroBatch cbChain2 c2ReqRev)
  (c2EditFwd ** _) <- assertOk "editAddZeroBatch chain2 raw forward" (editAddZeroBatch PhPostArrays t.source t.link (\_ => c2ReqFwd))
  (c2EditRev ** _) <- assertOk "editAddZeroBatch chain2 raw reversed" (editAddZeroBatch PhPostArrays t.source t.link (\_ => c2ReqRev))
  let chain2StoreRewritten = any (\nd => nd.instr == InstStore && elem c2XId nd.src) efnChain2.nodes
      chain2NoUV = all (\nd => nd.nodeId /= c2UId && nd.nodeId /= c2VId) efnChain2.nodes
  traverse id
    [ compareI32 "fnChain2" fnChain2 efnChain2
    , assertEq "chain2 raw GPU pairs preserve [(u,x),(v,u)] (not premature (v,x))" [(c2UId, c2XId), (c2VId, c2UId)] (map (\p => (p.nodeId, p.survivingOperand)) chain2Decoded)
    , assertEq "chain2 issuer forward and reversed produce identical node list" True (c2IssuerFwd.after.nodes == c2IssuerRev.after.nodes)
    , assertEq "chain2 editAddZeroBatch forward and reversed produce identical bodies" True (c2EditFwd.bodies == c2EditRev.bodies)
    , assertEq "chain2 GPU editor drops u and v and rewrites store operand to x" (minus (length fnChain2.nodes) 2, True, True) (length efnChain2.nodes, chain2NoUV, chain2StoreRewritten)
    , assertErr "admitAddZeroBatch rejects chain2 premature [(v,x)]" (const True) (admitAddZeroBatch cbChain2 c2ReqPrem1)
    , assertErr "admitAddZeroBatch rejects chain2 premature [(u,x),(v,x)]" (const True) (admitAddZeroBatch cbChain2 c2ReqPrem2)
    , assertErr "editAddZeroBatch rejects chain2 premature [(v,x)]" (const True) (editAddZeroBatch PhPostArrays t.source t.link (\_ => c2ReqPrem1))
    , assertErr "editAddZeroBatch rejects chain2 premature [(u,x),(v,x)]" (const True) (editAddZeroBatch PhPostArrays t.source t.link (\_ => c2ReqPrem2)) ]

checkChains : Tested (List String)
checkChains = do
  let fnChain = mkChainNFn "add_zero_chain5" (idAt 4) 4
      fnChain16 = mkChainNFn "add_zero_chain16" (idAt 9) 15
  let modChain = MkUIRModule (idAt 4 ::: []) (boundAt 5) [] [] [fnChain]
      modChain16 = MkUIRModule (idAt 9 ::: []) (boundAt 10) [] [] [fnChain16]
  t5 <- trial "chain5" 3 modChain
  t16 <- trial "chain16" 10 modChain16
  let chainOracle = referenceAddZeroBatch t5.cols
      chain16Oracle = referenceAddZeroBatch t16.cols
      chain16Decoded = checkedProposals t16.completion
      chainAcc = validatedAccounting t5.edit
      chain16Acc = validatedAccounting t16.edit
      chainBodyRev = validatedRevision t5.edit
      chain16BodyRev = validatedRevision t16.edit
  efnChain <- singleEdit t5
  efnChain16 <- singleEdit t16
  [chHead] <- pure (take 1 chainOracle) | _ => Left (Broken "expected non-empty chain5 proposals")
  [ch16Head] <- pure (take 1 chain16Oracle) | _ => Left (Broken "expected non-empty chain16 proposals")
  let chXId  = chHead.survivingOperand
      ch16XId = ch16Head.survivingOperand
      ch16ReqFwd    = map (\p => MkAddZeroRequest p.nodeId p.survivingOperand) chain16Decoded
      ch16ReqRev    = reverse ch16ReqFwd
  (ch16CpuFwd ** _) <- assertOk "editAddZeroBatch chain16 raw forward" (editAddZeroBatch PhPostArrays t16.source t16.link (\_ => ch16ReqFwd))
  (ch16CpuRev ** _) <- assertOk "editAddZeroBatch chain16 raw reversed" (editAddZeroBatch PhPostArrays t16.source t16.link (\_ => ch16ReqRev))
  let chain5SumRewritten = any (\nd => nd.instr == InstAlu AluAdd && nd.src == [chXId, chXId]) efnChain.nodes
      chain16SumRewritten = any (\nd => nd.instr == InstAlu AluAdd && nd.src == [ch16XId, ch16XId]) efnChain16.nodes
  traverse id
    [ compareI32 "fnChain5" fnChain efnChain
    , compareI32 "fnChain16" fnChain16 efnChain16
    , assertEq "independent graph oracle matches chain5 batch" 5 (length (checkedProposals t5.completion))
    , assertEq "chain5 oracle found all 5 add-zero nodes" 5 (length chainOracle)
    , assertEq "chain5 single-pass LawAddZeroBatch rewrites both a1 and a5 directly to x" True chain5SumRewritten
    , assertEq "chain16 oracle and graph oracle agree" 16 (length (checkedProposals t16.completion))
    , assertEq "chain16 single-pass edit rewrites both firstAdd and lastAdd directly to x" True chain16SumRewritten
    , assertEq "chain16 GPU vs CPU forward vs reversed bodies identical" (True, True) (ch16CpuFwd.bodies == chain16BodyRev.bodies, ch16CpuFwd.bodies == ch16CpuRev.bodies)
    , assertEq "chain5 accounting records 5 edges, 5 visits, 1 rebuild, 0 untouched, 1 pending"
        (the (List Nat) [5, 5, 1, 0, 1, minus chainAcc.inputNodeCount 5])
        [chainAcc.inputEdges, chainAcc.editMetrics.inputEdgeVisits, chainAcc.editMetrics.bodyRebuilds, chainAcc.untouchedBodies, length chainBodyRev.pending, chainAcc.outputNodeCount]
    , assertEq "chain16 accounting records 16 edges, 16 visits (never quadratic 136), 1 rebuild, 0 untouched, 1 pending"
        (the (List Nat) [16, 16, 1, 0, 1, 1, 1, minus chain16Acc.inputNodeCount 16])
        [chain16Acc.inputEdges, chain16Acc.editMetrics.inputEdgeVisits, chain16Acc.editMetrics.bodyRebuilds, chain16Acc.untouchedBodies, length chain16BodyRev.pending, length ch16CpuFwd.pending, length ch16CpuRev.pending, chain16Acc.outputNodeCount]
    , assertEq "BodyLaw editor drops 5 chained AluAdds in one pass" (minus (length fnChain.nodes) 5) (length efnChain.nodes) ]

receiptChecks : BatchTrial -> Tested (List String)
receiptChecks t = do
  let pin = t.planPin
      job = t.expected
      batch = t.cols
      completedOk = t.output
      outH = completedOutputsHash completedOk
      h2d = planH2dBytes pin
      d2h = planD2hBytes pin
      inH = jobInputsHash job
      rcptLine = mkExecReceipt (ProfMetal MetalM2) fpContractStrict 1 planHex reqHex bldHex
                   (jobExpectedOrdinal job) 1 0 10.0 10.5 h2d d2h inH outH
      rcptMissingHash = "[receipt] phase=execute target=metal-m2-max registry_id=0x1 plan=" ++ planHex
                          ++ " requests=" ++ reqHex ++ " build=" ++ bldHex
                          ++ " grant=0 dispatch_ordinal=1 dispatches=1 skipped_empty=0"
                          ++ " gpu_start_s=10.000000 gpu_end_s=10.500000"
                          ++ " compile_ms=0.100 h2d_ms=0.200 gpu_ms=500.000 d2h_ms=0.300 wall_ms=510.000"
                          ++ " h2d=" ++ show h2d ++ " d2h=" ++ show d2h
                          ++ " allocs=6 compiles=1 outputs=1/1"
      rcptUnknownKey = rcptLine ++ " extra=1"
      prepOnlyLine = mkPrepReceipt (ProfMetal MetalM2) fpContractStrict 1 planHex reqHex bldHex 0 0 0 0 0 0 0
      stalePrepBuild = mkPrepReceipt (ProfMetal MetalM2) fpContractStrict 1 planHex reqHex planHex 0 0 0 0 0 0 0
      badPrepOrd = mkPrepReceipt (ProfMetal MetalM2) fpContractStrict 1 planHex reqHex bldHex 1 0 0 0 0 0 0
      badPrepH2d = mkPrepReceipt (ProfMetal MetalM2) fpContractStrict 1 planHex reqHex bldHex 0 0 0 4 0 0 0
      badPrepGrant = mkPrepReceipt (ProfMetal MetalM2) (MkFpContract True True False False False) 1 planHex reqHex bldHex 0 0 0 0 0 0 0
      zeroDspLine = mkExecReceipt (ProfMetal MetalM2) fpContractStrict 1 planHex reqHex bldHex 1 0 1 10.0 10.5 0 0 inH outH
      twoDspLine = mkExecReceipt (ProfMetal MetalM2) fpContractStrict 1 planHex reqHex bldHex 1 2 0 10.0 10.5 h2d d2h inH outH
      skipLine = mkExecReceipt (ProfMetal MetalM2) fpContractStrict 1 planHex reqHex bldHex 1 1 1 10.0 10.5 h2d d2h inH outH
      jobText : Nat -> Bits64 -> Bits64 -> String -> String
      jobText rows inputs digest status = unlines
        [ expectedJobHeader
        , joinBy "\t" [ show (jobRevisionId job), show (planProfile pin), show (fpCode (planGrant pin))
                      , hex16 (jobRegistryId job), show (jobExpectedOrdinal job), show (planDispatches pin)
                      , planPlanDigest pin, planRequestsDigest pin, planBuildDigest pin
                      , show rows, show h2d, show d2h
                      , hex16 inputs, hex16 digest, planDestination pin, status ] ]
      n = planRowCount pin
      dig = jobBatchDigest job
      badJobExecuted = jobText n inH dig "EXECUTED"
      badJobRows = jobText (S n) inH dig "PREPARED_UNRUN"
  parsedRcpt <- assertOk "parse valid runner receipt" (parseRunnerReceipt (prepOnlyLine ++ "\n" ++ rcptLine ++ "\n"))
  parsedTwo <- assertOk "parse dispatches=2 receipt" (parseRunnerReceipt twoDspLine)
  parsedSkip <- assertOk "parse skipped_empty=1 receipt" (parseRunnerReceipt skipLine)
  parsedJob <- assertOk "roundtrip bound expected job TSV" (parseBoundExpectedJobTsv t.planPin batch (formatExpectedJobTsv job))
  pinOtherDevice <- mkPlanPin (ProfMetal (MetalFamily Apple10)) fpContractStrict planHex reqHex bldHex 1 n testDst
  pinOtherDst <- mkPlanPin (ProfMetal MetalM2) fpContractStrict planHex reqHex bldHex 1 (batchDefCount batch) "/tmp/other.uirm"
  traverse id
    [ assertErr "stale prepare/execute build digest rejected" (\case BatchMalformedReceipt _ => True; _ => False)
        (parseRunnerReceipt (stalePrepBuild ++ "\n" ++ rcptLine ++ "\n"))
    , assertErr "prepare line with ord=1 rejected" (\case BatchMalformedReceipt _ => True; _ => False)
        (parseRunnerReceipt (badPrepOrd ++ "\n" ++ rcptLine ++ "\n"))
    , assertErr "prepare line with h2d=4 rejected" (\case BatchMalformedReceipt _ => True; _ => False)
        (parseRunnerReceipt (badPrepH2d ++ "\n" ++ rcptLine ++ "\n"))
    , assertErr "prepare line with wrong grant rejected" (\case BatchMalformedReceipt _ => True; _ => False)
        (parseRunnerReceipt (badPrepGrant ++ "\n" ++ rcptLine ++ "\n"))
    , assertErr "unknown receipt key rejected" (\case BatchMalformedReceipt _ => True; _ => False)
        (parseRunnerReceipt rcptUnknownKey)
    , assertErr "PREPARED_UNRUN banner with valid execute rejected" (\case BatchMissingDispatch => True; _ => False)
        (parseRunnerReceipt ("PREPARED_UNRUN\n" ++ rcptLine ++ "\n"))
    , "PASS: parsed runner fixture satisfies completion contract" <$ assertOk "parsed runner receipt passes checkCompletion" (checkCompletion job batch parsedRcpt completedOk)
    , assertErr "dispatches=2 rejected against expected 1" (\case BatchWrongDispatchCount 1 2 => True; _ => False)
        (checkCompletion job batch parsedTwo completedOk)
    , assertErr "skipped_empty=1 rejected even with dispatches=1" (\case BatchWrongDispatchCount 1 1 => True; _ => False)
        (checkCompletion job batch parsedSkip completedOk)
    , assertErr "runner receipt missing inputs_hash/outputs_hash rejected" (\case BatchMalformedReceipt _ => True; _ => False)
        (parseRunnerReceipt rcptMissingHash)
    , assertErr "prepare-only runner receipt rejected" (\case BatchMissingDispatch => True; _ => False)
        (parseRunnerReceipt prepOnlyLine)
    , assertErr "dispatches=0 runner receipt rejected" (\case BatchMissingDispatch => True; _ => False)
        (parseRunnerReceipt zeroDspLine)
    , assertErr "ambiguous multi-execute runner receipt rejected" (\case BatchMalformedReceipt _ => True; _ => False)
        (parseRunnerReceipt (rcptLine ++ "\n" ++ rcptLine))
    , assertErr "bound job TSV rejects EXECUTED status" (\case BatchMalformedJob _ => True; _ => False)
        (parseBoundExpectedJobTsv pin batch badJobExecuted)
    , assertErr "bound job TSV rejects row_count N+1" (\case BatchRowCountMismatch _ _ => True; _ => False)
        (parseBoundExpectedJobTsv pin batch badJobRows)
    , assertErr "bound job TSV rejects M2 against the Apple10 pin"
        (\case BatchWrongDevice (ProfMetal (MetalFamily Apple10)) (ProfMetal MetalM2) => True; _ => False)
        (parseBoundExpectedJobTsv pinOtherDevice batch (formatExpectedJobTsv job))
    , assertErr "bound job TSV rejects changed destination" (\case BatchWrongDestination _ _ => True; _ => False)
        (parseBoundExpectedJobTsv pinOtherDst batch (formatExpectedJobTsv job))
    , assertErr "verifyInstalledPlanPin rejects rowCount 0" (\case BatchRowCountMismatch 1 0 => True; _ => False)
        (verifyInstalledPlanPin (ProfMetal MetalM2) fpContractStrict planHex reqHex bldHex 1 0 (expectedAddZeroH2dBytes 0) 0 testDst)
    , assertErr "verifyInstalledPlanPin rejects relaxed grant" (\case BatchWrongGrant _ _ => True; _ => False)
        (verifyInstalledPlanPin (ProfMetal MetalM2) (MkFpContract True True False False False) planHex reqHex bldHex 1 1 40 4 testDst)
    , assertErr "verifyInstalledPlanPin rejects dispatches=2" (\case BatchWrongDispatchCount 1 2 => True; _ => False)
        (verifyInstalledPlanPin (ProfMetal MetalM2) fpContractStrict planHex reqHex bldHex 2 1 40 4 testDst)
    , assertEq "bound job TSV preserves all planned and dispatch fields" job parsedJob
    , assertEq "prepared job TSV matches the runner contract" (jobText n inH dig "PREPARED_UNRUN") (formatExpectedJobTsv job)
    , assertErr "bound job TSV rejects wrong inputs_hash" (\case BatchInputMismatch _ _ => True; _ => False)
        (parseBoundExpectedJobTsv pin batch (jobText n (inH + 1) dig "PREPARED_UNRUN"))
    , assertErr "bound job TSV rejects wrong batch_digest" (\case BatchInputMismatch _ _ => True; _ => False)
        (parseBoundExpectedJobTsv pin batch (jobText n inH (dig + 1) "PREPARED_UNRUN"))
    , assertErr "malformed job TSV rejected" (\case BatchMalformedJob _ => True; _ => False)
        (parseBoundExpectedJobTsv pin batch "bad\theader\n") ]

dispatchChecks : BatchTrial -> Tested (List String)
dispatchChecks t = do
  let pin = t.planPin
      job = t.expected
      batch = t.cols
      obsOk = t.observed
      completedOk = t.output
      rawOk = completedRawSlots completedOk
      h2d = planH2dBytes pin
      d2h = planD2hBytes pin
      inH = jobInputsHash job
      outH = completedOutputsHash completedOk
      oracle = referenceAddZeroBatch batch
      decoded = checkedProposals t.completion
      mkObs : GpuProfileId -> FpContract -> Bits64 -> String -> String -> String -> Nat -> Double -> Nat -> Nat -> Bits64 -> Tested ObservedDispatchReceipt
      mkObs tgt gr reg pH rH bH ord enS hd dd oH =
        assertOk "mkObs" (parseRunnerReceipt (mkExecReceipt tgt gr reg pH rH bH ord 1 0 10.0 enS hd dd inH oH))
  [p1, p2] <- pure oracle | _ => Left (Broken ("expected 2 proposals, got " ++ show (length oracle)))
  let rawFor : Nat -> Int32
      rawFor r = if r == p1.row then cast p1.candidateBits else if r == p2.row then cast p2.candidateBits else 0
      rawPerm : List Int32
      rawPerm = map (\r => if r == p1.row then cast p2.candidateBits else if r == p2.row then cast p1.candidateBits else 0) (rowRange (batchDefCount batch))
      rawSent = map (\r => if r == p1.row then noWriteSentinel else rawFor r) (rowRange (batchDefCount batch))
      rawSent0 = map (\r => if r == 0 then noWriteSentinel else rawFor r) (rowRange (batchDefCount batch))
      rawBad  = map (\r => if r == p1.row then the Int32 9 else rawFor r) (rowRange (batchDefCount batch))
      rawTrunc = drop 1 rawOk
      rawOver  = rawOk ++ [0]
      completedSent  = observeBatchOutput rawSent
      completedSent0 = observeBatchOutput rawSent0
      completedBad   = observeBatchOutput rawBad
      completedTrunc = observeBatchOutput rawTrunc
      completedOver  = observeBatchOutput rawOver
  obsSent  <- mkObs (ProfMetal MetalM2) fpContractStrict 1 planHex reqHex bldHex 1 10.5 h2d d2h (completedOutputsHash completedSent)
  obsSent0 <- mkObs (ProfMetal MetalM2) fpContractStrict 1 planHex reqHex bldHex 1 10.5 h2d d2h (completedOutputsHash completedSent0)
  obsBad   <- mkObs (ProfMetal MetalM2) fpContractStrict 1 planHex reqHex bldHex 1 10.5 h2d d2h (completedOutputsHash completedBad)
  zeroOrd  <- mkObs (ProfMetal MetalM2) fpContractStrict 1 planHex reqHex bldHex 0 10.5 h2d d2h outH
  wrongOrd <- mkObs (ProfMetal MetalM2) fpContractStrict 1 planHex reqHex bldHex 9 10.5 h2d d2h outH
  badTime  <- mkObs (ProfMetal MetalM2) fpContractStrict 1 planHex reqHex bldHex 1 9.0  h2d d2h outH
  badGrant <- mkObs (ProfMetal MetalM2) (MkFpContract True True False False False) 1 planHex reqHex bldHex 1 10.5 h2d d2h outH
  zeroReg  <- mkObs (ProfMetal MetalM2) fpContractStrict 0 planHex reqHex bldHex 1 10.5 h2d d2h outH
  badReg   <- mkObs (ProfMetal MetalM2) fpContractStrict 99 planHex reqHex bldHex 1 10.5 h2d d2h outH
  badH2d   <- mkObs (ProfMetal MetalM2) fpContractStrict 1 planHex reqHex bldHex 1 10.5 0 d2h outH
  badD2h   <- mkObs (ProfMetal MetalM2) fpContractStrict 1 planHex reqHex bldHex 1 10.5 h2d 0 outH
  badPlan  <- mkObs (ProfMetal MetalM2) fpContractStrict 1 "abc" reqHex bldHex 1 10.5 h2d d2h outH
  badReq   <- mkObs (ProfMetal MetalM2) fpContractStrict 1 planHex planHex bldHex 1 10.5 h2d d2h outH
  badBld   <- mkObs (ProfMetal MetalM2) fpContractStrict 1 planHex reqHex planHex 1 10.5 h2d d2h outH
  checkedPerm <- forgedTrial t rawPerm
  diffEq <- assertOk "linear merge equal" (compareProposals decoded oracle)
  diffSameRow <- assertOk "linear merge same-row disagreement" (compareProposals [({ nodeId := idAt 99 } p1), p2] oracle)
  diffOm <- assertOk "linear merge omission" (compareProposals (drop 1 decoded) oracle)
  let offDiag : List (GpuProfileId, GpuProfileId)
      offDiag = [ (a, b) | a <- allGpuProfiles, b <- allGpuProfiles, a /= b ]
  crossMsgs <- traverse (\(pa, pb) => do
    pinA <- mkPlanPin pa fpContractStrict planHex reqHex bldHex 1 (batchDefCount batch) testDst
    jobA <- assertOk "cross jobA" (expectedAddZeroJob pinA 1 1 batch)
    obsB <- mkObs pb fpContractStrict 1 planHex reqHex bldHex 1 10.5 h2d d2h outH
    assertErr ("cross-profile " ++ show pa ++ " vs " ++ show pb) (\case BatchWrongDevice _ _ => True; _ => False)
      (checkCompletion jobA batch obsB completedOk)) offDiag
  baseMsgs <- traverse id
    [ assertEq "all 30 off-diagonal GPU profile pairs tested" 30 (length offDiag)
    , assertEq "two functions keep distinct fnIds and opposite codes" (idAt 1, 1, idAt 2, 2, True) (p1.fnId, p1.candidateBits, p2.fnId, p2.candidateBits, p1.nodeId == p2.nodeId)
    , assertEq "oracle matches decoded multi-fn add-zero batch" oracle decoded
    , assertEq "independent graph oracle matches pair batch" (referenceModuleAddZero t.link) (map toTuple decoded)
    , assertEq "validated count matches" 2 ((validatedAccounting t.edit).inputEdges)
    , assertErr "row permutation rejected by CheckedBody issuer" (\case BatchVerify _ => True; _ => False)
        (validateProposalsForEditor t.source t.link checkedPerm)
    , assertErr "wrong dispatch ordinal rejected" (\case BatchWrongOrdinal 1 9 => True; _ => False)
        (checkCompletion job batch wrongOrd completedOk)
    , assertErr "zero dispatch ordinal rejected" (\case BatchMissingDispatch => True; _ => False)
        (checkCompletion job batch zeroOrd completedOk)
    , assertErr "wrong fp contract grant rejected" (\case BatchWrongGrant _ _ => True; _ => False)
        (checkCompletion job batch badGrant completedOk)
    , assertErr "truncated completed result rejected" (\case BatchRowCountMismatch _ _ => True; _ => False)
        (checkCompletion job batch obsOk completedTrunc)
    , assertErr "oversized completed result rejected" (\case BatchRowCountMismatch _ _ => True; _ => False)
        (checkCompletion job batch obsOk completedOver)
    , assertEq "zero false positives" [] diffEq.falsePositives
    , assertEq "zero omissions" [] diffEq.omissions
    , assertEq "same-row false positive surfaced" 1 (length diffSameRow.falsePositives)
    , assertEq "same-row omission surfaced" 1 (length diffSameRow.omissions)
    , assertEq "omission surfaced" 1 (length diffOm.omissions)
    , assertErr "linear merge rejects duplicate row" (\case BatchDuplicateRow _ => True; _ => False)
        (compareProposals (({ nodeId := idAt 99 } p1) :: decoded) oracle)
    , assertErr "linear merge rejects non-canonical row order" (\case BatchNonCanonicalRow _ _ => True; _ => False)
        (compareProposals [p2, p1] oracle)
    , assertErr "no-write sentinel rejected inside checkCompletion" (\case BatchSentinelUncleared _ => True; _ => False)
        (checkCompletion job batch obsSent completedSent)
    , assertErr "uncleared -1 on untouched slot 0 rejected" (\case BatchSentinelUncleared 0 => True; _ => False)
        (checkCompletion job batch obsSent0 completedSent0)
    , assertErr "invalid proposal code rejected inside checkCompletion" (\case BatchInvalidCode _ 9 => True; _ => False)
        (checkCompletion job batch obsBad completedBad)
    , "PASS: dispatch fixture satisfies completion contract" <$ assertOk "valid dispatch fixture" (verifyDispatchCompletion job batch obsOk completedOk)
    , assertErr "zero registryId rejected" (\case BatchWrongRegistry _ _ => True; _ => False)
        (verifyDispatchCompletion job batch zeroReg completedOk)
    , assertErr "mismatched registryId rejected" (\case BatchWrongRegistry _ _ => True; _ => False)
        (verifyDispatchCompletion job batch badReg completedOk)
    , assertErr "wrong h2dBytes rejected" (\case BatchTransferBytesMismatch _ _ _ _ => True; _ => False)
        (verifyDispatchCompletion job batch badH2d completedOk)
    , assertErr "wrong d2hBytes rejected" (\case BatchTransferBytesMismatch _ _ _ _ => True; _ => False)
        (verifyDispatchCompletion job batch badD2h completedOk)
    , assertErr "non-64-hex planDigest rejected" (\case BatchBadDigest PlanDigest => True; _ => False)
        (verifyDispatchCompletion job batch badPlan completedOk)
    , assertErr "mismatched requestsDigest rejected" (\case BatchBadDigest RequestsDigest => True; _ => False)
        (verifyDispatchCompletion job batch badReq completedOk)
    , assertErr "mismatched buildDigest rejected" (\case BatchBadDigest BuildDigest => True; _ => False)
        (verifyDispatchCompletion job batch badBld completedOk)
    , assertErr "invalid GPU timestamp rejected" (\case BatchInvalidTimestamps _ _ => True; _ => False)
        (verifyDispatchCompletion job batch badTime completedOk) ]
  pure (baseMsgs ++ crossMsgs)

checkReplay : Tested (List String)
checkReplay = do
  let fn1 = mkAddZeroFn "add_zero_rhs" (idAt 1) True
      fn2 = mkAddZeroFn "add_zero_lhs" (idAt 2) False
      fn1Alt = mkAddZeroFn "add_zero_lhs_alt" (idAt 1) False
      fnZeroZero = vectorFn i32T "add_zero_both" (idAt 1) $ \r, _ => do
        z <- int32 0 r
        emitAlu AluAdd i32T r [z.ref, z.ref]
      modAlt = MkUIRModule (idAt 1 ::: [idAt 2]) (boundAt 3) [] [] [fn1Alt, fn2]
      modPair = MkUIRModule (idAt 1 ::: [idAt 2]) (boundAt 3) [] [] [fn1, fn2]
      modZZ = MkUIRModule (idAt 1 ::: []) (boundAt 2) [] [] [fnZeroZero]
  t <- trial "pair" 1 modPair
  alt <- trial "swapped pair" 1 modAlt
  tzz <- trial "zero+zero" 1 modZZ
  batchRev43 <- assertOk "extract equal-size rev43 different-input batch" (extractLinkedColumnBatch 43 alt.link)
  let pin = t.planPin
      job = t.expected
      batch = t.cols
      obsOk = t.observed
      completedOk = t.output
      batchAlt = alt.cols
      completedAlt = alt.output
  pinNewPlan <- mkPlanPin (ProfMetal MetalM2) fpContractStrict planHexAlt reqHex bldHex 1 (batchDefCount batch) testDst
  pinNewReq  <- mkPlanPin (ProfMetal MetalM2) fpContractStrict planHex reqHexAlt bldHex 1 (batchDefCount batch) testDst
  pinNewBld  <- mkPlanPin (ProfMetal MetalM2) fpContractStrict planHex reqHex bldHexAlt 1 (batchDefCount batch) testDst
  pinRev43   <- mkPlanPin (ProfMetal MetalM2) fpContractStrict planHex reqHex bldHex 1 (batchDefCount batchRev43) testDst
  jobRev43   <- assertOk "jobRev43" (expectedAddZeroJob pinRev43 1 1 batchRev43)
  obsAlt <- assertOk "obsAlt" (parseRunnerReceipt (mkExecReceipt (ProfMetal MetalM2) fpContractStrict 1 planHex reqHex bldHex
                                1 1 0 13.0 13.5 (planH2dBytes pinRev43) (planD2hBytes pinRev43)
                                (jobInputsHash jobRev43) (completedOutputsHash completedAlt)))
  obsAltOrd4 <- assertOk "obsAltOrd4" (parseRunnerReceipt (mkExecReceipt (ProfMetal MetalM2) fpContractStrict 1 planHex reqHex bldHex
                                    4 1 0 13.0 13.5 (planH2dBytes pinRev43) (planD2hBytes pinRev43)
                                    (jobInputsHash jobRev43) (completedOutputsHash completedAlt)))
  -- The swapped pair must be valid in its own right. Match its ordinal
  -- so replay can be rejected only on the tested input identity.
  _ <- assertOk "revision 43 fixture completes" (checkCompletion jobRev43 batchRev43 obsAlt completedAlt)
  expect "swapped pair proposal count" 2 (length (checkedProposals alt.completion))
  [zzProp] <- pure (checkedProposals tzz.completion) | _ => Left (Broken "expected 1 canonical 0+0 proposal")
  let zzBadRaw = map (\r => if r == zzProp.row then the Int32 2 else 0) (rowRange (batchDefCount tzz.cols))
      zzBadOut = observeBatchOutput zzBadRaw
  obsZzBad <- assertOk "obsZzBad" (parseRunnerReceipt (mkExecReceipt (ProfMetal MetalM2) fpContractStrict 1 planHex reqHex bldHex
                                     1 1 0 10.0 10.5 (planH2dBytes tzz.planPin) (planD2hBytes tzz.planPin)
                                     (jobInputsHash tzz.expected) (completedOutputsHash zzBadOut)))
  parsed <- receiptChecks t
  dispatched <- dispatchChecks t
  replay <- traverse id
    [ assertEq "equal-size different-revision jobs match size" (planRowCount pin, planH2dBytes pin, planD2hBytes pin) (planRowCount pinRev43, planH2dBytes pinRev43, planD2hBytes pinRev43)
    , assertErr "simultaneous stale (job, receipt, out) swap rejected on plan digest" (\case BatchBadDigest PlanDigest => True; _ => False)
        (parseBoundExpectedJobTsv pinNewPlan batch (formatExpectedJobTsv job))
    , assertErr "simultaneous stale (job, receipt, out) swap rejected on requests digest" (\case BatchBadDigest RequestsDigest => True; _ => False)
        (parseBoundExpectedJobTsv pinNewReq batch (formatExpectedJobTsv job))
    , assertErr "simultaneous stale (job, receipt, out) swap rejected on build digest" (\case BatchBadDigest BuildDigest => True; _ => False)
        (parseBoundExpectedJobTsv pinNewBld batch (formatExpectedJobTsv job))
    , assertErr "swapped completed output rejected (BatchOutputMismatch)" (\case BatchOutputMismatch _ _ => True; _ => False)
        (checkCompletion job batch obsOk completedAlt)
    , assertErr "wrong ordinal on swapped receipt rejected first" (\case BatchWrongOrdinal 1 4 => True; _ => False)
        (checkCompletion job batch obsAltOrd4 completedAlt)
    , assertErr "equal-size diff-rev swapped receipt+output rejected" (\case BatchInputMismatch _ _ => True; _ => False)
        (checkCompletion job batch obsAlt completedAlt)
    , assertErr "stale revision rejected when binding the job" (\case BatchStaleRevision 43 42 => True; _ => False)
        (parseBoundExpectedJobTsv pinRev43 batchRev43 (formatExpectedJobTsv job))
    , assertErr "same-rev different-input receipt cross-replay rejected" (\case BatchInputMismatch _ _ => True; _ => False)
        (checkCompletion alt.expected batchAlt obsOk completedAlt)
    , assertErr "non-canonical 0+0 code 2 rejected" (\case BatchInvalidCode _ 2 => True; _ => False)
        (checkCompletion tzz.expected tzz.cols obsZzBad zzBadOut) ]
  pure (parsed ++ dispatched ++ replay)

checkGpuBatchAndControls : Tested (List String)
checkGpuBatchAndControls = do
  _    <- assertOk "check reusable ArgumentRows addZeroBatchGraph" (checkLinked PhPostArrays noImports (kernelModule addZeroBatchGraph []))
  oobRaw <- evalAddZeroKernelCols 1 [1, 0] [32, 0] [-7, 1] [999999, 1] [1, 0]
  oddRaw <- evalAddZeroKernelCols 3 [1, 1, 0, 0] [32, 32, 32, 0] [2, 2, 3, 3] [2, 0, 3, 3] [0, 0, 1, 0]
  let sample  = MkCrossoverSample 37 True 100.0 10.0 25000.0 150.0 20.0 10.0 50.0 30.0
  runs <- sequence $ the (List (Tested (List String))) [checkMulti, checkTypes, checkParallel, checkChain2, checkChains, checkReplay]
  other <- traverse id
    [ assertEq "Unicode fα != fβ" False (sanitizeKernelName "fα" == sanitizeKernelName "fβ")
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
    , assertEq "OOB gather indices clamp to trailing sentinel slot" [0] oobRaw
    , assertEq "odd-extent add-zero batch kernel emits exact codes" [1, 2, 0] oddRaw ]
  pure (concat runs ++ other)

failing "Mismatch between"
  staleCompletion : {0 plan : InstalledPlanPin} -> {0 m : UIRModule} ->
                    ExpectedDispatchJob plan 43 m -> ColumnBatch 42 m ->
                    ObservedDispatchReceipt -> CompletedBatchOutput -> Either BatchError ()
  staleCompletion job batch = verifyDispatchCompletion job batch

failing "MkInstalledPlanPin is private"
  forgedPin : InstalledPlanPin
  forgedPin = MkInstalledPlanPin (ProfMetal MetalM2) fpContractStrict planHex reqHex bldHex 1 1 40 4 testDst

failing "MkExpectedDispatchJob is private"
  forgedJob : (pin : InstalledPlanPin) -> {0 m : UIRModule} -> ExpectedDispatchJob pin 42 m
  forgedJob pin = MkExpectedDispatchJob pin 42 1 1 1 1 Refl

failing "MkObservedDispatchReceipt is private"
  forgedObs : ObservedDispatchReceipt
  forgedObs = MkObservedDispatchReceipt (ProfMetal MetalM2) fpContractStrict 1 planHex reqHex bldHex 1 1 0 10.0 10.5 0.0 0.0 0.5 0.0 1.0 40 4 1 1 1 1

export
scheduleSuites : List (Lazy (Tested (List String)))
scheduleSuites =
  [ Delay runLegalityTests, Delay checkBinding, Delay (map (\s => [s]) runPropertySearch)
  , Delay checkApplication, Delay checkArithmetic, Delay checkKernelProvenanceContract
  , Delay checkGpuBatchAndControls ]
