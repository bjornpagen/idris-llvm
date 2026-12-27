-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Single checked GPU physical realization shared by Metal, PTX, and GPUPlan v1:
||| profile-indexed sealed static certificates (`GpuKernelSpec p`), zero-replan
||| dynamic bindings (`BoundLaunch p spec`), post-compile clearance (`ClearedLaunch`),
||| shared footprint/cooperation checks, and bit-exact literal codecs.
module UOp.Emit.GpuCommon

import Data.Bits
import Data.DPair
import Data.List
import Data.Maybe
import Data.Nat
import Data.SortedMap as SM
import Data.SortedSet as SS
import Data.String
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Pass.InlineUtil
import UOp.Schedule.Contraction
import UOp.Schedule.CostModel
import UOp.Schedule.Legality
import public UOp.Schedule.Physical
import UOp.Schedule.Search
import UOp.Schedule.Spec
import UOp.TargetProofs
import UOp.Typed
import UOp.Types

%default total

-- 1. Alignment-Preserving CuTe XOR Swizzle Constants (proofs live in UOp.Proof.TensorCore/Quant)

public export
data CuteSwizzle = Swizzle343 | Swizzle243

public export
Eq CuteSwizzle where
  Swizzle343 == Swizzle343 = True
  Swizzle243 == Swizzle243 = True
  _          == _          = False

public export
Show CuteSwizzle where
  show Swizzle343 = "Swizzle<3,4,3>"
  show Swizzle243 = "Swizzle<2,4,3>"

public export
cuteSwizzleMask : CuteSwizzle -> Bits32
cuteSwizzleMask Swizzle343 = 0x380
cuteSwizzleMask Swizzle243 = 0x180

public export
cuteSwizzleShift : CuteSwizzle -> Nat
cuteSwizzleShift _ = 3

public export
rowPackets : CuteSwizzle -> (Nat, Nat)
rowPackets Swizzle243 = (4, 2)
rowPackets Swizzle343 = (8, 3)

public export
cuteSwizzleByte : CuteSwizzle -> Bits32 -> Bits32
cuteSwizzleByte sw addr = xor addr (shiftR (addr .&. cuteSwizzleMask sw) 3)

public export
alignUpNat : Nat -> Nat -> Nat
alignUpNat _ Z = 0
alignUpNat x a = natCeilDiv x a * a

public export
maxGpuUint32 : Nat
maxGpuUint32 = 4294967295

-- 2. Scalar Arithmetic & Subgroup Combine Authority

public export
data BinaryArithmetic = Combine ScalarStep | ShiftBits Width Signedness Bool

export
binaryArithmetic : AluOp -> Ty -> Maybe BinaryArithmetic
binaryArithmetic AluShlS (TInt w Signed)   = Just (ShiftBits w Signed True)
binaryArithmetic AluShlU (TInt w Unsigned) = Just (ShiftBits w Unsigned True)
binaryArithmetic AluShrS (TInt w Signed)   = Just (ShiftBits w Signed False)
binaryArithmetic AluShrU (TInt w Unsigned) = Just (ShiftBits w Unsigned False)
binaryArithmetic op ty = do
  ac <- case op of
    AluAdd => Just AcAdd; AluFAdd => Just AcAdd
    AluMul => Just AcMul; AluFMul => Just AcMul
    AluMin => Just AcMin; AluMax  => Just AcMax
    AluAnd => Just AcAnd; AluOr   => Just AcOr; AluXor => Just AcXor
    _ => Nothing
  Combine <$> scalarStep ac ty

public export
tySupportsWarpSimdCombine : BackendKind -> Ty -> Bool
tySupportsWarpSimdCombine BackendMetal TF32         = True
tySupportsWarpSimdCombine BackendMetal TF16         = True
tySupportsWarpSimdCombine BackendMetal (TInt W32 _) = True
tySupportsWarpSimdCombine BackendMetal (TInt W16 _) = True
tySupportsWarpSimdCombine BackendMetal (TInt W8  _) = True
tySupportsWarpSimdCombine BackendPTX   TF32         = True
tySupportsWarpSimdCombine BackendPTX   TF16         = True
tySupportsWarpSimdCombine BackendPTX   TBF16        = True
tySupportsWarpSimdCombine BackendPTX   TF64         = True
tySupportsWarpSimdCombine BackendPTX   (TInt W64 _) = True
tySupportsWarpSimdCombine BackendPTX   (TInt W32 _) = True
tySupportsWarpSimdCombine _            _            = False

-- 3. Closed Plan Requests, Failure Obligations, Matrix Engines & Sealed Contraction

public export
data GridDim = DimX | DimY | DimZ

public export
Eq GridDim where
  DimX == DimX = True; DimY == DimY = True; DimZ == DimZ = True; _ == _ = False

public export
dimSuffix : GridDim -> String
dimSuffix DimX = ".x"
dimSuffix DimY = ".y"
dimSuffix DimZ = ".z"

public export
data PlanRefusal
  = GroupForm | WarpForm | ElementForm | NotContraction | DynamicRow | StaticOperand UOpId
  | MatrixStrides | NonPositiveB | BlockWidth | PitchB Nat Nat | GateOffset | GateAlignment
  | ChunkBounds | PaddedCoordinates | VocabTile | CoopPitches
  | StridedB | AlignK16 | WarpPackedK | WarpPackedN | WarpTransposed
  | NoBounds | NoColumns | CyclicView | NoRoot | OutputBinding | MixedOutputs
  | BlockedElement | VocabElement | NeedsStraightLine | ReductionDomain | BadAllocation UOpId
  | NegativeTrip UOpId | UnknownAccess UOpId | OutsidePublished UOpId | PartialLanes UOpId
  | EmptySweep UOpId | BadGather Nat | NonPositiveDivisor UOpId | NonPositiveModulus UOpId
  | BadShuffle UOpId | OutsideView UOpId | NegativeBacking UOpId

public export
Show PlanRefusal where
  show GroupForm = "graph is not a valid Metal threadgroup row-fold"
  show WarpForm = "graph is not a valid warp reduction"
  show ElementForm = "cannot form legal element launch mapping"
  show NotContraction = "kernel is not a verified contraction"
  show DynamicRow = "matrix engine does not accept dynamic row offset"
  show (StaticOperand u) = "matrix engine requires a static value at v" ++ show u
  show MatrixStrides = "matrix dimensions and strides must be positive with ldA >= K"
  show NonPositiveB = "non-positive ldB"
  show BlockWidth = "blocked RHS width must equal tileN"
  show (PitchB got need) = "RHS stride " ++ show got ++ " smaller than " ++ show need
  show GateOffset = "GateUp offset < N"
  show GateAlignment = "GateUp blocked offset misaligned"
  show ChunkBounds = "invalid online vocab chunk bounds or output stride"
  show PaddedCoordinates = "Metal MMA padded coordinates exceed uint32"
  show VocabTile = "online vocab stage-1 requires 64x64 2x2 FP32 Metal tile"
  show CoopPitches = "Metal 4 coop dimensions or pitches exceed int32"
  show StridedB = "matrix engine requires strided RHS"
  show AlignK16 = "tcgen05 requires K divisible by 16"
  show WarpPackedK = "warp MMA requires tight ldA/ldC and K divisible by 8"
  show WarpPackedN = "warp MMA requires tight ldB and N divisible by 8"
  show WarpTransposed = "warp MMA requires transposed ldB == K"
  show NoBounds = "cannot resolve contraction bounds"
  show NoColumns = "cannot resolve contraction column layout"
  show CyclicView = "malformed array view cycle"
  show NoRoot = "missing root region"
  show OutputBinding = "invalid output buffer bindings"
  show MixedOutputs = "cannot mix implicit return output with writable buffer parameters"
  show BlockedElement = "blocked RHS requires matrix realization, not ReqElement"
  show VocabElement = "online vocab stage-1 requires matrix realization, not ReqElement"
  show NeedsStraightLine = "cooperative launch requires straight-line regions"
  show ReductionDomain = "cannot determine reduction output domain"
  show (BadAllocation u) = "invalid scratch allocation v" ++ show u
  show (NegativeTrip u) = "negative loop extent at v" ++ show u
  show (UnknownAccess u) = "unresolved GPU access or collective v" ++ show u
  show (OutsidePublished u) = "shared read outside the published prefix or backing count at v" ++ show u
  show (PartialLanes u) = "partial or negative GPU collective v" ++ show u
  show (EmptySweep u) = "non-positive GPU sweep extent at v" ++ show u
  show (BadGather i) = "invalid GPU gather positions for slot " ++ show i
  show (NonPositiveDivisor u) = "non-positive divisor in GPU coordinate v" ++ show u
  show (NonPositiveModulus u) = "non-positive modulus in GPU coordinate v" ++ show u
  show (BadShuffle u) = "shuffle source outside the SIMD group at v" ++ show u
  show (OutsideView u) = "index outside GPU view extent at v" ++ show u
  show (NegativeBacking u) = "negative GPU backing index at v" ++ show u

public export
data PlanFailure
  = PlanProfileError ProfileRefusal
  | PlanLegalityError LegalErr
  | PlanWinnerError WinnerError
  | PlanStorageError StorageFault
  | PlanUnsupported PlanRefusal
  | PlanMissingParam Nat
  | PlanNegativeExtent Nat Integer
  | PlanGridOverflow GridDim Nat Nat

refuse : PlanRefusal -> Either PlanFailure a
refuse = Left . PlanUnsupported

checkBacking : Either StorageFault a -> Either PlanFailure a
checkBacking = mapFst PlanStorageError

public export
Show PlanFailure where
  show (PlanProfileError e)       = show e
  show (PlanLegalityError e)      = show e
  show (PlanWinnerError e)        = show e
  show (PlanStorageError s)       = show s
  show (PlanUnsupported s)        = show s
  show (PlanMissingParam sl)      = "missing launch parameter slot " ++ show sl
  show (PlanNegativeExtent sl v)  = "negative extent " ++ show v ++ " at slot " ++ show sl
  show (PlanGridOverflow ax n l)  = "grid" ++ dimSuffix ax ++ " overflow: " ++ show n ++ " > " ++ show l

||| Explicit realization request — eliminates silent fallback from failed
||| specialized operations to element launches.
public export
data PlanRequest : GpuProfileId -> Type where
  ReqElement      : PlanRequest p
  ReqWarpReduce   : PlanRequest p
  ReqGroupReduce  : {auto 0 isMetal : gpuBackend p = BackendMetal} -> PlanRequest p
  ReqMatrixFixed  : ContractionSchedule -> PlanRequest p
  ReqMatrixWinner : GpuTuningSku p -> (source, compiler, tool : Bits64) -> ContractionSchedule -> MeasuredWinner -> PlanRequest p
  ReqMatrixAuto   : PlanRequest p

public export
data CheckedContractionKind : Type where
  CkDenseSingle       : CheckedContractionKind
  CkGateUpGeGlu       : (rhsUpOff : Nat) -> CheckedContractionKind
  CkOnlineVocabStage1 : (numChunks, chunkCols, invTempSlot, softcapSlot : Nat) ->
                        (maskSlot : Maybe Nat) -> (partSumSlot, partWSlot, partArgmaxSlot : Nat) ->
                        (chunkContract : FpContract) -> CheckedContractionKind

public export
Eq CheckedContractionKind where
  CkDenseSingle   == CkDenseSingle   = True
  CkGateUpGeGlu a == CkGateUpGeGlu b = a == b
  CkOnlineVocabStage1 nc1 w1 it1 sc1 m1 ps1 pw1 pa1 f1 == CkOnlineVocabStage1 nc2 w2 it2 sc2 m2 ps2 pw2 pa2 f2 =
    nc1 == nc2 && w1 == w2 && it1 == it2 && sc1 == sc2 && m1 == m2 && ps1 == ps2 && pw1 == pw2 && pa1 == pa2 && f1 == f2
  _ == _ = False

public export
Show CheckedContractionKind where
  show CkDenseSingle         = "dense_single"
  show (CkGateUpGeGlu upOff) = "gate_up_geglu(off=" ++ show upOff ++ ")"
  show (CkOnlineVocabStage1 nc cc it sc m ps pw pa fpc) =
    "online_vocab_stage1(chunks=" ++ show nc ++ ",chunkCols=" ++ show cc
    ++ ",invTemp=p" ++ show it ++ ",softcap=p" ++ show sc
    ++ maybe "" (\ms => ",mask=p" ++ show ms) m
    ++ ",partSum=p" ++ show ps ++ ",partW=p" ++ show pw
    ++ ",partArgmax=p" ++ show pa ++ ",chunkContract=" ++ show fpc ++ ")"

public export
data AmpereInputTy = AmpereF16 | AmpereBF16

public export
record AmperePacking where
  constructor PackedTile
  inTy          : AmpereInputTy
  rhsTransposed : Bool
  columnShift   : Nat
  warpM, warpN, mTiles, nTiles, kSteps : Nat
  aRowsPerChunk, aChunks, bRowsPerChunk, bChunks : Nat
  stageBA, stageBB : Nat

public export
record TcGen05Packing where
  constructor MkTcGen05Packing
  inTy     : AmpereInputTy
  tmemCols : Nat
  kSteps   : Nat
  stageBA, stageBB : Nat

||| Profile-indexed matrix engine: cross-profile engines are untypeable.
public export
data MatrixEngine : GpuProfileId -> Type where
  AppleMatrix      : MatrixEngine (ProfMetal tier)
  Metal4CoopMatrix : MatrixEngine (ProfMetal (MetalFamily family))
  AmpereMatrix     : AmperePacking -> MatrixEngine (ProfPtx PtxSm86)
  TcGen05Matrix    : TcGen05Packing -> MatrixEngine (ProfPtx (PtxBlackwell arch))

packWarpMma : GpuLimits -> ContractionSchedule -> MmaInputFmt -> Bool -> Maybe AmperePacking
packWarpMma lim s fmt trB = do
  t <- case fmt of FmtF16 => Just AmpereF16; FmtBf16Native => Just AmpereBF16; _ => Nothing
  guard (s.stageLhsSmem && s.stageRhsSmem && s.useXorSwizzle && s.smemPadElems == 0)
  let (aPackets, _) = rowPackets Swizzle243
      (bPackets, _) = rowPackets (if trB then Swizzle243 else Swizzle343)
  guard (s.tileK == aPackets * 8 && s.threadsY == 1 && s.pipelineStages >= 2)
  guard (if trB then s.tileK == bPackets * 8 else s.tileN == bPackets * 8)
  shift <- case s.sgN of 1 => Just 0; 2 => Just 1; 4 => Just 2; 8 => Just 3; _ => Nothing
  let wm = natDiv s.tileM s.sgM
      wn = natDiv s.tileN s.sgN
      m  = natDiv wm lim.mmaM
      n  = natDiv wn lim.mmaN
      a  = natDiv s.threadsX aPackets
      b  = natDiv s.threadsX bPackets
      (ba, bb) = stageBytes 2 s
      bRows = if trB then s.tileN else s.tileK
  guard (a > 0 && b > 0 && natMod s.tileM a == 0 && natMod bRows b == 0)
  pure (PackedTile t trB shift wm wn m n (natDiv s.tileK lim.mmaK) a (natDiv s.tileM a) b (natDiv bRows b) ba bb)

matrixEngine : (p : GpuProfileId) -> ContractionSchedule -> MmaInputFmt -> Bool -> Maybe (MatrixEngine p)
matrixEngine (ProfMetal tier) s fmt _ = do
  guard (not (s.stageLhsSmem || s.stageRhsSmem) && s.threadsY == 1)
  case s.tileKind of
    TileSimdgroupMma => Just AppleMatrix
    TileMetal4Coop => case tier of
      MetalM2 => Nothing
      MetalFamily _ => guard (fmt == FmtF32 || fmt == FmtF16 || fmt == FmtBf16Native) $> Metal4CoopMatrix
    _ => Nothing
matrixEngine (ProfPtx PtxSm86) s fmt trB = case s.tileKind of
  TileAmpereMma => AmpereMatrix <$> packWarpMma (gpuLimits (ProfPtx PtxSm86)) s fmt trB
  _ => Nothing
matrixEngine (ProfPtx (PtxBlackwell arch)) s fmt _ = case s.tileKind of
  TileBlackwellTcgen05 => do
    t <- case fmt of FmtF16 => Just AmpereF16; FmtBf16Native => Just AmpereBF16; _ => Nothing
    guard (s.stageLhsSmem && s.stageRhsSmem && s.threadsY == 1 && s.tmemCols >= 32)
    let (ba, bb) = stageBytes 2 s
    let lim = gpuLimits (ProfPtx (PtxBlackwell arch))
    pure (TcGen05Matrix (MkTcGen05Packing t s.tmemCols (natDiv s.tileK lim.mmaK) ba bb))
  _ => Nothing

transposedB : ContractionDesc -> Bool
transposedB d = case d.rhsStorage of RhsStrided True _ => True; _ => False

export
data CheckedContraction : (p : GpuProfileId) -> Type where
  MkCheckedContraction :
    (desc : ContractionDesc) -> (valid : ValidContractionSchedule p desc) ->
    (rows, cols, inner, lhsStride, outStride : Nat) ->
    (kind : CheckedContractionKind) -> (rhsStorage : RhsStorage Nat) ->
    (inputFormat : MmaInputFmt) -> (engine : MatrixEngine p) ->
    (0 selected : (mmaFragment p desc = Just inputFormat,
                   matrixEngine p valid.sched inputFormat (transposedB desc) = Just engine)) -> CheckedContraction p

export (.desc)         : CheckedContraction p -> ContractionDesc
(.desc) (MkCheckedContraction d _ _ _ _ _ _ _ _ _ _ _) = d
export (.valid)        : (c : CheckedContraction p) -> ValidContractionSchedule p c.desc
(.valid) (MkCheckedContraction _ v _ _ _ _ _ _ _ _ _ _) = v
export (.sched)        : CheckedContraction p -> ContractionSchedule
(.sched) (MkCheckedContraction _ v _ _ _ _ _ _ _ _ _ _) = v.sched
export (.rows)         : CheckedContraction p -> Nat
(.rows) (MkCheckedContraction _ _ m _ _ _ _ _ _ _ _ _) = m
export (.cols)         : CheckedContraction p -> Nat
(.cols) (MkCheckedContraction _ _ _ n _ _ _ _ _ _ _ _) = n
export (.inner)        : CheckedContraction p -> Nat
(.inner) (MkCheckedContraction _ _ _ _ k _ _ _ _ _ _ _) = k
export (.lhsStride)    : CheckedContraction p -> Nat
(.lhsStride) (MkCheckedContraction _ _ _ _ _ la _ _ _ _ _ _) = la
export (.outStride)    : CheckedContraction p -> Nat
(.outStride) (MkCheckedContraction _ _ _ _ _ _ lc _ _ _ _ _) = lc
export (.kind)         : CheckedContraction p -> CheckedContractionKind
(.kind) (MkCheckedContraction _ _ _ _ _ _ _ k _ _ _ _) = k
export (.rhsStorage)   : CheckedContraction p -> RhsStorage Nat
(.rhsStorage) (MkCheckedContraction _ _ _ _ _ _ _ _ r _ _ _) = r
export (.inputFormat)  : CheckedContraction p -> MmaInputFmt
(.inputFormat) (MkCheckedContraction _ _ _ _ _ _ _ _ _ f _ _) = f
export (.engine)       : CheckedContraction p -> MatrixEngine p
(.engine) (MkCheckedContraction _ _ _ _ _ _ _ _ _ _ e _) = e

export ampereCopyBytes : Nat
ampereCopyBytes = 16

export rhsPitch : CheckedContraction p -> Nat
rhsPitch m = case m.rhsStorage of
  RhsStrided _ pitch => pitch
  RhsBlockedN width => width

-- Only native two-element accesses strengthen the scalar ABI. A boundary
-- subgroup still streams A, but reads B and writes its results by column.
export applePairs : CheckedContraction p -> (Bool, Bool, Bool)
applePairs m =
  let s = m.sched
      interior = m.rows >= natDiv s.tileM s.sgM && m.cols >= natDiv s.tileN s.sgN
      stream = m.inner >= 8
      adjacent = case m.rhsStorage of RhsStrided True _ => False; _ => True
      shifted = case m.kind of CkGateUpGeGlu off => off; _ => 0
      store = case m.kind of
        CkDenseSingle => m.valid.numeric.narrowing /= NarrowNone
        CkGateUpGeGlu _ => True
        CkOnlineVocabStage1 {} => False
  in (stream && natMod m.lhsStride 2 == 0,
      stream && interior && adjacent && natMod (rhsPitch m) 2 == 0 && natMod shifted 2 == 0,
      interior && store && natMod m.outStride 2 == 0)

-- 4. Launch Mapping, Grid Rules, Scratch Buffers & Indexed Graph

public export
data EmptyAxis = SkipAxis | KeepLeader

emptyGroups : EmptyAxis -> Nat
emptyGroups SkipAxis   = 0
emptyGroups KeepLeader = 1

public export
data GridAxisRule = AxisConst Nat | AxisParamDiv Nat Nat EmptyAxis

public export
Eq GridAxisRule where
  AxisConst a        == AxisConst b        = a == b
  AxisParamDiv s d x == AxisParamDiv t e y = s == t && d == e && emptyGroups x == emptyGroups y
  _ == _ = False

public export
formatGridAxisRule : GridAxisRule -> String
formatGridAxisRule (AxisConst n) = "const:" ++ show n
formatGridAxisRule (AxisParamDiv sl d empty) =
  "param:" ++ show sl ++ ":div:" ++ show d ++ case empty of SkipAxis => ""; KeepLeader => ":min:1"

public export
Show GridAxisRule where
  show = formatGridAxisRule

public export
paddingOf : SM.SortedMap UOpId UOpNode -> Reduction -> Maybe FoldPadding
paddingOf nodes red =
  let bits = case SM.lookup red.seed nodes of
        Just n => case (n.instr, n.src) of
          (InstCast CastNumNarrow, [c]) => case SM.lookup c nodes of
            Just cn => case cn.instr of InstConst (CF64 b) => Just b; _ => Nothing
            Nothing => Nothing
          (InstCast CastBitcast, [c]) => case SM.lookup c nodes of
            Just cn => case cn.instr of
              InstConst (CBits W32 _ raw) =>
                let w = maskBits W32 raw
                in if w == 0x7F800000 then Just f64PosInfBits
                   else if w == 0xFF800000 then Just f64NegInfBits else Nothing
              _ => Nothing
            Nothing => Nothing
          (InstConst (CF64 b), []) => Just b
          _ => Nothing
        Nothing => Nothing
  in foldPadding red bits

public export
record CooperativeFold where
  constructor MkCooperativeFold
  redId  : UOpId
  ivId   : UOpId
  red    : Reduction
  padding : FoldPadding
  0 sourceNodes : SM.SortedMap UOpId UOpNode
  0 validPadding : paddingOf sourceNodes red = Just padding

public export
record WarpReduceMatch where
  constructor MkWarpReduceMatch
  reduction : CooperativeFold
  preS      : List UOpId
  postS     : List UOpId

public export
data RowWrite = LeaderStores (List UOpId) | ColumnLoop RegionNode UOpId UOpId

public export
record RowFoldPlan where
  constructor MkRowFoldPlan
  folds  : List CooperativeFold
  output : RowWrite

public export
rowPartialCount : Nat -> Nat
rowPartialCount bx = natDiv bx 32

public export
record ElementAxis where
  constructor MkElementAxis
  site  : UOpId
  grid  : GridAxisRule
  width : Nat

||| Profile-indexed launch mapping: Metal-only group folds cannot inhabit a PTX spec.
public export
data LaunchMapping : GpuProfileId -> Type where
  MapTiledMma     : CheckedContraction p -> LaunchMapping p
  MapGroupPerRow  : {auto 0 isMetal : gpuBackend p = BackendMetal} ->
                    AffineBound -> Nat -> UOpId -> UOpId -> RowFoldPlan -> LaunchMapping p
  MapSingleGroup  : {auto 0 isMetal : gpuBackend p = BackendMetal} ->
                    Nat -> RowFoldPlan -> LaunchMapping p
  MapWarpPerRow   : AffineBound -> Nat -> UOpId -> UOpId -> WarpReduceMatch -> LaunchMapping p
  MapGlobalReduce : Nat -> Maybe UOpId -> WarpReduceMatch -> LaunchMapping p
  MapElement1D    : ElementAxis -> LaunchMapping p
  MapElement2D    : ElementAxis -> ElementAxis -> LaunchMapping p
  MapScalar       : LaunchMapping p

public export
launchModeName : LaunchMapping p -> String
launchModeName (MapTiledMma _)      = "tiled_mma"
launchModeName (MapGroupPerRow {})  = "group_per_row"
launchModeName (MapSingleGroup {})  = "single_group"
launchModeName (MapWarpPerRow {})   = "warp_per_row"
launchModeName (MapGlobalReduce {}) = "global_reduce"
launchModeName (MapElement1D _)     = "element_1d"
launchModeName (MapElement2D _ _)   = "element_2d"
launchModeName MapScalar            = "scalar"

groupCount : EmptyAxis -> Nat -> Nat -> Nat
groupCount empty Z _ = emptyGroups empty
groupCount _ n d = natCeilDiv n (max 1 d)

ruleForExtent : EmptyAxis -> AffineBound -> Nat -> GridAxisRule
ruleForExtent empty (BoundNat n)  d = AxisConst (groupCount empty n d)
ruleForExtent empty (BoundArg sl) d = AxisParamDiv sl (max 1 d) empty

public export
launchGridRules : LaunchMapping p -> (GridAxisRule, GridAxisRule, GridAxisRule)
launchGridRules (MapTiledMma plan) =
  let gx = case plan.kind of
             CkOnlineVocabStage1 numChunks _ _ _ _ _ _ _ _ => numChunks
             _ => natCeilDiv plan.cols plan.sched.tileN
  in (AxisConst gx, AxisConst (natCeilDiv plan.rows plan.sched.tileM), AxisConst 1)
launchGridRules (MapGroupPerRow ext _ _ _ _)  = (ruleForExtent SkipAxis ext 1, AxisConst 1, AxisConst 1)
launchGridRules (MapSingleGroup {})           = (AxisConst 1, AxisConst 1, AxisConst 1)
launchGridRules (MapWarpPerRow ext wpg _ _ _) = (ruleForExtent SkipAxis ext wpg, AxisConst 1, AxisConst 1)
launchGridRules (MapGlobalReduce {})          = (AxisConst 1, AxisConst 1, AxisConst 1)
launchGridRules (MapElement1D x)              = (x.grid, AxisConst 1, AxisConst 1)
launchGridRules (MapElement2D y x)            = (x.grid, y.grid, AxisConst 1)
launchGridRules MapScalar                     = (AxisConst 1, AxisConst 1, AxisConst 1)

public export
launchBlockDims : LaunchMapping p -> (Nat, Nat, Nat)
launchBlockDims (MapTiledMma plan)          = (plan.sched.threadsX, plan.sched.threadsY, 1)
launchBlockDims (MapGroupPerRow _ bx _ _ _) = (bx, 1, 1)
launchBlockDims (MapSingleGroup bx _)       = (bx, 1, 1)
launchBlockDims (MapWarpPerRow _ wpg _ _ _) = (wpg * 32, 1, 1)
launchBlockDims (MapGlobalReduce bx _ _)    = (bx, 1, 1)
launchBlockDims (MapElement1D x)            = (x.width, 1, 1)
launchBlockDims (MapElement2D y x)          = (x.width, y.width, 1)
launchBlockDims MapScalar                   = (1, 1, 1)

public export
formatLaunchDescriptor : LaunchMapping p -> String
formatLaunchDescriptor lm =
  let (rx, ry, rz) = launchGridRules lm
      (bx, by, bz) = launchBlockDims lm
  in "mode=" ++ launchModeName lm ++ " grid_x=" ++ formatGridAxisRule rx
     ++ " grid_y=" ++ formatGridAxisRule ry ++ " grid_z=" ++ formatGridAxisRule rz
     ++ " block=" ++ show bx ++ "x" ++ show by ++ "x" ++ show bz

public export
Show (LaunchMapping p) where
  show = formatLaunchDescriptor

export
maxGroups : GpuProfileId -> GridDim -> Nat -> Nat
maxGroups p dim width =
  let gl = (gpuLimits p).grid
      lim = case dim of DimX => gl.maxGridX; DimY => gl.maxGridY; DimZ => gl.maxGridZ
  in case gl.maxGlobalCoord32 of
       Nothing  => lim
       Just cap => min lim (natDiv cap (max 1 width))

public export
data DispatchGrid = DispatchEmpty | DispatchRun Nat Nat Nat Nat Nat Nat

public export
Eq DispatchGrid where
  DispatchEmpty == DispatchEmpty = True
  DispatchRun gx1 gy1 gz1 bx1 by1 bz1 == DispatchRun gx2 gy2 gz2 bx2 by2 bz2 =
    gx1 == gx2 && gy1 == gy2 && gz1 == gz2 && bx1 == bx2 && by1 == by2 && bz1 == bz2
  _ == _ = False

public export
Show DispatchGrid where
  show DispatchEmpty = "empty"
  show (DispatchRun gx gy gz bx by bz) =
    "grid=" ++ show gx ++ "x" ++ show gy ++ "x" ++ show gz
    ++ " block=" ++ show bx ++ "x" ++ show by ++ "x" ++ show bz

public export
record IndexedGraph where
  constructor MkIndexedGraph
  nodeMap        : SM.SortedMap UOpId UOpNode
  argMap         : SM.SortedMap UOpId (RegionId, Nat, BlockArg)
  rgnMap         : SM.SortedMap RegionId RegionNode
  anchored       : SS.SortedSet UOpId
  views          : SM.SortedMap UOpId StridedView
  hasImplicitOut : Bool

public export
data ScratchSpace = BlockTile | LanePrivate | LaneSlices Nat

public export
record SharedBuffer where
  constructor MkSharedBuffer
  node  : UOpId
  ty    : Ty
  count : Nat
  space : ScratchSpace

public export
physicalSlots : SharedBuffer -> Nat
physicalSlots b = case b.space of
  LanePrivate        => 0
  LaneSlices threads => b.count * threads
  BlockTile          => b.count

public export
privateBytesPerThread : SharedBuffer -> Nat
privateBytesPerThread b = case b.space of
  LanePrivate => b.count * deviceStride b.ty
  _           => 0

-- 5. Footprints, Checked Intervals & Storage Validation

data IndexValue = FixedIndex Integer | ScalarAt Nat

data CoordBinOp = CAdd | CSub | CMul | CMin | CMax | CEuclidDiv | CEuclidMod | CUnion

data Coordinate
  = Point IndexValue
  | Sweep IndexValue
  | Gather UOpId Nat Coordinate
  | CoordBin UOpId CoordBinOp Coordinate Coordinate

data Access
  = VectorAt StoragePort Ty Coordinate
  | ViewAt Nat Ty (List IndexValue) (List (Coordinate, IndexValue, IndexValue))
  | Published IndexValue Nat Nat Coordinate
  | Collective (List (IndexValue, Nat)) (Maybe Coordinate)

data Footprint = OnTrips (List IndexValue) UOpId Access

-- One binding, one graph. Only successful intervals are shared; the first
-- active footprint to demand a bad coordinate still reports its own site.
Ranges : Type
Ranges = SM.SortedMap UOpId (Integer, Integer)

checkFootprint : DomainEnv -> Ranges -> Footprint -> Either PlanFailure Ranges
checkFootprint env seen (OnTrips trips u access) = do
  extents <- traverse value trips
  when (any (< 0) extents) (refuse (NegativeTrip u))
  if any (== 0) extents then Right seen else case access of
    Published width maxLanes bufCount ix => do
      n <- value width
      (next, (lo, hi)) <- range seen ix
      unless (0 <= lo && hi < n && n <= cast maxLanes && n <= cast bufCount)
        (refuse (OutsidePublished u))
      Right next
    Collective axes lane => do
      traverse_ complete axes
      maybe (Right seen) source lane
    VectorAt port t ix => do
      (next, (lo, hi)) <- range seen ix
      budget port t lo hi $> next
    ViewAt slot t starts axes => do
      sVals <- traverse value starts
      startsRange <- checkBacking (i64RangeSum (map (\x => (x, x)) sVals))
      (next, ds) <- project seen axes
      (totLo, totHi) <- checkBacking (i64RangeSum ds >>= i64RangeAdd startsRange)
      budget (AtSlot slot) t totLo totHi $> next
  where
    value : IndexValue -> Either PlanFailure Integer
    value (FixedIndex n) = Right n
    value (ScalarAt i) = do
      Just n <- checkBacking (env.scalar i) | Nothing => Left (PlanMissingParam i)
      Right n

    complete : (IndexValue, Nat) -> Either PlanFailure ()
    complete (bound, size) = do
      n <- value bound
      unless (n >= 0 && size > 0 && natMod (cast n) size == 0) (refuse (PartialLanes u))

    range : Ranges -> Coordinate -> Either PlanFailure (Ranges, (Integer, Integer))
    range m (Point x) = do
      i <- value x
      (m,) <$> checkBacking (checkedI64Range (i, i))
    range cache (Sweep n) = do
      m <- value n
      unless (m > 0) (refuse (EmptySweep u))
      (cache,) <$> checkBacking (checkedI64Range (0, m - 1))
    range m (Gather key slot positions) = do
      Nothing <- pure (SM.lookup key m) | Just r => Right (m, r)
      (next, (lo, hi)) <- range m positions
      unless (lo >= 0 && lo <= hi) (refuse (BadGather slot))
      Just keys <- checkBacking (env.indexBounds slot (cast lo) (S (cast hi))) | Nothing => Left (PlanStorageError (MissingIndex slot))
      r <- checkBacking (checkedI64Range (cast keys.low, cast keys.high))
      Right (SM.insert key r next, r)
    range m (CoordBin key op x y) = do
      Nothing <- pure (SM.lookup key m) | Just r => Right (m, r)
      (left, rA@(a0, a1)) <- range m x
      (next, rB@(b0, b1)) <- range left y
      r <- case op of
        CUnion => Right (min a0 b0, max a1 b1)
        CAdd => checkBacking (i64RangeAdd rA rB)
        CSub => checkBacking (i64RangeSub rA rB)
        CMul => checkBacking (i64RangeMul rA rB)
        CMin => Right (min a0 b0, min a1 b1)
        CMax => Right (max a0 b0, max a1 b1)
        CEuclidDiv => do
          unless (b0 > 0) (refuse (NonPositiveDivisor u))
          let q0 = euclidDivPos a0 b0; q1 = euclidDivPos a0 b1
              q2 = euclidDivPos a1 b0; q3 = euclidDivPos a1 b1
          checkBacking (checkedI64Range (min (min q0 q1) (min q2 q3), max (max q0 q1) (max q2 q3)))
        CEuclidMod => do
          unless (b0 > 0) (refuse (NonPositiveModulus u))
          Right (0, max 0 (if a0 >= 0 then min a1 (b1 - 1) else b1 - 1))
      Right (SM.insert key r next, r)

    source : Coordinate -> Either PlanFailure Ranges
    source ix = do
      (next, (lo, hi)) <- range seen ix
      unless (lo >= 0 && hi < 32) (refuse (BadShuffle u)) $> next

    project : Ranges -> List (Coordinate, IndexValue, IndexValue) -> Either PlanFailure (Ranges, List (Integer, Integer))
    project m [] = Right (m, [])
    project m ((index, extent, stride) :: rest) = do
      (next, (lo, hi)) <- range m index
      n <- value extent
      unless (lo >= 0 && hi < n) (refuse (OutsideView u))
      s <- value stride
      d <- checkBacking (i64RangeMul (lo, hi) (s, s))
      (done, ds) <- project next rest
      Right (done, d :: ds)

    budget : StoragePort -> Ty -> Integer -> Integer -> Either PlanFailure ()
    budget port t lo hi = when (hi >= lo) $ do
      unless (lo >= 0) (refuse (NegativeBacking u))
      checkBacking (checkSpan env port t (S (cast hi)))

data LaunchStorage
  = ArrayDomains ArrayKernel
  | ProductDomains ContractionDesc DenseBounds ProductColumns
  | DirectDomains (List (Nat, Ty, StorageDomain)) (List Footprint)

record Realization (0 p : GpuProfileId) where
  constructor Realized
  indexed : IndexedGraph
  ports : List KernelParam
  mapping : LaunchMapping p
  rights : FpContract
  storage : LaunchStorage
  scratch : SM.SortedMap UOpId SharedBuffer
  bill : StaticBill
  admitted : StaticAdmitted p bill

realize : (p : GpuProfileId) -> PlanRequest p -> VerifiedKernel -> Either PlanFailure (Realization p)

export
data GpuKernelSpec : (p : GpuProfileId) -> Type where
  MkGpuKernelSpec :
    (kernel : VerifiedKernel) -> (0 req : PlanRequest p) ->
    (0 target : hwTargetId (kernelTarget kernel) = TgtGpu p) ->
    (r : Realization p) -> (0 selected : realize p req kernel = Right r) -> GpuKernelSpec p

realization : GpuKernelSpec p -> Realization p
realization (MkGpuKernelSpec _ _ _ r _) = r

export plannedKernel : GpuKernelSpec p -> VerifiedKernel
plannedKernel (MkGpuKernelSpec k _ _ _ _) = k
export
0 plannedRequest : GpuKernelSpec p -> PlanRequest p
plannedRequest (MkGpuKernelSpec _ req _ _ _) = req
export
0 plannedTarget : (s : GpuKernelSpec p) -> hwTargetId (kernelTarget (plannedKernel s)) = TgtGpu p
plannedTarget (MkGpuKernelSpec _ _ target _ _) = target

export (.profile)        : {p : GpuProfileId} -> GpuKernelSpec p -> GpuProfileId
(.profile) {p} _ = p
export (.body)           : GpuKernelSpec p -> FnGraph
(.body) spec = (plannedKernel spec).graph
export
0 plannedBody : (s : GpuKernelSpec p) -> s.body = (plannedKernel s).graph
plannedBody _ = Refl
export indexKernel       : GpuKernelSpec p -> IndexedGraph
indexKernel spec = (realization spec).indexed
export (.params)         : GpuKernelSpec p -> List KernelParam
(.params) spec = (realization spec).ports
export (.launch)         : GpuKernelSpec p -> LaunchMapping p
(.launch) spec = (realization spec).mapping
export requiredArithmetic : GpuKernelSpec p -> FpContract
requiredArithmetic spec = (realization spec).rights
export (.buffers)        : GpuKernelSpec p -> List SharedBuffer
(.buffers) spec = SM.values (realization spec).scratch
export (.staticBill)     : GpuKernelSpec p -> StaticBill
(.staticBill) spec = (realization spec).bill
export (.staticAdmitted) : (spec : GpuKernelSpec p) -> StaticAdmitted p spec.staticBill
(.staticAdmitted) spec = (realization spec).admitted
export (.sharedMemBytes) : GpuKernelSpec p -> Nat
(.sharedMemBytes) spec = spec.staticBill.staticSharedBytes + spec.staticBill.dynamicSharedBytes

-- A slot used for both inputs must meet both accesses. Scalar arguments,
-- ancillary buffers and the optional return keep their own natural ABI.
export launchParams : GpuKernelSpec p -> List (KernelParam, Nat)
launchParams spec =
  let ps = if (indexKernel spec).hasImplicitOut
              then spec.params ++ [MkKernelParam "out_result" (TLArray 1 spec.body.retTy) ParamReadWrite Unique]
              else spec.params
      align : Nat -> Nat -> Nat
      align = case spec.launch of
        MapTiledMma m => case m.engine of
          AmpereMatrix _ => \i,w => if i == m.desc.lhsSlot || i == m.desc.rhsSlot then ampereCopyBytes else w
          AppleMatrix =>
            let (a,b,c) = applePairs m
            in \i,w => if (a && i == m.desc.lhsSlot) || (b && i == m.desc.rhsSlot) || (c && i == m.desc.outBufSlot)
                          then 2 * w else w
          _ => const id
        _ => const id
  in zipWith (\i,pr => (pr, align i (naturalAlignment pr))) [0 .. length ps] ps

-- This union is a requirement on the caller. It cannot authorize a
-- transformation on another fold. Each fold keeps its own law and seed.
export
combineRights : FpContract -> FpContract -> FpContract
combineRights a b =
  MkFpContract (a.allowFma || b.allowFma) (a.allowReassoc || b.allowReassoc)
               (a.allowScaleFactor || b.allowScaleFactor) (a.allowApproxMath || b.allowApproxMath)
               (a.allowAccWiden || b.allowAccWiden)

requirements : (FpContract, Bool) -> UOpNode -> (FpContract, Bool)
requirements state@(law, warp) node = case node.instr of
  InstReduce _ fp _ => (combineRights law fp, warp)
  InstAlu AluFma => ({allowFma := True} law, warp)
  InstSync ArriveWarp => (law, True)
  InstShuffle _ => (law, True)
  _ => state

public export
data DeviceFault
  = DeviceAddress IndexAddressError | DeviceSpine SpineOrderError
  | DuplicateKernel String | MissingParam String Nat | ArithmeticDenied FpContract FpContract
  | MissingValue UOpId | MissingStatement UOpId | UnavailableOperand UOpId
  | MissingRegion RegionId | MissingTerminator RegionId UOpId | BadLabel RegionId
  | MissingScratch UOpId | MissingView UOpId | RegionDepth RegionId | PendingJoinDepth Nat
  | BadArity UOpId Op Nat | UnsupportedAlu UOpId AluOp Ty Nat | UnsupportedOp UOpId Op
  | BadBitcast UOpId Ty Ty | UnboundJump UOpId UOpId | BadTransfer RegionId RegionId
  | InvisibleJoin RegionId | UndeclaredLoop RegionId | JumpType UOpId | JumpArity RegionId
  | MissingInduction RegionId | BadReduction UOpId | BadExtent UOpId
  | OuterWarp UOpId | BadAxis AxisKind | UnplannedRange UOpId

public export
Show DeviceFault where
  show (DeviceAddress e) = show e
  show (DeviceSpine e) = show e
  show (DuplicateKernel name) = "duplicate GPU kernel name " ++ name
  show (MissingParam name i) = name ++ ": missing parameter " ++ show i
  show (ArithmeticDenied law grant) = "GPU arithmetic requires " ++ show law ++ ", granted " ++ show grant
  show (MissingValue u) = "missing GPU value v" ++ show u
  show (MissingStatement u) = "missing GPU statement v" ++ show u
  show (UnavailableOperand u) = "GPU operand v" ++ show u ++ " unavailable at demand"
  show (MissingRegion r) = "missing GPU region r" ++ show r
  show (MissingTerminator r u) = "missing terminator v" ++ show u ++ " in r" ++ show r
  show (BadLabel r) = "invalid GPU label declaration r" ++ show r
  show (MissingScratch u) = "missing scratch allocation v" ++ show u
  show (MissingView u) = "missing GPU view v" ++ show u
  show (RegionDepth r) = "region nesting exceeded graph region count at r" ++ show r
  show (PendingJoinDepth n) = "pending join depth exceeded at " ++ show n
  show (BadArity u op n) = "invalid " ++ opName op ++ " arity " ++ show n ++ " at v" ++ show u
  show (UnsupportedAlu u op t n) = "unsupported " ++ aluOpName op ++ " " ++ show t ++ " arity " ++ show n ++ " at v" ++ show u
  show (UnsupportedOp u op) = "unsupported " ++ opName op ++ " at v" ++ show u
  show (BadBitcast u a b) = "invalid bitcast from " ++ show a ++ " to " ++ show b ++ " at v" ++ show u
  show (UnboundJump a v) = "unbound GPU jump operand v" ++ show v ++ " for v" ++ show a
  show (BadTransfer r s) = "jump outside active loop or owner from r" ++ show r ++ " to r" ++ show s
  show (InvisibleJoin r) = "jump to invisible join r" ++ show r
  show (UndeclaredLoop r) = "undeclared loop entry r" ++ show r
  show (JumpType v) = "jump argument type mismatch at v" ++ show v
  show (JumpArity r) = "jump argument count mismatch at r" ++ show r
  show (MissingInduction r) = "missing induction variable in r" ++ show r
  show (BadReduction u) = "malformed reduction v" ++ show u
  show (BadExtent u) = "range requires one extent at v" ++ show u
  show (OuterWarp u) = "warp axis must be innermost at v" ++ show u
  show (BadAxis axis) = "unsupported range axis " ++ axisKindName axis
  show (UnplannedRange u) = "unplanned parallel range v" ++ show u

export scratchAt : GpuKernelSpec p -> UOpId -> Either DeviceFault SharedBuffer
scratchAt spec u = maybe (Left (MissingScratch u)) Right (SM.lookup u (realization spec).scratch)

export
requireArithmetic : FpContract -> GpuKernelSpec p -> Either DeviceFault FpContract
requireArithmetic grant spec =
  let law = requiredArithmetic spec
  in if combineRights grant law == grant then Right law
     else Left (ArithmeticDenied law grant)

public export
sanitizeKernelName : String -> String
sanitizeKernelName raw =
  let cs = map (\c => if isAlphaNum c || c == '_' then c else '_') (unpack raw)
  in case cs of
       []       => "idris_kernel"
       (c :: _) => if isDigit c then "k_" ++ pack cs else pack cs

export (.name) : GpuKernelSpec p -> String
(.name) spec = sanitizeKernelName spec.body.fnName

export
emitKernelBatch : (DeviceFault -> e) -> (GpuKernelSpec p -> Either e a) -> List (GpuKernelSpec p) -> Either e (List a)
emitKernelBatch fault emit = go SS.empty []
  where
    go : SS.SortedSet String -> List a -> List (GpuKernelSpec p) -> Either e (List a)
    go _ acc [] = Right (reverse acc)
    go seen acc (k :: ks) =
      let name = k.name in
      if SS.contains name seen then Left (fault (DuplicateKernel name))
      else do res <- emit k; go (SS.insert name seen) (res :: acc) ks

export (.usesTensorMma) : GpuKernelSpec p -> Bool
(.usesTensorMma) spec = case spec.launch of MapTiledMma _ => True; _ => False

export (.blockX) : GpuKernelSpec p -> Nat
(.blockX) spec = fst (launchBlockDims spec.launch)

export (.blockY) : GpuKernelSpec p -> Nat
(.blockY) spec = fst (snd (launchBlockDims spec.launch))

-- 7. Pure Indexed Graph, Control Transfer & Range Utilities

public export findNodeM    : IndexedGraph -> UOpId -> Maybe UOpNode
findNodeM ig u = SM.lookup u ig.nodeMap
public export findRgnM     : IndexedGraph -> RegionId -> Maybe RegionNode
findRgnM ig r = SM.lookup r ig.rgnMap
public export findValueTyM : IndexedGraph -> UOpId -> Maybe Ty
findValueTyM ig u = case findNodeM ig u of
  Just n  => Just n.ty
  Nothing => map (\(_, _, a) => a.argTy) (SM.lookup u ig.argMap)

export valueTyM : IndexedGraph -> UOpId -> Either DeviceFault Ty
valueTyM ig u = maybe (Left (MissingValue u)) Right (findValueTyM ig u)

public export data GpuSite = BindLabel RegionNode | EmitBinding UOpNode

export gpuBinding : IndexedGraph -> UOpId -> Either DeviceFault GpuSite
gpuBinding ig sid = maybe (Left (MissingStatement sid)) (Right . EmitBinding) (findNodeM ig sid)

export gpuSpine : IndexedGraph -> RegionNode -> Either DeviceFault (List GpuSite)
gpuSpine ig r = either (Left . DeviceSpine) (traverse resolve) (orderedSpine r)
  where
    resolve : SpineItem -> Either DeviceFault GpuSite
    resolve (Execute sid) = gpuBinding ig sid
    resolve (Declare rid) = do
      Just child <- pure (findRgnM ig rid) | Nothing => Left (MissingRegion rid)
      unless (child.parent == Just r.rgnId && isLabelKind child.kind) (Left (BadLabel rid))
      pure (BindLabel child)

export gpuArms : List (Integer, RegionId) -> RegionId -> List (RegionId, List Integer)
gpuArms arms def = SM.toList (foldr add SM.empty arms)
  where
    add : (Integer, RegionId) -> SM.SortedMap RegionId (List Integer) -> SM.SortedMap RegionId (List Integer)
    add (key, r) m = if r == def then m else SM.insert r (key :: fromMaybe [] (SM.lookup r m)) m

public export
record GpuJump where
  constructor MkGpuJump
  transfer : TransferClass
  moves    : List (BlockArg, UOpId)

public export PendingJoin : Type -> Type
PendingJoin binding = (RegionNode, SM.SortedMap UOpId binding)

-- gpuSpine checked the declaring parent. A region's joins form the top
-- segment of the stack, above the still-visible joins of its ancestors.
export localJoin : RegionId -> List (PendingJoin binding) ->
                   Maybe (RegionId, SM.SortedMap UOpId binding, List (PendingJoin binding))
localJoin owner ((r, scope) :: rest) = guard (r.parent == Just owner) $> (r.rgnId, scope, rest)
localJoin _ [] = Nothing

export gpuJump : IndexedGraph -> RegionNode -> List RegionId -> List (PendingJoin binding) ->
                 RegionId -> List UOpId -> Either DeviceFault GpuJump
gpuJump ig source loops joins dest actuals = do
  Just target <- pure (findRgnM ig dest) | Nothing => Left (MissingRegion dest)
  Just kind <- pure (transferClass source.rgnId loops target) | Nothing => Left (BadTransfer source.rgnId dest)
  case kind of
    EnterJoin  => unless (anyList (\(r, _) => r.rgnId == dest) joins) (Left (InvisibleJoin dest))
    EnterLoop  => unless (anyList ((== dest) . snd) source.decls) (Left (UndeclaredLoop dest))
    RepeatLoop => Right ()
  MkGpuJump kind <$> pair target.args actuals
  where
    pair : List BlockArg -> List UOpId -> Either DeviceFault (List (BlockArg, UOpId))
    pair [] [] = Right []
    pair (a :: ps) (v :: vs) = do
      unless (findValueTyM ig v == Just a.argTy) (Left (JumpType v))
      ((a, v) ::) <$> pair ps vs
    pair _ _ = Left (JumpArity dest)

public export data ElementDim = ElementX | ElementY
public export data ThreadIndex = BindGlobal ElementDim | BindLocal ElementDim | BindWarp
public export data RangeBinding = PerThread ThreadIndex | BindSeqLoop Bool

induction : GpuKernelSpec p -> RegionId -> Either DeviceFault UOpId
induction spec body =
  maybe (Left (MissingInduction body)) Right
        (findRgnM (indexKernel spec) body >>= singleInduction)

export plannedReduction : GpuKernelSpec p -> UOpNode -> Either DeviceFault (Reduction, UOpId)
plannedReduction spec n = do
  Just red <- pure (viewReduction n) | _ => Left (BadReduction n.nodeId)
  pure (red, !(induction spec red.bodyId))

elementAxis : LaunchMapping p -> UOpId -> Maybe (ElementDim, ElementAxis)
elementAxis (MapElement1D x) u = guard (u == x.site) $> (ElementX, x)
elementAxis (MapElement2D y x) u = if u == y.site then Just (ElementY, y) else guard (u == x.site) $> (ElementX, x)
elementAxis _ _ = Nothing

export plannedRange : GpuKernelSpec p -> UOpNode -> Either DeviceFault (RangeBinding, UOpId, RegionId, UOpId)
plannedRange spec n = do
  (InstRange axis body, [ext]) <- pure (n.instr, n.src) | _ => Left (BadExtent n.nodeId)
  iv <- induction spec body
  binding <- case axis of
    AxisLoop   => Right (BindSeqLoop False)
    AxisUnroll => Right (BindSeqLoop True)
    AxisGlobal => PerThread . BindGlobal <$> dim spec.launch
    AxisLocal  => PerThread . BindLocal <$> dim spec.launch
    AxisWarp   => do
      ElementX <- dim spec.launch | _ => Left (OuterWarp n.nodeId)
      Right (PerThread BindWarp)
    _          => Left (BadAxis axis)
  pure (binding, ext, body, iv)
  where
    dim : LaunchMapping p -> Either DeviceFault ElementDim
    dim mapping = maybe (Left (UnplannedRange n.nodeId)) (Right . fst) (elementAxis mapping n.nodeId)

public export rootParamIdM : IndexedGraph -> RegionId -> Nat -> Maybe UOpId
rootParamIdM ig rootR slot = findRgnM ig rootR >>= (\r => map (.argId) (listNth slot r.args))

indexViews : IndexedGraph -> List UOpNode -> Maybe (SM.SortedMap UOpId StridedView)
indexViews ig nodes = foldlM (visit nodes) SM.empty nodes
  where
    visit : List UOpNode -> SM.SortedMap UOpId StridedView -> UOpNode -> Maybe (SM.SortedMap UOpId StridedView)
    visit [] _ _ = Nothing
    visit (_ :: rest) seen n = case n.instr of
      InstArrayView _ => do
        Nothing <- pure (SM.lookup n.nodeId seen) | Just _ => Just seen
        view <- viewLayout n
        parents <- case findNodeM ig view.base of Just p => visit rest seen p; Nothing => pure seen
        pure (SM.insert n.nodeId (attachParent view (SM.lookup view.base parents)) parents)
      _ => pure seen

export gpuView : IndexedGraph -> UOpId -> Either DeviceFault StridedView
gpuView ig id = maybe (Left (MissingView id)) Right (SM.lookup id ig.views)

export gpuExpression : UOpNode -> Bool
gpuExpression n = case n.instr of
  InstArrayView _ => True; InstArrayIndex => True; _ => opRole n.op == RolePure

||| Resolve grid extent without sign-flipping W64 bitcast stripping.
export resolveGridExtent : IndexedGraph -> RegionId -> Nat -> UOpId -> Maybe AffineBound
resolveGridExtent _  _     Z       _ = Nothing
resolveGridExtent ig rootR (S lim) u = do
  Just nd <- pure (findNodeM ig u)
    | Nothing => do
        (owner, slot, arg) <- SM.lookup u ig.argMap
        guard (owner == rootR)
        TInt _ _ <- pure arg.argTy | _ => Nothing
        pure (BoundArg slot)
  case (nd.instr, nd.src) of
    (InstConst (CBits w s raw), []) => let v = interpBits w s raw in guard (v >= 0) $> BoundNat (cast v)
    (InstCast CastNumWiden, [src])  => resolveGridExtent ig rootR lim src
    (InstCast CastZExt, [src])      => do
      TInt _ Unsigned <- findValueTyM ig src | _ => Nothing
      resolveGridExtent ig rootR lim src
    (InstCast CastSExt, [src])      => do
      TInt _ Signed <- findValueTyM ig src | _ => Nothing
      resolveGridExtent ig rootR lim src
    (InstCast CastBitcast, [src])   => do
      TInt w1 s1 <- findValueTyM ig src | _ => Nothing
      TInt w2 s2 <- pure nd.ty | _ => Nothing
      guard (w1 == w2 && s1 == s2)
      resolveGridExtent ig rootR lim src
    _ => Nothing

-- 8. Unified Single-Authority Planning (`planGpuKernel`) & Dynamic Binding (`bindLaunch`)

rootSlotM : IndexedGraph -> RegionNode -> OwnershipMode -> UOpId -> Maybe Nat
rootSlotM ig root mode u = do
  (home, slot, arg) <- SM.lookup u ig.argMap
  guard (home == root.rgnId && arg.argMode == mode)
  pure slot

isLaunchAxis : UOpNode -> Bool
isLaunchAxis n = case n.instr of
  InstRange AxisGlobal _ => True; InstRange AxisLocal _ => True; InstRange AxisWarp _ => True; _ => False

record Trip where
  constructor Step
  site   : UOpNode
  extent : UOpId

Spans : Type
Spans = SM.SortedMap RegionId Trip

||| Keep each computed coordinate keyed by its defining occurrence.
footprints : (p : GpuProfileId) -> FnGraph -> IndexedGraph -> RegionNode -> SM.SortedMap UOpId SharedBuffer ->
             SM.SortedMap Nat OutputWrites -> LaunchMapping p -> Bool -> Either PlanFailure (List Footprint)
footprints p fg ig root scratch written launch partitioned = do
  let (bounded, spans) = foldl count (True, SM.empty) fg.nodes
  case launch of
    MapScalar => Right ()
    _ => traverse_ checkSpin fg.regions
  let coordMap = buildCoords spans fg.nodes
  when (gpuBackend p == BackendMetal && any unsupportedFence fg.nodes)
       (Left (PlanLegalityError ErrUnsupportedFence))
  reverse <$> foldlM (plan bounded spans coordMap) [] fg.nodes
  where
    count : (Bool, Spans) -> UOpNode -> (Bool, Spans)
    count acc@(ok, spans) n = case (n.instr, n.src) of
      (InstRange _ rid, [e])       => (ok, SM.insert rid (Step n e) spans)
      (InstReduce _ _ rid, [e, _]) => (ok, SM.insert rid (Step n e) spans)
      (InstJump dest, _)           => (ok && isJust (findRgnM ig dest >>= transferClass n.home []), spans)
      _ => acc

    checkSpin : RegionNode -> Either PlanFailure ()
    checkSpin rn = when (rn.kind == RgnLoop) $ do
      let hasSpinOp = any (\sid => case findNodeM ig sid of
            Just nd => case nd.instr of
              InstExchange _ _      => True
              InstLoad              => case nd.src of
                [buf, _] => isJust (rootSlotM ig root Unique buf)
                _ => False
              _ => False
            Nothing => False) rn.stmts
      when hasSpinOp (Left (PlanLegalityError ErrGridSpinForbidden))

    unsupportedFence : UOpNode -> Bool
    unsupportedFence n = case n.instr of
      InstSync FenceDevice => True
      InstSync FenceSystem => True
      _ => False

    value : UOpId -> Maybe IndexValue
    value u = case constI64InMap ig.nodeMap u of
      Just n  => Just (FixedIndex n)
      Nothing => do (rid, slot, _) <- SM.lookup u ig.argMap; guard (rid == fg.root); pure (ScalarAt slot)

    trips : Spans -> List RegionNode -> RegionId -> List IndexValue
    trips _ [] _ = []
    trips counts (_ :: rest) rid =
      let outer = maybe [] (trips counts rest) (findRgnM ig rid >>= parent)
      in maybe outer (:: outer) (SM.lookup rid counts >>= (value . extent))

    coordBinOp : AluOp -> Maybe CoordBinOp
    coordBinOp AluAdd = Just CAdd; coordBinOp AluSub = Just CSub; coordBinOp AluMul = Just CMul
    coordBinOp AluMin = Just CMin; coordBinOp AluMax = Just CMax
    coordBinOp AluEuclidDiv = Just CEuclidDiv; coordBinOp AluEuclidMod = Just CEuclidMod
    coordBinOp _ = Nothing

    coordAt : SM.SortedMap UOpId Coordinate -> UOpId -> Maybe Coordinate
    coordAt cm u = SM.lookup u cm <|> (Point <$> value u)

    buildCoords : Spans -> List UOpNode -> SM.SortedMap UOpId Coordinate
    buildCoords counts = foldl step $ foldl (\m, (u, (r, _, _)) =>
      if r == fg.root then m else maybe m (\v => SM.insert u (Sweep v) m)
        (SM.lookup r counts >>= (value . extent))) SM.empty (SM.toList ig.argMap)
      where
        step : SM.SortedMap UOpId Coordinate -> UOpNode -> SM.SortedMap UOpId Coordinate
        step m n =
          let at = coordAt m
              load = \src, pos => Gather n.nodeId <$> rootSlotM ig root Borrow src <*> at pos
              c = case (n.ty, n.src, n.instr) of
                (TInt W64 Signed, [src, pos], InstLoad) => load src pos
                (TInt W64 Signed, [i], InstCast CastSExt) => do
                  index <- findNodeM ig i
                  (TInt W32 Signed, InstLoad, [src, pos]) <- pure (index.ty, index.instr, index.src) | _ => Nothing
                  load src pos
                (TInt W64 Signed, [a, b], InstAlu op) => CoordBin n.nodeId <$> coordBinOp op <*> at a <*> at b
                (TInt W64 Signed, [_, t, f], InstWhere) => CoordBin n.nodeId CUnion <$> at t <*> at f
                _ => Nothing
          in maybe m (\v => SM.insert n.nodeId v m) c

    immutable : SM.SortedMap UOpId Coordinate -> UOpId -> List UOpId -> Maybe Access
    immutable cm buf ix = do
      let view = SM.lookup buf ig.views
          raw = maybe buf (.base) view
      slot <- rootSlotM ig root Borrow raw
      TArray _ t <- findValueTyM ig raw | _ => Nothing
      case view of
        Nothing => case ix of
          []  => Just (VectorAt (AtSlot slot) t (Point (FixedIndex 0)))
          [i] => VectorAt (AtSlot slot) t <$> coordAt cm i
          _   => Nothing
        Just v => do
          Right (_, origins, terms) <- pure (viewIndexAxes v ix) | Left _ => Nothing
          starts <- traverse value origins
          axes <- traverse (\(i, e, s) => [| (,,) (coordAt cm i) (value e) (value s) |]) terms
          pure (ViewAt slot t starts axes)

    shared : Spans -> SharedBuffer -> UOpNode -> UOpId -> Coordinate -> Maybe Access
    shared counts b n ix c = do
      MapElement1D x <- pure launch | _ => Nothing
      writer <- findNodeM ig x.site
      guard (writer.home == fg.root)
      (InstRange _ rid, [lim]) <- pure (writer.instr, writer.src) | _ => Nothing
      body <- findRgnM ig rid
      iv <- singleInduction body
      let local = VectorAt (ScratchBytes (b.count * deviceStride b.ty)) b.ty c
      if n.op == OpStore
        then guard (n.home == rid && ix == iv) $> local
        else case under fg.regions rid n of
          Just site => guard (ix == iv && any stored (takeWhile (/= site) body.stmts)) $> local
          Nothing => do
            site <- under fg.regions fg.root n
            let before = takeWhile (/= site) root.stmts
            guard (any stored body.stmts && any barrier (dropWhile (/= x.site) before))
            pure (Published !(value lim) x.width b.count c)
      where
        under : List RegionNode -> RegionId -> UOpNode -> Maybe UOpId
        under [] _ _ = Nothing
        under (_ :: rest) r stmt = if stmt.home == r then Just stmt.nodeId
          else SM.lookup stmt.home counts >>= (\owner => under rest r owner.site)

        stored : UOpId -> Bool
        stored u = case map viewNode (findNodeM ig u) of Just (_, [buf, _, _], InstStore) => buf == b.node; _ => False

        barrier : UOpId -> Bool
        barrier u = map (.instr) (findNodeM ig u) == Just (InstSync ArriveCta)

    linear : Spans -> SM.SortedMap UOpId Coordinate -> UOpNode -> UOpId -> UOpId -> Maybe Access
    linear counts cm n buf ix = do
      c <- coordAt cm ix
      case SM.lookup buf scratch of
        Just b => case b.space of
          BlockTile => shared counts b n ix c
          _         => pure (VectorAt (ScratchBytes (b.count * deviceStride b.ty)) b.ty c)
        Nothing => do
          slot <- rootSlotM ig root Borrow buf <|> rootSlotM ig root Unique buf
          TLArray 1 t <- findValueTyM ig buf | _ => Nothing
          case (launch, SM.lookup slot written) of
            (MapScalar, _) => pure ()
            (_, Just w)    => guard (w.common == Just ix)
            _              => pure ()
          pure (VectorAt (AtSlot slot) t c)

    participation : Spans -> Bool -> List RegionNode -> RegionId -> Maybe (List (IndexValue, Nat))
    participation _ _ [] _ = Nothing
    participation counts warp (_ :: rest) r =
      if r == fg.root then Just [] else do
        step <- SM.lookup r counts
        bound <- value step.extent
        parents <- participation counts warp rest step.site.home
        if not (isLaunchAxis step.site) then pure parents else do
          (dim, axis) <- elementAxis launch step.site.nodeId
          let (bx, by, _) = launchBlockDims launch
          when warp (guard (warpDivisible2D 32 bx by))
          let size = if not warp then axis.width else case dim of
                ElementX => min bx 32
                ElementY => max 1 (natDiv 32 bx)
          pure ((bound, size) :: parents)

    plan : Bool -> Spans -> SM.SortedMap UOpId Coordinate -> List Footprint -> UOpNode -> Either PlanFailure (List Footprint)
    plan bounded counts cm acc n = case (n.instr, n.src) of
      (InstSync ArriveWarp, []) => need $ do
        guard bounded
        pure (Collective !(participation counts True fg.regions n.home) Nothing)
      (InstSync ArriveCta, []) => need $ do
        guard bounded
        pure (Collective !(participation counts False fg.regions n.home) Nothing)
      (InstShuffle mode, [_, lane]) => need $ do
        guard bounded
        src <- case mode of ShflBroadcast => map Point (value lane); _ => coordAt cm lane
        pure (Collective !(participation counts True fg.regions n.home) (Just src))
      (InstArrayIndex, buf :: ix) => need (immutable cm buf ix)
      (InstLoad, [buf, ix])       => need (linear counts cm n buf ix)
      (InstStore, [buf, ix, _])   => if partitioned && isJust (rootSlotM ig root Unique buf) then Right acc
                                     else need (linear counts cm n buf ix)
      _ => Right acc
      where
        need : Maybe Access -> Either PlanFailure (List Footprint)
        need Nothing = refuse (UnknownAccess n.nodeId)
        need (Just access) = Right (OnTrips (trips counts fg.regions n.home) n.nodeId access :: acc)

matchExtentM : IndexedGraph -> RegionNode -> UOpId -> Maybe ()
matchExtentM ig root u = do
  guard (findValueTyM ig u == Just (TInt W64 Signed))
  case constI64InMap ig.nodeMap u of
    Just c  => guard (c >= 0)
    Nothing => map (const ()) (rootSlotM ig root Borrow u)

rowStep : IndexedGraph -> RegionNode -> RegionId -> (UOpId -> Bool) -> UOpId -> Maybe ()
rowStep ig root rid owns u = do
  n <- findNodeM ig u
  guard (n.home == rid)
  case (n.instr, n.src) of
    (InstStore, [b, i, _]) => guard (owns i) *> (rootSlotM ig root Unique b $> ())
    (InstLoad, [buf, _])   => map (const ()) (rootSlotM ig root Borrow buf)
    (InstArrayView _, _)   => rootSlotM ig root Borrow (maybe u (.base) (SM.lookup u ig.views)) $> ()
    (InstArrayIndex, b::_) => rootSlotM ig root Borrow (maybe b (.base) (SM.lookup b ig.views)) $> ()
    _                      => guard (opRole n.op == RolePure)

admitFold : IndexedGraph -> UOpId -> UOpId -> Reduction -> Maybe CooperativeFold
admitFold ig owner iv red with (paddingOf ig.nodeMap red) proof valid
  admitFold ig owner iv red | Nothing  = Nothing
  admitFold ig owner iv red | Just pad = Just (MkCooperativeFold owner iv red pad ig.nodeMap valid)

matchFold : IndexedGraph -> RegionNode -> RegionId -> UOpNode -> Maybe CooperativeFold
matchFold ig root work n = do
  red <- viewReduction n
  guard (n.home == work)
  body <- findRgnM ig red.bodyId
  guard (body.kind == RgnReduceBody && body.parent == Just work)
  iv <- singleInduction body
  valueTy <- returnedValue ig.nodeMap body >>= findValueTyM ig
  guard (valueTy == red.accTy)
  traverse_ (rowStep ig root red.bodyId (const False)) body.stmts
  admitFold ig n.nodeId iv red

matchWarpReduceGraph : FnGraph -> IndexedGraph -> RegionNode -> RegionNode -> Maybe UOpId -> Maybe WarpReduceMatch
matchWarpReduceGraph fg ig root work row = do
  [red] <- pure (filter (\n => n.op == OpReduce) fg.nodes) | _ => Nothing
  reduction <- matchFold ig root work.rgnId red
  let (before, rest) = break (== red.nodeId) work.stmts
  (_ :: after) <- pure rest | _ => Nothing
  traverse_ (rowStep ig root work.rgnId (const False)) before
  traverse_ (rowStep ig root work.rgnId (maybe (const True) (==) row)) after
  pure (MkWarpReduceMatch reduction before after)

matchRowWrite : IndexedGraph -> RegionNode -> RegionId -> Maybe UOpId -> List UOpNode -> Maybe RowWrite
matchRowWrite ig root wid row nodes = case nodes of
  [n] => case n.instr of
    InstRange axis bid => do
      guard (n.home == wid && (axis == AxisLoop || axis == AxisUnroll || (isNothing row && (axis == AxisGlobal || axis == AxisLocal))))
      [width] <- pure n.src | _ => Nothing
      matchExtentM ig root width
      body <- findRgnM ig bid
      guard (body.kind == RgnRangeBody && body.parent == Just wid && unitReturn ig.nodeMap body)
      col <- singleInduction body
      stores <- traverse (findNodeM ig) body.stmts
      guard (any (\s => s.op == OpStore) stores)
      let colAddr = \ix => maybe (ix == col) (\r => denseIndex ig.nodeMap r width col ix) row
      traverse_ (rowStep ig root bid colAddr) body.stmts
      pure (ColumnLoop body col width)
    _ => leader
  _ => leader
  where
    leader : Maybe RowWrite
    leader = do
      guard (any (\s => s.op == OpStore) nodes)
      let post = map (.nodeId) nodes
      traverse_ (rowStep ig root wid (maybe (const True) (==) row)) post
      pure (LeaderStores post)

matchMetalGroup : (p : GpuProfileId) -> {auto 0 isMetal : gpuBackend p = BackendMetal} ->
                  FnGraph -> IndexedGraph -> Nat -> Either PlanFailure (LaunchMapping p)
matchMetalGroup p {isMetal} fg ig bx = maybe (refuse GroupForm) Right $ do
  guard (bx > 0 && natMod bx 32 == 0 && rowPartialCount bx <= 32)
  root <- findRgnM ig fg.root
  guard (fg.retTy == TUnit && root.kind == RgnFnBody && isNothing root.parent && unitReturn ig.nodeMap root)
  case root.stmts of
    [sid] => do
      rng <- findNodeM ig sid
      (InstRange AxisGlobal wid, [rows]) <- pure (rng.instr, rng.src) | _ => Nothing
      guard (rng.home == fg.root)
      matchExtentM ig root rows
      work <- findRgnM ig wid
      guard (work.kind == RgnRangeBody && work.parent == Just fg.root && unitReturn ig.nodeMap work)
      row <- singleInduction work
      plan <- chain root work (Just row)
      ext <- resolveGridExtent ig fg.root (S (length fg.nodes)) rows
      pure (MapGroupPerRow {isMetal} ext bx row rows plan)
    _ => MapSingleGroup {isMetal} bx <$> chain root root Nothing
  where
    chain : RegionNode -> RegionNode -> Maybe UOpId -> Maybe RowFoldPlan
    chain root work row = do
      nodes <- traverse (findNodeM ig) work.stmts
      let (reds, post) = span (\n => n.op == OpReduce) nodes
      guard (length reds >= 2)
      folds <- traverse (matchFold ig root work.rgnId) reds
      guard (all (\f => tyElemBytes f.red.accTy == 4 && tySupportsWarpSimdCombine BackendMetal f.red.accTy) folds)
      write <- matchRowWrite ig root work.rgnId row post
      let outer = if isJust row then [root.rgnId, work.rgnId] else [root.rgnId]
          last  = case write of LeaderStores _ => []; ColumnLoop r _ _ => [r.rgnId]
          ids = outer ++ map (\f => f.red.bodyId) folds ++ last
      guard (length fg.regions == length ids && sort ids == SM.keys ig.rgnMap)
      let covered = foldl (\s, r => SS.insert r.term s) ig.anchored fg.regions
      guard (all (\n => opRole n.op == RolePure || SS.contains n.nodeId covered) fg.nodes)
      pure (MkRowFoldPlan folds write)

matchWarpLaunch : (p : GpuProfileId) -> FnGraph -> IndexedGraph -> Nat -> Either PlanFailure (LaunchMapping p)
matchWarpLaunch p fg ig bx = maybe (refuse WarpForm) Right $ do
  let bk = gpuBackend p
      warpW = (gpuLimits p).group.subgroupWidth
  root <- findRgnM ig fg.root
  guard (root.kind == RgnFnBody && isNothing root.parent)
  case root.stmts of
    [sid] => do
      s <- findNodeM ig sid
      case (s.instr, s.src) of
        (InstRange AxisGlobal bodyId, [rows]) => do
          guard (fg.retTy == TUnit && length fg.regions == 3 && unitReturn ig.nodeMap root)
          matchExtentM ig root rows
          work <- findRgnM ig bodyId
          guard (work.kind == RgnRangeBody && work.parent == Just fg.root && unitReturn ig.nodeMap work)
          rp <- singleInduction work
          wm <- matchWarpReduceGraph fg ig root work (Just rp)
          guard (tySupportsWarpSimdCombine bk wm.reduction.red.accTy)
          ext <- resolveGridExtent ig fg.root (S (length fg.nodes)) rows
          pure (MapWarpPerRow ext (natDiv bx warpW) rp rows wm)
        _ => single bk root
    _ => single bk root
  where
    single : BackendKind -> RegionNode -> Maybe (LaunchMapping p)
    single bk root = do
      guard (length fg.regions == 2)
      wm <- matchWarpReduceGraph fg ig root root Nothing
      -- Metal forbids TF64 even on single-block global reductions.
      guard (wm.reduction.red.accTy /= TF64 || bk /= BackendMetal)
      guard (bk == BackendMetal || tySupportsWarpSimdCombine bk wm.reduction.red.accTy)
      out <- if ig.hasImplicitOut then map Just (returnedValue ig.nodeMap root) else guard (unitReturn ig.nodeMap root) $> Nothing
      pure (MapGlobalReduce bx out wm)

decision : (choice : Maybe a) -> Maybe (Subset a (\x => choice = Just x))
decision Nothing  = Nothing
decision (Just x) = Just (Element x Refl)

scheduleMma : (p : GpuProfileId) -> IndexedGraph -> VerifiedKernel -> PlanRequest p ->
              Either PlanFailure (LaunchMapping p)
scheduleMma p ig kernel req = do
  ProductForm d seed _ <- pure (kernelForm kernel) | _ => refuse NotContraction
  vs <- case req of
    ReqMatrixFixed sched => mapFst PlanLegalityError (checkContractionSchedule p d seed sched)
    ReqMatrixWinner sku src comp tool tile w =>
      let key = buildMeasuredKey p sku kernel.graph d seed src comp tool tile
      in either (Left . PlanWinnerError) (Right . winnerSchedule) (verifyMeasuredWinner p d seed key w)
    ReqMatrixAuto => mapFst PlanLegalityError (checkContractionSchedule p d seed (defaultGpuSchedule p d))
    _ => refuse NotContraction
  when (isJust d.rowOffSlot) (refuse DynamicRow)
  let Just (Element fmt selected) = decision (mmaFragment p d)
        | Nothing => Left (PlanLegalityError ErrTensorCoreUnsupported)
  let Just (Element engine chosen) = decision (matrixEngine p vs.sched fmt (transposedB d))
        | Nothing => Left (PlanLegalityError (ErrContractionGeometry vs.sched.tileKind vs.sched.threadsX vs.sched.threadsY))
  let needConst = \u => maybe (refuse (StaticOperand u)) Right (constI64InMap ig.nodeMap u)
  m <- needConst d.mExtent
  n <- needConst d.nExtent
  k <- needConst d.kExtent
  ldA <- needConst d.lhsStride
  ldC <- needConst d.outStride
  when (m <= 0 || n <= 0 || k <= 0 || ldA < k || ldC <= 0) (refuse MatrixStrides)
  rhsStor <- case d.rhsStorage of
    RhsStrided tr strideNd => do
      ldB <- needConst strideNd
      when (ldB <= 0) (refuse NonPositiveB)
      Right (RhsStrided tr (cast ldB))
    RhsBlockedN bn => do
      when (bn == 0 || bn /= vs.sched.tileN) (refuse BlockWidth)
      Right (RhsBlockedN bn)
  kind <- case d.form of
    FormDenseSingle => Right CkDenseSingle
    FormGateUpGeGlu upNode => do
      upOff <- needConst upNode
      when (upOff < n) (refuse GateOffset)
      Right (CkGateUpGeGlu (cast upOff))
    FormOnlineVocabStage1 ncNd ccNd invT scSl _ mask pSumSl pWSl pArgSl chunkFpc => do
      nc <- needConst ncNd
      cc <- needConst ccNd
      when (nc <= 0 || cc <= 0 || nc > cast maxGpuUint32 || ldC /= nc) (refuse ChunkBounds)
      Right (CkOnlineVocabStage1 (cast nc) (cast cc) invT scSl (map fst mask) pSumSl pWSl pArgSl chunkFpc)
  let offset = case kind of CkGateUpGeGlu off => off; _ => 0
  case rhsStor of
    RhsStrided tr ldB => do
      let pitch = if tr then cast k else offset + cast n
      when (ldB < pitch) (refuse (PitchB ldB pitch))
    RhsBlockedN bn => when (natMod offset bn /= 0) (refuse GateAlignment)
  let outCols = case kind of CkOnlineVocabStage1 nc _ _ _ _ _ _ _ _ => nc; _ => cast n
  _ <- checkBacking (rowPartition (BoundNat (cast m)) (BoundNat outCols) (BoundNat (cast ldC)))
  let sc = vs.sched
  case engine of
    AppleMatrix => do
      when (alignUpNat (cast m) sc.tileM > maxGpuUint32 || alignUpNat (cast n) sc.tileN > maxGpuUint32)
           (refuse PaddedCoordinates)
      case kind of
        CkOnlineVocabStage1 {} =>
          when (not (n <= 2147483647 && sc.tileM == 64 && sc.tileN == 64
                     && sc.sgM == 2 && sc.sgN == 2 && sc.threadsX == 128 && sc.threadsY == 1))
               (refuse VocabTile)
        _ => Right ()
    Metal4CoopMatrix => do
      RhsStrided _ ldB <- pure rhsStor | _ => refuse StridedB
      when (any (> 2147483647) [m,n,k,ldA,cast ldB,ldC]) (refuse CoopPitches)
    AmpereMatrix _ => warp k n ldA ldC rhsStor
    TcGen05Matrix _ => do
      RhsStrided _ _ <- pure rhsStor | _ => refuse StridedB
      when (mod k 16 /= 0) (refuse AlignK16)
  Right (MapTiledMma (MkCheckedContraction d vs (cast m) (cast n) (cast k)
                        (cast ldA) (cast ldC) kind rhsStor fmt engine (selected, chosen)))
  where
    warp : Integer -> Integer -> Integer -> Integer -> RhsStorage Nat -> Either PlanFailure ()
    warp k n ldA ldC rhs = do
      when (ldA /= k || ldC /= n || mod k 8 /= 0) (refuse WarpPackedK)
      case rhs of
        RhsStrided False ldB => when (ldB /= cast n || mod n 8 /= 0) (refuse WarpPackedN)
        RhsStrided True ldB => when (ldB /= cast k) (refuse WarpTransposed)
        RhsBlockedN _ => refuse StridedB

onePerRow : AffineBound -> OutputWrites -> (Nat, Ty, StorageDomain)
onePerRow count write = (write.slot, write.element, rectangle count (BoundNat 1) (BoundNat 1))

outputDomain : FnGraph -> IndexedGraph -> AffineBound -> AffineBound -> OutputIndex -> Maybe StorageDomain
outputDomain fg ig rows cols (PitchedIndex r p c) = do
  pitch <- affineBound fg p
  pure (Pitched rows cols pitch !(shift r) !(shift c))
  where
    shift : Maybe UOpId -> Maybe AffineBound
    shift Nothing  = Just (BoundNat 0)
    shift (Just u) = resolveGridExtent ig fg.root 1 u
outputDomain _ _ rows cols (InterleavedIndex b) = guard (b > 0) $> Interleaved rows cols b

skippableAxis : FnGraph -> IndexedGraph -> UOpNode -> Bool
skippableAxis fg ig axis = case axis.instr of
  InstRange _ body =>
    let fuel = S (length fg.regions)
    in not ig.hasImplicitOut && all (\n => case n.instr of
         InstRange {} => True; InstReturn => True
         _ => opRole n.op == RolePure || rgnIsDescOf ig.rgnMap fuel n.home body) fg.nodes
  _ => False

checkRows : FnGraph -> IndexedGraph -> List OutputWrites -> UOpNode -> UOpNode -> Maybe (List (Nat, Ty, StorageDomain))
checkRows fg ig writes a b = do
  (InstRange _ outer, [m]) <- pure (a.instr, a.src) | _ => Nothing
  (InstRange _ inner, [n]) <- pure (b.instr, b.src) | _ => Nothing
  guard (b.home == outer && a.home == fg.root)
  i <- findRgnM ig outer >>= singleInduction
  j <- findRgnM ig inner >>= singleInduction
  rows <- affineBound fg m
  cols <- affineBound fg n
  if (isLaunchAxis a && rows == BoundNat 0 && skippableAxis fg ig a) ||
     (isLaunchAxis b && cols == BoundNat 0 && skippableAxis fg ig b)
    then pure []
    else traverse (partition inner i j n rows cols) writes
  where
    partition : RegionId -> UOpId -> UOpId -> UOpId -> AffineBound -> AffineBound ->
                OutputWrites -> Maybe (Nat, Ty, StorageDomain)
    partition inner i j n rows cols write = do
      ix <- write.common
      if ix == i && not (isLaunchAxis b) then Just (onePerRow rows write)
        else if ix == j && not (isLaunchAxis a) then Just (onePerRow cols write)
        else do
          layout <- outputIndex ig.nodeMap ig.rgnMap (S (length fg.regions)) fg.root inner i j n ix
          pure (write.slot, write.element, !(outputDomain fg ig rows cols layout))

elementLaunch : {p : GpuProfileId} -> FnGraph -> IndexedGraph -> List OutputWrites -> Nat ->
                Either PlanFailure (LaunchMapping p, List (Nat, Ty, StorageDomain))
elementLaunch fg ig writes bx = maybe (refuse ElementForm) Right $ do
  ranked <- traverse rank (filter (\n => n.op == OpRange) fg.nodes)
  let ranges = map snd (sortBy (comparing fst) ranked)
  case filter isLaunchAxis ranges of
    [] => Just (MapScalar, [])
    [a] => do
      let width = case a.instr of InstRange AxisWarp _ => 32; _ => bx
      ext <- extent width a
      shapes <- case (ranges, writes) of
        (_, []) => pure []
        (x :: y :: _, _) => guard (isLaunchAxis x || isLaunchAxis y) *> checkRows fg ig writes x y
        _ => do
          InstRange _ body <- pure a.instr | _ => Nothing
          i <- findRgnM ig body >>= singleInduction
          guard (all (\w => w.common == Just i) writes)
          pure (map (onePerRow ext) writes)
      pure (MapElement1D (axis a ext width), shapes)
    [a, b] => do
      shapes <- checkRows fg ig writes a b
      r <- extent elementWidth a
      c <- extent elementWidth b
      pure (MapElement2D (axis a r elementWidth) (axis b c elementWidth), shapes)
    _ => Nothing
  where
    axis : UOpNode -> AffineBound -> Nat -> ElementAxis
    axis n ext width = MkElementAxis n.nodeId (ruleForExtent (if skippableAxis fg ig n then SkipAxis else KeepLeader) ext width) width

    rank : UOpNode -> Maybe (Nat, UOpNode)
    rank n = go (S (length fg.regions)) n.home 0
      where
        go : Nat -> RegionId -> Nat -> Maybe (Nat, UOpNode)
        go Z _ _ = Nothing
        go (S k) cur depth = do
          rn <- findRgnM ig cur
          guard (rn.kind /= RgnReduceBody || not (isLaunchAxis n))
          case rn.parent of Nothing => pure (depth, n); Just pr => go k pr (if rn.kind == RgnRangeBody then S depth else depth)

    extent : Nat -> UOpNode -> Maybe AffineBound
    extent width n = do
      [u] <- pure n.src | _ => Nothing
      ext <- resolveGridExtent ig fg.root (S (length fg.nodes)) u
      case (n.instr, ext) of
        (InstRange AxisGlobal _, _)          => Just ext
        (InstRange AxisLocal _, BoundNat k)  => guard (k <= width) $> ext
        (InstRange AxisWarp _, BoundNat k)   => guard (width == 32 && k <= width) $> ext
        _ => Nothing

||| Preserve exact `ColumnRead` (`WholeChunks` vs `LogicalColumns`) — never
||| silently downgrade eager out-of-bounds reads on `MapTiledMma`.
productStorage : FnGraph -> IndexedGraph -> ContractionDesc ->
                 Either ContractionReject DenseBounds -> Either PlanFailure LaunchStorage
productStorage fg ig vc direct = case direct of
  Right b => Right (ProductDomains vc b SameWidth)
  Left _  => do
    let bound = resolveGridExtent ig fg.root (S (length fg.nodes))
        borrowed = \i => do
          (t, Borrow) <- nthList i fg.params | _ => Nothing
          pure (i, arrayElemTy t)
    let Just bounds = productBounds bound vc | Nothing => refuse NoBounds
    let Just columns = case vc.form of
          FormDenseSingle        => Just SameWidth
          FormGateUpGeGlu offset => SecondSlice <$> bound offset
          FormOnlineVocabStage1 count width _ _ rhs mask _ _ _ _ => do
            maskBind <- traverse (\(i, r) => do (_, t) <- borrowed i; pure (i, t, r)) mask
            [| Partials (bound count) (bound width) (pure rhs) (pure maskBind) |]
          | Nothing => refuse NoColumns
    checkBacking (checkProduct planning vc bounds columns)
    Right (ProductDomains vc bounds columns)

launchSharedBytes : GpuProfileId -> LaunchMapping p -> Nat
launchSharedBytes _ (MapGroupPerRow _ bx _ _ _)  = rowPartialCount bx * 4
launchSharedBytes _ (MapSingleGroup bx _)        = rowPartialCount bx * 4
launchSharedBytes p (MapGlobalReduce bx _ wm) =
  let w = (gpuLimits p).group.subgroupWidth
      el = deviceStride wm.reduction.red.accTy
  in case gpuBackend p of
       BackendPTX => alignUpNat (natDiv bx w * el) 16
       _ => (if tySupportsWarpSimdCombine BackendMetal wm.reduction.red.accTy then w else bx) * el
launchSharedBytes _ _ = 0

cooperativeDomains : FnGraph -> List OutputWrites -> LaunchMapping p -> Maybe (List (Nat, Ty, StorageDomain))
cooperativeDomains fg writes lm = case lm of
  MapGroupPerRow m _ _ _ plan => case plan.output of
    LeaderStores _      => pure (map (onePerRow m) writes)
    ColumnLoop _ _ w    => columns m w
  MapWarpPerRow m _ _ _ _ => pure (map (onePerRow m) writes)
  MapSingleGroup _ plan => case plan.output of
    ColumnLoop _ _ w    => columns (BoundNat 1) w
    LeaderStores _      => pure []
  _ => pure []
  where
    columns : AffineBound -> UOpId -> Maybe (List (Nat, Ty, StorageDomain))
    columns m w = map (\n => map (\wr => (wr.slot, wr.element, rectangle m n n)) writes) (affineBound fg w)

realize p req kernel = do
  let fg  = kernel.graph
      lim = gpuLimits p
      base = MkIndexedGraph
               (foldl (\m, n => SM.insert n.nodeId n m) SM.empty fg.nodes)
               (indexArgs fg.regions)
               (foldl (\m, r => SM.insert r.rgnId r m) SM.empty fg.regions)
               (foldl (\s, r => foldl (flip SS.insert) s r.stmts) SS.empty fg.regions)
               SM.empty (fg.retTy /= TUnit)
  let Just views = indexViews base fg.nodes | Nothing => refuse CyclicView
  let ig = { views := views } base
  let Just root = findRgnM ig fg.root | Nothing => refuse NoRoot
  let Just (ps, written) = kernelBindings fg ig.argMap (\u => case map (.instr) (findNodeM ig u) of Just (InstAlloc _) => True; _ => False)
        | Nothing => refuse OutputBinding
  when (ig.hasImplicitOut && any isOutputParam ps) (refuse MixedOutputs)
  let width = min lim.group.maxThreadsPerGroup (8 * lim.group.subgroupWidth)
      dests = SM.values written
  case req of
    ReqElement => Right ()
    _ => unless (all (null . (.decls)) fg.regions) (refuse NeedsStraightLine)
  (lm, domains) <- case req of
    ReqElement => do
      -- Mandatory specialized forms cannot silently downgrade to ReqElement.
      case kernelForm kernel of
        ProductForm vc _ _ => case (vc.rhsStorage, vc.form) of
          (RhsBlockedN _, _) => refuse BlockedElement
          (_, FormOnlineVocabStage1 {}) => refuse VocabElement
          _                            => Right ()
        _ => Right ()
      case productGrid kernel of
        Nothing => elementLaunch {p} fg ig dests width
        Just (row,col,b) =>
          let axis = \site,extent => MkElementAxis site (ruleForExtent SkipAxis extent elementWidth) elementWidth
          in Right (MapElement2D (axis row b.rows) (axis col b.cols), [])
    ReqWarpReduce => reduceAt dests !(matchWarpLaunch p fg ig width)
    ReqGroupReduce {isMetal} => reduceAt dests !(matchMetalGroup p {isMetal} fg ig width)
    _ => do
      mapping <- scheduleMma p ig kernel req
      Right (mapping, [])
  let (bx, by, bz) = launchBlockDims lm
      threads = bx * by * bz
      (rights, hasWarpOp) = foldl requirements (fpContractStrict, False) fg.nodes
  scratch <- traverse (allocScratch ig threads) (filter (\n => n.op == OpAlloc) fg.nodes)
  let bs = SM.fromList (map (\b => (b.node, b)) scratch)
  storage <- case kernelForm kernel of
    ArrayForm op             => Right (ArrayDomains op)
    ProductForm vc _ direct  => productStorage fg ig vc direct
    OtherForm _              => do
      checkBacking (traverse_ (\(i, ty, sh) => checkDomain planning (AtSlot i) ty sh) domains)
      fps <- footprints p fg ig root bs written lm (not (isNil domains))
      Right (DirectDomains domains fps)
  let baseBill = case lm of
        MapTiledMma c => c.valid.bill
        _ => MkStaticBill 0 bx by bz hasWarpOp (launchSharedBytes p lm) 0 0 0 1 0 Nothing
      scratchSh = sum (map (\b => alignUpNat (physicalSlots b * deviceStride b.ty) 16) scratch)
      localB = sum (map privateBytesPerThread scratch)
      bill = { localBytesPerThread $= (+ localB),
               staticSharedBytes $= (+ scratchSh),
               bufferSlots := length ps + (if ig.hasImplicitOut then 1 else 0) } baseBill
  Right adm <- pure (admitStaticBill p bill) | Left err => Left (PlanLegalityError err)
  Right (Realized ig ps lm rights storage bs bill adm)
  where
    reduceAt : List OutputWrites -> LaunchMapping p -> Either PlanFailure (LaunchMapping p, List (Nat, Ty, StorageDomain))
    reduceAt dests lm = maybe (refuse ReductionDomain) (Right . MkPair lm) (cooperativeDomains kernel.graph dests lm)

    allocScratch : IndexedGraph -> Nat -> UOpNode -> Either PlanFailure SharedBuffer
    allocScratch ig threads n = maybe (refuse (BadAllocation n.nodeId)) Right $ do
      [u] <- pure n.src | _ => Nothing
      count <- constI64InMap ig.nodeMap u
      guard (count > 0)
      TLArray 1 t <- pure n.ty | _ => Nothing
      let priv = if gpuBackend p == BackendPTX then LaneSlices threads else LanePrivate
      space <- case n.instr of
        InstAlloc AllocLocal  => Just priv
        InstAlloc AllocShared => if threads == 1 then Just priv else guard (n.home == kernel.graph.root) $> BlockTile
        _ => Nothing
      pure (MkSharedBuffer n.nodeId t (cast count) space)

||| Keep the subject and request at the call boundary. The physical answer
||| includes the selected algorithm, both axes, all bindings and the bill.
export
planGpuKernel : (p : GpuProfileId) -> (req : PlanRequest p) -> (kernel : VerifiedKernel) ->
                Either PlanFailure (Subset (GpuKernelSpec p) (\s => (plannedKernel s = kernel, plannedRequest s = req)))
planGpuKernel p req kernel with (verifyGpuTarget p (kernelTarget kernel))
  _ | Left err = Left (PlanProfileError err)
  _ | Right target with (realize p req kernel) proof selected
    _ | Left err = Left err
    _ | Right r = Right (Element (MkGpuKernelSpec kernel req target r selected) (Refl, Refl))

resources : {p : GpuProfileId} -> GpuKernelSpec p -> List LaunchArg -> Either PlanFailure (DispatchGrid, StaticBill)

export
data BoundLaunch : (p : GpuProfileId) -> GpuKernelSpec p -> Type where
  MkBoundLaunch : (spec : GpuKernelSpec p) -> (args : List LaunchArg) ->
                  (grid : DispatchGrid) -> (bill : StaticBill) ->
                  (0 projected : resources spec args = Right (grid, bill)) ->
                  (admitted : StaticAdmitted p bill) -> BoundLaunch p spec

export boundSpec     : BoundLaunch p spec -> GpuKernelSpec p
boundSpec (MkBoundLaunch s _ _ _ _ _) = s
export boundArgs     : BoundLaunch p spec -> List LaunchArg
boundArgs (MkBoundLaunch _ a _ _ _ _) = a
export boundGrid     : BoundLaunch p spec -> DispatchGrid
boundGrid (MkBoundLaunch _ _ g _ _ _) = g
export boundBill     : BoundLaunch p spec -> StaticBill
boundBill (MkBoundLaunch _ _ _ b _ _) = b
export boundAdmitted : (bl : BoundLaunch p spec) -> StaticAdmitted p (boundBill bl)
boundAdmitted (MkBoundLaunch _ _ _ _ _ adm) = adm

||| Grid arithmetic for diagnostics and binding. No storage or launch authority.
export
projectGrid : {p : GpuProfileId} -> LaunchMapping p -> (Nat -> Maybe Integer) ->
              Either PlanFailure DispatchGrid
projectGrid {p} lm arg = do
  let (bx, by, bz) = launchBlockDims lm
      (rx, ry, rz) = launchGridRules lm
  gx <- axis DimX bx rx
  gy <- axis DimY by ry
  gz <- axis DimZ bz rz
  Right (if gx == 0 || gy == 0 || gz == 0 then DispatchEmpty else DispatchRun gx gy gz bx by bz)
  where
    count : GridAxisRule -> Either PlanFailure Nat
    count (AxisConst n) = Right n
    count (AxisParamDiv sl d empty) = case arg sl of
      Just v => if v < 0 then Left (PlanNegativeExtent sl v) else Right (groupCount empty (cast v) d)
      Nothing => Left (PlanMissingParam sl)

    axis : GridDim -> Nat -> GridAxisRule -> Either PlanFailure Nat
    axis dim width rule = do
      n <- count rule
      let lim = maxGroups p dim width
      if n <= lim then Right n else Left (PlanGridOverflow dim n lim)

resources {p} spec args = do
  env <- checkBacking (bindAligned (launchParams spec) args)
  grid <- projectGrid spec.launch (\sl => case nthList sl args of Just (IntArg _ _ v) => Just v; _ => Nothing)
  when (indexKernel spec).hasImplicitOut (checkBacking (env.requireBytes (AtSlot (length spec.params)) (deviceStride spec.body.retTy)))
  case (realization spec).storage of
    ArrayDomains op => checkBacking (checkStorage env op)
    ProductDomains vc b shape => checkBacking (checkProduct env vc b shape)
    DirectDomains writes fps => do
      checkBacking (traverse_ (\(i, t, s) => checkDomain env (AtSlot i) t s) writes)
      foldlM (checkFootprint env) SM.empty fps $> ()
  let dynGrid = case grid of DispatchEmpty => Nothing; DispatchRun x y z _ _ _ => Just (x, y, z)
      bill = { grid := dynGrid } (spec.staticBill)
  Right (grid, bill)

export
bindLaunch : {p : GpuProfileId} -> (spec : GpuKernelSpec p) -> (args : List LaunchArg) ->
             Either PlanFailure (BoundLaunch p spec)
bindLaunch {p} spec args with (resources spec args) proof projected
  _ | Left err = Left err
  _ | Right (grid, bill) = do
    Right adm <- pure (admitStaticBill p bill) | Left err => Left (PlanLegalityError err)
    Right (MkBoundLaunch spec args grid bill projected adm)

||| Sealed launch cleared for device submission ONLY after post-compile facts
||| (`ptxas` regs / `MTLComputePipelineState` limits / dynamic opt-in) are `Known`.
export
data ClearedLaunch : (p : GpuProfileId) -> GpuKernelSpec p -> Type where
  MkClearedLaunch : (bound : BoundLaunch p spec) -> (facts : PostCompileFacts) ->
                    (cleared : LaunchCleared p (boundBill bound) facts) -> ClearedLaunch p spec

export clearedBound : ClearedLaunch p spec -> BoundLaunch p spec
clearedBound (MkClearedLaunch b _ _) = b
export clearedFacts : ClearedLaunch p spec -> PostCompileFacts
clearedFacts (MkClearedLaunch _ f _) = f

export
clearBoundLaunch : {p : GpuProfileId} -> {0 spec : GpuKernelSpec p} -> (bl : BoundLaunch p spec) -> (facts : PostCompileFacts) ->
                   Either PlanFailure (ClearedLaunch p spec)
clearBoundLaunch {p} bl facts = case clearForLaunch p (boundAdmitted bl) facts of
  Left err => Left (PlanLegalityError err)
  Right cl => Right (MkClearedLaunch bl facts cl)

-- 9. Pure IEEE-754 Literal Codecs & On-Demand Pure Recipe Materialization

hexChar : Integer -> Char
hexChar 0 = '0'; hexChar 1 = '1'; hexChar 2 = '2'; hexChar 3 = '3'
hexChar 4 = '4'; hexChar 5 = '5'; hexChar 6 = '6'; hexChar 7 = '7'
hexChar 8 = '8'; hexChar 9 = '9'; hexChar 10 = 'A'; hexChar 11 = 'B'
hexChar 12 = 'C'; hexChar 13 = 'D'; hexChar 14 = 'E'; hexChar _ = 'F'

public export
hexPad : (digits : Nat) -> Integer -> String
hexPad d n = pack (go d (if n < 0 then 0 else n) [])
  where
    go : Nat -> Integer -> List Char -> List Char
    go Z _ acc = acc
    go (S k) x acc = go k (x `div` 16) (hexChar (x `mod` 16) :: acc)

public export hexF64Bits : Bits64 -> String
hexF64Bits b = "0d" ++ hexPad 16 (cast {to = Integer} b)

public export f64BitsToF32Bits : Bits64 -> Bits32
f64BitsToF32Bits = UOp.Schedule.Spec.f64BitsToF32Bits

public export hexF32FromF64Bits : Bits64 -> String
hexF32FromF64Bits b = "0f" ++ hexPad 8 (cast {to = Integer} (UOp.Schedule.Spec.f64BitsToF32Bits b))

||| Exact IEEE-754 binary64 -> MSL C++17 hex-float literal.
||| Avoids double-rounding for `TF16`/`TBF16` by checking exact F32 representability.
public export
formatMslFloatBits : Bits64 -> String -> Ty -> String
formatMslFloatBits b tyName ty =
  let neg = (b .&. doubleSignBit) /= 0
      exp64 : Nat = cast (shiftR b 52 .&. 0x7FF)
      frac64 : Bits64 = b .&. 0x000FFFFFFFFFFFFF
  in if exp64 == 2047 then
       tyName ++ (if frac64 == 0 then (if neg then "(-INFINITY)" else "(INFINITY)") else "(NAN)")
     else if exp64 == 0 && frac64 == 0 then
       let z = if neg then "-0.0" else "0.0"
       in case ty of TF16 => "half(" ++ z ++ "h)"; TBF16 => "bfloat(" ++ z ++ "f)"; _ => z ++ "f"
     else
       let (lead, expVal) : (String, Integer) =
             if exp64 == 0 then (if neg then "-0x0." else "0x0.", -1022)
             else (if neg then "-0x1." else "0x1.", cast exp64 - 1023)
           expStr = if expVal >= 0 then "p+" ++ show expVal else "p" ++ show expVal
           lit = lead ++ hexPad 13 (cast {to = Integer} frac64) ++ expStr ++ "f"
       in case ty of TF16 => "half(" ++ lit ++ ")"; TBF16 => "bfloat(" ++ lit ++ ")"; _ => lit

export
demandGpu : (DeviceFault -> e) -> FnGraph -> IndexedGraph -> (st -> UOpId -> Bool) ->
            (UOpNode -> st -> Either e st) -> List UOpId -> st -> Either e st
demandGpu fault fg ig ready = foldRecipes fg.nodes recipe ready (fault . UnavailableOperand)
  where
    recipe : UOpId -> Maybe UOpNode
    recipe u = if SS.contains u ig.anchored then Nothing else findNodeM ig u
