-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Exact GPU/CPU profile identity, separated hardware resource ceilings,
||| 9-dimension numeric contracts, and contraction schedule descriptors.
module UOp.Schedule.Spec

import Data.Bits
import Data.List
import Data.Maybe
import Data.Nat
import UOp.Arena
import UOp.Bits
import public UOp.Op
import public UOp.TargetProofs
import UOp.Types

%default total

-- Fast O(1) total integer-backed Nat division/modulo.

public export
natDiv : Nat -> Nat -> Nat
natDiv _ Z = 0
natDiv a b = cast ((cast {to = Integer} a) `div` (cast {to = Integer} b))

public export
natMod : Nat -> Nat -> Nat
natMod _ Z = 0
natMod a b = cast ((cast {to = Integer} a) `mod` (cast {to = Integer} b))

public export
natCeilDiv : Nat -> Nat -> Nat
natCeilDiv _ Z = 0
natCeilDiv a b = natDiv (a + minus b 1) b

public export
tyElemBytes : Ty -> Nat
tyElemBytes TBool        = 1
tyElemBytes (TInt W8 _)  = 1
tyElemBytes (TInt W16 _) = 2
tyElemBytes (TInt W32 _) = 4
tyElemBytes (TInt W64 _) = 8
tyElemBytes (TFin b)     = case finBoundWidth b of W8 => 1; W16 => 2; W32 => 4; W64 => 8
tyElemBytes TF8E4M3      = 1
tyElemBytes TF8E5M2      = 1
tyElemBytes (TPacked4 _) = 1
tyElemBytes (TVec n el)  = n * tyElemBytes el
tyElemBytes TF16         = 2
tyElemBytes TBF16        = 2
tyElemBytes TF32         = 4
tyElemBytes TF64         = 8
tyElemBytes _            = 8

||| Active CPU compilation profiles (retains MacM6 CPU key 6 and x86 Zen3/4/5).
public export
data CpuProfileId
  = CpuMac MacTier
  | CpuIos IosTier
  | CpuArm64 Arm64LinuxTier
  | CpuX86 X86Tier

public export
cpuConcreteTarget : CpuProfileId -> ConcreteTarget
cpuConcreteTarget (CpuMac t)   = TgtMac t
cpuConcreteTarget (CpuIos t)   = TgtIos t
cpuConcreteTarget (CpuArm64 t) = TgtArm64Linux t
cpuConcreteTarget (CpuX86 t)   = TgtX86 t

public export
cpuTargetOf : CpuProfileId -> HwTarget
cpuTargetOf = targetHardware . cpuConcreteTarget

public export
Eq CpuProfileId where
  a == b = cpuConcreteTarget a == cpuConcreteTarget b

public export
Show CpuProfileId where
  show = targetName . cpuConcreteTarget

public export
cpuSimdBytes : CpuProfileId -> Nat
cpuSimdBytes (CpuMac _) = 16
cpuSimdBytes (CpuIos _) = 16
cpuSimdBytes cpu = case targetCaps (cpuConcreteTarget cpu) of
  CapsCpu cc => natDiv cc.vectorBits 8
  _          => 16

public export
cpuMaxRegs : CpuProfileId -> Nat
cpuMaxRegs (CpuX86 Zen3) = 16
cpuMaxRegs (CpuX86 _)    = 32
cpuMaxRegs _             = 32

-- Authoritative hardware limits separating per-thread, per-group, per-SM,
-- static vs opt-in dynamic shared storage, and Blackwell TMEM.

||| A post-compile or driver-queried hardware fact. Modeled estimates cannot
||| inhabit `Known` and cannot satisfy a launch clearance obligation.
public export
data CompileFact a = Known a | UnknownPostCompile

public export
Eq a => Eq (CompileFact a) where
  Known a            == Known b            = a == b
  UnknownPostCompile == UnknownPostCompile = True
  _                  == _                  = False

public export
Show a => Show (CompileFact a) where
  show (Known x)          = "known(" ++ show x ++ ")"
  show UnknownPostCompile = "unknown_post_compile"

public export
record GridLimits where
  constructor MkGridLimits
  maxGridX, maxGridY, maxGridZ : Nat
  maxGlobalCoord32             : Maybe Nat

public export
record GroupLimits where
  constructor MkGroupLimits
  maxBlockX, maxBlockY, maxBlockZ : Nat
  maxThreadsPerGroup              : Nat
  subgroupWidth                   : Nat
  maxLocalBytesPerThread          : Nat
  maxBufferSlots                  : Nat
  maxNamedBarriers                : Nat
  maxClusterBlocks                : Nat
  allowsCrossBlockSpin            : Bool

public export
data SharedLimits
  = ||| perSm, maxBlockOptIn, maxStatic, align, tmaAlign (bytes)
    PtxSharedLim Nat Nat Nat Nat Nat
  | ||| maxThreadgroup, align (bytes)
    MetalTgLim Nat Nat

public export
record SmLimits where
  constructor MkSmLimits
  maxThreadsPerSm : Nat
  maxWarpsPerSm   : Nat
  regsPerSm       : Nat
  maxRegsPerThread: Nat
  regGranularity  : Nat
  subPartitions   : Nat

public export
record TmemLimits where
  constructor MkTmemLimits
  bytesPerSm : Nat
  maxCols    : Nat
  minCols    : Nat

public export
record GpuLimits where
  constructor MkGpuLimits
  grid               : GridLimits
  group              : GroupLimits
  shared             : SharedLimits
  sm                 : Maybe SmLimits
  tmem               : Maybe TmemLimits
  mmaM, mmaN, mmaK   : Nat

public export
maxStaticSharedOf : SharedLimits -> Nat
maxStaticSharedOf (PtxSharedLim _ _ st _ _) = st
maxStaticSharedOf (MetalTgLim tg _)         = tg

public export
maxBlockSharedOf : SharedLimits -> Nat
maxBlockSharedOf (PtxSharedLim _ opt _ _ _) = opt
maxBlockSharedOf (MetalTgLim tg _)          = tg

public export
sharedAlignOf : SharedLimits -> Nat
sharedAlignOf (PtxSharedLim _ _ _ al _) = al
sharedAlignOf (MetalTgLim _ al)         = al

public export
gpuLimits : GpuProfileId -> GpuLimits
gpuLimits (ProfMetal _) = MkGpuLimits
  (MkGridLimits 4294967295 4294967295 4294967295 (Just 4294967295))
  (MkGroupLimits 1024 1024 1024 1024 32 16384 31 0 1 False)
  (MetalTgLim 32768 16)
  Nothing Nothing
  8 8 8
gpuLimits (ProfPtx PtxSm86) = MkGpuLimits
  (MkGridLimits 2147483647 65535 65535 Nothing)
  (MkGroupLimits 1024 1024 64 1024 32 0 128 16 1 False)
  (PtxSharedLim 102400 101376 49152 16 0)
  (Just (MkSmLimits 1536 48 65536 255 8 4))
  Nothing
  16 8 16
gpuLimits (ProfPtx (PtxBlackwell _)) = MkGpuLimits
  (MkGridLimits 2147483647 65535 65535 Nothing)
  (MkGroupLimits 1024 1024 64 1024 32 0 128 16 16 False)
  (PtxSharedLim 233472 232448 49152 16 128)
  (Just (MkSmLimits 2048 64 65536 255 8 4))
  (Just (MkTmemLimits 262144 512 32))
  16 16 16  -- scheduling granularity; hardware instruction geometry lives in InstructionGeom

public export
0 allGpuLimitsConsistent :
  ( maxStaticSharedOf (gpuLimits (ProfPtx PtxSm86)).shared = 49152
  , maxBlockSharedOf (gpuLimits (ProfPtx PtxSm86)).shared = 101376
  , isJust (gpuLimits (ProfPtx PtxSm86)).tmem = False
  , (a : BlackwellArch) ->
    ( maxBlockSharedOf (gpuLimits (ProfPtx (PtxBlackwell a))).shared = 232448
    , isJust (gpuLimits (ProfPtx (PtxBlackwell a))).tmem = True )
  , (t : MetalTier) ->
    ( maxStaticSharedOf (gpuLimits (ProfMetal t)).shared = 32768
    , (gpuLimits (ProfMetal t)).group.allowsCrossBlockSpin = False )
  )
allGpuLimitsConsistent = (Refl, Refl, Refl, \_ => (Refl, Refl), \_ => (Refl, Refl))

-- Reduction padding and closed 9-dimension numeric contract.

||| A tree can be padded by an identity or by a proved repeatable seed.
public export
data FoldPadding = ByIdentity FoldIdentity | BySeed


export
foldPadding : Reduction -> Maybe Bits64 -> Maybe FoldPadding
foldPadding red bits = case mergeIdentity red.permission of
  Just pad => Just (ByIdentity pad)
  Nothing =>
    if mayReassociate red.permission && red.accTy == TF32
      then case (red.combiner, bits) of
        (AcMin, Just b) => if b == f64PosInfBits then Just BySeed else Nothing
        (AcMax, Just b) => if b == f64NegInfBits then Just BySeed else Nothing
        _ => Nothing
      else Nothing

public export
data MmaInputRounding = InputExact | InputViaF16

public export
Eq MmaInputRounding where
  InputExact  == InputExact  = True
  InputViaF16 == InputViaF16 = True
  _           == _           = False

public export
Show MmaInputRounding where
  show InputExact  = "InputExact"
  show InputViaF16 = "InputViaF16"

public export
data AccumLaw = AccExact Ty | AccWidenF16ToF32

public export
accumulatorType : AccumLaw -> Ty
accumulatorType (AccExact t) = t
accumulatorType AccWidenF16ToF32 = TF32

public export
Show AccumLaw where
  show (AccExact TF32) = "AccExactF32"
  show (AccExact TF16) = "AccExactF16"
  show (AccExact t) = "AccExact " ++ show t
  show AccWidenF16ToF32 = "AccWidenedF16ToF32"

public export
Eq AccumLaw where
  AccExact a       == AccExact b       = a == b
  AccWidenF16ToF32 == AccWidenF16ToF32 = True
  _                == _                = False

public export
data NarrowingLaw = NarrowNone | NarrowRneTo Ty

public export
Eq NarrowingLaw where
  NarrowNone    == NarrowNone    = True
  NarrowRneTo a == NarrowRneTo b = a == b
  _             == _             = False

||| Minimal numeric contract consumed by legality and emitters.
||| Full permissions stay on ContractionDesc.fpContract.
public export
record NumericContract where
  constructor MkNumericContract
  accum     : AccumLaw
  narrowing : NarrowingLaw

public export
Eq NumericContract where
  a == b = a.accum == b.accum && a.narrowing == b.narrowing

-- Contraction descriptors and physical storage layouts.

public export
data RhsStorage pitch = RhsStrided Bool pitch | RhsBlockedN Nat

public export
Eq pitch => Eq (RhsStorage pitch) where
  RhsStrided t1 l1 == RhsStrided t2 l2 = t1 == t2 && l1 == l2
  RhsBlockedN b1   == RhsBlockedN b2   = b1 == b2
  _                == _                = False

public export
Show pitch => Show (RhsStorage pitch) where
  show (RhsStrided False ldB) = "strided(ld=" ++ show ldB ++ ")"
  show (RhsStrided True  ldB) = "strided-t(ld=" ++ show ldB ++ ")"
  show (RhsBlockedN bn)       = "blocked-n(bn=" ++ show bn ++ ")"

public export
data ColumnRead = LogicalColumns | WholeChunks

public export
Eq ColumnRead where
  LogicalColumns == LogicalColumns = True
  WholeChunks    == WholeChunks    = True
  _              == _              = False

public export
Show ColumnRead where
  show LogicalColumns = "logical"
  show WholeChunks    = "chunks"

public export
data ContractionForm : Type where
  FormDenseSingle : ContractionForm
  FormGateUpGeGlu : (rhsUpOffNode : UOpId) -> ContractionForm
  FormOnlineVocabStage1 : (numChunksNode, chunkColsNode : UOpId) -> (invTempSlot : Nat) -> (softcapSlot : Nat) ->
                          (rhsRead : ColumnRead) -> (mask : Maybe (Nat, ColumnRead)) ->
                          (partSumSlot : Nat) -> (partWSlot : Nat) ->
                          (partArgmaxSlot : Nat) -> (chunkContract : FpContract) -> ContractionForm

public export
Eq ContractionForm where
  FormDenseSingle    == FormDenseSingle    = True
  FormGateUpGeGlu n1 == FormGateUpGeGlu n2 = n1 == n2
  FormOnlineVocabStage1 c1 w1 t1 s1 r1 m1 ps1 pw1 pa1 f1 == FormOnlineVocabStage1 c2 w2 t2 s2 r2 m2 ps2 pw2 pa2 f2 =
    c1 == c2 && w1 == w2 && t1 == t2 && s1 == s2 && r1 == r2 && m1 == m2 && ps1 == ps2 && pw1 == pw2 && pa1 == pa2 && f1 == f2
  _ == _ = False

public export
Show ContractionForm where
  show FormDenseSingle     = "dense-single"
  show (FormGateUpGeGlu n) = "gateup-geglu(upOff=v" ++ show n ++ ")"
  show (FormOnlineVocabStage1 nc cc invT sc rhs msk pSum pW pArg ccFpc) =
    "online-vocab-stage1(chunks=v" ++ show nc ++ ",chunkCols=v" ++ show cc
    ++ ",invT=p" ++ show invT ++ ",softcap=p" ++ show sc ++ ",rhs=" ++ show rhs
    ++ maybe "" (\(m, r) => ",mask=p" ++ show m ++ "/" ++ show r) msk
    ++ ",sum=p" ++ show pSum ++ ",w=p" ++ show pW ++ ",argmax=p" ++ show pArg
    ++ ",chunkContract=" ++ show ccFpc ++ ")"

||| Graph-verified contraction descriptor carrying ONLY exact operand IDs,
||| storage slots, types, rounding mode, form, and arithmetic contract.
||| Speculative ranking hints (`mHint`/`nHint`/`kElemsHint`) are deleted.
public export
record ContractionDesc where
  constructor MkContractionDesc
  mExtent, nExtent, kExtent : UOpId
  lhsStride, outStride      : UOpId
  rhsStorage                : RhsStorage UOpId
  rowOffSlot                : Maybe Nat
  lhsSlot, rhsSlot, outBufSlot : Nat
  inputTy, outTy, accTy     : Ty
  inputRounding             : MmaInputRounding
  form                      : ContractionForm
  fpContract                : FpContract

public export
data MmaInputFmt = FmtF32 | FmtF16 | FmtBf16Widen | FmtBf16ViaF16 | FmtBf16Native

public export
fragmentType : MmaInputFmt -> Ty
fragmentType FmtF32        = TF32
fragmentType FmtF16        = TF16
fragmentType FmtBf16Widen  = TF32
fragmentType FmtBf16ViaF16 = TF16
fragmentType FmtBf16Native = TBF16

public export
Eq MmaInputFmt where
  FmtF32        == FmtF32        = True
  FmtF16        == FmtF16        = True
  FmtBf16Widen  == FmtBf16Widen  = True
  FmtBf16ViaF16 == FmtBf16ViaF16 = True
  FmtBf16Native == FmtBf16Native = True
  _             == _             = False

public export
Show MmaInputFmt where
  show FmtF32        = "f32"
  show FmtF16        = "f16"
  show FmtBf16Widen  = "bf16_widen"
  show FmtBf16ViaF16 = "bf16_via_f16"
  show FmtBf16Native = "bf16_native"

public export
mmaFragment : GpuProfileId -> ContractionDesc -> Maybe MmaInputFmt
mmaFragment p d = case (p, d.inputRounding, d.inputTy) of
  (_, InputExact, TF16)                          => Just FmtF16
  (ProfMetal _, InputExact, TF32)                => Just FmtF32
  (ProfMetal MetalM2, InputExact, TBF16)         => Just FmtBf16Widen
  (ProfMetal MetalM2, InputViaF16, TBF16)        => Just FmtBf16ViaF16
  (ProfMetal (MetalFamily _), InputExact, TBF16) => Just FmtBf16Native
  (ProfPtx _, InputExact, TBF16)                 => Just FmtBf16Native
  _                                              => Nothing

public export
data ContractionTileKind
  = TileScalarExact | TileSimdgroupMma | TileMetal4Coop
  | TileAmpereMma | TileBlackwellTcgen05 | TileCpuRegBlock

export
tileKindCode : ContractionTileKind -> Bits8
tileKindCode TileScalarExact      = 0
tileKindCode TileSimdgroupMma     = 1
tileKindCode TileMetal4Coop       = 2
tileKindCode TileAmpereMma        = 3
tileKindCode TileBlackwellTcgen05 = 4
tileKindCode TileCpuRegBlock      = 6

public export
Eq ContractionTileKind where a == b = tileKindCode a == tileKindCode b

public export
Show ContractionTileKind where
  show TileScalarExact      = "ScalarExact"
  show TileSimdgroupMma     = "SimdgroupMma"
  show TileMetal4Coop       = "Metal4Coop"
  show TileAmpereMma        = "AmpereMma"
  show TileBlackwellTcgen05 = "BlackwellTcgen05"
  show TileCpuRegBlock      = "CpuRegBlock"

public export
isMmaTileKind : ContractionTileKind -> Bool
isMmaTileKind TileScalarExact = False
isMmaTileKind TileCpuRegBlock = False
isMmaTileKind _               = True

||| Hardware matrix instruction geometry, strictly separate from scheduling granularity.
||| Per PTX ISA §9.7.18.2.1 Table 48, dense `tcgen05.mma.cta_group::1.kind::f16` requires
||| M ∈ {64, 128} and K=16; sparse requires K=32.
public export
data InstructionGeom
  = AppleSimdgroup8x8x8
  | AmpereWarp16x8x16
  | BlackwellTcgen05Dense Nat Nat
  | BlackwellTcgen05Sparse Nat Nat

public export
Eq InstructionGeom where
  AppleSimdgroup8x8x8           == AppleSimdgroup8x8x8           = True
  AmpereWarp16x8x16             == AmpereWarp16x8x16             = True
  BlackwellTcgen05Dense m1 k1   == BlackwellTcgen05Dense m2 k2   = m1 == m2 && k1 == k2
  BlackwellTcgen05Sparse m1 k1  == BlackwellTcgen05Sparse m2 k2  = m1 == m2 && k1 == k2
  _                             == _                             = False

public export
Show InstructionGeom where
  show AppleSimdgroup8x8x8          = "apple.simdgroup.8x8x8"
  show AmpereWarp16x8x16            = "ptx.mma.m16n8k16"
  show (BlackwellTcgen05Dense m k)  = "ptx.tcgen05.dense.m" ++ show m ++ "k" ++ show k
  show (BlackwellTcgen05Sparse m k) = "ptx.tcgen05.sparse.m" ++ show m ++ "k" ++ show k

public export
instructionGeomFor : GpuProfileId -> ContractionTileKind -> Maybe InstructionGeom
instructionGeomFor (ProfMetal _)          TileSimdgroupMma     = Just AppleSimdgroup8x8x8
instructionGeomFor (ProfMetal (MetalFamily _)) TileMetal4Coop  = Just AppleSimdgroup8x8x8
instructionGeomFor (ProfPtx PtxSm86)      TileAmpereMma        = Just AmpereWarp16x8x16
instructionGeomFor (ProfPtx (PtxBlackwell _)) TileBlackwellTcgen05 = Just (BlackwellTcgen05Dense 128 16)
instructionGeomFor _                      _                    = Nothing

public export
numericContractOf : ContractionDesc -> Bits32 -> ContractionTileKind -> NumericContract
numericContractOf d _ kind =
  let law = if isMmaTileKind kind && d.accTy == TF16 && d.fpContract.allowAccWiden
            then AccWidenF16ToF32 else AccExact d.accTy
      nar = if d.outTy == accumulatorType law then NarrowNone else NarrowRneTo d.outTy
  in MkNumericContract law nar

||| Transparent improvement objective separating ranking from legality.
||| Never creates legality and never hardwires a winner.
public export
data ScheduleObjective = MinTileWaste | MinSharedBytes | MaxThreadsPerBlock

public export
record ScheduleCost where
  constructor MkScheduleCost
  tileWasteElems : Nat
  sharedBytes    : Nat
  threads        : Nat

public export
compareScheduleCost : ScheduleObjective -> ScheduleCost -> ScheduleCost -> Ordering
compareScheduleCost MinTileWaste a b       = compare (a.tileWasteElems, a.sharedBytes) (b.tileWasteElems, b.sharedBytes)
compareScheduleCost MinSharedBytes a b     = compare (a.sharedBytes, a.tileWasteElems) (b.sharedBytes, b.tileWasteElems)
compareScheduleCost MaxThreadsPerBlock a b = compare (b.threads, a.tileWasteElems) (a.threads, b.tileWasteElems)

||| Exact physical tile and launch geometry (zero modeled register estimates).
public export
record ContractionSchedule where
  constructor MkContractionSchedule
  tileM, tileN, tileK   : Nat
  sgM, sgN              : Nat
  threadsX, threadsY    : Nat
  stageLhsSmem          : Bool
  stageRhsSmem          : Bool
  smemPadElems          : Nat
  pipelineStages        : Nat
  useXorSwizzle         : Bool
  dynamicSharedOptIn    : Bool
  tmemCols              : Nat
  clusterBlocks         : Nat
  splitK                : Nat
  tileKind              : ContractionTileKind
  sharedBytes           : Nat

public export
scheduleCostFor : (m, n : Nat) -> ContractionSchedule -> ScheduleCost
scheduleCostFor m n s =
  let covM = natCeilDiv m (max 1 s.tileM) * s.tileM
      covN = natCeilDiv n (max 1 s.tileN) * s.tileN
      waste = minus (covM * covN) (m * n)
  in MkScheduleCost waste s.sharedBytes (s.threadsX * s.threadsY)

public export
data CpuRequest = CPUArray | CPUMatrix Nat Nat

public export
data PlanRequest : GpuProfileId -> Type where
  ReqElement      : PlanRequest p
  ReqWarpReduce   : PlanRequest p
  ReqGroupReduce  : {auto 0 isMetal : gpuBackend p = BackendMetal} -> PlanRequest p
  ReqMatrixFixed  : ContractionSchedule -> PlanRequest p

public export
data KernelOrder : Type where
  Rows : CpuProfileId -> CpuRequest -> KernelOrder
  Grid : (p : GpuProfileId) -> PlanRequest p -> FpContract -> KernelOrder

public export
kernelHardware : KernelOrder -> HwTarget
kernelHardware (Rows c _) = cpuTargetOf c
kernelHardware (Grid p _ _) = gpuProfileTarget p

public export
Eq ContractionSchedule where
  a == b = a.tileM == b.tileM && a.tileN == b.tileN && a.tileK == b.tileK
        && a.sgM == b.sgM && a.sgN == b.sgN
        && a.threadsX == b.threadsX && a.threadsY == b.threadsY
        && a.stageLhsSmem == b.stageLhsSmem && a.stageRhsSmem == b.stageRhsSmem
        && a.smemPadElems == b.smemPadElems && a.pipelineStages == b.pipelineStages
        && a.useXorSwizzle == b.useXorSwizzle && a.dynamicSharedOptIn == b.dynamicSharedOptIn
        && a.tmemCols == b.tmemCols && a.clusterBlocks == b.clusterBlocks
        && a.splitK == b.splitK && a.tileKind == b.tileKind
        && a.sharedBytes == b.sharedBytes

public export
Show ContractionSchedule where
  show s = show s.tileKind ++ "(" ++ show s.tileM ++ "x" ++ show s.tileN ++ "x" ++ show s.tileK
        ++ ", th=" ++ show s.threadsX ++ "x" ++ show s.threadsY
        ++ ", sg=" ++ show s.sgM ++ "x" ++ show s.sgN
        ++ ", stg=" ++ show s.pipelineStages
        ++ ", smem=" ++ show s.sharedBytes ++ "B"
        ++ (if s.tmemCols > 0 then ", tmem=" ++ show s.tmemCols ++ "c" else "") ++ ")"

public export
data ContractionReject
  = RejectNoOutputStore | RejectNoContractionNest | RejectNoReductionMul
  | RejectExtent Nat | RejectSeedBits Bits64 | RejectBound UOpId | RejectSeed UOpId
  | RejectForm ContractionForm | RejectRowOffset Nat | RejectRowShift | RejectStride
  | RejectLoad UOpId | RejectOperands UOpId | RejectIndex UOpId | RejectAlias Nat
  | RejectUnaccountedLoad Nat | RejectExtra Op UOpId | RejectSpine RegionId
  | RejectRegions | RejectOutside UOpId | RejectNarrow UOpId
  | RejectPairInputs | RejectPairExtent | RejectPairLayout | RejectSlice | RejectGeGlu UOpId
  | RejectSoftcap UOpId | RejectTanh UOpId | RejectTemperature UOpId | RejectDot UOpId
  | RejectBorrow Nat | RejectMask UOpId | RejectStatistic UOpId | RejectChunkLaw UOpId
  | RejectChunkOutputs | RejectChunkIndex UOpId | RejectChunkOrder | RejectChunks | RejectLogits

public export
Show ContractionReject where
  show RejectNoOutputStore = "no output OpStore found in inner range"
  show RejectNoContractionNest = "no nested OpRange(M) -> OpRange(N) -> OpReduce(AcAdd) nest"
  show RejectNoReductionMul = "reduction body contains no multiply"
  show (RejectExtent n) = "product extent exceeds i64: " ++ show n
  show (RejectSeedBits b) = "expected +0 outside F32 accumulation, seed bits " ++ show b
  show (RejectBound u) = "expected nonnegative i64 literal or parameter at " ++ show u
  show (RejectSeed u) = "invalid reduction seed at " ++ show u
  show (RejectForm f) = "expected one dense product, got " ++ show f
  show (RejectRowOffset i) = "row offset in argument " ++ show i
  show RejectRowShift = "lhs and output must use the same row offset parameter"
  show RejectStride = "stride smaller than contraction extent"
  show (RejectLoad u) = "expected an operand load at " ++ show u
  show (RejectOperands u) = "expected distinct homogeneous loads in product " ++ show u
  show (RejectIndex u) = "expected affine or blocked product index at " ++ show u
  show (RejectAlias i) = "aliased product buffer at slot " ++ show i
  show (RejectUnaccountedLoad i) = "unaccounted load from slot " ++ show i
  show (RejectExtra op u) = "unaccounted " ++ opName op ++ " at " ++ show u
  show (RejectSpine r) = "incorrect statement spine in region " ++ show r
  show RejectRegions = "unexpected contraction regions"
  show (RejectOutside u) = "node outside contraction regions: " ++ show u
  show (RejectNarrow u) = "expected direct output or F32 to F16/BF16 narrowing at " ++ show u
  show RejectPairInputs = "paired reductions require homogeneous inputs and F32 accumulation"
  show RejectPairExtent = "paired reductions require identical K"
  show RejectPairLayout = "paired reductions require shared lhs and rhs layouts"
  show RejectSlice = "paired reductions require one rhs shift of at least N"
  show (RejectGeGlu u) = "expected unfused overflow-safe F32 GeGLU at " ++ show u
  show (RejectSoftcap u) = "expected a positive F32 softcap guard and product at " ++ show u
  show (RejectTanh u) = "expected overflow-safe tanh of scaled logit / softcap at " ++ show u
  show (RejectTemperature u) = "expected dot product scaled by borrowed F32 inverse temperature at " ++ show u
  show (RejectDot u) = "expected unshifted F32 dot product at " ++ show u
  show (RejectBorrow i) = "expected a borrowed input at slot " ++ show i
  show (RejectMask u) = "invalid column mask or masked value at " ++ show u
  show (RejectStatistic u) = "invalid partial statistic at " ++ show u
  show (RejectChunkLaw u) = "chunk reduction requires reassociation and approximate math at " ++ show u
  show RejectChunkOutputs = "expected four distinct unique partial outputs disjoint from inputs"
  show (RejectChunkIndex u) = "expected row * chunks + chunk at " ++ show u
  show RejectChunkOrder = "maximum must precede dependent reductions and reductions must precede stores"
  show RejectChunks = "chunk extents must agree and cover columns in signed i64"
  show RejectLogits = "chunk reductions must share the same logit specification"

||| Pure bit-exact IEEE-754 binary64 -> binary32 round-to-nearest-even conversion.
public export
f64BitsToF32Bits : Bits64 -> Bits32
f64BitsToF32Bits b =
  let sign32 : Bits32 = shiftL (cast (shiftR b 63)) 31
      exp64  : Nat    = cast (shiftR b 52 .&. 0x7FF)
      frac64 : Bits64 = b .&. 0x000FFFFFFFFFFFFF
      bump   : Bits64 -> Bits64 -> Bits64 -> Bits64
      bump val rem half = val + (if rem > half || (rem == half && (val .&. 1) == 1) then 1 else 0)
  in if exp64 == 2047 then
       sign32 .|. (if frac64 == 0 then 0x7F800000 else 0x7FC00000 .|. cast (shiftR frac64 29))
     else if exp64 == 0 then sign32
     else
       let exp32 : Integer = cast exp64 - 896
       in if exp32 >= 255 then sign32 .|. 0x7F800000
          else if exp32 <= 0 then
            if exp32 >= (-23) then
              let sh = cast {to = Bits64} (30 - exp32)
                  full = 0x0010000000000000 .|. frac64
              in sign32 .|. cast (bump (prim__shr_Bits64 full sh) (full .&. (prim__shl_Bits64 1 sh - 1)) (prim__shl_Bits64 1 (sh - 1)))
            else sign32
          else sign32 .|. cast (bump (shiftL (cast exp32) 23 .|. shiftR frac64 29) (frac64 .&. 0x1FFFFFFF) 0x10000000)
