-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Single legality authority: exact resource bills, post-compile clearance,
||| 9-dimension numeric laws, cooperation/sync classification, and erased
||| multi-stage aligned ring-buffer non-aliasing proofs.
module UOp.Schedule.Legality

import Data.Bits
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import UOp.Bits
import UOp.Op
import UOp.Schedule.Spec
import UOp.TargetProofs
import UOp.Types

%default total

public export
0 lteBoolSound : (a, b : Nat) -> (a <= b) = True -> LTE a b
lteBoolSound Z     _     _ = LTEZero
lteBoolSound (S _) Z     h = absurd h
lteBoolSound (S a) (S b) h = LTESucc (lteBoolSound a b h)

public export
0 natEqZeroSound : (a : Nat) -> (a == 0) = True -> a = 0
natEqZeroSound Z     _ = Refl
natEqZeroSound (S _) h = absurd h

public export
data LegalErr
  = ErrBadTileFactor Nat
  | ErrThreadsOverflow Nat Nat
  | ErrBlockDimOverflow Nat Nat
  | ErrGridLimitOverflow Nat Nat
  | ErrWarpMisaligned Nat Nat
  | ErrSharedUnsupported
  | ErrSharedOverflow Nat Nat
  | ErrSharedMismatch Nat Nat
  | ErrDynamicSharedNotOptedIn Nat Nat
  | ErrLocalMemOverflow Nat Nat
  | ErrRegsOverflow Nat Nat
  | ErrBufferSlotsOverflow Nat Nat
  | ErrBarriersOverflow Nat Nat
  | ErrTmemUnsupported
  | ErrTmemInvalidCols Nat Nat
  | ErrClusterUnsupported Nat Nat
  | ErrCpAsyncUnsupported
  | ErrBadPipelineStages Nat
  | ErrDoubleBufferNeedsShared
  | ErrTensorCoreUnsupported
  | ErrFpContractRequired
  | ErrAccumUnsupported Ty
  | ErrSeedForbiddenMma Bits32
  | ErrSplitKForbidden Nat
  | ErrSubnormalForbiddenMma
  | ErrContractionGeometry ContractionTileKind Nat Nat
  | ErrUnsupportedFence
  | ErrGridSpinForbidden
  | ErrUnknownPostCompile String
  | ErrSubgroupMismatch Nat Nat

public export
Eq LegalErr where
  ErrBadTileFactor a              == ErrBadTileFactor b              = a == b
  ErrThreadsOverflow a1 b1        == ErrThreadsOverflow a2 b2        = a1 == a2 && b1 == b2
  ErrBlockDimOverflow a1 b1       == ErrBlockDimOverflow a2 b2       = a1 == a2 && b1 == b2
  ErrGridLimitOverflow a1 b1      == ErrGridLimitOverflow a2 b2      = a1 == a2 && b1 == b2
  ErrWarpMisaligned a1 b1         == ErrWarpMisaligned a2 b2         = a1 == a2 && b1 == b2
  ErrSharedUnsupported            == ErrSharedUnsupported            = True
  ErrSharedOverflow a1 b1         == ErrSharedOverflow a2 b2         = a1 == a2 && b1 == b2
  ErrSharedMismatch a1 b1         == ErrSharedMismatch a2 b2         = a1 == a2 && b1 == b2
  ErrDynamicSharedNotOptedIn a b  == ErrDynamicSharedNotOptedIn c d  = a == c && b == d
  ErrLocalMemOverflow a1 b1       == ErrLocalMemOverflow a2 b2       = a1 == a2 && b1 == b2
  ErrRegsOverflow a1 b1           == ErrRegsOverflow a2 b2           = a1 == a2 && b1 == b2
  ErrBufferSlotsOverflow a1 b1    == ErrBufferSlotsOverflow a2 b2    = a1 == a2 && b1 == b2
  ErrBarriersOverflow a1 b1       == ErrBarriersOverflow a2 b2       = a1 == a2 && b1 == b2
  ErrTmemUnsupported              == ErrTmemUnsupported              = True
  ErrTmemInvalidCols a1 b1        == ErrTmemInvalidCols a2 b2        = a1 == a2 && b1 == b2
  ErrClusterUnsupported a1 b1     == ErrClusterUnsupported a2 b2     = a1 == a2 && b1 == b2
  ErrCpAsyncUnsupported           == ErrCpAsyncUnsupported           = True
  ErrBadPipelineStages a          == ErrBadPipelineStages b          = a == b
  ErrDoubleBufferNeedsShared      == ErrDoubleBufferNeedsShared      = True
  ErrTensorCoreUnsupported        == ErrTensorCoreUnsupported        = True
  ErrFpContractRequired           == ErrFpContractRequired           = True
  ErrAccumUnsupported a           == ErrAccumUnsupported b           = a == b
  ErrSeedForbiddenMma a           == ErrSeedForbiddenMma b           = a == b
  ErrSplitKForbidden a            == ErrSplitKForbidden b            = a == b
  ErrSubnormalForbiddenMma        == ErrSubnormalForbiddenMma        = True
  ErrContractionGeometry k x y    == ErrContractionGeometry k' x' y' = k == k' && x == x' && y == y'
  ErrUnsupportedFence             == ErrUnsupportedFence             = True
  ErrGridSpinForbidden            == ErrGridSpinForbidden            = True
  ErrUnknownPostCompile a         == ErrUnknownPostCompile b         = a == b
  ErrSubgroupMismatch a1 b1       == ErrSubgroupMismatch a2 b2       = a1 == a2 && b1 == b2
  _ == _ = False

public export
Show LegalErr where
  show (ErrBadTileFactor f)              = "expected positive tile size, got " ++ show f
  show (ErrThreadsOverflow got lim)      = "threads/group " ++ show got ++ " > max " ++ show lim
  show (ErrBlockDimOverflow got lim)     = "block dimension " ++ show got ++ " > max " ++ show lim
  show (ErrGridLimitOverflow got lim)    = "grid dimension " ++ show got ++ " > max " ++ show lim
  show (ErrWarpMisaligned got w)         = "threads/group " ++ show got ++ " not multiple of subgroup " ++ show w
  show ErrSharedUnsupported              = "shared memory unsupported on target"
  show (ErrSharedOverflow got lim)       = "shared memory " ++ show got ++ "B > max " ++ show lim ++ "B"
  show (ErrSharedMismatch got expB)      = "forged sharedBytes " ++ show got ++ "B /= exact " ++ show expB ++ "B"
  show (ErrDynamicSharedNotOptedIn g l)  = "dynamic shared " ++ show g ++ "B exceeds opt-in " ++ show l ++ "B"
  show (ErrLocalMemOverflow got lim)     = "local memory/thread " ++ show got ++ "B > max " ++ show lim ++ "B"
  show (ErrRegsOverflow got lim)         = "registers/thread " ++ show got ++ " > max " ++ show lim
  show (ErrBufferSlotsOverflow got lim)  = "buffer slots " ++ show got ++ " > max " ++ show lim
  show (ErrBarriersOverflow got lim)     = "named barriers " ++ show got ++ " > max " ++ show lim
  show ErrTmemUnsupported                = "TMEM unavailable on this profile"
  show (ErrTmemInvalidCols got lim)      = "TMEM columns " ++ show got ++ " invalid (max " ++ show lim ++ ")"
  show (ErrClusterUnsupported got lim)   = "cluster blocks " ++ show got ++ " > max " ++ show lim
  show ErrCpAsyncUnsupported             = "async multi-stage staging unsupported on target"
  show (ErrBadPipelineStages s)          = "pipeline stages " ++ show s ++ " outside [1, 4]"
  show ErrDoubleBufferNeedsShared        = "multiple pipeline stages require shared storage"
  show ErrTensorCoreUnsupported          = "matrix/tensor engine unsupported on profile for this format"
  show ErrFpContractRequired             = "matrix operation requires both contraction (FMA) and reassociation"
  show (ErrAccumUnsupported ty)          = "unsupported matrix accumulator type " ++ show ty
  show (ErrSeedForbiddenMma bits)        = "non-zero reduction seed 0x" ++ show bits ++ " forbidden on matrix engine"
  show (ErrSplitKForbidden k)            = "split-K=" ++ show k ++ " lacks explicit split-K reduction permission"
  show ErrSubnormalForbiddenMma          = "strict subnormal preservation forbids unspecified-subnormal matrix engine"
  show (ErrContractionGeometry k x y)    = "invalid " ++ show k ++ " launch geometry for " ++ show x ++ "x" ++ show y
  show ErrUnsupportedFence              = "device or system fence unsupported on this profile"
  show ErrGridSpinForbidden              = "cross-block grid spin wait forbidden (unscheduled blocks cannot progress)"
  show (ErrUnknownPostCompile what)      = "launch clearance requires post-compile fact: " ++ what
  show (ErrSubgroupMismatch got expW)    = "compiled subgroup width " ++ show got ++ " /= expected " ++ show expW

||| Exact 2D warp participation rule: a 2D block `(bx, by)` has uniform 32-lane
||| warps iff `bx` is a multiple of 32 OR `bx` divides 32 with `bx * by` a multiple of 32.
public export
warpDivisible2D : (warp, bx, by : Nat) -> Bool
warpDivisible2D warp bx by =
  warp > 0 && bx > 0 && by > 0
  && natMod (bx * by) warp == 0
  && (natMod bx warp == 0 || natMod warp bx == 0)

||| Multi-stage (`stages >= 2`) aligned shared-memory ring buffer layout.
public export
record RingLayout where
  constructor MkRingLayout
  stages         : Nat
  sliceBytes     : Nat
  alignBytes     : Nat
  maxSharedBytes : Nat
  0 atLeastTwo   : LTE 2 stages
  0 posSlice     : LTE 1 sliceBytes
  0 fitsTotal    : LTE (stages * sliceBytes) maxSharedBytes

public export
ringOffset : (l : RingLayout) -> Fin l.stages -> Nat
ringOffset l s = finToNat s * l.sliceBytes

0 lteMultMonoR : (a, b, w : Nat) -> LTE a b -> LTE (a * w) (b * w)
lteMultMonoR Z     _     _ _          = LTEZero
lteMultMonoR (S _) Z     _ p          = absurd p
lteMultMonoR (S a) (S b) w (LTESucc p) = plusLteMonotoneLeft w (a * w) (b * w) (lteMultMonoR a b w p)

0 natLtOrGt : (a, b : Nat) -> Not (a = b) -> Either (LT a b) (LT b a)
natLtOrGt Z     Z     neq = void (neq Refl)
natLtOrGt Z     (S _) _   = Left (LTESucc LTEZero)
natLtOrGt (S _) Z     _   = Right (LTESucc LTEZero)
natLtOrGt (S a) (S b) neq = case natLtOrGt a b (\eq => neq (cong S eq)) of
  Left lt  => Left (LTESucc lt)
  Right gt => Right (LTESucc gt)

0 sliceStepEq : (k, w : Nat) -> k * w + w = S k * w
sliceStepEq k w = plusCommutative (k * w) w

0 finNatInj : (a, b : Fin n) -> finToNat a = finToNat b -> a = b
finNatInj FZ     FZ     _  = Refl
finNatInj (FS x) (FS y) eq = cong FS (finNatInj x y (cong pred eq))
finNatInj FZ     (FS _) eq = absurd eq
finNatInj (FS _) FZ     eq = absurd eq

0 finLtBound : (x : Fin n) -> LTE (S (finToNat x)) n
finLtBound FZ     = LTESucc LTEZero
finLtBound (FS x) = LTESucc (finLtBound x)

||| Universal erased non-aliasing proof for any two distinct stages of an aligned
||| double- or multi-buffered tile ring: `[off(s1), off(s1)+slice)` and
||| `[off(s2), off(s2)+slice)` are strictly disjoint in shared-memory bytes.
public export
0 ringSlicesDisjoint :
  (l : RingLayout) -> (s1, s2 : Fin l.stages) -> Not (s1 = s2) ->
  Either (LTE (ringOffset l s1 + l.sliceBytes) (ringOffset l s2))
         (LTE (ringOffset l s2 + l.sliceBytes) (ringOffset l s1))
ringSlicesDisjoint l s1 s2 neq =
  case natLtOrGt (finToNat s1) (finToNat s2) (\eq => neq (finNatInj s1 s2 eq)) of
    Left lt  => Left (rewrite sliceStepEq (finToNat s1) l.sliceBytes in
                      lteMultMonoR (S (finToNat s1)) (finToNat s2) l.sliceBytes lt)
    Right gt => Right (rewrite sliceStepEq (finToNat s2) l.sliceBytes in
                       lteMultMonoR (S (finToNat s2)) (finToNat s1) l.sliceBytes gt)

||| Every stage slice `[off(s), off(s)+slice)` fits inside `maxSharedBytes`.
public export
0 ringSliceWithinBudget : (l : RingLayout) -> (s : Fin l.stages) ->
                          LTE (ringOffset l s + l.sliceBytes) l.maxSharedBytes
ringSliceWithinBudget l s =
  rewrite sliceStepEq (finToNat s) l.sliceBytes in
  transitive (lteMultMonoR (S (finToNat s)) l.stages l.sliceBytes (finLtBound s)) l.fitsTotal

-- 2. Exact Static Resource Bills & Sealed Post-Compile Launch Clearance

public export
record StaticBill where
  constructor MkStaticBill
  localBytesPerThread : Nat
  blockX, blockY, blockZ : Nat
  needsWarpAlign      : Bool
  staticSharedBytes   : Nat
  dynamicSharedBytes  : Nat
  tmemCols            : Nat
  namedBarriers       : Nat
  clusterBlocks       : Nat
  bufferSlots         : Nat
  grid                : Maybe (Nat, Nat, Nat)

public export
Eq StaticBill where
  a == b = a.localBytesPerThread == b.localBytesPerThread
        && a.blockX == b.blockX && a.blockY == b.blockY && a.blockZ == b.blockZ
        && a.needsWarpAlign == b.needsWarpAlign
        && a.staticSharedBytes == b.staticSharedBytes
        && a.dynamicSharedBytes == b.dynamicSharedBytes
        && a.tmemCols == b.tmemCols && a.namedBarriers == b.namedBarriers
        && a.clusterBlocks == b.clusterBlocks && a.bufferSlots == b.bufferSlots
        && a.grid == b.grid

public export
record PostCompileFacts where
  constructor MkPostCompileFacts
  compiledRegsPerThread         : CompileFact Nat
  compiledStaticSharedBytes     : CompileFact Nat
  pipelineMaxThreadsPerGroup    : CompileFact Nat
  driverDynamicSharedOptInBytes : CompileFact Nat
  observedSubgroupWidth         : CompileFact Nat

public export
unknownPostCompile : PostCompileFacts
unknownPostCompile =
  MkPostCompileFacts UnknownPostCompile UnknownPostCompile UnknownPostCompile UnknownPostCompile UnknownPostCompile

||| Exact 4-sub-partition NVIDIA block register cap:
||| `min maxRegsPerThread (natDiv 64 (natCeilDiv warpsPerBlock subPartitions) * regGranularity)`.
||| E.g., for 9 warps/block on GA102/GB20x: `ceil(9/4)=3`, `floor(64/3)*8 = 21*8 = 168`.
public export
ptxMaxRegsForWarps : SmLimits -> Nat -> Nat
ptxMaxRegsForWarps sm Z = sm.maxRegsPerThread
ptxMaxRegsForWarps sm warps =
  let perSub = max 1 (natCeilDiv warps sm.subPartitions)
      regUnitsPerSub = natDiv (natDiv sm.regsPerSm (sm.subPartitions * 32)) sm.regGranularity
  in min sm.maxRegsPerThread (natDiv regUnitsPerSub perSub * sm.regGranularity)

isPow2Range : Nat -> Nat -> Nat -> Bool
isPow2Range lo hi n = n >= lo && n <= hi && (let u : Bits64 = cast n in (u .&. (u - 1)) == 0)

export
data StaticAdmitted : (0 p : GpuProfileId) -> StaticBill -> Type where
  MkStaticAdmitted : (0 p : GpuProfileId) -> (bill : StaticBill) -> StaticAdmitted p bill

export
data LaunchCleared : (0 p : GpuProfileId) -> StaticBill -> PostCompileFacts -> Type where
  MkLaunchCleared : (0 p : GpuProfileId) -> (0 bill : StaticBill) ->
                    (0 facts : PostCompileFacts) -> LaunchCleared p bill facts

export
admitStaticBill : (p : GpuProfileId) -> (bill : StaticBill) -> Either LegalErr (StaticAdmitted p bill)
admitStaticBill p b = do
  let lim = gpuLimits p
      g   = lim.group
      th  = b.blockX * b.blockY * b.blockZ
  when (b.blockX == 0 || b.blockY == 0 || b.blockZ == 0) (Left (ErrThreadsOverflow 0 g.maxThreadsPerGroup))
  when (b.blockX > g.maxBlockX) (Left (ErrBlockDimOverflow b.blockX g.maxBlockX))
  when (b.blockY > g.maxBlockY) (Left (ErrBlockDimOverflow b.blockY g.maxBlockY))
  when (b.blockZ > g.maxBlockZ) (Left (ErrBlockDimOverflow b.blockZ g.maxBlockZ))
  when (th > g.maxThreadsPerGroup) (Left (ErrThreadsOverflow th g.maxThreadsPerGroup))
  when (b.needsWarpAlign && not (warpDivisible2D g.subgroupWidth b.blockX (b.blockY * b.blockZ)))
       (Left (ErrWarpMisaligned th g.subgroupWidth))
  when (b.localBytesPerThread > g.maxLocalBytesPerThread)
       (Left (ErrLocalMemOverflow b.localBytesPerThread g.maxLocalBytesPerThread))
  when (b.bufferSlots > g.maxBufferSlots)
       (Left (ErrBufferSlotsOverflow b.bufferSlots g.maxBufferSlots))
  when (b.namedBarriers > g.maxNamedBarriers)
       (Left (ErrBarriersOverflow b.namedBarriers g.maxNamedBarriers))
  when (b.clusterBlocks == 0 || b.clusterBlocks > g.maxClusterBlocks)
       (Left (ErrClusterUnsupported b.clusterBlocks g.maxClusterBlocks))
  case lim.shared of
    MetalTgLim maxTg _ =>
      when (b.staticSharedBytes + b.dynamicSharedBytes > maxTg)
           (Left (ErrSharedOverflow (b.staticSharedBytes + b.dynamicSharedBytes) maxTg))
    PtxSharedLim _ maxOptIn maxStatic _ _ => do
      when (b.staticSharedBytes > maxStatic)
           (Left (ErrSharedOverflow b.staticSharedBytes maxStatic))
      let tot = b.staticSharedBytes + b.dynamicSharedBytes
      when (tot > maxOptIn) (Left (ErrSharedOverflow tot maxOptIn))
  case (lim.tmem, b.tmemCols) of
    (_, Z) => Right ()
    (Nothing, _) => Left ErrTmemUnsupported
    (Just tm, cols) =>
      unless (isPow2Range tm.minCols tm.maxCols cols) (Left (ErrTmemInvalidCols cols tm.maxCols))
  case b.grid of
    Nothing => Right ()
    Just (gx, gy, gz) => do
      let gl = lim.grid
      when (gx > gl.maxGridX) (Left (ErrGridLimitOverflow gx gl.maxGridX))
      when (gy > gl.maxGridY) (Left (ErrGridLimitOverflow gy gl.maxGridY))
      when (gz > gl.maxGridZ) (Left (ErrGridLimitOverflow gz gl.maxGridZ))
      case gl.maxGlobalCoord32 of
        Nothing => Right ()
        Just cap => do
          when (gx * b.blockX > cap) (Left (ErrGridLimitOverflow (gx * b.blockX) cap))
          when (gy * b.blockY > cap) (Left (ErrGridLimitOverflow (gy * b.blockY) cap))
          when (gz * b.blockZ > cap) (Left (ErrGridLimitOverflow (gz * b.blockZ) cap))
  Right (MkStaticAdmitted p b)

||| Discharge post-compile facts from `ptxas`/CUDA driver or `MTLComputePipelineState`.
||| Refuses `UnknownPostCompile` for every required fact — estimates never clear a launch.
export
clearForLaunch : (p : GpuProfileId) -> {0 bill : StaticBill} -> StaticAdmitted p bill ->
                 (facts : PostCompileFacts) -> Either LegalErr (LaunchCleared p bill facts)
clearForLaunch p (MkStaticAdmitted _ b) f = do
  let lim = gpuLimits p
      th  = b.blockX * b.blockY * b.blockZ
  Known obsSub <- pure f.observedSubgroupWidth
    | UnknownPostCompile => Left (ErrUnknownPostCompile "subgroup width")
  when (obsSub /= lim.group.subgroupWidth) (Left (ErrSubgroupMismatch obsSub lim.group.subgroupWidth))
  Known compStatic <- pure f.compiledStaticSharedBytes
    | UnknownPostCompile => Left (ErrUnknownPostCompile "compiled static shared bytes")
  case lim.shared of
    MetalTgLim maxTg _ => do
      Known psoMaxTh <- pure f.pipelineMaxThreadsPerGroup
        | UnknownPostCompile => Left (ErrUnknownPostCompile "Metal PSO maxTotalThreadsPerThreadgroup")
      when (th > psoMaxTh) (Left (ErrThreadsOverflow th psoMaxTh))
      let tot = compStatic + b.dynamicSharedBytes
      when (tot > maxTg) (Left (ErrSharedOverflow tot maxTg))
    PtxSharedLim _ maxOptIn maxStatic _ _ => do
      Known regs <- pure f.compiledRegsPerThread
        | UnknownPostCompile => Left (ErrUnknownPostCompile "ptxas registers/thread")
      case lim.sm of
        Nothing => Right ()
        Just sm => do
          let warps = max 1 (natCeilDiv th lim.group.subgroupWidth)
              cap   = ptxMaxRegsForWarps sm warps
          when (regs > cap) (Left (ErrRegsOverflow regs cap))
      when (compStatic > maxStatic) (Left (ErrSharedOverflow compStatic maxStatic))
      let tot = compStatic + b.dynamicSharedBytes
      when (tot > maxOptIn) (Left (ErrSharedOverflow tot maxOptIn))
      when (tot > maxStatic) $ do
        Known optIn <- pure f.driverDynamicSharedOptInBytes
          | UnknownPostCompile => Left (ErrUnknownPostCompile "CUDA dynamic shared opt-in attribute")
        when (tot > optIn) (Left (ErrDynamicSharedNotOptedIn tot optIn))
  Right (MkLaunchCleared p b f)

||| Derive active blocks/SM only when exact post-compile facts are `Known`.
export
deriveSmOccupancy : (p : GpuProfileId) -> StaticBill -> PostCompileFacts -> CompileFact Nat
deriveSmOccupancy p b f = case (gpuLimits p).sm of
  Nothing => UnknownPostCompile
  Just sm => case (f.compiledRegsPerThread, f.compiledStaticSharedBytes) of
    (Known regs, Known compSt) =>
      let th      = max 1 (b.blockX * b.blockY * b.blockZ)
          warps   = max 1 (natCeilDiv th (gpuLimits p).group.subgroupWidth)
          limW    = natDiv sm.maxWarpsPerSm warps
          limR    = if regs == 0 then limW else natDiv sm.regsPerSm (max 1 (warps * 32 * regs))
          smCap   = case (gpuLimits p).shared of PtxSharedLim s _ _ _ _ => s; MetalTgLim s _ => s
          totS    = compSt + b.dynamicSharedBytes
          limS    = if totS == 0 then limW else natDiv smCap totS
      in Known (min limW (min limR limS))
    _ => UnknownPostCompile

-- 3. Closed Numeric Legality & Unified Contraction Schedule Checking

public export
mmaInputBytes : GpuProfileId -> ContractionDesc -> ContractionTileKind -> Nat
mmaInputBytes p desc kind =
  if isMmaTileKind kind then case mmaFragment p desc of
    Just FmtF32        => 4
    Just FmtBf16Widen  => 4
    Just _             => 2
    Nothing            => 0
  else 0

mergeStride : ContractionTileKind -> ContractionForm -> Nat
mergeStride TileSimdgroupMma (FormOnlineVocabStage1 {}) =
  3 * tyElemBytes TF32 + tyElemBytes (TInt W32 Signed)
mergeStride _ _ = 0

stagedBytes : Bool -> Nat -> Nat -> Nat -> Nat -> Nat
stagedBytes False _ _ _ _ = 0
stagedBytes True rows width pad bytes = rows * (width + pad) * bytes

public export
stageBytes : Nat -> ContractionSchedule -> (Nat, Nat)
stageBytes width s =
  (stagedBytes s.stageLhsSmem s.tileM s.tileK s.smemPadElems width,
   stagedBytes s.stageRhsSmem s.tileK s.tileN s.smemPadElems width)

public export
contractionSharedBytes : GpuProfileId -> ContractionDesc -> ContractionSchedule -> Nat
contractionSharedBytes p desc sched =
  let (lhsB, rhsB) = stageBytes (mmaInputBytes p desc sched.tileKind) sched
      mergeB = sched.tileM * sched.sgN * mergeStride sched.tileKind desc.form
      -- One aligned mbarrier and the slot for tcgen05.alloc's result.
      control = if sched.tileKind == TileBlackwellTcgen05 then the Nat 32 else 0
  in (lhsB + rhsB) * max 1 sched.pipelineStages + mergeB + control

||| Single numeric legality choke point binding all 9 dimensions.
export
admitContractionNumerics : (p : GpuProfileId) -> (desc : ContractionDesc) -> (seed : Bits32) ->
                           (sched : ContractionSchedule) -> Either LegalErr (NumericContract, MmaAccumPolicy)
admitContractionNumerics p desc seed sched = do
  let nc = numericContractOf desc seed
  when (sched.splitK /= 1) (Left (ErrSplitKForbidden sched.splitK))
  if not (isMmaTileKind sched.tileKind) then Right (nc, AccExactF32) else do
    when (not (fpContractAllowsMma desc.fpContract)) (Left ErrFpContractRequired)
    when (seed /= 0) (Left (ErrSeedForbiddenMma seed))
    when (nc.subnormals == PreserveSubnormals) (Left ErrSubnormalForbiddenMma)
    Just accPol <- pure (resolveMmaAccumPolicy desc.accTy desc.fpContract)
      | Nothing => Left (ErrAccumUnsupported desc.accTy)
    when (sched.tileKind /= TileSimdgroupMma && (desc.accTy /= TF32 || desc.outTy /= TF32))
         (Left (ErrAccumUnsupported desc.accTy))
    case desc.form of
      FormOnlineVocabStage1 _ _ _ _ _ _ _ _ _ chunkFpc =>
        when (not (chunkFpc.allowReassoc && chunkFpc.allowApproxMath)) (Left ErrFpContractRequired)
      _ => Right ()
    Right (nc, accPol)

||| Strict exact scalar contraction stays legal even when every optional MMA is illegal.
public export
0 exactContractionAlwaysLegal : (p : GpuProfileId) -> (d : ContractionDesc) -> (seed : Bits32) ->
                                (s : ContractionSchedule) -> s.tileKind = TileScalarExact -> s.splitK = 1 ->
                                admitContractionNumerics p d seed s = Right (numericContractOf d seed, AccExactF32)
exactContractionAlwaysLegal p d seed (MkContractionSchedule tm tn tk sm sn tx ty sl sr pad stg swz dyn tmc cl 1 TileScalarExact sb) Refl Refl = Refl

public export
contractionGeometry : GpuProfileId -> ContractionSchedule -> Bool
contractionGeometry p s =
  let lim    = gpuLimits p
      staged = s.stageLhsSmem || s.stageRhsSmem
      divides : Nat -> Nat -> Bool
      divides d n = d > 0 && natMod n d == 0
      mma = s.tileM > 0 && s.tileN > 0 && s.tileK > 0 && s.clusterBlocks == 1 && s.threadsY == 1
            && s.threadsX == s.sgM * s.sgN * lim.group.subgroupWidth
            && divides (s.sgM * lim.mmaM) s.tileM
            && divides (s.sgN * lim.mmaN) s.tileN
            && divides lim.mmaK s.tileK
      metal = gpuBackend p == BackendMetal && mma && not staged && not s.useXorSwizzle &&
              s.pipelineStages == 1 && s.smemPadElems == 0 && s.tmemCols == 0
  in case s.tileKind of
       TileCpuRegBlock      => False
       TileScalarExact      => not staged && s.threadsX == s.tileN && s.threadsY == s.tileM
       TileSimdgroupMma     => metal
       TileMetal4Coop       => metal && lim.supportsMetal4Coop &&
         elem (s.tileM, s.tileN, s.threadsX) [(32,32,128), (64,64,128), (64,128,256), (128,128,256)]
       TileAmpereMma        => p == ProfPtxSm86 && mma
       TileBlackwellTcgen05 => lim.supportsTcgen05 && mma && s.tileM == 128 && s.tileN == 64 &&
         s.tileK == 16 && s.threadsX == 128 && s.tmemCols == 64 && s.stageLhsSmem &&
         s.stageRhsSmem && not s.useXorSwizzle && s.smemPadElems == 0 && s.pipelineStages == 1
         && not s.dynamicSharedOptIn
       TileBlackwellWarpMma => p == ProfPtxSm120a && mma

public export
contractionStaticBill : GpuProfileId -> ContractionDesc -> ContractionSchedule -> StaticBill
contractionStaticBill p desc s =
  let totalSh = contractionSharedBytes p desc s
      (stSh, dynSh) = if s.dynamicSharedOptIn then (the Nat 0, totalSh) else (totalSh, the Nat 0)
      cl = max 1 s.clusterBlocks
  in MkStaticBill 0 s.threadsX s.threadsY 1 (isMmaTileKind s.tileKind || s.threadsX * s.threadsY >= 32)
                  stSh dynSh s.tmemCols 0 cl 3 Nothing

public export
record ValidContractionSchedule (0 p : GpuProfileId) (0 desc : ContractionDesc) where
  constructor MkValidContractionSchedule
  sched        : ContractionSchedule
  numeric      : NumericContract
  accPolicy    : MmaAccumPolicy
  bill         : StaticBill
  admitted     : StaticAdmitted p bill
  0 geometry   : contractionGeometry p sched = True
  0 staging    : sched.sharedBytes = contractionSharedBytes p desc sched

||| Check a concrete GPU contraction schedule without mutating or forging
||| `sharedBytes`. Use `withExactSharedBytes` to compute exact staging bytes cleanly.
public export
withExactSharedBytes : GpuProfileId -> ContractionDesc -> ContractionSchedule -> ContractionSchedule
withExactSharedBytes p desc s = { sharedBytes := contractionSharedBytes p desc s } s

export
checkContractionSchedule : (p : GpuProfileId) -> (desc : ContractionDesc) -> (seed : Bits32) ->
                           (sched : ContractionSchedule) -> Either LegalErr (ValidContractionSchedule p desc)
checkContractionSchedule p desc seed sched = do
  let lim    = gpuLimits p
      staged = sched.stageLhsSmem || sched.stageRhsSmem
      expSh  = contractionSharedBytes p desc sched
  when (sched.tileM == 0 || sched.tileN == 0 || sched.tileK == 0) (Left (ErrBadTileFactor 0))
  when (isMmaTileKind sched.tileKind && mmaInputBytes p desc sched.tileKind == 0)
       (Left ErrTensorCoreUnsupported)
  when (sched.pipelineStages == 0 || sched.pipelineStages > 4)
       (Left (ErrBadPipelineStages sched.pipelineStages))
  when (sched.pipelineStages > 1 && not staged) (Left ErrDoubleBufferNeedsShared)
  when (sched.pipelineStages > 1 && not lim.supportsCpAsync) (Left ErrCpAsyncUnsupported)
  let Yes shEq = decEq sched.sharedBytes (contractionSharedBytes p desc sched) | No _ => Left (ErrSharedMismatch sched.sharedBytes expSh)
  let IsTrue geom = decideBool (contractionGeometry p sched)
        | IsFalse _ => Left (ErrContractionGeometry sched.tileKind sched.threadsX sched.threadsY)
  (nc, accPol) <- admitContractionNumerics p desc seed sched
  let b = contractionStaticBill p desc sched
  adm <- admitStaticBill p b
  Right (MkValidContractionSchedule sched nc accPol b adm geom shEq)

-- CPU schedule witness (kept strictly disjoint from GPU profiles).

public export
record ValidCpuSchedule (0 cpu : CpuProfileId) (0 desc : ContractionDesc) where
  constructor MkValidCpuSchedule
  tileM : Nat
  tileN : Nat
  0 posM : LTE 1 tileM
  0 posN : LTE 1 tileN

export
checkCpuSchedule : (cpu : CpuProfileId) -> (desc : ContractionDesc) -> (tm, tn : Nat) ->
                   Either LegalErr (ValidCpuSchedule cpu desc)
checkCpuSchedule cpu desc tm tn = do
  when (tm == 0) (Left (ErrBadTileFactor 0))
  when (tn == 0) (Left (ErrBadTileFactor 0))
  let regs = 2 * tm + 2
      cap  = cpuMaxRegs cpu
  when (regs > cap) (Left (ErrRegsOverflow regs cap))
  let IsTrue pm = decideBool (1 <= tm) | IsFalse _ => Left (ErrBadTileFactor 0)
      IsTrue pn = decideBool (1 <= tn) | IsFalse _ => Left (ErrBadTileFactor 0)
  Right (MkValidCpuSchedule tm tn (lteBoolSound _ _ pm) (lteBoolSound _ _ pn))
