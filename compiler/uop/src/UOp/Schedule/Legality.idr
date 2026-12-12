-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Total, proof-carrying schedule legality checker and universal shared-memory
||| bank-conflict-freedom theorems over `UOp.Schedule.Spec`.
|||
||| Boundary parsing: `checkSchedule` validates every GPU/CPU microarchitectural
||| constraint once and mints a `ValidSchedule hw shape` carrying erased (`0`)
||| machine-checked proofs for shared SRAM, threadgroup size, register budget,
||| and warp alignment. Zero runtime proof-construction overhead (`BoolDec` -> `0`).
module UOp.Schedule.Legality

import Data.List
import Data.Nat
import UOp.Op
import UOp.TargetProofs
import UOp.Schedule.Spec
import UOp.Types

%default total

-- 1. Zero-Cost Boundary Boolean Decision & Erased `LTE` / `Eq` Lifting

||| Runtime-free witness lifting an O(1) boolean decision to an erased (`0`) proof.
public export
data BoolDec : Bool -> Type where
  IsTrue  : (0 prf : b = True)  -> BoolDec b
  IsFalse : (0 prf : b = False) -> BoolDec b

public export
decideBool : (b : Bool) -> BoolDec b
decideBool True  = IsTrue Refl
decideBool False = IsFalse Refl

public export
0 lteBoolSound : (a, b : Nat) -> (a <= b) = True -> LTE a b
lteBoolSound Z     _     _ = LTEZero
lteBoolSound (S _) Z     h = absurd h
lteBoolSound (S a) (S b) h = LTESucc (lteBoolSound a b h)

public export
0 natEqZeroSound : (a : Nat) -> (a == 0) = True -> a = 0
natEqZeroSound Z     _ = Refl
natEqZeroSound (S _) h = absurd h

-- 2. Closed Legality Error ADT (Zero Stringly-Typed Control Flow)

public export
data LegalErr
  = ErrAxisOutOfRange Nat Nat
  | ErrBadTileFactor Nat
  | ErrTileExceedsExtent Nat Nat
  | ErrTileOnReduceAxis Nat
  | ErrNotReduceAxis Nat
  | ErrIllegalAxisSwap Nat Nat
  | ErrBadBindAxis Nat AxisKind
  | ErrThreadsOverflow Nat Nat
  | ErrWarpMisaligned Nat Nat
  | ErrSharedUnsupported
  | ErrOperandOutOfRange Nat Nat
  | ErrDuplicateStage Nat
  | ErrSharedOverflow Nat Nat
  | ErrRegsOverflow Nat Nat
  | ErrCpAsyncUnsupported
  | ErrBadPipelineStages Nat
  | ErrDoubleBufferNeedsShared
  | ErrTensorCoreUnsupported
  | ErrKernelNotMmaCompatible
  | ErrMmaShapeMismatch Nat Nat Nat Nat Nat Nat
  | ErrMmaExtentTooSmall Nat Nat
  | ErrEpilogueOutOfRange Nat Nat
  | ErrDuplicateEpilogue Nat
  | ErrOnlineReduceInvalid
  | ErrDuplicateOnlineFusion
  | ErrFpContractRequired
  | ErrContractionGeometry ContractionTileKind Nat Nat

public export
Eq LegalErr where
  ErrAxisOutOfRange a1 b1 == ErrAxisOutOfRange a2 b2 = a1 == a2 && b1 == b2
  ErrBadTileFactor f1 == ErrBadTileFactor f2 = f1 == f2
  ErrTileExceedsExtent a1 b1 == ErrTileExceedsExtent a2 b2 = a1 == a2 && b1 == b2
  ErrTileOnReduceAxis a1 == ErrTileOnReduceAxis a2 = a1 == a2
  ErrNotReduceAxis a1 == ErrNotReduceAxis a2 = a1 == a2
  ErrIllegalAxisSwap a1 b1 == ErrIllegalAxisSwap a2 b2 = a1 == a2 && b1 == b2
  ErrBadBindAxis a1 k1 == ErrBadBindAxis a2 k2 = a1 == a2 && k1 == k2
  ErrThreadsOverflow a1 b1 == ErrThreadsOverflow a2 b2 = a1 == a2 && b1 == b2
  ErrWarpMisaligned a1 b1 == ErrWarpMisaligned a2 b2 = a1 == a2 && b1 == b2
  ErrSharedUnsupported == ErrSharedUnsupported = True
  ErrOperandOutOfRange a1 b1 == ErrOperandOutOfRange a2 b2 = a1 == a2 && b1 == b2
  ErrDuplicateStage a1 == ErrDuplicateStage a2 = a1 == a2
  ErrSharedOverflow a1 b1 == ErrSharedOverflow a2 b2 = a1 == a2 && b1 == b2
  ErrRegsOverflow a1 b1 == ErrRegsOverflow a2 b2 = a1 == a2 && b1 == b2
  ErrCpAsyncUnsupported == ErrCpAsyncUnsupported = True
  ErrBadPipelineStages a1 == ErrBadPipelineStages a2 = a1 == a2
  ErrDoubleBufferNeedsShared == ErrDoubleBufferNeedsShared = True
  ErrTensorCoreUnsupported == ErrTensorCoreUnsupported = True
  ErrKernelNotMmaCompatible == ErrKernelNotMmaCompatible = True
  ErrMmaShapeMismatch a1 b1 c1 d1 e1 f1 == ErrMmaShapeMismatch a2 b2 c2 d2 e2 f2 =
    a1 == a2 && b1 == b2 && c1 == c2 && d1 == d2 && e1 == e2 && f1 == f2
  ErrMmaExtentTooSmall a1 b1 == ErrMmaExtentTooSmall a2 b2 = a1 == a2 && b1 == b2
  ErrEpilogueOutOfRange a1 b1 == ErrEpilogueOutOfRange a2 b2 = a1 == a2 && b1 == b2
  ErrDuplicateEpilogue a1 == ErrDuplicateEpilogue a2 = a1 == a2
  ErrOnlineReduceInvalid == ErrOnlineReduceInvalid = True
  ErrDuplicateOnlineFusion == ErrDuplicateOnlineFusion = True
  ErrFpContractRequired == ErrFpContractRequired = True
  ErrContractionGeometry k x y == ErrContractionGeometry k' x' y' = k == k' && x == x' && y == y'
  _ == _ = False

public export
Show LegalErr where
  show (ErrAxisOutOfRange k n) = "axis " ++ show k ++ " out of range (count=" ++ show n ++ ")"
  show (ErrBadTileFactor f) = "invalid tile/unroll factor " ++ show f ++ " (must be > 1)"
  show (ErrTileExceedsExtent f e) = "factor " ++ show f ++ " exceeds extent " ++ show e
  show (ErrTileOnReduceAxis k) = "TileAxis applied to reduction axis " ++ show k ++ " (use SplitReduce)"
  show (ErrNotReduceAxis k) = "SplitReduce applied to spatial axis " ++ show k
  show (ErrIllegalAxisSwap a b) = "illegal axis swap (" ++ show a ++ ", " ++ show b ++ ")"
  show (ErrBadBindAxis k ax) = "illegal bind axis " ++ show k ++ " -> " ++ axisKindName ax
  show (ErrThreadsOverflow got lim) = "threads/group " ++ show got ++ " > max " ++ show lim
  show (ErrWarpMisaligned got w) = "threads/group " ++ show got ++ " not multiple of warp " ++ show w
  show ErrSharedUnsupported = "shared memory unsupported on target"
  show (ErrOperandOutOfRange o n) = "operand " ++ show o ++ " out of range (count=" ++ show n ++ ")"
  show (ErrDuplicateStage o) = "operand " ++ show o ++ " already staged in shared memory"
  show (ErrSharedOverflow got lim) = "shared memory " ++ show got ++ "B > max " ++ show lim ++ "B"
  show (ErrRegsOverflow got lim) = "registers/thread " ++ show got ++ " > max " ++ show lim
  show ErrCpAsyncUnsupported = "cp.async double-buffering unsupported on target"
  show (ErrBadPipelineStages s) = "double-buffer stages " ++ show s ++ " outside [2, 4]"
  show ErrDoubleBufferNeedsShared = "DoubleBuffer requires at least one StageShared operand"
  show ErrTensorCoreUnsupported = "tensor core MMA unsupported on target"
  show ErrKernelNotMmaCompatible = "kernel shape does not support MMA"
  show (ErrMmaShapeMismatch m n k hm hn hk) =
    "MMA tile " ++ show m ++ "x" ++ show n ++ "x" ++ show k
    ++ " != target " ++ show hm ++ "x" ++ show hn ++ "x" ++ show hk
  show (ErrMmaExtentTooSmall ext req) = "kernel extent " ++ show ext ++ " < MMA dim " ++ show req
  show (ErrEpilogueOutOfRange e n) = "epilogue " ++ show e ++ " out of range (count=" ++ show n ++ ")"
  show (ErrDuplicateEpilogue e) = "epilogue " ++ show e ++ " already fused"
  show ErrOnlineReduceInvalid = "OnlineReduceFusion requires associative monoid pair"
  show ErrDuplicateOnlineFusion = "OnlineReduceFusion already applied"
  show ErrFpContractRequired = "hardware MMA or scale factoring forbidden under FpExactOrder"
  show (ErrContractionGeometry kind x y) = "invalid " ++ show kind ++ " launch geometry for " ++ show x ++ "x" ++ show y ++ " threads"

-- 3. Tracked Schedule State & Resource Accounting

public export
record AxisState where
  constructor MkAxisState
  origExtent   : Nat
  role         : AxisRole
  vectorizable : Bool
  tileFactor   : Nat        -- 1 = untiled; > 1 = inner tile extent
  upcastFactor : Nat        -- 1 = scalar; > 1 = SIMD / vector lanes
  unrollFactor : Nat        -- 1 = unrolled 1x; > 1 = register unroll
  binding      : AxisKind

public export
Eq AxisState where
  a == b = a.origExtent   == b.origExtent
        && a.role         == b.role
        && a.vectorizable == b.vectorizable
        && a.tileFactor   == b.tileFactor
        && a.upcastFactor == b.upcastFactor
        && a.unrollFactor == b.unrollFactor
        && a.binding      == b.binding

public export
activeExtent : AxisState -> Nat
activeExtent ax = if ax.tileFactor > 1 then ax.tileFactor else ax.origExtent

public export
record StagedTile where
  constructor MkStagedTile
  operandIdx : Nat
  padElems   : Nat

public export
Eq StagedTile where
  a == b = a.operandIdx == b.operandIdx && a.padElems == b.padElems

public export
record SchedState where
  constructor MkSchedState
  axes            : List AxisState
  axisOrder       : List Nat
  staged          : List StagedTile
  pipelineStages  : Nat               -- 1 = single-buffered, 2..4 = cp.async multi-buffered
  mmaTile         : Maybe (Nat, Nat, Nat)
  fusedEpilogues  : List Nat
  onlineFused     : Bool
  threadsPerGroup : Nat
  sharedBytes     : Nat
  regsPerThread   : Nat

public export
initAxisState : AxisSpec -> AxisState
initAxisState sp = MkAxisState sp.extent sp.role sp.vectorizable 1 1 1 AxisLoop

iotaNat : Nat -> Nat -> List Nat
iotaNat _ Z     = []
iotaNat i (S k) = i :: iotaNat (S i) k

public export
initSchedState : KernelShape -> SchedState
initSchedState shape =
  MkSchedState
    (map initAxisState shape.axes)
    (iotaNat 0 (length shape.axes))
    [] 1 Nothing [] False 1 0 4

-- Resource calculation from finalized schedule state

tileExtentOf : List AxisState -> Nat -> Nat
tileExtentOf axs idx =
  case nthList idx axs of
    Nothing => 1
    Just ax => activeExtent ax

operandStageBytes : List AxisState -> List OperandSpec -> StagedTile -> Nat
operandStageBytes axs ops st =
  case nthList st.operandIdx ops of
    Nothing => 0
    Just op =>
      let rTile = tileExtentOf axs op.rowAxis
          cTile = tileExtentOf axs op.colAxis
      in rTile * (cTile + st.padElems) * op.elemBytes

public export
computeSharedBytes : List AxisState -> KernelShape -> List StagedTile -> Nat -> Nat
computeSharedBytes axs shape staged stages =
  let baseBytes = foldl (\acc, st => acc + operandStageBytes axs shape.operands st) 0 staged
  in baseBytes * stages

localContrib : AxisState -> Nat
localContrib ax =
  if ax.binding == AxisLocal then
    let work = activeExtent ax
        perThread = max 1 (ax.upcastFactor * ax.unrollFactor)
    in max 1 (natCeilDiv work perThread)
  else 1

public export
computeThreadsPerGroup : HwProfile -> List AxisState -> Maybe (Nat, Nat, Nat) -> Nat
computeThreadsPerGroup hw axs mma =
  if not hw.isGpu then 1
  else
    let hasLocal = any (\a => a.binding == AxisLocal) axs
        hasWarp  = any (\a => a.binding == AxisWarp) axs
        locProd  = foldl (\acc, a => acc * localContrib a) 1 axs
        raw      = if hasLocal && hasWarp then locProd * hw.warpWidth
                   else if hasLocal then locProd
                   else if hasWarp then hw.warpWidth
                   else case mma of
                          Just _  => hw.warpWidth * 4  -- 4 warps/CTA default for MMA
                          Nothing => hw.warpWidth
    in max 1 raw

public export
computeRegsPerThread : HwProfile -> KernelShape -> List AxisState -> Maybe (Nat, Nat, Nat) -> Nat
computeRegsPerThread hw shape axs mma =
  let elemB      = tyElemBytes shape.elemTy
      upProd     = foldl (\acc, a => acc * a.upcastFactor) 1 axs
      unProd     = foldl (\acc, a => acc * a.unrollFactor) 1 axs
      baseRegs : Nat = if hw.isGpu then 8 else 4
      -- On CPU, upcast lanes pack into wide SIMD vector registers (AVX2=32B, SME2=64B);
      -- on GPU, each thread holds scalar 32-bit registers (4B each).
      laneRegB   = if hw.isGpu then 4 else max 4 hw.simdWidthBytes
      vecRegs    = max 1 (natCeilDiv (upProd * elemB) laneRegB)
      accumRegs  = vecRegs * unProd
      mmaRegs : Nat = case mma of
        Nothing       => 0
        Just (m, n, _) =>
          if hw.isGpu
            then 16 + natCeilDiv (m * n) (max 1 hw.warpWidth)
            else 8
  in baseRegs + accumRegs + mmaRegs

-- 4. Step-by-Step Legality Transition

isGpuOnlyAxis : AxisKind -> Bool
isGpuOnlyAxis AxisGlobal = True
isGpuOnlyAxis AxisLocal  = True
isGpuOnlyAxis AxisWarp   = True
isGpuOnlyAxis _          = False

swapInOrder : Nat -> Nat -> List Nat -> List Nat
swapInOrder a b = map (\x => if x == a then b else if x == b then a else x)

spatialExtents : List AxisState -> List Nat
spatialExtents [] = []
spatialExtents (ax :: rest) =
  case ax.role of
    AxisSpatial   => ax.origExtent :: spatialExtents rest
    AxisReduction => spatialExtents rest

reduceExtents : List AxisState -> List Nat
reduceExtents [] = []
reduceExtents (ax :: rest) =
  case ax.role of
    AxisReduction => ax.origExtent :: reduceExtents rest
    AxisSpatial   => reduceExtents rest

checkMmaExtents : Nat -> Nat -> Nat -> List AxisState -> Either LegalErr ()
checkMmaExtents m n k axs =
  case (spatialExtents axs, reduceExtents axs) of
    (em :: en :: _, ek :: _) =>
      if em < m then Left (ErrMmaExtentTooSmall em m)
      else if en < n then Left (ErrMmaExtentTooSmall en n)
      else if ek < k then Left (ErrMmaExtentTooSmall ek k)
      else Right ()
    _ => Left ErrKernelNotMmaCompatible

stepLegal : HwProfile -> KernelShape -> SchedState -> SchedStep -> Either LegalErr SchedState
stepLegal _ _ st (TileAxis k f) =
  case nthList k st.axes of
    Nothing => Left (ErrAxisOutOfRange k (length st.axes))
    Just ax =>
      if ax.role == AxisReduction then Left (ErrTileOnReduceAxis k)
      else if f <= 1 then Left (ErrBadTileFactor f)
      else if f > ax.origExtent then Left (ErrTileExceedsExtent f ax.origExtent)
      else
        let ax' = { tileFactor := f } ax
        in Right ({ axes := replaceAt k ax' st.axes } st)

stepLegal _ _ st (SplitReduce k f) =
  case nthList k st.axes of
    Nothing => Left (ErrAxisOutOfRange k (length st.axes))
    Just ax =>
      if ax.role /= AxisReduction then Left (ErrNotReduceAxis k)
      else if f <= 1 then Left (ErrBadTileFactor f)
      else if f > ax.origExtent then Left (ErrTileExceedsExtent f ax.origExtent)
      else
        let ax' = { tileFactor := f } ax
        in Right ({ axes := replaceAt k ax' st.axes } st)

stepLegal _ shape st (SwapAxes a b) =
  let n = length st.axes
  in if a >= n then Left (ErrAxisOutOfRange a n)
     else if b >= n then Left (ErrAxisOutOfRange b n)
     else if a == b then Left (ErrIllegalAxisSwap a b)
     else case (nthList a st.axes, nthList b st.axes) of
       (Just axA, Just axB) =>
         -- Never interchange across a reduction/spatial boundary or dependent reduction
         if axA.role /= axB.role || (shape.hasDependentReduce && (axA.role == AxisReduction || axB.role == AxisReduction))
           then Left (ErrIllegalAxisSwap a b)
           else Right ({ axisOrder := swapInOrder a b st.axisOrder } st)
       _ => Left (ErrAxisOutOfRange a n)

stepLegal _ _ st (UpcastAxis k f) =
  case nthList k st.axes of
    Nothing => Left (ErrAxisOutOfRange k (length st.axes))
    Just ax =>
      let lim = activeExtent ax
      in if f <= 1 then Left (ErrBadTileFactor f)
         else if f > lim then Left (ErrTileExceedsExtent f lim)
         else
           let ax' = { upcastFactor := f } ax
           in Right ({ axes := replaceAt k ax' st.axes } st)

stepLegal _ _ st (UnrollAxis k f) =
  case nthList k st.axes of
    Nothing => Left (ErrAxisOutOfRange k (length st.axes))
    Just ax =>
      let lim = activeExtent ax
      in if f <= 1 then Left (ErrBadTileFactor f)
         else if f > lim then Left (ErrTileExceedsExtent f lim)
         else
           let ax' = { unrollFactor := f } ax
           in Right ({ axes := replaceAt k ax' st.axes } st)

stepLegal hw _ st (BindAxis k kind) =
  case nthList k st.axes of
    Nothing => Left (ErrAxisOutOfRange k (length st.axes))
    Just ax =>
      if not hw.isGpu && isGpuOnlyAxis kind then Left (ErrBadBindAxis k kind)
      else if kind == AxisTensor && not hw.supportsTensorCore then Left (ErrBadBindAxis k kind)
      else if ax.role == AxisReduction && kind == AxisGlobal then Left (ErrBadBindAxis k kind)
      else
        let ax' = { binding := kind } ax
        in Right ({ axes := replaceAt k ax' st.axes } st)

stepLegal hw shape st (StageShared opIdx pad) =
  if hw.maxSharedBytes == 0 then Left ErrSharedUnsupported
  else if opIdx >= length shape.operands then Left (ErrOperandOutOfRange opIdx (length shape.operands))
  else if any (\s => s.operandIdx == opIdx) st.staged then Left (ErrDuplicateStage opIdx)
  else Right ({ staged := st.staged ++ [MkStagedTile opIdx pad] } st)

stepLegal hw _ st (DoubleBuffer stages) =
  if not hw.supportsCpAsync then Left ErrCpAsyncUnsupported
  else if stages < 2 || stages > 4 then Left (ErrBadPipelineStages stages)
  else if isNil st.staged then Left ErrDoubleBufferNeedsShared
  else Right ({ pipelineStages := stages } st)

stepLegal hw shape st (UseTensorCore m n k) =
  if not hw.supportsTensorCore then Left ErrTensorCoreUnsupported
  else if not shape.supportsMma then Left ErrKernelNotMmaCompatible
  else if m /= hw.mmaM || n /= hw.mmaN || k /= hw.mmaK
    then Left (ErrMmaShapeMismatch m n k hw.mmaM hw.mmaN hw.mmaK)
    else do
      checkMmaExtents m n k st.axes
      Right ({ mmaTile := Just (m, n, k) } st)

stepLegal _ shape st (FuseEpilogue epiIdx) =
  if epiIdx >= length shape.epilogues then Left (ErrEpilogueOutOfRange epiIdx (length shape.epilogues))
  else if elem epiIdx st.fusedEpilogues then Left (ErrDuplicateEpilogue epiIdx)
  else Right ({ fusedEpilogues := st.fusedEpilogues ++ [epiIdx] } st)

stepLegal _ shape st OnlineReduceFusion =
  if shape.reducePair == PairNone then Left ErrOnlineReduceInvalid
  else if st.onlineFused then Left ErrDuplicateOnlineFusion
  else Right ({ onlineFused := True } st)

stepAll : HwProfile -> KernelShape -> SchedState -> List SchedStep -> Either LegalErr SchedState
stepAll _  _     st []        = Right st
stepAll hw shape st (s :: ss) = do
  st1 <- stepLegal hw shape st s
  stepAll hw shape st1 ss

-- 5. Proof-Carrying `ValidSchedule` & Total Boundary Checker

||| Proof-carrying verified schedule minted exclusively by `checkSchedule`.
||| Every resource invariant lives at quantity `0` (erased at runtime, checked at compile time).
public export
record ValidSchedule (0 hw : HwProfile) (0 shape : KernelShape) where
  constructor MkValidSchedule
  steps           : List SchedStep
  state           : SchedState
  0 fitsShared    : LTE state.sharedBytes hw.maxSharedBytes
  0 fitsThreads   : LTE state.threadsPerGroup hw.maxThreadsPerGroup
  0 fitsRegs      : LTE state.regsPerThread hw.maxRegsPerThread
  0 positiveThrds : LTE 1 state.threadsPerGroup
  0 warpAligned   : (hw.warpWidth > 1) = True -> natMod state.threadsPerGroup hw.warpWidth = 0

||| Total proof-carrying schedule legality checker.
||| Validates every step and checks hardware shared memory, threadgroup size,
||| warp alignment, and register file budgets once at the boundary.
public export
checkSchedule : (hw : HwProfile) -> (shape : KernelShape) -> List SchedStep ->
                Either LegalErr (ValidSchedule hw shape)
checkSchedule hw shape steps = do
  st0 <- stepAll hw shape (initSchedState shape) steps
  let shBytes = computeSharedBytes st0.axes shape st0.staged st0.pipelineStages
      thGroup = computeThreadsPerGroup hw st0.axes st0.mmaTile
      regs    = computeRegsPerThread hw shape st0.axes st0.mmaTile
      stFinal = { sharedBytes := shBytes
                , threadsPerGroup := thGroup
                , regsPerThread := regs } st0
  case decideBool (stFinal.sharedBytes <= hw.maxSharedBytes) of
    IsFalse _ => Left (ErrSharedOverflow stFinal.sharedBytes hw.maxSharedBytes)
    IsTrue shOk =>
      case decideBool (stFinal.threadsPerGroup <= hw.maxThreadsPerGroup) of
        IsFalse _ => Left (ErrThreadsOverflow stFinal.threadsPerGroup hw.maxThreadsPerGroup)
        IsTrue thOk =>
          case decideBool (1 <= stFinal.threadsPerGroup) of
            IsFalse _ => Left (ErrThreadsOverflow 0 hw.maxThreadsPerGroup)
            IsTrue posOk =>
              case decideBool (stFinal.regsPerThread <= hw.maxRegsPerThread) of
                IsFalse _ => Left (ErrRegsOverflow stFinal.regsPerThread hw.maxRegsPerThread)
                IsTrue regOk =>
                  case decideBool (hw.warpWidth > 1) of
                    IsFalse noWarp =>
                      Right (MkValidSchedule steps stFinal
                        (lteBoolSound _ _ shOk)
                        (lteBoolSound _ _ thOk)
                        (lteBoolSound _ _ regOk)
                        (lteBoolSound _ _ posOk)
                        (\h => void (trueNotFalse (trans (sym h) noWarp))))
                    IsTrue _ =>
                      case decideBool (natMod stFinal.threadsPerGroup hw.warpWidth == 0) of
                        IsFalse _ => Left (ErrWarpMisaligned stFinal.threadsPerGroup hw.warpWidth)
                        IsTrue wOk =>
                          Right (MkValidSchedule steps stFinal
                            (lteBoolSound _ _ shOk)
                            (lteBoolSound _ _ thOk)
                            (lteBoolSound _ _ regOk)
                            (lteBoolSound _ _ posOk)
                            (\_ => natEqZeroSound _ wOk))
  where
    0 trueNotFalse : True = False -> Void
    trueNotFalse Refl impossible

-- 6. Erased Resource Safety Theorems (Direct Extraction from ValidSchedule)

public export
0 validScheduleFitsShared : {0 hw : HwProfile} -> {0 shape : KernelShape} ->
                            (vs : ValidSchedule hw shape) ->
                            LTE vs.state.sharedBytes hw.maxSharedBytes
validScheduleFitsShared vs = vs.fitsShared

public export
0 validScheduleFitsThreads : {0 hw : HwProfile} -> {0 shape : KernelShape} ->
                             (vs : ValidSchedule hw shape) ->
                             LTE vs.state.threadsPerGroup hw.maxThreadsPerGroup
validScheduleFitsThreads vs = vs.fitsThreads

public export
0 validScheduleFitsRegs : {0 hw : HwProfile} -> {0 shape : KernelShape} ->
                          (vs : ValidSchedule hw shape) ->
                          LTE vs.state.regsPerThread hw.maxRegsPerThread
validScheduleFitsRegs vs = vs.fitsRegs

-- 7. Universal Shared-Memory Bank-Conflict-Freedom Theorems (32-Bank Metal & PTX)

||| Shared-memory bank index (0..31) for row `r` when a power-of-2 row stride
||| `32 * k` is padded by `+1` element (`stride = 32 * k + 1`).
public export
paddedBank32 : (k : Nat) -> (r : Nat) -> Nat
paddedBank32 k r = Builtin.snd (divModTile 31 (r * (32 * k + 1)))

0 paddedBank32Id : (k, r : Nat) -> LTE (S r) 32 -> paddedBank32 k r = r
paddedBank32Id k r rLt32 =
  let addr : Nat
      addr = r * (32 * k + 1)
      decomp : (r * (32 * k + 1) = (r * k) * 32 + r)
      decomp = rewrite multDistributesOverPlusRight r (32 * k) 1 in
               rewrite multOneRightNeutral r in
               rewrite multCommutative 32 k in
               rewrite multAssociative r k 32 in Refl
      eq2 : (Builtin.fst (divModTile 31 addr) * 32 + Builtin.snd (divModTile 31 addr) = (r * k) * 32 + r)
      eq2 = trans (tileSplitRoundtrip 31 addr) decomp
  in Builtin.snd (tileSplitInjective 31
                    (Builtin.fst (divModTile 31 addr))
                    (Builtin.snd (divModTile 31 addr))
                    (r * k) r
                    (tileSplitModLt 31 addr) rLt32 eq2)

||| Universal 32-bank conflict-freedom theorem for padded shared-memory tiles:
||| for ANY multiple `32 * k` and ANY two rows `r1, r2 < 32`, hitting the same
||| shared-memory bank implies `r1 = r2` (provably zero 32-way bank conflicts!).
public export
0 padStrideBankFree : (k, r1, r2 : Nat) ->
                      LTE (S r1) 32 -> LTE (S r2) 32 ->
                      paddedBank32 k r1 = paddedBank32 k r2 -> r1 = r2
padStrideBankFree k r1 r2 lt1 lt2 eq =
  trans (sym (paddedBank32Id k r1 lt1)) (trans eq (paddedBank32Id k r2 lt2))

-- Universal 5-bit (32-bank) XOR Swizzle Bijectivity Theorem

||| Exact 5-bit shared-memory bank coordinate (0..31) for 32-bank XOR swizzling.
public export
record BankIdx32 where
  constructor MkBankIdx32
  b0, b1, b2, b3, b4 : Bool

public export
Eq BankIdx32 where
  a == b = a.b0 == b.b0 && a.b1 == b.b1 && a.b2 == b.b2 && a.b3 == b.b3 && a.b4 == b.b4

xorBool : Bool -> Bool -> Bool
xorBool False y = y
xorBool True  y = not y

0 xorBoolInv : (x, y : Bool) -> xorBool x (xorBool x y) = y
xorBoolInv False False = Refl
xorBoolInv False True  = Refl
xorBoolInv True  False = Refl
xorBoolInv True  True  = Refl

||| Bank-conflict-free 32-bank XOR swizzle: `swizzledCol = row XOR col`.
public export
xorBank : BankIdx32 -> BankIdx32 -> BankIdx32
xorBank r c = MkBankIdx32
  (xorBool r.b0 c.b0) (xorBool r.b1 c.b1) (xorBool r.b2 c.b2)
  (xorBool r.b3 c.b3) (xorBool r.b4 c.b4)

0 xorSwizzleInv : (row, col : BankIdx32) -> xorBank row (xorBank row col) = col
xorSwizzleInv (MkBankIdx32 r0 r1 r2 r3 r4) (MkBankIdx32 c0 c1 c2 c3 c4) =
  rewrite xorBoolInv r0 c0 in
  rewrite xorBoolInv r1 c1 in
  rewrite xorBoolInv r2 c2 in
  rewrite xorBoolInv r3 c3 in
  rewrite xorBoolInv r4 c4 in Refl

||| Universal 32-bank XOR swizzle bijectivity theorem: for ANY row, distinct
||| columns `c1, c2` map to strictly distinct shared-memory banks (0 bank conflicts!).
public export
0 xorSwizzleBankFree : (row, c1, c2 : BankIdx32) ->
                       xorBank row c1 = xorBank row c2 -> c1 = c2
xorSwizzleBankFree row c1 c2 eq =
  trans (sym (xorSwizzleInv row c1))
    (trans (cong (xorBank row) eq) (xorSwizzleInv row c2))

-- 8. Proof-Carrying Contraction Schedule Legality Checker
--    Boundary parsing: validates hardware SRAM, threadgroup, warp-alignment,
--    register budget, and floating-point precision soundness (`FpExactOrder` vs
--    `FpAllowFmaReassoc`) once at the boundary, returning erased (`0`) witnesses.

||| True iff `sched` respects `desc.fpMode`: under `FpExactOrder`, hardware MMA
||| and scale-group factoring are statically forbidden.
public export
contractionFpLegal : FpContractMode -> ContractionSchedule -> Bool
contractionFpLegal FpAllowFmaReassoc _ = True
contractionFpLegal FpExactOrder sched =
  not (isMmaTileKind sched.tileKind) && not sched.factorGroupScale

-- Ampere stages native halves. Metal stages half for two f16 inputs,
-- but a Metal tier without native bf16 expands those inputs to float.
public export
mmaInputBytes : ContractionDesc -> ContractionTileKind -> Nat
mmaInputBytes _ TileAmpereMma = 2
mmaInputBytes desc TileSimdgroupMma =
  if desc.lhs.repr == ReprDense TF16 False && desc.rhs.repr == desc.lhs.repr then 2 else 4
mmaInputBytes _ _ = 0

public export
contractionSharedBytes : ContractionDesc -> ContractionSchedule -> Nat
contractionSharedBytes desc sched =
  let elemB = mmaInputBytes desc sched.tileKind
      lhsB  = if sched.stageLhsSmem then sched.tileM * (sched.tileK + sched.smemPadElems) * elemB else 0
      rhsB  = if sched.stageRhsSmem then sched.tileK * (sched.tileN + sched.smemPadElems) * elemB else 0
  in (lhsB + rhsB) * max 1 sched.pipelineStages

-- MMA assigns whole warps to subtiles. Scalar kernels use a thread per output.
contractionGeometry : HwProfile -> ContractionSchedule -> Bool
contractionGeometry hw s =
  let staged = s.stageLhsSmem || s.stageRhsSmem
      divides : Nat -> Nat -> Bool
      divides d n = d > 0 && natMod n d == 0
      mma = hw.isGpu && s.threadsX * s.threadsY == s.sgM * s.sgN * hw.warpWidth
            && divides (s.sgM * hw.mmaM) s.tileM && divides (s.sgN * hw.mmaN) s.tileN
            && divides hw.mmaK s.tileK
  in case s.tileKind of
       TileCpuRegBlock => not hw.isGpu && not staged && s.threadsX == 1 && s.threadsY == 1
       TileScalarExact => hw.isGpu && not staged && s.threadsX == s.tileN && s.threadsY == s.tileM
       TileSimdgroupMma => hw.target.backend == BackendMetal && mma
       TileAmpereMma => hw.target.backend == BackendPTX && mma

public export
record ValidContractionSchedule (0 hw : HwProfile) (0 desc : ContractionDesc) where
  constructor MkValidContractionSchedule
  sched           : ContractionSchedule
  0 fitsShared    : LTE sched.sharedBytes hw.maxSharedBytes
  0 fitsThreads   : LTE (sched.threadsX * sched.threadsY) hw.maxThreadsPerGroup
  0 fitsRegs      : LTE sched.regsPerThread hw.maxRegsPerThread
  0 positiveThrds : LTE 1 (sched.threadsX * sched.threadsY)
  0 warpAligned   : (hw.warpWidth > 1) = True -> natMod (sched.threadsX * sched.threadsY) hw.warpWidth = 0
  0 fpModeSound   : contractionFpLegal desc.fpMode sched = True

public export
checkContractionSchedule : (hw : HwProfile) -> (desc : ContractionDesc) -> ContractionSchedule ->
                           Either LegalErr (ValidContractionSchedule hw desc)
checkContractionSchedule hw desc s0 =
  let shB    = contractionSharedBytes desc s0
      sched  = { sharedBytes := shB } s0
  in if sched.tileM == 0 || sched.tileN == 0 || sched.tileK == 0 then
       Left (ErrBadTileFactor 0)
     else if isMmaTileKind sched.tileKind && not hw.supportsTensorCore then
       Left ErrTensorCoreUnsupported
     else if not hw.isGpu && (sched.stageLhsSmem || sched.stageRhsSmem) then
       Left ErrSharedUnsupported
     else if sched.pipelineStages == 0 || sched.pipelineStages > 4 then
       Left (ErrBadPipelineStages sched.pipelineStages)
     else if sched.pipelineStages > 1 && not (sched.stageLhsSmem || sched.stageRhsSmem) then
       Left ErrDoubleBufferNeedsShared
     else if sched.pipelineStages > 1 && (not hw.supportsCpAsync || sched.tileKind /= TileAmpereMma) then
       Left ErrCpAsyncUnsupported
     else if desc.kElemsPerIter == 0 || natMod sched.tileK desc.kElemsPerIter /= 0
             || not (contractionGeometry hw sched) then
       Left (ErrContractionGeometry sched.tileKind sched.threadsX sched.threadsY)
     else case decideBool (contractionFpLegal desc.fpMode sched) of
       IsFalse _ => Left ErrFpContractRequired
       IsTrue fpOk =>
         case decideBool (sched.sharedBytes <= hw.maxSharedBytes) of
           IsFalse _ => Left (ErrSharedOverflow sched.sharedBytes hw.maxSharedBytes)
           IsTrue shOk =>
             case decideBool (sched.threadsX * sched.threadsY <= hw.maxThreadsPerGroup) of
               IsFalse _ => Left (ErrThreadsOverflow (sched.threadsX * sched.threadsY) hw.maxThreadsPerGroup)
               IsTrue thOk =>
                 case decideBool (1 <= sched.threadsX * sched.threadsY) of
                   IsFalse _ => Left (ErrThreadsOverflow 0 hw.maxThreadsPerGroup)
                   IsTrue posOk =>
                     case decideBool (sched.regsPerThread <= hw.maxRegsPerThread) of
                       IsFalse _ => Left (ErrRegsOverflow sched.regsPerThread hw.maxRegsPerThread)
                       IsTrue regOk =>
                         case decideBool (hw.warpWidth > 1) of
                           IsFalse noWarp =>
                             Right (MkValidContractionSchedule sched
                               (lteBoolSound _ _ shOk)
                               (lteBoolSound _ _ thOk)
                               (lteBoolSound _ _ regOk)
                               (lteBoolSound _ _ posOk)
                               (\h => void (trueNotFalse (trans (sym h) noWarp)))
                               fpOk)
                           IsTrue _ =>
                             case decideBool (natMod (sched.threadsX * sched.threadsY) hw.warpWidth == 0) of
                               IsFalse _ => Left (ErrWarpMisaligned (sched.threadsX * sched.threadsY) hw.warpWidth)
                               IsTrue wOk =>
                                 Right (MkValidContractionSchedule sched
                                   (lteBoolSound _ _ shOk)
                                   (lteBoolSound _ _ thOk)
                                   (lteBoolSound _ _ regOk)
                                   (lteBoolSound _ _ posOk)
                                   (\_ => natEqZeroSound _ wOk)
                                   fpOk)
  where
    0 trueNotFalse : True = False -> Void
    trueNotFalse Refl impossible
