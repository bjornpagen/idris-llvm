-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Complete pure Idris 2 middle-end pipeline:
|||   PreDefunc -> Defunc -> Demand -> Inline -> Transitions -> Arrays+Rangeify
|||   -> Rewrite+Zone -> MemoizeCafs -> StrWriter -> Layout -> StaticPromote -> Tail transfers
|||   -> Borrow -> Perceus+FBIP -> Loops -> Frames
||| with phase-indexed witnesses through the final emission boundary.
module UOp.Pass.Pipeline

import Data.List
import Data.SortedMap
import UOp.Arena
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.TargetProofs
import UOp.Types
import UOp.Wire
import UOp.Pass.Counted
import UOp.Pass.Demand
import UOp.Pass.DirectResult
import UOp.Pass.Transition
import public UOp.Pass.Layout
import public UOp.Pass.Defunc
import public UOp.Pass.Inline
import public UOp.Pass.Rewrite
import public UOp.Pass.DivConst
import public UOp.Pass.Aegraph
import public UOp.Pass.StrWriter
import public UOp.Pass.SoAUnbox
import public UOp.Pass.Rangeify
import public UOp.Pass.StaticPromote
import public UOp.Pass.Borrow
import public UOp.Pass.Perceus
import public UOp.Pass.DropSpec
import public UOp.Pass.ExpandReuse
import public UOp.Pass.Ordered
import public UOp.Pass.Tail
import public UOp.Pass.FrameCycles

%default total

||| The graph list, sum definitions and linked verifier index are fixed
||| together. Only the module survives at runtime.
export
data VerifiedModule : (0 ph : Phase) -> Type where
  MkVerifiedModule : (m : UIRModule) -> (0 ok : LinkedProof ph m.sums m.fns) -> VerifiedModule ph

export
(.mod) : VerifiedModule ph -> UIRModule
(.mod) (MkVerifiedModule m _) = m

export
verifyModule : (ph : Phase) -> (m : UIRModule) -> Either VerifyError (VerifiedModule ph)
verifyModule ph m = do
  ok <- checkLinked ph m.sums m.fns
  Right (MkVerifiedModule m ok)

verifyOwnership : (Ty -> Bool) -> Phase -> UIRModule -> Either OwnershipError ()
verifyOwnership managed ph m =
  let sigs = indexSignatures (moduleFnSigs m)
  in traverse_ (\fg => case verifyPerceusWith managed ph sigs fg of
                   Left err => Left (ErrOwnershipInFunction fg.fnName err)
                   Right () => Right ()) m.fns

public export
verifyModulePerceusStrict : Phase -> UIRModule -> Either OwnershipError ()
verifyModulePerceusStrict = verifyOwnership isManagedTy

||| Unboxed values carry no reference count. Their neighbours still do.
public export
verifyModulePerceus : Phase -> LayoutTable -> UIRModule -> Either OwnershipError ()
verifyModulePerceus ph layouts = verifyOwnership (\t => isTrackedLayoutTy t layouts) ph

-- Pipeline error, stats & phase-witnessed result

public export
data PipelineError
  = ErrVerifyStage String VerifyError
  | ErrDefunc (List (Nat, String))
  | ErrDemand String
  | ErrDirectResult String
  | ErrFrames String
  | ErrPerceusStage String OwnershipError
  | ErrSpecialized String SpecOwnershipError
  | ErrRefusal UniquenessRefusal

public export
Show PipelineError where
  show (ErrVerifyStage stg e)  = "verify failed at " ++ stg ++ ": " ++ show e
  show (ErrDefunc errs)        = "defunctionalization failed: " ++ show errs
  show (ErrDemand e)           = "cannot plan constructor demand: " ++ e
  show (ErrDirectResult e)     = "cannot transfer constructed result: " ++ e
  show (ErrFrames e)         = "cannot lower recursive frames: " ++ e
  show (ErrPerceusStage stg e) = "Perceus ownership failed at " ++ stg ++ ": " ++ show e
  show (ErrSpecialized name e) = "specialized ownership failed at " ++ name ++ ": " ++ show e
  show (ErrRefusal r)          = show r

public export
record PipelineStats where
  constructor MkPipelineStats
  defuncStats    : DefuncStats
  inlineStats    : InlineStats
  rwStats        : RewriteStats
  strWriterStats : StrWriterStats
  arrStats       : ArraysStats
  staticPromoted : Nat
  memStats       : MemoryStats
  tailStats      : TailStats
  frameStats     : FrameStats

public export
Eq PipelineStats where
  a == b = a.defuncStats == b.defuncStats && a.inlineStats == b.inlineStats
        && a.rwStats == b.rwStats && a.strWriterStats == b.strWriterStats
        && a.arrStats == b.arrStats && a.staticPromoted == b.staticPromoted
        && a.memStats == b.memStats && a.tailStats == b.tailStats
        && a.frameStats == b.frameStats

public export
Show PipelineStats where
  show s = "PipelineStats{"
        ++ show s.defuncStats ++ ", "
        ++ show s.inlineStats ++ ", "
        ++ show s.rwStats ++ ", "
        ++ show s.strWriterStats ++ ", "
        ++ show s.arrStats ++ ", "
        ++ "staticPromoted=" ++ show s.staticPromoted ++ ", "
        ++ show s.memStats ++ ", "
        ++ show s.tailStats ++ ", "
        ++ show s.frameStats ++ "}"

||| Ownership, frame planning and emission agree on the exact same table.
||| Only this module can construct the pair after discharging its obligations.
export
record PipelineResult where
  constructor MkPipelineResult
  layouts : LayoutTable
  postTail : VerifiedModule PhPostFrames
  stats    : PipelineStats
  dispatch : List OrderedJob

export
orderedJobs : PipelineResult -> List OrderedJob
orderedJobs p = p.dispatch

mapLeft : (e -> e') -> Either e a -> Either e' a
mapLeft f (Left e)  = Left (f e)
mapLeft _ (Right x) = Right x

simplifyFn : HwTarget -> TypeEnv -> FnGraph -> FnGraph
simplifyFn target tenv fg =
  let strict = \g => Builtin.fst (aegraphFn target tenv g)
      first = strict fg
  in maybe first strict (rewriteDivConstChanged first)

checkStage : String -> (ph : Phase) -> UIRModule -> Either PipelineError (VerifiedModule ph)
checkStage stage ph m = mapLeft (ErrVerifyStage stage) (verifyModule ph m)

closeFunctions : VerifiedModule PhPreDefunc ->
                 Either PipelineError (VerifiedModule PhPostDefunc, DefuncStats)
closeFunctions input = do
  -- Strip unused direct-call operands before turning captures into fields.
  (closed, stats) <- mapLeft ErrDefunc (defunctionalizeModuleChecked (eliminateDeadParams input.mod))
  verified <- checkStage "defunc(PostDefunc)" PhPostDefunc closed
  Right (verified, stats)

-- Erase the link proof while keeping the exact specialization it checked.
-- No later pass can be called with the closed graph in place of the plan.
data PlannedProgram : Type where
  Planned : HwTarget -> TypeEnv -> (p : ConstructorPlan) ->
            (0 ok : LinkedProof PhPostDefunc (plannedConstructors p).sums (plannedConstructors p).fns) ->
            List MapSite -> PlannedProgram

search : HwTarget -> VerifiedModule PhPostDefunc -> Either PipelineError PlannedProgram
search target closed = do
  demands <- mapLeft ErrDemand (discoverDemands closed.mod)
  let tenv = UOp.Pass.Rewrite.moduleTypeEnv (demandProgram demands)
  p <- mapLeft ErrDemand (planConstructorDemands tenv demands)
  ok <- mapLeft (ErrVerifyStage "constructor-plan(PostDefunc)")
          (checkLinked PhPostDefunc (plannedConstructors p).sums (plannedConstructors p).fns)
  Right (Planned target tenv p ok (mapSites closed.mod))

||| The common handoff for closed array code. Keep the original affine
||| addresses visible until the consumer has selected its storage ABI.
export
record ArrayProgram where
  constructor Scheduled
  hardware : HwTarget
  body : VerifiedModule PhPostArrays
  closed : DefuncStats
  counts : InlineStats
  arrays : ArraysStats
  maps : List MapSite

export
arrayModule : ArrayProgram -> UIRModule
arrayModule p = p.body.mod

export
arrayTarget : ArrayProgram -> HwTarget
arrayTarget p = p.hardware

realize : DefuncStats -> PlannedProgram -> Either PipelineError ArrayProgram
realize ds (Planned target tenv p _ maps) = do
  let (inlined, stats) = inlineModuleWithStats tenv p
  verified <- checkStage "inline(PostDefunc)" PhPostDefunc inlined
  projected <- mapLeft ErrDemand (optimizeTransitions (observeCalls verified.mod))
  checked <- checkStage "transitions(PostDefunc)" PhPostDefunc projected
  let (unboxed, _) = runSoAUnboxWithStats checked.mod
  let (arrays, counts) = runArraysPassWithStats target unboxed
  scheduled <- checkStage "arrays(PostArrays)" PhPostArrays arrays
  Right (Scheduled target scheduled ds stats counts maps)

export
prepareArrays : HwTarget -> UIRModule -> Either PipelineError ArrayProgram
prepareArrays target raw = do
  input <- checkStage "input(PreDefunc)" PhPreDefunc raw
  (closed, ds) <- closeFunctions input
  search target closed >>= realize ds

rewriteFunctions : ArrayProgram ->
                   Either PipelineError (VerifiedModule PhPostArrays, RewriteStats, Nat, StrWriterStats)
rewriteFunctions (Scheduled target input _ _ _ _) = do
  let (simplified, stats) = rewriteModuleThen (simplifyFn target) input.mod
  let (memoized, n) = memoizePureCafs (UOp.Pass.Rewrite.moduleTypeEnv simplified) simplified
  let (writers, sw) = lowerStringWritersWithStats memoized
  verified <- checkStage "rewrite+aegraph+caf+strwriter(PostArrays)" PhPostArrays writers
  Right (verified, stats, n, sw)

||| Layouts and the memory-lowered module travel together to frame planning.
record MemoryPlan where
  constructor MkMemoryPlan
  program : VerifiedModule PhPostMemory
  layouts : LayoutTable
  returns : DirectReturns

lowerMemory : HwTarget -> VerifiedModule PhPostArrays ->
              Either PipelineError (MemoryPlan, Nat, MemoryStats)
lowerMemory target arrays = do
  let layouts = computeLayouts arrays.mod target
  let tenv = UOp.Pass.Rewrite.moduleTypeEnv arrays.mod
  let (promoted, n) = runStaticPromotion tenv arrays.mod
  routed <- mapLeft ErrDirectResult (routeResults tenv (observeCalls promoted))
  (selected, returns) <- case routed of
    Nothing => Right (promoted, noDirectReturns)
    Just (m, promises) => do
      _ <- mapLeft ErrRefusal (checkOriginalPromises promoted layouts)
      direct <- checkStage "direct-results(PostArrays)" PhPostArrays m
      Right (direct.mod, promises)
  let (owned, stats) = runMemoryPassWithStats selected layouts
  _ <- mapLeft ErrRefusal (checkUniquenessPromises owned)
  checked <- checkStage "memory(PostMemory)" PhPostMemory owned
  _ <- mapLeft (ErrPerceusStage "memory(PostMemory)") (verifyModulePerceus PhPostMemory layouts checked.mod)
  let (expanded, _) = runDropSpecAndExpandReuseWithStats layouts checked.mod
  verified <- checkStage "dropspec+expandreuse(PostMemory)" PhPostMemory expanded
  _ <- mapLeft (uncurry ErrSpecialized) (verifySpecializations layouts verified.mod)
  Right (MkMemoryPlan verified layouts returns, n, stats)

lowerFrames : HwTarget -> MemoryPlan -> Either PipelineError (VerifiedModule PhPostFrames, TailStats, FrameStats)
lowerFrames target plan = do
  let (loops, ts) = runTailPassWithStats plan.program.mod plan.layouts
  (frames, fs) <- mapLeft ErrFrames (runFrameCyclePlanningWithStats (lowerCountedLoops target loops) plan.layouts)
  verified <- checkStage "tail+frames(PostFrames)" PhPostFrames frames
  _ <- mapLeft ErrDirectResult (checkDirectReturns plan.returns verified.mod)
  Right (verified, ts, fs)

||| The last portable program, before introducing native stack addresses.
||| Keep layouts and the target together until the frame planner consumes them.
export
data PreparedProgram : Type where
  Prepared : HwTarget -> MemoryPlan -> DefuncStats -> InlineStats -> RewriteStats ->
             StrWriterStats -> ArraysStats -> Nat -> MemoryStats -> List MapSite -> PreparedProgram

export
memoryProgram : PreparedProgram -> VerifiedModule PhPostMemory
memoryProgram (Prepared _ plan _ _ _ _ _ _ _ _) = plan.program

export
prepareMiddleEnd : HwTarget -> UIRModule -> Either PipelineError PreparedProgram
prepareMiddleEnd target raw = do
  p <- prepareArrays target raw
  (rewritten, rs, n, sw) <- rewriteFunctions p
  (plan, promoted, ms) <- lowerMemory p.hardware rewritten
  let is1 = { cafsMemoized $= (+ n) } p.counts
  Right (Prepared p.hardware plan p.closed is1 rs sw p.arrays promoted ms p.maps)

export
finishMiddleEnd : PreparedProgram -> Either PipelineError PipelineResult
finishMiddleEnd (Prepared target plan ds is1 rs sw as0 promoted ms maps) = do
  (frames@(MkVerifiedModule m linked), ts, fs) <- lowerFrames target plan
  Right (MkPipelineResult plan.layouts frames (MkPipelineStats ds is1 rs sw as0 promoted ms ts fs)
          (resolveJobs maps plan.layouts m linked))

export
runMiddleEnd : HwTarget -> UIRModule -> Either PipelineError PipelineResult
runMiddleEnd target raw = prepareMiddleEnd target raw >>= finishMiddleEnd

export
emissionModule : PipelineResult -> UIRModule
emissionModule res = res.postTail.mod

export
emissionLayouts : PipelineResult -> LayoutTable
emissionLayouts res = res.layouts

export
pipelineStats : PipelineResult -> PipelineStats
pipelineStats res = res.stats
