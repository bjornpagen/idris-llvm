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
import UOp.Pass.Suspension
import UOp.Pass.Counted
import UOp.Pass.Demand
import UOp.Pass.DirectResult
import UOp.Pass.FrameCredits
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
data VerifiedModule : (0 ph : Phase) -> (0 imports : RustRegistry) -> Type where
  MkVerifiedModule : (m : UIRModule) -> (0 ok : LinkedProof ph imports m.sums m.fns) ->
                     VerifiedModule ph imports

export
(.mod) : VerifiedModule ph imports -> UIRModule
(.mod) (MkVerifiedModule m _) = m

export
verifyModule : (ph : Phase) -> (imports : RustRegistry) -> UIRModule -> Either VerifyError (VerifiedModule ph imports)
verifyModule ph imports m = do
  ok <- checkLinked ph imports m.sums m.fns
  Right (MkVerifiedModule m ok)

checkFunctions : (SortedMap String FnSig -> FnGraph -> Either OwnershipError ()) ->
                 UIRModule -> Either OwnershipError ()
checkFunctions check m =
  let sigs = indexSignatures (moduleFnSigs m)
  in traverse_ (\fg => case check sigs fg of
                   Left err => Left (ErrOwnershipInFunction fg.fnName err)
                   Right () => Right ()) m.fns

public export
verifyModulePerceusStrict : Phase -> UIRModule -> Either OwnershipError ()
verifyModulePerceusStrict ph = checkFunctions (verifyIndexed isManagedTy ph)

||| Unboxed values carry no reference count. Their neighbours still do.
public export
verifyModulePerceus : Phase -> LayoutTable -> UIRModule -> Either OwnershipError ()
verifyModulePerceus ph layouts =
  checkFunctions (verifyIndexed (\t => isTrackedLayoutTy t layouts) ph)

-- Pipeline error, stats & phase-witnessed result

public export
data PipelineError
  = ErrVerifyStage String VerifyError
  | ErrDefunc (List (Nat, String))
  | ErrSuspension String
  | ErrDemand String
  | ErrDirectResult String
  | ErrFrames String
  | ErrPerceusStage String OwnershipError
  | ErrSpecialized String OwnershipError
  | ErrRefusal UniquenessRefusal

public export
Show PipelineError where
  show (ErrVerifyStage stg e)  = "verify failed at " ++ stg ++ ": " ++ show e
  show (ErrSuspension err)     = "suspension conversion failed: " ++ err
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

mapLeft : (e -> e') -> Either e a -> Either e' a
mapLeft f (Left e)  = Left (f e)
mapLeft _ (Right x) = Right x

checkStage : String -> (ph : Phase) -> (imports : RustRegistry) ->
             UIRModule -> Either PipelineError (VerifiedModule ph imports)
checkStage stage ph imports m = mapLeft (ErrVerifyStage stage) (verifyModule ph imports m)

closeFunctions : (imports : RustRegistry) -> VerifiedModule PhPreDefunc imports ->
                 Either PipelineError (VerifiedModule PhPostDefunc imports, DefuncStats)
closeFunctions imports input = do
  -- Strip unused direct-call operands before turning captures into fields.
  (closed, stats) <- mapLeft ErrDefunc (defunctionalizeModuleChecked (eliminateDeadParams input.mod))
  verified <- checkStage "defunc(PostDefunc)" PhPostDefunc imports closed
  Right (verified, stats)

-- Erase the link proof while keeping the exact specialization it checked.
-- No later pass can be called with the closed graph in place of the plan.
data PlannedProgram : (0 imports : RustRegistry) -> Type where
  Planned : HwTarget -> (p : ConstructorPlan) ->
            (0 ok : LinkedProof PhPostDefunc imports (plannedConstructors p).sums (plannedConstructors p).fns) ->
            PlannedProgram imports

search : HwTarget -> (imports : RustRegistry) -> VerifiedModule PhPostDefunc imports ->
         Either PipelineError (PlannedProgram imports)
search target imports closed = do
  demands <- mapLeft ErrDemand (discoverDemands closed.mod)
  let tenv = UOp.Pass.Rewrite.moduleTypeEnv (demandProgram demands)
  p <- mapLeft ErrDemand (planConstructorDemands tenv demands)
  ok <- mapLeft (ErrVerifyStage "constructor-plan(PostDefunc)")
          (checkLinked PhPostDefunc imports (plannedConstructors p).sums (plannedConstructors p).fns)
  Right (Planned target p ok)

||| The common handoff for closed array code. Keep the original affine
||| addresses visible until the consumer has selected its storage ABI.
export
record ArrayProgram (0 imports : RustRegistry) where
  constructor Scheduled
  hardware : HwTarget
  body : VerifiedModule PhPostArrays imports
  closed : DefuncStats
  counts : InlineStats
  arrays : ArraysStats

export
arrayModule : ArrayProgram imports -> UIRModule
arrayModule p = p.body.mod

export
arrayTarget : ArrayProgram imports -> HwTarget
arrayTarget p = p.hardware

realize : (imports : RustRegistry) -> DefuncStats -> PlannedProgram imports -> Either PipelineError (ArrayProgram imports)
realize imports ds (Planned target p _) = do
  let (inlined, stats) = inlineModuleWithStats p
  verified <- checkStage "inline(PostDefunc)" PhPostDefunc imports inlined
  projected <- mapLeft ErrDemand (optimizeTransitions (observeCalls verified.mod))
  checked <- checkStage "transitions(PostDefunc)" PhPostDefunc imports projected
  let (unboxed, _) = runSoAUnboxWithStats checked.mod
  let (arrays, counts) = runArraysPassWithStats target unboxed
  scheduled <- checkStage "arrays(PostArrays)" PhPostArrays imports arrays
  Right (Scheduled target scheduled ds stats counts)

export
prepareArrays : HwTarget -> (imports : RustRegistry) -> UIRModule -> Either PipelineError (ArrayProgram imports)
prepareArrays target imports raw = do
  input <- checkStage "input(PreDefunc)" PhPreDefunc imports raw
  (closed, ds) <- closeFunctions imports input
  search target imports closed >>= realize imports ds

rewriteFunctions : (imports : RustRegistry) -> ArrayProgram imports ->
                   Either PipelineError (VerifiedModule PhPostArrays imports, RewriteStats, Nat, StrWriterStats)
rewriteFunctions imports (Scheduled target input _ _ _) = do
  let (simplified, stats) = rewriteModuleWithStats target input.mod
  let (memoized, n) = memoizePureCafs (UOp.Pass.Rewrite.moduleTypeEnv simplified) simplified
  let (writers, sw) = lowerStringWritersWithStats memoized
  closed <- mapLeft ErrSuspension (closeSuspensions (target.triple /= targetWasm64.triple) writers)
  verified <- checkStage "rewrite+writers+closures(PostArrays)" PhPostArrays imports closed
  Right (verified, stats, n, sw)

-- Every ownership-changing rewrite must preserve credits, loans and the
-- destination protocol on the same graph as the linked proof.
checkOwnership : LayoutTable -> (p : VerifiedModule ph imports) -> Either PipelineError (Counted p.mod)
checkOwnership layouts (MkVerifiedModule m linked) =
  mapLeft (uncurry ErrSpecialized)
          (verifySpecializations prepareReads verifyTransfersAt layouts m linked)

-- A switch path is usable only on the linked graph that established
-- its entries. Keep the same admission for the original convention
-- when routing a direct result would eliminate a promised reset.
verifyPromises : VerifiedModule PhPostMemory imports -> Either PipelineError ()
verifyPromises (MkVerifiedModule m linked) =
  mapLeft ErrRefusal (checkUniquenessPromises m linked)

-- Keep the equality to the run that produced the verified graph. Its
-- argument and its result need never be compared or retained at runtime.
allocate : (imports : RustRegistry) -> Demands -> LayoutTable ->
           Either PipelineError (VerifiedModule PhPostMemory imports, MemoryStats)
allocate imports selected layouts = do
  let (owned, stats) = runMemoryPassWithStats selected layouts
  checked <- checkStage "memory(PostMemory)" PhPostMemory imports owned
  _ <- verifyPromises checked
  _ <- mapLeft (ErrPerceusStage "memory(PostMemory)") (verifyModulePerceus PhPostMemory layouts checked.mod)
  let (expanded, _) = runDropSpecAndExpandReuseWithStats layouts checked.mod
  verified <- checkStage "dropspec+expandreuse(PostMemory)" PhPostMemory imports expanded
  _ <- checkOwnership layouts verified
  Right (verified, stats)

record MemoryPlan (0 imports : RustRegistry) where
  constructor MkMemoryPlan
  program : VerifiedModule PhPostMemory imports
  layouts : LayoutTable
  returns : DirectReturns
  counts : MemoryStats
  0 selected : Demands
  0 linked : LinkedProof PhPostArrays imports (demandProgram selected).sums (demandProgram selected).fns
  maps : List (MapSite (demandProgram selected))
  0 allocated : allocate imports selected layouts = Right (program, counts)

bindMemory : (imports : RustRegistry) -> (selected : Demands) ->
             (0 linked : LinkedProof PhPostArrays imports (demandProgram selected).sums (demandProgram selected).fns) ->
             (lays : LayoutTable) -> DirectReturns -> Nat -> Either PipelineError (MemoryPlan imports, Nat)
bindMemory imports selected linked lays results n with (allocate imports selected lays) proof ran
  _ | Left e = Left e
  _ | Right (program, stats) =
    Right (MkMemoryPlan program lays results stats selected linked (mapSites (demandProgram selected)) ran, n)

lowerMemory : HwTarget -> (imports : RustRegistry) -> VerifiedModule PhPostArrays imports ->
              Either PipelineError (MemoryPlan imports, Nat)
lowerMemory target imports arrays = do
  let layouts = computeLayouts arrays.mod target
  let tenv = UOp.Pass.Rewrite.moduleTypeEnv arrays.mod
  let (promoted, n) = runStaticPromotion tenv arrays.mod
  let original = observeCalls promoted
  routed <- mapLeft ErrDirectResult (routeResults tenv original)
  (stage, selected, returns) <- case routed of
    Nothing => Right ("promotion(PostArrays)", original, noDirectReturns)
    Just (selected, promises) => do
      when (any (hasUniqueSumParam . (.params)) promoted.fns) $
        checkStage "original(PostMemory)" PhPostMemory imports (runMemoryPass original layouts)
          >>= verifyPromises
      Right ("direct-results(PostArrays)", selected, promises)
  ok <- mapLeft (ErrVerifyStage stage)
          (checkLinked PhPostArrays imports (demandProgram selected).sums (demandProgram selected).fns)
  bindMemory imports selected ok layouts returns n

lowerFrames : HwTarget -> (imports : RustRegistry) -> MemoryPlan imports ->
              Either PipelineError (VerifiedModule PhPostFrames imports, TailStats, FrameStats)
lowerFrames target imports plan = do
  let (loops, ts) = runTailPassWithStats plan.program.mod plan.layouts
  counted <- checkStage "tail+counted(PostTRMC)" PhPostTRMC imports (lowerCountedLoops target loops)
  credits <- checkOwnership plan.layouts counted
  (frames ** (fs, loans)) <- mapLeft ErrFrames (runFrameCyclePlanningWithStats counted.mod plan.layouts credits)
  linked <- mapLeft (ErrVerifyStage "tail+frames(PostFrames)") (checkLinked PhPostFrames imports frames.sums frames.fns)
  let verified = MkVerifiedModule frames linked
  _ <- mapLeft (ErrPerceusStage "frames(PostFrames)") (verifyFrameCredits plan.layouts credits frames linked loans)
  _ <- mapLeft ErrDirectResult (checkDirectReturns plan.returns verified.mod)
  Right (verified, ts, fs)

-- The two passes may introduce joins and frame dispatchers. Only a site
-- selected on the exact input of this run can reach the emitter.
export
data Route : (0 m : UIRModule) -> (0 lays : LayoutTable) -> (input : UIRModule) -> Type where
  Lowered : {0 imports : RustRegistry} -> (0 plan : MemoryPlan imports) -> (0 target : HwTarget) ->
            (0 ts : TailStats) -> (0 fs : FrameStats) ->
            (0 linked : LinkedProof PhPostFrames imports m.sums m.fns) ->
            (0 framed : lowerFrames target imports plan = Right (MkVerifiedModule m linked, ts, fs)) ->
            Route m plan.layouts (demandProgram plan.selected)

-- Only the pipeline can couple resolved workers with the memory and frame
-- transformations that produced their emission graph.
export
data Dispatch : (0 m : UIRModule) -> (0 lays : LayoutTable) -> Type where
  BoundWorkers : List (OrderedJob m lays (Route m lays)) -> Dispatch m lays

export
serial : Dispatch m lays
serial = BoundWorkers []

export
workers : Dispatch m lays -> List (OrderedJob m lays (Route m lays))
workers (BoundWorkers xs) = xs

||| Ownership, frame planning and emission agree on the exact same table.
||| Only this module can construct the pair after discharging its obligations.
export
record PipelineResult (0 imports : RustRegistry) where
  constructor MkPipelineResult
  layouts : LayoutTable
  postTail : VerifiedModule PhPostFrames imports
  stats    : PipelineStats
  dispatch : Dispatch postTail.mod layouts

||| The last portable program, before introducing native stack addresses.
||| Keep layouts and the target together until the frame planner consumes them.
export
data PreparedProgram : (0 imports : RustRegistry) -> Type where
  Prepared : HwTarget -> (imports : RustRegistry) -> MemoryPlan imports ->
             DefuncStats -> InlineStats -> RewriteStats ->
             StrWriterStats -> ArraysStats -> Nat -> PreparedProgram imports

export
memoryProgram : PreparedProgram imports -> VerifiedModule PhPostMemory imports
memoryProgram (Prepared _ _ plan _ _ _ _ _ _) = plan.program

export
prepareMiddleEnd : HwTarget -> (imports : RustRegistry) -> UIRModule -> Either PipelineError (PreparedProgram imports)
prepareMiddleEnd target imports raw = do
  p <- prepareArrays target imports raw
  (rewritten, rs, n, sw) <- rewriteFunctions imports p
  (plan, promoted) <- lowerMemory p.hardware imports rewritten
  let is1 = { cafsMemoized $= (+ n) } p.counts
  Right (Prepared p.hardware imports plan p.closed is1 rs sw p.arrays promoted)

export
finishMiddleEnd : PreparedProgram imports -> Either PipelineError (PipelineResult imports)
finishMiddleEnd (Prepared target imports plan ds is1 rs sw as0 promoted) with (lowerFrames target imports plan) proof ran
  _ | Left e = Left e
  _ | Right (frames@(MkVerifiedModule m linked), ts, fs) =
    let stats = MkPipelineStats ds is1 rs sw as0 promoted plan.counts ts fs
        jobs = resolveJobs {accepts = Route m plan.layouts}
                 (Lowered plan target ts fs linked ran) plan.maps plan.layouts m linked
    in Right (MkPipelineResult plan.layouts frames stats (BoundWorkers jobs))

export
runMiddleEnd : HwTarget -> (imports : RustRegistry) -> UIRModule -> Either PipelineError (PipelineResult imports)
runMiddleEnd target imports raw = prepareMiddleEnd target imports raw >>= finishMiddleEnd

export
emissionModule : PipelineResult imports -> UIRModule
emissionModule res = res.postTail.mod

export
emissionLayouts : PipelineResult imports -> LayoutTable
emissionLayouts res = res.layouts

export
orderedJobs : (p : PipelineResult imports) -> Dispatch (emissionModule p) (emissionLayouts p)
orderedJobs p = p.dispatch

export
pipelineStats : PipelineResult imports -> PipelineStats
pipelineStats res = res.stats
