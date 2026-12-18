-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Complete pure Idris 2 middle-end pipeline:
|||   PreDefunc -> Defunc -> Demand -> Inline -> Transitions -> Arrays+Rangeify
|||   -> Rewrite+Zone -> MemoizeCafs -> StrWriter -> Layout -> StaticPromote -> Tail transfers
|||   -> Borrow -> Perceus+FBIP -> Loops -> Frames
||| with phase-indexed witnesses through the final emission boundary.
module UOp.Pass.Pipeline

import Concurrent.Parallel
import Data.DPair
import Data.List
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.TargetProofs
import UOp.Types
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

mapLeft : (e -> e') -> Either e a -> Either e' a
mapLeft f (Left e)  = Left (f e)
mapLeft _ (Right x) = Right x

-- Pipeline error, stats & phase-witnessed result

public export
data PipelineError
  = ErrVerifyStage String VerifyError
  | ErrDefunc DefuncError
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

checkStage : String -> (ph : Phase) -> (imports : RustRegistry) ->
             UIRModule -> Either PipelineError (VerifiedModule ph imports)
checkStage stage ph imports m = mapLeft (ErrVerifyStage stage) (verifyModule ph imports m)

closeFunctions : (imports : RustRegistry) -> VerifiedModule PhPreDefunc imports ->
                 Either PipelineError (VerifiedModule PhPostDefunc imports, DefuncStats)
closeFunctions imports input = do
  -- Strip unused direct-call operands before turning captures into fields.
  (closed, stats) <- mapLeft ErrDefunc (defunctionalizeModuleChecked input)
  verified <- checkStage "defunc(PostDefunc)" PhPostDefunc imports closed
  Right (verified, stats)

-- Erase the link proof while keeping the exact specialization it checked.
-- No later pass can be called with the closed graph in place of the plan.
data PlannedProgram : (0 imports : RustRegistry) -> Type where
  Planned : HwTarget -> (p : ConstructorPlan) ->
            (0 ok : LinkedProof PhPostDefunc imports (plannedConstructors p)) ->
            PlannedProgram imports

search : HwTarget -> (imports : RustRegistry) -> VerifiedModule PhPostDefunc imports ->
         Either PipelineError (PlannedProgram imports)
search target imports closed = do
  demands <- mapLeft ErrDemand (discoverDemands closed.mod)
  let tenv = UOp.Pass.Rewrite.moduleTypeEnv (demandProgram demands)
  p <- mapLeft ErrDemand (planConstructorDemands tenv demands)
  ok <- mapLeft (ErrVerifyStage "constructor-plan(PostDefunc)")
          (checkLinked PhPostDefunc imports (plannedConstructors p))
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

refineInline : Nat -> HwTarget -> (imports : RustRegistry) ->
               StrMap () -> (m : UIRModule) -> LinkedProof PhPostDefunc imports m -> InlineStats ->
               Either PipelineError (out : UIRModule ** (LinkedProof PhPostDefunc imports out, InlineStats))
refineInline Z _ _ _ cur linked acc = Right (cur ** (linked, acc))
refineInline (S rem) target imports pinned cur linked acc = do
  demands <- mapLeft ErrDemand (discoverDemands cur)
  let tenv = UOp.Pass.Rewrite.moduleTypeEnv (demandProgram demands)
  p <- mapLeft ErrDemand (planConstructorDemands tenv demands)
  let ps = constructorStats p
  if ps.specsCreated == 0 && ps.dispatchesFused == 0
    then Right (cur ** (linked, acc))
    else do
      _ <- mapLeft (ErrVerifyStage "constructor-plan(PostDefunc)")
             (checkLinked PhPostDefunc imports (plannedConstructors p))
      let (inlined, stats, nextPinned) = inlineModuleRetained p pinned
      nextLinked <- mapLeft (ErrVerifyStage "inline(PostDefunc)") (checkLinked PhPostDefunc imports inlined)
      refineInline rem target imports nextPinned inlined nextLinked (combineInlineStats acc stats)

realize : (imports : RustRegistry) -> DefuncStats -> PlannedProgram imports -> Either PipelineError (ArrayProgram imports)
realize imports ds (Planned target p _) = do
  let (inlined0, stats0, pinned0) = inlineModuleRetained p smEmpty
  linked0 <- mapLeft (ErrVerifyStage "inline(PostDefunc)") (checkLinked PhPostDefunc imports inlined0)
  (inlined ** (linked, stats)) <- refineInline 4 target imports pinned0 inlined0 linked0 stats0
  edits <- mapLeft ErrDemand (optimizeTransitions inlined)
  accepted <- mapLeft (ErrVerifyStage "transitions(PostDefunc)")
    (checkRevision PhPostDefunc imports inlined linked edits)
  let checked = MkVerifiedModule (revisedModule inlined edits) accepted
  let (unboxed, _) = runSoAUnboxWithStats checked.mod
  let (arrays, counts) = runArraysPassWithStats target unboxed
  scheduled <- checkStage "arrays(PostArrays)" PhPostArrays imports arrays
  Right (Scheduled target scheduled ds stats counts)

scheduleInput : HwTarget -> (imports : RustRegistry) -> VerifiedModule PhPreDefunc imports ->
                Either PipelineError (ArrayProgram imports)
scheduleInput target imports input = do
  (closed, ds) <- closeFunctions imports input
  search target imports closed >>= realize imports ds

export
prepareArrays : HwTarget -> (imports : RustRegistry) -> UIRModule -> Either PipelineError (ArrayProgram imports)
prepareArrays target imports raw =
  checkStage "input(PreDefunc)" PhPreDefunc imports raw >>= scheduleInput target imports

rewriteFunctions : (imports : RustRegistry) -> ArrayProgram imports ->
                   Either PipelineError (VerifiedModule PhPostArrays imports, RewriteStats, Nat, StrWriterStats)
rewriteFunctions imports (Scheduled target input _ _ _) = do
  let (simplified, stats) = rewriteModuleWithStats target input.mod
  let (memoized, n) = memoizePureCafs simplified
  let (writers, sw) = lowerStringWritersWithStats memoized
  closed <- mapLeft ErrSuspension (closeSuspensions (hwBackend target /= BackendWasm64) writers)
  verified <- checkStage "rewrite+writers+closures(PostArrays)" PhPostArrays imports closed
  Right (verified, stats, n, sw)

-- Every ownership-changing rewrite must preserve credits, loans and the
-- destination protocol on the same graph as the linked proof.
checkOwnership : (layouts : LayoutTable) -> (m : UIRModule) -> LinkedProof PhPostTRMC imports m ->
                 Either PipelineError (Counted layouts m)
checkOwnership layouts m linked =
  mapLeft (uncurry ErrSpecialized)
          (verifySpecializations layouts m linked)

-- A switch path is usable only on the linked graph that established
-- its entries. Keep the same admission for the original convention
-- when routing a direct result would eliminate a promised reset.
verifyPromises : VerifiedModule PhPostMemory imports -> Either PipelineError ()
verifyPromises (MkVerifiedModule m linked) =
  mapLeft ErrRefusal (checkUniquenessPromises m linked)

-- Keep the equality to the run that produced the verified graph. Its
-- argument and its result need never be compared or retained at runtime.
allocate : (imports : RustRegistry) -> DirectReturns -> Maybe Demands -> Demands -> LayoutTable ->
           Either PipelineError (VerifiedModule PhPostMemory imports, MemoryStats)
allocate imports returns original selected layouts = do
  let rows = allocateRows (isDirectTransfer returns) selected layouts
  traverse_ (\source =>
    checkStage "original(PostMemory)" PhPostMemory imports (originalMemory source layouts rows)
      >>= verifyPromises) original
  let (owned, stats) = memoryOutput rows
  checked <- mapLeft (ErrVerifyStage "memory(PostMemory)") (checkLinked PhPostMemory imports owned)
  _ <- verifyPromises (MkVerifiedModule owned checked)
  complete owned checked stats
  where
    complete : (owned : UIRModule) -> LinkedProof PhPostMemory imports owned ->
               MemoryStats -> Either PipelineError (VerifiedModule PhPostMemory imports, MemoryStats)
    complete owned checked counts = do
      paid <- mapLeft (ErrPerceusStage "memory(PostMemory)") (verifyModulePerceus layouts owned checked)
      let stage = ErrVerifyStage "dropspec+expandreuse(PostMemory)"
      edited <- mapLeft stage (runDropSpecAndExpandReuse layouts owned paid)
      verified <- mapLeft stage (checkRevision PhPostMemory imports owned checked edited)
      let Element answer _ = checkSpecializations layouts owned checked paid edited verified
      _ <- mapLeft (uncurry ErrSpecialized) answer
      Right (MkVerifiedModule (revisedModule owned edited) verified, counts)

record MemoryPlan (0 imports : RustRegistry) where
  constructor MkMemoryPlan
  program : VerifiedModule PhPostMemory imports
  layouts : LayoutTable
  returns : DirectReturns
  counts : MemoryStats
  0 selected : Demands
  0 linked : LinkedProof PhPostArrays imports (demandProgram selected)
  maps : List (MapSite (demandProgram selected))
  0 original : Maybe Demands
  0 allocated : allocate imports returns original selected layouts = Right (program, counts)

bindMemory : (imports : RustRegistry) -> (selected : Demands) ->
             (0 linked : LinkedProof PhPostArrays imports (demandProgram selected)) ->
             Maybe Demands -> (lays : LayoutTable) -> (results : DirectReturns) -> Nat -> Either PipelineError (MemoryPlan imports, Nat)
bindMemory imports selected linked original lays results n with (allocate imports results original selected lays) proof ran
  _ | Left e = Left e
  _ | Right (program, stats) =
    Right (MkMemoryPlan program lays results stats selected linked (mapSites (demandProgram selected)) original ran, n)

lowerMemory : HwTarget -> (imports : RustRegistry) -> VerifiedModule PhPostArrays imports ->
              Either PipelineError (MemoryPlan imports, Nat)
lowerMemory target imports arrays = do
  let layouts = computeLayouts arrays.mod target
  let tenv = UOp.Pass.Rewrite.moduleTypeEnv arrays.mod
  let (promoted, n) = runStaticPromotion tenv arrays
  let original = observeCalls promoted
  routed <- mapLeft ErrDirectResult (routeResults tenv original)
  let (stage, selected, returns, preceding) = case routed of
        Nothing => ("promotion(PostArrays)", original, noDirectReturns, Nothing)
        Just (next, promises) =>
          let before = if any hasUniqueSumParam promoted.fns then Just original else Nothing
          in ("direct-results(PostArrays)", next, promises, before)
  ok <- mapLeft (ErrVerifyStage stage)
          (checkLinked PhPostArrays imports (demandProgram selected))
  bindMemory imports selected ok preceding layouts returns n

lowerFrames : HwTarget -> (imports : RustRegistry) -> MemoryPlan imports ->
              Either PipelineError (VerifiedModule PhPostFrames imports, TailStats, FrameStats)
lowerFrames target imports plan = do
  let (loops, ts) = runTailPassWithStats plan.program.mod plan.layouts
  let counted = lowerCountedLoops target loops
  ok <- mapLeft (ErrVerifyStage "tail+counted(PostTRMC)") (checkLinked PhPostTRMC imports counted)
  credits <- checkOwnership plan.layouts counted ok
  (frames ** (fs, loans)) <- mapLeft ErrFrames (runFrameCyclePlanningWithStats counted plan.layouts credits)
  linked <- mapLeft (ErrVerifyStage "tail+frames(PostFrames)") (checkLinked PhPostFrames imports frames)
  _ <- mapLeft (ErrPerceusStage "frames(PostFrames)") (verifyFrameCredits plan.layouts credits frames linked loans)
  _ <- mapLeft ErrDirectResult (checkDirectReturns plan.returns frames loans)
  Right (MkVerifiedModule frames linked, ts, fs)

-- The two passes may introduce joins and frame dispatchers. Only a site
-- selected on the exact input of this run can reach the emitter.
export
data Route : (0 m : UIRModule) -> (0 lays : LayoutTable) -> (input : UIRModule) -> Type where
  Lowered : {0 imports : RustRegistry} -> (0 plan : MemoryPlan imports) -> (0 target : HwTarget) ->
            (0 ts : TailStats) -> (0 fs : FrameStats) ->
            (0 linked : LinkedProof PhPostFrames imports m) ->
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

||| Rewritten, CAF-memoized, string-writer-lowered, and closure-converted program
||| awaiting layout, static promotion, Perceus RC, and FBIP reuse.
export
data RewrittenProgram : (0 imports : RustRegistry) -> Type where
  Rewritten : HwTarget -> (imports : RustRegistry) -> VerifiedModule PhPostArrays imports ->
              DefuncStats -> InlineStats -> RewriteStats ->
              StrWriterStats -> ArraysStats -> RewrittenProgram imports

export
scheduleSource : HwTarget -> (imports : RustRegistry) -> SourceGraph imports -> Either PipelineError (ArrayProgram imports)
scheduleSource target imports source = scheduleInput target imports source.input

export
rewriteArrays : (imports : RustRegistry) -> ArrayProgram imports -> Either PipelineError (RewrittenProgram imports)
rewriteArrays imports p = do
  (rewritten, rs, n, sw) <- rewriteFunctions imports p
  let is1 = { cafsMemoized $= (+ n) } p.counts
  Right (Rewritten p.hardware imports rewritten p.closed is1 rs sw p.arrays)

export
lowerPreparedMemory : RewrittenProgram imports -> Either PipelineError (PreparedProgram imports)
lowerPreparedMemory (Rewritten target imports rewritten ds is1 rs sw as0) = do
  (plan, promoted) <- lowerMemory target imports rewritten
  Right (Prepared target imports plan ds is1 rs sw as0 promoted)

export
prepareMiddleEnd : HwTarget -> (imports : RustRegistry) -> SourceGraph imports -> Either PipelineError (PreparedProgram imports)
prepareMiddleEnd target imports source =
  scheduleSource target imports source >>= rewriteArrays imports >>= lowerPreparedMemory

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
runMiddleEnd : HwTarget -> (imports : RustRegistry) -> SourceGraph imports -> Either PipelineError (PipelineResult imports)
runMiddleEnd target imports source = prepareMiddleEnd target imports source >>= finishMiddleEnd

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
