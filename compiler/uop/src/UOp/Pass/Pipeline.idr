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
import UOp.Pass.ScalarSplit
import public UOp.Pass.Layout
import public UOp.Pass.OptNotes
import public UOp.Pass.ProfileHints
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

public export
record PipelineOptions where
  constructor MkPipelineOptions
  optNotes : OptNotesConfig
  profile  : ProfileHints

public export
defaultPipelineOptions : PipelineOptions
defaultPipelineOptions = MkPipelineOptions OptNotesOff emptyProfileHints

-- Erase the link proof while keeping the exact specialization it checked.
-- No later pass can be called with the closed graph in place of the plan.
data PlannedProgram : (0 imports : RustRegistry) -> Type where
  Planned : HwTarget -> (p : ConstructorPlan) ->
            (0 ok : LinkedProof PhPostDefunc imports (plannedConstructors p)) ->
            List OptNote ->
            PlannedProgram imports

search : OptNotesConfig -> HwTarget -> (imports : RustRegistry) -> VerifiedModule PhPostDefunc imports ->
         Either PipelineError (PlannedProgram imports)
search noteCfg target imports closed = do
  demands <- mapLeft ErrDemand (discoverDemands closed.mod)
  let tenv = UOp.Pass.Rewrite.moduleTypeEnv (demandProgram demands)
  (p, notes) <- mapLeft ErrDemand (planConstructorDemandsWithNotes noteCfg tenv demands)
  ok <- mapLeft (ErrVerifyStage "constructor-plan(PostDefunc)")
          (checkLinked PhPostDefunc imports (plannedConstructors p))
  Right (Planned target p ok notes)

||| The common handoff for closed array code. Keep the original affine
||| addresses visible until the consumer has selected its storage ABI.
export
record ArrayProgram (0 imports : RustRegistry) where
  constructor Scheduled
  hardware : HwTarget
  body : VerifiedModule PhPostArrays imports
  preRetained : Maybe (VerifiedModule PhPostArrays imports)
  closed : DefuncStats
  counts : InlineStats
  arrays : ArraysStats
  notes : List OptNote

export
arrayModule : ArrayProgram imports -> UIRModule
arrayModule p = p.body.mod

export
arrayTarget : ArrayProgram imports -> HwTarget
arrayTarget p = p.hardware

refineInline : PipelineOptions -> Bool -> Nat -> StrMap () -> UIRModule -> InlineStats -> List OptNote -> Bool ->
               Either PipelineError (UIRModule, InlineStats, List OptNote, Bool)
refineInline _ _ Z _ cur acc notes copied = Right (cur, acc, notes, copied)
refineInline opts allowRet (S rem) pinned cur acc notes copied = do
  demands <- mapLeft ErrDemand (discoverDemands cur)
  let tenv = UOp.Pass.Rewrite.moduleTypeEnv (demandProgram demands)
  (p, sNotes) <- mapLeft ErrDemand (planConstructorDemandsWithNotes opts.optNotes tenv demands)
  let ps = constructorStats p
  if ps.specsCreated == 0 && ps.dispatchesFused == 0
    then Right (cur, acc, notes ++ sNotes, copied)
    else do
      let (inlined, stats, nextPinned, iNotes, didCopy) = inlineModuleWithOpts opts.optNotes opts.profile allowRet p pinned
      refineInline opts allowRet rem nextPinned inlined (combineInlineStats acc stats) (notes ++ sNotes ++ iNotes) (copied || didCopy)

realizePass : PipelineOptions -> (imports : RustRegistry) -> Bool -> HwTarget -> ConstructorPlan -> List OptNote ->
              Either PipelineError (VerifiedModule PhPostArrays imports, InlineStats, ArraysStats, List OptNote, Bool)
realizePass opts imports allowRet target p sNotes0 = do
  let (inlined0, stats0, pinned0, iNotes0, copied0) = inlineModuleWithOpts opts.optNotes opts.profile allowRet p smEmpty
  (inlined, stats, notes, copied) <- refineInline opts allowRet 4 pinned0 inlined0 stats0 (sNotes0 ++ iNotes0) copied0
  linked <- mapLeft (ErrVerifyStage "inline(PostDefunc)") (checkLinked PhPostDefunc imports inlined)
  edits <- mapLeft ErrDemand (optimizeTransitions inlined)
  accepted <- mapLeft (ErrVerifyStage "transitions(PostDefunc)")
    (checkRevision PhPostDefunc imports inlined linked edits)
  let checked = MkVerifiedModule (revisedModule inlined edits) accepted
  let (unboxed, _) = runSoAUnboxWithStats checked.mod
  let (arrays, counts) = runArraysPassWithStats target unboxed
  scheduled <- checkStage "arrays(PostArrays)" PhPostArrays imports arrays
  Right (scheduled, stats, counts, notes, copied)

realize : PipelineOptions -> (imports : RustRegistry) -> DefuncStats -> PlannedProgram imports -> Either PipelineError (ArrayProgram imports)
realize opts imports ds (Planned target p _ sNotes0) = do
  (scheduled, stats, counts, notes, copied) <- realizePass opts imports True target p sNotes0
  pre <- if copied && any hasUniqueSumParam (plannedConstructors p).fns
    then map (\(m, _, _, _, _) => Just m) (realizePass ({ optNotes := OptNotesOff } opts) imports False target p [])
    else Right Nothing
  Right (Scheduled target scheduled pre ds stats counts notes)

scheduleInput : PipelineOptions -> HwTarget -> (imports : RustRegistry) -> VerifiedModule PhPreDefunc imports ->
                Either PipelineError (ArrayProgram imports)
scheduleInput opts target imports input = do
  (closed, ds) <- closeFunctions imports input
  search opts.optNotes target imports closed >>= realize opts imports ds

export
prepareArrays : HwTarget -> (imports : RustRegistry) -> UIRModule -> Either PipelineError (ArrayProgram imports)
prepareArrays target imports raw =
  checkStage "input(PreDefunc)" PhPreDefunc imports raw >>= scheduleInput defaultPipelineOptions target imports

rewriteFunctions : OptNotesConfig -> HwTarget -> (imports : RustRegistry) -> VerifiedModule PhPostArrays imports ->
                   Either PipelineError (VerifiedModule PhPostArrays imports, RewriteStats, Nat, StrWriterStats, List OptNote)
rewriteFunctions noteCfg target imports input = do
  let (simplified0, stats0) = rewriteModuleWithStats target input.mod
  let (splitMod, splitSt, splitNotes) = runScalarSplitWithNotes noteCfg simplified0
  let (simplified, stats) =
        if splitSt.paramsSplit == 0 then (simplified0, stats0)
        else let (s2, st2) = rewriteModuleWithStats target splitMod
             in (s2, addRewriteStats stats0 st2)
  let (memoized, n) = memoizePureCafs simplified
  let (writers, sw) = lowerStringWritersWithStats memoized
  closed <- mapLeft ErrSuspension (closeSuspensions (hwBackend target /= BackendWasm64) writers)
  verified <- checkStage "rewrite+writers+closures(PostArrays)" PhPostArrays imports closed
  Right (verified, stats, n, sw, splitNotes)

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
allocate : OptNotesConfig -> (imports : RustRegistry) -> DirectReturns -> Maybe Demands -> Demands -> LayoutTable ->
           Either PipelineError (VerifiedModule PhPostMemory imports, MemoryStats, List OptNote)
allocate noteCfg imports returns original selected layouts = do
  let rows = allocateRowsWithNotes noteCfg (isDirectTransfer returns) selected layouts
  traverse_ (\source =>
    checkStage "original(PostMemory)" PhPostMemory imports (originalMemory source layouts rows)
      >>= verifyPromises) original
  let (owned, stats) = memoryOutput rows
      mNotes = memoryNotes rows
  checked <- mapLeft (ErrVerifyStage "memory(PostMemory)") (checkLinked PhPostMemory imports owned)
  _ <- verifyPromises (MkVerifiedModule owned checked)
  complete owned checked stats mNotes
  where
    complete : (owned : UIRModule) -> LinkedProof PhPostMemory imports owned ->
               MemoryStats -> List OptNote -> Either PipelineError (VerifiedModule PhPostMemory imports, MemoryStats, List OptNote)
    complete owned checked counts mNotes = do
      paid <- mapLeft (ErrPerceusStage "memory(PostMemory)") (verifyModulePerceus layouts owned checked)
      let stage = ErrVerifyStage "dropspec+expandreuse(PostMemory)"
      edited <- mapLeft stage (runDropSpecAndExpandReuse layouts owned paid)
      verified <- mapLeft stage (checkRevision PhPostMemory imports owned checked edited)
      let Element answer _ = checkSpecializations layouts owned checked paid edited verified
      _ <- mapLeft (uncurry ErrSpecialized) answer
      Right (MkVerifiedModule (revisedModule owned edited) verified, counts, mNotes)

record MemoryPlan (0 imports : RustRegistry) where
  constructor MkMemoryPlan
  program : VerifiedModule PhPostMemory imports
  layouts : LayoutTable
  returns : DirectReturns
  counts : MemoryStats
  notes : List OptNote
  noteCfg : OptNotesConfig
  0 selected : Demands
  0 linked : LinkedProof PhPostArrays imports (demandProgram selected)
  0 original : Maybe Demands
  0 allocated : allocate noteCfg imports returns original selected layouts = Right (program, counts, notes)

bindMemory : OptNotesConfig -> (imports : RustRegistry) -> (selected : Demands) ->
             (0 linked : LinkedProof PhPostArrays imports (demandProgram selected)) ->
             Maybe Demands -> (lays : LayoutTable) -> (results : DirectReturns) -> Nat -> List OptNote ->
             Either PipelineError (MemoryPlan imports, Nat)
bindMemory noteCfg imports selected linked original lays results n preNotes with (allocate noteCfg imports results original selected lays) proof ran
  _ | Left e = Left e
  _ | Right (program, stats, mNotes) =
    Right (MkMemoryPlan program lays results stats mNotes noteCfg selected linked original ran, n)

lowerMemory : OptNotesConfig -> HwTarget -> (imports : RustRegistry) -> VerifiedModule PhPostArrays imports ->
              Either PipelineError (MemoryPlan imports, Nat, List OptNote)
lowerMemory noteCfg target imports arrays = do
  let (layouts, layNotes) = computeLayoutsWithNotes noteCfg arrays.mod target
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
  (plan, promotedCnt) <- bindMemory noteCfg imports selected ok preceding layouts returns n layNotes
  Right (plan, promotedCnt, layNotes ++ plan.notes)

lowerFrames : HwTarget -> (imports : RustRegistry) -> MemoryPlan imports ->
              Either PipelineError (VerifiedModule PhPostFrames imports, TailStats, FrameStats, List OptNote)
lowerFrames target imports plan = do
  let (loops, ts, tNotes) = runTailPassWithNotes plan.noteCfg plan.program.mod plan.layouts
  let counted = lowerCountedLoops target loops
  ok <- mapLeft (ErrVerifyStage "tail+counted(PostTRMC)") (checkLinked PhPostTRMC imports counted)
  credits <- checkOwnership plan.layouts counted ok
  (frames ** (fs, loans)) <- mapLeft ErrFrames (runFrameCyclePlanningWithStats counted plan.layouts credits)
  linked <- mapLeft (ErrVerifyStage "tail+frames(PostFrames)") (checkLinked PhPostFrames imports frames)
  _ <- mapLeft (ErrPerceusStage "frames(PostFrames)") (verifyFrameCredits plan.layouts credits frames linked loans)
  _ <- mapLeft ErrDirectResult (checkDirectReturns plan.returns frames loans)
  Right (MkVerifiedModule frames linked, ts, fs, tNotes)

||| Ownership, frame planning and emission agree on the exact same table.
||| Only this module can construct the pair after discharging its obligations.
export
record PipelineResult (0 imports : RustRegistry) where
  constructor MkPipelineResult
  layouts : LayoutTable
  postTail : VerifiedModule PhPostFrames imports
  stats    : PipelineStats
  notes    : List OptNote

||| The last portable program, before introducing native stack addresses.
||| Keep layouts and the target together until the frame planner consumes them.
export
data PreparedProgram : (0 imports : RustRegistry) -> Type where
  Prepared : HwTarget -> (imports : RustRegistry) -> MemoryPlan imports ->
             DefuncStats -> InlineStats -> RewriteStats ->
             StrWriterStats -> ArraysStats -> Nat -> List OptNote -> PreparedProgram imports

export
memoryProgram : PreparedProgram imports -> VerifiedModule PhPostMemory imports
memoryProgram (Prepared _ _ plan _ _ _ _ _ _ _) = plan.program

||| Rewritten, CAF-memoized, string-writer-lowered, and closure-converted program
||| awaiting layout, static promotion, Perceus RC, and FBIP reuse.
export
data RewrittenProgram : (0 imports : RustRegistry) -> Type where
  Rewritten : HwTarget -> (imports : RustRegistry) -> VerifiedModule PhPostArrays imports ->
              Maybe (VerifiedModule PhPostArrays imports) ->
              DefuncStats -> InlineStats -> RewriteStats ->
              StrWriterStats -> ArraysStats -> List OptNote -> RewrittenProgram imports

export
scheduleSourceWith : PipelineOptions -> HwTarget -> (imports : RustRegistry) -> SourceGraph imports ->
                     Either PipelineError (ArrayProgram imports)
scheduleSourceWith opts target imports source = scheduleInput opts target imports source.input

export
scheduleSource : HwTarget -> (imports : RustRegistry) -> SourceGraph imports -> Either PipelineError (ArrayProgram imports)
scheduleSource = scheduleSourceWith defaultPipelineOptions

export
rewriteArraysWith : PipelineOptions -> (imports : RustRegistry) -> ArrayProgram imports ->
                    Either PipelineError (RewrittenProgram imports)
rewriteArraysWith opts imports p = do
  (rewritten, rs, n, sw, sNotes) <- rewriteFunctions opts.optNotes p.hardware imports p.body
  pre <- traverse (\m => map (\(r, _, _, _, _) => r) (rewriteFunctions OptNotesOff p.hardware imports m)) p.preRetained
  let is1 = { cafsMemoized $= (+ n) } p.counts
  Right (Rewritten p.hardware imports rewritten pre p.closed is1 rs sw p.arrays (p.notes ++ sNotes))

export
rewriteArrays : (imports : RustRegistry) -> ArrayProgram imports -> Either PipelineError (RewrittenProgram imports)
rewriteArrays = rewriteArraysWith defaultPipelineOptions

-- Copying a retained body can fold away its Unique boundary before Perceus
-- runs; check the pre-copy graph at the same uniqueness boundary first.
verifyPreRetained : HwTarget -> (imports : RustRegistry) -> VerifiedModule PhPostArrays imports -> Either PipelineError ()
verifyPreRetained target imports arrays = do
  let (layouts, _) = computeLayoutsWithNotes OptNotesOff arrays.mod target
      (promoted, _) = runStaticPromotion (UOp.Pass.Rewrite.moduleTypeEnv arrays.mod) arrays
      (owned, _) = runMemoryPassWithStats (observeCalls promoted) layouts
  checkStage "pre-retained(PostMemory)" PhPostMemory imports owned >>= verifyPromises

export
lowerPreparedMemoryWith : PipelineOptions -> RewrittenProgram imports -> Either PipelineError (PreparedProgram imports)
lowerPreparedMemoryWith opts (Rewritten target imports rewritten pre ds is1 rs sw as0 preNotes) = do
  traverse_ (verifyPreRetained target imports) pre
  (plan, promoted, mNotes) <- lowerMemory opts.optNotes target imports rewritten
  Right (Prepared target imports plan ds is1 rs sw as0 promoted (preNotes ++ mNotes))

export
lowerPreparedMemory : RewrittenProgram imports -> Either PipelineError (PreparedProgram imports)
lowerPreparedMemory = lowerPreparedMemoryWith defaultPipelineOptions

export
prepareMiddleEndWith : PipelineOptions -> HwTarget -> (imports : RustRegistry) -> SourceGraph imports ->
                       Either PipelineError (PreparedProgram imports)
prepareMiddleEndWith opts target imports source =
  scheduleSourceWith opts target imports source >>= rewriteArraysWith opts imports >>= lowerPreparedMemoryWith opts

export
prepareMiddleEnd : HwTarget -> (imports : RustRegistry) -> SourceGraph imports -> Either PipelineError (PreparedProgram imports)
prepareMiddleEnd = prepareMiddleEndWith defaultPipelineOptions

export
finishMiddleEnd : PreparedProgram imports -> Either PipelineError (PipelineResult imports)
finishMiddleEnd (Prepared target imports plan ds is1 rs sw as0 promoted preNotes) = do
  (frames, ts, fs, tNotes) <- lowerFrames target imports plan
  let stats = MkPipelineStats ds is1 rs sw as0 promoted plan.counts ts fs
  Right (MkPipelineResult plan.layouts frames stats (preNotes ++ tNotes))

export
runMiddleEndWith : PipelineOptions -> HwTarget -> (imports : RustRegistry) -> SourceGraph imports ->
                   Either PipelineError (PipelineResult imports)
runMiddleEndWith opts target imports source = prepareMiddleEndWith opts target imports source >>= finishMiddleEnd

export
runMiddleEnd : HwTarget -> (imports : RustRegistry) -> SourceGraph imports -> Either PipelineError (PipelineResult imports)
runMiddleEnd = runMiddleEndWith defaultPipelineOptions

export
emissionModule : PipelineResult imports -> UIRModule
emissionModule res = res.postTail.mod

export
emissionLayouts : PipelineResult imports -> LayoutTable
emissionLayouts res = res.layouts

export
pipelineStats : PipelineResult imports -> PipelineStats
pipelineStats res = res.stats

export
pipelineOptNotes : PipelineResult imports -> List OptNote
pipelineOptNotes res = res.notes
