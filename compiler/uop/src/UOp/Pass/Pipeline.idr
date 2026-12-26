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
import UOp.Refusal
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Pass
import UOp.Pass.Suspension
import UOp.Pass.Counted
import UOp.Pass.Demand
import UOp.Pass.DirectResult
import UOp.Pass.FrameCredits
import UOp.Pass.InlineCaf
import UOp.Pass.Transition
import UOp.Pass.Layout
import public UOp.Pass.OptNotes
import public UOp.Pass.ProfileHints
import UOp.Pass.Defunc
import UOp.Pass.Inline
import UOp.Pass.Rewrite
import UOp.Pass.StrWriter
import UOp.Pass.SoAUnbox
import UOp.Pass.Rangeify
import UOp.Pass.StaticPromote
import UOp.Pass.Borrow
import UOp.Pass.Perceus
import UOp.Pass.DropSpec
import UOp.Pass.ExpandReuse
import UOp.Pass.Tail
import UOp.Pass.FrameCycles

%default total

mapLeft : (e -> e') -> Either e a -> Either e' a
mapLeft f (Left e)  = Left (f e)
mapLeft _ (Right x) = Right x

-- Pipeline error, stats & phase-witnessed result

public export
data PipelineError
  = ErrVerifyStage String VerifyError
  | ErrDefunc VerifyError
  | ErrSuspension VerifyError
  | ErrDemand VerifyError
  | ErrDirectResult DirectError
  | ErrFrames FrameError
  | ErrPerceusStage String OwnershipError
  | ErrSpecialized String OwnershipError
  | ErrRefusal UnsupportedDiag

public export
Show PipelineError where
  show (ErrVerifyStage stg e)  = "verify failed at " ++ stg ++ ": " ++ show e
  show (ErrSuspension err)     = "suspension conversion failed: " ++ show err
  show (ErrDefunc errs)        = "defunctionalization failed: " ++ show errs
  show (ErrDemand e)           = "cannot plan constructor demand: " ++ show e
  show (ErrDirectResult e)     = "cannot transfer constructed result: " ++ show e
  show (ErrFrames e)         = "cannot lower recursive frames: " ++ show e
  show (ErrPerceusStage stg e) = "Perceus ownership failed at " ++ stg ++ ": " ++ show e
  show (ErrSpecialized name e) = "specialized ownership failed at " ++ name ++ ": " ++ show e
  show (ErrRefusal d)          = formatDiag d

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

public export
record PipelineOptions where
  constructor MkPipelineOptions
  optNotes : OptNotesConfig
  profile  : ProfileHints

public export
defaultPipelineOptions : PipelineOptions
defaultPipelineOptions = MkPipelineOptions OptNotesOff emptyProfileHints

||| A device graph has no source admission or executable image contract.
public export
data ArrayOrigin : (0 imports : RustRegistry) -> Type where
  DeviceGraph : UIRModule -> ArrayOrigin imports
  FromSource : SourceGraph imports -> ArrayOrigin imports

0 inputGraph : ArrayOrigin imports -> UIRModule
inputGraph (DeviceGraph raw) = raw
inputGraph (FromSource src) = src.input.mod

||| The common handoff for closed array code. Keep the original affine
||| addresses visible until the consumer has selected its storage ABI.
export
record ArrayProgram (0 imports : RustRegistry) (0 hw : HwTarget) (0 origin : ArrayOrigin imports) where
  constructor Scheduled
  noteCfg : OptNotesConfig
  body : VerifiedModule PhPostArrays imports
  preRetained : Maybe (VerifiedModule PhPostArrays imports)
  closed : DefuncStats
  counts : InlineStats
  arrays : ArraysStats
  notes : List OptNote

export
arrayModule : ArrayProgram imports chip startGraph -> UIRModule
arrayModule p = p.body.mod

inlineError : InlineFailure -> PipelineError
inlineError (DemandFailure e) = ErrDemand e
inlineError (PlanFailure e) = ErrVerifyStage "constructor-plan(PostDefunc)" e
inlineError (InlineFailureAtLink e) = ErrVerifyStage "inline(PostDefunc)" e

realizePass : (0 side : Side) -> (imports : RustRegistry) -> (m : UIRModule ** LinkedProof PhPostDefunc imports m) ->
              Either PipelineError (VerifiedModule PhPostArrays imports, ArraysStats)
realizePass side imports (inlined ** linked) = do
  edits <- mapLeft ErrDemand (optimizeTransitions (Begin (TransitionsAt side) () (MkVerifiedModule inlined linked)))
  accepted <- mapLeft (ErrVerifyStage "transitions(PostDefunc)")
    (checkRevision PhPostDefunc imports inlined linked edits)
  let checked = MkVerifiedModule (revisedModule inlined edits) accepted
  let (arrays, counts) = runArraysPassWithStats (runSoAUnbox (Begin (ColumnsAt side) () checked))
  scheduled <- checkStage "arrays(PostArrays)" PhPostArrays imports arrays
  Right (scheduled, counts)

scheduleInput : PipelineOptions -> (target : HwTarget) -> (imports : RustRegistry) ->
                (0 origin : ArrayOrigin imports) -> (input : VerifiedModule PhPreDefunc imports) ->
                (0 same : input.mod = inputGraph origin) -> Either PipelineError (ArrayProgram imports target origin)
scheduleInput opts target imports origin input same = do
  (graph, ds) <- mapLeft ErrDefunc (defunctionalizeModuleChecked input)
  closed <- mapLeft (ErrVerifyStage "defunc(PostDefunc)") (openProgram PhPostDefunc imports graph)
  linked <- mapLeft (ErrVerifyStage "defunc(PostDefunc)") (linkProgram closed)
  done <- mapLeft inlineError (runInlining opts.optNotes opts.profile imports
                                (Begin StartInline (opts.optNotes, opts.profile) closed) linked)
  (scheduled, counts) <- realizePass SelectedPath imports done.inlinedModule
  original <- mapLeft inlineError (beforeRetained imports (Begin PinOriginal () done))
  pre <- traverse (map fst . realizePass PreRetainedPath imports) original
  Right (Scheduled opts.optNotes scheduled pre ds done.inlinedStats counts done.inlinedNotes)

LinkedBodies : RustRegistry -> Type
LinkedBodies imports = (m : UIRModule ** LinkedProof PhPostArrays imports m)

rewriteFunctions : (0 side : Side) -> OptNotesConfig -> HwTarget -> (imports : RustRegistry) -> VerifiedModule PhPostArrays imports ->
                   Either PipelineError (LinkedBodies imports, RewriteStats, Nat, StrWriterStats, List OptNote)
rewriteFunctions side noteCfg target imports input = do
  let done = simplifyAfterArrays target noteCfg (Begin (SimplifyAt side) (target, noteCfg) input)
  let memoized = memoizePureCafs done
  let writers = lowerStringWriters memoized
  closed <- mapLeft ErrSuspension (closeSuspensions {hw = target} writers)
  ok <- mapLeft (ErrVerifyStage "rewrite+writers+closures(PostArrays)") (checkLinked PhPostArrays imports closed)
  Right ((closed ** ok), done.rewriteStats, memoized.cafCount, writers.writerStats, done.splitNotes)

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
verifyPromises : (origin : String) -> VerifiedModule PhPostMemory imports -> Either PipelineError ()
verifyPromises origin (MkVerifiedModule m linked) =
  mapLeft (\r => ErrRefusal (MkDiag (MkRefusal RefUniqueness r.what r.guidance) (MkLoc origin 0 0))) (checkUniquenessPromises m linked)

-- Keep the equality to the run that produced the verified graph. Its
-- argument and its result need never be compared or retained at runtime.
allocate : OptNotesConfig -> (origin : String) -> (imports : RustRegistry) -> DirectReturns -> Maybe (PromotedCalls imports) ->
           (selected : Demands) -> (0 valid : LinkedProof PhPostArrays imports (demandProgram selected)) -> LayoutTable ->
           Either PipelineError (VerifiedModule PhPostMemory imports, MemoryStats, List OptNote)
allocate noteCfg origin imports returns original selected valid layouts = do
  let protect = isDirectTransfer returns
      rows = allocateRowsWithNotes noteCfg protect layouts (Begin (MemoryAt (Allocate SelectedPath)) (noteCfg, protect, layouts) selected) valid
  traverse_ (\source =>
    checkStage "original(PostMemory)" PhPostMemory imports (originalMemory layouts
      (Begin (MemoryAt OriginalConvention) (OptNotesOff, the (FnId -> Bool) (const False), layouts) (originalCalls source)) (callsValid source) rows)
      >>= verifyPromises origin) original
  let (owned, stats) = memoryOutput rows
      mNotes = memoryNotes rows
  checked <- mapLeft (ErrVerifyStage "memory(PostMemory)") (checkLinked PhPostMemory imports owned)
  _ <- verifyPromises origin (MkVerifiedModule owned checked)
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

record MemoryPlan (0 imports : RustRegistry) (0 target : HwTarget) where
  constructor MkMemoryPlan
  program : VerifiedModule PhPostMemory imports
  layouts : LayoutTable
  returns : DirectReturns
  counts : MemoryStats
  notes : List OptNote
  noteCfg : OptNotesConfig
  0 input : UIRModule
  0 computed : fst (computeLayoutsWithNotes noteCfg input target) = layouts
  0 origin : String
  0 selected : Demands
  0 linked : LinkedProof PhPostArrays imports (demandProgram selected)
  0 original : Maybe (PromotedCalls imports)
  0 allocated : allocate noteCfg origin imports returns original selected linked layouts = Right (program, counts, notes)

bindMemory : (noteCfg : OptNotesConfig) -> (origin : String) -> (imports : RustRegistry) -> (selected : Demands) ->
             (0 linked : LinkedProof PhPostArrays imports (demandProgram selected)) ->
             Maybe (PromotedCalls imports) -> (lays : LayoutTable) -> (results : DirectReturns) ->
             (0 target : HwTarget) -> (0 input : UIRModule) ->
             (0 computed : fst (computeLayoutsWithNotes noteCfg input target) = lays) -> Either PipelineError (MemoryPlan imports target)
bindMemory noteCfg origin imports selected linked original lays results target input computed with (allocate noteCfg origin imports results original selected linked lays) proof ran
  _ | Left e = Left e
  _ | Right (program, stats, mNotes) =
    Right (MkMemoryPlan program lays results stats mNotes noteCfg input computed origin selected linked original ran)

lowerMemory : OptNotesConfig -> (target : HwTarget) -> (origin : String) -> (imports : RustRegistry) -> LinkedBodies imports ->
              Either PipelineError (MemoryPlan imports target, Nat, List OptNote)
lowerMemory noteCfg target origin imports (arrays ** linked) = lower (computeLayoutsWithNotes noteCfg arrays target) Refl
  where
    lower : (tables : (LayoutTable, List OptNote)) -> (0 same : computeLayoutsWithNotes noteCfg arrays target = tables) ->
            Either PipelineError (MemoryPlan imports target, Nat, List OptNote)
    lower tables same = do
      cells <- mapLeft (ErrVerifyStage "promotion(PostArrays)")
                       (runStaticPromotion (Begin (PromoteAt SelectedPath) imports arrays) linked)
      let original = afterPromotion cells
      routed <- mapLeft ErrDirectResult (routeResults original)
      plan <- case routed of
        Nothing => bindMemory noteCfg origin imports (originalCalls original) (callsValid original)
                     Nothing (fst tables) noDirectReturns target arrays (cong fst same)
        Just (next, promises) => do
          let before = if any hasUniqueSumParam cells.promoted.fns then Just original else Nothing
          ok <- mapLeft (ErrVerifyStage "direct-results(PostArrays)") (checkLinked PhPostArrays imports (demandProgram next))
          bindMemory noteCfg origin imports next ok before (fst tables) promises target arrays (cong fst same)
      Right (plan, cells.promotedCount, snd tables ++ plan.notes)

lowerFrames : (imports : RustRegistry) -> MemoryPlan imports target ->
              Either PipelineError (VerifiedModule PhPostFrames imports, FnFacts FrameRole, TailStats, FrameStats, List OptNote)
lowerFrames imports plan = do
  let tails = runTailPassWithNotes plan.noteCfg plan.layouts (Begin TailAt (plan.noteCfg, plan.layouts) plan.program)
      (_, ts, tNotes) = tailOutput tails
      counted = lowerCountedLoops plan.layouts tails
  ok <- mapLeft (ErrVerifyStage "tail+counted(PostTRMC)") (checkLinked PhPostTRMC imports counted)
  credits <- checkOwnership plan.layouts counted ok
  (frames ** (fs, loans)) <- mapLeft ErrFrames (runFrameCyclePlanningWithStats counted plan.layouts credits)
  linked <- mapLeft (ErrVerifyStage "tail+frames(PostFrames)") (checkLinked PhPostFrames imports frames)
  _ <- mapLeft (ErrPerceusStage "frames(PostFrames)") (verifyFrameCredits plan.layouts credits frames linked loans)
  _ <- mapLeft ErrDirectResult (checkDirectReturns plan.returns frames loans)
  Right (MkVerifiedModule frames linked, frameRoles loans, ts, fs, tNotes)

||| Ownership, frame planning and emission agree on the exact same table.
||| Only this module can construct the pair after discharging its obligations.
export
record PipelineResult (0 imports : RustRegistry) (0 hw : HwTarget) (0 source : SourceGraph imports) where
  constructor MkPipelineResult
  layouts : LayoutTable
  postTail : VerifiedModule PhPostFrames imports
  roles    : FnFacts FrameRole
  stats    : PipelineStats
  notes    : List OptNote

||| The last portable program, before introducing native stack addresses.
||| Keep layouts and the target together until the frame planner consumes them.
export
data PreparedProgram : (0 imports : RustRegistry) -> (0 hw : HwTarget) -> (0 source : SourceGraph imports) -> Type where
  Prepared : (hw : HwTarget) -> (imports : RustRegistry) -> {0 source : SourceGraph imports} -> MemoryPlan imports hw ->
             DefuncStats -> InlineStats -> RewriteStats ->
             StrWriterStats -> ArraysStats -> Nat -> List OptNote -> PreparedProgram imports hw source

export
memoryProgram : PreparedProgram imports chip admitted -> VerifiedModule PhPostMemory imports
memoryProgram (Prepared _ _ plan _ _ _ _ _ _ _) = plan.program

||| Rewritten, CAF-memoized, string-writer-lowered, and closure-converted program
||| awaiting layout, static promotion, Perceus RC, and FBIP reuse.
export
data RewrittenProgram : (0 imports : RustRegistry) -> (0 hw : HwTarget) -> (0 source : SourceGraph imports) -> Type where
  Rewritten : (hw : HwTarget) -> (imports : RustRegistry) -> {0 source : SourceGraph imports} -> OptNotesConfig ->
              LinkedBodies imports ->
              Maybe (LinkedBodies imports) ->
              DefuncStats -> InlineStats -> RewriteStats ->
              StrWriterStats -> ArraysStats -> List OptNote -> RewrittenProgram imports hw source

-- Copying a retained body can fold away its Unique boundary before Perceus
-- runs; check the pre-copy graph at the same uniqueness boundary first.
verifyPreRetained : HwTarget -> (origin : String) -> (imports : RustRegistry) -> LinkedBodies imports -> Either PipelineError ()
verifyPreRetained target origin imports (arrays ** linked) = do
  let (layouts, _) = computeLayoutsWithNotes OptNotesOff arrays target
  cells <- mapLeft (ErrVerifyStage "pre-retained(PostArrays)")
                   (runStaticPromotion (Begin (PromoteAt PreRetainedPath) imports arrays) linked)
  let calls = afterPromotion cells
      protect = the (FnId -> Bool) (const False)
      (owned, _) = memoryOutput (allocateRowsWithNotes OptNotesOff protect layouts
        (Begin (MemoryAt (Allocate PreRetainedPath)) (OptNotesOff, protect, layouts) (originalCalls calls)) (callsValid calls))
  checkStage "pre-retained(PostMemory)" PhPostMemory imports owned >>= verifyPromises origin

-- Profiling may time these boundaries independently. It cannot change the
-- policy halfway through, resume on another target, or skip an obligation.
public export
data MiddleStep : Type -> Type where
  ScheduleDevice : (hw : HwTarget) -> (imports : RustRegistry) -> (m : UIRModule) ->
                   MiddleStep (ArrayProgram imports hw (DeviceGraph m))
  ScheduleSource : PipelineOptions -> (hw : HwTarget) -> (imports : RustRegistry) -> (src : SourceGraph imports) ->
                   MiddleStep (ArrayProgram imports hw (FromSource src))
  RewriteArrays : {hw : HwTarget} -> (imports : RustRegistry) -> {0 src : SourceGraph imports} ->
                  ArrayProgram imports hw (FromSource src) -> MiddleStep (RewrittenProgram imports hw src)
  PrepareMemory : (src : SourceGraph imports) -> RewrittenProgram imports chip src -> MiddleStep (PreparedProgram imports chip src)
  PlanFrames : PreparedProgram imports chip src -> MiddleStep (PipelineResult imports chip src)

export
execute : MiddleStep result -> Either PipelineError result
execute (ScheduleDevice hw imports raw) = do
  ok <- mapLeft (ErrVerifyStage "input(PreDefunc)") (checkLinked PhPreDefunc imports raw)
  scheduleInput defaultPipelineOptions hw imports (DeviceGraph raw) (MkVerifiedModule raw ok) Refl
execute (ScheduleSource opts hw imports source) = scheduleInput opts hw imports (FromSource source) source.input Refl
execute (RewriteArrays {hw} imports p) = do
  (rewritten, rs, n, sw, sNotes) <- rewriteFunctions SelectedPath p.noteCfg hw imports p.body
  pre <- traverse (\m => map (\(r, _, _, _, _) => r) (rewriteFunctions PreRetainedPath OptNotesOff hw imports m)) p.preRetained
  let is1 = { cafsMemoized $= (+ n) } p.counts
  Right (Rewritten hw imports p.noteCfg rewritten pre p.closed is1 rs sw p.arrays (p.notes ++ sNotes))
execute (PrepareMemory source (Rewritten target imports cfg rewritten pre ds is1 rs sw as0 preNotes)) = do
  traverse_ (verifyPreRetained target source.origin imports) pre
  (plan, promoted, mNotes) <- lowerMemory cfg target source.origin imports rewritten
  Right (Prepared target imports plan ds is1 rs sw as0 promoted (preNotes ++ mNotes))
execute (PlanFrames (Prepared target imports plan ds is1 rs sw as0 promoted preNotes)) = do
  (frames, roles, ts, fs, tNotes) <- lowerFrames imports plan
  let stats = MkPipelineStats ds is1 rs sw as0 promoted plan.counts ts fs
  Right (MkPipelineResult plan.layouts frames roles stats (preNotes ++ tNotes))

export
prepareArrays : (target : HwTarget) -> (imports : RustRegistry) -> (raw : UIRModule) ->
                Either PipelineError (ArrayProgram imports target (DeviceGraph raw))
prepareArrays target imports raw = execute (ScheduleDevice target imports raw)

prepareMiddleEndWith : PipelineOptions -> (target : HwTarget) -> (imports : RustRegistry) -> (source : SourceGraph imports) ->
                       Either PipelineError (PreparedProgram imports target source)
prepareMiddleEndWith opts target imports source = do
  a <- execute (ScheduleSource opts target imports source)
  r <- execute (RewriteArrays imports a)
  execute (PrepareMemory source r)

export
prepareMiddleEnd : (target : HwTarget) -> (imports : RustRegistry) -> (source : SourceGraph imports) ->
                   Either PipelineError (PreparedProgram imports target source)
prepareMiddleEnd = prepareMiddleEndWith defaultPipelineOptions

export
runMiddleEndWith : PipelineOptions -> (target : HwTarget) -> (imports : RustRegistry) -> (source : SourceGraph imports) ->
                   Either PipelineError (PipelineResult imports target source)
runMiddleEndWith opts target imports source = prepareMiddleEndWith opts target imports source >>= execute . PlanFrames

export
runMiddleEnd : (target : HwTarget) -> (imports : RustRegistry) -> (source : SourceGraph imports) ->
               Either PipelineError (PipelineResult imports target source)
runMiddleEnd = runMiddleEndWith defaultPipelineOptions

export
emissionModule : PipelineResult imports chip admitted -> UIRModule
emissionModule res = res.postTail.mod

export
emissionRoles : PipelineResult imports chip admitted -> FnFacts FrameRole
emissionRoles res = res.roles

export
emissionLayouts : PipelineResult imports chip admitted -> LayoutTable
emissionLayouts res = res.layouts

export
pipelineStats : PipelineResult imports chip admitted -> PipelineStats
pipelineStats res = res.stats

export
pipelineOptNotes : PipelineResult imports chip admitted -> List OptNote
pipelineOptNotes res = res.notes
