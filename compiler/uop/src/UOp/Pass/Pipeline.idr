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
  body : VerifiedModule PhPostArrays imports
  preRetained : Maybe (VerifiedModule PhPostArrays imports)
  closed : DefuncStats
  counts : InlineStats
  arrays : ArraysStats
  notes : List OptNote

export
arrayModule : ArrayProgram imports chip startGraph -> UIRModule
arrayModule p = p.body.mod

||| Every worker round starts on admitted code and closes its own new calls.
export
planWorkers : OptNotesConfig -> (imports : RustRegistry) -> (p : Program PhPostDefunc imports) ->
              (0 ok : LinkedProof PhPostDefunc imports (programModule p)) ->
              Either PipelineError (Subset (ConstructorPlan imports, List OptNote)
                (\pair => LinkedProof PhPostDefunc imports (programModule (fst pair).program)))
planWorkers cfg imports closed _ = do
  (observed, demands) <- mapLeft ErrDemand (discoverDemands imports closed)
  (p, notes) <- mapLeft ErrDemand (planConstructorDemandsWithNotes cfg observed demands)
  ok <- mapLeft (ErrVerifyStage "constructor-plan(PostDefunc)") (linkProgram p.program)
  Right (Element (p, notes) ok)

refineInline : PipelineOptions -> (imports : RustRegistry) -> Bool -> Nat -> List FnId -> (p : ConstructorPlan imports) ->
               (0 ok : LinkedProof PhPostDefunc imports (programModule p.program)) -> InlineStats -> List OptNote -> Bool ->
               Either PipelineError (m : UIRModule ** (LinkedProof PhPostDefunc imports m, InlineStats, List OptNote, Bool))
refineInline opts imports allowRet rounds pinned p ok acc prior copied = do
  let (m, stats, next, notes, didCopy) = inlineModuleWithOpts opts.optNotes opts.profile allowRet p ok pinned
      totalStats = combineInlineStats acc stats
      copiedAny = copied || didCopy
  linked <- mapLeft (ErrVerifyStage "inline(PostDefunc)") (linkProgram m)
  case rounds of
    Z => Right (programModule m ** (linked, totalStats, prior ++ notes, copiedAny))
    S k => do
      Element (q, more) valid <- planWorkers opts.optNotes imports m linked
      if q.stats.specsCreated == 0 && q.stats.dispatchesFused == 0
        then Right (programModule m ** (linked, totalStats, prior ++ notes ++ more, copiedAny))
        else refineInline opts imports allowRet k next q valid totalStats (prior ++ notes ++ more) copiedAny

realizePass : PipelineOptions -> (imports : RustRegistry) -> Bool -> HwTarget -> (p : ConstructorPlan imports) ->
              (0 ok : LinkedProof PhPostDefunc imports (programModule p.program)) -> List OptNote ->
              Either PipelineError (VerifiedModule PhPostArrays imports, InlineStats, ArraysStats, List OptNote, Bool)
realizePass opts imports allowRet target p ok sNotes0 = do
  (inlined ** (linked, stats, notes, copied)) <- refineInline opts imports allowRet 4 [] p ok emptyInlineStats sNotes0 False
  edits <- mapLeft ErrDemand (optimizeTransitions inlined)
  accepted <- mapLeft (ErrVerifyStage "transitions(PostDefunc)")
    (checkRevision PhPostDefunc imports inlined linked edits)
  let checked = MkVerifiedModule (revisedModule inlined edits) accepted
  let (unboxed, _) = runSoAUnboxWithStats checked.mod
  let (arrays, counts) = runArraysPassWithStats target unboxed
  scheduled <- checkStage "arrays(PostArrays)" PhPostArrays imports arrays
  Right (scheduled, stats, counts, notes, copied)

scheduleInput : PipelineOptions -> (target : HwTarget) -> (imports : RustRegistry) ->
                (0 origin : ArrayOrigin imports) -> (input : VerifiedModule PhPreDefunc imports) ->
                (0 same : input.mod = inputGraph origin) -> Either PipelineError (ArrayProgram imports target origin)
scheduleInput opts target imports origin input same = do
  (graph, ds) <- mapLeft ErrDefunc (defunctionalizeModuleChecked input)
  closed <- mapLeft (ErrVerifyStage "defunc(PostDefunc)") (openProgram PhPostDefunc imports graph)
  linked <- mapLeft (ErrVerifyStage "defunc(PostDefunc)") (linkProgram closed)
  Element (p, sNotes) ok <- planWorkers opts.optNotes imports closed linked
  (scheduled, stats, counts, notes, copied) <- realizePass opts imports True target p ok sNotes
  pre <- if copied && any (hasUniqueSumParam . (.graph)) p.program.bodies
    then map (\(m, _, _, _, _) => Just m) (realizePass ({ optNotes := OptNotesOff } opts) imports False target p ok [])
    else Right Nothing
  Right (Scheduled scheduled pre ds stats counts notes)

export
prepareArrays : (target : HwTarget) -> (imports : RustRegistry) -> (raw : UIRModule) ->
                Either PipelineError (ArrayProgram imports target (DeviceGraph raw))
prepareArrays target imports raw = do
  ok <- mapLeft (ErrVerifyStage "input(PreDefunc)") (checkLinked PhPreDefunc imports raw)
  scheduleInput defaultPipelineOptions target imports (DeviceGraph raw) (MkVerifiedModule raw ok) Refl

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
verifyPromises : (origin : String) -> VerifiedModule PhPostMemory imports -> Either PipelineError ()
verifyPromises origin (MkVerifiedModule m linked) =
  mapLeft (\r => ErrRefusal (MkDiag (MkRefusal RefUniqueness r.what r.guidance) (MkLoc origin 0 0))) (checkUniquenessPromises m linked)

-- Keep the equality to the run that produced the verified graph. Its
-- argument and its result need never be compared or retained at runtime.
allocate : OptNotesConfig -> (origin : String) -> (imports : RustRegistry) -> DirectReturns -> Maybe Demands -> Demands -> LayoutTable ->
           Either PipelineError (VerifiedModule PhPostMemory imports, MemoryStats, List OptNote)
allocate noteCfg origin imports returns original selected layouts = do
  let rows = allocateRowsWithNotes noteCfg (isDirectTransfer returns) selected layouts
  traverse_ (\source =>
    checkStage "original(PostMemory)" PhPostMemory imports (originalMemory source layouts rows)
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

record MemoryPlan (0 imports : RustRegistry) where
  constructor MkMemoryPlan
  program : VerifiedModule PhPostMemory imports
  layouts : LayoutTable
  returns : DirectReturns
  counts : MemoryStats
  notes : List OptNote
  noteCfg : OptNotesConfig
  0 origin : String
  0 selected : Demands
  0 linked : LinkedProof PhPostArrays imports (demandProgram selected)
  0 original : Maybe Demands
  0 allocated : allocate noteCfg origin imports returns original selected layouts = Right (program, counts, notes)

bindMemory : OptNotesConfig -> (origin : String) -> (imports : RustRegistry) -> (selected : Demands) ->
             (0 linked : LinkedProof PhPostArrays imports (demandProgram selected)) ->
             Maybe Demands -> (lays : LayoutTable) -> (results : DirectReturns) -> Nat -> List OptNote ->
             Either PipelineError (MemoryPlan imports, Nat)
bindMemory noteCfg origin imports selected linked original lays results n preNotes with (allocate noteCfg origin imports results original selected lays) proof ran
  _ | Left e = Left e
  _ | Right (program, stats, mNotes) =
    Right (MkMemoryPlan program lays results stats mNotes noteCfg origin selected linked original ran, n)

lowerMemory : OptNotesConfig -> HwTarget -> (origin : String) -> (imports : RustRegistry) -> VerifiedModule PhPostArrays imports ->
              Either PipelineError (MemoryPlan imports, Nat, List OptNote)
lowerMemory noteCfg target origin imports arrays = do
  let (layouts, layNotes) = computeLayoutsWithNotes noteCfg arrays.mod target
  let tenv = UOp.Pass.Rewrite.moduleTypeEnv arrays.mod
  let (promoted, n) = runStaticPromotion tenv arrays
  let original = observeCalls promoted
  routed <- mapLeft ErrDirectResult (routeResults original)
  let (stage, selected, returns, preceding) = case routed of
        Nothing => ("promotion(PostArrays)", original, noDirectReturns, Nothing)
        Just (next, promises) =>
          let before = if any hasUniqueSumParam promoted.fns then Just original else Nothing
          in ("direct-results(PostArrays)", next, promises, before)
  ok <- mapLeft (ErrVerifyStage stage)
          (checkLinked PhPostArrays imports (demandProgram selected))
  (plan, promotedCnt) <- bindMemory noteCfg origin imports selected ok preceding layouts returns n layNotes
  Right (plan, promotedCnt, layNotes ++ plan.notes)

lowerFrames : HwTarget -> (imports : RustRegistry) -> MemoryPlan imports ->
              Either PipelineError (VerifiedModule PhPostFrames imports, FnFacts FrameRole, TailStats, FrameStats, List OptNote)
lowerFrames target imports plan = do
  let (loops, ts, tNotes) = runTailPassWithNotes plan.noteCfg plan.program.mod plan.layouts
  let counted = lowerCountedLoops target loops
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
  Prepared : (hw : HwTarget) -> (imports : RustRegistry) -> {0 source : SourceGraph imports} -> MemoryPlan imports ->
             DefuncStats -> InlineStats -> RewriteStats ->
             StrWriterStats -> ArraysStats -> Nat -> List OptNote -> PreparedProgram imports hw source

export
memoryProgram : PreparedProgram imports chip admitted -> VerifiedModule PhPostMemory imports
memoryProgram (Prepared _ _ plan _ _ _ _ _ _ _) = plan.program

||| Rewritten, CAF-memoized, string-writer-lowered, and closure-converted program
||| awaiting layout, static promotion, Perceus RC, and FBIP reuse.
export
data RewrittenProgram : (0 imports : RustRegistry) -> (0 hw : HwTarget) -> (0 source : SourceGraph imports) -> Type where
  Rewritten : (hw : HwTarget) -> (imports : RustRegistry) -> {0 source : SourceGraph imports} -> VerifiedModule PhPostArrays imports ->
              Maybe (VerifiedModule PhPostArrays imports) ->
              DefuncStats -> InlineStats -> RewriteStats ->
              StrWriterStats -> ArraysStats -> List OptNote -> RewrittenProgram imports hw source

export
scheduleSourceWith : PipelineOptions -> (target : HwTarget) -> (imports : RustRegistry) -> (source : SourceGraph imports) ->
                     Either PipelineError (ArrayProgram imports target (FromSource source))
scheduleSourceWith opts target imports source = scheduleInput opts target imports (FromSource source) source.input Refl

export
rewriteArraysWith : {hw : HwTarget} -> PipelineOptions -> (imports : RustRegistry) -> {0 src : SourceGraph imports} ->
                    ArrayProgram imports hw (FromSource src) -> Either PipelineError (RewrittenProgram imports hw src)
rewriteArraysWith {hw} opts imports p = do
  (rewritten, rs, n, sw, sNotes) <- rewriteFunctions opts.optNotes hw imports p.body
  pre <- traverse (\m => map (\(r, _, _, _, _) => r) (rewriteFunctions OptNotesOff hw imports m)) p.preRetained
  let is1 = { cafsMemoized $= (+ n) } p.counts
  Right (Rewritten hw imports rewritten pre p.closed is1 rs sw p.arrays (p.notes ++ sNotes))

-- Copying a retained body can fold away its Unique boundary before Perceus
-- runs; check the pre-copy graph at the same uniqueness boundary first.
verifyPreRetained : HwTarget -> (origin : String) -> (imports : RustRegistry) -> VerifiedModule PhPostArrays imports -> Either PipelineError ()
verifyPreRetained target origin imports arrays = do
  let (layouts, _) = computeLayoutsWithNotes OptNotesOff arrays.mod target
      (promoted, _) = runStaticPromotion (UOp.Pass.Rewrite.moduleTypeEnv arrays.mod) arrays
      (owned, _) = runMemoryPassWithStats (observeCalls promoted) layouts
  checkStage "pre-retained(PostMemory)" PhPostMemory imports owned >>= verifyPromises origin

export
lowerPreparedMemoryWith : PipelineOptions -> (source : SourceGraph imports) -> RewrittenProgram imports chip source -> Either PipelineError (PreparedProgram imports chip source)
lowerPreparedMemoryWith opts source (Rewritten target imports rewritten pre ds is1 rs sw as0 preNotes) = do
  traverse_ (verifyPreRetained target source.origin imports) pre
  (plan, promoted, mNotes) <- lowerMemory opts.optNotes target source.origin imports rewritten
  Right (Prepared target imports plan ds is1 rs sw as0 promoted (preNotes ++ mNotes))

export
prepareMiddleEndWith : PipelineOptions -> (target : HwTarget) -> (imports : RustRegistry) -> (source : SourceGraph imports) ->
                       Either PipelineError (PreparedProgram imports target source)
prepareMiddleEndWith opts target imports source =
  scheduleSourceWith opts target imports source >>= rewriteArraysWith opts imports >>= lowerPreparedMemoryWith opts source

export
prepareMiddleEnd : (target : HwTarget) -> (imports : RustRegistry) -> (source : SourceGraph imports) ->
                   Either PipelineError (PreparedProgram imports target source)
prepareMiddleEnd = prepareMiddleEndWith defaultPipelineOptions

export
finishMiddleEnd : PreparedProgram imports chip admitted -> Either PipelineError (PipelineResult imports chip admitted)
finishMiddleEnd (Prepared target imports plan ds is1 rs sw as0 promoted preNotes) = do
  (frames, roles, ts, fs, tNotes) <- lowerFrames target imports plan
  let stats = MkPipelineStats ds is1 rs sw as0 promoted plan.counts ts fs
  Right (MkPipelineResult plan.layouts frames roles stats (preNotes ++ tNotes))

export
runMiddleEndWith : PipelineOptions -> (target : HwTarget) -> (imports : RustRegistry) -> (source : SourceGraph imports) ->
                   Either PipelineError (PipelineResult imports target source)
runMiddleEndWith opts target imports source = prepareMiddleEndWith opts target imports source >>= finishMiddleEnd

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
