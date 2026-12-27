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

export
record ArrayProgram (0 imports : RustRegistry) (0 hw : HwTarget) (0 src : SourceGraph hw imports) where
  constructor Scheduled
  body : VerifiedModule PhPostArrays imports
  0 path : Revision src Nothing PhPreDefunc PhPostArrays src.input.mod body.mod
  cfg : OptNotesConfig
  defunc : DefuncStats
  inline : InlineStats
  arrays : ArraysStats
  notes : List OptNote

export
arrayModule : ArrayProgram imports chip src -> UIRModule
arrayModule p = p.body.mod

inlineError : InlineFailure -> PipelineError
inlineError (DemandFailure e) = ErrDemand e
inlineError (PlanFailure e) = ErrVerifyStage "constructor-plan(PostDefunc)" e
inlineError (InlineFailureAtLink e) = ErrVerifyStage "inline(PostDefunc)" e

export
prepareArrays : OptNotesConfig -> (hw : HwTarget) -> (imports : RustRegistry) ->
                (src : SourceGraph hw imports) -> Either PipelineError (ArrayProgram imports hw src)
prepareArrays cfg hw imports src = do
  Revised (closed, ds) a <- mapLeft ErrDefunc (defunctionalizeModuleChecked imports src)
  linked <- mapLeft (ErrVerifyStage "defunc(PostDefunc)") (linkProgram closed)
  Revised done b <- mapLeft inlineError (runInlining src cfg imports (Begin StartInline cfg closed) linked)
  let (inlined ** valid) = done.inlinedModule
  Revised edits c <- mapLeft ErrDemand (optimizeTransitions src (Begin TransitionsAt () (MkVerifiedModule inlined valid)))
  accepted <- mapLeft (ErrVerifyStage "transitions(PostDefunc)")
    (checkRevision PhPostDefunc imports inlined valid edits)
  let checked = MkVerifiedModule (revisedModule inlined edits) accepted
      Revised columns d = runSoAUnbox src (Begin ColumnsAt () checked)
      Revised (arrays, counts) e = runArraysPassWithStats src columns
  ok <- mapLeft (ErrVerifyStage "arrays(PostArrays)") (checkLinked PhPostArrays imports arrays)
  Right (Scheduled (MkVerifiedModule arrays ok) (compose a (compose b (compose c (compose d e))))
                   cfg ds done.inlinedStats counts done.inlinedNotes)

-- The only crossing from logical revisions to physical ones. Retain the
-- exact promotion, selected transfers and the loans that supply the ABI.
record Physical (0 src : SourceGraph hw imports) (0 layouts : LayoutTable)
                (0 post : VerifiedModule PhPostFrames imports) (0 roles : FnFacts FrameRole) where
  constructor Placed
  0 logical : UIRModule
  0 cfg : OptNotesConfig
  0 prior : Revision src Nothing PhPreDefunc PhPostArrays src.input.mod logical
  0 computed : fst (computeLayoutsWithNotes cfg logical hw) = layouts
  0 cells : Promotion imports logical
  0 promoted : Revision src Nothing PhPostArrays PhPostArrays logical cells.promoted
  0 selected : Demands
  0 routed : Revision src Nothing PhPostArrays PhPostArrays (demandProgram (originalCalls (afterPromotion cells))) (demandProgram selected)
  0 returns : DirectReturns src (afterPromotion cells) selected
  0 counted : UIRModule
  0 credits : Counted layouts counted
  0 loans : FrameLoans layouts counted credits post.mod
  0 framed : Revision src (Just layouts) PhPostTRMC PhPostFrames counted post.mod
  0 settled : DirectReceipt returns post.linked loans
  0 convention : roles = frameRoles loans

export
record PipelineResult (0 imports : RustRegistry) (0 hw : HwTarget) (0 src : SourceGraph hw imports) where
  constructor Sealed
  layouts : LayoutTable
  postTail : VerifiedModule PhPostFrames imports
  roles : FnFacts FrameRole
  0 physical : Physical src layouts postTail roles
  stats : PipelineStats
  notes : List OptNote

-- Tracing may time each step. It cannot substitute an intermediate program,
-- a different layout table or another caller's direct-return obligations.
public export
Next : Type -> Type
Next a = () -> Either PipelineError a

recorded : (e -> PipelineError) -> (r : Either e a) -> Either PipelineError (Subset a (\x => r = Right x))
recorded err (Left e) = Left (err e)
recorded _ (Right x) = Right (Element x Refl)

export
finishProgram : {hw : HwTarget} -> {imports : RustRegistry} -> (src : SourceGraph hw imports) ->
                ArrayProgram imports hw src -> Either PipelineError (Next (Next (PipelineResult imports hw src)))
finishProgram {hw} {imports} src (Scheduled input path cfg ds counts as0 ns) = do
  let Revised done a = simplifyAfterArrays hw src cfg (Begin SimplifyAt (hw, cfg) input)
      Revised cached b = memoizePureCafs src done
      Revised writers c = lowerStringWriters src cached
  Revised closed d <- mapLeft ErrSuspension (closeSuspensions src writers)
  linked <- mapLeft (ErrVerifyStage "rewrite+writers+closures(PostArrays)") (checkLinked PhPostArrays imports closed)
  let 0 prior = compose path (compose a (compose b (compose c d)))
      stats = MkPipelineStats ds ({ cafsMemoized $= (+ cached.cafCount) } counts)
                              done.rewriteStats writers.writerStats as0
      notes = ns ++ done.splitNotes
  Right $ \() => do
    let tables = computeLayoutsWithNotes cfg closed hw
        layouts = fst tables
    Revised cells promoted <- mapLeft (ErrVerifyStage "promotion(PostArrays)")
                             (runStaticPromotion src (Begin PromoteAt imports closed) linked)
    Revised (selected ** returns) routed <- mapLeft ErrDirectResult (routeResults src (afterPromotion cells))
    ok <- mapLeft (ErrVerifyStage "direct-results(PostArrays)") (checkLinked PhPostArrays imports (demandProgram selected))
    let protect = isDirectTransfer returns
        Revised (owned, ms, borrowNotes) mem = allocateRowsWithNotes src cfg protect layouts
          (Begin MemoryAt (cfg, protect, layouts) selected) ok
    checked <- mapLeft (ErrVerifyStage "memory(PostMemory)") (checkLinked PhPostMemory imports owned)
    Element () unique <- recorded (\r => ErrRefusal (MkDiag (MkRefusal RefUniqueness r.what r.guidance) (MkLoc src.origin 0 0)))
                                  (checkUniquenessPromises owned checked)
    charged <- mapLeft (ErrPerceusStage "memory(PostMemory)") (verifyModulePerceus layouts owned checked)
    let atReuse = ErrVerifyStage "dropspec+expandreuse(PostMemory)"
    Revised edited reuse <- mapLeft atReuse (runDropSpecAndExpandReuse src layouts owned charged)
    verified <- mapLeft atReuse (checkRevision PhPostMemory imports owned checked edited)
    Element () balanced <- recorded (uncurry ErrSpecialized) (checkSpecializations layouts owned checked charged edited verified).fst
    let program = MkVerifiedModule (revisedModule owned edited) verified
        totals = stats cells.promotedCount ms
        log = notes ++ snd tables ++ borrowNotes
    Right $ \() => do
      let tails = runTailPassWithNotes src cfg layouts (Begin TailAt (cfg, layouts) program)
          Revised (counted, ts, tNotes) loops = lowerCountedLoops src layouts tails
      valid <- mapLeft (ErrVerifyStage "tail+counted(PostTRMC)") (checkLinked PhPostTRMC imports counted)
      Element credits countedExactly <- recorded (uncurry ErrSpecialized) (verifySpecializations layouts counted valid)
      let 0 memory : MemoryPath src layouts (demandProgram selected) counted credits =
            Accounted (MkVerifiedModule owned checked) mem unique charged edited reuse verified balanced loops valid countedExactly
      Revised (frames ** (fs, loans)) split <- mapLeft ErrFrames (runFrameCyclePlanningWithStats src counted layouts credits)
      final <- mapLeft (ErrVerifyStage "tail+frames(PostFrames)") (checkLinked PhPostFrames imports frames)
      paid <- mapLeft (ErrPerceusStage "frames(PostFrames)") (verifyFrameCredits layouts credits frames final loans)
      settled <- mapLeft ErrDirectResult (checkDirectReturns returns frames loans memory paid)
      let 0 placed : Physical src layouts (MkVerifiedModule frames final) (frameRoles loans) =
            Placed closed cfg prior Refl cells promoted selected routed returns counted credits loans split settled Refl
      Right (Sealed layouts (MkVerifiedModule frames final) (frameRoles loans) placed (totals ts fs) (log ++ tNotes))

export
emissionModule : PipelineResult imports chip admitted -> UIRModule
emissionModule res = res.postTail.mod

-- The memory path belongs to the settled transfer, including its chosen
-- demands. The promotion observation bridges the two logical revisions.
export 0 emissionRoots : {0 src : SourceGraph hw imports} -> (p : PipelineResult imports hw src) ->
                         (emissionModule p).roots = src.input.mod.roots
emissionRoots p =
  let path = p.physical in
  trans (revisionRoots (compose (directMemory path.settled) path.framed)) $
  trans (revisionRoots path.routed) $
  trans (cong (.roots) (promotedGraph path.cells)) (revisionRoots (compose path.prior path.promoted))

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
