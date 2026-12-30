-- SPDX-License-Identifier: BSD-3-Clause AND MIT
-- Adapted from AndrasKovacs/smalltt (src/MetaCxt.hs, src/CoreTypes.hs) and Idris 2 Core.Context.
-- Copyright (c) 2020, 2021, 2026 Edwin Brady, András Kovács, Bjorn Pagen
||| Dense flat `WorldArray` metavariable store indexed by unboxed `Int` (`MetaId`),
||| strictly disjoint from `Context.content` global definition slots.
|||
||| Parameterized over `nf : Type` (`ClosedNF` at `Defs`) and `HasIO` / `PrimIO`
||| so `Core.Meta.Store` sits at the bottom of the checker dependency DAG with
||| zero module cycles and runs directly inside both `Core` and W3.4b's `NbE`.
module Core.Meta.Store

import Array.World
import Core.Name
import Core.TT
import Data.IORef
import Data.List
import Data.Maybe
import Libraries.Data.NameMap

%default total

||| Dense session-monotonic metavariable identifier (`0 .. nextMeta - 1`),
||| strictly disjoint from `Context` global `Resolved` definition slots.
public export
MetaId : Type
MetaId = Int

||| Closed classification of metavariable entries, replacing `Def.{Hole,
||| BySearch, Guess, ImpBind, Delayed}` and `HoleOrigin`.
public export
data MetaKind : Type where
  ||| Standard unification/inference hole (`Hole _ Inference`).
  MetaInfer    : MetaKind
  ||| Implicit binder hole (`Hole _ ImplicitBinder`; checked by `AutoSearch.concrete`).
  MetaImplicit : MetaKind
  ||| User-written goal (`?foo`, `Hole _ WrittenGoal`; non-assignable by unification).
  MetaGoal     : MetaKind
  ||| Implicitly bound pattern/type variable (`TTImp.Elab.ImplicitBind` / `ProcessDef`).
  MetaImpBind  : MetaKind
  ||| Auto-search obligation (`BySearch rig defining`).
  MetaSearch   : (searchRig : RigCount) -> (defining : Name) -> MetaKind
  ||| Guarded constant awaiting postponed constraints (`Guess tm envb constrs`),
  ||| retaining pre-extracted `directDeps` for W3.2b `FrontierGraph`.
  MetaGuess    : (guessTm : ClosedTerm) -> (constraints : List Int) ->
                 (directDeps : List MetaId) -> MetaKind
  ||| Placeholder for a `DelayedElab` (`Def.Delayed`).
  MetaDelayed  : MetaKind

||| Abstracted closed type of an unsolved metavariable.
||| `MetaTyGlued` allows `TTImp.Elab.App.mkImplicitMeta` (W3.4c) to defer quoting
||| an `NF`/`VGlue` telescope that is almost always solved before its `ClosedTerm`
||| type is ever read.
public export
data MetaType : (nf : Type) -> Type where
  MetaTyTerm  : ClosedTerm -> MetaType nf
  MetaTyGlued : (quoteLazy : () -> ClosedTerm) -> (gluedNF : nf) -> MetaType nf

||| Force a `MetaType nf` to its `ClosedTerm` representation.
public export
metaTypeToTerm : MetaType nf -> ClosedTerm
metaTypeToTerm (MetaTyTerm ty)     = ty
metaTypeToTerm (MetaTyGlued q _)   = q ()

||| Cached normal-form view of a `MetaType nf`, if available without evaluation.
public export
metaTypeCachedNF : MetaType nf -> Maybe nf
metaTypeCachedNF (MetaTyTerm _)     = Nothing
metaTypeCachedNF (MetaTyGlued _ v)  = Just v

||| Lifecycle state of a metavariable slot: either `Unsolved` with its abstracted
||| type, or `Solved` with its closed term, optional memoized `ClosedNF` (W3.4a/b),
||| and one-time direct metavariable dependencies (W3.2b `FrontierGraph`).
public export
data MetaState : (nf : Type) -> Type where
  Unsolved : (mty : MetaType nf) -> MetaState nf
  Solved   : (mty : MetaType nf) -> (rhs : ClosedTerm) ->
             (cachedNF : Maybe nf) -> (directDeps : List MetaId) -> MetaState nf

||| Single flat record stored per `MetaId` in `WorldArray (MetaEntry nf)`.
||| Retains `mty` even after solving so `FromRevision`, `drainPendingQtt` (W3.2a),
||| and `closeDots` read the meta's closed type in 1 array dereference.
public export
record MetaEntry (nf : Type) where
  constructor MkMetaEntry
  loc         : FC
  name        : Name
  rig         : RigCount
  ambient     : Nat
  noCycles    : Bool
  invertible  : Bool
  transparent : Bool
  kind        : MetaKind
  state       : MetaState nf

||| Read the metavariable's closed type state (present in both `Unsolved` and `Solved`).
public export
metaEntryType : MetaEntry nf -> MetaType nf
metaEntryType e = case e.state of
  Unsolved mty       => mty
  Solved mty _ _ _   => mty

||| Read the metavariable's closed type as a `ClosedTerm`.
public export
metaEntryTypeTerm : MetaEntry nf -> ClosedTerm
metaEntryTypeTerm = metaTypeToTerm . metaEntryType

||| True iff `e` is still unsolved (`Unsolved _`).
public export
isUnsolvedMeta : MetaEntry nf -> Bool
isUnsolvedMeta e = case e.state of
  Unsolved _ => True
  Solved {}  => False

||| Solved right-hand side term, if `e` has been solved.
public export
metaSolutionTerm : MetaEntry nf -> Maybe ClosedTerm
metaSolutionTerm e = case e.state of
  Unsolved _         => Nothing
  Solved _ rhs _ _   => Just rhs

||| Cached `ClosedNF` of a solved metavariable, if already forced.
public export
metaSolutionNF : MetaEntry nf -> Maybe nf
metaSolutionNF e = case e.state of
  Unsolved _        => Nothing
  Solved _ _ mnf _  => mnf

||| Direct `MetaId` dependencies of a `Solved` or `MetaGuess` entry (O(1) read
||| for W3.2b `FrontierGraph`, eliminating repeated `termMetas` AST walks).
public export
directDepsOf : MetaEntry nf -> List MetaId
directDepsOf e = case e.state of
  Solved _ _ _ deps => deps
  Unsolved _        => case e.kind of
    MetaGuess _ _ deps => deps
    _                  => []

||| True iff `e` is an open elaboration hole (`TTImp.Elab.Check.elaborationHole`).
public export
isElaborationHoleEntry : MetaEntry nf -> Bool
isElaborationHoleEntry e = isUnsolvedMeta e && case e.kind of
  MetaInfer    => True
  MetaImplicit => True
  _            => False

||| True iff `e` is an unsolved `ImplicitBinder` hole (`Core.AutoSearch.concrete`).
public export
isImplicitBinderHole : MetaEntry nf -> Bool
isImplicitBinderHole e = isUnsolvedMeta e && case e.kind of
  MetaImplicit => True
  _            => False

||| True iff `e` is a user-written `?goal` still open (`Idris.Snapshot.reportGoals`).
public export
isOpenWrittenGoal : MetaEntry nf -> Bool
isOpenWrittenGoal e = isUnsolvedMeta e && case e.kind of
  MetaGoal => True
  _        => False

||| Dense growable metavariable table owned by `Defs`.
||| - `entries`: flat `WorldArray (MetaEntry nf)` (`0 .. nextMeta - 1`).
||| - `nextMeta`: monotonic allocator counter (never decremented on rollback so
|||   speculative IDs never alias).
||| - `metaEpoch`: monotonic semantic mutation counter bumped on every solve,
|||   revision, guess update, or rollback so W3.4a `VGlue` cells invalidate stale
|||   forced WHNFs in O(1) (`2` `Int` compares).
||| - `goals`: sparse `NameMap MetaId` populated **only** for `MetaGoal` (`?foo`),
|||   eliminating thousands of throwaway `MN` insertions from `Context.resolvedAs`
|||   and `Context.possibles`.
public export
record MetaStore (nf : Type) where
  constructor MkMetaStore
  firstMeta : MetaId
  entries   : WorldArray (MetaEntry nf)
  nextMeta  : IORef MetaId
  metaEpoch : IORef Int
  goals     : IORef (NameMap MetaId)

||| Undo callback signature supplied by W3.1b's `UndoTrail` when `branchDepth > 0`.
public export
UndoLogger : (io : Type -> Type) -> (nf : Type) -> Type
UndoLogger io nf = Maybe (MetaId -> MetaEntry nf -> io ())

||| Allocate an empty `MetaStore` with initial slot room `cap` (typically `4096`).
export
newMetaStore : HasIO io => (cap : Int) -> io (MetaStore nf)
newMetaStore cap = do
  arr   <- Array.World.new (max 64 cap)
  next  <- newIORef 0
  epoch <- newIORef 0
  gs    <- newIORef NameMap.empty
  pure (MkMetaStore 0 arr next epoch gs)

||| Advance `firstMeta` at a module boundary so imported metas cannot be assigned.
export
withFirstMeta : MetaId -> MetaStore nf -> MetaStore nf
withFirstMeta base store = { firstMeta := base } store

||| Read the next unallocated `MetaId` (`checkClauseLHS` high-water mark).
export %inline
getNextMeta : HasIO io => MetaStore nf -> io MetaId
getNextMeta store = readIORef store.nextMeta

||| Read the current semantic mutation epoch (W3.4a `VGlue` cache key).
export %inline
getMetaEpoch : HasIO io => MetaStore nf -> io Int
getMetaEpoch store = readIORef store.metaEpoch

||| Read current `metaEpoch` directly in `PrimIO` (W3.4b `NbE` fast path).
export %inline
getMetaEpochPrim : MetaStore nf -> PrimIO Int
getMetaEpochPrim store = toPrim (readIORef store.metaEpoch)

||| Bump `metaEpoch` after a semantic mutation or batch rollback.
export %inline
bumpMetaEpoch : HasIO io => MetaStore nf -> io Int
bumpMetaEpoch store = do
  e <- readIORef store.metaEpoch
  let e' = e + 1
  writeIORef store.metaEpoch e'
  pure e'

||| Look up a user-written `?goal` by name (`TTImp.Elab.Hole.checkHole` guard).
export
lookupGoal : HasIO io => MetaStore nf -> Name -> io (Maybe MetaId)
lookupGoal store nm = NameMap.lookup nm <$> readIORef store.goals

||| Snapshot the current written-goal name table (for speculative `Moment` save).
export
readGoalsMap : HasIO io => MetaStore nf -> io (NameMap MetaId)
readGoalsMap store = readIORef store.goals

||| Restore a snapshotted written-goal name table on rollback.
export
writeGoalsMap : HasIO io => MetaStore nf -> NameMap MetaId -> io ()
writeGoalsMap store gs = writeIORef store.goals gs

||| O(1) array read of `mid` (`Nothing` if `mid < 0` or never allocated).
export %inline
readMeta : HasIO io => MetaStore nf -> MetaId -> io (Maybe (MetaEntry nf))
readMeta store mid = Array.World.read store.entries mid

||| Infallible `PrimIO` O(1) array read for W3.4b `NbE` WHNF / conversion loops.
export %inline
readMetaPrim : MetaStore nf -> MetaId -> PrimIO (Maybe (MetaEntry nf))
readMetaPrim store mid = toPrim (Array.World.read store.entries mid)

||| Allocate and initialize a fresh `MetaEntry` at `nextMeta++`.
||| Registers `entry.name` in `store.goals` iff `entry.kind` is `MetaGoal`.
||| Returns `Nothing` only on `Array.World.NoSlot` capacity overflow.
export
freshMeta : HasIO io => MetaStore nf -> MetaEntry nf -> io (Maybe (MetaId, MetaEntry nf))
freshMeta store entry = do
  mid <- readIORef store.nextMeta
  writeIORef store.nextMeta (mid + 1)
  Wrote <- Array.World.write store.entries mid entry
    | NoSlot => pure Nothing
  case entry.kind of
    MetaGoal => modifyIORef store.goals (NameMap.insert entry.name mid)
    _        => pure ()
  pure (Just (mid, entry))

||| True iff `mid` is assignable in the current module (replaces `Unify.assignable`).
||| Refuses imported metas (`mid < firstMeta`), written goals (`MetaGoal`), and
||| `MetaImpBind` entries; permits solving open holes/searches/guesses/delays and
||| revising already-solved `MetaInfer`/`MetaImplicit` holes.
export
isAssignableMeta : MetaStore nf -> MetaId -> MetaEntry nf -> Bool
isAssignableMeta store mid e =
  mid >= store.firstMeta && case (e.kind, e.state) of
    (MetaGoal, _)          => False
    (MetaImpBind, _)       => False
    (_, Unsolved _)        => True
    (MetaInfer, Solved {}) => True
    (MetaImplicit, Solved {}) => True
    _                      => False

||| Internal helper: mutate an existing slot in place, logging the previous
||| `MetaEntry` to W3.1b's `UndoTrail` (when `onUndo` is `Just log`) and
||| optionally bumping `metaEpoch`.
export
modifyMetaSlot : HasIO io => UndoLogger io nf -> (bump : Bool) ->
                 MetaStore nf -> MetaId -> (MetaEntry nf -> MetaEntry nf) -> io Bool
modifyMetaSlot onUndo bump store mid f = do
  Just prev <- Array.World.read store.entries mid
    | Nothing => pure False
  case onUndo of
    Just logUndo => logUndo mid prev
    Nothing      => pure ()
  Wrote <- Array.World.write store.entries mid (f prev)
    | NoSlot => pure False
  when bump $ ignore (bumpMetaEpoch store)
  pure True

||| Solve or revise `mid` in place with `rhs`, optional pre-evaluated `cachedNF`,
||| one-time `directDeps` (W3.2b), and `transparent` flag (`solutionReduction`).
export
solveMeta : HasIO io => UndoLogger io nf -> MetaStore nf -> MetaId ->
            ClosedTerm -> Maybe nf -> List MetaId -> (transparent : Bool) -> io Bool
solveMeta onUndo store mid rhs mnf deps transp =
  modifyMetaSlot onUndo True store mid $ \prev =>
    let mty = metaEntryType prev
    in { transparent := transp, state := Solved mty rhs mnf deps } prev

||| Memoize `val` into an already-solved slot (`Solved mty rhs Nothing deps` ->
||| `Solved mty rhs (Just val) deps`). Pure cache write: **never** logs to the
||| undo trail and **never** bumps `metaEpoch`.
export
cacheMetaNF : HasIO io => MetaStore nf -> MetaId -> nf -> io ()
cacheMetaNF store mid val = do
  Just cur <- Array.World.read store.entries mid
    | Nothing => pure ()
  case cur.state of
    Solved mty rhs Nothing deps =>
      ignore (Array.World.write store.entries mid ({ state := Solved mty rhs (Just val) deps } cur))
    _ => pure ()

||| Infallible `PrimIO` wrapper around `cacheMetaNF` for W3.4b's `NbE` runner.
export %inline
cacheMetaNFPrim : MetaStore nf -> MetaId -> nf -> PrimIO ()
cacheMetaNFPrim store mid val = toPrim (cacheMetaNF store mid val)

||| Force a `MetaTyGlued` type into `MetaTyTerm` once and cache it in place
||| without undo logging or `metaEpoch` invalidation.
export
materializeMetaType : HasIO io => MetaStore nf -> MetaId -> MetaEntry nf -> io ClosedTerm
materializeMetaType store mid cur = case metaEntryType cur of
  MetaTyTerm ty => pure ty
  MetaTyGlued q _ => do
    let ty = q ()
        st' = case cur.state of
                Unsolved _              => Unsolved (MetaTyTerm ty)
                Solved _ rhs mnf deps   => Solved (MetaTyTerm ty) rhs mnf deps
    ignore (Array.World.write store.entries mid ({ state := st' } cur))
    pure ty

||| Update `mid`'s closed type (`closeDots`, `finishHoles`, `updateTy`); undo-logged.
export
reviseMetaType : HasIO io => UndoLogger io nf -> MetaStore nf -> MetaId -> ClosedTerm -> io Bool
reviseMetaType onUndo store mid ty =
  modifyMetaSlot onUndo True store mid $ \prev =>
    let st' = case prev.state of
                Unsolved _            => Unsolved (MetaTyTerm ty)
                Solved _ rhs mnf deps => Solved (MetaTyTerm ty) rhs mnf deps
    in { state := st' } prev

||| Promote an unsolved elaboration hole to `MetaImpBind` (`implicitBind`).
export
bindImplicitMeta : HasIO io => UndoLogger io nf -> MetaStore nf -> MetaId -> io Bool
bindImplicitMeta onUndo store mid =
  modifyMetaSlot onUndo True store mid ({ kind := MetaImpBind })

||| Mark `mid` invertible in unification (`AutoSearch.mkArgs`); undo-logged.
export
setMetaInvertible : HasIO io => UndoLogger io nf -> MetaStore nf -> MetaId -> Bool -> io Bool
setMetaInvertible onUndo store mid inv =
  modifyMetaSlot onUndo False store mid ({ invertible := inv })

||| Update a `MetaGuess` term, constraint list, and direct deps (`retryGuess`).
export
updateMetaGuess : HasIO io => UndoLogger io nf -> MetaStore nf -> MetaId ->
                  ClosedTerm -> List Int -> List MetaId -> io Bool
updateMetaGuess onUndo store mid tm cs deps =
  modifyMetaSlot onUndo True store mid ({ kind := MetaGuess tm cs deps })

||| Convert an abandoned `MetaGuess` into an open `MetaInfer` hole (`giveUpConstraints`).
export
clearMetaGuessToHole : HasIO io => UndoLogger io nf -> MetaStore nf -> MetaId -> io Bool
clearMetaGuessToHole onUndo store mid =
  modifyMetaSlot onUndo True store mid ({ kind := MetaInfer })

||| Raw slot write used exclusively by W3.1b `UndoTrail` rollback / `adopt`
||| replay (`bumpMetaEpoch` is called once per batch rollback/replay).
export %inline
restoreMetaRaw : HasIO io => MetaStore nf -> MetaId -> MetaEntry nf -> io Bool
restoreMetaRaw store mid prev = do
  Wrote <- Array.World.write store.entries mid prev
    | NoSlot => pure False
  pure True
