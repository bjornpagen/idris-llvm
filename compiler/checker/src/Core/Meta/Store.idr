-- SPDX-License-Identifier: BSD-3-Clause AND MIT
-- Adapted from AndrasKovacs/smalltt (src/MetaCxt.hs, src/CoreTypes.hs) and Idris 2 Core.Context.
-- Copyright (c) 2020, 2021, 2026 Edwin Brady, András Kovács, Bjorn Pagen
||| Dense flat `WorldArray` metavariable store indexed by unboxed `Int` (`MetaId`),
||| strictly disjoint from `Context.content` global definition slots.
|||
||| It imports nothing of the evaluator, so both `Core` and the evaluator's own
||| monad (`Core.NbE`) read it directly.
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

||| What a metavariable stands for, and so what may solve it.
public export
data MetaKind : Type where
  ||| Standard unification/inference hole.
  MetaInfer    : MetaKind
  ||| Implicit binder hole (checked by `AutoSearch.concrete`).
  MetaImplicit : MetaKind
  ||| User-written goal (`?foo`; non-assignable by unification).
  MetaGoal     : MetaKind
  ||| Implicitly bound pattern/type variable (`TTImp.Elab.ImplicitBind` / `ProcessDef`).
  MetaImpBind  : MetaKind
  ||| Auto-search obligation of the definition `defining`.
  MetaSearch   : (searchRig : RigCount) -> (defining : Name) -> MetaKind
  ||| Guarded constant awaiting postponed constraints, with the
  ||| metavariables its term names (`directDeps`).
  MetaGuess    : (guessTm : ClosedTerm) -> (constraints : List Int) ->
                 (directDeps : List MetaId) -> MetaKind
  ||| Placeholder for a `DelayedElab`.
  MetaDelayed  : MetaKind

||| Whether a metavariable is solved. A solution keeps the metavariables it
||| names (`directDeps`), so the frontier graph never walks it again.
public export
data MetaState : Type where
  Unsolved : MetaState
  Solved   : (rhs : ClosedTerm) -> (directDeps : List MetaId) -> MetaState

||| All of one metavariable, whose closed type a solution keeps.
public export
record MetaEntry where
  constructor MkMetaEntry
  loc         : FC
  name        : Name
  rig         : RigCount
  type        : ClosedTerm
  ambient     : Nat
  noCycles    : Bool
  invertible  : Bool
  transparent : Bool
  kind        : MetaKind
  state       : MetaState

||| True iff `e` is still unsolved.
public export
isUnsolvedMeta : MetaEntry -> Bool
isUnsolvedMeta e = case e.state of
  Unsolved  => True
  Solved {} => False

||| Solved right-hand side term, if `e` has been solved.
public export
metaSolutionTerm : MetaEntry -> Maybe ClosedTerm
metaSolutionTerm e = case e.state of
  Unsolved       => Nothing
  Solved rhs _ => Just rhs

||| Direct `MetaId` dependencies of a solved or `MetaGuess` entry.
public export
directDepsOf : MetaEntry -> List MetaId
directDepsOf e = case e.state of
  Solved _ deps => deps
  Unsolved        => case e.kind of
    MetaGuess _ _ deps => deps
    _                  => []

||| True iff `e` is an open elaboration hole (`TTImp.Elab.Check.elaborationHole`).
public export
isElaborationHoleEntry : MetaEntry -> Bool
isElaborationHoleEntry e = isUnsolvedMeta e && case e.kind of
  MetaInfer    => True
  MetaImplicit => True
  _            => False

||| True iff `e` is an unsolved `ImplicitBinder` hole (`Core.AutoSearch.concrete`).
public export
isImplicitBinderHole : MetaEntry -> Bool
isImplicitBinderHole e = isUnsolvedMeta e && case e.kind of
  MetaImplicit => True
  _            => False

||| True iff `e` is a user-written `?goal` still open (`Idris.Snapshot.reportGoals`).
public export
isOpenWrittenGoal : MetaEntry -> Bool
isOpenWrittenGoal e = isUnsolvedMeta e && case e.kind of
  MetaGoal => True
  _        => False

||| Dense growable metavariable table owned by `Defs`.
||| - `entries`: flat `WorldArray MetaEntry` (`0 .. nextMeta - 1`).
||| - `nextMeta`: monotonic allocator counter (never decremented on rollback so
|||   speculative IDs never alias).
||| - `epoch`: how many times a definition or a metavariable was written, by a
|||   solve, a revision, a rollback or a replay. It never goes back, so a value
|||   made at one epoch is right exactly while the epoch is that one. The undo
|||   trail counts on the same reference.
||| - `goals`: sparse `NameMap MetaId` populated **only** for `MetaGoal` (`?foo`),
|||   eliminating thousands of throwaway `MN` insertions from `Context.resolvedAs`
|||   and `Context.possibles`.
public export
record MetaStore where
  constructor MkMetaStore
  firstMeta : MetaId
  entries   : WorldArray MetaEntry
  nextMeta  : IORef MetaId
  epoch     : IORef Int
  goals     : IORef (NameMap MetaId)

||| Records the entry a write replaces: on the undo trail inside a branch,
||| nowhere outside one (`Core.Meta.Undo.metaUndoLoggerFor`).
public export
UndoLogger : (io : Type -> Type) -> Type
UndoLogger io = MetaId -> MetaEntry -> io ()

||| An empty store counting its writes on `epoch`.
export
newMetaStore : HasIO io => (epoch : IORef Int) -> io MetaStore
newMetaStore epoch =
  pure (MkMetaStore 0 !(Array.World.new 4096) !(newIORef 0) epoch !(newIORef NameMap.empty))

||| Advance `firstMeta` at a module boundary so imported metas cannot be assigned.
export
withFirstMeta : MetaId -> MetaStore -> MetaStore
withFirstMeta base store = { firstMeta := base } store

||| Read the next unallocated `MetaId` (`checkClauseLHS` high-water mark).
export %inline
getNextMeta : HasIO io => MetaStore -> io MetaId
getNextMeta store = readIORef store.nextMeta

||| The current epoch, which stamps a forced `VGlue`.
export %inline
getMetaEpochPrim : MetaStore -> PrimIO Int
getMetaEpochPrim store = toPrim (readIORef store.epoch)

||| Look up a user-written `?goal` by name (`TTImp.Elab.Hole.checkHole` guard).
export
lookupGoal : HasIO io => MetaStore -> Name -> io (Maybe MetaId)
lookupGoal store nm = NameMap.lookup nm <$> readIORef store.goals

||| O(1) array read of `mid` (`Nothing` if `mid < 0` or never allocated).
export %inline
readMeta : HasIO io => MetaStore -> MetaId -> io (Maybe MetaEntry)
readMeta store mid = Array.World.read store.entries mid

||| `readMeta` for the evaluator.
export %inline
readMetaPrim : MetaStore -> MetaId -> PrimIO (Maybe MetaEntry)
readMetaPrim store mid = toPrim (Array.World.read store.entries mid)

||| Allocate and initialize a fresh `MetaEntry` at `nextMeta++`.
||| Registers `entry.name` in `store.goals` iff `entry.kind` is `MetaGoal`.
||| Returns `Nothing` only on `Array.World.NoSlot` capacity overflow.
export
freshMeta : HasIO io => MetaStore -> MetaEntry -> io (Maybe (MetaId, MetaEntry))
freshMeta store entry = do
  mid <- readIORef store.nextMeta
  writeIORef store.nextMeta (mid + 1)
  Wrote <- Array.World.write store.entries mid entry
    | NoSlot => pure Nothing
  case entry.kind of
    MetaGoal => modifyIORef store.goals (NameMap.insert entry.name mid)
    _        => pure ()
  pure (Just (mid, entry))

||| True iff the checked module made `mid`: no other module's metavariable is
||| solved here.
export %inline
isLocalMeta : MetaStore -> MetaId -> Bool
isLocalMeta store mid = mid >= store.firstMeta

||| True iff unification may assign `mid`: a hole of this module, open, or
||| solved by unification and so free to be revised. A written goal is its
||| author's to solve; a search, a guess and a delayed elaboration are solved
||| by what made them alone.
export
isAssignableMeta : MetaStore -> MetaId -> MetaEntry -> Bool
isAssignableMeta store mid e = isLocalMeta store mid && case e.kind of
  MetaInfer    => True
  MetaImplicit => True
  _            => False

||| Every write to an allocated metavariable: tells `logPrior` the entry it
||| replaces and begins a new epoch. False where `mid` was never allocated.
export
modifyMetaSlot : HasIO io => UndoLogger io ->
                 MetaStore -> MetaId -> (MetaEntry -> MetaEntry) -> io Bool
modifyMetaSlot logPrior store mid f = do
  Just prior <- Array.World.read store.entries mid
    | Nothing => pure False
  logPrior mid prior
  modifyIORef store.epoch (+ 1)
  Wrote <- Array.World.write store.entries mid (f prior)
    | NoSlot => pure False
  pure True

||| Solve or revise `mid` in place with `rhs`, the metavariables it names, and
||| whether a cleared evaluation unfolds it too (`solutionReduction`).
export
solveMeta : HasIO io => UndoLogger io -> MetaStore -> MetaId ->
            ClosedTerm -> List MetaId -> (transparent : Bool) -> io Bool
solveMeta logPrior store mid rhs deps transp =
  modifyMetaSlot logPrior store mid { transparent := transp, state := Solved rhs deps }

||| Update `mid`'s closed type (`closeDots`, `finishHoles`, `updateTy`).
export
reviseMetaType : HasIO io => UndoLogger io -> MetaStore -> MetaId -> ClosedTerm -> io Bool
reviseMetaType logPrior store mid ty = modifyMetaSlot logPrior store mid { type := ty }

||| Promote an unsolved elaboration hole to `MetaImpBind` (`implicitBind`).
export
bindImplicitMeta : HasIO io => UndoLogger io -> MetaStore -> MetaId -> io Bool
bindImplicitMeta logPrior store mid = modifyMetaSlot logPrior store mid { kind := MetaImpBind }

||| Mark `mid` invertible in unification (`AutoSearch.mkArgs`).
export
setMetaInvertible : HasIO io => UndoLogger io -> MetaStore -> MetaId -> Bool -> io Bool
setMetaInvertible logPrior store mid inv = modifyMetaSlot logPrior store mid { invertible := inv }

||| Update a `MetaGuess` term, constraint list, and direct deps (`retryGuess`).
export
updateMetaGuess : HasIO io => UndoLogger io -> MetaStore -> MetaId ->
                  ClosedTerm -> List Int -> List MetaId -> io Bool
updateMetaGuess logPrior store mid tm cs deps =
  modifyMetaSlot logPrior store mid { kind := MetaGuess tm cs deps }

||| Convert an abandoned `MetaGuess` into an open `MetaInfer` hole (`giveUpConstraints`).
export
clearMetaGuessToHole : HasIO io => UndoLogger io -> MetaStore -> MetaId -> io Bool
clearMetaGuessToHole logPrior store mid = modifyMetaSlot logPrior store mid { kind := MetaInfer }
