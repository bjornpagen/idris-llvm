-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2026 Bjorn Pagen
||| Flat growable undo trail and speculative forward-delta log for in-place
||| `Context.content` (`WorldArray ContextSlot`) and `Defs.metas`
||| (`MetaStore ClosedNF`) mutations.
|||
||| Replaces `Context.staging : IntMap ContextEntry`, making every definition
||| and metavariable lookup `O(1)` at **all** `branchDepth`s (`0` `IntMap`
||| probes on reads, `0` `toList` copies on `commit`).
|||
||| Parameterized over `(slot : Type)` and `(nf : Type)` so `Core.Meta.Undo`
||| imports neither `Core.Context.Context` nor `Core.Core` nor `Core.Value`,
||| sitting cleanly above `Core.Meta.Store` with zero module cycles.
module Core.Meta.Undo

import Array.World
import Core.Meta.Store
import Data.IORef
import Data.List
import Data.Maybe
import Data.Nat
import Libraries.Data.IntMap
import Libraries.Data.NameMap

%default total

||| A single pre-mutation value recorded before an in-place write under
||| `branchDepth > 0`.
|||
||| `UndoDef` carries `slot` directly (never `Maybe slot`) because every valid
||| `Context.content` index `[0, nextEntry)` is initialized to `ClaimedFor n`
||| on allocation and `nextEntry` is monotonic across rollbacks.
public export
data UndoEntry : (slot : Type) -> (nf : Type) -> Type where
  UndoDef  : (idx : Int) -> (prev : slot) -> UndoEntry slot nf
  UndoMeta : (mid : MetaId) -> (prev : MetaEntry nf) -> UndoEntry slot nf

||| A single post-trial value captured at the end of a successful `speculate`
||| trial before rolling back, ready for `adopt` (or diagnostic `withMoment`)
||| to replay forward. Kept distinct from `UndoEntry` so pre-write rollback
||| entries and post-trial forward deltas cannot be confused.
public export
data DeltaEntry : (slot : Type) -> (nf : Type) -> Type where
  DeltaDef  : (idx : Int) -> (after : slot) -> DeltaEntry slot nf
  DeltaMeta : (mid : MetaId) -> (after : MetaEntry nf) -> DeltaEntry slot nf

||| O(1) rollback checkpoint into the live `UndoTrail`, paired with the
||| persistent `NameMap MetaId` snapshot of user-written `?goal`s so rolled-back
||| trials (`failing` blocks, rejected overloads) never leak goal names.
public export
record UndoMark where
  constructor MkUndoMark
  markPos    : Int
  savedGoals : NameMap MetaId

||| Self-contained forward delta of a completed `speculate` trial (`Gave`),
||| holding at most one final `DeltaEntry` per distinct slot or meta mutated
||| in `[markPos, endLen)` plus the trial's resulting written-goal map.
public export
record TrailDelta (slot : Type) (nf : Type) where
  constructor MkTrailDelta
  writes     : List (DeltaEntry slot nf)
  afterGoals : NameMap MetaId

||| Flat append-only undo stack backed by `Array.World.WorldArray`.
||| Active entries occupy the half-open range `[0, !len)`.
public export
record UndoTrail (slot : Type) (nf : Type) where
  constructor MkUndoTrail
  entries : WorldArray (UndoEntry slot nf)
  len     : IORef Int

||| Allocate an empty `UndoTrail` with initial slot capacity `cap` (e.g. `1024`).
export
newUndoTrail : HasIO io => (cap : Int) -> io (UndoTrail slot nf)
newUndoTrail cap = do
  arr <- Array.World.new (max 64 cap)
  cur <- newIORef 0
  pure (MkUndoTrail arr cur)

||| Current write cursor (`0` at top-level `branchDepth == 0`).
export %inline
trailLength : HasIO io => UndoTrail slot nf -> io Int
trailLength trail = readIORef trail.len

||| O(1) top-level commit (`branchDepth : 1 -> 0`): drops all logged undo
||| frames in place without copying or replaying a single entry.
export %inline
resetTrail : HasIO io => UndoTrail slot nf -> io ()
resetTrail trail = writeIORef trail.len 0

||| Append one `UndoEntry` at `trail.len++`, growing `trail.entries` 2x on demand.
export
pushUndo : HasIO io => UndoTrail slot nf -> UndoEntry slot nf -> io ()
pushUndo trail entry = do
  cur <- readIORef trail.len
  Wrote <- Array.World.write trail.entries cur entry
    | NoSlot => pure ()
  writeIORef trail.len (cur + 1)

||| Record the pre-write `ContextSlot` of `idx` onto `trail`.
export %inline
pushUndoDef : HasIO io => UndoTrail slot nf -> Int -> slot -> io ()
pushUndoDef trail idx prev = pushUndo trail (UndoDef idx prev)

||| Record the pre-write `MetaEntry` of `mid` onto `trail` (matches W3.1a's
||| `UndoLogger` callback `MetaId -> MetaEntry nf -> io ()` directly).
export %inline
pushUndoMeta : HasIO io => UndoTrail slot nf -> MetaId -> MetaEntry nf -> io ()
pushUndoMeta trail mid prev = pushUndo trail (UndoMeta mid prev)

||| Construct the `UndoLogger` passed to `Core.Meta.Store` mutators:
||| `Nothing` at top level (`branchDepth <= 0`, zero overhead), or
||| `Just (pushUndoMeta trail)` inside a speculative branch.
export %inline
metaUndoLoggerFor : HasIO io => (branchDepth : Int) -> UndoTrail slot nf -> UndoLogger io nf
metaUndoLoggerFor depth trail =
  if depth > 0
     then Just (pushUndoMeta trail)
     else Nothing

||| Write `next` into `slots[idx]` in place, logging the previous `slot` onto
||| `trail` iff `branchDepth > 0`.
export
writeSlotWithUndo : HasIO io =>
                    (branchDepth : Int) ->
                    UndoTrail slot nf ->
                    WorldArray slot ->
                    Int ->
                    slot ->
                    io Written
writeSlotWithUndo depth trail slots idx next = do
  when (depth > 0) $ do
    Just prev <- Array.World.read slots idx
      | Nothing => pure ()
    pushUndoDef trail idx prev
  Array.World.write slots idx next

||| Capture an O(1) rollback mark before entering a speculative branch.
export %inline
saveMark : HasIO io => UndoTrail slot nf -> MetaStore nf -> io UndoMark
saveMark trail metas = do
  pos <- readIORef trail.len
  gs  <- readGoalsMap metas
  pure (MkUndoMark pos gs)

||| Roll back every in-place `slots` and `metas` write logged in
||| `[mark.markPos, !trail.len)` in exact reverse chronological order, restore
||| `metas.goals` to `mark.savedGoals`, and bump `metas.metaEpoch` once if any
||| metavariable slot was restored (invalidating W3.4a `VGlue` forced caches).
export
rollbackTo : HasIO io =>
             UndoTrail slot nf ->
             WorldArray slot ->
             MetaStore nf ->
             UndoMark ->
             io ()
rollbackTo trail slots metas mark = do
  endLen <- readIORef trail.len
  writeGoalsMap metas mark.savedGoals
  if endLen <= mark.markPos
     then writeIORef trail.len mark.markPos
     else do
       let count : Nat = cast (endLen - mark.markPos)
       touchedMeta <- rewind count (endLen - 1) False
       writeIORef trail.len mark.markPos
       when touchedMeta $ ignore (bumpMetaEpoch metas)
  where
    rewind : Nat -> Int -> Bool -> io Bool
    rewind Z _ touched = pure touched
    rewind (S k) i touched = do
      Just entry <- Array.World.read trail.entries i
        | Nothing => rewind k (i - 1) touched
      case entry of
        UndoDef idx prevSlot => do
          ignore (Array.World.write slots idx prevSlot)
          rewind k (i - 1) touched
        UndoMeta mid prevMeta => do
          ignore (restoreMetaRaw metas mid prevMeta)
          rewind k (i - 1) True

||| Capture the net forward `TrailDelta` of `[mark.markPos, !trail.len)` before
||| `speculate` rolls the trial back. Deduplicates repeated writes to the same
||| `DefId` or `MetaId` so each touched slot contributes at most one final
||| `DeltaEntry` read straight from the live in-place arrays.
export
captureDelta : HasIO io =>
               UndoTrail slot nf ->
               WorldArray slot ->
               MetaStore nf ->
               UndoMark ->
               io (TrailDelta slot nf)
captureDelta trail slots metas mark = do
  endLen <- readIORef trail.len
  gs     <- readGoalsMap metas
  if endLen <= mark.markPos
     then pure (MkTrailDelta [] gs)
     else do
       let count : Nat = cast (endLen - mark.markPos)
       ds <- collect count mark.markPos IntMap.empty IntMap.empty []
       pure (MkTrailDelta ds gs)
  where
    collect : Nat ->
              Int ->
              IntMap () ->
              IntMap () ->
              List (DeltaEntry slot nf) ->
              io (List (DeltaEntry slot nf))
    collect Z _ _ _ acc = pure (reverse acc)
    collect (S k) i seenDefs seenMetas acc = do
      Just entry <- Array.World.read trail.entries i
        | Nothing => collect k (i + 1) seenDefs seenMetas acc
      case entry of
        UndoDef idx _ =>
          if isJust (IntMap.lookup idx seenDefs)
             then collect k (i + 1) seenDefs seenMetas acc
             else do
               let seenDefs' = IntMap.insert idx () seenDefs
               Just curSlot <- Array.World.read slots idx
                 | Nothing => collect k (i + 1) seenDefs' seenMetas acc
               collect k (i + 1) seenDefs' seenMetas (DeltaDef idx curSlot :: acc)
        UndoMeta mid _ =>
          if isJust (IntMap.lookup mid seenMetas)
             then collect k (i + 1) seenDefs seenMetas acc
             else do
               let seenMetas' = IntMap.insert mid () seenMetas
               Just curMeta <- readMeta metas mid
                 | Nothing => collect k (i + 1) seenDefs seenMetas' acc
               collect k (i + 1) seenDefs seenMetas' (DeltaMeta mid curMeta :: acc)

||| Replay a captured `TrailDelta` into `slots` and `metas` (for `adopt` or
||| temporary `withMoment` inspection). When `enclosingBranchDepth > 0`, logs
||| pre-replay values onto `trail` so an outer enclosing branch can still roll
||| back the adopted writes cleanly.
export
replayDelta : HasIO io =>
              (enclosingBranchDepth : Int) ->
              UndoTrail slot nf ->
              WorldArray slot ->
              MetaStore nf ->
              TrailDelta slot nf ->
              io Bool
replayDelta depth trail slots metas delta = do
  (ok, touchedMeta) <- applyAll delta.writes False
  writeGoalsMap metas delta.afterGoals
  when touchedMeta $ ignore (bumpMetaEpoch metas)
  pure ok
  where
    logUndo : Bool
    logUndo = depth > 0

    applyAll : List (DeltaEntry slot nf) -> Bool -> io (Bool, Bool)
    applyAll [] touched = pure (True, touched)
    applyAll (DeltaDef idx afterSlot :: rest) touched = do
      when logUndo $ do
        Just prevSlot <- Array.World.read slots idx
          | Nothing => pure ()
        pushUndoDef trail idx prevSlot
      Wrote <- Array.World.write slots idx afterSlot
        | NoSlot => pure (False, touched)
      applyAll rest touched
    applyAll (DeltaMeta mid afterMeta :: rest) touched = do
      when logUndo $ do
        Just prevMeta <- readMeta metas mid
          | Nothing => pure ()
        pushUndoMeta trail mid prevMeta
      True <- restoreMetaRaw metas mid afterMeta
        | False => pure (False, touched)
      applyAll rest True
