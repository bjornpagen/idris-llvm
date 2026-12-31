-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2026 Bjorn Pagen
||| What a branch wrote over, so that it can be taken back.
|||
||| `Context.content` and `Defs.metas` are written in place at every depth, so
||| a lookup never asks which branch it is in. Inside a branch each write
||| first puts what the slot held on the trail.
|||
||| Parameterized over the context's slot, so that this module sits below
||| `Core.Context.Context`.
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

||| A slot and a value it holds: on the trail the one a write replaced, in a
||| `TrailDelta` the one a trial left.
public export
data Held : (slot : Type) -> Type where
  HeldDef  : (idx : Int) -> slot -> Held slot
  HeldMeta : (mid : MetaId) -> MetaEntry -> Held slot

||| The replaced values, the last write's first, with their number. Outside
||| every branch there are none.
public export
record UndoTrail (slot : Type) where
  constructor MkUndoTrail
  replaced : IORef (Nat, List (Held slot))
  ||| Counts the writes to either table; `MetaStore.epoch` is this reference.
  epoch : IORef Int

||| Where a branch began: how much was on the trail, and the written goals.
public export
record UndoMark where
  constructor MkUndoMark
  replacedBefore : Nat
  goalsBefore    : NameMap MetaId

||| What a trial left in each slot it wrote, and the written goals, for
||| `adopt` to write again once the trial is taken back.
public export
record TrailDelta (slot : Type) where
  constructor MkTrailDelta
  left      : List (Held slot)
  goalsLeft : NameMap MetaId

export
newUndoTrail : HasIO io => io (UndoTrail slot)
newUndoTrail = pure (MkUndoTrail !(newIORef (0, [])) !(newIORef 0))

||| Leaving the outermost branch: nothing written in it can be taken back.
export %inline
resetTrail : HasIO io => UndoTrail slot -> io ()
resetTrail trail = writeIORef trail.replaced (0, [])

pushUndo : HasIO io => (branchDepth : Int) -> UndoTrail slot -> Held slot -> io ()
pushUndo depth trail held =
  when (depth > 0) $ modifyIORef trail.replaced (\(n, helds) => (S n, held :: helds))

||| What a write to a metavariable does with the entry it replaces.
export %inline
metaUndoLoggerFor : HasIO io => (branchDepth : Int) -> UndoTrail slot -> UndoLogger io
metaUndoLoggerFor depth trail mid prior = pushUndo depth trail (HeldMeta mid prior)

||| Every write to a claimed slot of the context's table. A slot no name
||| claimed holds nothing to go back to, and is not written.
export
writeSlotWithUndo : HasIO io => (branchDepth : Int) -> UndoTrail slot ->
                    WorldArray slot -> Int -> slot -> io Written
writeSlotWithUndo depth trail slots idx next = do
  Just prior <- Array.World.read slots idx
    | Nothing => pure NoSlot
  pushUndo depth trail (HeldDef idx prior)
  modifyIORef trail.epoch (+ 1)
  Array.World.write slots idx next

export %inline
saveMark : HasIO io => UndoTrail slot -> MetaStore -> io UndoMark
saveMark trail metas = pure (MkUndoMark (fst !(readIORef trail.replaced)) !(readIORef metas.goals))

||| Writes each value to its slot, in order; false where a slot is missing.
writeHeld : HasIO io => (branchDepth : Int) -> UndoTrail slot -> WorldArray slot ->
            MetaStore -> List (Held slot) -> io Bool
writeHeld _ _ _ _ [] = pure True
writeHeld depth trail slots metas (HeldDef idx held :: rest) = do
  Wrote <- writeSlotWithUndo depth trail slots idx held
    | NoSlot => pure False
  writeHeld depth trail slots metas rest
writeHeld depth trail slots metas (HeldMeta mid held :: rest) = do
  True <- modifyMetaSlot (metaUndoLoggerFor depth trail) metas mid (const held)
    | False => pure False
  writeHeld depth trail slots metas rest

||| What was replaced since the mark, the last first, and what was before it.
since : HasIO io => UndoTrail slot -> UndoMark -> io (List (Held slot), List (Held slot))
since trail mark = do
  (n, helds) <- readIORef trail.replaced
  pure (splitAt (n `minus` mark.replacedBefore) helds)

||| Takes back every write since the mark, the last first. Each begins a new
||| epoch, so no value made of what was taken back is read again.
export
rollbackTo : HasIO io => UndoTrail slot -> WorldArray slot -> MetaStore -> UndoMark -> io Bool
rollbackTo trail slots metas mark = do
  (undone, before) <- since trail mark
  ok <- writeHeld 0 trail slots metas undone
  writeIORef trail.replaced (mark.replacedBefore, before)
  writeIORef metas.goals mark.goalsBefore
  pure ok

||| What the slots written since the mark hold now, each once.
export
captureDelta : HasIO io => UndoTrail slot -> WorldArray slot -> MetaStore ->
               UndoMark -> io (TrailDelta slot)
captureDelta trail slots metas mark = do
  (defs, unknowns) <- foldl distinct (IntMap.empty, IntMap.empty) . fst <$> since trail mark
  heldDefs  <- for (IntMap.toList defs) $ \(i, prior) =>
    HeldDef i . fromMaybe prior <$> Array.World.read slots i
  heldMetas <- for (IntMap.toList unknowns) $ \(i, prior) =>
    HeldMeta i . fromMaybe prior <$> readMeta metas i
  pure (MkTrailDelta (heldDefs ++ heldMetas) !(readIORef metas.goals))
  where
    distinct : (IntMap slot, IntMap MetaEntry) -> Held slot ->
               (IntMap slot, IntMap MetaEntry)
    distinct seen (HeldDef i prior)  = mapFst (IntMap.insert i prior) seen
    distinct seen (HeldMeta i prior) = mapSnd (IntMap.insert i prior) seen

||| Writes again what a trial left. Inside an enclosing branch these are
||| writes of that branch, which it can take back in turn.
export
replayDelta : HasIO io => (enclosingBranchDepth : Int) -> UndoTrail slot ->
              WorldArray slot -> MetaStore -> TrailDelta slot -> io Bool
replayDelta depth trail slots metas delta = do
  ok <- writeHeld depth trail slots metas delta.left
  writeIORef metas.goals delta.goalsLeft
  pure ok
