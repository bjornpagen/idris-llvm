-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| What a client of the scheduled rewrite may write, beside what it may not.
module UOp.Pass.SweepClients

import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.Pass
import UOp.Pass.OptNotes
import UOp.Pass.Rewrite
import UOp.Pass.Sweep
import UOp.TargetProofs

%default total

parameters (hw : HwTarget) (kept, chosen : VerifiedModule PhPostArrays imports)
  own : (1 job : Start (SimplifyAt side) (hw, OptNotesOff) kept) -> Simplified hw OptNotesOff kept.mod
  own job = simplifyAfterArrays hw OptNotesOff job

  failing "Mismatch between: chosen and kept"
    other : (1 job : Start (SimplifyAt side) (hw, OptNotesOff) chosen) -> Simplified hw OptNotesOff kept.mod
    other job = simplifyAfterArrays hw OptNotesOff job

  failing "Mismatch between: VerifiedModule PhPostArrays imports and Start"
    unscheduled : Simplified hw OptNotesOff kept.mod
    unscheduled = simplifyAfterArrays {side = SelectedPath, source = kept} hw OptNotesOff kept

  failing "Pipeline.Begin is private"
    forged : Start (SimplifyAt SelectedPath) (hw, OptNotesOff) kept
    forged = Pipeline.Begin (SimplifyAt SelectedPath) (hw, OptNotesOff) kept

  failing "between: (kept `.mod`) and made .simplified"
    unverified : Simplified hw OptNotesOff kept.mod -> VerifiedModule PhPostArrays imports
    unverified made = MkVerifiedModule made.simplified kept.linked

-- An edit has no place for another id, name or return type. That its body
-- came from this function is not in the type.
parameters {0 f, g : FnGraph}
  body : FnGraph -> Edit f
  body from = Replace from.root from.nodes from.regions

  failing "Mismatch between: g and f"
    moved : Edit g -> Edit f
    moved edit = edit

  failing "Mismatch between: FnGraph and Id Regions"
    whole : FnGraph -> Edit f
    whole from = Replace from

-- Not open: the worker, its evidence, the cursor, the end of a sweep, the facts,
-- and work in the name of the one pass that may hand it over.
-- Every implicit is given, because a block passes on any unsolved hole.
failing "rewriteOne is private"
  worker : let _ = rewriteOne in ()
failing "Snapshot is private"
  facts : let _ = Snapshot in ()
failing "InlinedBody is private"
  settled : (f : FnGraph) -> let _ = the (InlineEdit CleanBody) (InlinedBody f ()) in ()
failing "ForClosures is private"
  lifted : (f : FnGraph) -> let _ = the (ClosureWork FnGraph) (ForClosures f) in ()
failing "UntouchedFixed is private"
  evidence : (hw : HwTarget) -> (m : UIRModule) -> let _ = UntouchedFixed {hw, cfg = OptNotesOff, src = m} in ()
failing "AtSlot is private"
  cursor : let _ = AtSlot {a = const Void, b = const (), xs = [], fs = [], acc = []} in ()
failing "Closed is private"
  end : (m : UIRModule) -> let _ = Closed {s = (), stable = const Void, task = const (), input = m, rev = [],
                                           decide = \_ => pure (Run ()), worker = \_, _ => pure Keep} in ()
