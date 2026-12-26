-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pass accounting and the shared cleanup of detached definitions.
module UOp.Pass.InlineEnv

import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.Pass
import UOp.Pass.Demand
import UOp.Pass.InlineGraph
import UOp.Pass.STTables
import UOp.Types

%hide Prelude.(>>)
%default total

public export
record InlineStats where
  constructor MkInlineStats
  callsInlined     : Nat
  tailCallsInlined : Nat
  armsPeeled       : Nat
  dispatchesFused  : Nat
  specsCreated     : Nat
  memosInlined     : Nat
  cafsMemoized     : Nat
  joinsSimplified  : Nat

public export
emptyInlineStats : InlineStats
emptyInlineStats = MkInlineStats 0 0 0 0 0 0 0 0

public export
combineInlineStats : InlineStats -> InlineStats -> InlineStats
combineInlineStats a b = MkInlineStats
  (a.callsInlined + b.callsInlined)
  (a.tailCallsInlined + b.tailCallsInlined)
  (a.armsPeeled + b.armsPeeled)
  (a.dispatchesFused + b.dispatchesFused)
  (a.specsCreated + b.specsCreated)
  (a.memosInlined + b.memosInlined)
  (a.cafsMemoized + b.cafsMemoized)
  (a.joinsSimplified + b.joinsSimplified)

public export
Eq InlineStats where
  a == b = a.callsInlined == b.callsInlined
        && a.tailCallsInlined == b.tailCallsInlined
        && a.armsPeeled == b.armsPeeled
        && a.dispatchesFused == b.dispatchesFused
        && a.specsCreated == b.specsCreated
        && a.memosInlined == b.memosInlined
        && a.cafsMemoized == b.cafsMemoized
        && a.joinsSimplified == b.joinsSimplified

public export
Show InlineStats where
  show s = "inline(calls=" ++ show s.callsInlined
        ++ ",tails=" ++ show s.tailCallsInlined
        ++ ",peels=" ++ show s.armsPeeled
        ++ ",fused=" ++ show s.dispatchesFused
        ++ ",specs=" ++ show s.specsCreated
        ++ ",memos=" ++ show s.memosInlined
        ++ ",cafs=" ++ show s.cafsMemoized
        ++ ",joins=" ++ show s.joinsSimplified ++ ")"

-- Later passes put a function's place in emitted names, so the live ones
-- keep the module's order whatever ids they have.
export
reachableST : (a -> FnGraph) -> List FnId -> STMap FnId s a -> STWorklist FnId s VisitOnce -> ST s (List a)
reachableST graph order table live = do
  drainVisitOnce live (\fn => whenJustST !(lookupST table fn) (\f =>
    targetsST (graph f).nodes (ignore . pushWorklist live)))
  map reverse $ foldListST (\out, fn => do
    True <- isVisited live fn | False => pure out
    pure (maybe out (\f => f :: out) !(lookupST table fn))) [] order

-- A result rewrite may retire only its private participants. Every
-- other original body stays a root, including detached proof obligations.
retire : (Demands, FnId -> Bool, UIRModule) -> UIRModule
retire (owners, candidate, m) = runST (\s => do
  live <- newVisitWorklist {s} m.nextFn
  forEachST m.fns (\f => unlessST (candidate f.fnId && privateBoundary owners f.fnId) (ignore (pushWorklist live f.fnId)))
  fs <- reachableST id (map (.fnId) m.fns) !(indexFnsST m) live
  pure ({fns := fs} m))

export
retireDetached : (1 work : Retirement (Demands, FnId -> Bool, UIRModule)) -> UIRModule
retireDetached work = fromBorrow work retire

export
retireProjections : (1 work : Participants (Demands, FnId -> Bool, UIRModule)) -> UIRModule
retireProjections work = fromFolds work retire
