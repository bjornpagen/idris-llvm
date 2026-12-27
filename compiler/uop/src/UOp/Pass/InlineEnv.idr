-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pass accounting and the shared cleanup of detached definitions.
module UOp.Pass.InlineEnv

import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.Pass.Demand
import UOp.Pass.InlineGraph
import UOp.Pass.STTables
import UOp.Types

%hide Prelude.(>>)
%default total

public export
record InlineStats where
  constructor MkInlineStats
  callsInlined, tailCallsInlined, armsPeeled, dispatchesFused : Nat
  specsCreated, memosInlined, cafsMemoized, joinsSimplified : Nat

public export emptyInlineStats : InlineStats
emptyInlineStats = MkInlineStats 0 0 0 0 0 0 0 0

public export combineInlineStats : InlineStats -> InlineStats -> InlineStats
combineInlineStats a b = MkInlineStats
  (a.callsInlined + b.callsInlined) (a.tailCallsInlined + b.tailCallsInlined)
  (a.armsPeeled + b.armsPeeled) (a.dispatchesFused + b.dispatchesFused)
  (a.specsCreated + b.specsCreated) (a.memosInlined + b.memosInlined)
  (a.cafsMemoized + b.cafsMemoized) (a.joinsSimplified + b.joinsSimplified)

public export Eq InlineStats where
  a == b = a.callsInlined == b.callsInlined && a.tailCallsInlined == b.tailCallsInlined
        && a.armsPeeled == b.armsPeeled && a.dispatchesFused == b.dispatchesFused
        && a.specsCreated == b.specsCreated && a.memosInlined == b.memosInlined
        && a.cafsMemoized == b.cafsMemoized && a.joinsSimplified == b.joinsSimplified

public export Show InlineStats where
  show s = "inline(calls=" ++ show s.callsInlined ++ ",tails=" ++ show s.tailCallsInlined
        ++ ",peels=" ++ show s.armsPeeled ++ ",fused=" ++ show s.dispatchesFused
        ++ ",specs=" ++ show s.specsCreated ++ ",memos=" ++ show s.memosInlined
        ++ ",cafs=" ++ show s.cafsMemoized ++ ",joins=" ++ show s.joinsSimplified ++ ")"

export
reachablePartitionST : (a -> FnGraph) -> Bound Functions -> List FnId -> List FnId -> STMap FnId s a -> ST s (List a, List FnId)
reachablePartitionST graph cap seeds order table = do
  res <- visitOnceCheckedST cap (filter (within cap) seeds) (\fn => case !(lookupST table fn) of
    Nothing => pure []
    Just f => do
      ns <- newSTVec 4
      targetsST (graph f).nodes (\callee => whenST (within cap callee) (ignore (pushSTVec ns callee)))
      toListSTVec ns)
  case res of
    Left _ => pure ([], order)
    Right live => do
      (kept, retired) <- foldListST (\(k, r), fn => do
        True <- memberVisited live fn | False => pure (k, fn :: r)
        pure (maybe k (\f => f :: k) !(lookupST table fn), r)) ([], []) order
      pure (reverse kept, reverse retired)

export
reachableST : (a -> FnGraph) -> Bound Functions -> List FnId -> List FnId -> STMap FnId s a -> ST s (List a)
reachableST graph cap seeds order table = map Builtin.fst (reachablePartitionST graph cap seeds order table)

export
retireDetachedFns : (Demands, FnId -> Bool, UIRModule) -> (List FnGraph, List FnId)
retireDetachedFns (owners, candidate, m) = runST (\s => do
  let seeds = map (.fnId) (filter (\f => not (candidate f.fnId && privateBoundary owners f.fnId)) m.fns)
  reachablePartitionST {s} id m.nextFn seeds (map (.fnId) m.fns) !(indexFnsST m))

export retireDetached : (Demands, FnId -> Bool, UIRModule) -> UIRModule
retireDetached args@(_, _, m) = { fns := Builtin.fst (retireDetachedFns args) } m
