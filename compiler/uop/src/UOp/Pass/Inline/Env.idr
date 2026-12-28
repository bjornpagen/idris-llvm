-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pass accounting and the shared cleanup of detached definitions.
module UOp.Pass.Inline.Env

import Data.List
import Data.List.Quantifiers
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.Pass.Carrier
import UOp.Pass.Inline.Graph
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

public export
Eq InlineStats where
  a == b = a.callsInlined == b.callsInlined && a.tailCallsInlined == b.tailCallsInlined
        && a.armsPeeled == b.armsPeeled && a.dispatchesFused == b.dispatchesFused
        && a.specsCreated == b.specsCreated && a.memosInlined == b.memosInlined
        && a.cafsMemoized == b.cafsMemoized && a.joinsSimplified == b.joinsSimplified

public export
Show InlineStats where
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

public export
data FnPartition : (0 input, kept : List FnGraph) -> (0 retired : List FnId) -> Type where
  FPNil    : FnPartition [] [] []
  FPKeep   : (0 f : FnGraph) -> FnPartition fs ks rs -> FnPartition (f :: fs) (f :: ks) rs
  FPRetire : (0 f : FnGraph) -> FnPartition fs ks rs -> FnPartition (f :: fs) ks (f.fnId :: rs)

0 fnPartRevOnto : FnPartition xs ks rs -> FnPartition ys ksAcc rsAcc ->
                  FnPartition (reverseOnto ys xs) (reverseOnto ksAcc ks) (reverseOnto rsAcc rs)
fnPartRevOnto FPNil pAcc = pAcc
fnPartRevOnto (FPKeep f rest) pAcc = fnPartRevOnto rest (FPKeep f pAcc)
fnPartRevOnto (FPRetire f rest) pAcc = fnPartRevOnto rest (FPRetire f pAcc)

export
0 fnPartAllKeep : (0 fs : List FnGraph) -> FnPartition fs fs []
fnPartAllKeep [] = FPNil
fnPartAllKeep (f :: fs) = FPKeep f (fnPartAllKeep fs)

public export
record DetachedPartition (0 input : List FnGraph) where
  constructor MkDetachedPartition
  kept   : List FnGraph
  retired : List FnId
  0 part : FnPartition input kept retired

export
retireDetachedPartition : (owners : Demands) -> (candidate : FnId -> Bool) -> (m : UIRModule) ->
                          DetachedPartition m.fns
retireDetachedPartition owners candidate m = runST (\s => do
  let seeds = map (.fnId) (filter (\f => not (candidate f.fnId && privateBoundary owners f.fnId)) m.fns)
  table <- indexFnsST {s} m
  res <- visitOnceCheckedST m.nextFn (filter (within m.nextFn) seeds) (\fn => case !(lookupST table fn) of
    Nothing => pure []
    Just f => do
      ns <- newSTVec 4
      targetsST f.nodes (\callee => whenST (within m.nextFn callee) (ignore (pushSTVec ns callee)))
      toListSTVec ns)
  case res of
    Left _ => pure (MkDetachedPartition m.fns [] (fnPartAllKeep m.fns))
    Right live => go live m.fns [] [] [] FPNil Refl)
  where
    go : VisitedView FnId s -> (rem : List FnGraph) -> (0 doneRev : List FnGraph) ->
         (keptRev : List FnGraph) -> (retRev : List FnId) ->
         (0 pRev : FnPartition doneRev keptRev retRev) ->
         (0 eqRev : reverseOnto doneRev rem = reverse m.fns) ->
         ST s (DetachedPartition m.fns)
    go _ [] doneRev keptRev retRev pRev eqRev =
      let 0 eqInput : (reverse doneRev = m.fns)
          eqInput = trans (cong reverse eqRev) (reverseInvolutive m.fns)
      in pure (MkDetachedPartition (reverse keptRev) (reverse retRev)
                (replace {p = \xs => FnPartition xs (reverse keptRev) (reverse retRev)}
                         eqInput (fnPartRevOnto pRev FPNil)))
    go live (f :: fs) doneRev keptRev retRev pRev eqRev = do
      True <- memberVisited live f.fnId
        | False => go live fs (f :: doneRev) keptRev (f.fnId :: retRev) (FPRetire f pRev) eqRev
      go live fs (f :: doneRev) (f :: keptRev) retRev (FPKeep f pRev) eqRev

export
retireDetachedFns : (Demands, FnId -> Bool, UIRModule) -> (List FnGraph, List FnId)
retireDetachedFns (owners, candidate, m) =
  let res = retireDetachedPartition owners candidate m
  in (res.kept, res.retired)

export retireDetached : (Demands, FnId -> Bool, UIRModule) -> UIRModule
retireDetached args@(_, _, m) = { fns := Builtin.fst (retireDetachedFns args) } m
