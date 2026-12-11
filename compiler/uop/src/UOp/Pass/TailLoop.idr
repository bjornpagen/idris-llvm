-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Shared tail-pass primitives: `NF_MUST_TAIL` / `NF_TRMC_LOOP` flags,
||| call-graph multi-function SCC detection, trailing-gap safety checks,
||| state-loop wrapping (`wrapFnBodyInStateLoop` / `rewriteStateLoopExits`),
||| and self-recursive `OpTailCall` -> `OpLoop` + `OpJump` promotion.
module UOp.Pass.TailLoop

import Data.Bits
import Data.List
import Data.Maybe
import UOp.Arena
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Types
import UOp.Wire
import UOp.Pass.Borrow

%default total

-- Canonical UOpNode bit flags matching `core/UOp/Types.h`

public export
nfMustTail : Bits16
nfMustTail = 2

public export
nfTrmcLoop : Bits16
nfTrmcLoop = 8

public export
hasFlag : Bits16 -> Bits16 -> Bool
hasFlag fl bit = (fl .&. bit) /= 0

-- Basic flat arena helpers

public export
nextNodeIdT : FnGraph -> UOpId
nextNodeIdT fg = go 0 fg.nodes
  where
    go : Nat -> List UOpNode -> Nat
    go acc [] = acc
    go acc (n :: ns) = go (max acc (S n.nodeId)) ns

public export
nextRegionIdT : FnGraph -> RegionId
nextRegionIdT fg = go 0 fg.regions
  where
    go : Nat -> List RegionNode -> Nat
    go acc [] = acc
    go acc (r :: rs) = go (max acc (S r.rgnId)) rs

public export
appendFreshNode : Op -> Bits16 -> Ty -> RegionId -> List UOpId -> ArgPayload -> FnGraph -> (UOpId, FnGraph)
appendFreshNode op flags ty home srcs arg fg =
  let nid = nextNodeIdT fg
      nd  = MkUOpNode nid op flags ty home srcs arg
  in (nid, { nodes := fg.nodes ++ [nd] } fg)

public export
updateNodeT : UOpNode -> FnGraph -> FnGraph
updateNodeT nd fg = { nodes := go fg.nodes } fg
  where
    go : List UOpNode -> List UOpNode
    go [] = [nd]
    go (x :: xs) = if x.nodeId == nd.nodeId then nd :: xs else x :: go xs

public export
updateRegionT : RegionNode -> FnGraph -> FnGraph
updateRegionT rn fg = { regions := go fg.regions } fg
  where
    go : List RegionNode -> List RegionNode
    go [] = [rn]
    go (x :: xs) = if x.rgnId == rn.rgnId then rn :: xs else x :: go xs

public export
findStmtIdx : RegionNode -> UOpId -> Maybe Nat
findStmtIdx rn u = go 0 rn.stmts
  where
    go : Nat -> List UOpId -> Maybe Nat
    go _ [] = Nothing
    go idx (s :: ss) = if s == u then Just idx else go (S idx) ss

public export
removeAtIdx : Nat -> List a -> List a
removeAtIdx _ [] = []
removeAtIdx Z (_ :: xs) = xs
removeAtIdx (S k) (x :: xs) = x :: removeAtIdx k xs

public export
replaceAtIdx : Nat -> a -> List a -> List a
replaceAtIdx _ _ [] = []
replaceAtIdx Z v (_ :: xs) = v :: xs
replaceAtIdx (S k) v (x :: xs) = x :: replaceAtIdx k v xs

public export
insertAfterIdx : Nat -> a -> List a -> List a
insertAfterIdx _ v [] = [v]
insertAfterIdx Z v (x :: xs) = x :: v :: xs
insertAfterIdx (S k) v (x :: xs) = x :: insertAfterIdx k v xs

public export
dropPrefixN : Nat -> List a -> List a
dropPrefixN Z xs = xs
dropPrefixN _ [] = []
dropPrefixN (S k) (_ :: xs) = dropPrefixN k xs

public export
isValueSubRegionKind : RegionKind -> Bool
isValueSubRegionKind RgnLambda     = True
isValueSubRegionKind RgnMemo       = True
isValueSubRegionKind RgnArrayBody  = True
isValueSubRegionKind RgnRangeBody  = True
isValueSubRegionKind RgnReduceBody = True
isValueSubRegionKind RgnUpdateBody = True
isValueSubRegionKind _             = False

||| True iff returning from `rgnId` returns from the enclosing function (not a
||| value-producing sub-region such as `RgnLambda`, `RgnMemo`, or `RgnRangeBody`).
public export
isFnReturningRegion : FnGraph -> RegionId -> Bool
isFnReturningRegion fg rgnId = go (S (length fg.regions)) rgnId
  where
    go : Nat -> RegionId -> Bool
    go Z _ = False
    go (S fuel) cur =
      case lookupRegion cur fg.regions of
        Nothing => False
        Just rn =>
          if isValueSubRegionKind rn.kind then False
          else case rn.parent of
            Nothing => True
            Just p  => go fuel p

-- Exact use-count table & dense node compaction (preserving RegionIds)

incUse : UOpId -> List (UOpId, Nat) -> List (UOpId, Nat)
incUse k [] = [(k, 1)]
incUse k ((k', n) :: rest) = if k == k' then (k', S n) :: rest else (k', n) :: incUse k rest

public export
countNodeUses : FnGraph -> List (UOpId, Nat)
countNodeUses fg = foldl (\acc, nd => foldl (\a, s => incUse s a) acc nd.src) [] fg.nodes

public export
useCountOf : UOpId -> List (UOpId, Nat) -> Nat
useCountOf _ [] = 0
useCountOf u ((k, n) :: rest) = if u == k then n else useCountOf u rest

buildCompactMap : Nat -> List UOpNode -> List (UOpId, UOpId)
buildCompactMap _ [] = []
buildCompactMap idx (n :: ns) = (n.nodeId, idx) :: buildCompactMap (S idx) ns

remapUOp : List (UOpId, UOpId) -> UOpId -> UOpId
remapUOp [] u = u
remapUOp ((old, new) :: rest) u = if u == old then new else remapUOp rest u

public export
compactRemovedNodes : List UOpId -> FnGraph -> FnGraph
compactRemovedNodes removed fg =
  let kept  = filter (\n => not (elem n.nodeId removed)) fg.nodes
      idMap = buildCompactMap 0 kept
      nodes' = map (\n => { nodeId := remapUOp idMap n.nodeId
                          , src    := map (remapUOp idMap) n.src } n) kept
      rgns'  = map (\r => { params := map (remapUOp idMap) r.params
                          , stmts  := map (remapUOp idMap) (filter (\s => not (elem s removed)) r.stmts)
                          , term   := remapUOp idMap r.term } r) fg.regions
  in { nodes := nodes', regions := rgns' } fg

-- Trailing-gap reordering safety checks (for TRMC & AccumLoop)

public export
collectUnsafeDropTargets : FnGraph -> UOpNode -> List UOpId
collectUnsafeDropTargets fg callNd =
  let (unsafe0, work0) = seed 0 callNd.src [] []
  in expand (S (length fg.nodes)) work0 unsafe0
  where
    mark : UOpId -> Bool -> (List UOpId, List UOpId) -> (List UOpId, List UOpId)
    mark u trace (uns, wrk) =
      if elem u uns then (uns, wrk)
      else (u :: uns, if trace then u :: wrk else wrk)

    isBorrowParam : Nat -> Bool
    isBorrowParam idx = go idx fg.params
      where
        go : Nat -> List (Ty, OwnershipMode) -> Bool
        go _ [] = False
        go Z ((_, Borrow) :: _) = True
        go Z _ = False
        go (S k) (_ :: ps) = go k ps

    seed : Nat -> List UOpId -> List UOpId -> List UOpId -> (List UOpId, List UOpId)
    seed _ [] uns wrk = (uns, wrk)
    seed idx (s :: ss) uns wrk =
      let (uns1, wrk1) = mark s (isBorrowParam idx) (uns, wrk)
      in seed (S idx) ss uns1 wrk1

    expand : Nat -> List UOpId -> List UOpId -> List UOpId
    expand _ [] uns = uns
    expand Z _ uns = uns
    expand (S fuel) (cur :: work) uns =
      case lookupNode cur fg.nodes of
        Nothing => expand fuel work uns
        Just nd =>
          case (nd.op, nd.src) of
            (OpField,      s :: _)    => let (u1, w1) = mark s True (uns, work) in expand fuel w1 u1
            (OpLoad,       s :: _)    => let (u1, w1) = mark s True (uns, work) in expand fuel w1 u1
            (OpArrayIndex, s :: _)    => let (u1, w1) = mark s True (uns, work) in expand fuel w1 u1
            (OpArrayView,  s :: _)    => let (u1, w1) = mark s True (uns, work) in expand fuel w1 u1
            (OpGuard,      s :: _)    => let (u1, w1) = mark s True (uns, work) in expand fuel w1 u1
            (OpWhere,      [_, t, f]) => let (u1, w1) = mark t True (uns, work)
                                             (u2, w2) = mark f True (u1, w1)
                                         in expand fuel w2 u2
            _ => expand fuel work uns

public export
isSafeReorderedStmt : Maybe UOpNode -> List UOpId -> Bool
isSafeReorderedStmt Nothing _ = False
isSafeReorderedStmt (Just mid) unsafeDrops =
  if not (opMayHaveEffect mid.op) || mid.op == OpDup || mid.op == OpCon || mid.op == OpReuse
    then True
    else case (mid.op, mid.src) of
      (OpDrop,  [x]) => not (elem x unsafeDrops)
      (OpReset, [x]) => not (elem x unsafeDrops)
      _              => False

public export
hasCleanTrailingGap : FnGraph -> RegionNode -> Nat -> UOpId -> (UOpId -> Bool) -> Bool
hasCleanTrailingGap fg rn callStmtIdx callId skipPred =
  case lookupNode callId fg.nodes of
    Nothing     => False
    Just callNd =>
      let unsafe = collectUnsafeDropTargets fg callNd
          trailing = dropPrefixN (S callStmtIdx) rn.stmts
      in all (\sid => skipPred sid || isSafeReorderedStmt (lookupNode sid fg.nodes) unsafe) trailing

public export
hasLoopBlockingOps : FnGraph -> Bool
hasLoopBlockingOps fg =
  any (\nd => hasFlag nd.flags nfTrmcLoop
           || nd.op == OpLoop || nd.op == OpJoin || nd.op == OpWait || nd.op == OpHole) fg.nodes

-- State-loop wrapping shared by TRMC & AccumLoop

public export
record StateLoopInfo where
  constructor MkStateLoopInfo
  newRootR    : RegionId
  loopR       : RegionId
  initStateId : UOpId
  loopStateId : UOpId

public export
wrapFnBodyInStateLoop : Ty -> OwnershipMode -> Op -> ArgPayload -> Bool -> FnGraph ->
                        (StateLoopInfo, FnGraph)
wrapFnBodyInStateLoop stateTy stateMode initOp initArg addInitStmt fg0 =
  let loopR    = fg0.root
      newRootR = nextRegionIdT fg0
      (initStateId, fg1) = appendFreshNode initOp 0 stateTy newRootR [] initArg fg0
      (entryParams, fg2) = allocEntryParams newRootR 0 fg1.params fg1
      initArgs = initStateId :: entryParams
      (loopOpId, fg3) = appendFreshNode OpLoop nfTrmcLoop TUnit newRootR initArgs (ArgRegion loopR) fg2
      (jumpId,   fg4) = appendFreshNode OpJump 0          TUnit newRootR initArgs (ArgJump loopR)   fg3
      entryStmts = if addInitStmt then [initStateId, loopOpId] else [loopOpId]
      entryRn = MkRegionNode newRootR Nothing RgnFnBody entryParams entryStmts jumpId
      (loopStateId, fg5) = appendFreshNode OpParam 0 stateTy loopR [] (ArgParamSlot 0 stateMode) fg4
      fg6 = case lookupRegion loopR fg5.regions of
              Nothing     => fg5
              Just loopRn =>
                let fgShifted = shiftParamSlots 1 loopRn.params fg5
                    loopRn'   = { parent := Just newRootR
                                , kind   := RgnLoop
                                , params := loopStateId :: loopRn.params } loopRn
                in updateRegionT loopRn' fgShifted
      fg7 = { regions := fg6.regions ++ [entryRn], root := newRootR } fg6
  in (MkStateLoopInfo newRootR loopR initStateId loopStateId, fg7)
  where
    allocEntryParams : RegionId -> Nat -> List (Ty, OwnershipMode) -> FnGraph -> (List UOpId, FnGraph)
    allocEntryParams _ _ [] f = ([], f)
    allocEntryParams r idx ((ty, mode) :: ps) f =
      let (pid, f1) = appendFreshNode OpParam 0 ty r [] (ArgParamSlot idx mode) f
          (rest, f2) = allocEntryParams r (S idx) ps f1
      in (pid :: rest, f2)

    shiftParamSlots : Nat -> List UOpId -> FnGraph -> FnGraph
    shiftParamSlots _ [] f = f
    shiftParamSlots idx (pid :: ps) f =
      let f1 = case lookupNode pid f.nodes of
                 Just pn => case pn.arg of
                   ArgParamSlot _ m => updateNodeT ({ arg := ArgParamSlot idx m } pn) f
                   _                => f
                 Nothing => f
      in shiftParamSlots (S idx) ps f1

public export
rewriteTermToJump : UOpId -> UOpId -> List UOpId -> RegionId -> FnGraph -> FnGraph
rewriteTermToJump termId stateVal args loopR fg =
  case lookupNode termId fg.nodes of
    Nothing => fg
    Just tn =>
      updateNodeT ({ op := OpJump, ty := TUnit, flags := 0
                   , src := stateVal :: args, arg := ArgJump loopR } tn) fg

public export
rewriteStateLoopExits : StateLoopInfo -> (RegionId -> Bool) ->
                        (RegionId -> UOpId -> Bool -> FnGraph -> (UOpId, FnGraph)) ->
                        FnGraph -> FnGraph
rewriteStateLoopExits lp skipRgn finishVal fg0 =
  let rgnIds = map (.rgnId) fg0.regions
  in foldl stepRgn fg0 rgnIds
  where
    stepRgn : FnGraph -> RegionId -> FnGraph
    stepRgn fg rid =
      if rid == lp.newRootR || skipRgn rid || not (isFnReturningRegion fg rid) then fg
      else case lookupRegion rid fg.regions of
        Nothing => fg
        Just rn =>
          case lookupNode rn.term fg.nodes of
            Nothing => fg
            Just tc =>
              case (tc.op, tc.src, tc.arg) of
                (OpReturn, [v], _) =>
                  let (resId, fg1) = finishVal rid v False fg
                  in case lookupNode rn.term fg1.nodes of
                       Just tn => updateNodeT ({ src := [resId] } tn) fg1
                       Nothing => fg1
                (OpTailCall, tcSrc, ArgCall cid nm) =>
                  if nm == fg.fnName && length tcSrc == length fg.params
                    then rewriteTermToJump rn.term lp.loopStateId tcSrc lp.loopR fg
                    else
                      let (callId, fg1) = appendFreshNode OpCall 0 fg.retTy rid tcSrc (ArgCall cid nm) fg
                          fg2 = case lookupRegion rid fg1.regions of
                                  Just rn1 => updateRegionT ({ stmts := rn1.stmts ++ [callId] } rn1) fg1
                                  Nothing  => fg1
                          (resId, fg3) = finishVal rid callId True fg2
                          retNd = MkUOpNode rn.term OpReturn 0 TUnit rid [resId] ArgNone
                      in updateNodeT retNd fg3
                _ => fg

-- Interprocedural call-graph SCC partitioning (shared by Tail & FrameCycles, 100% total)

gpuKernelFlagBit : Bits16
gpuKernelFlagBit = 4

public export
isGpuKernelFn : FnGraph -> Bool
isGpuKernelFn fg = any (\nd => hasFlag nd.flags gpuKernelFlagBit) fg.nodes

public export
record CallGraphInfo where
  constructor MkCallGraphInfo
  adj        : List (Nat, List Nat)
  nonTailAdj : List (Nat, List Nat)
  sccs       : List (List Nat)

public export
lookupNatAdj : Nat -> List (Nat, List Nat) -> List Nat
lookupNatAdj _ [] = []
lookupNatAdj k ((k', vs) :: rest) = if k == k' then vs else lookupNatAdj k rest

||| Enqueue-time deduplicated BFS returning every vertex reachable from `start`
||| via one or more directed edges in `adj`. Every vertex enters `seen` and
||| `work` at most once, so `S nFns` steps strictly suffice for any graph.
bfsReachFrom : Nat -> List (Nat, List Nat) -> Nat -> List Nat
bfsReachFrom bound adj start =
  let init0 = dedup (lookupNatAdj start adj) []
  in bfs bound init0 init0
  where
    dedup : List Nat -> List Nat -> List Nat
    dedup [] acc = acc
    dedup (x :: xs) acc = if elem x acc then dedup xs acc else dedup xs (x :: acc)

    enqueueNew : List Nat -> List Nat -> List Nat -> (List Nat, List Nat)
    enqueueNew [] seen work = (seen, work)
    enqueueNew (v :: vs) seen work =
      if elem v seen then enqueueNew vs seen work
      else enqueueNew vs (v :: seen) (v :: work)

    bfs : Nat -> List Nat -> List Nat -> List Nat
    bfs _ [] seen = seen
    bfs Z _  seen = seen
    bfs (S fuel) (cur :: work) seen =
      let (seen1, work1) = enqueueNew (lookupNatAdj cur adj) seen work
      in bfs fuel work1 seen1

findFnIdxByNameT : String -> Nat -> List FnGraph -> Maybe Nat
findFnIdxByNameT _ _ [] = Nothing
findFnIdxByNameT nm idx (f :: fs) = if f.fnName == nm then Just idx else findFnIdxByNameT nm (S idx) fs

partitionSccs : Nat -> List (Nat, List Nat) -> List Nat -> List (List Nat)
partitionSccs Z _ _ = []
partitionSccs _ _ [] = []
partitionSccs (S fuel) reachTbl (u :: rest) =
  let reachU = lookupNatAdj u reachTbl
      same   = filter (\v => elem v reachU && elem u (lookupNatAdj v reachTbl)) rest
      rem    = filter (\v => not (elem v same)) rest
  in (u :: same) :: partitionSccs fuel reachTbl rem

public export
computeCallGraphSccs : UIRModule -> CallGraphInfo
computeCallGraphSccs mod =
  let nFns = length mod.fns
      (aList, ntList) = buildEdges 0 mod.fns
      allIdxs = rangeN 0 nFns
      reachTbl = map (\u => (u, bfsReachFrom (S nFns) aList u)) allIdxs
      sccs = partitionSccs (S nFns) reachTbl allIdxs
  in MkCallGraphInfo aList ntList sccs
  where
    rangeN : Nat -> Nat -> List Nat
    rangeN _ Z = []
    rangeN cur (S k) = cur :: rangeN (S cur) k

    addU : Nat -> List Nat -> List Nat
    addU x xs = if elem x xs then xs else x :: xs

    collectFnEdges : FnGraph -> (List Nat, List Nat)
    collectFnEdges fg =
      if fg.fnName == "idris_main" || isGpuKernelFn fg then ([], [])
      else foldl stepNd ([], []) fg.nodes
      where
        stepNd : (List Nat, List Nat) -> UOpNode -> (List Nat, List Nat)
        stepNd (a, nt) nd =
          if not (isFnReturningRegion fg nd.home) then (a, nt)
          else case (nd.op, nd.arg) of
            (OpCall, ArgCall _ nm) =>
              case findFnIdxByNameT nm 0 mod.fns of
                Just v  => (addU v a, addU v nt)
                Nothing => (a, nt)
            (OpTailCall, ArgCall _ nm) =>
              case findFnIdxByNameT nm 0 mod.fns of
                Just v  => (addU v a, nt)
                Nothing => (a, nt)
            _ => (a, nt)

    buildEdges : Nat -> List FnGraph -> (List (Nat, List Nat), List (Nat, List Nat))
    buildEdges _ [] = ([], [])
    buildEdges idx (fg :: rest) =
      let (a, nt) = collectFnEdges fg
          (aR, ntR) = buildEdges (S idx) rest
      in ((idx, a) :: aR, (idx, nt) :: ntR)

public export
sccHasIntraNonTail : CallGraphInfo -> List Nat -> Bool
sccHasIntraNonTail info scc =
  any (\u => any (\v => elem v scc) (lookupNatAdj u info.nonTailAdj)) scc

||| Names of functions belonging to a multi-function mutually recursive SCC
||| containing at least one intra-SCC non-tail call (matching `FrameCycles.cpp`).
public export
computeMultiFnSccNames : UIRModule -> List String
computeMultiFnSccNames mod =
  let info = computeCallGraphSccs mod
      multiIdxs = concatMap (\scc => if length scc > 1 && sccHasIntraNonTail info scc then scc else []) info.sccs
  in collectNames 0 mod.fns multiIdxs
  where
    collectNames : Nat -> List FnGraph -> List Nat -> List String
    collectNames _ [] _ = []
    collectNames idx (fg :: rest) idxs =
      if elem idx idxs
        then fg.fnName :: collectNames (S idx) rest idxs
        else collectNames (S idx) rest idxs

-- Pure self-recursive `OpTailCall` -> `OpLoop` + `OpJump` promotion

hasNonTailSelfCall : FnGraph -> Bool
hasNonTailSelfCall fg =
  any (\nd => case (nd.op, nd.arg) of
                (OpCall, ArgCall _ nm) => nm == fg.fnName && isFnReturningRegion fg nd.home
                _ => False) fg.nodes

public export
lowerSelfTailLoopInFn : FnGraph -> Maybe FnGraph
lowerSelfTailLoopInFn fg0 =
  if isNil fg0.nodes || isNil fg0.regions || hasLoopBlockingOps fg0 || hasNonTailSelfCall fg0 then Nothing
  else
    let selfTailRgns = filter isSelfTailRgn fg0.regions
    in if isNil selfTailRgns then Nothing
       else
         let loopR    = fg0.root
             newRootR = nextRegionIdT fg0
             (entryParams, fg1) = allocParams newRootR 0 fg0.params fg0
             (loopOpId, fg2) = appendFreshNode OpLoop nfTrmcLoop TUnit newRootR entryParams (ArgRegion loopR) fg1
             (jumpId,   fg3) = appendFreshNode OpJump 0          TUnit newRootR entryParams (ArgJump loopR)   fg2
             entryRn = MkRegionNode newRootR Nothing RgnFnBody entryParams [loopOpId] jumpId
             fg4 = case lookupRegion loopR fg3.regions of
                     Nothing     => fg3
                     Just loopRn => updateRegionT ({ parent := Just newRootR, kind := RgnLoop } loopRn) fg3
             fg5 = { regions := fg4.regions ++ [entryRn], root := newRootR } fg4
             fg6 = foldl (rewriteSelfTail loopR) fg5 (map (.rgnId) selfTailRgns)
         in Just fg6
  where
    isSelfTailRgn : RegionNode -> Bool
    isSelfTailRgn rn =
      isFnReturningRegion fg0 rn.rgnId &&
      case lookupNode rn.term fg0.nodes of
        Just tn =>
          case (tn.op, tn.arg) of
            (OpTailCall, ArgCall _ nm) => nm == fg0.fnName && length tn.src == length fg0.params
            _ => False
        Nothing => False

    allocParams : RegionId -> Nat -> List (Ty, OwnershipMode) -> FnGraph -> (List UOpId, FnGraph)
    allocParams _ _ [] f = ([], f)
    allocParams r idx ((ty, mode) :: ps) f =
      let (pid, f1) = appendFreshNode OpParam 0 ty r [] (ArgParamSlot idx mode) f
          (rest, f2) = allocParams r (S idx) ps f1
      in (pid :: rest, f2)

    rewriteSelfTail : RegionId -> FnGraph -> RegionId -> FnGraph
    rewriteSelfTail loopR f rid =
      case lookupRegion rid f.regions of
        Nothing => f
        Just rn =>
          case lookupNode rn.term f.nodes of
            Just tn =>
              updateNodeT ({ op := OpJump, ty := TUnit, flags := 0, arg := ArgJump loopR } tn) f
            Nothing => f
