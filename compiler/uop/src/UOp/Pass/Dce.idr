-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Effect-gated worklist-BFS reachability DCE, dense node/region compaction,
||| and early-stopping `SortedMap`-backed interprocedural effect & memory-write
||| fixpoints (100% total, zero stringly-typed symbols).
module UOp.Pass.Dce

import Data.List
import Data.Maybe
import Data.SortedMap
import Data.SortedSet
import UOp.Arena
import UOp.Effects
import UOp.ExtSym
import UOp.Op
import UOp.Props
import UOp.Types
import UOp.Wire

%default total

-- Fast O(1) local effect & memory-barrier classification via closed `BuiltinSym`

public export
extSymIsBarrier : Nat -> String -> Bool
extSymIsBarrier sid nm =
  case resolveBuiltinSym sid nm of
    Just bs =>
      let sym = builtinExtSym bs
      in sym.mem == MemWrite || sym.flags.writesRc
    Nothing => True

public export
nodeIsMemoryBarrier : UOpNode -> Bool
nodeIsMemoryBarrier nd =
  if opWritesMemory nd.op then True
  else case (nd.op, nd.arg) of
    (OpApply, _)                  => True
    (OpHole, ArgHole HoleFill)    => True
    (OpExtCall, ArgExtSym sid nm) => extSymIsBarrier sid nm
    _                             => False

||| O(1) local 5-bit effect row matching `UOp.Props.nodeLocalEffects`, resolving
||| `OpExtCall` via `resolveBuiltinSym` instead of linearly scanning `coreExtSyms`.
public export
fastNodeLocalEffects : TypeEnv -> (String -> Effects) -> UOpNode -> Effects
fastNodeLocalEffects tenv fnEff nd =
  case nd.op of
    OpGuard       => effCrash
    OpCrash       => effCrash
    OpLoop        => effDiverge
    OpWait        => effWait
    OpMemoForce   => joinEff effCrash effDiverge
    OpApply       => joinEff effIO (joinEff effCrash effDiverge)
    OpDrop        => if hasEffectfulDrop tenv nd.ty then effIO else pureEff
    OpCall        =>
      case nd.arg of
        ArgCall _ nm => fnEff nm
        _            => effIO
    OpTailCall    =>
      case nd.arg of
        ArgCall _ nm => fnEff nm
        _            => effIO
    OpExtCall     =>
      case nd.arg of
        ArgExtSym sid nm =>
          case resolveBuiltinSym sid nm of
            Just bs => (builtinExtSym bs).effects
            Nothing => MkEffects True True True True True
        _ => MkEffects True True True True True
    _             => pureEff

-- Pre-extracted per-function call-graph summary for O(E log F) monotone fixpoints

record FnCallSummary where
  constructor MkFnCallSummary
  fnName      : String
  localEff    : Effects
  localWrites : Bool
  callees     : List String

summarizeFn : TypeEnv -> FnGraph -> FnCallSummary
summarizeFn tenv fg =
  let (eff, wr, cs) = foldl step (pureEff, False, empty) fg.nodes
  in MkFnCallSummary fg.fnName eff wr (Prelude.toList cs)
  where
    step : (Effects, Bool, SortedSet String) -> UOpNode -> (Effects, Bool, SortedSet String)
    step (eff, wr, cs) nd =
      let wr' = wr || nodeIsMemoryBarrier nd
      in case (nd.op, nd.arg) of
           (OpCall,     ArgCall _ nm) => (eff, wr', insert nm cs)
           (OpTailCall, ArgCall _ nm) => (eff, wr', insert nm cs)
           _ => (joinEff eff (fastNodeLocalEffects tenv (\_ => pureEff) nd), wr', cs)

-- Early-stopping Knaster-Tarski interprocedural effect & memory-write summaries

||| Exact interprocedural 5-bit effect fixpoint in `SortedMap String Effects`,
||| pre-extracting call-graph edges once and stopping as soon as no entry changes.
public export
computeFnEffectsMap : TypeEnv -> List FnGraph -> SortedMap String Effects
computeFnEffectsMap tenv fns =
  let summaries = map (summarizeFn tenv) fns
      initMap   = foldl (\m, s => insert s.fnName s.localEff m) empty summaries
      maxSteps  = S (5 * length fns)
  in iter maxSteps summaries initMap
  where
    stepFn : SortedMap String Effects -> FnCallSummary -> (Bool, SortedMap String Effects) ->
             (Bool, SortedMap String Effects)
    stepFn prev s (chg, cur) =
      let oldE = fromMaybe pureEff (lookup s.fnName prev)
          newE = foldl (\acc, cn => joinEff acc (fromMaybe pureEff (lookup cn prev))) s.localEff s.callees
      in if newE == oldE
           then (chg, cur)
           else (True, insert s.fnName newE cur)

    iter : Nat -> List FnCallSummary -> SortedMap String Effects -> SortedMap String Effects
    iter Z _ cur = cur
    iter (S fuel) summaries cur =
      let (changed, next) = foldl (\st, s => stepFn cur s st) (False, cur) summaries
      in if changed then iter fuel summaries next else next

||| Exact interprocedural caller-memory-write fixpoint in `SortedMap String Bool`.
public export
computeFnWritesMemMap : List FnGraph -> SortedMap String Bool
computeFnWritesMemMap fns =
  let summaries = map (summarizeFn (MkTypeEnv [] [])) fns
      initMap   = foldl (\m, s => insert s.fnName s.localWrites m) empty summaries
  in iter (S (length fns)) summaries initMap
  where
    callsWriter : SortedMap String Bool -> List String -> Bool
    callsWriter prev [] = False
    callsWriter prev (cn :: rest) =
      fromMaybe True (lookup cn prev) || callsWriter prev rest

    stepFn : SortedMap String Bool -> FnCallSummary -> (Bool, SortedMap String Bool) ->
             (Bool, SortedMap String Bool)
    stepFn prev s (chg, cur) =
      let oldW = fromMaybe False (lookup s.fnName prev)
      in if oldW
           then (chg, cur)
           else if callsWriter prev s.callees
                  then (True, insert s.fnName True cur)
                  else (chg, cur)

    iter : Nat -> List FnCallSummary -> SortedMap String Bool -> SortedMap String Bool
    iter Z _ cur = cur
    iter (S fuel) summaries cur =
      let (changed, next) = foldl (\st, s => stepFn cur s st) (False, cur) summaries
      in if changed then iter fuel summaries next else next

public export
computeFnWritesMem : List FnGraph -> List (String, Bool)
computeFnWritesMem fns =
  let wm = computeFnWritesMemMap fns
  in map (\fg => (fg.fnName, fromMaybe True (lookup fg.fnName wm))) fns

-- Effect-gated reachability DCE & dense ID compaction (O((N + R) log(N + R)))

nodeRefRegions : UOpNode -> List RegionId
nodeRefRegions nd =
  case nd.arg of
    ArgRegion r        => [r]
    ArgJump r          => [r]
    ArgSwitch arms d   => d :: map Builtin.snd arms
    ArgWait r c        => [r, c]
    ArgLambda _ r      => [r]
    ArgMemoDelay _ r   => [r]
    ArgArrayBuild _ r  => [r]
    ArgRange _ r       => [r]
    ArgReduce _ r      => [r]
    ArgArrayUpdate r   => [r]
    _                  => []

hasAnyEff : Effects -> Bool
hasAnyEff e = e.io || e.crash || e.diverge || e.exit || e.wait

isMustKeepStmt : TypeEnv -> (String -> Effects) -> (String -> Bool) -> UOpNode -> Bool
isMustKeepStmt tenv fnEff fnWrites nd =
  if hasAnyEff (fastNodeLocalEffects tenv fnEff nd) then True
  else case nd.op of
    OpStore      => True
    OpExchange   => True
    OpSwap       => True
    OpBarrier    => True
    OpStrWrite   => True
    OpDup        => True
    OpDrop       => True
    OpReset      => True
    OpReuse      => True
    OpHole       => True
    OpFrameOp    => True
    OpCall       =>
      case nd.arg of
        ArgCall _ nm => fnWrites nm
        _            => True
    OpExtCall    =>
      case nd.arg of
        ArgExtSym sid nm =>
          case resolveBuiltinSym sid nm of
            Just bs =>
              let sym = builtinExtSym bs
              in sym.mem == MemWrite || sym.flags.writesRc || hasAnyEff sym.effects
            Nothing => True
        _ => True
    OpArrayBuild  => True
    OpRange       => True
    OpReduce      => True
    OpArrayUpdate => True
    _             => False

buildIdMap : Nat -> List Nat -> SortedMap Nat Nat -> SortedMap Nat Nat
buildIdMap _ [] acc = acc
buildIdMap idx (k :: ks) acc = buildIdMap (S idx) ks (insert k idx acc)

lookupIdMap : Nat -> SortedMap Nat Nat -> Nat
lookupIdMap k m = fromMaybe k (lookup k m)

remapArgRegions : SortedMap RegionId RegionId -> ArgPayload -> ArgPayload
remapArgRegions rm (ArgRegion r)        = ArgRegion (lookupIdMap r rm)
remapArgRegions rm (ArgJump r)          = ArgJump (lookupIdMap r rm)
remapArgRegions rm (ArgSwitch arms d)   = ArgSwitch (map (\(k, r) => (k, lookupIdMap r rm)) arms) (lookupIdMap d rm)
remapArgRegions rm (ArgWait r c)        = ArgWait (lookupIdMap r rm) (lookupIdMap c rm)
remapArgRegions rm (ArgLambda cid r)    = ArgLambda cid (lookupIdMap r rm)
remapArgRegions rm (ArgMemoDelay f r)   = ArgMemoDelay f (lookupIdMap r rm)
remapArgRegions rm (ArgArrayBuild k r)  = ArgArrayBuild k (lookupIdMap r rm)
remapArgRegions rm (ArgRange ax r)      = ArgRange ax (lookupIdMap r rm)
remapArgRegions rm (ArgReduce op r)     = ArgReduce op (lookupIdMap r rm)
remapArgRegions rm (ArgArrayUpdate r)   = ArgArrayUpdate (lookupIdMap r rm)
remapArgRegions _  other                = other

||| Remove unreachable/pure-dead nodes & regions and compact surviving IDs densely.
||| Single-pass worklist BFS visits each live node and region at most once.
public export
dceAndCompactFn : TypeEnv -> (String -> Effects) -> (String -> Bool) -> FnGraph -> (FnGraph, Nat)
dceAndCompactFn tenv fnEff fnWrites fg =
  let nodeMap    = foldl (\m, nd => insert nd.nodeId nd m) (the (SortedMap UOpId UOpNode) empty) fg.nodes
      rgnMap     = foldl (\m, rn => insert rn.rgnId rn m) (the (SortedMap RegionId RegionNode) empty) fg.regions
      rgnDefStmt = foldl addDefStmt (the (SortedMap RegionId UOpId) empty) fg.nodes
      fuel       = S (length fg.nodes + length fg.regions)
      (initLR, initRQ) = enqueueRgn rgnMap fg.root (the (SortedSet RegionId) empty, [])
      (liveN, liveR)   = bfs fuel nodeMap rgnMap rgnDefStmt (the (SortedSet UOpId) empty) initLR [] initRQ
      keptNodes  = filter (\n => contains n.nodeId liveN) fg.nodes
      keptRgns   = filter (\r => contains r.rgnId liveR) fg.regions
      nMap       = buildIdMap 0 (map (.nodeId) keptNodes) empty
      rMap       = buildIdMap 0 (map (.rgnId) keptRgns) empty
      newNodes   = map (\n => MkUOpNode
                         (lookupIdMap n.nodeId nMap)
                         n.op n.flags n.ty
                         (lookupIdMap n.home rMap)
                         (map (\s => lookupIdMap s nMap) n.src)
                         (remapArgRegions rMap n.arg)) keptNodes
      newRgns    = map (\r => MkRegionNode
                         (lookupIdMap r.rgnId rMap)
                         (map (\p => lookupIdMap p rMap) r.parent)
                         r.kind
                         (map (\p => lookupIdMap p nMap) r.params)
                         (map (\s => lookupIdMap s nMap) (filter (\s => contains s liveN) r.stmts))
                         (lookupIdMap r.term nMap)) keptRgns
      dcedCnt    = minus (length fg.nodes) (length newNodes)
      fg'        = MkFnGraph fg.fnName fg.params fg.retTy (lookupIdMap fg.root rMap) newNodes newRgns
  in (fg', dcedCnt)
  where
    addDefStmt : SortedMap RegionId UOpId -> UOpNode -> SortedMap RegionId UOpId
    addDefStmt acc nd =
      case (nd.op, nd.arg) of
        (OpJoin, ArgRegion jr) => insert jr nd.nodeId acc
        (OpLoop, ArgRegion lr) => insert lr nd.nodeId acc
        _                      => acc

    enqueueNode : SortedMap UOpId UOpNode -> UOpId -> (SortedSet UOpId, List UOpId) ->
                  (SortedSet UOpId, List UOpId)
    enqueueNode nodeMap u st@(lN, nQ) =
      if contains u lN then st
      else case lookup u nodeMap of
             Just _  => (insert u lN, u :: nQ)
             Nothing => st

    enqueueNodes : SortedMap UOpId UOpNode -> List UOpId -> (SortedSet UOpId, List UOpId) ->
                   (SortedSet UOpId, List UOpId)
    enqueueNodes _ [] st = st
    enqueueNodes nodeMap (u :: us) st = enqueueNodes nodeMap us (enqueueNode nodeMap u st)

    enqueueRgn : SortedMap RegionId RegionNode -> RegionId -> (SortedSet RegionId, List RegionId) ->
                 (SortedSet RegionId, List RegionId)
    enqueueRgn rgnMap r st@(lR, rQ) =
      if contains r lR then st
      else case lookup r rgnMap of
             Just _  => (insert r lR, r :: rQ)
             Nothing => st

    enqueueRgns : SortedMap RegionId RegionNode -> List RegionId -> (SortedSet RegionId, List RegionId) ->
                  (SortedSet RegionId, List RegionId)
    enqueueRgns _ [] st = st
    enqueueRgns rgnMap (r :: rs) st = enqueueRgns rgnMap rs (enqueueRgn rgnMap r st)

    enqueueMustKeepStmts : SortedMap UOpId UOpNode -> List UOpId -> (SortedSet UOpId, List UOpId) ->
                           (SortedSet UOpId, List UOpId)
    enqueueMustKeepStmts _ [] st = st
    enqueueMustKeepStmts nodeMap (s :: ss) st =
      let st1 = case lookup s nodeMap of
                  Nothing => st
                  Just nd =>
                    case nd.op of
                      OpJoin => st
                      OpLoop => st
                      _      => if isMustKeepStmt tenv fnEff fnWrites nd
                                  then enqueueNode nodeMap s st
                                  else st
      in enqueueMustKeepStmts nodeMap ss st1

    bfs : Nat -> SortedMap UOpId UOpNode -> SortedMap RegionId RegionNode ->
          SortedMap RegionId UOpId -> SortedSet UOpId -> SortedSet RegionId ->
          List UOpId -> List RegionId -> (SortedSet UOpId, SortedSet RegionId)
    bfs Z _ _ _ lN lR _ _ = (lN, lR)
    bfs (S fuel) nodeMap rgnMap rgnDefStmt lN lR nQ (r :: rRest) =
      let (lN0, nQ0) = case lookup r rgnDefStmt of
                         Just defS => enqueueNode nodeMap defS (lN, nQ)
                         Nothing   => (lN, nQ)
          (lN1, nQ1) = case lookup r rgnMap of
                         Nothing => (lN0, nQ0)
                         Just rn =>
                           let st1 = enqueueNode nodeMap rn.term (enqueueNodes nodeMap rn.params (lN0, nQ0))
                           in enqueueMustKeepStmts nodeMap rn.stmts st1
      in bfs fuel nodeMap rgnMap rgnDefStmt lN1 lR nQ1 rRest
    bfs (S fuel) nodeMap rgnMap rgnDefStmt lN lR (u :: nRest) [] =
      case lookup u nodeMap of
        Nothing => bfs fuel nodeMap rgnMap rgnDefStmt lN lR nRest []
        Just nd =>
          let (lN1, nQ1) = enqueueNodes nodeMap nd.src (lN, nRest)
              (lR1, rQ1) = enqueueRgns rgnMap (nodeRefRegions nd) (lR, [])
          in bfs fuel nodeMap rgnMap rgnDefStmt lN1 lR1 nQ1 rQ1
    bfs _ _ _ _ lN lR [] [] = (lN, lR)
