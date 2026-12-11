-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Effect-gated reachability DCE, dense node/region compaction, and monotone
||| interprocedural caller-memory-write fixpoint (zero stringly-typed symbols).
module UOp.Pass.Dce

import Data.List
import UOp.Arena
import UOp.Effects
import UOp.ExtSym
import UOp.Op
import UOp.Props
import UOp.Types
import UOp.Wire

%default total

-- Memory-barrier classification via closed `Op` + `BuiltinSym` (ZERO strings!)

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

-- Interprocedural caller-memory-write summary (monotone fixpoint)

fnLocalWritesMem : FnGraph -> Bool
fnLocalWritesMem fg = any nodeIsMemoryBarrier fg.nodes

public export
computeFnWritesMem : List FnGraph -> List (String, Bool)
computeFnWritesMem fns =
  let init = map (\fg => (fg.fnName, fnLocalWritesMem fg)) fns
  in iter (S (length fns)) init
  where
    lkp : String -> List (String, Bool) -> Bool
    lkp _ [] = True
    lkp nm ((k, v) :: rest) = if nm == k then v else lkp nm rest

    callsWriter : List (String, Bool) -> FnGraph -> Bool
    callsWriter cur fg =
      any (\nd => case (nd.op, nd.arg) of
                    (OpCall,     ArgCall _ nm) => lkp nm cur
                    (OpTailCall, ArgCall _ nm) => lkp nm cur
                    _                          => False) fg.nodes

    iter : Nat -> List (String, Bool) -> List (String, Bool)
    iter Z cur = cur
    iter (S k) cur =
      let next = map (\fg => (fg.fnName, lkp fg.fnName cur || callsWriter cur fg)) fns
      in if next == cur then cur else iter k next

-- Effect-gated reachability DCE & dense ID compaction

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
  if hasAnyEff (nodeLocalEffects tenv fnEff nd) then True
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

addUniq : Eq a => a -> List a -> List a
addUniq x xs = if elem x xs then xs else x :: xs

addAllUniq : Eq a => List a -> List a -> List a
addAllUniq [] xs = xs
addAllUniq (y :: ys) xs = addAllUniq ys (addUniq y xs)

propagateLive : Nat -> TypeEnv -> (String -> Effects) -> (String -> Bool) -> FnGraph ->
                (List UOpId, List RegionId) -> (List UOpId, List RegionId)
propagateLive Z _ _ _ _ st = st
propagateLive (S fuel) tenv fnEff fnWrites fg (liveN, liveR) =
  let (liveN1, liveR1) = stepRegions fg.regions (liveN, liveR)
      (liveN2, liveR2) = stepNodes fg.nodes (liveN1, liveR1)
  in if length liveN2 == length liveN && length liveR2 == length liveR
       then (liveN2, liveR2)
       else propagateLive fuel tenv fnEff fnWrites fg (liveN2, liveR2)
  where
    stepStmts : List UOpId -> List RegionId -> List UOpId -> List UOpId
    stepStmts [] _ acc = acc
    stepStmts (s :: ss) lR acc =
      let acc1 = case lookupNode s fg.nodes of
                   Nothing => acc
                   Just nd =>
                     case (nd.op, nd.arg) of
                       (OpJoin, ArgRegion jr) => if elem jr lR then addUniq s acc else acc
                       (OpLoop, ArgRegion lr) => if elem lr lR then addUniq s acc else acc
                       _ => if isMustKeepStmt tenv fnEff fnWrites nd then addUniq s acc else acc
      in stepStmts ss lR acc1

    stepRegions : List RegionNode -> (List UOpId, List RegionId) -> (List UOpId, List RegionId)
    stepRegions [] acc = acc
    stepRegions (rn :: rns) (lN, lR) =
      if elem rn.rgnId lR
        then let lN1 = addUniq rn.term (addAllUniq rn.params lN)
                 lN2 = stepStmts rn.stmts lR lN1
             in stepRegions rns (lN2, lR)
        else stepRegions rns (lN, lR)

    stepNodes : List UOpNode -> (List UOpId, List RegionId) -> (List UOpId, List RegionId)
    stepNodes [] acc = acc
    stepNodes (nd :: nds) (lN, lR) =
      if elem nd.nodeId lN
        then let lN1 = addAllUniq nd.src lN
                 lR1 = addAllUniq (nodeRefRegions nd) lR
             in stepNodes nds (lN1, lR1)
        else stepNodes nds (lN, lR)

buildIdMap : Nat -> List Nat -> List (Nat, Nat)
buildIdMap _ [] = []
buildIdMap idx (k :: ks) = (k, idx) :: buildIdMap (S idx) ks

lookupMap : Nat -> List (Nat, Nat) -> Nat
lookupMap k [] = k
lookupMap k ((a, b) :: rest) = if k == a then b else lookupMap k rest

remapArgRegions : List (RegionId, RegionId) -> ArgPayload -> ArgPayload
remapArgRegions rm (ArgRegion r)        = ArgRegion (lookupMap r rm)
remapArgRegions rm (ArgJump r)          = ArgJump (lookupMap r rm)
remapArgRegions rm (ArgSwitch arms d)   = ArgSwitch (map (\(k, r) => (k, lookupMap r rm)) arms) (lookupMap d rm)
remapArgRegions rm (ArgWait r c)        = ArgWait (lookupMap r rm) (lookupMap c rm)
remapArgRegions rm (ArgLambda cid r)    = ArgLambda cid (lookupMap r rm)
remapArgRegions rm (ArgMemoDelay f r)   = ArgMemoDelay f (lookupMap r rm)
remapArgRegions rm (ArgArrayBuild k r)  = ArgArrayBuild k (lookupMap r rm)
remapArgRegions rm (ArgRange ax r)      = ArgRange ax (lookupMap r rm)
remapArgRegions rm (ArgReduce op r)     = ArgReduce op (lookupMap r rm)
remapArgRegions rm (ArgArrayUpdate r)   = ArgArrayUpdate (lookupMap r rm)
remapArgRegions _  other                = other

||| Remove unreachable/pure-dead nodes & regions and compact surviving IDs densely.
public export
dceAndCompactFn : TypeEnv -> (String -> Effects) -> (String -> Bool) -> FnGraph -> (FnGraph, Nat)
dceAndCompactFn tenv fnEff fnWrites fg =
  let fuel = S (length fg.nodes + length fg.regions)
      (liveN, liveR) = propagateLive fuel tenv fnEff fnWrites fg ([], [fg.root])
      keptNodes = filter (\n => elem n.nodeId liveN) fg.nodes
      keptRgns  = filter (\r => elem r.rgnId liveR) fg.regions
      nMap = buildIdMap 0 (map (.nodeId) keptNodes)
      rMap = buildIdMap 0 (map (.rgnId) keptRgns)
      newNodes = map (\n => MkUOpNode
                       (lookupMap n.nodeId nMap)
                       n.op n.flags n.ty
                       (lookupMap n.home rMap)
                       (map (\s => lookupMap s nMap) n.src)
                       (remapArgRegions rMap n.arg)) keptNodes
      newRgns  = map (\r => MkRegionNode
                       (lookupMap r.rgnId rMap)
                       (map (\p => lookupMap p rMap) r.parent)
                       r.kind
                       (map (\p => lookupMap p nMap) r.params)
                       (map (\s => lookupMap s nMap) (filter (\s => elem s liveN) r.stmts))
                       (lookupMap r.term nMap)) keptRgns
      dcedCnt  = minus (length fg.nodes) (length newNodes)
      fg' = MkFnGraph fg.fnName fg.params fg.retTy (lookupMap fg.root rMap) newNodes newRgns
  in (fg', dcedCnt)
