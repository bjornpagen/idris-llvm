-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Exact Perceus DUP/DROP insertion, FBIP Reset+Reuse pairing (same-region and
||| cross-region switch-arm trees using `UOp.Pass.Layout`), and top-level
||| `runMemoryPass` orchestration.
module UOp.Pass.Perceus

import Data.Bits
import Data.List
import Data.Maybe
import Data.String
import UOp.Arena
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Types
import UOp.Wire
import UOp.Pass.Layout
import public UOp.Pass.Borrow
import public UOp.Pass.PerceusLive

%default total

-- Memory pass statistics

public export
record MemoryStats where
  constructor MkMemoryStats
  borrowParams   : Nat
  dupsInserted   : Nat
  dropsInserted  : Nat
  resetsInserted : Nat
  reusesPaired   : Nat

public export
Eq MemoryStats where
  a == b = a.borrowParams   == b.borrowParams
        && a.dupsInserted   == b.dupsInserted
        && a.dropsInserted  == b.dropsInserted
        && a.resetsInserted == b.resetsInserted
        && a.reusesPaired   == b.reusesPaired

public export
Show MemoryStats where
  show s = "MemoryStats{borrow=" ++ show s.borrowParams
        ++ ", dups=" ++ show s.dupsInserted
        ++ ", drops=" ++ show s.dropsInserted
        ++ ", resets=" ++ show s.resetsInserted
        ++ ", reuses=" ++ show s.reusesPaired ++ "}"

public export
zeroMemoryStats : MemoryStats
zeroMemoryStats = MkMemoryStats 0 0 0 0 0

-- Small flat helpers for FnGraph mutation

nextNodeId : FnGraph -> UOpId
nextNodeId fg = go 0 fg.nodes
  where
    go : Nat -> List UOpNode -> Nat
    go acc [] = acc
    go acc (n :: ns) = go (max acc (S n.nodeId)) ns

appendNodeFn : Op -> Bits16 -> Ty -> RegionId -> List UOpId -> ArgPayload -> FnGraph -> (UOpId, FnGraph)
appendNodeFn op flags ty home srcs arg fg =
  let nid = nextNodeId fg
      nd  = MkUOpNode nid op flags ty home srcs arg
  in (nid, { nodes := fg.nodes ++ [nd] } fg)

updateNodeFn : UOpNode -> FnGraph -> FnGraph
updateNodeFn nd fg = { nodes := go fg.nodes } fg
  where
    go : List UOpNode -> List UOpNode
    go [] = [nd]
    go (x :: xs) = if x.nodeId == nd.nodeId then nd :: xs else x :: go xs

updateRegionFn : RegionNode -> FnGraph -> FnGraph
updateRegionFn rn fg = { regions := go fg.regions } fg
  where
    go : List RegionNode -> List RegionNode
    go [] = [rn]
    go (x :: xs) = if x.rgnId == rn.rgnId then rn :: xs else x :: go xs

countMultiplicities : List UOpId -> List (UOpId, Nat)
countMultiplicities [] = []
countMultiplicities (u :: us) = inc u (countMultiplicities us)
  where
    inc : UOpId -> List (UOpId, Nat) -> List (UOpId, Nat)
    inc k [] = [(k, 1)]
    inc k ((k', n) :: rest) = if k == k' then (k', S n) :: rest else (k', n) :: inc k rest

-- 1. Exact Perceus DUP/DROP insertion for a single ownership scope

record PState where
  constructor MkPState
  fg           : FnGraph
  stats        : MemoryStats
  ownedAtEntry : List (RegionId, List UOpId)
  hasEntry     : List RegionId
  queued       : List RegionId
  queue        : List RegionId

lookupEntryOwned : RegionId -> List (RegionId, List UOpId) -> List UOpId
lookupEntryOwned _ [] = []
lookupEntryOwned r ((k, vs) :: rest) = if r == k then vs else lookupEntryOwned r rest

setEntryOwned : RegionId -> List UOpId -> List (RegionId, List UOpId) -> List (RegionId, List UOpId)
setEntryOwned r vs [] = [(r, vs)]
setEntryOwned r vs ((k, old) :: rest) =
  if r == k then (r, vs) :: rest else (k, old) :: setEntryOwned r vs rest

enqueueChildP : PerceusScope -> RegionId -> List UOpId -> Bool -> PState -> PState
enqueueChildP sc childR ownedOut maskLive pst =
  if not (elem childR sc.scopeRgns) then pst
  else
    let pst1 = if elem childR pst.hasEntry then pst
               else let entry = if maskLive then setInter ownedOut (scopeLiveIn sc childR) else ownedOut
                    in { ownedAtEntry := setEntryOwned childR entry pst.ownedAtEntry
                       , hasEntry     := childR :: pst.hasEntry } pst
    in if elem childR pst1.queued then pst1
       else { queued := childR :: pst1.queued, queue := pst1.queue ++ [childR] } pst1

emitDupP : RegionId -> UOpId -> List UOpId -> PState -> (List UOpId, PState)
emitDupP home val out pst =
  case lookupNode val pst.fg.nodes of
    Nothing => (out, pst)
    Just vn =>
      if isStrictlyLinearTy vn.ty then (out, pst)
      else let (nid, fg1) = appendNodeFn OpDup 0 TUnit home [val] ArgNone pst.fg
               st1 = { fg := fg1, stats := { dupsInserted := S pst.stats.dupsInserted } pst.stats } pst
           in (out ++ [nid], st1)

emitDupN : Nat -> RegionId -> UOpId -> List UOpId -> PState -> (List UOpId, PState)
emitDupN Z _ _ out pst = (out, pst)
emitDupN (S k) home val out pst =
  let (out1, pst1) = emitDupP home val out pst
  in emitDupN k home val out1 pst1

emitDropP : RegionId -> UOpId -> List UOpId -> PState -> (List UOpId, PState)
emitDropP home val out pst =
  case lookupNode val pst.fg.nodes of
    Nothing => (out, pst)
    Just vn =>
      let (nid, fg1) = appendNodeFn OpDrop 0 TUnit home [val] (ArgDrop (dropKindForTy vn.ty)) pst.fg
          st1 = { fg := fg1, stats := { dropsInserted := S pst.stats.dropsInserted } pst.stats } pst
      in (out ++ [nid], st1)

dropDeadP : RegionId -> List UOpId -> List UOpId -> List UOpId -> List UOpId -> PState ->
            (List UOpId, List UOpId, PState)
dropDeadP home owned keepA keepB out pst = go owned [] out pst
  where
    go : List UOpId -> List UOpId -> List UOpId -> PState -> (List UOpId, List UOpId, PState)
    go [] keptAcc o p = (reverse keptAcc, o, p)
    go (v :: vs) keptAcc o p =
      if elem v keepA || elem v keepB
        then go vs (v :: keptAcc) o p
        else let (o1, p1) = emitDropP home v o p
             in go vs keptAcc o1 p1

consumeOperandsP : PerceusScope -> RegionId -> OperandRoles -> List UOpId ->
                   List UOpId -> List UOpId -> PState -> (List UOpId, List UOpId, PState)
consumeOperandsP sc home roles keepMask owned0 out0 pst0 =
  go (countMultiplicities roles.consumed) owned0 out0 pst0
  where
    go : List (UOpId, Nat) -> List UOpId -> List UOpId -> PState -> (List UOpId, List UOpId, PState)
    go [] ow o p = (ow, o, p)
    go ((u, cnt) :: rest) ow o p =
      case scopeOwnKind sc u of
        VOOwned =>
          if elem u ow
            then let keep = elem u keepMask || elem u roles.borrowed
                     dups = if keep then cnt else minus cnt 1
                     (o1, p1) = emitDupN dups home u o p
                     ow1 = if keep then ow else setRemove u ow
                 in go rest ow1 o1 p1
            else go rest ow o p
        VOBorrowed =>
          let (o1, p1) = emitDupN cnt home u o p
          in go rest ow o1 p1
        VOBorrowedView =>
          let (o1, p1) = emitDupN cnt home u o p
          in go rest ow o1 p1
        VOUnmanaged => go rest ow o p

-- Compute `(liveAtStart, zip origStmts liveAfterStmt)` backward across a region

computeStmtLives : UIRModule -> FnGraph -> LayoutTable -> PerceusScope -> RegionNode ->
                   (List UOpId, List (UOpId, List UOpId))
computeStmtLives mod fg layouts sc rn =
  let liveTerm = computeTermLive mod fg layouts sc rn
  in go (reverse rn.stmts) liveTerm []
  where
    go : List UOpId -> List UOpId -> List (UOpId, List UOpId) ->
         (List UOpId, List (UOpId, List UOpId))
    go [] curLive acc = (curLive, acc)
    go (s :: revRest) curLive acc =
      let prevLive = stepBackwardStmt mod fg layouts sc s curLive
      in go revRest prevLive ((s, curLive) :: acc)

bindRegionParamsP : PerceusScope -> RegionId -> List UOpId -> List UOpId ->
                    List UOpId -> List UOpId -> PState -> (List UOpId, List UOpId, PState)
bindRegionParamsP _ _ _ [] owned out pst = (owned, out, pst)
bindRegionParamsP sc r liveAtStart (p :: ps) owned out pst =
  if scopeOwnKind sc p == VOOwned
    then if not (elem p liveAtStart)
           then let (out1, pst1) = emitDropP r p out pst
                in bindRegionParamsP sc r liveAtStart ps owned out1 pst1
           else bindRegionParamsP sc r liveAtStart ps (setAdd p owned) out pst
    else bindRegionParamsP sc r liveAtStart ps owned out pst

processStmtsP : UIRModule -> LayoutTable -> PerceusScope -> RegionId ->
                List (UOpId, List UOpId) -> List UOpId -> List UOpId -> PState ->
                (List UOpId, List UOpId, PState)
processStmtsP _ _ _ _ [] owned out pst = (owned, out, pst)
processStmtsP mod layouts sc r ((sid, liveAfter) :: rest) owned out pst =
  case lookupNode sid pst.fg.nodes of
    Nothing => processStmtsP mod layouts sc r rest owned out pst
    Just sCopy =>
      let childBody = case (sCopy.op, sCopy.arg) of
                        (OpArrayBuild, ArgArrayBuild _ bR) => Just bR
                        (OpRange,      ArgRange _ bR)      => Just bR
                        (OpReduce,     ArgReduce _ bR)     => Just bR
                        _                                  => Nothing
          pst1 = case childBody of
                   Just bR => enqueueChildP sc bR [] False pst
                   Nothing => pst
          roles = classifyNodeOperands mod pst1.fg layouts sc.scheduled sCopy
          need0 = case childBody of
                    Just bR => unionChildMinusParams pst1.fg sc bR []
                    Nothing => []
          need1 = foldl (markLive sc) need0 roles.borrowed
          need2 = setUnion roles.consumed need1
          (owned1, out1, pst2) = consumeOperandsP sc r roles liveAfter owned out pst1
          (owned2, out2, pst3) = dropDeadP r owned1 liveAfter need2 out1 pst2
          out3 = out2 ++ [sid]
          (owned3, out4, pst4) =
            if scopeOwnKind sc sid == VOOwned
              then if elem sid sc.promotedFieldOwned
                     then if elem sid liveAfter
                            then let (o', p') = emitDupP r sid out3 pst3
                                 in (setAdd sid owned2, o', p')
                            else (owned2, out3, pst3)
                     else if not (elem sid liveAfter)
                            then let (o', p') = emitDropP r sid out3 pst3
                                 in (owned2, o', p')
                            else (setAdd sid owned2, out3, pst3)
              else (owned2, out3, pst3)
          (owned4, out5, pst5) = dropDeadP r owned3 liveAfter [] out4 pst4
      in processStmtsP mod layouts sc r rest owned4 out5 pst5

processRegionP : UIRModule -> LayoutTable -> PerceusScope -> RegionId -> PState -> PState
processRegionP mod layouts sc r pst =
  case lookupRegion r pst.fg.regions of
    Nothing => pst
    Just rn =>
      let (liveAtStart, stmtLives) = computeStmtLives mod pst.fg layouts sc rn
          owned0 = lookupEntryOwned r pst.ownedAtEntry
          (owned1, out1, pst1) =
            case rn.kind of
              RgnSwitchArm  => dropDeadP r owned0 (scopeLiveIn sc r) [] [] pst
              RgnWaitResume => dropDeadP r owned0 (scopeLiveIn sc r) [] [] pst
              RgnWaitCancel => dropDeadP r owned0 (scopeLiveIn sc r) [] [] pst
              _             => (owned0, [], pst)
          (owned2, out2, pst2) = bindRegionParamsP sc r liveAtStart rn.params owned1 out1 pst1
          (owned3, out3, pst3) = processStmtsP mod layouts sc r stmtLives owned2 out2 pst2
      in case lookupNode rn.term pst3.fg.nodes of
           Nothing => pst3
           Just termCopy =>
             let termRoles = classifyNodeOperands mod pst3.fg layouts sc.scheduled termCopy
             in case termCopy.op of
                  OpReturn =>
                    let (ow4, o4, p4) = consumeOperandsP sc r termRoles [] owned3 out3 pst3
                        (_, o5, p5)   = dropDeadP r ow4 [] [] o4 p4
                        rn' = { stmts := o5 } rn
                    in { fg := updateRegionFn rn' p5.fg } p5
                  OpTailCall =>
                    let borAtTail = foldl (markLive sc) [] termRoles.borrowed
                        demote    = any (\v => elem v borAtTail) owned3
                        (ow4, o4, p4) = consumeOperandsP sc r termRoles borAtTail owned3 out3 pst3
                    in if demote
                         then let (ow5, o5, p5) = dropDeadP r ow4 borAtTail [] o4 p4
                                  callNd = { op := OpCall, ty := p5.fg.retTy } termCopy
                                  fg1 = updateNodeFn callNd p5.fg
                                  o6  = o5 ++ [rn.term]
                                  (retId, fg2) = appendNodeFn OpReturn 0 TUnit r [rn.term] ArgNone fg1
                                  p6  = { fg := fg2 } p5
                                  (_, o7, p7) = dropDeadP r ow5 [] [] o6 p6
                                  rn' = { stmts := o7, term := retId } rn
                              in { fg := updateRegionFn rn' p7.fg } p7
                         else let (_, o5, p5) = dropDeadP r ow4 [] [] o4 p4
                                  rn' = { stmts := o5 } rn
                              in { fg := updateRegionFn rn' p5.fg } p5
                  OpSwitch =>
                    case termCopy.arg of
                      ArgSwitch arms defR =>
                        let children = defR :: map Builtin.snd arms
                            liveAny  = foldl (\acc, cr => if elem cr sc.scopeRgns
                                                            then setUnion (scopeLiveIn sc cr) acc
                                                            else acc) [] children
                            (ow4, o4, p4) = dropDeadP r owned3 liveAny [] out3 pst3
                            p5 = foldl (\st', cr => enqueueChildP sc cr ow4 False st') p4 children
                            rn' = { stmts := o4 } rn
                        in { fg := updateRegionFn rn' p5.fg } p5
                      _ => pst3
                  OpWait =>
                    case termCopy.arg of
                      ArgWait resR canR =>
                        let children = [resR, canR]
                            liveAny  = foldl (\acc, cr => if elem cr sc.scopeRgns
                                                            then setUnion (scopeLiveIn sc cr) acc
                                                            else acc) [] children
                            (ow4, o4, p4) = dropDeadP r owned3 liveAny [] out3 pst3
                            p5 = foldl (\st', cr => enqueueChildP sc cr ow4 False st') p4 children
                            rn' = { stmts := o4 } rn
                        in { fg := updateRegionFn rn' p5.fg } p5
                      _ => pst3
                  OpJump =>
                    case termCopy.arg of
                      ArgJump targetR =>
                        let keepAcross = unionChildMinusParams pst3.fg sc targetR []
                            (ow4, o4, p4) = consumeOperandsP sc r termRoles keepAcross owned3 out3 pst3
                            (ow5, o5, p5) = dropDeadP r ow4 keepAcross [] o4 p4
                            p6 = enqueueChildP sc targetR ow5 True p5
                            rn' = { stmts := o5 } rn
                        in { fg := updateRegionFn rn' p6.fg } p6
                      _ => pst3
                  _ =>
                    let rn' = { stmts := out3 } rn
                    in { fg := updateRegionFn rn' pst3.fg } pst3

runPerceusForScope : UIRModule -> FnGraph -> LayoutTable -> RegionId -> MemoryStats ->
                     (FnGraph, MemoryStats)
runPerceusForScope mod fg layouts scopeRoot stats0 =
  let sc = analyzePerceusScope mod fg layouts scopeRoot
      pst0 = MkPState fg stats0 [(scopeRoot, [])] [scopeRoot] [scopeRoot] [scopeRoot]
      pstFinal = drain sc (S (length sc.scopeRgns)) pst0
  in (pstFinal.fg, pstFinal.stats)
  where
    drain : PerceusScope -> Nat -> PState -> PState
    drain _ Z pst = pst
    drain sc (S k) pst =
      case pst.queue of
        [] => pst
        (r :: rest) =>
          let pst1 = processRegionP mod layouts sc r ({ queue := rest } pst)
          in drain sc k pst1

-- 2. FBIP Reset+Reuse pairing using `UOp.Pass.Layout` directly

findKnownCtorId : FnGraph -> RegionId -> UOpId -> LayoutTable -> Maybe Nat
findKnownCtorId fg walk valId layouts =
  case lookupNode valId fg.nodes of
    Nothing => Nothing
    Just vnd =>
      case vnd.ty of
        TSum sid =>
          case (vnd.op, vnd.arg) of
            (OpCon,   ArgCon _ cid _)   => Just cid
            (OpReuse, ArgReuse _ cid _) => Just cid
            _ =>
              case findSum sid layouts of
                Just si =>
                  if sumKind si == Single then Just 0
                  else walkAncestors (S (length fg.regions)) walk
                Nothing => walkAncestors (S (length fg.regions)) walk
        _ => Nothing
  where
    matchArmKey : RegionId -> List (Integer, RegionId) -> Maybe Nat
    matchArmKey _ [] = Nothing
    matchArmKey r ((k, tgt) :: rest) =
      if tgt == r && k >= 0 then Just (cast k) else matchArmKey r rest

    walkAncestors : Nat -> RegionId -> Maybe Nat
    walkAncestors Z _ = Nothing
    walkAncestors (S fuel) cur =
      case lookupRegion cur fg.regions of
        Nothing => Nothing
        Just rn =>
          let hit = case rn.parent of
                      Nothing => Nothing
                      Just pr => case lookupRegion pr fg.regions of
                        Nothing => Nothing
                        Just prn => case lookupNode prn.term fg.nodes of
                          Just pt => case (pt.op, pt.arg, pt.src) of
                            (OpSwitch, ArgSwitch arms _, [scId]) =>
                              case lookupNode scId fg.nodes of
                                Just sc => case (sc.op, sc.src) of
                                  (OpTag, [tVal]) =>
                                    if tVal == valId then matchArmKey rn.rgnId arms else Nothing
                                  _ => Nothing
                                Nothing => Nothing
                            _ => Nothing
                          Nothing => Nothing
          in case hit of
               Just cid => Just cid
               Nothing =>
                 case rn.parent of
                   Nothing => Nothing
                   Just p  => walkAncestors fuel p

canReuseCell : FnGraph -> RegionId -> UOpId -> UOpNode -> LayoutTable -> Bool
canReuseCell fg rgnId deadId conNd layouts =
  case (lookupNode deadId fg.nodes, conNd.op, conNd.arg) of
    (Just xNd, OpCon, ArgCon cSid cCid hmask) =>
      if hmask /= 0 || isStaticCellFlag conNd.flags || xNd.op == OpConst || isStaticCellFlag xNd.flags
        then False
        else case xNd.ty of
          TSum xSid =>
            case (findSum xSid layouts, findSum cSid layouts) of
              (Just xSum, Just cSum) =>
                case findCtor cCid cSum of
                  Nothing => False
                  Just cCtor =>
                    if xSum.maxCellBytes == 0 || ctorIsAtom cCtor || ctorTotalBytes cCtor < 8
                      then False
                      else case findKnownCtorId fg rgnId deadId layouts of
                        Just knownCid =>
                          case findCtor knownCid xSum of
                            Just xCtor => not (ctorIsAtom xCtor) && ctorTotalBytes xCtor == ctorTotalBytes cCtor
                            Nothing    => False
                        Nothing =>
                          let nonAtoms = filter (\cl => not (ctorIsAtom cl)) xSum.ctors
                          in not (isNil nonAtoms) &&
                             all (\cl => ctorTotalBytes cl == ctorTotalBytes cCtor) nonAtoms
              _ => False
          _ => False
    _ => False

isFullDropNode : UOpNode -> Maybe UOpId
isFullDropNode nd =
  case (nd.op, nd.arg, nd.src) of
    (OpDrop, ArgDrop DropFull, [x]) => Just x
    _                               => Nothing

popcount64 : Bits64 -> Nat
popcount64 m = go 64 m 0
  where
    go : Nat -> Bits64 -> Nat -> Nat
    go Z _ acc = acc
    go (S k) v acc =
      let acc1 = if (v .&. 1) /= 0 then S acc else acc
      in go k (shiftR v 1) acc1

reuseUnchangedMask : FnGraph -> UOpId -> UOpNode -> Bits64
reuseUnchangedMask fg deadId conNd =
  case conNd.arg of
    ArgCon sid cid _ => go sid cid 0 conNd.src 0
    _                => 0
  where
    go : Nat -> Nat -> Nat -> List UOpId -> Bits64 -> Bits64
    go _ _ _ [] acc = acc
    go sid cid idx (fId :: rest) acc =
      if idx >= 64 then acc
      else let bit : Bits64 =
                 case lookupNode fId fg.nodes of
                   Just fnd =>
                     case (fnd.op, fnd.arg, fnd.src) of
                       (OpField, ArgField fsid fcid fidx, [cell]) =>
                         if cell == deadId && fsid == sid && fcid == cid && fidx == idx
                           then shiftL 1 (restrict 63 (cast idx))
                           else 0
                       _ => 0
                   Nothing => 0
           in go sid cid (S idx) rest (acc .|. bit)

findBestConInStmts : FnGraph -> RegionId -> UOpId -> LayoutTable -> List UOpId -> Maybe UOpId
findBestConInStmts fg rgnId deadId layouts stmts = go stmts Nothing
  where
    go : List UOpId -> Maybe (UOpId, Nat) -> Maybe UOpId
    go [] best = map Builtin.fst best
    go (s :: rest) best =
      case lookupNode s fg.nodes of
        Nothing => go rest best
        Just cNd =>
          if not (canReuseCell fg rgnId deadId cNd layouts) then go rest best
          else let sc = popcount64 (reuseUnchangedMask fg deadId cNd)
                   best1 = case best of
                             Nothing       => Just (s, sc)
                             Just (_, bsc) => if sc > bsc then Just (s, sc) else best
               in go rest best1

turnDropToReset : UOpNode -> FnGraph -> MemoryStats -> (FnGraph, MemoryStats)
turnDropToReset dropNd fg stats =
  let resetNd = { op := OpReset, ty := TReuseTok, arg := ArgNone } dropNd
      fg1 = updateNodeFn resetNd fg
      st1 = { dropsInserted := minus stats.dropsInserted 1
            , resetsInserted := S stats.resetsInserted } stats
  in (fg1, st1)

rewriteConToReuse : UOpId -> UOpId -> UOpNode -> FnGraph -> MemoryStats -> (FnGraph, MemoryStats)
rewriteConToReuse deadId tokId conNd fg stats =
  case conNd.arg of
    ArgCon sid cid _ =>
      let mask = reuseUnchangedMask fg deadId conNd
          rNd  = { op := OpReuse, src := tokId :: conNd.src, arg := ArgReuse sid cid mask } conNd
          fg1  = updateNodeFn rNd fg
          st1  = { reusesPaired := S stats.reusesPaired } stats
      in (fg1, st1)
    _ => (fg, stats)

switchArmTargets : FnGraph -> RegionId -> List RegionId
switchArmTargets fg rgnId =
  case lookupRegion rgnId fg.regions of
    Nothing => []
    Just rn =>
      case lookupNode rn.term fg.nodes of
        Just tn =>
          case (tn.op, tn.arg) of
            (OpSwitch, ArgSwitch arms defR) => dedup (map Builtin.snd arms ++ [defR]) []
            _ => []
        Nothing => []
  where
    dedup : List RegionId -> List RegionId -> List RegionId
    dedup [] acc = reverse acc
    dedup (r :: rs) acc = if elem r acc then dedup rs acc else dedup rs (r :: acc)

-- Same-region Drop(Full, x) + Con -> Reset(x) + Reuse(tok, ...)

pairSameRegion : LayoutTable -> RegionId -> (FnGraph, MemoryStats) -> (FnGraph, MemoryStats)
pairSameRegion layouts rgnId (fg0, st0) =
  case lookupRegion rgnId fg0.regions of
    Nothing => (fg0, st0)
    Just rn => walk rn.stmts (fg0, st0)
  where
    walk : List UOpId -> (FnGraph, MemoryStats) -> (FnGraph, MemoryStats)
    walk [] acc = acc
    walk (s :: afterStmts) (fg, st) =
      case lookupNode s fg.nodes of
        Nothing => walk afterStmts (fg, st)
        Just dropNd =>
          case isFullDropNode dropNd of
            Nothing => walk afterStmts (fg, st)
            Just xId =>
              case findBestConInStmts fg rgnId xId layouts afterStmts of
                Nothing => walk afterStmts (fg, st)
                Just bestId =>
                  case lookupNode bestId fg.nodes of
                    Nothing => walk afterStmts (fg, st)
                    Just conNd =>
                      let (fg1, st1) = turnDropToReset dropNd fg st
                          (fg2, st2) = rewriteConToReuse xId dropNd.nodeId conNd fg1 st1
                      in walk afterStmts (fg2, st2)

-- Cross-region switch-arm Drop(Full, x) -> Reset(x) + arm Reuse + sibling Drop(MaybeToken)

armTreeHasReuse : Nat -> FnGraph -> UOpId -> LayoutTable -> RegionId -> Bool
armTreeHasReuse Z _ _ _ _ = False
armTreeHasReuse (S fuel) fg xId layouts cr =
  case lookupRegion cr fg.regions of
    Nothing => False
    Just crn =>
      case findBestConInStmts fg cr xId layouts crn.stmts of
        Just _  => True
        Nothing => any (armTreeHasReuse fuel fg xId layouts) (switchArmTargets fg cr)

applyCrossRegionArms : Nat -> UOpId -> UOpId -> LayoutTable -> List RegionId ->
                       (FnGraph, MemoryStats) -> (FnGraph, MemoryStats)
applyCrossRegionArms _ _ _ _ [] acc = acc
applyCrossRegionArms Z _ _ _ _ acc = acc
applyCrossRegionArms (S fuel) xId tokId layouts (cr :: rest) (fg, st) =
  let (fg1, st1) =
        case lookupRegion cr fg.regions of
          Nothing => (fg, st)
          Just crn =>
            case findBestConInStmts fg cr xId layouts crn.stmts of
              Just conId =>
                case lookupNode conId fg.nodes of
                  Just conNd => rewriteConToReuse xId tokId conNd fg st
                  Nothing    => (fg, st)
              Nothing =>
                let subArms = switchArmTargets fg cr
                in if any (armTreeHasReuse fuel fg xId layouts) subArms
                     then applyCrossRegionArms fuel xId tokId layouts subArms (fg, st)
                     else let (dropTok, fg') = appendNodeFn OpDrop 0 TUnit cr [tokId] (ArgDrop DropMaybeToken) fg
                              crn' = { stmts := dropTok :: crn.stmts } crn
                              fg'' = updateRegionFn crn' fg'
                              st'  = { dropsInserted := S st.dropsInserted } st
                          in (fg'', st')
  in applyCrossRegionArms (S fuel) xId tokId layouts rest (fg1, st1)

pairCrossRegion : LayoutTable -> RegionId -> (FnGraph, MemoryStats) -> (FnGraph, MemoryStats)
pairCrossRegion layouts rgnId (fg0, st0) =
  let rootArms = switchArmTargets fg0 rgnId
  in if isNil rootArms then (fg0, st0)
     else case lookupRegion rgnId fg0.regions of
       Nothing => (fg0, st0)
       Just rn => walk rootArms rn.stmts (fg0, st0)
  where
    walk : List RegionId -> List UOpId -> (FnGraph, MemoryStats) -> (FnGraph, MemoryStats)
    walk _ [] acc = acc
    walk rootArms (s :: rest) (fg, st) =
      let depth = S (length fg.regions)
      in case lookupNode s fg.nodes of
           Nothing => walk rootArms rest (fg, st)
           Just dropNd =>
             case isFullDropNode dropNd of
               Nothing => walk rootArms rest (fg, st)
               Just xId =>
                 if not (any (armTreeHasReuse depth fg xId layouts) rootArms)
                   then walk rootArms rest (fg, st)
                   else let (fg1, st1) = turnDropToReset dropNd fg st
                            (fg2, st2) = applyCrossRegionArms depth xId dropNd.nodeId layouts rootArms (fg1, st1)
                        in walk rootArms rest (fg2, st2)

public export
runReusePairing : LayoutTable -> FnGraph -> MemoryStats -> (FnGraph, MemoryStats)
runReusePairing layouts fg0 st0 =
  let rgnIds = map (.rgnId) fg0.regions
      (fg1, st1) = foldl (\acc, rid => pairSameRegion layouts rid acc) (fg0, st0) rgnIds
  in foldl (\acc, rid => pairCrossRegion layouts rid acc) (fg1, st1) rgnIds

-- 3. Dead-parameter stripping (matches C++ Perceus.cpp eliminateDeadParams)

totalModuleParams : List FnGraph -> Nat
totalModuleParams [] = 0
totalModuleParams (fg :: rest) = length fg.params + totalModuleParams rest

filterByMask : List Bool -> List a -> List a
filterByMask [] _ = []
filterByMask _ [] = []
filterByMask (True :: ks) (x :: xs) = x :: filterByMask ks xs
filterByMask (False :: ks) (_ :: xs) = filterByMask ks xs

hasCallSiteFor : String -> List FnGraph -> Bool
hasCallSiteFor nm fns =
  any (\fg => any (\nd => case (nd.op, nd.arg) of
                            (OpCall,     ArgCall _ cnm) => cnm == nm
                            (OpTailCall, ArgCall _ cnm) => cnm == nm
                            _                           => False) fg.nodes) fns

renumberRootParams : List UOpId -> List UOpNode -> List UOpNode
renumberRootParams keptIds nodes = map upd nodes
  where
    findSlot : UOpId -> Nat -> List UOpId -> Maybe Nat
    findSlot _ _ [] = Nothing
    findSlot u i (p :: ps) = if u == p then Just i else findSlot u (S i) ps

    upd : UOpNode -> UOpNode
    upd nd =
      case (nd.op, nd.arg) of
        (OpParam, ArgParamSlot _ m) =>
          case findSlot nd.nodeId 0 keptIds of
            Just newIdx => { arg := ArgParamSlot newIdx m } nd
            Nothing     => nd
        _ => nd

stripCallArgsFor : String -> List Bool -> List FnGraph -> List FnGraph
stripCallArgsFor targetNm keep fns = map updFn fns
  where
    kLen : Nat
    kLen = length keep

    updNode : UOpNode -> UOpNode
    updNode nd =
      case (nd.op, nd.arg) of
        (OpCall, ArgCall _ nm) =>
          if nm == targetNm && length nd.src == kLen
            then { src := filterByMask keep nd.src } nd
            else nd
        (OpTailCall, ArgCall _ nm) =>
          if nm == targetNm && length nd.src == kLen
            then { src := filterByMask keep nd.src } nd
            else nd
        _ => nd

    updFn : FnGraph -> FnGraph
    updFn fg = { nodes := map updNode fg.nodes } fg

eliminateDeadParamsStep : String -> List FnGraph -> (List FnGraph, Bool)
eliminateDeadParamsStep entryNm fns0 = go fns0 fns0 False
  where
    replaceFn : FnGraph -> List FnGraph -> List FnGraph
    replaceFn fg' [] = []
    replaceFn fg' (f :: fs) = if f.fnName == fg'.fnName then fg' :: fs else f :: replaceFn fg' fs

    go : List FnGraph -> List FnGraph -> Bool -> (List FnGraph, Bool)
    go [] curFns ch = (curFns, ch)
    go (fSnap :: rest) curFns ch =
      let mFg = find (\f => f.fnName == fSnap.fnName) curFns
      in case mFg of
        Nothing => go rest curFns ch
        Just fg =>
          if fg.fnName == "idris_main" || fg.fnName == entryNm || isNil fg.params || not (hasCallSiteFor fg.fnName curFns)
            then go rest curFns ch
            else case lookupRegion fg.root fg.regions of
              Nothing => go rest curFns ch
              Just root =>
                if length root.params /= length fg.params
                  then go rest curFns ch
                  else
                    let usedIds = concatMap (.src) fg.nodes
                        keep = map (\pid => elem pid usedIds) root.params
                    in if all id keep
                         then go rest curFns ch
                         else
                           let newParams = filterByMask keep fg.params
                               newRootPs = filterByMask keep root.params
                               nodes'    = renumberRootParams newRootPs fg.nodes
                               root'     = { params := newRootPs } root
                               fg'       = updateRegionFn root' ({ params := newParams, nodes := nodes' } fg)
                               fns1      = stripCallArgsFor fg.fnName keep (replaceFn fg' curFns)
                           in go rest fns1 True

public export
eliminateDeadParams : UIRModule -> UIRModule
eliminateDeadParams mod =
  { fns := iter (S (totalModuleParams mod.fns)) mod.fns } mod
  where
    iter : Nat -> List FnGraph -> List FnGraph
    iter Z fns = fns
    iter (S fuel) fns =
      let (fns1, changed) = eliminateDeadParamsStep mod.entryName fns
      in if changed then iter fuel fns1 else fns1

-- 4. Uniqueness promise verification (`in_place` / `Unique` parameter checks)

public export
record UniquenessRefusal where
  constructor MkUniquenessRefusal
  what     : String
  guidance : String

public export
Eq UniquenessRefusal where
  a == b = a.what == b.what && a.guidance == b.guidance

public export
Show UniquenessRefusal where
  show r = "unsupported (uniqueness): " ++ r.what
        ++ "\n  where: <module>:0:0"
        ++ "\n  why: uniqueness"
        ++ "\n  guidance: " ++ r.guidance

demangleIdrisFn : String -> String
demangleIdrisFn raw =
  let cs0 = stripIdrPrefix (unpack raw)
      cs1 = stripLastFnSuffix cs0
  in pack (map (\c => if c == '_' then '.' else c) cs1)
  where
    stripIdrPrefix : List Char -> List Char
    stripIdrPrefix ('i' :: 'd' :: 'r' :: '_' :: rest) = rest
    stripIdrPrefix cs = cs

    stripLastFnSuffix : List Char -> List Char
    stripLastFnSuffix cs =
      case findLastCut [] Nothing cs of
        Nothing  => cs
        Just cut => reverse cut
      where
        findLastCut : List Char -> Maybe (List Char) -> List Char -> Maybe (List Char)
        findLastCut _ lastHit [] = lastHit
        findLastCut accRev lastHit ('_' :: '_' :: 'f' :: rest) =
          findLastCut ('_' :: accRev) (Just accRev) ('_' :: 'f' :: rest)
        findLastCut accRev lastHit (c :: rest) =
          findLastCut (c :: accRev) lastHit rest

takePrefix : Nat -> List a -> List a
takePrefix Z _ = []
takePrefix _ [] = []
takePrefix (S k) (x :: xs) = x :: takePrefix k xs

hasPrecedingDup : FnGraph -> RegionNode -> Nat -> UOpId -> Bool
hasPrecedingDup fg rn stopIdx val = scan (reverse (takePrefix stopIdx rn.stmts))
  where
    scan : List UOpId -> Bool
    scan [] = False
    scan (sid :: rest) =
      case lookupNode sid fg.nodes of
        Nothing => False
        Just nd =>
          if nd.op /= OpDup then False
          else case nd.src of
            (s :: _) => if s == val then True else scan rest
            []       => scan rest

findParamSlot : RegionNode -> UOpId -> Maybe Nat
findParamSlot root val = go 0 root.params
  where
    go : Nat -> List UOpId -> Maybe Nat
    go _ [] = Nothing
    go i (p :: ps) = if p == val then Just i else go (S i) ps

listAtP : Nat -> List a -> Maybe a
listAtP _ [] = Nothing
listAtP Z (x :: _) = Just x
listAtP (S k) (_ :: xs) = listAtP k xs

setAtBoolP : Nat -> Bool -> List Bool -> List Bool
setAtBoolP _ _ [] = []
setAtBoolP Z v (_ :: xs) = v :: xs
setAtBoolP (S k) v (x :: xs) = x :: setAtBoolP k v xs

reqUniqRow : String -> List (String, List Bool) -> List Bool
reqUniqRow _ [] = []
reqUniqRow nm ((k, r) :: rest) = if k == nm then r else reqUniqRow nm rest

reqUniqAt : List (String, List Bool) -> String -> Nat -> Bool
reqUniqAt tbl nm slot = fromMaybe False (listAtP slot (reqUniqRow nm tbl))

setReqUniq : String -> Nat -> List (String, List Bool) -> List (String, List Bool)
setReqUniq _ _ [] = []
setReqUniq nm slot ((k, r) :: rest) =
  if k == nm then (k, setAtBoolP slot True r) :: rest
  else (k, r) :: setReqUniq nm slot rest

peelFields : Nat -> FnGraph -> UOpId -> UOpId
peelFields Z _ u = u
peelFields (S k) fg u =
  case lookupNode u fg.nodes of
    Just nd =>
      case (nd.op, nd.src) of
        (OpField, s :: _) => peelFields k fg s
        _                 => u
    Nothing => u

reqArgsOfCall : UOpNode -> List (String, List Bool) -> List UOpId
reqArgsOfCall cnd tbl =
  case cnd.arg of
    ArgCall _ nm => go (reqUniqRow nm tbl) cnd.src
    _            => []
  where
    go : List Bool -> List UOpId -> List UOpId
    go [] _ = []
    go _ [] = []
    go (True :: rs) (a :: as) = a :: go rs as
    go (False :: rs) (_ :: as) = go rs as

regionCalls : FnGraph -> RegionNode -> List (Nat, UOpNode)
regionCalls fg rn = stmtCalls 0 rn.stmts ++ termCall
  where
    stmtCalls : Nat -> List UOpId -> List (Nat, UOpNode)
    stmtCalls _ [] = []
    stmtCalls si (sid :: rest) =
      let restCalls = stmtCalls (S si) rest
      in case lookupNode sid fg.nodes of
           Just nd => if nd.op == OpCall then (si, nd) :: restCalls else restCalls
           Nothing => restCalls

    termCall : List (Nat, UOpNode)
    termCall =
      case lookupNode rn.term fg.nodes of
        Just tn => if tn.op == OpTailCall then [(length rn.stmts, tn)] else []
        Nothing => []

initReqUniqTable : List FnGraph -> List (String, List Bool)
initReqUniqTable = map initFn
  where
    hasResetOf : FnGraph -> UOpId -> Bool
    hasResetOf fg pId =
      any (\nd => case (nd.op, nd.src) of
                    (OpReset, s :: _) => s == pId
                    _                 => False) fg.nodes

    initParams : FnGraph -> List (Ty, OwnershipMode) -> List UOpId -> List Bool
    initParams _ [] _ = []
    initParams fg (_ :: ps) [] = False :: initParams fg ps []
    initParams fg ((ty, mode) :: ps) (pId :: pids) =
      let isSum = case ty of TSum _ => True; _ => False
          req   = mode == Unique && isSum && hasResetOf fg pId
      in req :: initParams fg ps pids

    initFn : FnGraph -> (String, List Bool)
    initFn fg =
      case lookupRegion fg.root fg.regions of
        Nothing   => (fg.fnName, map (\_ => False) fg.params)
        Just root => (fg.fnName, initParams fg fg.params root.params)

propagateReqUniqStep : List FnGraph -> List (String, List Bool) -> List (String, List Bool)
propagateReqUniqStep fns tbl0 = foldl propFn tbl0 fns
  where
    propArg : FnGraph -> RegionNode -> RegionNode -> Nat -> List (String, List Bool) -> UOpId -> List (String, List Bool)
    propArg fg root rn stopIdx tbl arg =
      let rootSrc = peelFields 8 fg arg
      in if hasPrecedingDup fg rn stopIdx rootSrc then tbl
         else case findParamSlot root rootSrc of
           Nothing => tbl
           Just pi => if reqUniqAt tbl fg.fnName pi then tbl else setReqUniq fg.fnName pi tbl

    propRegion : FnGraph -> RegionNode -> List (String, List Bool) -> RegionNode -> List (String, List Bool)
    propRegion fg root tbl rn =
      foldl (\t, (stopIdx, cnd) =>
               foldl (propArg fg root rn stopIdx) t (reqArgsOfCall cnd t))
            tbl (regionCalls fg rn)

    propFn : List (String, List Bool) -> FnGraph -> List (String, List Bool)
    propFn tbl fg =
      case lookupRegion fg.root fg.regions of
        Nothing   => tbl
        Just root => foldl (propRegion fg root) tbl fg.regions

computeReqUniqFixpoint : List FnGraph -> List (String, List Bool)
computeReqUniqFixpoint fns = iter (S (totalModuleParams fns)) (initReqUniqTable fns)
  where
    iter : Nat -> List (String, List Bool) -> List (String, List Bool)
    iter Z tbl = tbl
    iter (S fuel) tbl =
      let tbl1 = propagateReqUniqStep fns tbl
      in if tbl1 == tbl then tbl else iter fuel tbl1

isResetOfNode : FnGraph -> UOpId -> UOpId -> Bool
isResetOfNode fg target sid =
  case lookupNode sid fg.nodes of
    Just s => case (s.op, s.src) of
      (OpReset, x :: _) => x == target
      _                 => False
    Nothing => False

isExclusivelyUnpacked : FnGraph -> Maybe RegionNode -> List (String, List Bool) -> RegionId -> UOpId -> Bool
isExclusivelyUnpacked fg mRoot reqUniq rgnId startCur = go 32 startCur
  where
    countFieldReads : UOpId -> Nat -> Nat -> Nat
    countFieldReads parent cid fidx =
      length (filter (\u => case (u.op, u.arg, u.src) of
                              (OpField, ArgField _ ucid ufidx, up :: _) =>
                                up == parent && ucid == cid && ufidx == fidx
                              _ => False) fg.nodes)

    paramIsUnique : Nat -> Bool
    paramIsUnique slot =
      case listAtP slot fg.params of
        Just (_, Unique) => True
        _                => reqUniqAt reqUniq fg.fnName slot

    go : Nat -> UOpId -> Bool
    go Z _ = False
    go (S step) cur =
      case lookupNode cur fg.nodes of
        Nothing => False
        Just nd =>
          case (nd.op, nd.arg, nd.src) of
            (OpField, ArgField _ cid fidx, parent :: _) =>
              if countFieldReads parent cid fidx > 1 then False
              else
                let pnd    = lookupNode parent fg.nodes
                    pi     = mRoot >>= (\rt => findParamSlot rt parent)
                    uniqP  = maybe False paramIsUnique pi
                    anyDup = any (\u => case (u.op, u.src) of
                                          (OpDup, s :: _) => s == parent
                                          _               => False) fg.nodes
                    exclByDef = case pnd of
                                  Just p  => (p.op == OpCall || p.op == OpCon || uniqP) && not anyDup
                                  Nothing => False
                    exclByReset = case pi of
                                    Just slot => reqUniqAt reqUniq fg.fnName slot &&
                                                 anyScopeAncestor fg rgnId True (\a => any (isResetOfNode fg parent) a.stmts)
                                    Nothing => False
                in if exclByDef || exclByReset then True else go step parent
            _ => False

memoCaptureRequiresUniq : FnGraph -> RegionId -> UOpId -> List (String, List Bool) -> Bool
memoCaptureRequiresUniq fg memoR capParam reqUniq = any checkRegion fg.regions
  where
    checkRegion : RegionNode -> Bool
    checkRegion rn =
      if not (anyScopeAncestor fg rn.rgnId True (\a => a.rgnId == memoR)) then False
      else any (\(stopIdx, cnd) =>
                  any (\arg => arg == capParam && not (hasPrecedingDup fg rn stopIdx capParam))
                      (reqArgsOfCall cnd reqUniq))
               (regionCalls fg rn)

||| Total interprocedural uniqueness-promise verifier (exact mirror of C++
||| `Reuse.cpp` `checkUniquenessPromises`). Refuses any call or suspension
||| capture that passes a shared value to an in-place rebuilding parameter.
public export
checkUniquenessPromises : UIRModule -> Either UniquenessRefusal ()
checkUniquenessPromises mod =
  let reqUniq = computeReqUniqFixpoint mod.fns
  in checkFns reqUniq mod.fns
  where
    checkCallArgs : FnGraph -> Maybe RegionNode -> List (String, List Bool) ->
                    RegionNode -> Nat -> String -> List UOpId -> Either UniquenessRefusal ()
    checkCallArgs _ _ _ _ _ _ [] = Right ()
    checkCallArgs fg mRoot reqUniq rn stopIdx rawCallee (arg :: rest) =
      if hasPrecedingDup fg rn stopIdx arg && not (isExclusivelyUnpacked fg mRoot reqUniq rn.rgnId arg)
        then let callee = demangleIdrisFn rawCallee
             in Left (MkUniquenessRefusal
                        ("shared argument passed to in-place parameter of " ++ callee)
                        ("pass an unshared linear value to " ++ callee))
        else checkCallArgs fg mRoot reqUniq rn stopIdx rawCallee rest

    checkCallNode : FnGraph -> Maybe RegionNode -> List (String, List Bool) ->
                    RegionNode -> Nat -> UOpNode -> Either UniquenessRefusal ()
    checkCallNode fg mRoot reqUniq rn stopIdx cnd =
      case cnd.arg of
        ArgCall _ nm => checkCallArgs fg mRoot reqUniq rn stopIdx nm (reqArgsOfCall cnd reqUniq)
        _            => Right ()

    checkMemoCaptures : FnGraph -> List (String, List Bool) -> RegionNode -> Nat ->
                        RegionId -> List (UOpId, UOpId) -> Either UniquenessRefusal ()
    checkMemoCaptures _ _ _ _ _ [] = Right ()
    checkMemoCaptures fg reqUniq rn si memoR ((arg, capParam) :: rest) =
      if hasPrecedingDup fg rn si arg && memoCaptureRequiresUniq fg memoR capParam reqUniq
        then Left (MkUniquenessRefusal
                     "shared value captured into a suspension that rebuilds it in place"
                     "finish reading the value before capturing it into a suspension")
        else checkMemoCaptures fg reqUniq rn si memoR rest

    checkStmts : FnGraph -> Maybe RegionNode -> List (String, List Bool) ->
                 RegionNode -> Nat -> List UOpId -> Either UniquenessRefusal ()
    checkStmts _ _ _ _ _ [] = Right ()
    checkStmts fg mRoot reqUniq rn si (sid :: rest) = do
      case lookupNode sid fg.nodes of
        Nothing => Right ()
        Just nd =>
          case nd.op of
            OpCall => checkCallNode fg mRoot reqUniq rn si nd
            OpMemoDelay =>
              case nd.arg of
                ArgMemoDelay _ memoR =>
                  case lookupRegion memoR fg.regions of
                    Just mr => checkMemoCaptures fg reqUniq rn si mr.rgnId (zip nd.src mr.params)
                    Nothing => Right ()
                _ => Right ()
            _ => Right ()
      checkStmts fg mRoot reqUniq rn (S si) rest

    checkRegions : FnGraph -> Maybe RegionNode -> List (String, List Bool) ->
                   List RegionNode -> Either UniquenessRefusal ()
    checkRegions _ _ _ [] = Right ()
    checkRegions fg mRoot reqUniq (rn :: rest) = do
      checkStmts fg mRoot reqUniq rn 0 rn.stmts
      case lookupNode rn.term fg.nodes of
        Just tn => if tn.op == OpTailCall then checkCallNode fg mRoot reqUniq rn (length rn.stmts) tn else Right ()
        Nothing => Right ()
      checkRegions fg mRoot reqUniq rest

    checkFns : List (String, List Bool) -> List FnGraph -> Either UniquenessRefusal ()
    checkFns _ [] = Right ()
    checkFns reqUniq (fg :: rest) = do
      checkRegions fg (lookupRegion fg.root fg.regions) reqUniq fg.regions
      checkFns reqUniq rest

-- 5. Top-level memory pass orchestration

runPerceusOnFn : UIRModule -> LayoutTable -> FnGraph -> MemoryStats -> (FnGraph, MemoryStats)
runPerceusOnFn mod layouts fg0 stats0 =
  let fg1 = anchorFloatingHeapReads fg0 layouts
      isoRoots = map (.rgnId) (filter (\rn => rn.rgnId /= fg1.root && isIsolatedMemRegion rn.kind) fg1.regions)
      scopeRoots = fg1.root :: isoRoots
      (fg2, stats1) = foldl (\(f, s), r => runPerceusForScope mod f layouts r s) (fg1, stats0) scopeRoots
  in runReusePairing layouts fg2 stats1

||| Run Perceus RC insertion + FBIP Reset/Reuse pairing WITHOUT borrow inference
||| (preserves caller-specified parameter ownership modes).
public export
runMemoryPassNoBorrow : UIRModule -> LayoutTable -> (UIRModule, MemoryStats)
runMemoryPassNoBorrow mod layouts =
  let (fns', st) = go mod.fns zeroMemoryStats
  in ({ fns := fns' } mod, st)
  where
    go : List FnGraph -> MemoryStats -> (List FnGraph, MemoryStats)
    go [] s = ([], s)
    go (fg :: rest) s =
      let (fg1, s1)  = runPerceusOnFn mod layouts fg s
          (rs1, s2)  = go rest s1
      in (fg1 :: rs1, s2)

||| Full memory pass: dead-parameter stripping -> interprocedural borrow inference
||| -> floating heap-read anchoring -> Perceus DUP/DROP insertion -> FBIP Reset/Reuse pairing.
public export
runMemoryPassWithStats : UIRModule -> LayoutTable -> (UIRModule, MemoryStats)
runMemoryPassWithStats mod layouts =
  let mod0 = eliminateDeadParams mod
      (mod1, bCount) = runBorrowInference mod0 layouts
      stInit = { borrowParams := bCount } zeroMemoryStats
      (fns', stFinal) = go mod1 mod1.fns stInit
  in ({ fns := fns' } mod1, stFinal)
  where
    go : UIRModule -> List FnGraph -> MemoryStats -> (List FnGraph, MemoryStats)
    go _ [] s = ([], s)
    go m (fg :: rest) s =
      let (fg1, s1)  = runPerceusOnFn m layouts fg s
          (rs1, s2)  = go m rest s1
      in (fg1 :: rs1, s2)

public export
runMemoryPass : UIRModule -> LayoutTable -> UIRModule
runMemoryPass mod layouts = Builtin.fst (runMemoryPassWithStats mod layouts)
