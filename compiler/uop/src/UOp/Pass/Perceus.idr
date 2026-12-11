-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Exact Perceus DUP/DROP insertion, FBIP Reset+Reuse pairing (same-region and
||| cross-region switch-arm trees using `UOp.Pass.Layout`), and top-level
||| `runMemoryPass` orchestration.
module UOp.Pass.Perceus

import Data.Bits
import Data.List
import Data.Maybe
import UOp.Arena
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
                  else walkAncestors (S (length fg.regions)) walk False
                Nothing => walkAncestors (S (length fg.regions)) walk False
        _ => Nothing
  where
    matchArmKey : RegionId -> List (Integer, RegionId) -> Maybe Nat
    matchArmKey _ [] = Nothing
    matchArmKey r ((k, tgt) :: rest) =
      if tgt == r && k >= 0 then Just (cast k) else matchArmKey r rest

    walkAncestors : Nat -> RegionId -> Bool -> Maybe Nat
    walkAncestors Z _ _ = Nothing
    walkAncestors (S fuel) cur checkSelf =
      case lookupRegion cur fg.regions of
        Nothing => Nothing
        Just rn =>
          let hit = if not checkSelf then Nothing
                    else case rn.parent of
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
                 if isIsolatedMemRegion rn.kind then Nothing
                 else case rn.parent of
                   Nothing => Nothing
                   Just p  => walkAncestors fuel p True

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

-- 3. Top-level memory pass orchestration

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

||| Full memory pass: interprocedural borrow inference -> floating heap-read
||| anchoring -> Perceus DUP/DROP insertion -> FBIP Reset/Reuse pairing.
public export
runMemoryPassWithStats : UIRModule -> LayoutTable -> (UIRModule, MemoryStats)
runMemoryPassWithStats mod layouts =
  let (mod1, bCount) = runBorrowInference mod layouts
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
