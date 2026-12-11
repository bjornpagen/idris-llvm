-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Exact Perceus DUP/DROP insertion, FBIP Reset+Reuse pairing (same-region and
||| cross-region switch-arm trees using target-exact 2-pass physical cell byte
||| sizes matching `core/Mem/Layout.cpp`), dead-parameter stripping, uniqueness
||| promise verification, and top-level `runMemoryPass` orchestration.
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

-- Small flat helper for multiplicity counting over tiny operand lists

countMultiplicities : List UOpId -> List (UOpId, Nat)
countMultiplicities [] = []
countMultiplicities (u :: us) = inc u (countMultiplicities us)
  where
    inc : UOpId -> List (UOpId, Nat) -> List (UOpId, Nat)
    inc k [] = [(k, 1)]
    inc k ((k', n) :: rest) = if k == k' then (k', S n) :: rest else (k', n) :: inc k rest

-- 1. Exact Perceus DUP/DROP insertion (O((N+R) log N) via NatMap + BitSet)

record PState where
  constructor MkPState
  retTy        : Ty
  nodeMap      : NatMap UOpNode
  rgnMap       : NatMap RegionNode
  nextId       : Nat
  newNodesRev  : List UOpNode
  stats        : MemoryStats
  ownedAtEntry : NatMap BitSet
  hasEntry     : BitSet
  queued       : BitSet
  queueFront   : List RegionId
  queueBack    : List RegionId

appendNodeP : Op -> Bits16 -> Ty -> RegionId -> List UOpId -> ArgPayload -> PState -> (UOpId, PState)
appendNodeP op flags ty home srcs arg pst =
  let nid = pst.nextId
      nd  = MkUOpNode nid op flags ty home srcs arg
      pst1 = { nodeMap := nmInsert nid nd pst.nodeMap
             , nextId := S nid
             , newNodesRev := nd :: pst.newNodesRev } pst
  in (nid, pst1)

enqueueChildP : PerceusScope -> RegionId -> BitSet -> Bool -> PState -> PState
enqueueChildP sc childR ownedOut maskLive pst =
  if not (bsMember childR sc.scopeSet) then pst
  else
    let pst1 = if bsMember childR pst.hasEntry then pst
               else let entry = if maskLive then bsInter ownedOut (scopeLiveIn sc childR) else ownedOut
                    in { ownedAtEntry := nmInsert childR entry pst.ownedAtEntry
                       , hasEntry     := bsInsert childR pst.hasEntry } pst
    in if bsMember childR pst1.queued then pst1
       else { queued := bsInsert childR pst1.queued
            , queueBack := childR :: pst1.queueBack } pst1

dequeueRegionP : PState -> Maybe (RegionId, PState)
dequeueRegionP pst =
  case pst.queueFront of
    (r :: rest) => Just (r, { queueFront := rest } pst)
    [] =>
      case reverse pst.queueBack of
        []          => Nothing
        (r :: rest) => Just (r, { queueFront := rest, queueBack := [] } pst)

emitDupP : RegionId -> UOpId -> List UOpId -> PState -> (List UOpId, PState)
emitDupP home val outRev pst =
  case nmLookup val pst.nodeMap of
    Nothing => (outRev, pst)
    Just vn =>
      if isStrictlyLinearTy vn.ty then (outRev, pst)
      else let (nid, pst1) = appendNodeP OpDup 0 TUnit home [val] ArgNone pst
               pst2 = { stats := { dupsInserted := S pst1.stats.dupsInserted } pst1.stats } pst1
           in (nid :: outRev, pst2)

emitDupN : Nat -> RegionId -> UOpId -> List UOpId -> PState -> (List UOpId, PState)
emitDupN Z _ _ outRev pst = (outRev, pst)
emitDupN (S k) home val outRev pst =
  let (out1, pst1) = emitDupP home val outRev pst
  in emitDupN k home val out1 pst1

emitDropP : RegionId -> UOpId -> List UOpId -> PState -> (List UOpId, PState)
emitDropP home val outRev pst =
  case nmLookup val pst.nodeMap of
    Nothing => (outRev, pst)
    Just vn =>
      let (nid, pst1) = appendNodeP OpDrop 0 TUnit home [val] (ArgDrop (dropKindForTy vn.ty)) pst
          pst2 = { stats := { dropsInserted := S pst1.stats.dropsInserted } pst1.stats } pst1
      in (nid :: outRev, pst2)

emitDropsList : RegionId -> List UOpId -> List UOpId -> PState -> (List UOpId, PState)
emitDropsList _ [] outRev pst = (outRev, pst)
emitDropsList home (v :: vs) outRev pst =
  let (out1, pst1) = emitDropP home v outRev pst
  in emitDropsList home vs out1 pst1

dropDeadP : RegionId -> BitSet -> BitSet -> BitSet -> List UOpId -> PState ->
            (BitSet, List UOpId, PState)
dropDeadP home owned keepA keepB outRev pst =
  let keep = bsUnion keepA keepB
      dead = bsDiff owned keep
  in if bsIsEmpty dead
       then (owned, outRev, pst)
       else let kept = bsDiff owned dead
                (out1, pst1) = emitDropsList home (bsToList dead) outRev pst
            in (kept, out1, pst1)

consumeOperandsP : PerceusScope -> RegionId -> OperandRoles -> BitSet ->
                   BitSet -> List UOpId -> PState -> (BitSet, List UOpId, PState)
consumeOperandsP sc home roles keepMask owned0 outRev0 pst0 =
  go (countMultiplicities roles.consumed) owned0 outRev0 pst0
  where
    go : List (UOpId, Nat) -> BitSet -> List UOpId -> PState -> (BitSet, List UOpId, PState)
    go [] ow o p = (ow, o, p)
    go ((u, cnt) :: rest) ow o p =
      case scopeOwnKind sc u of
        VOOwned =>
          if bsMember u ow
            then let keep = bsMember u keepMask || elem u roles.borrowed
                     dups = if keep then cnt else minus cnt 1
                     (o1, p1) = emitDupN dups home u o p
                     ow1 = if keep then ow else bsDelete u ow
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

computeStmtLives : NatMap UOpNode -> NatMap RegionNode -> PerceusScope -> RegionNode ->
                   (BitSet, List (UOpId, BitSet))
computeStmtLives nodeMap rgnMap sc rn =
  let liveTerm = computeTermLive nodeMap rgnMap sc rn
  in go (reverse rn.stmts) liveTerm []
  where
    go : List UOpId -> BitSet -> List (UOpId, BitSet) -> (BitSet, List (UOpId, BitSet))
    go [] curLive acc = (curLive, acc)
    go (s :: revRest) curLive acc =
      let prevLive = stepBackwardStmt nodeMap rgnMap sc s curLive
      in go revRest prevLive ((s, curLive) :: acc)

bindRegionParamsP : PerceusScope -> RegionId -> BitSet -> List UOpId ->
                    BitSet -> List UOpId -> PState -> (BitSet, List UOpId, PState)
bindRegionParamsP _ _ _ [] owned outRev pst = (owned, outRev, pst)
bindRegionParamsP sc r liveAtStart (p :: ps) owned outRev pst =
  if scopeOwnKind sc p == VOOwned
    then if not (bsMember p liveAtStart)
           then let (out1, pst1) = emitDropP r p outRev pst
                in bindRegionParamsP sc r liveAtStart ps owned out1 pst1
           else bindRegionParamsP sc r liveAtStart ps (bsInsert p owned) outRev pst
    else bindRegionParamsP sc r liveAtStart ps owned outRev pst

processStmtsP : PerceusScope -> RegionId ->
                List (UOpId, BitSet) -> BitSet -> List UOpId -> PState ->
                (BitSet, List UOpId, PState)
processStmtsP _ _ [] owned outRev pst = (owned, outRev, pst)
processStmtsP sc r ((sid, liveAfter) :: rest) owned outRev pst =
  case nmLookup sid pst.nodeMap of
    Nothing => processStmtsP sc r rest owned outRev pst
    Just sCopy =>
      let childBody = case (sCopy.op, sCopy.arg) of
                        (OpArrayBuild, ArgArrayBuild _ bR) => Just bR
                        (OpRange,      ArgRange _ bR)      => Just bR
                        (OpReduce,     ArgReduce _ bR)     => Just bR
                        _                                  => Nothing
          pst1 = case childBody of
                   Just bR => enqueueChildP sc bR bsEmpty False pst
                   Nothing => pst
          roles = scopeRoles sc sid
          need0 = case childBody of
                    Just bR => unionChildMinusParams pst1.rgnMap sc bR bsEmpty
                    Nothing => bsEmpty
          need1 = foldl (markLive sc) need0 roles.borrowed
          need2 = foldl (\acc, c => bsInsert c acc) need1 roles.consumed
          (owned1, out1, pst2) = consumeOperandsP sc r roles liveAfter owned outRev pst1
          (owned2, out2, pst3) = dropDeadP r owned1 liveAfter need2 out1 pst2
          out3 = sid :: out2
          (owned3, out4, pst4) =
            if scopeOwnKind sc sid == VOOwned
              then if bsMember sid sc.promotedFieldOwned
                     then if bsMember sid liveAfter
                            then let (o', p') = emitDupP r sid out3 pst3
                                 in (bsInsert sid owned2, o', p')
                            else (owned2, out3, pst3)
                     else if not (bsMember sid liveAfter)
                            then let (o', p') = emitDropP r sid out3 pst3
                                 in (owned2, o', p')
                            else (bsInsert sid owned2, out3, pst3)
              else (owned2, out3, pst3)
          (owned4, out5, pst5) = dropDeadP r owned3 liveAfter bsEmpty out4 pst4
      in processStmtsP sc r rest owned4 out5 pst5

processRegionP : PerceusScope -> RegionId -> PState -> PState
processRegionP sc r pst =
  case nmLookup r pst.rgnMap of
    Nothing => pst
    Just rn =>
      let (liveAtStart, stmtLives) = computeStmtLives pst.nodeMap pst.rgnMap sc rn
          owned0 = fromMaybe bsEmpty (nmLookup r pst.ownedAtEntry)
          (owned1, out1, pst1) =
            case rn.kind of
              RgnSwitchArm  => dropDeadP r owned0 (scopeLiveIn sc r) bsEmpty [] pst
              RgnWaitResume => dropDeadP r owned0 (scopeLiveIn sc r) bsEmpty [] pst
              RgnWaitCancel => dropDeadP r owned0 (scopeLiveIn sc r) bsEmpty [] pst
              _             => (owned0, [], pst)
          (owned2, out2, pst2) = bindRegionParamsP sc r liveAtStart rn.params owned1 out1 pst1
          (owned3, out3, pst3) = processStmtsP sc r stmtLives owned2 out2 pst2
      in case nmLookup rn.term pst3.nodeMap of
           Nothing => pst3
           Just termCopy =>
             let termRoles = scopeRoles sc rn.term
             in case termCopy.op of
                  OpReturn =>
                    let (ow4, o4, p4) = consumeOperandsP sc r termRoles bsEmpty owned3 out3 pst3
                        (_, o5, p5)   = dropDeadP r ow4 bsEmpty bsEmpty o4 p4
                        rn' = { stmts := reverse o5 } rn
                    in { rgnMap := nmInsert rn'.rgnId rn' p5.rgnMap } p5
                  OpTailCall =>
                    let borAtTail = foldl (markLive sc) bsEmpty termRoles.borrowed
                        demote    = bsIntersects owned3 borAtTail
                        (ow4, o4, p4) = consumeOperandsP sc r termRoles borAtTail owned3 out3 pst3
                    in if demote
                         then let (ow5, o5, p5) = dropDeadP r ow4 borAtTail bsEmpty o4 p4
                                  callNd = { op := OpCall, ty := p5.retTy } termCopy
                                  p5' = { nodeMap := nmInsert callNd.nodeId callNd p5.nodeMap } p5
                                  o6  = rn.term :: o5
                                  (retId, p6) = appendNodeP OpReturn 0 TUnit r [rn.term] ArgNone p5'
                                  (_, o7, p7) = dropDeadP r ow5 bsEmpty bsEmpty o6 p6
                                  rn' = { stmts := reverse o7, term := retId } rn
                              in { rgnMap := nmInsert rn'.rgnId rn' p7.rgnMap } p7
                         else let (_, o5, p5) = dropDeadP r ow4 bsEmpty bsEmpty o4 p4
                                  rn' = { stmts := reverse o5 } rn
                              in { rgnMap := nmInsert rn'.rgnId rn' p5.rgnMap } p5
                  OpSwitch =>
                    case termCopy.arg of
                      ArgSwitch arms defR =>
                        let children = defR :: map Builtin.snd arms
                            liveAny  = foldl (\acc, cr => if bsMember cr sc.scopeSet
                                                            then bsUnion (scopeLiveIn sc cr) acc
                                                            else acc) bsEmpty children
                            (ow4, o4, p4) = dropDeadP r owned3 liveAny bsEmpty out3 pst3
                            p5 = foldl (\st', cr => enqueueChildP sc cr ow4 False st') p4 children
                            rn' = { stmts := reverse o4 } rn
                        in { rgnMap := nmInsert rn'.rgnId rn' p5.rgnMap } p5
                      _ => pst3
                  OpWait =>
                    case termCopy.arg of
                      ArgWait resR canR =>
                        let children = [resR, canR]
                            liveAny  = foldl (\acc, cr => if bsMember cr sc.scopeSet
                                                            then bsUnion (scopeLiveIn sc cr) acc
                                                            else acc) bsEmpty children
                            (ow4, o4, p4) = dropDeadP r owned3 liveAny bsEmpty out3 pst3
                            p5 = foldl (\st', cr => enqueueChildP sc cr ow4 False st') p4 children
                            rn' = { stmts := reverse o4 } rn
                        in { rgnMap := nmInsert rn'.rgnId rn' p5.rgnMap } p5
                      _ => pst3
                  OpJump =>
                    case termCopy.arg of
                      ArgJump targetR =>
                        let keepAcross = unionChildMinusParams pst3.rgnMap sc targetR bsEmpty
                            (ow4, o4, p4) = consumeOperandsP sc r termRoles keepAcross owned3 out3 pst3
                            (ow5, o5, p5) = dropDeadP r ow4 keepAcross bsEmpty o4 p4
                            p6 = enqueueChildP sc targetR ow5 True p5
                            rn' = { stmts := reverse o5 } rn
                        in { rgnMap := nmInsert rn'.rgnId rn' p6.rgnMap } p6
                      _ => pst3
                  _ =>
                    let rn' = { stmts := reverse out3 } rn
                    in { rgnMap := nmInsert rn'.rgnId rn' pst3.rgnMap } pst3

runPerceusForScopeAcc : StrMap (List (Ty, OwnershipMode)) -> FnIndex -> RegionId ->
                        (Ty, NatMap UOpNode, NatMap RegionNode, Nat, List UOpNode, MemoryStats) ->
                        (Ty, NatMap UOpNode, NatMap RegionNode, Nat, List UOpNode, MemoryStats)
runPerceusForScopeAcc fnParamsMap idx scopeRoot (retTy, nMap, rMap, nxtId, newRev, stats0) =
  let sc = analyzePerceusScopeFast fnParamsMap idx scopeRoot
      pst0 = MkPState retTy nMap rMap nxtId newRev stats0
               (nmInsert scopeRoot bsEmpty nmEmpty)
               (bsInsert scopeRoot bsEmpty)
               (bsInsert scopeRoot bsEmpty)
               [scopeRoot] []
      pstFinal = drain sc (S (length sc.scopeRgns)) pst0
  in (retTy, pstFinal.nodeMap, pstFinal.rgnMap, pstFinal.nextId, pstFinal.newNodesRev, pstFinal.stats)
  where
    drain : PerceusScope -> Nat -> PState -> PState
    drain _ Z pst = pst
    drain sc (S k) pst =
      case dequeueRegionP pst of
        Nothing       => pst
        Just (r, pst') => drain sc k (processRegionP sc r pst')

-- 2. FBIP Reset+Reuse pairing using exact 2-pass physical cell sizes matching `core/Mem/Layout.cpp`

-- In `core/Mem/Layout.cpp`, Pass 2 sizes `ZeroWord` `TSum` fields as (0B, A1)
-- and `PureEnum` `TSum` fields as (1B, A1) / (2B, A2), while `Layout.idr`
-- computes 1-pass `tySizeAlign (TSum _) = (8B, A8)`. Computing the exact 2-pass
-- byte size here prevents cross-sum Reset/Reuse size-class mismatches on sums
-- carrying ZeroWord/PureEnum fields (such as specialized `Ord` dictionaries).

mutual
  realTySizeAlign : LayoutTable -> Ty -> SizeAlign
  realTySizeAlign layouts (TProd elems) = realProdSizeAlign layouts elems 0 A1
  realTySizeAlign layouts (TSum sid) =
    case findSum sid layouts of
      Just si =>
        case si.repr of
          SLZeroWord     => MkSizeAlign 0 A1
          SLPureEnum cnt => if cnt <= 256 then MkSizeAlign 1 A1 else MkSizeAlign 2 A2
          _              => MkSizeAlign wordBytes A8
      Nothing => MkSizeAlign wordBytes A8
  realTySizeAlign _ t = scalarSizeAlign t

  realProdSizeAlign : LayoutTable -> List Ty -> Nat -> Align -> SizeAlign
  realProdSizeAlign _ [] off maxAl = MkSizeAlign (alignUp off maxAl) maxAl
  realProdSizeAlign layouts (t :: ts) off maxAl =
    case realTySizeAlign layouts t of
      MkSizeAlign bsz al =>
        realProdSizeAlign layouts ts (alignUp off al + bsz) (maxAlign maxAl al)

-- Every type's byteSize is an exact multiple of its alignment, so descending
-- alignment packing from the 8-byte cell header introduces zero internal gaps.
realCtorTotalBytes : LayoutTable -> CtorLayout -> Nat
realCtorTotalBytes layouts cl =
  if ctorIsAtom cl then ctorTotalBytes cl
  else alignUp (go cellHeaderBytes (ctorFields cl)) A8
  where
    go : Nat -> List FieldSlot -> Nat
    go acc [] = acc
    go acc (s :: ss) = go (acc + (realTySizeAlign layouts s.ty).byteSize) ss

data UniformBytes = UBNone | UBOne Nat | UBMismatch

||| Parsed per-sum reuse table entry: atoms and `< 8`-byte constructors are
||| absent from `ctorSizes` (making illegal reuse targets unrepresentable), and
||| zero-word/pure-enum sums are absent from the outer `NatMap`.
record SumReuseInfo where
  constructor MkSumReuseInfo
  isSingle            : Bool
  ctorSizes           : NatMap Nat
  uniformNonAtomBytes : Maybe Nat

buildReuseTable : LayoutTable -> NatMap SumReuseInfo
buildReuseTable layouts = foldl addSum nmEmpty layouts.sums
  where
    stepUniform : UniformBytes -> Nat -> UniformBytes
    stepUniform UBNone sz = UBOne sz
    stepUniform (UBOne s0) sz = if s0 == sz then UBOne s0 else UBMismatch
    stepUniform UBMismatch _ = UBMismatch

    collectCtors : List CtorLayout -> NatMap Nat -> UniformBytes -> (NatMap Nat, UniformBytes)
    collectCtors [] cm ub = (cm, ub)
    collectCtors (cl :: rest) cm ub =
      if ctorIsAtom cl then collectCtors rest cm ub
      else
        let sz  = realCtorTotalBytes layouts cl
            cm1 = if sz >= cellHeaderBytes then nmInsert cl.ctorId sz cm else cm
            ub1 = stepUniform ub sz
        in collectCtors rest cm1 ub1

    addSum : NatMap SumReuseInfo -> SumLayoutInfo -> NatMap SumReuseInfo
    addSum acc si =
      if si.maxCellBytes == 0 then acc
      else
        let (cm, ub) = collectCtors si.ctors nmEmpty UBNone
            unif = case ub of
                     UBOne sz => if sz >= cellHeaderBytes then Just sz else Nothing
                     _        => Nothing
            info = MkSumReuseInfo (sumKind si == Single) cm unif
        in nmInsert si.sumId info acc

record ReuseState where
  constructor MkReuseState
  nodeMap     : NatMap UOpNode
  rgnMap      : NatMap RegionNode
  nextId      : Nat
  newNodesRev : List UOpNode
  rgnCount    : Nat
  stats       : MemoryStats

findKnownCtorIdFast : ReuseState -> NatMap SumReuseInfo -> RegionId -> UOpId -> Maybe Nat
findKnownCtorIdFast rst reuseTbl walk valId =
  case nmLookup valId rst.nodeMap of
    Nothing => Nothing
    Just vnd =>
      case vnd.ty of
        TSum sid =>
          case (vnd.op, vnd.arg) of
            (OpCon,   ArgCon _ cid _)   => Just cid
            (OpReuse, ArgReuse _ cid _) => Just cid
            _ =>
              case nmLookup sid reuseTbl of
                Just info =>
                  if info.isSingle then Just 0
                  else walkAncestors (S rst.rgnCount) walk
                Nothing => walkAncestors (S rst.rgnCount) walk
        _ => Nothing
  where
    matchArmKey : RegionId -> List (Integer, RegionId) -> Maybe Nat
    matchArmKey _ [] = Nothing
    matchArmKey r ((k, tgt) :: rest) =
      if tgt == r && k >= 0 then Just (cast k) else matchArmKey r rest

    walkAncestors : Nat -> RegionId -> Maybe Nat
    walkAncestors Z _ = Nothing
    walkAncestors (S fuel) cur =
      case nmLookup cur rst.rgnMap of
        Nothing => Nothing
        Just rn =>
          let hit = case rn.parent of
                      Nothing => Nothing
                      Just pr => case nmLookup pr rst.rgnMap of
                        Nothing => Nothing
                        Just prn => case nmLookup prn.term rst.nodeMap of
                          Just pt => case (pt.op, pt.arg, pt.src) of
                            (OpSwitch, ArgSwitch arms _, [scId]) =>
                              case nmLookup scId rst.nodeMap of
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

canReuseCellFast : ReuseState -> NatMap SumReuseInfo -> RegionId -> UOpId -> UOpNode -> Bool
canReuseCellFast rst reuseTbl rgnId deadId conNd =
  case (nmLookup deadId rst.nodeMap, conNd.op, conNd.arg) of
    (Just xNd, OpCon, ArgCon cSid cCid 0) =>
      if isStaticCellFlag conNd.flags || xNd.op == OpConst || isStaticCellFlag xNd.flags
        then False
        else case xNd.ty of
          TSum xSid =>
            case (nmLookup xSid reuseTbl, nmLookup cSid reuseTbl) of
              (Just xInfo, Just cInfo) =>
                case nmLookup cCid cInfo.ctorSizes of
                  Nothing     => False
                  Just cBytes =>
                    case findKnownCtorIdFast rst reuseTbl rgnId deadId of
                      Just knownCid => nmLookup knownCid xInfo.ctorSizes == Just cBytes
                      Nothing       => xInfo.uniformNonAtomBytes == Just cBytes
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
      if v == 0 then acc
      else let acc1 = if prim__and_Bits64 v 1 /= 0 then S acc else acc
           in go k (prim__shr_Bits64 v 1) acc1

reuseUnchangedMaskFast : NatMap UOpNode -> UOpId -> UOpNode -> Bits64
reuseUnchangedMaskFast nodeMap deadId conNd =
  case conNd.arg of
    ArgCon sid cid _ => go sid cid 0 conNd.src 0
    _                => 0
  where
    go : Nat -> Nat -> Nat -> List UOpId -> Bits64 -> Bits64
    go _ _ _ [] acc = acc
    go sid cid idx (fId :: rest) acc =
      if idx >= 64 then acc
      else let bit : Bits64 =
                 case nmLookup fId nodeMap of
                   Just fnd =>
                     case (fnd.op, fnd.arg, fnd.src) of
                       (OpField, ArgField fsid fcid fidx, [cell]) =>
                         if cell == deadId && fsid == sid && fcid == cid && fidx == idx
                           then prim__shl_Bits64 1 (cast (cast {to = Integer} idx))
                           else 0
                       _ => 0
                   Nothing => 0
           in go sid cid (S idx) rest (prim__or_Bits64 acc bit)

findBestConInStmtsFast : ReuseState -> NatMap SumReuseInfo -> RegionId -> UOpId ->
                         List UOpId -> Maybe UOpId
findBestConInStmtsFast rst reuseTbl rgnId deadId stmts = go stmts Nothing
  where
    go : List UOpId -> Maybe (UOpId, Nat) -> Maybe UOpId
    go [] best = map Builtin.fst best
    go (s :: rest) best =
      case nmLookup s rst.nodeMap of
        Nothing => go rest best
        Just cNd =>
          if not (canReuseCellFast rst reuseTbl rgnId deadId cNd) then go rest best
          else let sc = popcount64 (reuseUnchangedMaskFast rst.nodeMap deadId cNd)
                   best1 = case best of
                             Nothing       => Just (s, sc)
                             Just (_, bsc) => if sc > bsc then Just (s, sc) else best
               in go rest best1

turnDropToResetR : UOpNode -> ReuseState -> ReuseState
turnDropToResetR dropNd rst =
  let resetNd = { op := OpReset, ty := TReuseTok, arg := ArgNone } dropNd
      st1 = { dropsInserted := minus rst.stats.dropsInserted 1
            , resetsInserted := S rst.stats.resetsInserted } rst.stats
  in { nodeMap := nmInsert resetNd.nodeId resetNd rst.nodeMap, stats := st1 } rst

rewriteConToReuseR : UOpId -> UOpId -> UOpNode -> ReuseState -> ReuseState
rewriteConToReuseR deadId tokId conNd rst =
  case conNd.arg of
    ArgCon sid cid _ =>
      let mask = reuseUnchangedMaskFast rst.nodeMap deadId conNd
          rNd  = { op := OpReuse, src := tokId :: conNd.src, arg := ArgReuse sid cid mask } conNd
          st1  = { reusesPaired := S rst.stats.reusesPaired } rst.stats
      in { nodeMap := nmInsert rNd.nodeId rNd rst.nodeMap, stats := st1 } rst
    _ => rst

switchArmTargetsR : ReuseState -> RegionId -> List RegionId
switchArmTargetsR rst rgnId =
  case nmLookup rgnId rst.rgnMap of
    Nothing => []
    Just rn =>
      case nmLookup rn.term rst.nodeMap of
        Just tn =>
          case (tn.op, tn.arg) of
            (OpSwitch, ArgSwitch arms defR) => dedup (map Builtin.snd arms ++ [defR]) bsEmpty []
            _ => []
        Nothing => []
  where
    dedup : List RegionId -> BitSet -> List RegionId -> List RegionId
    dedup [] _ accRev = reverse accRev
    dedup (r :: rs) seen accRev =
      if bsMember r seen then dedup rs seen accRev
      else dedup rs (bsInsert r seen) (r :: accRev)

-- Same-region Drop(Full, x) + Con -> Reset(x) + Reuse(tok, ...)

pairSameRegionR : NatMap SumReuseInfo -> RegionId -> ReuseState -> ReuseState
pairSameRegionR reuseTbl rgnId rst0 =
  case nmLookup rgnId rst0.rgnMap of
    Nothing => rst0
    Just rn => walk rn.stmts rst0
  where
    walk : List UOpId -> ReuseState -> ReuseState
    walk [] rst = rst
    walk (s :: afterStmts) rst =
      case nmLookup s rst.nodeMap of
        Nothing => walk afterStmts rst
        Just dropNd =>
          case isFullDropNode dropNd of
            Nothing => walk afterStmts rst
            Just xId =>
              case findBestConInStmtsFast rst reuseTbl rgnId xId afterStmts of
                Nothing => walk afterStmts rst
                Just bestId =>
                  case nmLookup bestId rst.nodeMap of
                    Nothing => walk afterStmts rst
                    Just conNd =>
                      let rst1 = turnDropToResetR dropNd rst
                          rst2 = rewriteConToReuseR xId dropNd.nodeId conNd rst1
                      in walk afterStmts rst2

-- Cross-region switch-arm Drop(Full, x) -> Reset(x) + arm Reuse + sibling Drop(MaybeToken).
-- Computes `directCon` + `hasReuse` bottom-up in ONE O(|arm tree|) walk (matching `Reuse.cpp`).

pairCrossRegionR : NatMap SumReuseInfo -> RegionId -> ReuseState -> ReuseState
pairCrossRegionR reuseTbl rgnId rst0 =
  let rootArms = switchArmTargetsR rst0 rgnId
  in if isNil rootArms then rst0
     else case nmLookup rgnId rst0.rgnMap of
       Nothing => rst0
       Just rn => walk rootArms rn.stmts rst0
  where
    collectArms : Nat -> ReuseState -> UOpId -> List RegionId ->
                  BitSet -> List RegionId -> NatMap UOpId -> BitSet ->
                  (List RegionId, NatMap UOpId, BitSet)
    collectArms _ _ _ [] _ orderRev direct hasR = (orderRev, direct, hasR)
    collectArms Z _ _ _ _ orderRev direct hasR = (orderRev, direct, hasR)
    collectArms (S fuel) rst xId (cr :: work) seen orderRev direct hasR =
      if bsMember cr seen then collectArms fuel rst xId work seen orderRev direct hasR
      else
        let seen1 = bsInsert cr seen
            order1 = cr :: orderRev
        in case nmLookup cr rst.rgnMap of
             Nothing  => collectArms fuel rst xId work seen1 order1 direct hasR
             Just crn =>
               case findBestConInStmtsFast rst reuseTbl cr xId crn.stmts of
                 Just conId =>
                   collectArms fuel rst xId work seen1 order1 (nmInsert cr conId direct) (bsInsert cr hasR)
                 Nothing =>
                   let subArms = switchArmTargetsR rst cr
                   in collectArms fuel rst xId (subArms ++ work) seen1 order1 direct hasR

    propagateUp : ReuseState -> List RegionId -> BitSet -> BitSet
    propagateUp _ [] hasR = hasR
    propagateUp rst (cr :: rest) hasR =
      if bsMember cr hasR then propagateUp rst rest hasR
      else
        let subArms = switchArmTargetsR rst cr
            hasR1   = if bsAnyMember subArms hasR then bsInsert cr hasR else hasR
        in propagateUp rst rest hasR1

    applyArms : Nat -> UOpId -> UOpId -> NatMap UOpId -> BitSet -> List RegionId ->
                ReuseState -> ReuseState
    applyArms _ _ _ _ _ [] rst = rst
    applyArms Z _ _ _ _ _ rst = rst
    applyArms (S fuel) xId tokId direct hasR (cr :: work) rst =
      case nmLookup cr direct of
        Just conId =>
          let rst1 = case nmLookup conId rst.nodeMap of
                       Just conNd => rewriteConToReuseR xId tokId conNd rst
                       Nothing    => rst
          in applyArms fuel xId tokId direct hasR work rst1
        Nothing =>
          if bsMember cr hasR
            then let subArms = switchArmTargetsR rst cr
                 in applyArms fuel xId tokId direct hasR (subArms ++ work) rst
            else
              let rst1 = case nmLookup cr rst.rgnMap of
                           Nothing  => rst
                           Just crn =>
                             let dropTok = rst.nextId
                                 dropNd  = MkUOpNode dropTok OpDrop 0 TUnit cr [tokId] (ArgDrop DropMaybeToken)
                                 crn'    = { stmts := dropTok :: crn.stmts } crn
                                 st'     = { dropsInserted := S rst.stats.dropsInserted } rst.stats
                             in { nodeMap     := nmInsert dropTok dropNd rst.nodeMap
                                , rgnMap      := nmInsert cr crn' rst.rgnMap
                                , nextId      := S dropTok
                                , newNodesRev := dropNd :: rst.newNodesRev
                                , stats       := st' } rst
              in applyArms fuel xId tokId direct hasR work rst1

    walk : List RegionId -> List UOpId -> ReuseState -> ReuseState
    walk _ [] rst = rst
    walk rootArms (s :: rest) rst =
      case nmLookup s rst.nodeMap of
        Nothing => walk rootArms rest rst
        Just dropNd =>
          case isFullDropNode dropNd of
            Nothing => walk rootArms rest rst
            Just xId =>
              let (orderRev, direct, hasR0) = collectArms (S rst.rgnCount) rst xId rootArms bsEmpty [] nmEmpty bsEmpty
                  hasR = propagateUp rst orderRev hasR0
              in if not (bsAnyMember rootArms hasR)
                   then walk rootArms rest rst
                   else let rst1 = turnDropToResetR dropNd rst
                            rst2 = applyArms (S rst1.rgnCount) xId dropNd.nodeId direct hasR rootArms rst1
                        in walk rootArms rest rst2

runReusePairingWith : NatMap SumReuseInfo -> FnGraph -> MemoryStats -> (FnGraph, MemoryStats)
runReusePairingWith reuseTbl fg0 st0 =
  if isNil fg0.nodes || isNil fg0.regions then (fg0, st0)
  else
    let (nMap, nxtId) = buildNMap fg0.nodes nmEmpty 0
        (rMap, rCnt)  = buildRMap fg0.regions nmEmpty 0
        rst0 = MkReuseState nMap rMap nxtId [] rCnt st0
        rgnIds = map (.rgnId) fg0.regions
        rst1 = foldl (\st, rid => pairSameRegionR reuseTbl rid st) rst0 rgnIds
        rst2 = foldl (\st, rid => pairCrossRegionR reuseTbl rid st) rst1 rgnIds
    in if rst2.stats.resetsInserted == st0.resetsInserted
         then (fg0, rst2.stats)
         else
           let nodes' = map (\nd => fromMaybe nd (nmLookup nd.nodeId rst2.nodeMap)) fg0.nodes
                        ++ reverse rst2.newNodesRev
               rgns'  = map (\rn => fromMaybe rn (nmLookup rn.rgnId rst2.rgnMap)) fg0.regions
           in ({ nodes := nodes', regions := rgns' } fg0, rst2.stats)
  where
    buildNMap : List UOpNode -> NatMap UOpNode -> Nat -> (NatMap UOpNode, Nat)
    buildNMap [] acc nxt = (acc, nxt)
    buildNMap (nd :: rest) acc nxt = buildNMap rest (nmInsert nd.nodeId nd acc) (max nxt (S nd.nodeId))

    buildRMap : List RegionNode -> NatMap RegionNode -> Nat -> (NatMap RegionNode, Nat)
    buildRMap [] acc cnt = (acc, cnt)
    buildRMap (rn :: rest) acc cnt = buildRMap rest (nmInsert rn.rgnId rn acc) (S cnt)

public export
runReusePairing : LayoutTable -> FnGraph -> MemoryStats -> (FnGraph, MemoryStats)
runReusePairing layouts fg0 st0 = runReusePairingWith (buildReuseTable layouts) fg0 st0

-- 3. Dead-parameter stripping (O(TotalNodes * log F), matches C++ `eliminateDeadParams`)

totalModuleParams : List FnGraph -> Nat
totalModuleParams [] = 0
totalModuleParams (fg :: rest) = length fg.params + totalModuleParams rest

filterByMask : List Bool -> List a -> List a
filterByMask [] _ = []
filterByMask _ [] = []
filterByMask (True :: ks) (x :: xs) = x :: filterByMask ks xs
filterByMask (False :: ks) (_ :: xs) = filterByMask ks xs

collectCalledFns : List FnGraph -> StrMap ()
collectCalledFns fns = foldl addFn smEmpty fns
  where
    addNode : StrMap () -> UOpNode -> StrMap ()
    addNode acc nd =
      case (nd.op, nd.arg) of
        (OpCall,     ArgCall _ cnm) => smInsert cnm () acc
        (OpTailCall, ArgCall _ cnm) => smInsert cnm () acc
        _                           => acc

    addFn : StrMap () -> FnGraph -> StrMap ()
    addFn acc fg = foldl addNode acc fg.nodes

renumberRootParams : List UOpId -> List UOpNode -> List UOpNode
renumberRootParams keptIds nodes =
  let slotMap = buildSlots 0 keptIds nmEmpty
  in map (upd slotMap) nodes
  where
    buildSlots : Nat -> List UOpId -> NatMap Nat -> NatMap Nat
    buildSlots _ [] acc = acc
    buildSlots i (p :: ps) acc = buildSlots (S i) ps (nmInsert p i acc)

    upd : NatMap Nat -> UOpNode -> UOpNode
    upd slotMap nd =
      case (nd.op, nd.arg) of
        (OpParam, ArgParamSlot _ m) =>
          case nmLookup nd.nodeId slotMap of
            Just newIdx => { arg := ArgParamSlot newIdx m } nd
            Nothing     => nd
        _ => nd

updateRegionInList : RegionNode -> List RegionNode -> List RegionNode
updateRegionInList rn [] = [rn]
updateRegionInList rn (x :: xs) = if x.rgnId == rn.rgnId then rn :: xs else x :: updateRegionInList rn xs

eliminateDeadParamsStep : String -> StrMap () -> List FnGraph -> (List FnGraph, Bool)
eliminateDeadParamsStep entryNm calledFns fns0 =
  let (fns1Rev, strippedMap, changed) = scanFns fns0 [] smEmpty False
  in if not changed then (fns0, False)
     else (map (stripCallsInFn strippedMap) (reverse fns1Rev), True)
  where
    collectUsedIds : List UOpNode -> BitSet
    collectUsedIds ns = foldl (\acc, nd => foldl (\s, u => bsInsert u s) acc nd.src) bsEmpty ns

    scanFns : List FnGraph -> List FnGraph -> StrMap (Nat, List Bool) -> Bool ->
              (List FnGraph, StrMap (Nat, List Bool), Bool)
    scanFns [] accRev sm ch = (accRev, sm, ch)
    scanFns (fg :: rest) accRev sm ch =
      if fg.fnName == "idris_main" || fg.fnName == entryNm || isNil fg.params ||
         isNothing (smLookup fg.fnName calledFns)
        then scanFns rest (fg :: accRev) sm ch
        else case lookupRegion fg.root fg.regions of
          Nothing => scanFns rest (fg :: accRev) sm ch
          Just root =>
            if length root.params /= length fg.params
              then scanFns rest (fg :: accRev) sm ch
              else
                let usedSet = collectUsedIds fg.nodes
                    keep    = map (\pid => bsMember pid usedSet) root.params
                in if all id keep
                     then scanFns rest (fg :: accRev) sm ch
                     else
                       let newParams = filterByMask keep fg.params
                           newRootPs = filterByMask keep root.params
                           nodes'    = renumberRootParams newRootPs fg.nodes
                           root'     = { params := newRootPs } root
                           fg'       = { params := newParams
                                       , nodes := nodes'
                                       , regions := updateRegionInList root' fg.regions } fg
                           sm1       = smInsert fg.fnName (length keep, keep) sm
                       in scanFns rest (fg' :: accRev) sm1 True

    stripNode : StrMap (Nat, List Bool) -> UOpNode -> UOpNode
    stripNode sm nd =
      case (nd.op, nd.arg) of
        (OpCall, ArgCall _ nm) =>
          case smLookup nm sm of
            Just (kLen, keep) => if length nd.src == kLen then { src := filterByMask keep nd.src } nd else nd
            Nothing           => nd
        (OpTailCall, ArgCall _ nm) =>
          case smLookup nm sm of
            Just (kLen, keep) => if length nd.src == kLen then { src := filterByMask keep nd.src } nd else nd
            Nothing           => nd
        _ => nd

    stripCallsInFn : StrMap (Nat, List Bool) -> FnGraph -> FnGraph
    stripCallsInFn sm fg = { nodes := map (stripNode sm) fg.nodes } fg

public export
eliminateDeadParams : UIRModule -> UIRModule
eliminateDeadParams mod =
  let calledFns = collectCalledFns mod.fns
  in { fns := iter (S (totalModuleParams mod.fns)) calledFns mod.fns } mod
  where
    iter : Nat -> StrMap () -> List FnGraph -> List FnGraph
    iter Z _ fns = fns
    iter (S fuel) called fns =
      let (fns1, changed) = eliminateDeadParamsStep mod.entryName called fns
      in if changed then iter fuel called fns1 else fns1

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

hasPrecedingDupRev : NatMap UOpNode -> List UOpId -> UOpId -> Bool
hasPrecedingDupRev _ [] _ = False
hasPrecedingDupRev nodeMap (sid :: rest) val =
  case nmLookup sid nodeMap of
    Nothing => False
    Just nd =>
      if nd.op /= OpDup then False
      else case nd.src of
        (s :: _) => if s == val then True else hasPrecedingDupRev nodeMap rest val
        []       => hasPrecedingDupRev nodeMap rest val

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

reqUniqAt : StrMap (List Bool) -> String -> Nat -> Bool
reqUniqAt tbl nm slot =
  case smLookup nm tbl of
    Just row => fromMaybe False (listAtP slot row)
    Nothing  => False

setReqUniq : String -> Nat -> Nat -> StrMap (List Bool) -> StrMap (List Bool)
setReqUniq nm paramCount slot tbl =
  let base = fromMaybe (replicate paramCount False) (smLookup nm tbl)
  in smInsert nm (setAtBoolP slot True base) tbl

peelFieldsFast : Nat -> NatMap UOpNode -> UOpId -> UOpId
peelFieldsFast Z _ u = u
peelFieldsFast (S k) nodeMap u =
  case nmLookup u nodeMap of
    Just nd =>
      case (nd.op, nd.src) of
        (OpField, s :: _) => peelFieldsFast k nodeMap s
        _                 => u
    Nothing => u

reqArgsOfCall : UOpNode -> StrMap (List Bool) -> List UOpId
reqArgsOfCall cnd tbl =
  case cnd.arg of
    ArgCall _ nm =>
      case smLookup nm tbl of
        Nothing  => []
        Just row => go row cnd.src
    _ => []
  where
    go : List Bool -> List UOpId -> List UOpId
    go [] _ = []
    go _ [] = []
    go (True :: rs) (a :: as) = a :: go rs as
    go (False :: rs) (_ :: as) = go rs as

-- Indexed per-function bundle for O(N log N) uniqueness verification
record UniqFnIdx where
  constructor MkUniqFnIdx
  fg       : FnGraph
  nodeMap  : NatMap UOpNode
  rgnMap   : NatMap RegionNode
  rgnCount : Nat
  mRoot    : Maybe RegionNode
  paramLen : Nat
  dupVals  : BitSet

buildUniqFnIdx : FnGraph -> UniqFnIdx
buildUniqFnIdx fg =
  let (nMap, dups) = scanN fg.nodes nmEmpty bsEmpty
      (rMap, rCnt) = scanR fg.regions nmEmpty 0
  in MkUniqFnIdx fg nMap rMap rCnt (nmLookup fg.root rMap) (length fg.params) dups
  where
    scanN : List UOpNode -> NatMap UOpNode -> BitSet -> (NatMap UOpNode, BitSet)
    scanN [] nm ds = (nm, ds)
    scanN (nd :: rest) nm ds =
      let ds1 = case (nd.op, nd.src) of
                  (OpDup, s :: _) => bsInsert s ds
                  _               => ds
      in scanN rest (nmInsert nd.nodeId nd nm) ds1

    scanR : List RegionNode -> NatMap RegionNode -> Nat -> (NatMap RegionNode, Nat)
    scanR [] rm cnt = (rm, cnt)
    scanR (rn :: rest) rm cnt = scanR rest (nmInsert rn.rgnId rn rm) (S cnt)

initReqUniqTable : List FnGraph -> (StrMap (List Bool), Bool)
initReqUniqTable fns = foldl initFn (smEmpty, False) fns
  where
    hasUniqueSumParam : List (Ty, OwnershipMode) -> Bool
    hasUniqueSumParam [] = False
    hasUniqueSumParam ((TSum _, Unique) :: _) = True
    hasUniqueSumParam (_ :: rest) = hasUniqueSumParam rest

    collectResets : List UOpNode -> BitSet
    collectResets ns = foldl (\acc, nd => case (nd.op, nd.src) of
                                            (OpReset, s :: _) => bsInsert s acc
                                            _                 => acc) bsEmpty ns

    initParams : BitSet -> List (Ty, OwnershipMode) -> List UOpId -> (List Bool, Bool)
    initParams _ [] _ = ([], False)
    initParams rs (_ :: ps) [] =
      let (rest, anyT) = initParams rs ps []
      in (False :: rest, anyT)
    initParams rs ((ty, mode) :: ps) (pId :: pids) =
      let isSum = case ty of TSum _ => True; _ => False
          req   = mode == Unique && isSum && bsMember pId rs
          (rest, anyT) = initParams rs ps pids
      in (req :: rest, req || anyT)

    initFn : (StrMap (List Bool), Bool) -> FnGraph -> (StrMap (List Bool), Bool)
    initFn (tbl, anyT) fg =
      if not (hasUniqueSumParam fg.params) then (tbl, anyT)
      else case lookupRegion fg.root fg.regions of
        Nothing   => (tbl, anyT)
        Just root =>
          let resets = collectResets fg.nodes
              (row, hasOne) = initParams resets fg.params root.params
          in if hasOne then (smInsert fg.fnName row tbl, True) else (tbl, anyT)

propagateReqUniqStep : List UniqFnIdx -> StrMap (List Bool) -> (StrMap (List Bool), Bool)
propagateReqUniqStep fns tbl0 = foldl propFn (tbl0, False) fns
  where
    propArg : UniqFnIdx -> RegionNode -> List UOpId ->
              (StrMap (List Bool), Bool) -> UOpId -> (StrMap (List Bool), Bool)
    propArg ufn root revPrev (tbl, ch) arg =
      let rootSrc = peelFieldsFast 8 ufn.nodeMap arg
      in if hasPrecedingDupRev ufn.nodeMap revPrev rootSrc then (tbl, ch)
         else case findParamSlot root rootSrc of
           Nothing => (tbl, ch)
           Just pi =>
             if reqUniqAt tbl ufn.fg.fnName pi then (tbl, ch)
             else (setReqUniq ufn.fg.fnName ufn.paramLen pi tbl, True)

    propStmts : UniqFnIdx -> RegionNode -> List UOpId -> List UOpId ->
                (StrMap (List Bool), Bool) -> (StrMap (List Bool), Bool)
    propStmts _ _ _ [] st = st
    propStmts ufn root revPrev (sid :: rest) st@(tbl, _) =
      let st1 = case nmLookup sid ufn.nodeMap of
                  Just nd =>
                    if nd.op == OpCall
                      then foldl (propArg ufn root revPrev) st (reqArgsOfCall nd tbl)
                      else st
                  Nothing => st
      in propStmts ufn root (sid :: revPrev) rest st1

    propRegion : UniqFnIdx -> RegionNode -> (StrMap (List Bool), Bool) -> RegionNode ->
                 (StrMap (List Bool), Bool)
    propRegion ufn root st rn =
      let st1@(tbl1, _) = propStmts ufn root [] rn.stmts st
      in case nmLookup rn.term ufn.nodeMap of
           Just tn =>
             if tn.op == OpTailCall
               then foldl (propArg ufn root (reverse rn.stmts)) st1 (reqArgsOfCall tn tbl1)
               else st1
           Nothing => st1

    propFn : (StrMap (List Bool), Bool) -> UniqFnIdx -> (StrMap (List Bool), Bool)
    propFn st ufn =
      case ufn.mRoot of
        Nothing   => st
        Just root => foldl (propRegion ufn root) st ufn.fg.regions

computeReqUniqFixpoint : Nat -> List UniqFnIdx -> StrMap (List Bool) -> StrMap (List Bool)
computeReqUniqFixpoint bound fns initTbl = iter bound initTbl
  where
    iter : Nat -> StrMap (List Bool) -> StrMap (List Bool)
    iter Z tbl = tbl
    iter (S fuel) tbl =
      let (tbl1, changed) = propagateReqUniqStep fns tbl
      in if changed then iter fuel tbl1 else tbl1

isResetOfNodeFast : NatMap UOpNode -> UOpId -> UOpId -> Bool
isResetOfNodeFast nodeMap target sid =
  case nmLookup sid nodeMap of
    Just s => case (s.op, s.src) of
      (OpReset, x :: _) => x == target
      _                 => False
    Nothing => False

isExclusivelyUnpackedFast : UniqFnIdx -> StrMap (List Bool) -> RegionId -> UOpId -> Bool
isExclusivelyUnpackedFast ufn reqUniq rgnId startCur = go 32 startCur
  where
    countFieldReads : UOpId -> Nat -> Nat -> Nat
    countFieldReads parent cid fidx =
      length (filter (\u => case (u.op, u.arg, u.src) of
                              (OpField, ArgField _ ucid ufidx, up :: _) =>
                                up == parent && ucid == cid && ufidx == fidx
                              _ => False) ufn.fg.nodes)

    paramIsUnique : Nat -> Bool
    paramIsUnique slot =
      case listAtP slot ufn.fg.params of
        Just (_, Unique) => True
        _                => reqUniqAt reqUniq ufn.fg.fnName slot

    go : Nat -> UOpId -> Bool
    go Z _ = False
    go (S step) cur =
      case nmLookup cur ufn.nodeMap of
        Nothing => False
        Just nd =>
          case (nd.op, nd.arg, nd.src) of
            (OpField, ArgField _ cid fidx, parent :: _) =>
              if countFieldReads parent cid fidx > 1 then False
              else
                let pnd    = nmLookup parent ufn.nodeMap
                    pi     = ufn.mRoot >>= (\rt => findParamSlot rt parent)
                    uniqP  = maybe False paramIsUnique pi
                    anyDup = bsMember parent ufn.dupVals
                    exclByDef = case pnd of
                                  Just p  => (p.op == OpCall || p.op == OpCon || uniqP) && not anyDup
                                  Nothing => False
                    exclByReset = case pi of
                                    Just slot => reqUniqAt reqUniq ufn.fg.fnName slot &&
                                                 anyScopeAncestorMap ufn.rgnCount ufn.rgnMap rgnId True
                                                   (\a => any (isResetOfNodeFast ufn.nodeMap parent) a.stmts)
                                    Nothing => False
                in if exclByDef || exclByReset then True else go step parent
            _ => False

memoCaptureRequiresUniqFast : UniqFnIdx -> RegionId -> UOpId -> StrMap (List Bool) -> Bool
memoCaptureRequiresUniqFast ufn memoR capParam reqUniq = any checkRegion ufn.fg.regions
  where
    checkStmts : List UOpId -> List UOpId -> Bool
    checkStmts _ [] = False
    checkStmts revPrev (sid :: rest) =
      let hit = case nmLookup sid ufn.nodeMap of
                  Just nd =>
                    if nd.op == OpCall
                      then any (\arg => arg == capParam && not (hasPrecedingDupRev ufn.nodeMap revPrev capParam))
                               (reqArgsOfCall nd reqUniq)
                      else False
                  Nothing => False
      in hit || checkStmts (sid :: revPrev) rest

    checkRegion : RegionNode -> Bool
    checkRegion rn =
      if not (anyScopeAncestorMap ufn.rgnCount ufn.rgnMap rn.rgnId True (\a => a.rgnId == memoR)) then False
      else
        checkStmts [] rn.stmts ||
        (case nmLookup rn.term ufn.nodeMap of
           Just tn =>
             if tn.op == OpTailCall
               then any (\arg => arg == capParam && not (hasPrecedingDupRev ufn.nodeMap (reverse rn.stmts) capParam))
                        (reqArgsOfCall tn reqUniq)
               else False
           Nothing => False)

||| Total interprocedural uniqueness-promise verifier (exact mirror of C++
||| `Reuse.cpp` `checkUniquenessPromises`). Refuses any call or suspension
||| capture that passes a shared value to an in-place rebuilding parameter.
public export
checkUniquenessPromises : UIRModule -> Either UniquenessRefusal ()
checkUniquenessPromises mod =
  let (initTbl, hasAny) = initReqUniqTable mod.fns
  in if not hasAny then Right ()
     else
       let ufns    = map buildUniqFnIdx mod.fns
           reqUniq = computeReqUniqFixpoint (S (totalModuleParams mod.fns)) ufns initTbl
       in checkFns reqUniq ufns
  where
    checkCallArgs : UniqFnIdx -> StrMap (List Bool) -> RegionNode -> List UOpId ->
                    String -> List UOpId -> Either UniquenessRefusal ()
    checkCallArgs _ _ _ _ _ [] = Right ()
    checkCallArgs ufn reqUniq rn revPrev rawCallee (arg :: rest) =
      if hasPrecedingDupRev ufn.nodeMap revPrev arg &&
         not (isExclusivelyUnpackedFast ufn reqUniq rn.rgnId arg)
        then let callee = demangleIdrisFn rawCallee
             in Left (MkUniquenessRefusal
                        ("shared argument passed to in-place parameter of " ++ callee)
                        ("pass an unshared linear value to " ++ callee))
        else checkCallArgs ufn reqUniq rn revPrev rawCallee rest

    checkCallNode : UniqFnIdx -> StrMap (List Bool) -> RegionNode -> List UOpId ->
                    UOpNode -> Either UniquenessRefusal ()
    checkCallNode ufn reqUniq rn revPrev cnd =
      case cnd.arg of
        ArgCall _ nm => checkCallArgs ufn reqUniq rn revPrev nm (reqArgsOfCall cnd reqUniq)
        _            => Right ()

    checkMemoCaptures : UniqFnIdx -> StrMap (List Bool) -> List UOpId ->
                        RegionId -> List (UOpId, UOpId) -> Either UniquenessRefusal ()
    checkMemoCaptures _ _ _ _ [] = Right ()
    checkMemoCaptures ufn reqUniq revPrev memoR ((arg, capParam) :: rest) =
      if hasPrecedingDupRev ufn.nodeMap revPrev arg &&
         memoCaptureRequiresUniqFast ufn memoR capParam reqUniq
        then Left (MkUniquenessRefusal
                     "shared value captured into a suspension that rebuilds it in place"
                     "finish reading the value before capturing it into a suspension")
        else checkMemoCaptures ufn reqUniq revPrev memoR rest

    checkStmts : UniqFnIdx -> StrMap (List Bool) -> RegionNode -> List UOpId ->
                 List UOpId -> Either UniquenessRefusal ()
    checkStmts _ _ _ _ [] = Right ()
    checkStmts ufn reqUniq rn revPrev (sid :: rest) = do
      case nmLookup sid ufn.nodeMap of
        Nothing => Right ()
        Just nd =>
          case nd.op of
            OpCall => checkCallNode ufn reqUniq rn revPrev nd
            OpMemoDelay =>
              case nd.arg of
                ArgMemoDelay _ memoR =>
                  case nmLookup memoR ufn.rgnMap of
                    Just mr => checkMemoCaptures ufn reqUniq revPrev mr.rgnId (zip nd.src mr.params)
                    Nothing => Right ()
                _ => Right ()
            _ => Right ()
      checkStmts ufn reqUniq rn (sid :: revPrev) rest

    checkRegions : UniqFnIdx -> StrMap (List Bool) -> List RegionNode -> Either UniquenessRefusal ()
    checkRegions _ _ [] = Right ()
    checkRegions ufn reqUniq (rn :: rest) = do
      checkStmts ufn reqUniq rn [] rn.stmts
      case nmLookup rn.term ufn.nodeMap of
        Just tn => if tn.op == OpTailCall then checkCallNode ufn reqUniq rn (reverse rn.stmts) tn else Right ()
        Nothing => Right ()
      checkRegions ufn reqUniq rest

    checkFns : StrMap (List Bool) -> List UniqFnIdx -> Either UniquenessRefusal ()
    checkFns _ [] = Right ()
    checkFns reqUniq (ufn :: rest) = do
      checkRegions ufn reqUniq ufn.fg.regions
      checkFns reqUniq rest

-- 5. Top-level memory pass orchestration

runPerceusOnFn : StrMap (List (Ty, OwnershipMode)) -> LayoutTable -> NatMap SumReuseInfo ->
                 FnGraph -> MemoryStats -> (FnGraph, MemoryStats)
runPerceusOnFn fnParamsMap layouts reuseTbl fg0 stats0 =
  if isNil fg0.nodes || isNil fg0.regions then (fg0, stats0)
  else
    let fg1 = anchorFloatingHeapReads fg0 layouts
        idx = buildFnIndex layouts fg1
        isoRoots = map (.rgnId) (filter (\rn => rn.rgnId /= fg1.root && isIsolatedMemRegion rn.kind) fg1.regions)
        scopeRoots = fg1.root :: isoRoots
        (_, nMapF, rMapF, _, newRevF, stats1) =
          foldl (\acc, r => runPerceusForScopeAcc fnParamsMap idx r acc)
                (fg1.retTy, idx.nodeMap, idx.rgnMap, idx.nextNodeId, [], stats0)
                scopeRoots
        nodes2 = map (\nd => fromMaybe nd (nmLookup nd.nodeId nMapF)) fg1.nodes ++ reverse newRevF
        rgns2  = map (\rn => fromMaybe rn (nmLookup rn.rgnId rMapF)) fg1.regions
        fg2    = { nodes := nodes2, regions := rgns2 } fg1
    in runReusePairingWith reuseTbl fg2 stats1

||| Run Perceus RC insertion + FBIP Reset/Reuse pairing WITHOUT borrow inference
||| (preserves caller-specified parameter ownership modes).
public export
runMemoryPassNoBorrow : UIRModule -> LayoutTable -> (UIRModule, MemoryStats)
runMemoryPassNoBorrow mod layouts =
  let fnParamsMap = buildFnParamsMap mod
      reuseTbl    = buildReuseTable layouts
      (fns', st)  = go fnParamsMap reuseTbl mod.fns [] zeroMemoryStats
  in ({ fns := fns' } mod, st)
  where
    go : StrMap (List (Ty, OwnershipMode)) -> NatMap SumReuseInfo ->
         List FnGraph -> List FnGraph -> MemoryStats -> (List FnGraph, MemoryStats)
    go _ _ [] accRev s = (reverse accRev, s)
    go fpm rt (fg :: rest) accRev s =
      let (fg1, s1) = runPerceusOnFn fpm layouts rt fg s
      in go fpm rt rest (fg1 :: accRev) s1

||| Full memory pass: dead-parameter stripping -> interprocedural borrow inference
||| -> floating heap-read anchoring -> Perceus DUP/DROP insertion -> FBIP Reset/Reuse pairing.
public export
runMemoryPassWithStats : UIRModule -> LayoutTable -> (UIRModule, MemoryStats)
runMemoryPassWithStats mod layouts =
  let mod0 = eliminateDeadParams mod
      (mod1, bCount) = runBorrowInference mod0 layouts
      fnParamsMap = buildFnParamsMap mod1
      reuseTbl    = buildReuseTable layouts
      stInit = { borrowParams := bCount } zeroMemoryStats
      (fns', stFinal) = go fnParamsMap reuseTbl mod1.fns [] stInit
  in ({ fns := fns' } mod1, stFinal)
  where
    go : StrMap (List (Ty, OwnershipMode)) -> NatMap SumReuseInfo ->
         List FnGraph -> List FnGraph -> MemoryStats -> (List FnGraph, MemoryStats)
    go _ _ [] accRev s = (reverse accRev, s)
    go fpm rt (fg :: rest) accRev s =
      let (fg1, s1) = runPerceusOnFn fpm layouts rt fg s
      in go fpm rt rest (fg1 :: accRev) s1

public export
runMemoryPass : UIRModule -> LayoutTable -> UIRModule
runMemoryPass mod layouts = Builtin.fst (runMemoryPassWithStats mod layouts)
