-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Contiguous LIFO frame-stack IR builder helpers and per-call-site CPS
||| continuation splitting for non-tail recursive call cycles.
module UOp.Pass.FrameTransform

import Data.Bits
import Data.List
import Data.Maybe
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types
import UOp.Wire
import UOp.Pass.Layout
import UOp.Pass.TailLoop
import UOp.Pass.Rangeify

%default total

-- Canonical frame-stack flags & constants matching `core/UOp/Types.h`

public export
nfFrameStack : Bits16
nfFrameStack = 256

public export
kWordBytes : Nat
kWordBytes = 8

mutual
  public export
  layoutTySizeAlign : LayoutTable -> Ty -> SizeAlign
  layoutTySizeAlign layouts (TSum sid) =
    case findSum sid layouts of
      Just si => case si.repr of
        SLZeroWord   => MkSizeAlign 0 A1
        SLPureEnum c => if c <= 256 then MkSizeAlign 1 A1 else MkSizeAlign 2 A2
        _            => MkSizeAlign wordBytes A8
      Nothing => MkSizeAlign wordBytes A8
  layoutTySizeAlign layouts (TProd elems) = prodLayoutSizeAlign layouts elems 0 A1
  layoutTySizeAlign _ t = scalarSizeAlign t

  prodLayoutSizeAlign : LayoutTable -> List Ty -> Nat -> Align -> SizeAlign
  prodLayoutSizeAlign _ [] off maxAl = MkSizeAlign (alignUp off maxAl) maxAl
  prodLayoutSizeAlign layouts (t :: ts) off maxAl =
    let sa   = layoutTySizeAlign layouts t
        off' = alignUp off sa.align + sa.byteSize
    in prodLayoutSizeAlign layouts ts off' (maxAlign maxAl sa.align)

public export
layoutTySize : LayoutTable -> Ty -> Nat
layoutTySize layouts t = (layoutTySizeAlign layouts t).byteSize

public export
layoutTyAlign : LayoutTable -> Ty -> Align
layoutTyAlign layouts t = (layoutTySizeAlign layouts t).align

public export
alignUpWord : Nat -> Nat
alignUpWord n = alignUp n A8

||| Machine-checked invariant: every frame stack size `alignUpWord off + 8` is
||| always 8-byte aligned and strictly positive (>= 8 bytes for the tag word).
public export
frameSizeAtLeast8 : (off : Nat) -> LTE 8 (alignUpWord off + 8)
frameSizeAtLeast8 off = go (alignUpWord off)
  where
    go : (m : Nat) -> LTE 8 (m + 8)
    go Z     = LTESucc (LTESucc (LTESucc (LTESucc (LTESucc (LTESucc (LTESucc (LTESucc LTEZero)))))))
    go (S k) = lteSuccRight (go k)

-- Frame-cycle SCC metadata & continuation records

public export
record SccMember where
  constructor MkSccMember
  fnIdx      : Nat
  origName   : String
  frName     : String
  origParams : List (Ty, OwnershipMode)
  origRetTy  : Ty
  loopInit   : Maybe (Ty, ConstVal)

public export
record ContRec where
  constructor MkContRec
  tag        : Nat
  retTy      : Ty
  frameBytes : Nat
  fields     : List (Nat, Ty)
  contName   : String
  contFnIdx  : Nat

-- Frame-stack IR builder helpers

public export
makeFrameFn : String -> Ty -> FnGraph
makeFrameFn name retTy =
  MkFnGraph name [] retTy 0 [] [MkRegionNode 0 Nothing RgnFnBody [] [] 0]

public export
addFrameFnParam : Ty -> OwnershipMode -> FnGraph -> (UOpId, FnGraph)
addFrameFnParam ty mode fg =
  let slot = length fg.params
      fg1  = { params := fg.params ++ [(ty, mode)] } fg
      (pid, fg2) = appendFreshNode OpParam 0 ty 0 [] (ArgParamSlot slot mode) fg1
      fg3  = case lookupRegion 0 fg2.regions of
               Just r0 => updateRegionT ({ params := r0.params ++ [pid] } r0) fg2
               Nothing => fg2
  in (pid, fg3)

public export
emitConstI64 : RegionId -> Integer -> FnGraph -> (UOpId, FnGraph)
emitConstI64 r val fg =
  appendFreshNode OpConst 0 (TInt W64 Signed) r [] (ArgConst (CBits W64 Signed (maskBits W64 val))) fg

public export
emitConstUnit : RegionId -> FnGraph -> (UOpId, FnGraph)
emitConstUnit r fg =
  appendFreshNode OpConst 0 TUnit r [] (ArgConst CUnit) fg

public export
emitFrameOp : RegionId -> Ty -> FrameKind -> Nat -> List UOpId -> Bool -> FnGraph -> (UOpId, FnGraph)
emitFrameOp r ty fk bytesOrOff srcs addStmt fg =
  let (nid, fg1) = appendFreshNode OpFrameOp nfFrameStack ty r srcs (ArgFrame fk bytesOrOff) fg
      fg2 = if not addStmt then fg1
            else case lookupRegion r fg1.regions of
              Just rn => updateRegionT ({ stmts := rn.stmts ++ [nid] } rn) fg1
              Nothing => fg1
  in (nid, fg2)

public export
emitSubI64 : RegionId -> UOpId -> Nat -> FnGraph -> (UOpId, FnGraph)
emitSubI64 r lhs imm fg =
  let (cId, fg1) = emitConstI64 r (cast imm) fg
  in appendFreshNode OpAlu 0 (TInt W64 Signed) r [lhs, cId] (ArgAlu AluSub) fg1

public export
emitFrameTailCall : RegionId -> List UOpId -> String -> FnGraph -> (UOpId, FnGraph)
emitFrameTailCall r args callee fg =
  appendFreshNode OpTailCall (nfMustTail .|. nfFrameStack) TUnit r args (ArgCall 0 callee) fg

-- Cheap pure rematerialization predicate (avoids spilling trivial integer/select ops)

isCheapRematOp : UOpNode -> Bool
isCheapRematOp nd =
  if nd.ty == TBig then False
  else case (nd.op, nd.arg) of
    (OpWhere, _) => True
    (OpCast, ArgCast cop) =>
      cop == CastZExt || cop == CastSExt || cop == CastTrunc || cop == CastBitcast
    (OpAlu, ArgAlu aop) =>
      case aop of
        AluNeg    => True; AluBitNot => True; AluNot    => True
        AluAdd    => True; AluSub    => True; AluAnd    => True
        AluOr     => True; AluXor    => True; AluShlU   => True
        AluShrU   => True; AluEq     => True; AluNe     => True
        AluSLt    => True; AluSLe    => True; AluULt    => True
        AluULe    => True; AluMin    => True; AluMax    => True
        _         => False
    _ => False

-- Region / arg-payload helpers

public export
argRegions : ArgPayload -> List RegionId
argRegions (ArgRegion r)       = [r]
argRegions (ArgJump r)         = [r]
argRegions (ArgSwitch arms d)  = d :: map Builtin.snd arms
argRegions (ArgWait r c)       = [r, c]
argRegions (ArgLambda _ r)     = [r]
argRegions (ArgMemoDelay _ r)  = [r]
argRegions (ArgArrayBuild _ r) = [r]
argRegions (ArgRange _ r)      = [r]
argRegions (ArgReduce _ r)     = [r]
argRegions (ArgArrayUpdate r)  = [r]
argRegions _                   = []

lookupRgnMap : RegionId -> List (RegionId, RegionId) -> Maybe RegionId
lookupRgnMap _ [] = Nothing
lookupRgnMap r ((k, v) :: rest) = if r == k then Just v else lookupRgnMap r rest

remapArgRgnMap : List (RegionId, RegionId) -> ArgPayload -> ArgPayload
remapArgRgnMap rm a =
  let lu : RegionId -> RegionId = \r => fromMaybe r (lookupRgnMap r rm)
  in case a of
    ArgRegion r       => ArgRegion (lu r)
    ArgJump r         => ArgJump (lu r)
    ArgSwitch arms d  => ArgSwitch (map (\(k, r) => (k, lu r)) arms) (lu d)
    ArgWait r c       => ArgWait (lu r) (lu c)
    ArgLambda cid r   => ArgLambda cid (lu r)
    ArgMemoDelay f r  => ArgMemoDelay f (lu r)
    ArgArrayBuild k r => ArgArrayBuild k (lu r)
    ArgRange ax r     => ArgRange ax (lu r)
    ArgReduce op r    => ArgReduce op (lu r)
    ArgArrayUpdate r  => ArgArrayUpdate (lu r)
    other             => other

lookupNodeMap : UOpId -> List (UOpId, UOpId) -> Maybe UOpId
lookupNodeMap _ [] = Nothing
lookupNodeMap u ((k, v) :: rest) = if u == k then Just v else lookupNodeMap u rest

isInsideLoop : FnGraph -> RegionId -> Bool
isInsideLoop fg startR = go (S (length fg.regions)) startR
  where
    go : Nat -> RegionId -> Bool
    go Z _ = False
    go (S fuel) cur =
      case lookupRegion cur fg.regions of
        Nothing => False
        Just rn =>
          if rn.kind == RgnLoop then True
          else case rn.parent of
            Nothing => False
            Just p  => go fuel p

-- Find the first non-tail cyclic `OpCall` to an SCC member in a non-loop fn-returning region

findMemberByName : String -> List SccMember -> Maybe SccMember
findMemberByName _ [] = Nothing
findMemberByName nm (m :: ms) = if m.origName == nm then Just m else findMemberByName nm ms

findCyclicCallSite : FnGraph -> List SccMember -> Maybe (RegionNode, Nat, UOpNode, SccMember)
findCyclicCallSite fg members = goRgns fg.regions
  where
    goStmts : RegionNode -> Nat -> List UOpId -> Maybe (RegionNode, Nat, UOpNode, SccMember)
    goStmts _ _ [] = Nothing
    goStmts rn idx (sid :: rest) =
      case lookupNode sid fg.nodes of
        Just nd =>
          case (nd.op, nd.arg) of
            (OpCall, ArgCall _ nm) =>
              case findMemberByName nm members of
                Just mem => Just (rn, idx, nd, mem)
                Nothing  => goStmts rn (S idx) rest
            _ => goStmts rn (S idx) rest
        Nothing => goStmts rn (S idx) rest

    goRgns : List RegionNode -> Maybe (RegionNode, Nat, UOpNode, SccMember)
    goRgns [] = Nothing
    goRgns (rn :: rest) =
      if not (isFnReturningRegion fg rn.rgnId) || isInsideLoop fg rn.rgnId
        then goRgns rest
        else case goStmts rn 0 rn.stmts of
          Just hit => Just hit
          Nothing  => goRgns rest

-- Capture alignment descending sort & layout packing

insertCapDesc : FnGraph -> LayoutTable -> UOpId -> List UOpId -> List UOpId
insertCapDesc _ _ u [] = [u]
insertCapDesc fg layouts u (x :: xs) =
  let au = case lookupNode u fg.nodes of Just nu => alignBytes (layoutTyAlign layouts nu.ty); Nothing => 1
      ax = case lookupNode x fg.nodes of Just nx => alignBytes (layoutTyAlign layouts nx.ty); Nothing => 1
  in if au >= ax then u :: x :: xs else x :: insertCapDesc fg layouts u xs

sortCapsDesc : FnGraph -> LayoutTable -> List UOpId -> List UOpId
sortCapsDesc _ _ [] = []
sortCapsDesc fg layouts (u :: us) = insertCapDesc fg layouts u (sortCapsDesc fg layouts us)

packCaptures : FnGraph -> LayoutTable -> List UOpId -> Nat ->
               (List (UOpId, Nat, Ty), List UOpId, Nat)
packCaptures _ _ [] off = ([], [], off)
packCaptures fg layouts (u :: us) off =
  case lookupNode u fg.nodes of
    Nothing => packCaptures fg layouts us off
    Just un =>
      let sz = layoutTySize layouts un.ty
      in if sz == 0
           then let (st, uc, finOff) = packCaptures fg layouts us off
                in (st, u :: uc, finOff)
           else let off1 = alignUp off (layoutTyAlign layouts un.ty)
                    (st, uc, finOff) = packCaptures fg layouts us (off1 + sz)
                in ((u, off1, un.ty) :: st, uc, finOff)

-- Split ONE cyclic non-tail `OpCall` in `fg0` into a frame-stack push + tailcall + continuation fn

public export
record SplitResult where
  constructor MkSplitResult
  updatedCaller : FnGraph
  newContFn     : FnGraph
  newContRec    : ContRec
  callRetTy     : Ty

public export
splitOneCyclicCallSite : Nat -> Nat -> Nat -> List SccMember -> LayoutTable -> FnGraph ->
                         Maybe SplitResult
splitOneCyclicCallSite sccId nextTag newContFnIdx members layouts fg0 =
  case findCyclicCallSite fg0 members of
    Nothing => Nothing
    Just (rn, foundSi, callNd, calleeMem) =>
      let rgnId     = rn.rgnId
          callId    = callNd.nodeId
          callArgs  = callNd.src
          callRetTy = callNd.ty
          afterStmts = dropPrefixN (S foundSi) rn.stmts
          beforeStmts = take foundSi rn.stmts

          -- 1. Discover all tail regions reachable from statements/term after `callId`
          (tailRgns, strictDesc, clonedJoins) = discoverTailRgns fg0 rgnId (rn.term :: afterStmts)

          -- 2. Pre-call defined nodes (`preStmtOrParam`) & tail-defined pure DAG closure (`tailDef`)
          preStmtOrParam = collectPreNodes fg0 rn beforeStmts
          seedTail = callId :: rn.term :: afterStmts
                     ++ map (.nodeId) (filter (\nd => elem nd.home tailRgns) fg0.nodes)
          tailDef = propagateTailDef (S (length fg0.nodes)) fg0 preStmtOrParam seedTail

          -- 3. Collect captures & constants needed in continuation, then rematerialize cheap floating ops
          (initCaps, initConsts) = collectCapsAndConsts fg0 callId tailDef
          (finalCaps0, rematCaps, finalConsts) =
            rematerializeLoop (S (length initCaps)) fg0 layouts preStmtOrParam tailDef initCaps [] initConsts
          sortedCaps = sortCapsDesc fg0 layouts finalCaps0
          (storedCaps, unitCaps, endOff) = packCaptures fg0 layouts sortedCaps 0
          tagOff     = alignUpWord endOff
          frameBytes = tagOff + kWordBytes
          contName   = "__idr_cont_s" ++ show sccId ++ "_k" ++ show nextTag

          -- 4. Build continuation `FnGraph` (`contFg`)
          (contFg, _) = buildContFn fg0 contName rgnId callId callRetTy rn afterStmts
                          tailRgns clonedJoins tailDef finalConsts rematCaps storedCaps unitCaps
          contRec = MkContRec nextTag callRetTy frameBytes
                      (map (\(_, o, t) => (o, t)) storedCaps) contName newContFnIdx

          -- 5. Rewrite caller (`fg0`) to push frame, store captures + tag, tail-call `calleeMem.frName`
          callerUpdated = rewriteCaller fg0 rn rgnId beforeStmts callArgs calleeMem
                            storedCaps tagOff frameBytes nextTag tailRgns strictDesc tailDef
      in Just (MkSplitResult callerUpdated contFg contRec callRetTy)
  where
    discoverTailRgns : FnGraph -> RegionId -> List UOpId ->
                       (List RegionId, List RegionId, List RegionId)
    discoverTailRgns fg curR seedNodes =
      let initTgts = concatMap (\uid => case lookupNode uid fg.nodes of
                                          Just nd => argRegions nd.arg
                                          Nothing => []) seedNodes
          (work0, tR0, sD0, cJ0) = enqueueRgns initTgts [] [] [] []
      in bfs (S (length fg.regions)) work0 tR0 sD0 cJ0
      where
        enqueueRgns : List RegionId -> List RegionId -> List RegionId -> List RegionId -> List RegionId ->
                      (List RegionId, List RegionId, List RegionId, List RegionId)
        enqueueRgns [] work tR sD cJ = (work, tR, sD, cJ)
        enqueueRgns (tgt :: rest) work tR sD cJ =
          if tgt == curR || elem tgt tR
            then enqueueRgns rest work tR sD cJ
            else case lookupRegion tgt fg.regions of
              Nothing  => enqueueRgns rest work tR sD cJ
              Just trn =>
                let sD1 = if isDescendantOfRgn fg tgt curR then tgt :: sD else sD
                    cJ1 = if not (isDescendantOfRgn fg tgt curR) && trn.kind == RgnJoin
                            then tgt :: cJ else cJ
                in enqueueRgns rest (work ++ [tgt]) (tgt :: tR) sD1 cJ1

        bfs : Nat -> List RegionId -> List RegionId -> List RegionId -> List RegionId ->
              (List RegionId, List RegionId, List RegionId)
        bfs _ [] tR sD cJ = (reverse tR, sD, cJ)
        bfs Z _  tR sD cJ = (reverse tR, sD, cJ)
        bfs (S fuel) (tgt :: work) tR sD cJ =
          case lookupRegion tgt fg.regions of
            Nothing  => bfs fuel work tR sD cJ
            Just trn =>
              let more = concatMap (\uid => case lookupNode uid fg.nodes of
                                              Just nd => argRegions nd.arg
                                              Nothing => []) (trn.term :: trn.stmts)
                  (work1, tR1, sD1, cJ1) = enqueueRgns more work tR sD cJ
              in bfs fuel work1 tR1 sD1 cJ1

    collectPreNodes : FnGraph -> RegionNode -> List UOpId -> List UOpId
    collectPreNodes fg rn preStmts =
      let ancNodes = case rn.parent of
                       Nothing => []
                       Just p  => walkAnc (S (length fg.regions)) p []
      in preStmts ++ rn.params ++ ancNodes
      where
        walkAnc : Nat -> RegionId -> List UOpId -> List UOpId
        walkAnc Z _ acc = acc
        walkAnc (S k) r acc =
          case lookupRegion r fg.regions of
            Nothing  => acc
            Just arn =>
              let acc1 = arn.params ++ arn.stmts ++ acc
              in case arn.parent of
                   Nothing => acc1
                   Just p  => walkAnc k p acc1

    propagateTailDef : Nat -> FnGraph -> List UOpId -> List UOpId -> List UOpId
    propagateTailDef Z _ _ td = td
    propagateTailDef (S fuel) fg pre td =
      let added = mapMaybe (\nd =>
                    if elem nd.nodeId td || elem nd.nodeId pre
                       || opRole nd.op /= RolePure || nd.op == OpParam || nd.op == OpConst
                      then Nothing
                      else if any (\s => elem s td) nd.src then Just nd.nodeId else Nothing) fg.nodes
      in if isNil added then td else propagateTailDef fuel fg pre (added ++ td)

    collectCapsAndConsts : FnGraph -> UOpId -> List UOpId -> (List UOpId, List UOpId)
    collectCapsAndConsts fg cId td = foldl stepNode ([], []) fg.nodes
      where
        stepSrc : (List UOpId, List UOpId) -> UOpId -> (List UOpId, List UOpId)
        stepSrc (caps, consts) s =
          if elem s td then (caps, consts)
          else case lookupNode s fg.nodes of
            Nothing => (caps, consts)
            Just sn =>
              if sn.op == OpConst
                then (caps, if elem s consts then consts else s :: consts)
                else (if elem s caps then caps else caps ++ [s], consts)

        stepNode : (List UOpId, List UOpId) -> UOpNode -> (List UOpId, List UOpId)
        stepNode acc nd =
          if not (elem nd.nodeId td) || nd.nodeId == cId then acc
          else foldl stepSrc acc nd.src

    rematerializeLoop : Nat -> FnGraph -> LayoutTable -> List UOpId -> List UOpId ->
                        List UOpId -> List UOpId -> List UOpId ->
                        (List UOpId, List UOpId, List UOpId)
    rematerializeLoop Z _ _ _ _ caps remat consts = (caps, remat, consts)
    rematerializeLoop (S fuel) fg lts pre td caps remat consts =
      let canRemat : UOpId -> Bool
          canRemat u =
            not (elem u pre) &&
            case lookupNode u fg.nodes of
              Nothing => False
              Just un =>
                layoutTySize lts un.ty > 0 && isCheapRematOp un &&
                all (\s => elem s td || elem s caps || elem s remat ||
                           case lookupNode s fg.nodes of Just sn => sn.op == OpConst; Nothing => False)
                    un.src
          picked = filter canRemat caps
      in if isNil picked then (caps, remat, consts)
         else
           let caps1   = filter (\u => not (elem u picked)) caps
               remat1  = picked ++ remat
               newCsts = concatMap (\u => case lookupNode u fg.nodes of
                                            Just un => filter (\s => case lookupNode s fg.nodes of
                                                                       Just sn => sn.op == OpConst
                                                                       Nothing => False) un.src
                                            Nothing => []) picked
               consts1 = foldl (\acc, c => if elem c acc then acc else c :: acc) consts newCsts
           in rematerializeLoop fuel fg lts pre td caps1 remat1 consts1

    buildContFn : FnGraph -> String -> RegionId -> UOpId -> Ty -> RegionNode -> List UOpId ->
                  List RegionId -> List RegionId -> List UOpId -> List UOpId -> List UOpId ->
                  List (UOpId, Nat, Ty) -> List UOpId -> (FnGraph, List (UOpId, UOpId))
    buildContFn fg cName origR cId cRetTy origRn afterStmts tRgns cJoins td consts remat sCaps uCaps =
      let cf0 = makeFrameFn cName TUnit
          (cf1, nm1) = addCapParams sCaps cf0 []
          (callParam, cf2) = addFrameFnParam cRetTy Owned cf1
          nm2 = (cId, callParam) :: nm1
          (cf3, nm3) = addUnitCaps uCaps cf2 nm2
          (cf4, rm1) = allocTailRegions tRgns cf3 [(origR, 0)]
          cf5 = setTailParents tRgns cJoins rm1 cf4
          (cf6, nm4, cloneStart) = cloneNeededNodes fg cId td consts remat rm1 cf5 nm3
          cf7 = patchClonedNodes cloneStart nm4 rm1 cf6
          (cf8, joinStmts) = emitClonedJoins cJoins rm1 cf7 []
          rootStmts' = joinStmts ++ map (\s => fromMaybe s (lookupNodeMap s nm4)) afterStmts
          rootTerm'  = fromMaybe origRn.term (lookupNodeMap origRn.term nm4)
          cf9 = case lookupRegion 0 cf8.regions of
                  Just r0 => updateRegionT ({ stmts := rootStmts', term := rootTerm' } r0) cf8
                  Nothing => cf8
          cf10 = populateTailRegions tRgns rm1 nm4 cf9
      in (cf10, nm4)
      where
        addCapParams : List (UOpId, Nat, Ty) -> FnGraph -> List (UOpId, UOpId) ->
                       (FnGraph, List (UOpId, UOpId))
        addCapParams [] f nm = (f, nm)
        addCapParams ((origU, _, fTy) :: rest) f nm =
          let (p, f1) = addFrameFnParam fTy Owned f
          in addCapParams rest f1 ((origU, p) :: nm)

        addUnitCaps : List UOpId -> FnGraph -> List (UOpId, UOpId) -> (FnGraph, List (UOpId, UOpId))
        addUnitCaps [] f nm = (f, nm)
        addUnitCaps (u :: us) f nm =
          let (cNew, f1) = case lookupNode u fg.nodes of
                             Just un => case un.ty of
                               TSum sid => appendFreshNode OpConst 0 un.ty 0 [] (ArgConst (CAtom sid 0)) f
                               _        => emitConstUnit 0 f
                             Nothing => emitConstUnit 0 f
          in addUnitCaps us f1 ((u, cNew) :: nm)

        allocTailRegions : List RegionId -> FnGraph -> List (RegionId, RegionId) ->
                           (FnGraph, List (RegionId, RegionId))
        allocTailRegions [] f rm = (f, rm)
        allocTailRegions (cr :: rest) f rm =
          let newR = nextRegionIdT f
              kind = case lookupRegion cr fg.regions of Just r => r.kind; Nothing => RgnSwitchArm
              f1   = { regions := f.regions ++ [MkRegionNode newR Nothing kind [] [] 0] } f
          in allocTailRegions rest f1 ((cr, newR) :: rm)

        setTailParents : List RegionId -> List RegionId -> List (RegionId, RegionId) -> FnGraph -> FnGraph
        setTailParents [] _ _ f = f
        setTailParents (cr :: rest) cJs rm f =
          let f1 = case (lookupRegion cr fg.regions, lookupRgnMap cr rm) of
                     (Just oR, Just newR) =>
                       let parR = if elem cr cJs then 0
                                  else case oR.parent >>= (\p => lookupRgnMap p rm) of
                                         Just mp => mp
                                         Nothing => 0
                       in case lookupRegion newR f.regions of
                            Just dstR => updateRegionT ({ parent := Just parR } dstR) f
                            Nothing   => f
                     _ => f
          in setTailParents rest cJs rm f1

        cloneNeededNodes : FnGraph -> UOpId -> List UOpId -> List UOpId -> List UOpId ->
                           List (RegionId, RegionId) -> FnGraph -> List (UOpId, UOpId) ->
                           (FnGraph, List (UOpId, UOpId), Nat)
        cloneNeededNodes srcFg skipId tdList cList rList rm dstFg nm0 =
          let startLen = length dstFg.nodes
              (dst1, nm1) = go srcFg.nodes dstFg nm0
          in (dst1, nm1, startLen)
          where
            go : List UOpNode -> FnGraph -> List (UOpId, UOpId) -> (FnGraph, List (UOpId, UOpId))
            go [] f nm = (f, nm)
            go (nd :: rest) f nm =
              if nd.nodeId == skipId || (not (elem nd.nodeId tdList) && not (elem nd.nodeId cList) && not (elem nd.nodeId rList))
                then go rest f nm
                else let h = fromMaybe 0 (lookupRgnMap nd.home rm)
                         (nid, f1) = appendFreshNode nd.op nd.flags nd.ty h nd.src nd.arg f
                     in go rest f1 ((nd.nodeId, nid) :: nm)

        patchClonedNodes : Nat -> List (UOpId, UOpId) -> List (RegionId, RegionId) -> FnGraph -> FnGraph
        patchClonedNodes startIdx nm rm f =
          { nodes := go 0 f.nodes } f
          where
            go : Nat -> List UOpNode -> List UOpNode
            go _ [] = []
            go idx (nd :: rest) =
              let nd1 = if idx < startIdx then nd
                        else { src := map (\s => fromMaybe s (lookupNodeMap s nm)) nd.src
                             , arg := remapArgRgnMap rm nd.arg } nd
              in nd1 :: go (S idx) rest

        emitClonedJoins : List RegionId -> List (RegionId, RegionId) -> FnGraph -> List UOpId ->
                          (FnGraph, List UOpId)
        emitClonedJoins [] _ f acc = (f, reverse acc)
        emitClonedJoins (cr :: rest) rm f acc =
          let mappedR = fromMaybe 0 (lookupRgnMap cr rm)
              (jid, f1) = appendFreshNode OpJoin 0 TUnit 0 [] (ArgRegion mappedR) f
          in emitClonedJoins rest rm f1 (jid :: acc)

        populateTailRegions : List RegionId -> List (RegionId, RegionId) -> List (UOpId, UOpId) -> FnGraph -> FnGraph
        populateTailRegions [] _ _ f = f
        populateTailRegions (cr :: rest) rm nm f =
          let f1 = case (lookupRegion cr fg.regions, lookupRgnMap cr rm) of
                     (Just oR, Just newR) =>
                       case lookupRegion newR f.regions of
                         Just dstR =>
                           let ps' = map (\p => fromMaybe p (lookupNodeMap p nm)) oR.params
                               ss' = map (\s => fromMaybe s (lookupNodeMap s nm)) oR.stmts
                               t'  = fromMaybe oR.term (lookupNodeMap oR.term nm)
                           in updateRegionT ({ params := ps', stmts := ss', term := t' } dstR) f
                         Nothing => f
                     _ => f
          in populateTailRegions rest rm nm f1

    rewriteCaller : FnGraph -> RegionNode -> RegionId -> List UOpId -> List UOpId -> SccMember ->
                    List (UOpId, Nat, Ty) -> Nat -> Nat -> Nat ->
                    List RegionId -> List RegionId -> List UOpId -> FnGraph
    rewriteCaller fg origRn rId preStmts cArgs cMem sCaps tOff fBytes tagVal tRgns sDesc td =
      let kept0 = filter (\sid => case lookupNode sid fg.nodes of
                                    Just sn => not (isDeadJoin sn)
                                    Nothing => True) preStmts
          (fpId, fg1) = emitFrameOp rId (TInt W64 Signed) FramePush fBytes [] False fg
          (storeIds, fg2) = emitCapStores rId fpId sCaps fg1 []
          (tagC, fg3) = emitConstI64 rId (cast tagVal) fg2
          (tagSt, fg4) = emitFrameOp rId TUnit FrameFieldStore tOff [fpId, tagC] False fg3
          keptFinal = kept0 ++ (fpId :: storeIds ++ [tagSt])
          (tailArgs, fg5) =
            case cMem.loopInit of
              Nothing => (cArgs, fg4)
              Just (iTy, iCv) =>
                let (ic, f') = appendFreshNode OpConst 0 iTy rId [] (ArgConst iCv) fg4
                in (ic :: cArgs, f')
          (tcId, fg6) = emitFrameTailCall rId tailArgs cMem.frName fg5
          fg7 = updateRegionT ({ stmts := keptFinal, term := tcId } origRn) fg6
          rgnsPruned  = filter (\r => not (elem r.rgnId sDesc)) fg7.regions
          nodesPruned = filter (\n => not (isDeadJoin n) &&
                                      not (elem n.nodeId td &&
                                           not (elem n.home tRgns && not (elem n.home sDesc)))) fg7.nodes
      in { regions := rgnsPruned, nodes := nodesPruned } fg7
      where
        isDeadJoin : UOpNode -> Bool
        isDeadJoin sn = case (sn.op, sn.arg) of
          (OpJoin, ArgRegion jr) => elem jr sDesc
          _                      => False

        emitCapStores : RegionId -> UOpId -> List (UOpId, Nat, Ty) -> FnGraph -> List UOpId ->
                        (List UOpId, FnGraph)
        emitCapStores _ _ [] f acc = (reverse acc, f)
        emitCapStores r fp ((origU, fOff, _) :: rest) f acc =
          let (stId, f1) = emitFrameOp r TUnit FrameFieldStore fOff [fp, origU] False f
          in emitCapStores r fp rest f1 (stId :: acc)
