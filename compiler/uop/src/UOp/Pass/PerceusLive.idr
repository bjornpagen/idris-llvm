-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Floating heap-read anchoring, operand borrow/consume classification,
||| cross-region extracted-field ownership promotion, and fuel-free
||| Knaster-Tarski backward liveness fixpoint for Perceus.
module UOp.Pass.PerceusLive

import Data.List
import Data.Maybe
import UOp.Arena
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Types
import UOp.Wire
import UOp.Pass.Layout
import UOp.Pass.Borrow

%default total

-- Small flat set / assoc helpers

public export
setAdd : Eq a => a -> List a -> List a
setAdd x xs = if elem x xs then xs else x :: xs

public export
setUnion : Eq a => List a -> List a -> List a
setUnion [] ys = ys
setUnion (x :: xs) ys = setUnion xs (setAdd x ys)

public export
setRemove : Eq a => a -> List a -> List a
setRemove _ [] = []
setRemove x (y :: ys) = if x == y then setRemove x ys else y :: setRemove x ys

public export
setDiff : Eq a => List a -> List a -> List a
setDiff xs [] = xs
setDiff xs (y :: ys) = setDiff (setRemove y xs) ys

public export
setInter : Eq a => List a -> List a -> List a
setInter [] _ = []
setInter (x :: xs) ys = if elem x ys then x :: setInter xs ys else setInter xs ys

public export
setEq : Eq a => List a -> List a -> Bool
setEq xs ys = all (\x => elem x ys) xs && all (\y => elem y xs) ys

assocGet : Eq k => k -> List (k, v) -> Maybe v
assocGet _ [] = Nothing
assocGet k ((k', v) :: rest) = if k == k' then Just v else assocGet k rest

assocSet : Eq k => k -> v -> List (k, v) -> List (k, v)
assocSet k v [] = [(k, v)]
assocSet k v ((k', v') :: rest) = if k == k' then (k, v) :: rest else (k', v') :: assocSet k v rest

-- 1. Floating heap-read & tracked-pure anchoring

insertAtPos : Nat -> a -> List a -> List a
insertAtPos _ x [] = [x]
insertAtPos Z x ys = x :: ys
insertAtPos (S k) x (y :: ys) = y :: insertAtPos k x ys

findPosInList : UOpId -> Nat -> List UOpId -> Maybe Nat
findPosInList _ _ [] = Nothing
findPosInList u idx (x :: xs) = if u == x then Just idx else findPosInList u (S idx) xs

sortNats : List Nat -> List Nat
sortNats [] = []
sortNats (x :: xs) = insertNat x (sortNats xs)
  where
    insertNat : Nat -> List Nat -> List Nat
    insertNat v [] = [v]
    insertNat v (y :: ys) = if v <= y then v :: y :: ys else y :: insertNat v ys

needsAnchoring : FnGraph -> LayoutTable -> List UOpId -> UOpNode -> Bool
needsAnchoring fg layouts scheduled nd =
  if elem nd.nodeId scheduled then False
  else nd.op == OpField
    || nd.op == OpTag
    || nd.op == OpArrayIndex
    || (nd.op == OpCast && nd.ty == TBig)
    || (opRole nd.op == RolePure && nd.op /= OpConst &&
        any (\s => case lookupNode s fg.nodes of
                     Just sn => isTrackedLayoutTy sn.ty layouts
                     Nothing => False) nd.src)

computeAnchorPos : FnGraph -> List UOpId -> UOpNode -> Nat
computeAnchorPos fg stmts fnd = go (S (length fg.nodes)) fnd.src [] 0
  where
    go : Nat -> List UOpId -> List UOpId -> Nat -> Nat
    go _ [] _ pos = pos
    go Z _ _ pos = pos
    go (S fuel) (s :: work) vis pos =
      if elem s vis then go fuel work vis pos
      else case findPosInList s 0 stmts of
        Just idx => go fuel work (s :: vis) (max pos (S idx))
        Nothing =>
          case lookupNode s fg.nodes of
            Just sn =>
              if opRole sn.op == RolePure
                then go fuel (sn.src ++ work) (s :: vis) pos
                else go fuel work (s :: vis) pos
            Nothing => go fuel work (s :: vis) pos

||| Anchor unscheduled heap-reading pure ops (`OpField`, `OpTag`, `OpArrayIndex`),
||| `TBig` casts, and pure ops with tracked operands into their home region's `stmts`
||| in causal order so Perceus drops containers only after every read completes.
public export
anchorFloatingHeapReads : FnGraph -> LayoutTable -> FnGraph
anchorFloatingHeapReads fg layouts =
  let scheduled = concatMap (.stmts) fg.regions
      rgns' = map (anchorRegion scheduled) fg.regions
  in { regions := rgns' } fg
  where
    insertAll : List UOpId -> List UOpId -> List UOpId
    insertAll [] stmts = stmts
    insertAll (fid :: rest) stmts =
      case lookupNode fid fg.nodes of
        Nothing  => insertAll rest stmts
        Just fnd =>
          let pos = computeAnchorPos fg stmts fnd
          in insertAll rest (insertAtPos pos fid stmts)

    anchorRegion : List UOpId -> RegionNode -> RegionNode
    anchorRegion scheduled rn =
      let flt = sortNats (map (.nodeId)
                  (filter (\nd => nd.home == rn.rgnId && needsAnchoring fg layouts scheduled nd)
                          fg.nodes))
      in { stmts := insertAll flt rn.stmts } rn

-- 2. Operand borrow/consume classification (ZERO string comparisons for ExtSym!)

public export
record OperandRoles where
  constructor MkOperandRoles
  consumed : List UOpId
  borrowed : List UOpId

collectFloatingPureDeps : FnGraph -> LayoutTable -> List UOpId -> UOpId -> List UOpId
collectFloatingPureDeps fg layouts scheduled rootVal =
  go (S (length fg.nodes)) [rootVal] [] []
  where
    go : Nat -> List UOpId -> List UOpId -> List UOpId -> List UOpId
    go _ [] _ acc = acc
    go Z _ _ acc = acc
    go (S fuel) (cur :: work) seen acc =
      if elem cur seen then go fuel work seen acc
      else case lookupNode cur fg.nodes of
        Nothing => go fuel work (cur :: seen) acc
        Just nd =>
          if nd.op == OpParam || elem cur scheduled || opRole nd.op /= RolePure
            then go fuel work (cur :: seen) acc
            else let trackedSrcs = filter (\s => case lookupNode s fg.nodes of
                                                   Just sn => isTrackedLayoutTy sn.ty layouts && not (isImmortalVal sn)
                                                   Nothing => False) nd.src
                 in go fuel (nd.src ++ work) (cur :: seen) (trackedSrcs ++ acc)

lookupFnParams : String -> List FnGraph -> Maybe (List (Ty, OwnershipMode))
lookupFnParams _ [] = Nothing
lookupFnParams nm (f :: fs) = if f.fnName == nm then Just f.params else lookupFnParams nm fs

paramModeAt : Nat -> List (Ty, OwnershipMode) -> OwnershipMode
paramModeAt _ [] = Owned
paramModeAt Z ((_, m) :: _) = m
paramModeAt (S k) (_ :: ps) = paramModeAt k ps

public export
classifyNodeOperands : UIRModule -> FnGraph -> LayoutTable -> List UOpId -> UOpNode -> OperandRoles
classifyNodeOperands mod fg layouts scheduled nd =
  case nd.op of
    OpCon       => addAll False nd.src emptyRoles
    OpMemoDelay => addAll False nd.src emptyRoles
    OpReuse     => case nd.src of
                     (_ :: fs) => addAll False fs emptyRoles
                     []        => emptyRoles
    OpReset     => addFirst False nd.src emptyRoles
    OpDrop      => addFirst False nd.src emptyRoles
    OpReturn    => addFirst False nd.src emptyRoles
    OpMemoForce =>
      let isBorrow = case nd.arg of ArgMemoForce MemoConsume _ => False; _ => True
      in addFirst isBorrow nd.src emptyRoles
    OpHole =>
      case nd.arg of
        ArgHole HoleFill =>
          case nd.src of
            (_ :: val :: _) => addRole False val emptyRoles
            _               => emptyRoles
        _ => addAll True nd.src emptyRoles
    OpExchange =>
      case nd.src of
        [a, b, c] => addRole False c (addRole True b (addRole True a emptyRoles))
        [a, b]    => addRole True b (addRole True a emptyRoles)
        _         => addAll True nd.src emptyRoles
    OpStrWrite =>
      case nd.src of
        (b :: rest) => addAll True rest (addRole False b emptyRoles)
        []          => emptyRoles
    OpCall =>
      case nd.arg of
        ArgCall _ nm => addByModes (lookupFnParams nm mod.fns) 0 nd.src emptyRoles
        _            => addAll False nd.src emptyRoles
    OpTailCall =>
      case nd.arg of
        ArgCall _ nm => addByModes (lookupFnParams nm mod.fns) 0 nd.src emptyRoles
        _            => addAll False nd.src emptyRoles
    OpExtCall =>
      case nd.arg of
        ArgExtSym sid nm =>
          let mps = case resolveBuiltinSym sid nm of
                      Just bs => Just (builtinExtSym bs).params
                      Nothing => Nothing
          in addByModes mps 0 nd.src emptyRoles
        _ => addAll False nd.src emptyRoles
    OpJump =>
      case nd.arg of
        ArgJump targetR =>
          let targetModes = case lookupRegion targetR fg.regions of
                              Nothing => []
                              Just trn => map (\p => case lookupNode p fg.nodes of
                                                       Just pn => case pn.arg of
                                                         ArgParamSlot _ m => (pn.ty, m)
                                                         _                => (pn.ty, Owned)
                                                       Nothing => (TUnit, Owned)) trn.params
          in addByModes (Just targetModes) 0 nd.src emptyRoles
        _ => emptyRoles
    OpLoop => emptyRoles
    _      => addAll True nd.src emptyRoles
  where
    emptyRoles : OperandRoles
    emptyRoles = MkOperandRoles [] []

    addRole : Bool -> UOpId -> OperandRoles -> OperandRoles
    addRole isBorrow u r =
      let tracked = case lookupNode u fg.nodes of
                      Just sn => isTrackedLayoutTy sn.ty layouts && not (isImmortalVal sn)
                      Nothing => False
          r1 = if tracked
                 then if isBorrow
                        then { borrowed := r.borrowed ++ [u] } r
                        else { consumed := r.consumed ++ [u] } r
                 else r
          deps = collectFloatingPureDeps fg layouts scheduled u
      in { borrowed := r1.borrowed ++ deps } r1

    addAll : Bool -> List UOpId -> OperandRoles -> OperandRoles
    addAll _ [] r = r
    addAll b (u :: us) r = addAll b us (addRole b u r)

    addFirst : Bool -> List UOpId -> OperandRoles -> OperandRoles
    addFirst _ [] r = r
    addFirst b (u :: _) r = addRole b u r

    addByModes : Maybe (List (Ty, OwnershipMode)) -> Nat -> List UOpId -> OperandRoles -> OperandRoles
    addByModes _ _ [] r = r
    addByModes mps idx (u :: us) r =
      let isBorrow = case mps of
                       Just ps => paramModeAt idx ps == Borrow
                       Nothing => False
      in addByModes mps (S idx) us (addRole isBorrow u r)

-- 3. Scope region discovery, ancestor helpers, field promotion & backward liveness

public export
anyScopeAncestor : FnGraph -> RegionId -> Bool -> (RegionNode -> Bool) -> Bool
anyScopeAncestor fg startR includeSelf pred = go (S (length fg.regions)) startR True
  where
    go : Nat -> RegionId -> Bool -> Bool
    go Z _ _ = False
    go (S k) cur first =
      case lookupRegion cur fg.regions of
        Nothing => False
        Just rn =>
          if (includeSelf || not first) && pred rn then True
          else if isIsolatedMemRegion rn.kind then False
          else case rn.parent of
            Nothing => False
            Just p  => go k p False

public export
record PerceusScope where
  constructor MkPerceusScope
  scopeRoot          : RegionId
  scopeRgns          : List RegionId
  ownKindMap         : List (UOpId, ValOwnKind)
  viewContainersMap  : List (UOpId, List UOpId)
  promotedFieldOwned : List UOpId
  scheduled          : List UOpId
  liveInMap          : List (RegionId, List UOpId)

public export
scopeOwnKind : PerceusScope -> UOpId -> ValOwnKind
scopeOwnKind sc u = fromMaybe VOUnmanaged (assocGet u sc.ownKindMap)

public export
scopeViewContainers : PerceusScope -> UOpId -> List UOpId
scopeViewContainers sc u = fromMaybe [] (assocGet u sc.viewContainersMap)

public export
scopeLiveIn : PerceusScope -> RegionId -> List UOpId
scopeLiveIn sc r = fromMaybe [] (assocGet r sc.liveInMap)

public export
markLive : PerceusScope -> List UOpId -> UOpId -> List UOpId
markLive sc live0 rootVal = go (S (length sc.ownKindMap)) [rootVal] live0
  where
    go : Nat -> List UOpId -> List UOpId -> List UOpId
    go _ [] live = live
    go Z _ live = live
    go (S fuel) (cur :: work) live =
      if scopeOwnKind sc cur == VOUnmanaged || elem cur live
        then go fuel work live
        else go fuel (scopeViewContainers sc cur ++ work) (cur :: live)

public export
markRoles : PerceusScope -> OperandRoles -> List UOpId -> List UOpId
markRoles sc roles live0 =
  let l1 = foldl (markLive sc) live0 roles.consumed
  in foldl (markLive sc) l1 roles.borrowed

public export
unionChildMinusParams : FnGraph -> PerceusScope -> RegionId -> List UOpId -> List UOpId
unionChildMinusParams fg sc childR live0 =
  if not (elem childR sc.scopeRgns) then live0
  else let u1 = setUnion (scopeLiveIn sc childR) live0
       in case lookupRegion childR fg.regions of
            Nothing  => u1
            Just crn => setDiff u1 crn.params

public export
stepBackwardStmt : UIRModule -> FnGraph -> LayoutTable -> PerceusScope -> UOpId ->
                   List UOpId -> List UOpId
stepBackwardStmt mod fg layouts sc sid live0 =
  let live1 = setRemove sid live0
  in case lookupNode sid fg.nodes of
       Nothing => live1
       Just sn =>
         let live2 = case (sn.op, sn.arg) of
                       (OpArrayBuild, ArgArrayBuild _ bR) => unionChildMinusParams fg sc bR live1
                       (OpRange,      ArgRange _ bR)      => unionChildMinusParams fg sc bR live1
                       (OpReduce,     ArgReduce _ bR)     => unionChildMinusParams fg sc bR live1
                       _                                  => live1
             roles = classifyNodeOperands mod fg layouts sc.scheduled sn
         in markRoles sc roles live2

public export
computeTermLive : UIRModule -> FnGraph -> LayoutTable -> PerceusScope -> RegionNode -> List UOpId
computeTermLive mod fg layouts sc rn =
  case lookupNode rn.term fg.nodes of
    Nothing => []
    Just tn =>
      let live0 = case (tn.op, tn.arg) of
                    (OpSwitch, ArgSwitch arms defR) =>
                      foldl (\acc, r => if elem r sc.scopeRgns then setUnion (scopeLiveIn sc r) acc else acc)
                            [] (defR :: map Builtin.snd arms)
                    (OpWait, ArgWait resR canR) =>
                      foldl (\acc, r => if elem r sc.scopeRgns then setUnion (scopeLiveIn sc r) acc else acc)
                            [] [resR, canR]
                    (OpJump, ArgJump targetR) =>
                      unionChildMinusParams fg sc targetR []
                    _ => []
          roles = classifyNodeOperands mod fg layouts sc.scheduled tn
      in markRoles sc roles live0

-- Discover all non-isolated regions inside `scopeRoot`

discoverScopeRgns : FnGraph -> RegionId -> List RegionId
discoverScopeRgns fg rootR = go (S (length fg.regions)) [rootR] []
  where
    go : Nat -> List RegionId -> List RegionId -> List RegionId
    go _ [] acc = reverse acc
    go Z _ acc = reverse acc
    go (S fuel) (r :: work) acc =
      if elem r acc then go fuel work acc
      else let children = map (.rgnId)
                            (filter (\c => c.parent == Just r && not (isIsolatedMemRegion c.kind)) fg.regions)
           in go fuel (children ++ work) (r :: acc)

-- Reusable constructor predicate for field promotion

isReusableSameSumCon : Maybe Nat -> UOpNode -> Bool
isReusableSameSumCon Nothing _ = False
isReusableSameSumCon (Just sumId) nd =
  case (nd.op, nd.arg) of
    (OpCon, ArgCon sid _ hmask) => sid == sumId && hmask == 0 && not (isStaticCellFlag nd.flags)
    _                           => False

-- Collect forward-reachable regions and enclosing back-edge loops from region `r`

regionOutTargets : FnGraph -> RegionNode -> List RegionId
regionOutTargets fg rn =
  let stmtTgts = concatMap (\s => case lookupNode s fg.nodes of
                                    Just sn => case (sn.op, sn.arg) of
                                      (OpArrayBuild, ArgArrayBuild _ bR) => [bR]
                                      (OpRange,      ArgRange _ bR)      => [bR]
                                      (OpReduce,     ArgReduce _ bR)     => [bR]
                                      _ => []
                                    Nothing => []) rn.stmts
      termTgts = case lookupNode rn.term fg.nodes of
                   Just tn => case (tn.op, tn.arg) of
                     (OpJump,   ArgJump tR)           => [tR]
                     (OpSwitch, ArgSwitch arms defR)  => defR :: map Builtin.snd arms
                     (OpWait,   ArgWait resR canR)    => [resR, canR]
                     _ => []
                   Nothing => []
  in stmtTgts ++ termTgts

collectForwardAndLoops : FnGraph -> List RegionId -> RegionId ->
                         (List RegionId, List RegionId, List RegionId)
collectForwardAndLoops fg scopeRgns r =
  let descRgns = filter (\cr => cr /= r && anyScopeAncestor fg cr True (\a => a.parent == Just r)) scopeRgns
      initTgts = case lookupRegion r fg.regions of
                   Just rn => regionOutTargets fg rn
                   Nothing => []
      (fwd0, loops0) = classifyTgts descRgns [] initTgts
      (fwdAll, loopsAll) = expand (S (length scopeRgns)) fwd0 fwd0 loops0
  in (descRgns, fwdAll, loopsAll)
  where
    classifyTgts : List RegionId -> List RegionId -> List RegionId -> (List RegionId, List RegionId)
    classifyTgts fwd loops [] = (fwd, loops)
    classifyTgts fwd loops (t :: ts) =
      if not (elem t scopeRgns) || t == r then classifyTgts fwd loops ts
      else case lookupRegion t fg.regions of
        Nothing => classifyTgts fwd loops ts
        Just trn =>
          if trn.kind == RgnLoop && anyScopeAncestor fg r True (\a => a.rgnId == t)
            then classifyTgts fwd (setAdd t loops) ts
            else classifyTgts (setAdd t fwd) loops ts

    expand : Nat -> List RegionId -> List RegionId -> List RegionId -> (List RegionId, List RegionId)
    expand _ [] fwd loops = (fwd, loops)
    expand Z _ fwd loops = (fwd, loops)
    expand (S fuel) (cur :: work) fwd loops =
      case lookupRegion cur fg.regions of
        Nothing => expand fuel work fwd loops
        Just crn =>
          let tgts = regionOutTargets fg crn
              (fwd1, loops1) = classifyTgts fwd loops tgts
              added = filter (\x => not (elem x fwd)) fwd1
          in expand fuel (added ++ work) fwd1 loops1

-- Promote extracted fields of owned containers when a same-sum Con or Call follows

promoteFieldsInScope : FnGraph -> List RegionId ->
                       (List (UOpId, ValOwnKind), List (UOpId, List UOpId), List UOpId) ->
                       (List (UOpId, ValOwnKind), List (UOpId, List UOpId), List UOpId)
promoteFieldsInScope fg scopeRgns initSt = foldl promoteInRegion initSt scopeRgns
  where
    nodesInRgns : List RegionId -> List UOpNode
    nodesInRgns rs = filter (\nd => elem nd.home rs) fg.nodes

    dropPrefix : Nat -> List a -> List a
    dropPrefix Z xs = xs
    dropPrefix _ [] = []
    dropPrefix (S k) (_ :: xs) = dropPrefix k xs

    findFirstIdx : (UOpNode -> Bool) -> Nat -> List UOpId -> Maybe Nat
    findFirstIdx _ _ [] = Nothing
    findFirstIdx p idx (s :: ss) =
      case lookupNode s fg.nodes of
        Just nd => if p nd then Just idx else findFirstIdx p (S idx) ss
        Nothing => findFirstIdx p (S idx) ss

    promoteInRegion : (List (UOpId, ValOwnKind), List (UOpId, List UOpId), List UOpId) ->
                      RegionId ->
                      (List (UOpId, ValOwnKind), List (UOpId, List UOpId), List UOpId)
    promoteInRegion st0 r =
      case lookupRegion r fg.regions of
        Nothing => st0
        Just rn =>
          let (descRgns, fwdRgns, backLoops) = collectForwardAndLoops fg scopeRgns r
              descNodes = nodesInRgns descRgns
              fwdNodes  = nodesInRgns fwdRgns
              descHasCall = any (\nd => nd.op == OpCall) descNodes
              descHasSameSum : Maybe Nat -> Bool
              descHasSameSum mSum = any (isReusableSameSumCon mSum) descNodes
              usedAtOrAfter : Nat -> UOpId -> Bool
              usedAtOrAfter startIdx val =
                let inStmts = any (\s => case lookupNode s fg.nodes of
                                           Just jn => elem val jn.src
                                           Nothing => False) (dropPrefix startIdx rn.stmts)
                    inTerm  = case lookupNode rn.term fg.nodes of
                                Just tn => elem val tn.src
                                Nothing => False
                    inFwd   = any (\nd => elem val nd.src) fwdNodes
                    inLoops = any (\lp =>
                                case lookupNode val fg.nodes of
                                  Just vnd =>
                                    if anyScopeAncestor fg vnd.home True (\a => a.rgnId == lp) then False
                                    else any (\cr => anyScopeAncestor fg cr True (\a => a.rgnId == lp) &&
                                                     any (\nd => nd.home == cr && elem val nd.src) fg.nodes)
                                             scopeRgns
                                  Nothing => False) backLoops
                in inStmts || inTerm || inFwd || inLoops
          in stepStmts rn descHasCall descHasSameSum usedAtOrAfter 0 rn.stmts st0
      where
        stepStmts : RegionNode -> Bool -> (Maybe Nat -> Bool) -> (Nat -> UOpId -> Bool) ->
                    Nat -> List UOpId ->
                    (List (UOpId, ValOwnKind), List (UOpId, List UOpId), List UOpId) ->
                    (List (UOpId, ValOwnKind), List (UOpId, List UOpId), List UOpId)
        stepStmts _ _ _ _ _ [] st = st
        stepStmts rn dCall dCon usedAfter idx (fid :: rest) (okMap, vcMap, prom) =
          let nextSt =
                if fromMaybe VOUnmanaged (assocGet fid okMap) /= VOBorrowedView
                  then (okMap, vcMap, prom)
                  else case lookupNode fid fg.nodes of
                    Just fnd =>
                      case (fnd.op, fnd.src) of
                        (OpField, cid :: _) =>
                          if isStrictlyLinearTy fnd.ty ||
                             fromMaybe VOUnmanaged (assocGet cid okMap) /= VOOwned
                            then (okMap, vcMap, prom)
                            else
                              let cSum = case lookupNode cid fg.nodes of
                                           Just cnd => case cnd.ty of TSum s => Just s; _ => Nothing
                                           Nothing  => Nothing
                                  tailStmts = dropPrefix (S idx) rn.stmts
                                  mFirstCon  = findFirstIdx (isReusableSameSumCon cSum) (S idx) tailStmts
                                  mFirstCall = findFirstIdx (\jn => jn.op == OpCall) (S idx) tailStmts
                                  pCon = case mFirstCon of
                                           Just fc => usedAfter fc fid && not (usedAfter fc cid)
                                           Nothing => False
                                  pCall = case mFirstCall of
                                            Just fcl =>
                                              (usedAfter fcl fid && not (usedAfter fcl cid)) ||
                                              (usedAfter (S fcl) fid && not (usedAfter (S fcl) cid))
                                            Nothing => False
                                  pDesc = (dCall || dCon cSum) &&
                                          usedAfter (length rn.stmts) fid &&
                                          not (usedAfter (length rn.stmts) cid)
                              in if pCon || pCall || pDesc
                                   then (assocSet fid VOOwned okMap, assocSet fid [] vcMap, setAdd fid prom)
                                   else (okMap, vcMap, prom)
                        _ => (okMap, vcMap, prom)
                    Nothing => (okMap, vcMap, prom)
          in stepStmts rn dCall dCon usedAfter (S idx) rest nextSt

-- Fuel-free Knaster-Tarski backward liveness fixpoint

computeLiveInFixpoint : UIRModule -> FnGraph -> LayoutTable -> PerceusScope -> PerceusScope
computeLiveInFixpoint mod fg layouts sc0 =
  let bound = S (length sc0.scopeRgns * S (length fg.nodes))
  in iter bound sc0
  where
    stepOneRegion : PerceusScope -> RegionId -> (PerceusScope, Bool)
    stepOneRegion sc r =
      case lookupRegion r fg.regions of
        Nothing => (sc, False)
        Just rn =>
          let live0 = computeTermLive mod fg layouts sc rn
              live1 = foldr (\sid, acc => stepBackwardStmt mod fg layouts sc sid acc) live0 rn.stmts
              live2 = setDiff live1 rn.params
              prev  = scopeLiveIn sc r
          in if setEq live2 prev
               then (sc, False)
               else ({ liveInMap := assocSet r live2 sc.liveInMap } sc, True)

    stepAll : PerceusScope -> List RegionId -> Bool -> (PerceusScope, Bool)
    stepAll sc [] ch = (sc, ch)
    stepAll sc (r :: rs) ch =
      let (sc1, ch1) = stepOneRegion sc r
      in stepAll sc1 rs (ch || ch1)

    iter : Nat -> PerceusScope -> PerceusScope
    iter Z sc = sc
    iter (S k) sc =
      let (sc1, changed) = stepAll sc sc.scopeRgns False
      in if changed then iter k sc1 else sc1

||| Full scope analysis: scope region discovery, `OpLoad` + cross-region `OpField`
||| ownership promotion, view-container tracking, and backward liveness fixpoint.
public export
analyzePerceusScope : UIRModule -> FnGraph -> LayoutTable -> RegionId -> PerceusScope
analyzePerceusScope mod fg layouts scopeRoot =
  let scopeRgns = discoverScopeRgns fg scopeRoot
      scheduled = concatMap (\r => case lookupRegion r fg.regions of
                                     Just rn => rn.stmts
                                     Nothing => []) scopeRgns
      (ok0, vc0, prom0) = initOwn fg.nodes
      (ok1, vc1, prom1) = promoteFieldsInScope fg scopeRgns (ok0, vc0, prom0)
      scInit = MkPerceusScope scopeRoot scopeRgns ok1 vc1 prom1 scheduled []
  in computeLiveInFixpoint mod fg layouts scInit
  where
    initOwn : List UOpNode -> (List (UOpId, ValOwnKind), List (UOpId, List UOpId), List UOpId)
    initOwn [] = ([], [], [])
    initOwn (nd :: ns) =
      let (okR, vcR, prR) = initOwn ns
          baseK = classifyValue nd layouts
      in if nd.op == OpLoad && isTrackedLayoutTy nd.ty layouts && not (isStrictlyLinearTy nd.ty)
           then ((nd.nodeId, VOOwned) :: okR, vcR, nd.nodeId :: prR)
           else if baseK /= VOBorrowedView
             then ((nd.nodeId, baseK) :: okR, vcR, prR)
             else let vcs = case (nd.op, nd.src) of
                              (OpField,      s :: _)   => [s]
                              (OpArrayIndex, s :: _)   => [s]
                              (OpArrayView,  s :: _)   => [s]
                              (OpGuard,      s :: _)   => [s]
                              (OpCast,       s :: _)   => [s]
                              (OpWhere,      [_, t, f]) => [t, f]
                              _                        => []
                  in ((nd.nodeId, baseK) :: okR, (nd.nodeId, vcs) :: vcR, prR)
