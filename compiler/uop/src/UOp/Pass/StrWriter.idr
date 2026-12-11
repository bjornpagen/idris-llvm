-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| String-writer lowering: transforms tail-recursive `TStr` accumulators and
||| self-recursive `OpStrConcat` builders into linear `OpStrWrite` + `TBuilder`
||| workers with O(n) amortized writes, tail-call promotion, and canonical
||| `SymStrFreeze` wrappers (100% total, O(N log N) `SortedMap`-backed,
||| zero stringly-typed symbols).
module UOp.Pass.StrWriter

import Data.List
import Data.Maybe
import Data.SortedMap
import Data.SortedSet
import UOp.Arena
import UOp.Effects
import UOp.ExtSym
import UOp.Op
import UOp.Props
import UOp.Typed
import UOp.Types
import UOp.Wire
import UOp.Pass.Dce
import UOp.Pass.Rewrite

%default total

public export
record StrWriterStats where
  constructor MkStrWriterStats
  tailAccLowered : Nat
  selfRecLowered : Nat

public export
Eq StrWriterStats where
  a == b = a.tailAccLowered == b.tailAccLowered
        && a.selfRecLowered == b.selfRecLowered

public export
Show StrWriterStats where
  show s = "strWriter(tailAcc=" ++ show s.tailAccLowered
        ++ ",selfRec=" ++ show s.selfRecLowered ++ ")"

-- Erased structural invariants on the canonical freeze symbol (zero runtime cost)

public export
0 strFreezeSymIdOk : (builtinExtSym SymStrFreeze).symId = 7
strFreezeSymIdOk = Refl

public export
0 strFreezeRetTyOk : (builtinExtSym SymStrFreeze).ret = TStr
strFreezeRetTyOk = Refl

-- Indexed working graph (O(log N) node & region access/mutation)

record SwGraph where
  constructor MkSwGraph
  fnName   : String
  params   : List (Ty, OwnershipMode)
  retTy    : Ty
  root     : RegionId
  nextId   : UOpId
  rgnCount : Nat
  nodeMap  : SortedMap UOpId UOpNode
  rgnMap   : SortedMap RegionId RegionNode

toSwGraph : FnGraph -> SwGraph
toSwGraph fg =
  let nMap = foldl (\m, nd => insert nd.nodeId nd m) (the (SortedMap UOpId UOpNode) empty) fg.nodes
      rMap = foldl (\m, rn => insert rn.rgnId rn m) (the (SortedMap RegionId RegionNode) empty) fg.regions
  in MkSwGraph fg.fnName fg.params fg.retTy fg.root (length fg.nodes) (length fg.regions) nMap rMap

fromSwGraph : SwGraph -> FnGraph
fromSwGraph g = MkFnGraph g.fnName g.params g.retTy g.root (values g.nodeMap) (values g.rgnMap)

getSwNode : UOpId -> SwGraph -> Maybe UOpNode
getSwNode u g = lookup u g.nodeMap

putSwNode : UOpNode -> SwGraph -> SwGraph
putSwNode nd g = { nodeMap := insert nd.nodeId nd g.nodeMap } g

getSwRgn : RegionId -> SwGraph -> Maybe RegionNode
getSwRgn r g = lookup r g.rgnMap

putSwRgn : RegionNode -> SwGraph -> SwGraph
putSwRgn rn g = { rgnMap := insert rn.rgnId rn g.rgnMap } g

addSwNode : Op -> Ty -> RegionId -> List UOpId -> ArgPayload -> SwGraph -> (UOpId, SwGraph)
addSwNode op ty home src arg g =
  let nid = g.nextId
      nd  = MkUOpNode nid op 0 ty home src arg
  in (nid, { nextId := S nid, nodeMap := insert nid nd g.nodeMap } g)

killSwNode : UOpId -> RegionId -> SwGraph -> SwGraph
killSwNode uid home g =
  putSwNode (MkUOpNode uid OpConst 0 TUnit home [] (ArgConst CUnit)) g

-- Helpers

effectsCanEliminate : Effects -> Bool
effectsCanEliminate e =
  not e.io && not e.crash && not e.diverge && not e.exit && not e.wait

nthList : Nat -> List a -> Maybe a
nthList _ [] = Nothing
nthList Z (x :: _) = Just x
nthList (S k) (_ :: xs) = nthList k xs

setNth : Nat -> a -> List a -> List a
setNth _ _ [] = []
setNth Z v (_ :: xs) = v :: xs
setNth (S k) v (x :: xs) = x :: setNth k v xs

isDenseGraph : FnGraph -> Bool
isDenseGraph fg =
  checkNodes 0 fg.nodes && checkRgns 0 fg.regions && fg.root < length fg.regions
  where
    checkNodes : Nat -> List UOpNode -> Bool
    checkNodes _ [] = True
    checkNodes i (nd :: rest) = nd.nodeId == i && checkNodes (S i) rest

    checkRgns : Nat -> List RegionNode -> Bool
    checkRgns _ [] = True
    checkRgns i (rn :: rest) = rn.rgnId == i && checkRgns (S i) rest

isNamedCall : Op -> String -> UOpNode -> Bool
isNamedCall targetOp nm nd =
  nd.op == targetOp &&
  case nd.arg of
    ArgCall _ cn => cn == nm
    _            => False

isEmptyStrMap : SortedMap UOpId UOpNode -> UOpId -> Bool
isEmptyStrMap nMap uid =
  case lookup uid nMap of
    Just nd => nd.op == OpConst && nd.arg == ArgConst (CStr "")
    Nothing => False

toStrWriteSw : UOpId -> UOpId -> List UOpId -> SwGraph -> SwGraph
toStrWriteSw uid bIn parts g =
  case getSwNode uid g of
    Nothing => g
    Just nd =>
      let nonEmpty = filter (\p => not (isEmptyStrMap g.nodeMap p)) parts
          nd' = MkUOpNode nd.nodeId OpStrWrite nd.flags TBuilder nd.home (bIn :: nonEmpty) ArgNone
      in putSwNode nd' g

uniqueFnNameSet : SortedSet String -> Nat -> String -> String
uniqueFnNameSet used bound base =
  if not (contains base used) then base else tryIdx (S bound) 1
  where
    tryIdx : Nat -> Nat -> String
    tryIdx Z k = base ++ "_" ++ show k
    tryIdx (S fuel) k =
      let cand = base ++ "_" ++ show k
      in if not (contains cand used) then cand else tryIdx fuel (S k)

isSwitchTreeOp : Op -> Bool
isSwitchTreeOp OpConst       = True
isSwitchTreeOp OpParam       = True
isSwitchTreeOp OpAlu         = True
isSwitchTreeOp OpCast        = True
isSwitchTreeOp OpWhere       = True
isSwitchTreeOp OpSwitch      = True
isSwitchTreeOp OpReturn      = True
isSwitchTreeOp OpCall        = True
isSwitchTreeOp OpTailCall    = True
isSwitchTreeOp OpGuard       = True
isSwitchTreeOp OpCrash       = True
isSwitchTreeOp OpUnreachable = True
isSwitchTreeOp OpCon         = True
isSwitchTreeOp OpField       = True
isSwitchTreeOp OpTag         = True
isSwitchTreeOp OpStrConcat   = True
isSwitchTreeOp OpExtCall     = True
isSwitchTreeOp OpMemoForce   = True
isSwitchTreeOp OpArrayIndex  = True
isSwitchTreeOp OpArrayView   = True
isSwitchTreeOp _             = False

isSimpleSwitchTree : FnGraph -> Bool
isSimpleSwitchTree fg =
     fg.retTy == TStr
  && not (null fg.regions)
  && isDenseGraph fg
  && all regionOk fg.regions
  && all (\nd => isSwitchTreeOp nd.op) fg.nodes
  where
    regionOk : RegionNode -> Bool
    regionOk rn =
         (rn.kind == RgnFnBody || rn.kind == RgnSwitchArm)
      && (rn.rgnId == fg.root || null rn.params)

isSafeToHoistMap : (String -> Bool) -> SortedMap UOpId UOpNode -> UOpId -> Bool
isSafeToHoistMap isPureCallee nMap uid =
  case lookup uid nMap of
    Nothing => False
    Just nd =>
      case nd.op of
        OpConst      => True
        OpParam      => True
        OpAlu        => True
        OpCast       => True
        OpWhere      => True
        OpField      => True
        OpTag        => True
        OpArrayIndex => True
        OpArrayView  => True
        OpCon        => True
        OpStrConcat  => True
        OpCall       =>
          case nd.arg of
            ArgCall _ nm => isPureCallee nm
            _            => False
        OpExtCall    =>
          case nd.arg of
            ArgExtSym sid nm =>
              case resolveBuiltinSym sid nm of
                Just bs =>
                  let sym = builtinExtSym bs
                  in effectsCanEliminate sym.effects
                     && (sym.mem /= MemWrite || sym.flags.foldable)
                     && not sym.flags.writesRc
                     && not sym.flags.isFork
                Nothing => False
            _ => False
        _ => False

countAllUses : SortedMap UOpId UOpNode -> SortedMap UOpId Nat
countAllUses nMap =
  foldl (\m, nd => foldl (\m1, s => insertWith (+) s 1 m1) m nd.src) empty (values nMap)

getUseCount : SortedMap UOpId Nat -> UOpId -> Nat
getUseCount uses u = fromMaybe 0 (lookup u uses)

buildWrapper : String -> List (Ty, OwnershipMode) -> Nat -> String -> Maybe Nat -> FnGraph
buildWrapper origName origParams swIdx swName accIdx =
  let (pIds, nodesP) = mkParams 0 origParams
      b0Id = length nodesP
      b0   = MkUOpNode b0Id OpConst 0 TBuilder 0 [] (ArgConst CEmptyBuilder)
      (stmts0, args, nodes1) =
        case accIdx of
          Just ai =>
            case nthList ai pIds of
              Just pAcc =>
                let b1Id = S b0Id
                    b1   = MkUOpNode b1Id OpStrWrite 0 TBuilder 0 [b0Id, pAcc] ArgNone
                in ([b1Id], setNth ai b1Id pIds, nodesP ++ [b0, b1])
              Nothing => ([], b0Id :: pIds, nodesP ++ [b0])
          Nothing => ([], b0Id :: pIds, nodesP ++ [b0])
      bOutId = length nodes1
      bOut   = MkUOpNode bOutId OpCall 0 TBuilder 0 args (ArgCall swIdx swName)
      freezeSym = builtinExtSym SymStrFreeze
      sId    = S bOutId
      sNode  = MkUOpNode sId OpExtCall 0 TStr 0 [bOutId] (ArgExtSym freezeSym.symId freezeSym.name)
      retId  = S sId
      retN   = MkUOpNode retId OpReturn 0 TUnit 0 [sId] ArgNone
      r0     = MkRegionNode 0 Nothing RgnFnBody pIds (stmts0 ++ [bOutId, sId]) retId
  in MkFnGraph origName origParams TStr 0 (nodes1 ++ [bOut, sNode, retN]) [r0]
  where
    mkParams : Nat -> List (Ty, OwnershipMode) -> (List UOpId, List UOpNode)
    mkParams _ [] = ([], [])
    mkParams idx ((t, m) :: rest) =
      let (ids, nds) = mkParams (S idx) rest
      in (idx :: ids, MkUOpNode idx OpParam 0 t 0 [] (ArgParamSlot idx m) :: nds)

-- Pass 1: Tail-recursive String accumulator lowering

switchTargets : ArgPayload -> List RegionId
switchTargets (ArgSwitch arms defR) = map Builtin.snd arms ++ [defR]
switchTargets _                     = []

checkTailAccCandidate : SwGraph -> Nat -> UOpId -> SortedSet UOpId -> Maybe (SortedSet UOpId)
checkTailAccCandidate g accIdx accId inSt =
  let fuel = S g.rgnCount
  in case walk fuel [(g.root, accId)] (insert accId empty) empty 0 of
       Nothing => Nothing
       Just (chain, cats, catCnt) =>
         if catCnt == 0 then Nothing
         else if any (\nd => not (contains nd.nodeId inSt) && any (\s => contains s chain) nd.src) (values g.nodeMap)
           then Nothing
           else Just cats
  where
    walkStmts : List UOpId -> UOpId -> SortedSet UOpId -> SortedSet UOpId -> Nat ->
                Maybe (UOpId, SortedSet UOpId, SortedSet UOpId, Nat)
    walkStmts [] curB chain cats cnt = Just (curB, chain, cats, cnt)
    walkStmts (sid :: rest) curB chain cats cnt =
      case getSwNode sid g of
        Nothing => Nothing
        Just nd =>
          case (nd.op, nd.src) of
            (OpStrConcat, (s0 :: parts)) =>
              if s0 == curB
                then if any (\p => contains p chain) parts
                       then Nothing
                       else walkStmts rest sid (insert sid chain) (insert sid cats) (S cnt)
                else if any (\s => contains s chain) nd.src
                       then Nothing
                       else walkStmts rest curB chain cats cnt
            _ =>
              if any (\s => contains s chain) nd.src
                then Nothing
                else walkStmts rest curB chain cats cnt

    otherUsesChain : Nat -> List UOpId -> SortedSet UOpId -> Bool
    otherUsesChain _ [] _ = False
    otherUsesChain idx (s :: ss) ch =
      if idx == accIdx then otherUsesChain (S idx) ss ch
      else contains s ch || otherUsesChain (S idx) ss ch

    walk : Nat -> List (RegionId, UOpId) -> SortedSet UOpId -> SortedSet UOpId -> Nat ->
           Maybe (SortedSet UOpId, SortedSet UOpId, Nat)
    walk _ [] chain cats cnt = Just (chain, cats, cnt)
    walk Z _ _ _ _ = Nothing
    walk (S fuel) ((rid, curB0) :: stk) chain cats cnt =
      case getSwRgn rid g of
        Nothing => Nothing
        Just rn =>
          case walkStmts rn.stmts curB0 chain cats cnt of
            Nothing => Nothing
            Just (curB, chain1, cats1, cnt1) =>
              case getSwNode rn.term g of
                Nothing => Nothing
                Just tn =>
                  case tn.op of
                    OpReturn =>
                      if tn.src == [curB]
                        then walk fuel stk chain1 cats1 cnt1
                        else Nothing
                    OpTailCall =>
                      if isNamedCall OpTailCall g.fnName tn
                         && length tn.src == length g.params
                         && nthList accIdx tn.src == Just curB
                         && not (otherUsesChain 0 tn.src chain1)
                        then walk fuel stk chain1 cats1 cnt1
                        else Nothing
                    OpSwitch =>
                      case tn.src of
                        [scrut] =>
                          if contains scrut chain1 then Nothing
                          else let pushed = map (\ar => (ar, curB)) (switchTargets tn.arg)
                               in walk fuel (pushed ++ stk) chain1 cats1 cnt1
                        _ => Nothing
                    OpCrash =>
                      if any (\s => contains s chain1) tn.src then Nothing
                      else walk fuel stk chain1 cats1 cnt1
                    OpUnreachable =>
                      if any (\s => contains s chain1) tn.src then Nothing
                      else walk fuel stk chain1 cats1 cnt1
                    _ => Nothing

tryLowerTailAcc : SortedSet String -> Nat -> Nat -> FnGraph -> Maybe (FnGraph, FnGraph, String)
tryLowerTailAcc usedNames nameBound swIdx fg =
  if any (isNamedCall OpCall fg.fnName) fg.nodes then Nothing
  else if not (any (isNamedCall OpTailCall fg.fnName) fg.nodes) then Nothing
  else
    let g = toSwGraph fg
    in case getSwRgn g.root g of
         Nothing => Nothing
         Just rootR =>
           let inSt = foldl (\acc, rn => foldl (\a, s => insert s a) (insert rn.term acc) rn.stmts)
                            (the (SortedSet UOpId) empty) fg.regions
           in tryParams 0 fg.params rootR.params g inSt
  where
    rewriteSwNode : Nat -> String -> String -> Nat -> UOpId -> SortedMap UOpId UOpNode ->
                    SortedSet UOpId -> UOpNode -> UOpNode
    rewriteSwNode swIdx' swName origName accIdx accId origNodes cats nd =
      if nd.nodeId == accId then
        MkUOpNode nd.nodeId nd.op nd.flags TBuilder nd.home nd.src (ArgParamSlot accIdx Owned)
      else if contains nd.nodeId cats then
        case nd.src of
          (bIn :: parts) =>
            let clean = filter (\p => not (isEmptyStrMap origNodes p)) parts
            in MkUOpNode nd.nodeId OpStrWrite nd.flags TBuilder nd.home (bIn :: clean) ArgNone
          _ => nd
      else if isNamedCall OpTailCall origName nd then
        MkUOpNode nd.nodeId nd.op nd.flags nd.ty nd.home nd.src (ArgCall swIdx' swName)
      else nd

    tryParams : Nat -> List (Ty, OwnershipMode) -> List UOpId -> SwGraph -> SortedSet UOpId ->
                Maybe (FnGraph, FnGraph, String)
    tryParams _ [] _ _ _ = Nothing
    tryParams _ _ [] _ _ = Nothing
    tryParams accIdx ((pty, _) :: ps) (accId :: rps) g inSt =
      if pty /= TStr then tryParams (S accIdx) ps rps g inSt
      else case checkTailAccCandidate g accIdx accId inSt of
             Nothing => tryParams (S accIdx) ps rps g inSt
             Just cats =>
               let origName   = fg.fnName
                   origParams = fg.params
                   swName     = uniqueFnNameSet usedNames nameBound (origName ++ "__sw")
                   swParams   = setNth accIdx (TBuilder, Owned) fg.params
                   cleanNodes = map (rewriteSwNode swIdx swName origName accIdx accId g.nodeMap cats) fg.nodes
                   sw         = MkFnGraph swName swParams TBuilder fg.root cleanNodes fg.regions
                   wrapper    = buildWrapper origName origParams swIdx swName (Just accIdx)
               in Just (wrapper, sw, swName)

-- Pass 2: Sink self-calls into switches + self-recursive StrConcat lowering

buildRgnChildren : SwGraph -> SortedMap RegionId (List RegionId)
buildRgnChildren g =
  foldl (\m, rn => case rn.parent of Nothing => m; Just p => insertWith (++) p [rn.rgnId] m)
        empty (values g.rgnMap)

collectSubtreeRgnsSet : SortedMap RegionId (List RegionId) -> Nat -> RegionId -> SortedSet RegionId
collectSubtreeRgnsSet children rCount start = go (S rCount) [start] empty
  where
    go : Nat -> List RegionId -> SortedSet RegionId -> SortedSet RegionId
    go _ [] acc = acc
    go Z _ acc = acc
    go (S fuel) (r :: stk) acc =
      if contains r acc then go fuel stk acc
      else go fuel (fromMaybe [] (lookup r children) ++ stk) (insert r acc)

isDeadArm : SwGraph -> RegionId -> Bool
isDeadArm g rid =
  case getSwRgn rid g of
    Nothing => False
    Just rn =>
      null rn.stmts &&
      case getSwNode rn.term g of
        Nothing => False
        Just tn =>
          tn.op == OpUnreachable ||
          case (tn.op, tn.arg) of
            (OpCrash, ArgCrash CrashPremiseFalse _) => True
            _ => False

splitAtList : Nat -> List a -> (List a, List a)
splitAtList Z xs = ([], xs)
splitAtList _ [] = ([], [])
splitAtList (S k) (x :: xs) =
  let (l, r) = splitAtList k xs in (x :: l, r)

sinkOneSelfCall : String -> (String -> Bool) -> SwGraph -> Maybe SwGraph
sinkOneSelfCall origName isPureCallee g =
  let children = buildRgnChildren g
  in tryRgns children (values g.rgnMap)
  where
    partitionAfter : List UOpId -> List UOpId -> SortedSet UOpId -> List UOpId ->
                     Maybe (List UOpId, SortedSet UOpId, List UOpId)
    partitionAfter [] sufRev sufSet stayRev = Just (reverse sufRev, sufSet, reverse stayRev)
    partitionAfter (u :: rest) sufRev sufSet stayRev =
      case getSwNode u g of
        Nothing => Nothing
        Just nd =>
          if any (\s => contains s sufSet) nd.src then
            if nd.op == OpStrConcat then partitionAfter rest (u :: sufRev) (insert u sufSet) stayRev
            else Nothing
          else if isNamedCall OpCall origName nd || not (isSafeToHoistMap isPureCallee g.nodeMap u) then
            Nothing
          else partitionAfter rest sufRev sufSet (u :: stayRev)

    closeNeeds : List UOpId -> SortedSet UOpId -> SortedSet UOpId -> SortedSet UOpId
    closeNeeds suf sufSet needed = go (S (length suf)) needed
      where
        stepOnce : SortedSet UOpId -> (Bool, SortedSet UOpId)
        stepOnce cur =
          foldl (\(chg, acc), u =>
            if contains u acc then
              case getSwNode u g of
                Nothing => (chg, acc)
                Just nd =>
                  foldl (\(c, a), s =>
                    if contains s sufSet && not (contains s a)
                      then (True, insert s a)
                      else (c, a)) (chg, acc) nd.src
            else (chg, acc)) (False, cur) suf

        go : Nat -> SortedSet UOpId -> SortedSet UOpId
        go Z cur = cur
        go (S k) cur =
          let (chg, nxt) = stepOnce cur
          in if chg then go k nxt else nxt

    cloneSuffixIntoArm : RegionId -> SortedSet RegionId -> List UOpId -> SortedSet UOpId -> SwGraph -> SwGraph
    cloneSuffixIntoArm armR subRgns suf needed cur =
      let toClone = filter (\u => contains u needed) suf
      in if null toClone then cur
         else
           let (sMap, clonedIds, cur1) = cloneSeq toClone empty [] cur
               remappedNodes = map (\nd =>
                 if contains nd.home subRgns
                   then { src := map (\s => fromMaybe s (lookup s sMap)) nd.src } nd
                   else nd) cur1.nodeMap
               cur2 = { nodeMap := remappedNodes } cur1
               cur3 = case getSwRgn armR cur2 of
                        Nothing  => cur2
                        Just arn => putSwRgn ({ stmts := clonedIds ++ arn.stmts } arn) cur2
           in cur3
      where
        cloneSeq : List UOpId -> SortedMap UOpId UOpId -> List UOpId -> SwGraph ->
                   (SortedMap UOpId UOpId, List UOpId, SwGraph)
        cloneSeq [] mp idsRev g0 = (mp, reverse idsRev, g0)
        cloneSeq (u :: us) mp idsRev g0 =
          case getSwNode u g0 of
            Nothing => cloneSeq us mp idsRev g0
            Just nd =>
              let newSrc = map (\s => fromMaybe s (lookup s mp)) nd.src
                  (nid, g1) = addSwNode nd.op nd.ty armR newSrc nd.arg g0
              in cloneSeq us (insert u nid mp) (nid :: idsRev) g1

    findSelfIdx : Nat -> List UOpId -> Maybe Nat
    findSelfIdx _ [] = Nothing
    findSelfIdx i (s :: ss) =
      case getSwNode s g of
        Just nd => if isNamedCall OpCall origName nd then Just i else findSelfIdx (S i) ss
        Nothing => findSelfIdx (S i) ss

    tryOneRgn : SortedMap RegionId (List RegionId) -> RegionNode -> Maybe SwGraph
    tryOneRgn children rn =
      case getSwNode rn.term g of
        Nothing => Nothing
        Just tn =>
          if tn.op /= OpSwitch then Nothing
          else case findSelfIdx 0 rn.stmts of
                 Nothing => Nothing
                 Just ci =>
                   let (before, afterAll) = splitAtList ci rn.stmts
                   in case afterAll of
                        [] => Nothing
                        (selfU :: tailSt) =>
                          case partitionAfter tailSt [selfU] (insert selfU empty) [] of
                            Nothing => Nothing
                            Just (suffix, sufSet, stay) =>
                              let arms = switchTargets tn.arg
                                  armSubtrees = map (\ar => (ar, collectSubtreeRgnsSet children g.rgnCount ar)) arms
                                  allNodes = values g.nodeMap
                                  badInCur = any (\nd => nd.home == rn.rgnId && not (contains nd.nodeId sufSet)
                                                         && any (\s => contains s sufSet) nd.src) allNodes
                              in if badInCur then Nothing
                                 else
                                   let armNeedList = map (\(ar, subs) =>
                                         let direct = foldl (\acc, nd =>
                                               if contains nd.home subs
                                                 then foldl (\a, s => if contains s sufSet then insert s a else a) acc nd.src
                                                 else acc) (the (SortedSet UOpId) empty) allNodes
                                         in (ar, subs, closeNeeds suffix sufSet direct)) armSubtrees
                                       anyUses = any (\(_, _, nds) => not (null nds)) armNeedList
                                       allArmsOk = all (\(ar, _, nds) => not (null nds) || isDeadArm g ar) armNeedList
                                   in if not anyUses || not allArmsOk then Nothing
                                      else
                                        let g1 = foldl (\cur, (ar, subs, nds) => cloneSuffixIntoArm ar subs suffix nds cur) g armNeedList
                                            g2 = putSwRgn ({ stmts := before ++ stay } rn) g1
                                            g3 = foldl (\cur, u => killSwNode u rn.rgnId cur) g2 suffix
                                        in Just g3

    tryRgns : SortedMap RegionId (List RegionId) -> List RegionNode -> Maybe SwGraph
    tryRgns _ [] = Nothing
    tryRgns children (rn :: rest) =
      case tryOneRgn children rn of
        Just g' => Just g'
        Nothing => tryRgns children rest

sinkSelfCallsIntoSwitches : String -> (String -> Bool) -> SwGraph -> SwGraph
sinkSelfCallsIntoSwitches origName isPureCallee g = go (S g.rgnCount) g
  where
    go : Nat -> SwGraph -> SwGraph
    go Z cur = cur
    go (S fuel) cur =
      case sinkOneSelfCall origName isPureCallee cur of
        Nothing   => cur
        Just next => go fuel next

shiftRootParamSlots : SortedSet UOpId -> SortedMap UOpId UOpNode -> SortedMap UOpId UOpNode
shiftRootParamSlots rParams =
  map (\nd =>
    if contains nd.nodeId rParams then
      case nd.arg of
        ArgParamSlot idx m => { arg := ArgParamSlot (S idx) m } nd
        _ => nd
    else nd)

splitOnSelf : SortedMap UOpId UOpNode -> UOpId -> List UOpId -> Maybe (List UOpId, List UOpId)
splitOnSelf nMap selfId srcs = go srcs []
  where
    go : List UOpId -> List UOpId -> Maybe (List UOpId, List UOpId)
    go [] _ = Nothing
    go (x :: xs) preRev =
      if x == selfId then
        if elem selfId xs then Nothing
        else
          let pre  = filter (\p => not (isEmptyStrMap nMap p)) (reverse preRev)
              post = filter (\p => not (isEmptyStrMap nMap p)) xs
          in Just (pre, post)
      else go xs (x :: preRev)

buildStmtIndexMap : Nat -> List UOpId -> SortedMap UOpId Nat -> SortedMap UOpId Nat
buildStmtIndexMap _ [] acc = acc
buildStmtIndexMap i (u :: us) acc = buildStmtIndexMap (S i) us (insert u i acc)

collectHoistPositions : (String -> Bool) -> SwGraph -> RegionId -> SortedMap UOpId Nat ->
                        Nat -> Nat -> List UOpId -> Maybe (SortedSet Nat)
collectHoistPositions isPureCallee g rid stmtIdx sp catPos pre =
  go (S g.nextId) pre empty empty
  where
    go : Nat -> List UOpId -> SortedSet UOpId -> SortedSet Nat -> Maybe (SortedSet Nat)
    go _ [] _ hoisted = Just hoisted
    go Z _ _ _ = Nothing
    go (S fuel) (u :: wl) vis hoisted =
      if contains u vis then go fuel wl vis hoisted
      else case getSwNode u g of
             Nothing => go fuel wl (insert u vis) hoisted
             Just nd =>
               if nd.home /= rid || nd.op == OpParam || nd.op == OpConst
                 then go fuel wl (insert u vis) hoisted
                 else case lookup u stmtIdx of
                        Just idx =>
                          if idx < sp then go fuel wl (insert u vis) hoisted
                          else if idx == sp || idx >= catPos || not (isSafeToHoistMap isPureCallee g.nodeMap u)
                            then Nothing
                            else go fuel (nd.src ++ wl) (insert u vis) (insert idx hoisted)
                        Nothing =>
                          go fuel (nd.src ++ wl) (insert u vis) hoisted

tryLowerSelfRec : TypeEnv -> (String -> Effects) -> (String -> Bool) -> (String -> Bool) ->
                  SortedSet String -> Nat -> Nat -> FnGraph -> Maybe (FnGraph, FnGraph, String)
tryLowerSelfRec tenv fnEff fnWrites isPureCallee usedNames nameBound swIdx fg0 =
  let origName   = fg0.fnName
      origParams = fg0.params
      arity      = length origParams
  in if not (any (\nd => isNamedCall OpCall origName nd && length nd.src == arity) fg0.nodes)
       then Nothing
       else
         let work0   = sinkSelfCallsIntoSwitches origName isPureCallee (toSwGraph fg0)
             uses    = countAllUses work0.nodeMap
             swName  = uniqueFnNameSet usedNames nameBound (origName ++ "__sw")
             rootPs  = case getSwRgn work0.root work0 of
                         Just r  => fromList r.params
                         Nothing => empty
             shifted = shiftRootParamSlots rootPs work0.nodeMap
             work1   = { fnName  := swName
                       , retTy   := TBuilder
                       , params  := (TBuilder, Owned) :: origParams
                       , nodeMap := shifted
                       } work0
             (bParam, work2) = addSwNode OpParam TBuilder work1.root [] (ArgParamSlot 0 Owned) work1
             work3   = case getSwRgn work2.root work2 of
                         Nothing => work2
                         Just r  => putSwRgn ({ params := bParam :: r.params } r) work2
         in case transformRegions origName arity swIdx swName bParam uses (values work3.rgnMap) work3 False of
              Nothing => Nothing
              Just (_, False) => Nothing
              Just (swRaw, True) =>
                let (swOpt, _) = dceAndCompactFn tenv fnEff fnWrites (fromSwGraph swRaw)
                    wrapper    = buildWrapper origName origParams swIdx swName Nothing
                in Just (wrapper, swOpt, swName)
  where
    selfPositions : String -> Nat -> SortedMap UOpId UOpNode -> Nat -> List UOpId -> Maybe (List Nat)
    selfPositions _ _ _ _ [] = Just []
    selfPositions origName arity nMap idx (s :: ss) =
      case lookup s nMap of
        Nothing => Nothing
        Just nd =>
          if isNamedCall OpCall origName nd then
            if length nd.src /= arity then Nothing
            else map (idx ::) (selfPositions origName arity nMap (S idx) ss)
          else selfPositions origName arity nMap (S idx) ss

    filterStmtsByIdx : (Nat -> UOpId -> Bool) -> Nat -> List UOpId -> List UOpId
    filterStmtsByIdx _ _ [] = []
    filterStmtsByIdx p i (x :: xs) =
      if p i x then x :: filterStmtsByIdx p (S i) xs else filterStmtsByIdx p (S i) xs

    rewritePostStmts : RegionId -> UOpId -> UOpId -> List UOpId -> UOpId -> List UOpId -> SwGraph ->
                       (List UOpId, SwGraph)
    rewritePostStmts _ _ _ _ _ [] g = ([], g)
    rewritePostStmts rid selfId retV post termId (sid :: rest) g =
      if sid == retV && retV /= selfId then
        if not (null post) then
          let g1 = toStrWriteSw sid selfId post g
              (rs, g2) = rewritePostStmts rid selfId retV post termId rest g1
          in (sid :: rs, g2)
        else
          let g1 = killSwNode sid rid g
              g2 = case getSwNode termId g1 of
                     Just tn => putSwNode ({ src := [selfId] } tn) g1
                     Nothing => g1
          in rewritePostStmts rid selfId retV post termId rest g2
      else
        let (rs, g1) = rewritePostStmts rid selfId retV post termId rest g
        in (sid :: rs, g1)

    transformOneRgn : String -> Nat -> Nat -> String -> UOpId -> SortedMap UOpId Nat ->
                      RegionNode -> SwGraph -> Bool -> Maybe (SwGraph, Bool)
    transformOneRgn origName arity swIdx' swName bParam uses rn g anyRec =
      let rid    = rn.rgnId
          oldSt  = rn.stmts
          termId = rn.term
      in case selfPositions origName arity g.nodeMap 0 oldSt of
           Nothing => Nothing
           Just selfPos =>
             case getSwNode termId g of
               Nothing => Nothing
               Just tn =>
                 case tn.op of
                   OpSwitch      => if null selfPos then Just (g, anyRec) else Nothing
                   OpCrash       => if null selfPos then Just (g, anyRec) else Nothing
                   OpUnreachable => if null selfPos then Just (g, anyRec) else Nothing
                   OpTailCall    =>
                     if not (null selfPos) then Nothing
                     else case tn.arg of
                            ArgCall _ cn =>
                              if cn == origName then
                                if length tn.src /= arity then Nothing
                                else
                                  let tn' = { src := bParam :: tn.src, arg := ArgCall swIdx' swName } tn
                                  in Just (putSwNode tn' g, anyRec)
                              else
                                let (cId, g1) = addSwNode OpCall TStr rid tn.src tn.arg g
                                    (bwId, g2) = addSwNode OpStrWrite TBuilder rid [bParam, cId] ArgNone g1
                                    tn' = MkUOpNode termId OpReturn 0 TUnit rid [bwId] ArgNone
                                    rn' = { stmts := oldSt ++ [cId, bwId] } rn
                                in Just (putSwRgn rn' (putSwNode tn' g2), anyRec)
                            _ => Nothing
                   OpReturn =>
                     case tn.src of
                       [retV] =>
                         case selfPos of
                           [] =>
                             if isEmptyStrMap g.nodeMap retV then
                               Just (putSwNode ({ src := [bParam] } tn) g, anyRec)
                             else case getSwNode retV g of
                               Just rv =>
                                 if rv.op == OpStrConcat && rv.home == rid && getUseCount uses retV == 1
                                   then Just (toStrWriteSw retV bParam rv.src g, anyRec)
                                   else
                                     let (bwId, g1) = addSwNode OpStrWrite TBuilder rid [bParam, retV] ArgNone g
                                         tn' = { src := [bwId] } tn
                                         rn' = { stmts := oldSt ++ [bwId] } rn
                                     in Just (putSwRgn rn' (putSwNode tn' g1), anyRec)
                               Nothing => Nothing
                           [sp] =>
                             case nthList sp oldSt of
                               Nothing => Nothing
                               Just selfId =>
                                 if getUseCount uses selfId /= 1 then Nothing
                                 else
                                   let stmtIdx = buildStmtIndexMap 0 oldSt empty
                                       splitInfo : Maybe (Nat, List UOpId, List UOpId, Bool)
                                       splitInfo =
                                         if retV == selfId then Just (sp, [], [], anyRec)
                                         else case getSwNode retV g of
                                                Nothing => Nothing
                                                Just rv =>
                                                  if rv.op /= OpStrConcat || rv.home /= rid || getUseCount uses retV /= 1
                                                    then Nothing
                                                    else case lookup retV stmtIdx of
                                                           Nothing => Nothing
                                                           Just cPos =>
                                                             if cPos <= sp then Nothing
                                                             else case splitOnSelf g.nodeMap selfId rv.src of
                                                                    Nothing => Nothing
                                                                    Just (pre, post) =>
                                                                      Just (cPos, pre, post, anyRec || not (null pre) || not (null post))
                                   in case splitInfo of
                                        Nothing => Nothing
                                        Just (catPos, pre, post, anyRec') =>
                                          case collectHoistPositions isPureCallee g rid stmtIdx sp catPos pre of
                                            Nothing => Nothing
                                            Just hoistIdxs =>
                                              let beforeSp  = fst (splitAtList sp oldSt)
                                                  hoisted   = filterStmtsByIdx (\i, _ => i > sp && contains i hoistIdxs) 0 oldSt
                                                  (bIn, newStPre, g1) =
                                                    if null pre then (bParam, beforeSp ++ hoisted, g)
                                                    else let (wId, g0) = addSwNode OpStrWrite TBuilder rid (bParam :: pre) ArgNone g
                                                         in (wId, beforeSp ++ hoisted ++ [wId], g0)
                                                  trailing  = filterStmtsByIdx (\i, s => i > sp && not (contains i hoistIdxs) && s /= retV) 0 oldSt
                                              in if null post && null trailing then
                                                   case getSwNode selfId g1 of
                                                     Nothing => Nothing
                                                     Just selfNd =>
                                                       let g2 = killSwNode selfId rid g1
                                                           g3 = if retV /= selfId then killSwNode retV rid g2 else g2
                                                           tc = MkUOpNode termId OpTailCall 0 TUnit rid (bIn :: selfNd.src) (ArgCall swIdx' swName)
                                                           rn' = { stmts := newStPre } rn
                                                       in Just (putSwRgn rn' (putSwNode tc g3), anyRec')
                                                 else
                                                   case getSwNode selfId g1 of
                                                     Nothing => Nothing
                                                     Just selfNd =>
                                                       let selfNd' = { ty := TBuilder, src := bIn :: selfNd.src, arg := ArgCall swIdx' swName } selfNd
                                                           g2 = putSwNode selfNd' g1
                                                           remSt = filterStmtsByIdx (\i, _ => i > sp && not (contains i hoistIdxs)) 0 oldSt
                                                           (finalTail, g3) = rewritePostStmts rid selfId retV post termId remSt g2
                                                           rn' = { stmts := newStPre ++ (selfId :: finalTail) } rn
                                                       in Just (putSwRgn rn' g3, anyRec')
                           _ => Nothing
                       _ => Nothing
                   _ => Nothing

    transformRegions : String -> Nat -> Nat -> String -> UOpId -> SortedMap UOpId Nat ->
                       List RegionNode -> SwGraph -> Bool -> Maybe (SwGraph, Bool)
    transformRegions _ _ _ _ _ _ [] g anyRec = Just (g, anyRec)
    transformRegions origName arity swIdx' swName bParam uses (rn :: rest) g anyRec =
      case transformOneRgn origName arity swIdx' swName bParam uses rn g anyRec of
        Nothing => Nothing
        Just (g1, anyRec1) => transformRegions origName arity swIdx' swName bParam uses rest g1 anyRec1

-- Module entry point

moduleTypeEnvSW : UIRModule -> TypeEnv
moduleTypeEnvSW = UOp.Pass.Rewrite.moduleTypeEnv

||| Lower tail-recursive `TStr` accumulators and self-recursive `OpStrConcat`
||| functions into O(n) linear `TBuilder` + `OpStrWrite` workers.
public export
lowerStringWritersWithStats : UIRModule -> (UIRModule, StrWriterStats)
lowerStringWritersWithStats mod =
  let origCount = length mod.fns
      tenv      = moduleTypeEnvSW mod
      effMap    = computeFnEffectsMap tenv mod.fns
      wrMap     = computeFnWritesMemMap mod.fns
      fnEff     = \nm => fromMaybe (MkEffects True True True True True) (lookup nm effMap)
      fnWrites  = \nm => fromMaybe True (lookup nm wrMap)
      isPure    = \nm => effectsCanEliminate (fnEff nm) && not (fnWrites nm)
      initNames = fromList (map (.fnName) mod.fns)
      (rewRev, addRev, st) = go tenv fnEff fnWrites isPure initNames origCount origCount mod.fns [] [] (MkStrWriterStats 0 0)
  in ({ fns := reverse rewRev ++ reverse addRev } mod, st)
  where
    go : TypeEnv -> (String -> Effects) -> (String -> Bool) -> (String -> Bool) ->
         SortedSet String -> Nat -> Nat -> List FnGraph ->
         List FnGraph -> List FnGraph -> StrWriterStats ->
         (List FnGraph, List FnGraph, StrWriterStats)
    go _ _ _ _ _ _ _ [] rewRev addRev st = (rewRev, addRev, st)
    go tenv fnEff fnWrites isPure usedNames nameBound nextIdx (fg :: rest) rewRev addRev st =
      if not (isSimpleSwitchTree fg)
        then go tenv fnEff fnWrites isPure usedNames nameBound nextIdx rest (fg :: rewRev) addRev st
        else case tryLowerTailAcc usedNames nameBound nextIdx fg of
               Just (wrapper, sw, swName) =>
                 go tenv fnEff fnWrites isPure (insert swName usedNames) (S nameBound) (S nextIdx) rest
                    (wrapper :: rewRev) (sw :: addRev) ({ tailAccLowered $= S } st)
               Nothing =>
                 case tryLowerSelfRec tenv fnEff fnWrites isPure usedNames nameBound nextIdx fg of
                   Just (wrapper, sw, swName) =>
                     go tenv fnEff fnWrites isPure (insert swName usedNames) (S nameBound) (S nextIdx) rest
                        (wrapper :: rewRev) (sw :: addRev) ({ selfRecLowered $= S } st)
                   Nothing =>
                     go tenv fnEff fnWrites isPure usedNames nameBound nextIdx rest (fg :: rewRev) addRev st

public export
lowerStringWriters : UIRModule -> UIRModule
lowerStringWriters = Builtin.fst . lowerStringWritersWithStats
