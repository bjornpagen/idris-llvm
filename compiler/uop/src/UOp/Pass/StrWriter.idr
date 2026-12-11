-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| String-writer lowering: transforms tail-recursive `TStr` accumulators and
||| self-recursive `OpStrConcat` builders into linear `OpStrWrite` + `TBuilder`
||| workers with O(n) amortized writes, tail-call promotion, and canonical
||| `SymStrFreeze` wrappers (100% total, zero stringly-typed symbols).
module UOp.Pass.StrWriter

import Data.List
import Data.Maybe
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

-- Helpers

effectsCanEliminate : Effects -> Bool
effectsCanEliminate e =
  not e.io && not e.crash && not e.diverge && not e.exit && not e.wait

lookupAssoc : Eq k => k -> List (k, v) -> Maybe v
lookupAssoc _ [] = Nothing
lookupAssoc k ((a, b) :: rest) = if k == a then Just b else lookupAssoc k rest

nthList : Nat -> List a -> Maybe a
nthList _ [] = Nothing
nthList Z (x :: _) = Just x
nthList (S k) (_ :: xs) = nthList k xs

setNth : Nat -> a -> List a -> List a
setNth _ _ [] = []
setNth Z v (_ :: xs) = v :: xs
setNth (S k) v (x :: xs) = x :: setNth k v xs

replaceNode : UOpNode -> List UOpNode -> List UOpNode
replaceNode nd [] = []
replaceNode nd (x :: xs) =
  if x.nodeId == nd.nodeId then nd :: xs else x :: replaceNode nd xs

replaceRegion : RegionNode -> List RegionNode -> List RegionNode
replaceRegion rn [] = []
replaceRegion rn (x :: xs) =
  if x.rgnId == rn.rgnId then rn :: xs else x :: replaceRegion rn xs

nextNodeId : FnGraph -> UOpId
nextNodeId fg = length fg.nodes

addDenseNode : Op -> Ty -> RegionId -> List UOpId -> ArgPayload -> FnGraph -> (UOpId, FnGraph)
addDenseNode op ty home src arg fg =
  let nid = nextNodeId fg
      nd  = MkUOpNode nid op 0 ty home src arg
  in (nid, { nodes := fg.nodes ++ [nd] } fg)

killNode : UOpId -> RegionId -> FnGraph -> FnGraph
killNode uid home fg =
  { nodes := replaceNode (MkUOpNode uid OpConst 0 TUnit home [] (ArgConst CUnit)) fg.nodes } fg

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

isEmptyStr : List UOpNode -> UOpId -> Bool
isEmptyStr nodes uid =
  case lookupNode uid nodes of
    Just nd => nd.op == OpConst && nd.arg == ArgConst (CStr "")
    Nothing => False

toStrWrite : UOpId -> UOpId -> List UOpId -> FnGraph -> FnGraph
toStrWrite uid bIn parts fg =
  case lookupNode uid fg.nodes of
    Nothing => fg
    Just nd =>
      let nonEmpty = filter (\p => not (isEmptyStr fg.nodes p)) parts
          nd' = MkUOpNode nd.nodeId OpStrWrite nd.flags TBuilder nd.home (bIn :: nonEmpty) ArgNone
      in { nodes := replaceNode nd' fg.nodes } fg

uniqueFnName : List FnGraph -> String -> String
uniqueFnName fns base =
  if not (hasName base) then base else tryIdx (S (length fns)) 1
  where
    hasName : String -> Bool
    hasName nm = any (\f => f.fnName == nm) fns

    tryIdx : Nat -> Nat -> String
    tryIdx Z k = base ++ "_" ++ show k
    tryIdx (S fuel) k =
      let cand = base ++ "_" ++ show k
      in if not (hasName cand) then cand else tryIdx fuel (S k)

isSwitchTreeOp : Op -> Bool
isSwitchTreeOp OpConst      = True
isSwitchTreeOp OpParam      = True
isSwitchTreeOp OpAlu        = True
isSwitchTreeOp OpCast       = True
isSwitchTreeOp OpWhere      = True
isSwitchTreeOp OpSwitch     = True
isSwitchTreeOp OpReturn     = True
isSwitchTreeOp OpCall       = True
isSwitchTreeOp OpTailCall   = True
isSwitchTreeOp OpGuard      = True
isSwitchTreeOp OpCrash      = True
isSwitchTreeOp OpUnreachable = True
isSwitchTreeOp OpCon        = True
isSwitchTreeOp OpField      = True
isSwitchTreeOp OpTag        = True
isSwitchTreeOp OpStrConcat  = True
isSwitchTreeOp OpExtCall    = True
isSwitchTreeOp OpMemoForce  = True
isSwitchTreeOp OpArrayIndex = True
isSwitchTreeOp OpArrayView  = True
isSwitchTreeOp _            = False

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

isSafeToHoist : (String -> Bool) -> FnGraph -> UOpId -> Bool
isSafeToHoist isPureCallee fg uid =
  case lookupNode uid fg.nodes of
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

countUsesOf : List UOpNode -> UOpId -> Nat
countUsesOf nodes uid =
  foldl (\acc, nd => acc + length (filter (== uid) nd.src)) 0 nodes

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

addUniqId : UOpId -> List UOpId -> List UOpId
addUniqId x xs = if elem x xs then xs else x :: xs

switchTargets : ArgPayload -> List RegionId
switchTargets (ArgSwitch arms defR) = map Builtin.snd arms ++ [defR]
switchTargets _                     = []

checkTailAccCandidate : FnGraph -> Nat -> UOpId -> List UOpId -> Maybe (List UOpId)
checkTailAccCandidate fg accIdx accId inSt =
  let fuel = S (length fg.regions)
  in case walk fuel [(fg.root, accId)] [accId] [] 0 of
       Nothing => Nothing
       Just (chain, cats, catCnt) =>
         if catCnt == 0 then Nothing
         else if any (\nd => not (elem nd.nodeId inSt) && any (\s => elem s chain) nd.src) fg.nodes
           then Nothing
           else Just cats
  where
    walkStmts : List UOpId -> UOpId -> List UOpId -> List UOpId -> Nat ->
                Maybe (UOpId, List UOpId, List UOpId, Nat)
    walkStmts [] curB chain cats cnt = Just (curB, chain, cats, cnt)
    walkStmts (sid :: rest) curB chain cats cnt =
      case lookupNode sid fg.nodes of
        Nothing => Nothing
        Just nd =>
          case (nd.op, nd.src) of
            (OpStrConcat, (s0 :: parts)) =>
              if s0 == curB
                then if any (\p => elem p chain) parts
                       then Nothing
                       else walkStmts rest sid (addUniqId sid chain) (addUniqId sid cats) (S cnt)
                else if any (\s => elem s chain) nd.src
                       then Nothing
                       else walkStmts rest curB chain cats cnt
            _ =>
              if any (\s => elem s chain) nd.src
                then Nothing
                else walkStmts rest curB chain cats cnt

    walk : Nat -> List (RegionId, UOpId) -> List UOpId -> List UOpId -> Nat ->
           Maybe (List UOpId, List UOpId, Nat)
    walk _ [] chain cats cnt = Just (chain, cats, cnt)
    walk Z _ _ _ _ = Nothing
    walk (S fuel) ((rid, curB0) :: stk) chain cats cnt =
      case lookupRegion rid fg.regions of
        Nothing => Nothing
        Just rn =>
          case walkStmts rn.stmts curB0 chain cats cnt of
            Nothing => Nothing
            Just (curB, chain1, cats1, cnt1) =>
              case lookupNode rn.term fg.nodes of
                Nothing => Nothing
                Just tn =>
                  case tn.op of
                    OpReturn =>
                      if tn.src == [curB]
                        then walk fuel stk chain1 cats1 cnt1
                        else Nothing
                    OpTailCall =>
                      if isNamedCall OpTailCall fg.fnName tn
                         && length tn.src == length fg.params
                         && nthList accIdx tn.src == Just curB
                         && not (otherUsesChain 0 tn.src chain1)
                        then walk fuel stk chain1 cats1 cnt1
                        else Nothing
                    OpSwitch =>
                      case tn.src of
                        [scrut] =>
                          if elem scrut chain1 then Nothing
                          else let pushed = map (\ar => (ar, curB)) (switchTargets tn.arg)
                               in walk fuel (pushed ++ stk) chain1 cats1 cnt1
                        _ => Nothing
                    OpCrash =>
                      if any (\s => elem s chain1) tn.src then Nothing
                      else walk fuel stk chain1 cats1 cnt1
                    OpUnreachable =>
                      if any (\s => elem s chain1) tn.src then Nothing
                      else walk fuel stk chain1 cats1 cnt1
                    _ => Nothing
      where
        otherUsesChain : Nat -> List UOpId -> List UOpId -> Bool
        otherUsesChain _ [] _ = False
        otherUsesChain idx (s :: ss) ch =
          if idx == accIdx then otherUsesChain (S idx) ss ch
          else elem s ch || otherUsesChain (S idx) ss ch

tryLowerTailAcc : UIRModule -> Nat -> Maybe UIRModule
tryLowerTailAcc mod fnIdx =
  case nthList fnIdx mod.fns of
    Nothing => Nothing
    Just fg =>
      if any (isNamedCall OpCall fg.fnName) fg.nodes then Nothing
      else if not (any (isNamedCall OpTailCall fg.fnName) fg.nodes) then Nothing
      else case lookupRegion fg.root fg.regions of
             Nothing => Nothing
             Just rootR =>
               let inSt = concatMap (\rn => rn.term :: rn.stmts) fg.regions
               in tryParams 0 fg.params rootR.params fg inSt
  where
    rewriteSwNode : Nat -> String -> String -> Nat -> UOpId -> List UOpId -> UOpNode -> UOpNode
    rewriteSwNode swIdx swName origName accIdx accId cats nd =
      if nd.nodeId == accId then
        MkUOpNode nd.nodeId nd.op nd.flags TBuilder nd.home nd.src (ArgParamSlot accIdx Owned)
      else if elem nd.nodeId cats then
        case nd.src of
          (bIn :: parts) =>
            MkUOpNode nd.nodeId OpStrWrite nd.flags TBuilder nd.home (bIn :: parts) ArgNone
          _ => nd
      else if isNamedCall OpTailCall origName nd then
        MkUOpNode nd.nodeId nd.op nd.flags nd.ty nd.home nd.src (ArgCall swIdx swName)
      else nd

    filterEmptyWriteParts : List UOpNode -> List UOpId -> UOpNode -> UOpNode
    filterEmptyWriteParts allNodes cats nd =
      if elem nd.nodeId cats then
        case nd.src of
          (bIn :: parts) =>
            let clean = filter (\p => not (isEmptyStr allNodes p)) parts
            in { src := bIn :: clean } nd
          _ => nd
      else nd

    tryParams : Nat -> List (Ty, OwnershipMode) -> List UOpId -> FnGraph -> List UOpId -> Maybe UIRModule
    tryParams _ [] _ _ _ = Nothing
    tryParams _ _ [] _ _ = Nothing
    tryParams accIdx ((pty, _) :: ps) (accId :: rps) fg inSt =
      if pty /= TStr then tryParams (S accIdx) ps rps fg inSt
      else case checkTailAccCandidate fg accIdx accId inSt of
             Nothing => tryParams (S accIdx) ps rps fg inSt
             Just cats =>
               let origName   = fg.fnName
                   origParams = fg.params
                   swIdx      = length mod.fns
                   swName     = uniqueFnName mod.fns (origName ++ "__sw")
                   swParams   = setNth accIdx (TBuilder, Owned) fg.params
                   rawNodes   = map (rewriteSwNode swIdx swName origName accIdx accId cats) fg.nodes
                   cleanNodes = map (filterEmptyWriteParts fg.nodes cats) rawNodes
                   sw         = MkFnGraph swName swParams TBuilder fg.root cleanNodes fg.regions
                   wrapper    = buildWrapper origName origParams swIdx swName (Just accIdx)
                   fns'       = setNth fnIdx wrapper mod.fns ++ [sw]
               in Just ({ fns := fns' } mod)

-- Pass 2: Sink self-calls into switches + self-recursive StrConcat lowering

collectSubtreeRgns : FnGraph -> RegionId -> List RegionId
collectSubtreeRgns fg start = go (S (length fg.regions)) [start] []
  where
    childRgnsOf : RegionId -> List RegionId
    childRgnsOf r = map (.rgnId) (filter (\rn => rn.parent == Just r) fg.regions)

    go : Nat -> List RegionId -> List RegionId -> List RegionId
    go _ [] acc = acc
    go Z _ acc = acc
    go (S fuel) (r :: stk) acc =
      if elem r acc then go fuel stk acc
      else go fuel (childRgnsOf r ++ stk) (r :: acc)

isDeadArm : FnGraph -> RegionId -> Bool
isDeadArm fg rid =
  case lookupRegion rid fg.regions of
    Nothing => False
    Just rn =>
      null rn.stmts &&
      case lookupNode rn.term fg.nodes of
        Nothing => False
        Just tn =>
          tn.op == OpUnreachable ||
          case (tn.op, tn.arg) of
            (OpCrash, ArgCrash CrashPremiseFalse _) => True
            _ => False

indexOfId : UOpId -> List UOpId -> Maybe Nat
indexOfId target xs = go 0 xs
  where
    go : Nat -> List UOpId -> Maybe Nat
    go _ [] = Nothing
    go i (x :: rest) = if x == target then Just i else go (S i) rest

splitAtList : Nat -> List a -> (List a, List a)
splitAtList Z xs = ([], xs)
splitAtList _ [] = ([], [])
splitAtList (S k) (x :: xs) =
  let (l, r) = splitAtList k xs in (x :: l, r)

sinkOneSelfCall : String -> (String -> Bool) -> FnGraph -> Maybe FnGraph
sinkOneSelfCall origName isPureCallee fg = tryRgns fg.regions
  where
    partitionAfter : List UOpId -> List UOpId -> List UOpId -> Maybe (List UOpId, List UOpId)
    partitionAfter [] suf stay = Just (suf, stay)
    partitionAfter (u :: rest) suf stay =
      case lookupNode u fg.nodes of
        Nothing => Nothing
        Just nd =>
          if any (\s => elem s suf) nd.src then
            if nd.op == OpStrConcat then partitionAfter rest (suf ++ [u]) stay
            else Nothing
          else if isNamedCall OpCall origName nd || not (isSafeToHoist isPureCallee fg u) then
            Nothing
          else partitionAfter rest suf (stay ++ [u])

    closeNeeds : List UOpId -> List UOpId -> List UOpId
    closeNeeds suf needed = go (S (length suf)) needed
      where
        stepOnce : List UOpId -> List UOpId
        stepOnce cur =
          foldl (\acc, u =>
            if elem u acc then
              case lookupNode u fg.nodes of
                Nothing => acc
                Just nd => foldl (\a, s => if elem s suf then addUniqId s a else a) acc nd.src
            else acc) cur suf

        go : Nat -> List UOpId -> List UOpId
        go Z cur = cur
        go (S k) cur =
          let nxt = stepOnce cur
          in if length nxt == length cur then cur else go k nxt

    cloneSuffixIntoArm : RegionId -> List RegionId -> List UOpId -> List UOpId -> FnGraph -> FnGraph
    cloneSuffixIntoArm armR subRgns suf needed cur =
      let toClone = filter (\u => elem u needed) suf
      in if null toClone then cur
         else
           let (sMap, clonedIds, cur1) = cloneSeq toClone [] [] cur
               remappedNodes = map (\nd =>
                 if elem nd.home subRgns
                   then { src := map (\s => fromMaybe s (lookupAssoc s sMap)) nd.src } nd
                   else nd) cur1.nodes
               cur2 = { nodes := remappedNodes } cur1
               cur3 = case lookupRegion armR cur2.regions of
                        Nothing => cur2
                        Just arn =>
                          { regions := replaceRegion ({ stmts := clonedIds ++ arn.stmts } arn) cur2.regions } cur2
           in cur3
      where
        cloneSeq : List UOpId -> List (UOpId, UOpId) -> List UOpId -> FnGraph ->
                   (List (UOpId, UOpId), List UOpId, FnGraph)
        cloneSeq [] mp ids g = (mp, ids, g)
        cloneSeq (u :: us) mp ids g =
          case lookupNode u g.nodes of
            Nothing => cloneSeq us mp ids g
            Just nd =>
              let newSrc = map (\s => fromMaybe s (lookupAssoc s mp)) nd.src
                  (nid, g1) = addDenseNode nd.op nd.ty armR newSrc nd.arg g
              in cloneSeq us ((u, nid) :: mp) (ids ++ [nid]) g1

    tryOneRgn : RegionNode -> Maybe FnGraph
    tryOneRgn rn =
      case lookupNode rn.term fg.nodes of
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
                          case partitionAfter tailSt [selfU] [] of
                            Nothing => Nothing
                            Just (suffix, stay) =>
                              let arms = switchTargets tn.arg
                                  armSubtrees = map (\ar => (ar, collectSubtreeRgns fg ar)) arms
                                  badInCur = any (\nd => nd.home == rn.rgnId && not (elem nd.nodeId suffix)
                                                         && any (\s => elem s suffix) nd.src) fg.nodes
                              in if badInCur then Nothing
                                 else
                                   let armNeedList = map (\(ar, subs) =>
                                         let direct = foldl (\acc, nd =>
                                               if elem nd.home subs
                                                 then foldl (\a, s => if elem s suffix then addUniqId s a else a) acc nd.src
                                                 else acc) [] fg.nodes
                                         in (ar, subs, closeNeeds suffix direct)) armSubtrees
                                       anyUses = any (\(_, _, nds) => not (null nds)) armNeedList
                                       allArmsOk = all (\(ar, _, nds) => not (null nds) || isDeadArm fg ar) armNeedList
                                   in if not anyUses || not allArmsOk then Nothing
                                      else
                                        let fg1 = foldl (\g, (ar, subs, nds) => cloneSuffixIntoArm ar subs suffix nds g) fg armNeedList
                                            rn' = { stmts := before ++ stay } rn
                                            fg2 = { regions := replaceRegion rn' fg1.regions } fg1
                                            fg3 = foldl (\g, u => killNode u rn.rgnId g) fg2 suffix
                                        in Just fg3
      where
        findSelfIdx : Nat -> List UOpId -> Maybe Nat
        findSelfIdx _ [] = Nothing
        findSelfIdx i (s :: ss) =
          case lookupNode s fg.nodes of
            Just nd => if isNamedCall OpCall origName nd then Just i else findSelfIdx (S i) ss
            Nothing => findSelfIdx (S i) ss

    tryRgns : List RegionNode -> Maybe FnGraph
    tryRgns [] = Nothing
    tryRgns (rn :: rest) =
      case tryOneRgn rn of
        Just fg' => Just fg'
        Nothing  => tryRgns rest

sinkSelfCallsIntoSwitches : String -> (String -> Bool) -> FnGraph -> FnGraph
sinkSelfCallsIntoSwitches origName isPureCallee fg = go (S (length fg.regions)) fg
  where
    go : Nat -> FnGraph -> FnGraph
    go Z cur = cur
    go (S fuel) cur =
      case sinkOneSelfCall origName isPureCallee cur of
        Nothing   => cur
        Just next => go fuel next

shiftRootParamSlots : List UOpId -> List UOpNode -> List UOpNode
shiftRootParamSlots rParams nodes =
  map (\nd =>
    if elem nd.nodeId rParams then
      case nd.arg of
        ArgParamSlot idx m => { arg := ArgParamSlot (S idx) m } nd
        _ => nd
    else nd) nodes

splitOnSelf : List UOpNode -> UOpId -> List UOpId -> Maybe (List UOpId, List UOpId)
splitOnSelf nodes selfId srcs = go srcs []
  where
    go : List UOpId -> List UOpId -> Maybe (List UOpId, List UOpId)
    go [] _ = Nothing
    go (x :: xs) preRev =
      if x == selfId then
        if elem selfId xs then Nothing
        else
          let pre  = filter (\p => not (isEmptyStr nodes p)) (reverse preRev)
              post = filter (\p => not (isEmptyStr nodes p)) xs
          in Just (pre, post)
      else go xs (x :: preRev)

collectHoistPositions : (String -> Bool) -> FnGraph -> RegionId -> List UOpId -> Nat -> Nat ->
                        List UOpId -> Maybe (List Nat)
collectHoistPositions isPureCallee fg rid oldSt sp catPos pre =
  go (S (length fg.nodes)) pre [] []
  where
    go : Nat -> List UOpId -> List UOpId -> List Nat -> Maybe (List Nat)
    go _ [] _ hoisted = Just hoisted
    go Z _ _ _ = Nothing
    go (S fuel) (u :: wl) vis hoisted =
      if elem u vis then go fuel wl vis hoisted
      else case lookupNode u fg.nodes of
             Nothing => go fuel wl (u :: vis) hoisted
             Just nd =>
               if nd.home /= rid || nd.op == OpParam || nd.op == OpConst
                 then go fuel wl (u :: vis) hoisted
                 else case indexOfId u oldSt of
                        Just idx =>
                          if idx < sp then go fuel wl (u :: vis) hoisted
                          else if idx == sp || idx >= catPos || not (isSafeToHoist isPureCallee fg u)
                            then Nothing
                            else go fuel (nd.src ++ wl) (u :: vis) (addUniqId idx hoisted)
                        Nothing =>
                          go fuel (nd.src ++ wl) (u :: vis) hoisted

tryLowerSelfRec : TypeEnv -> (String -> Effects) -> (String -> Bool) -> (String -> Bool) ->
                  UIRModule -> Nat -> Maybe UIRModule
tryLowerSelfRec tenv fnEff fnWrites isPureCallee mod fnIdx =
  case nthList fnIdx mod.fns of
    Nothing => Nothing
    Just fg0 =>
      let origName   = fg0.fnName
          origParams = fg0.params
          arity      = length origParams
      in if not (any (\nd => isNamedCall OpCall origName nd && length nd.src == arity) fg0.nodes)
           then Nothing
           else
             let work0   = sinkSelfCallsIntoSwitches origName isPureCallee fg0
                 swIdx   = length mod.fns
                 swName  = uniqueFnName mod.fns (origName ++ "__sw")
                 rootPs  = case lookupRegion work0.root work0.regions of
                             Just r  => r.params
                             Nothing => []
                 shifted = shiftRootParamSlots rootPs work0.nodes
                 work1   = { fnName := swName
                           , retTy  := TBuilder
                           , params := (TBuilder, Owned) :: origParams
                           , nodes  := shifted
                           } work0
                 (bParam, work2) = addDenseNode OpParam TBuilder work1.root [] (ArgParamSlot 0 Owned) work1
                 work3   = case lookupRegion work2.root work2.regions of
                             Nothing => work2
                             Just r  => { regions := replaceRegion ({ params := bParam :: r.params } r) work2.regions } work2
             in case transformRegions origName arity swIdx swName bParam work0 work3.regions work3 False of
                  Nothing => Nothing
                  Just (_, False) => Nothing
                  Just (swRaw, True) =>
                    let (swOpt, _) = dceAndCompactFn tenv fnEff fnWrites swRaw
                        wrapper    = buildWrapper origName origParams swIdx swName Nothing
                        fns'       = setNth fnIdx wrapper mod.fns ++ [swOpt]
                    in Just ({ fns := fns' } mod)
  where
    selfPositions : String -> Nat -> List UOpNode -> Nat -> List UOpId -> Maybe (List Nat)
    selfPositions _ _ _ _ [] = Just []
    selfPositions origName arity nodes idx (s :: ss) =
      case lookupNode s nodes of
        Nothing => Nothing
        Just nd =>
          if isNamedCall OpCall origName nd then
            if length nd.src /= arity then Nothing
            else map (idx ::) (selfPositions origName arity nodes (S idx) ss)
          else selfPositions origName arity nodes (S idx) ss

    filterStmtsByIdx : (Nat -> UOpId -> Bool) -> Nat -> List UOpId -> List UOpId
    filterStmtsByIdx _ _ [] = []
    filterStmtsByIdx p i (x :: xs) =
      if p i x then x :: filterStmtsByIdx p (S i) xs else filterStmtsByIdx p (S i) xs

    transformOneRgn : String -> Nat -> Nat -> String -> UOpId -> FnGraph -> RegionNode -> FnGraph -> Bool ->
                      Maybe (FnGraph, Bool)
    transformOneRgn origName arity swIdx swName bParam origWork rn g anyRec =
      let rid    = rn.rgnId
          oldSt  = rn.stmts
          termId = rn.term
      in case selfPositions origName arity g.nodes 0 oldSt of
           Nothing => Nothing
           Just selfPos =>
             case lookupNode termId g.nodes of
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
                                  let tn' = { src := bParam :: tn.src, arg := ArgCall swIdx swName } tn
                                  in Just ({ nodes := replaceNode tn' g.nodes } g, anyRec)
                              else
                                let (cId, g1) = addDenseNode OpCall TStr rid tn.src tn.arg g
                                    (bwId, g2) = addDenseNode OpStrWrite TBuilder rid [bParam, cId] ArgNone g1
                                    tn' = MkUOpNode termId OpReturn 0 TUnit rid [bwId] ArgNone
                                    rn' = { stmts := oldSt ++ [cId, bwId] } rn
                                    g3  = { nodes := replaceNode tn' g2.nodes
                                          , regions := replaceRegion rn' g2.regions } g2
                                in Just (g3, anyRec)
                            _ => Nothing
                   OpReturn =>
                     case tn.src of
                       [retV] =>
                         case selfPos of
                           [] =>
                             if isEmptyStr g.nodes retV then
                               let tn' = { src := [bParam] } tn
                               in Just ({ nodes := replaceNode tn' g.nodes } g, anyRec)
                             else case lookupNode retV g.nodes of
                               Just rv =>
                                 if rv.op == OpStrConcat && rv.home == rid && countUsesOf origWork.nodes retV == 1
                                   then Just (toStrWrite retV bParam rv.src g, anyRec)
                                   else
                                     let (bwId, g1) = addDenseNode OpStrWrite TBuilder rid [bParam, retV] ArgNone g
                                         tn' = { src := [bwId] } tn
                                         rn' = { stmts := oldSt ++ [bwId] } rn
                                     in Just ({ nodes := replaceNode tn' g1.nodes
                                              , regions := replaceRegion rn' g1.regions } g1, anyRec)
                               Nothing => Nothing
                           [sp] =>
                             case nthList sp oldSt of
                               Nothing => Nothing
                               Just selfId =>
                                 if countUsesOf origWork.nodes selfId /= 1 then Nothing
                                 else
                                   let splitInfo : Maybe (Nat, List UOpId, List UOpId, Bool)
                                       splitInfo =
                                         if retV == selfId then Just (sp, [], [], anyRec)
                                         else case lookupNode retV g.nodes of
                                                Nothing => Nothing
                                                Just rv =>
                                                  if rv.op /= OpStrConcat || rv.home /= rid || countUsesOf origWork.nodes retV /= 1
                                                    then Nothing
                                                    else case indexOfId retV oldSt of
                                                           Nothing => Nothing
                                                           Just cPos =>
                                                             if cPos <= sp then Nothing
                                                             else case splitOnSelf g.nodes selfId rv.src of
                                                                    Nothing => Nothing
                                                                    Just (pre, post) =>
                                                                      Just (cPos, pre, post, anyRec || not (null pre) || not (null post))
                                   in case splitInfo of
                                        Nothing => Nothing
                                        Just (catPos, pre, post, anyRec') =>
                                          case collectHoistPositions isPureCallee g rid oldSt sp catPos pre of
                                            Nothing => Nothing
                                            Just hoistIdxs =>
                                              let beforeSp  = fst (splitAtList sp oldSt)
                                                  hoisted   = filterStmtsByIdx (\i, _ => i > sp && elem i hoistIdxs) 0 oldSt
                                                  (bIn, newStPre, g1) =
                                                    if null pre then (bParam, beforeSp ++ hoisted, g)
                                                    else let (wId, g0) = addDenseNode OpStrWrite TBuilder rid (bParam :: pre) ArgNone g
                                                         in (wId, beforeSp ++ hoisted ++ [wId], g0)
                                                  trailing  = filterStmtsByIdx (\i, s => i > sp && not (elem i hoistIdxs) && s /= retV) 0 oldSt
                                              in if null post && null trailing then
                                                   case lookupNode selfId g1.nodes of
                                                     Nothing => Nothing
                                                     Just selfNd =>
                                                       let g2 = killNode selfId rid g1
                                                           g3 = if retV /= selfId then killNode retV rid g2 else g2
                                                           tc = MkUOpNode termId OpTailCall 0 TUnit rid (bIn :: selfNd.src) (ArgCall swIdx swName)
                                                           rn' = { stmts := newStPre } rn
                                                       in Just ({ nodes := replaceNode tc g3.nodes
                                                                , regions := replaceRegion rn' g3.regions } g3, anyRec')
                                                 else
                                                   case lookupNode selfId g1.nodes of
                                                     Nothing => Nothing
                                                     Just selfNd =>
                                                       let selfNd' = { ty := TBuilder, src := bIn :: selfNd.src, arg := ArgCall swIdx swName } selfNd
                                                           g2 = { nodes := replaceNode selfNd' g1.nodes } g1
                                                           remSt = filterStmtsByIdx (\i, _ => i > sp && not (elem i hoistIdxs)) 0 oldSt
                                                           (finalTail, g3) = rewritePostStmts rid selfId retV post termId remSt g2
                                                           rn' = { stmts := newStPre ++ (selfId :: finalTail) } rn
                                                       in Just ({ regions := replaceRegion rn' g3.regions } g3, anyRec')
                           _ => Nothing
                       _ => Nothing
                   _ => Nothing
      where
        rewritePostStmts : RegionId -> UOpId -> UOpId -> List UOpId -> UOpId -> List UOpId -> FnGraph ->
                           (List UOpId, FnGraph)
        rewritePostStmts _ _ _ _ _ [] g = ([], g)
        rewritePostStmts rid selfId retV post termId (sid :: rest) g =
          if sid == retV && retV /= selfId then
            if not (null post) then
              let g1 = toStrWrite sid selfId post g
                  (rs, g2) = rewritePostStmts rid selfId retV post termId rest g1
              in (sid :: rs, g2)
            else
              let g1 = killNode sid rid g
                  g2 = case lookupNode termId g1.nodes of
                         Just tn => { nodes := replaceNode ({ src := [selfId] } tn) g1.nodes } g1
                         Nothing => g1
              in rewritePostStmts rid selfId retV post termId rest g2
          else
            let (rs, g1) = rewritePostStmts rid selfId retV post termId rest g
            in (sid :: rs, g1)

    transformRegions : String -> Nat -> Nat -> String -> UOpId -> FnGraph -> List RegionNode -> FnGraph -> Bool ->
                       Maybe (FnGraph, Bool)
    transformRegions _ _ _ _ _ _ [] g anyRec = Just (g, anyRec)
    transformRegions origName arity swIdx swName bParam origWork (rn :: rest) g anyRec =
      case transformOneRgn origName arity swIdx swName bParam origWork rn g anyRec of
        Nothing => Nothing
        Just (g1, anyRec1) => transformRegions origName arity swIdx swName bParam origWork rest g1 anyRec1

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
      effs      = computeFnEffects tenv mod.fns
      writes    = computeFnWritesMem mod.fns
      fnEff     = \nm => fromMaybe (MkEffects True True True True True) (lookupAssoc nm effs)
      fnWrites  = \nm => fromMaybe True (lookupAssoc nm writes)
      isPure    = \nm => effectsCanEliminate (fnEff nm) && not (fnWrites nm)
  in go 0 origCount tenv fnEff fnWrites isPure mod (MkStrWriterStats 0 0)
  where
    go : Nat -> Nat -> TypeEnv -> (String -> Effects) -> (String -> Bool) -> (String -> Bool) ->
         UIRModule -> StrWriterStats -> (UIRModule, StrWriterStats)
    go _ Z _ _ _ _ cur st = (cur, st)
    go fi (S rem) tenv fnEff fnWrites isPure cur st =
      case nthList fi cur.fns of
        Nothing => (cur, st)
        Just fg =>
          if not (isSimpleSwitchTree fg)
            then go (S fi) rem tenv fnEff fnWrites isPure cur st
            else case tryLowerTailAcc cur fi of
                   Just cur1 =>
                     go (S fi) rem tenv fnEff fnWrites isPure cur1 ({ tailAccLowered $= S } st)
                   Nothing =>
                     case tryLowerSelfRec tenv fnEff fnWrites isPure cur fi of
                       Just cur2 =>
                         go (S fi) rem tenv fnEff fnWrites isPure cur2 ({ selfRecLowered $= S } st)
                       Nothing =>
                         go (S fi) rem tenv fnEff fnWrites isPure cur st

public export
lowerStringWriters : UIRModule -> UIRModule
lowerStringWriters = Builtin.fst . lowerStringWritersWithStats
