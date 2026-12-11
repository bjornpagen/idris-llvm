-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Shared graph normalization, inline classification, local constructor/tag
||| folding, constant switch folding, and boolean switch collapse for
||| `UOp.Pass.Inline` (100% total, zero escape hatches).
module UOp.Pass.InlineUtil

import Data.Bits
import Data.List
import Data.Maybe
import Data.String
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Layout
import UOp.Typed
import UOp.Types
import UOp.Wire

%default total

public export
nfMustTailBit : Bits16
nfMustTailBit = 2

public export
nfGpuKernelBit : Bits16
nfGpuKernelBit = 4

-- List, association & indexed graph helpers

public export
lookupAssoc : Eq k => k -> List (k, v) -> Maybe v
lookupAssoc _ [] = Nothing
lookupAssoc k ((a, b) :: rest) = if k == a then Just b else lookupAssoc k rest

public export
nthList : Nat -> List a -> Maybe a
nthList _ [] = Nothing
nthList Z (x :: _) = Just x
nthList (S k) (_ :: xs) = nthList k xs

public export
setNth : Nat -> a -> List a -> List a
setNth _ _ [] = []
setNth Z v (_ :: xs) = v :: xs
setNth (S k) v (x :: xs) = x :: setNth k v xs

public export
spliceReplace : Nat -> List a -> List a -> List a
spliceReplace _ rep [] = rep
spliceReplace Z rep (_ :: xs) = rep ++ xs
spliceReplace (S k) rep (x :: xs) = x :: spliceReplace k rep xs

public export
removeAt : Nat -> List a -> List a
removeAt _ [] = []
removeAt Z (_ :: xs) = xs
removeAt (S k) (x :: xs) = x :: removeAt k xs

public export
addUniq : Eq a => a -> List a -> List a
addUniq x xs = if elem x xs then xs else x :: xs

public export
replaceNode : UOpNode -> List UOpNode -> List UOpNode
replaceNode nd [] = []
replaceNode nd (x :: xs) =
  if x.nodeId == nd.nodeId then nd :: xs else x :: replaceNode nd xs

public export
replaceRegion : RegionNode -> List RegionNode -> List RegionNode
replaceRegion rn [] = []
replaceRegion rn (x :: xs) =
  if x.rgnId == rn.rgnId then rn :: xs else x :: replaceRegion rn xs

public export
findSumCtors : Nat -> List (Nat, List (List Ty)) -> Maybe (List (List Ty))
findSumCtors _ [] = Nothing
findSumCtors sid ((s, cs) :: rest) = if s == sid then Just cs else findSumCtors sid rest

public export
buildNodeMap : FnGraph -> NatMap UOpNode
buildNodeMap fg = go fg.nodes nmEmpty
  where
    go : List UOpNode -> NatMap UOpNode -> NatMap UOpNode
    go [] acc = acc
    go (nd :: rest) acc = go rest (nmInsert nd.nodeId nd acc)

public export
buildRgnMap : FnGraph -> NatMap RegionNode
buildRgnMap fg = go fg.regions nmEmpty
  where
    go : List RegionNode -> NatMap RegionNode -> NatMap RegionNode
    go [] acc = acc
    go (rn :: rest) acc = go rest (nmInsert rn.rgnId rn acc)

public export
buildChildRgnMap : Bool -> List RegionNode -> NatMap (List RegionId)
buildChildRgnMap stopAtNested rgns = go (reverse rgns) nmEmpty
  where
    isNested : RegionKind -> Bool
    isNested RgnLambda     = True
    isNested RgnMemo       = True
    isNested RgnArrayBody  = True
    isNested RgnRangeBody  = True
    isNested RgnReduceBody = True
    isNested RgnUpdateBody = True
    isNested _             = False

    go : List RegionNode -> NatMap (List RegionId) -> NatMap (List RegionId)
    go [] acc = acc
    go (rn :: rest) acc =
      if stopAtNested && isNested rn.kind then go rest acc
      else case rn.parent of
             Nothing => go rest acc
             Just p  => go rest (nmCons p rn.rgnId acc)

public export
buildNodesByRgnMap : List UOpNode -> NatMap (List UOpNode)
buildNodesByRgnMap nds = go (reverse nds) nmEmpty
  where
    go : List UOpNode -> NatMap (List UOpNode) -> NatMap (List UOpNode)
    go [] acc = acc
    go (nd :: rest) acc = go rest (nmCons nd.home nd acc)

public export
buildSumCtorsMap : List (Nat, List (List Ty)) -> NatMap (List (List Ty))
buildSumCtorsMap sums = go sums nmEmpty
  where
    go : List (Nat, List (List Ty)) -> NatMap (List (List Ty)) -> NatMap (List (List Ty))
    go [] acc = acc
    go ((sid, cs) :: rest) acc = go rest (nmInsert sid cs acc)

public export
resolveSubstM : Nat -> NatMap UOpId -> UOpId -> UOpId
resolveSubstM Z _ u = u
resolveSubstM (S fuel) mp u =
  case nmLookup u mp of
    Nothing => u
    Just v  => if v == u then u else resolveSubstM fuel mp v

-- Op classification & machine-checked structural proofs

public export
isNoClauseCrash : UOpNode -> Bool
isNoClauseCrash nd =
  nd.op == OpCrash &&
  case nd.arg of
    ArgCrash CrashNoClauseMatched _ => True
    _ => False

public export
isBlockOp : Op -> Bool
isBlockOp OpLoop        = True
isBlockOp OpRange       = True
isBlockOp OpReduce      = True
isBlockOp OpAlloc       = True
isBlockOp OpArrayBuild  = True
isBlockOp OpArrayUpdate = True
isBlockOp OpWait        = True
isBlockOp OpLambda      = True
isBlockOp OpApply       = True
isBlockOp OpMemoDelay   = True
isBlockOp OpHole        = True
isBlockOp OpFrameOp     = True
isBlockOp OpDup         = True
isBlockOp OpDrop        = True
isBlockOp OpReset       = True
isBlockOp OpReuse       = True
isBlockOp OpIsUnique    = True
isBlockOp _             = False

||| Machine-checked invariant: `OpGuard` is never a blocking op (Guard is a leaf
||| for inlining classification so guarded tiny helpers inline cleanly).
public export
0 guardNotBlockOp : isBlockOp OpGuard = False
guardNotBlockOp = Refl

||| Machine-checked invariant: no `RolePure` op is ever classified as a block op.
public export
0 pureOpsNotBlockOp : (op : Op) -> opRole op = RolePure -> isBlockOp op = False
pureOpsNotBlockOp OpConst       _ = Refl
pureOpsNotBlockOp OpParam       _ = Refl
pureOpsNotBlockOp OpAlu         _ = Refl
pureOpsNotBlockOp OpCast        _ = Refl
pureOpsNotBlockOp OpWhere       _ = Refl
pureOpsNotBlockOp OpField       _ = Refl
pureOpsNotBlockOp OpTag         _ = Refl
pureOpsNotBlockOp OpArrayIndex  _ = Refl
pureOpsNotBlockOp OpArrayView   _ = Refl
pureOpsNotBlockOp OpJoin        Refl impossible
pureOpsNotBlockOp OpJump        Refl impossible
pureOpsNotBlockOp OpSwitch      Refl impossible
pureOpsNotBlockOp OpLoop        Refl impossible
pureOpsNotBlockOp OpReturn      Refl impossible
pureOpsNotBlockOp OpGuard       Refl impossible
pureOpsNotBlockOp OpCrash       Refl impossible
pureOpsNotBlockOp OpUnreachable Refl impossible
pureOpsNotBlockOp OpCall        Refl impossible
pureOpsNotBlockOp OpTailCall    Refl impossible
pureOpsNotBlockOp OpExtCall     Refl impossible
pureOpsNotBlockOp OpCon         Refl impossible
pureOpsNotBlockOp OpLambda      Refl impossible
pureOpsNotBlockOp OpApply       Refl impossible
pureOpsNotBlockOp OpMemoDelay   Refl impossible
pureOpsNotBlockOp OpMemoForce   Refl impossible
pureOpsNotBlockOp OpArrayBuild  Refl impossible
pureOpsNotBlockOp OpRange       Refl impossible
pureOpsNotBlockOp OpReduce      Refl impossible
pureOpsNotBlockOp OpBarrier     Refl impossible
pureOpsNotBlockOp OpAlloc       Refl impossible
pureOpsNotBlockOp OpLoad        Refl impossible
pureOpsNotBlockOp OpStore       Refl impossible
pureOpsNotBlockOp OpExchange    Refl impossible
pureOpsNotBlockOp OpSwap        Refl impossible
pureOpsNotBlockOp OpArrayUpdate Refl impossible
pureOpsNotBlockOp OpStrConcat   Refl impossible
pureOpsNotBlockOp OpStrWrite    Refl impossible
pureOpsNotBlockOp OpDup         Refl impossible
pureOpsNotBlockOp OpDrop        Refl impossible
pureOpsNotBlockOp OpIsUnique    Refl impossible
pureOpsNotBlockOp OpReset       Refl impossible
pureOpsNotBlockOp OpReuse       Refl impossible
pureOpsNotBlockOp OpHole        Refl impossible
pureOpsNotBlockOp OpFrameOp     Refl impossible
pureOpsNotBlockOp OpWait        Refl impossible

public export
isCallNode : UOpNode -> Bool
isCallNode nd =
  (nd.op == OpCall || nd.op == OpTailCall) &&
  case nd.arg of
    ArgCall _ _ => True
    _           => False

startsWithStr : String -> String -> Bool
startsWithStr pref s =
  let plen = length pref
  in length s >= plen && substr 0 plen s == pref

containsSubstr : String -> String -> Bool
containsSubstr needle hay =
  let nlen = length needle
      hlen = length hay
  in if nlen == 0 then True
     else if hlen < nlen then False
     else go 0 (S (minus hlen nlen)) nlen
  where
    go : Nat -> Nat -> Nat -> Bool
    go _ Z _ = False
    go i (S rem) nlen =
      if substr i nlen hay == needle then True
      else go (S i) rem nlen

public export
isHelperName : String -> Bool
isHelperName n =
     startsWithStr "__idris_lam_" n
  || startsWithStr "__idris_apply_clos_" n
  || containsSubstr "_case_block_in_" n
  || containsSubstr "_with_block_in_" n

public export
isLamHelperName : String -> Bool
isLamHelperName = startsWithStr "__idris_lam_"

public export
matchConOrAtom : UOpNode -> Maybe (Nat, Nat)
matchConOrAtom nd =
  case (nd.op, nd.arg) of
    (OpCon, ArgCon sid cid mask) => if mask == 0 then Just (sid, cid) else Nothing
    (OpConst, ArgConst (CAtom sid cid)) => Just (sid, cid)
    _ => Nothing

-- Graph mutation & traversal helpers

public export
addDenseNode : Op -> Bits16 -> Ty -> RegionId -> List UOpId -> ArgPayload -> FnGraph -> (UOpId, FnGraph)
addDenseNode op fl ty home src arg fg =
  let nid = length fg.nodes
      nd  = MkUOpNode nid op fl ty home src arg
  in (nid, { nodes := fg.nodes ++ [nd] } fg)

public export
killNode : UOpId -> RegionId -> FnGraph -> FnGraph
killNode uid home fg =
  { nodes := replaceNode (MkUOpNode uid OpConst 0 TUnit home [] (ArgConst CUnit)) fg.nodes } fg

public export
replaceAllUses : UOpId -> UOpId -> FnGraph -> FnGraph
replaceAllUses oldId newId fg =
  { nodes := map (\nd => { src := map (\s => if s == oldId then newId else s) nd.src } nd) fg.nodes } fg

public export
reparentRegion : RegionId -> RegionId -> FnGraph -> FnGraph
reparentRegion oldR newR fg =
  let nds' = map (\nd => if nd.home == oldR then { home := newR } nd else nd) fg.nodes
      rgs' = map (\rn => if rn.parent == Just oldR then { parent := Just newR } rn else rn) fg.regions
  in { nodes := nds', regions := rgs' } fg

public export
demoteTailCall : UOpId -> RegionId -> Ty -> Op -> ArgPayload -> FnGraph -> FnGraph
demoteTailCall tid home callTy newTermOp newTermArg fg =
  case lookupNode tid fg.nodes of
    Nothing => fg
    Just tn =>
      let cFlags = tn.flags .&. complement nfMustTailBit
          (cid, fg1) = addDenseNode OpCall cFlags callTy home tn.src tn.arg fg
          tn' = MkUOpNode tid newTermOp 0 TUnit home [cid] newTermArg
          rgs' = case lookupRegion home fg1.regions of
                   Nothing => fg1.regions
                   Just rn => replaceRegion ({ stmts := rn.stmts ++ [cid] } rn) fg1.regions
      in { nodes := replaceNode tn' fg1.nodes, regions := rgs' } fg1

public export
argChildRegions : ArgPayload -> List RegionId
argChildRegions (ArgRegion r)       = [r]
argChildRegions (ArgSwitch arms d)  = map Builtin.snd arms ++ [d]
argChildRegions (ArgWait r c)       = [r, c]
argChildRegions (ArgLambda _ r)     = [r]
argChildRegions (ArgMemoDelay _ r)  = [r]
argChildRegions (ArgArrayBuild _ r) = [r]
argChildRegions (ArgRange _ r)      = [r]
argChildRegions (ArgReduce _ r)     = [r]
argChildRegions (ArgArrayUpdate r)  = [r]
argChildRegions _                   = []

public export
remapArgPayload : (RegionId -> RegionId) -> ArgPayload -> ArgPayload
remapArgPayload f (ArgRegion r)       = ArgRegion (f r)
remapArgPayload f (ArgJump r)         = ArgJump (f r)
remapArgPayload f (ArgSwitch arms d)  = ArgSwitch (map (\(k, r) => (k, f r)) arms) (f d)
remapArgPayload f (ArgWait r c)       = ArgWait (f r) (f c)
remapArgPayload f (ArgLambda cid r)   = ArgLambda cid (f r)
remapArgPayload f (ArgMemoDelay fl r) = ArgMemoDelay fl (f r)
remapArgPayload f (ArgArrayBuild k r) = ArgArrayBuild k (f r)
remapArgPayload f (ArgRange ax r)     = ArgRange ax (f r)
remapArgPayload f (ArgReduce op r)    = ArgReduce op (f r)
remapArgPayload f (ArgArrayUpdate r)  = ArgArrayUpdate (f r)
remapArgPayload _ other               = other

public export
isRgnDescendantOfM : Nat -> NatMap RegionNode -> RegionId -> RegionId -> Bool
isRgnDescendantOfM Z _ cur anc = cur == anc
isRgnDescendantOfM (S fuel) rm cur anc =
  if cur == anc then True
  else case nmLookup cur rm of
         Just rn => case rn.parent of
                      Just p  => isRgnDescendantOfM fuel rm p anc
                      Nothing => False
         Nothing => False

public export
isRgnDescendantOf : FnGraph -> RegionId -> RegionId -> Bool
isRgnDescendantOf fg cur anc = isRgnDescendantOfM (S (length fg.regions)) (buildRgnMap fg) cur anc

public export
collectSubtreeRegionsM : Nat -> NatMap (List RegionId) -> RegionId -> List RegionId
collectSubtreeRegionsM limit childMap start = go limit [start] nsEmpty []
  where
    pushKids : List RegionId -> List RegionId -> List RegionId
    pushKids [] stk = stk
    pushKids (c :: cs) stk = c :: pushKids cs stk

    go : Nat -> List RegionId -> NatSet -> List RegionId -> List RegionId
    go _ [] _ acc = reverse acc
    go Z _ _ acc = reverse acc
    go (S fuel) (r :: stk) vis acc =
      if nsMember r vis then go fuel stk vis acc
      else
        let kids = fromMaybe [] (nmLookup r childMap)
        in go fuel (pushKids kids stk) (nsInsert r vis) (r :: acc)

public export
collectSubtreeRegions : Bool -> FnGraph -> RegionId -> List RegionId
collectSubtreeRegions stopAtNested fg start =
  collectSubtreeRegionsM (S (length fg.regions)) (buildChildRgnMap stopAtNested fg.regions) start

public export
collectReachableRegionsM : Nat -> NatMap UOpNode -> NatMap RegionNode -> RegionId -> List RegionId
collectReachableRegionsM limit nm rm rootR = go limit [rootR] nsEmpty []
  where
    pushList : List RegionId -> List RegionId -> List RegionId
    pushList [] stk = stk
    pushList (x :: xs) stk = x :: pushList xs stk

    pushArgKids : ArgPayload -> List RegionId -> List RegionId
    pushArgKids (ArgRegion r)       stk = r :: stk
    pushArgKids (ArgSwitch arms d)  stk = pushList (map Builtin.snd arms) (d :: stk)
    pushArgKids (ArgWait r c)       stk = r :: c :: stk
    pushArgKids (ArgLambda _ r)     stk = r :: stk
    pushArgKids (ArgMemoDelay _ r)  stk = r :: stk
    pushArgKids (ArgArrayBuild _ r) stk = r :: stk
    pushArgKids (ArgRange _ r)      stk = r :: stk
    pushArgKids (ArgReduce _ r)     stk = r :: stk
    pushArgKids (ArgArrayUpdate r)  stk = r :: stk
    pushArgKids _                   stk = stk

    pushStmtsKids : List UOpId -> List RegionId -> List RegionId
    pushStmtsKids [] stk = stk
    pushStmtsKids (s :: ss) stk =
      let stk1 = case nmLookup s nm of
                   Just nd => pushArgKids nd.arg stk
                   Nothing => stk
      in pushStmtsKids ss stk1

    go : Nat -> List RegionId -> NatSet -> List RegionId -> List RegionId
    go _ [] _ acc = reverse acc
    go Z _ _ acc = reverse acc
    go (S fuel) (r :: stk) vis acc =
      if nsMember r vis then go fuel stk vis acc
      else case nmLookup r rm of
             Nothing => go fuel stk (nsInsert r vis) acc
             Just rn =>
               let stk1 = case nmLookup rn.term nm of
                            Just nd => pushArgKids nd.arg stk
                            Nothing => stk
                   stk2 = pushStmtsKids rn.stmts stk1
               in go fuel stk2 (nsInsert r vis) (r :: acc)

public export
collectReachableRegions : FnGraph -> List RegionId
collectReachableRegions fg =
  collectReachableRegionsM (S (length fg.regions)) (buildNodeMap fg) (buildRgnMap fg) fg.root

public export
switchArmFor : UOpNode -> Integer -> RegionId
switchArmFor sw key =
  case sw.arg of
    ArgSwitch arms defR => findArm arms defR
    _                   => 0
  where
    findArm : List (Integer, RegionId) -> RegionId -> RegionId
    findArm [] d = d
    findArm ((k, r) :: rest) d = if k == key then r else findArm rest d

public export
findKnownConM : Nat -> NatMap UOpNode -> NatMap RegionNode -> RegionId -> UOpId ->
                Maybe (Nat, Nat, List UOpId)
findKnownConM rLim nm rm curR val =
  case nmLookup val nm of
    Nothing => Nothing
    Just nd =>
      if not (isRgnDescendantOfM rLim rm curR nd.home) then Nothing
      else case matchConOrAtom nd of
             Nothing => Nothing
             Just (sid, cid) =>
               if nd.op == OpCon then Just (sid, cid, nd.src) else Just (sid, cid, [])

public export
findKnownCon : FnGraph -> RegionId -> UOpId -> Maybe (Nat, Nat, List UOpId)
findKnownCon fg curR val =
  findKnownConM (S (length fg.regions)) (buildNodeMap fg) (buildRgnMap fg) curR val

public export
normalizeDenseIds : FnGraph -> FnGraph
normalizeDenseIds fg =
  if isDense 0 fg.nodes && isDenseR 0 fg.regions && fg.root < length fg.regions
    then fg
    else
      let nMap = buildMapN 0 fg.nodes nmEmpty
          rMap = buildMapR 0 fg.regions nmEmpty
          mapN = \u => fromMaybe u (nmLookup u nMap)
          mapR = \r => fromMaybe r (nmLookup r rMap)
          nds' = map (\n => MkUOpNode (mapN n.nodeId) n.op n.flags n.ty (mapR n.home)
                              (map mapN n.src) (remapArgPayload mapR n.arg)) fg.nodes
          rgs' = map (\r => MkRegionNode (mapR r.rgnId) (map mapR r.parent) r.kind
                              (map mapN r.params) (map mapN r.stmts) (mapN r.term)) fg.regions
      in MkFnGraph fg.fnName fg.params fg.retTy (mapR fg.root) nds' rgs'
  where
    isDense : Nat -> List UOpNode -> Bool
    isDense _ [] = True
    isDense i (n :: ns) = n.nodeId == i && isDense (S i) ns

    isDenseR : Nat -> List RegionNode -> Bool
    isDenseR _ [] = True
    isDenseR i (r :: rs) = r.rgnId == i && isDenseR (S i) rs

    buildMapN : Nat -> List UOpNode -> NatMap Nat -> NatMap Nat
    buildMapN _ [] acc = acc
    buildMapN i (n :: ns) acc = buildMapN (S i) ns (nmInsert n.nodeId i acc)

    buildMapR : Nat -> List RegionNode -> NatMap Nat -> NatMap Nat
    buildMapR _ [] acc = acc
    buildMapR i (r :: rs) acc = buildMapR (S i) rs (nmInsert r.rgnId i acc)

-- Function inline classification (`classifyFn`)

public export
record FnInlineInfo where
  constructor MkFnInlineInfo
  hasSingleUseBlock : Bool
  isLeafTiny1Rgn    : Bool
  isLeafTinySwitch  : Bool
  isSingleUse1Rgn   : Bool
  isSingleUseSwitch : Bool
  isTinyLam1Rgn     : Bool
  isTinyDelay       : Bool
  isConDispatch     : Bool
  hasMemoForce      : Bool
  hasExitVal        : Bool
  switchParamIdx    : Maybe Nat

public export
emptyInlineInfo : FnInlineInfo
emptyInlineInfo = MkFnInlineInfo False False False False False False False False False False Nothing

uniqueParamAlwaysLiveAtExit : NatMap UOpNode -> List RegionNode -> UOpId -> Nat -> Bool
uniqueParamAlwaysLiveAtExit nm rgns pId pSumId = checkRgns rgns False
  where
    checkRgns : List RegionNode -> Bool -> Bool
    checkRgns [] anyRet = anyRet
    checkRgns (rn :: rest) anyRet =
      case nmLookup rn.term nm of
        Nothing => checkRgns rest anyRet
        Just tn =>
          case tn.op of
            OpCrash       => checkRgns rest anyRet
            OpUnreachable => checkRgns rest anyRet
            OpSwitch      => checkRgns rest anyRet
            OpJump        => checkRgns rest anyRet
            OpReturn      =>
              case tn.src of
                [rv] =>
                  if rv == pId then checkRgns rest True
                  else case nmLookup rv nm of
                         Just rnd =>
                           case (rnd.op, rnd.arg) of
                             (OpCon, ArgCon s _ _) =>
                               if s /= pSumId && elem pId rnd.src
                                 then checkRgns rest True
                                 else False
                             _ => False
                         Nothing => False
                _ => False
            _ => False

record NodeScanAcc where
  constructor MkNodeScanAcc
  hasSuBlock0 : Bool
  hasMF       : Bool
  hasExit     : Bool
  hasJoin     : Bool
  anyBlock    : Bool
  leafOk      : Bool
  nonCafDels  : Nat
  delayOther  : Bool
  nNodes      : Nat
  nodeMap     : NatMap UOpNode

scanFnNodes : List UOpNode -> NodeScanAcc -> NodeScanAcc
scanFnNodes [] acc = acc
scanFnNodes (nd :: rest) acc =
  let op      = nd.op
      suB     = acc.hasSuBlock0 || op == OpDup || op == OpDrop || op == OpReset
                || op == OpReuse || isNoClauseCrash nd
      mf      = acc.hasMF || op == OpMemoForce
      ex      = acc.hasExit || op == OpReturn || op == OpTailCall
      jn      = acc.hasJoin || op == OpJoin || op == OpJump
      blk     = isBlockOp op
      anyB    = acc.anyBlock || blk
      nonLeaf = blk || op == OpCall || op == OpTailCall ||
                (op == OpCrash &&
                  case nd.arg of
                    ArgCrash CrashPremiseFalse _ => False
                    _ => True)
      lOk     = acc.leafOk && not nonLeaf
      isNCD   = case (op, nd.arg) of
                  (OpMemoDelay, ArgMemoDelay False _) => True
                  _ => False
      ncdCnt  = if isNCD then S acc.nonCafDels else acc.nonCafDels
      dOth    = acc.delayOther || (not isNCD && nonLeaf)
      nm'     = nmInsert nd.nodeId nd acc.nodeMap
  in scanFnNodes rest (MkNodeScanAcc suB mf ex jn anyB lOk ncdCnt dOth (S acc.nNodes) nm')

public export
classifyFn : FnGraph -> FnInlineInfo
classifyFn fg =
  case lookupRegion fg.root fg.regions of
    Nothing => emptyInlineInfo
    Just root =>
      let sc          = scanFnNodes fg.nodes (MkNodeScanAcc False False False False False True 0 False 0 nmEmpty)
          nm          = sc.nodeMap
          helper      = isHelperName fg.fnName
          nRgns       = length fg.regions
          nNodes      = sc.nNodes
          (rebuildsU, hasSuBlock) =
            checkUniqueParams nm 0 fg.params root.params sc.leafOk helper nRgns nNodes False sc.hasSuBlock0
          rt          = nmLookup root.term nm
          ret1        = case rt of
                          Just tn => tn.op == OpReturn && length tn.src == 1
                          Nothing => False
          tail1       = case rt of
                          Just tn => tn.op == OpTailCall && isCallNode tn
                          Nothing => False
          rv0         = case rt of
                          Just tn => case tn.src of
                                       [v] => if ret1 then nmLookup v nm else Nothing
                                       _   => Nothing
                          Nothing => Nothing
          ok1Rgn      = not hasSuBlock && not sc.anyBlock && nRgns == 1
          stmtLimit   : Nat
          stmtLimit   = case rv0 of
                          Just r => if r.op == OpCon then 48 else 24
                          Nothing => 24
          leafTiny1   = sc.leafOk && not rebuildsU && nRgns == 1
                        && length root.stmts <= stmtLimit && nNodes <= 80 && ret1
          singleUse1  = ok1Rgn && (ret1 || tail1) && (sc.leafOk || helper)
          tinyLam1    = ok1Rgn && ret1 && isLamHelperName fg.fnName && length root.stmts <= 4
          tinyDel     = not hasSuBlock && not sc.delayOther && sc.nonCafDels == 1
                        && nRgns == 2 && nNodes <= 12
                        && (case rv0 of Just r => r.op == OpMemoDelay; Nothing => False)
          noNonRootPs = not sc.hasJoin && all (\rn => rn.rgnId == fg.root || null rn.params) fg.regions
          leafTinySw  = sc.leafOk && not rebuildsU && noNonRootPs && nRgns >= 2 && nRgns <= 8 && nNodes <= 40
          singleUseSw = not hasSuBlock && not sc.anyBlock && noNonRootPs && sc.hasExit
                        && nRgns >= 2 && nRgns <= 16 && nNodes <= 80 && (sc.leafOk || helper)
          swParamIdx  = findSwitchParam nm root rt
          conDisp     = swParamIdx == Just 0 && not hasSuBlock && nRgns >= 2 && nRgns <= 32
                        && checkConDispatch nm fg.regions False
      in MkFnInlineInfo hasSuBlock leafTiny1 leafTinySw singleUse1 singleUseSw
                        tinyLam1 tinyDel conDisp sc.hasMF sc.hasExit swParamIdx
  where
    checkUniqueParams : NatMap UOpNode -> Nat -> List (Ty, OwnershipMode) -> List UOpId ->
                        Bool -> Bool -> Nat -> Nat -> Bool -> Bool -> (Bool, Bool)
    checkUniqueParams _ _ [] _ _ _ _ _ reb su = (reb, su)
    checkUniqueParams nm pi ((ty, mode) :: ps) rps leafOk helper nRgns nNodes reb su =
      case (mode, ty) of
        (Unique, TSum sid) =>
          let liveLeaf = leafOk && case nthList pi rps of
                                     Just pid => uniqueParamAlwaysLiveAtExit nm fg.regions pid sid
                                     Nothing  => False
          in if liveLeaf
               then checkUniqueParams nm (S pi) ps rps leafOk helper nRgns nNodes reb su
               else let su' = if helper && nRgns <= 12 && nNodes <= 120 then su else True
                    in checkUniqueParams nm (S pi) ps rps leafOk helper nRgns nNodes True su'
        _ => checkUniqueParams nm (S pi) ps rps leafOk helper nRgns nNodes reb su

    findIdxOf : UOpId -> Nat -> List UOpId -> Maybe Nat
    findIdxOf _ _ [] = Nothing
    findIdxOf u i (x :: xs) = if x == u then Just i else findIdxOf u (S i) xs

    findSwitchParam : NatMap UOpNode -> RegionNode -> Maybe UOpNode -> Maybe Nat
    findSwitchParam nm root (Just tn) =
      case (tn.op, tn.arg, tn.src) of
        (OpSwitch, ArgSwitch _ _, [sc]) =>
          let pureSt = all (\s => maybe False (\n => opRole n.op == RolePure) (nmLookup s nm)) root.stmts
          in if not pureSt then Nothing
             else case nmLookup sc nm of
                    Just sn => case (sn.op, sn.src) of
                                 (OpTag, [p]) => findIdxOf p 0 root.params
                                 _            => Nothing
                    Nothing => Nothing
        _ => Nothing
    findSwitchParam _ _ Nothing = Nothing

    checkConDispatch : NatMap UOpNode -> List RegionNode -> Bool -> Bool
    checkConDispatch _ [] anyCon = anyCon
    checkConDispatch nm (rn :: rest) anyCon =
      if rn.rgnId == fg.root then checkConDispatch nm rest anyCon
      else if not (null rn.params) then False
      else case nmLookup rn.term nm of
             Nothing => False
             Just tn =>
               if tn.op == OpUnreachable || tn.op == OpCrash
                 then checkConDispatch nm rest anyCon
                 else case (tn.op, tn.src) of
                        (OpReturn, [retV]) =>
                          case nmLookup retV nm of
                            Nothing => False
                            Just rv =>
                              if rv.home /= rn.rgnId || isNothing (matchConOrAtom rv) then False
                              else
                                let stOk = all (\s => s == retV || maybe False (\n => n.op == OpField || n.op == OpConst) (nmLookup s nm)) rn.stmts
                                    srcOk = all (\s => maybe False (\n => n.home == fg.root || n.home == rn.rgnId) (nmLookup s nm)) rv.src
                                in if stOk && srcOk then checkConDispatch nm rest True else False
                        _ => False

-- Local constructor/field/tag folding (batched O(N log N) per round, incl. OpCon eta-reduction)

public export
foldLocalConFieldsWithMap : NatMap (List (List Ty)) -> FnGraph -> (FnGraph, Bool)
foldLocalConFieldsWithMap sumMap fg =
  if any (\nd => nd.op == OpReset || nd.op == OpReuse || nd.op == OpHole) fg.nodes
    then (fg, False)
    else if not (any (\nd => nd.op == OpField || nd.op == OpTag || nd.op == OpCon) fg.nodes)
      then (fg, False)
      else go (S (length fg.nodes)) fg False
  where
    checkEtaFields : NatMap UOpNode -> Nat -> Nat -> Nat -> List UOpId -> Maybe UOpId -> Maybe UOpId
    checkEtaFields _ _ _ _ [] mBase = mBase
    checkEtaFields nm sid cid fi (fv :: rest) mBase =
      case nmLookup fv nm of
        Just fnd =>
          case (fnd.op, fnd.arg, fnd.src) of
            (OpField, ArgField s c f, [cand]) =>
              if s == sid && c == cid && f == fi then
                case mBase of
                  Nothing => checkEtaFields nm sid cid (S fi) rest (Just cand)
                  Just b  => if b == cand then checkEtaFields nm sid cid (S fi) rest (Just b) else Nothing
              else Nothing
            _ => Nothing
        Nothing => Nothing

    scanPass : Nat -> NatMap UOpNode -> NatMap RegionNode -> List UOpNode ->
               NatMap UOpId -> NatSet -> NatMap UOpNode -> NatSet -> Bool ->
               (NatMap UOpId, NatSet, NatMap UOpNode, NatSet, Bool)
    scanPass _ _ _ [] subst killed tConsts erased prog = (subst, killed, tConsts, erased, prog)
    scanPass rLim nm rm (nd :: rest) subst killed tConsts erased prog =
      -- Case 1: OpCon eta-reduction: Con(Field 0 x, Field 1 x, ...) -> x
      let tryEta : Maybe UOpId
          tryEta =
            case (nd.op, nd.arg) of
              (OpCon, ArgCon sid cid 0) =>
                if nd.flags /= 0 || null nd.src then Nothing
                else case nmLookup sid sumMap >>= nthList cid of
                       Nothing => Nothing
                       Just ctorTys =>
                         if length ctorTys /= length nd.src then Nothing
                         else case checkEtaFields nm sid cid 0 nd.src Nothing of
                                Nothing => Nothing
                                Just base =>
                                  case nmLookup base nm of
                                    Nothing => Nothing
                                    Just bnd =>
                                      let bHasMask = case (bnd.op, bnd.arg) of
                                                       (OpCon, ArgCon _ _ m) => m /= 0
                                                       _ => False
                                      in if bnd.ty == nd.ty && isRgnDescendantOfM rLim rm nd.home bnd.home && not bHasMask
                                           then Just base
                                           else Nothing
              _ => Nothing
      in case tryEta of
           Just base =>
             scanPass rLim nm rm rest (nmInsert nd.nodeId base subst)
               (nsInsert nd.nodeId killed) tConsts (nsInsert nd.nodeId erased) True
           Nothing =>
             -- Case 2: Field(Con) -> field arg, Tag(Con/Atom) -> Const u32 cid
             case (nd.op, nd.src) of
               (OpField, [src0]) =>
                 case (nd.arg, findKnownConM rLim nm rm nd.home src0) of
                   (ArgField asid acid afi, Just (sid, cid, flds)) =>
                     if sid == asid && cid == acid then
                       case nthList afi flds of
                         Just rep =>
                           scanPass rLim nm rm rest (nmInsert nd.nodeId rep subst)
                             (nsInsert nd.nodeId killed) tConsts (nsInsert nd.nodeId erased) True
                         Nothing => scanPass rLim nm rm rest subst killed tConsts erased prog
                     else scanPass rLim nm rm rest subst killed tConsts erased prog
                   _ => scanPass rLim nm rm rest subst killed tConsts erased prog
               (OpTag, [src0]) =>
                 case findKnownConM rLim nm rm nd.home src0 of
                   Just (_, cid, _) =>
                     let cNd = MkUOpNode nd.nodeId OpConst 0 (TInt W32 Unsigned) nd.home []
                                 (ArgConst (CBits W32 Unsigned (cast cid)))
                     in scanPass rLim nm rm rest subst killed
                          (nmInsert nd.nodeId cNd tConsts) (nsInsert nd.nodeId erased) True
                   Nothing => scanPass rLim nm rm rest subst killed tConsts erased prog
               _ => scanPass rLim nm rm rest subst killed tConsts erased prog

    applyBatch : Nat -> NatMap UOpId -> NatSet -> NatMap UOpNode -> NatSet -> FnGraph -> FnGraph
    applyBatch nLim subst killed tConsts erased g =
      let hasSub = not (nmIsEmpty subst)
          nds' = map (\nd =>
                   if nsMember nd.nodeId killed then
                     MkUOpNode nd.nodeId OpConst 0 TUnit nd.home [] (ArgConst CUnit)
                   else case nmLookup nd.nodeId tConsts of
                          Just cNd => cNd
                          Nothing  =>
                            if hasSub then { src := map (resolveSubstM nLim subst) nd.src } nd
                            else nd) g.nodes
          rgs' = if nsIsEmpty erased then g.regions
                 else map (\rn => { stmts := filter (\s => not (nsMember s erased)) rn.stmts } rn) g.regions
      in { nodes := nds', regions := rgs' } g

    go : Nat -> FnGraph -> Bool -> (FnGraph, Bool)
    go Z g anyP = (g, anyP)
    go (S fuel) g anyP =
      let nm   = buildNodeMap g
          rm   = buildRgnMap g
          rLim = S (length g.regions)
          (subst, killed, tConsts, erased, prog) =
            scanPass rLim nm rm g.nodes nmEmpty nsEmpty nmEmpty nsEmpty False
      in if not prog then (g, anyP)
         else
           let g1 = applyBatch (S (length g.nodes)) subst killed tConsts erased g
           in go fuel g1 True

public export
foldLocalConFields : UIRModule -> FnGraph -> FnGraph
foldLocalConFields mod fg =
  Builtin.fst (foldLocalConFieldsWithMap (buildSumCtorsMap mod.sums) fg)

-- Constant switch folding

public export
foldConstSwitches : FnGraph -> (FnGraph, Bool)
foldConstSwitches fg =
  if not (any (\nd => nd.op == OpSwitch) fg.nodes) then (fg, False)
  else go (S (length fg.regions)) fg False
  where
    constKey : UOpNode -> Maybe Integer
    constKey sc =
      case (sc.op, sc.arg) of
        (OpConst, ArgConst (CBits w s raw)) =>
          Just (if s == Signed then toSigned w raw else raw)
        (OpConst, ArgConst (CBool b)) =>
          Just (if b then 1 else 0)
        _ => Nothing

    findConstSwitch : NatMap UOpNode -> NatMap RegionNode -> List RegionNode ->
                      Maybe (RegionNode, RegionNode)
    findConstSwitch _ _ [] = Nothing
    findConstSwitch nm rm (rn :: rest) =
      case nmLookup rn.term nm of
        Just sw =>
          case (sw.op, sw.arg, sw.src) of
            (OpSwitch, ArgSwitch _ _, [scId]) =>
              case nmLookup scId nm >>= constKey of
                Nothing => findConstSwitch nm rm rest
                Just kv =>
                  let chosen = switchArmFor sw kv
                  in if chosen == rn.rgnId then findConstSwitch nm rm rest
                     else case nmLookup chosen rm of
                            Just cr =>
                              if not (null cr.params) then findConstSwitch nm rm rest
                              else Just (rn, cr)
                            Nothing => findConstSwitch nm rm rest
            _ => findConstSwitch nm rm rest
        Nothing => findConstSwitch nm rm rest

    go : Nat -> FnGraph -> Bool -> (FnGraph, Bool)
    go Z g anyC = (g, anyC)
    go (S fuel) g anyC =
      let nm = buildNodeMap g
          rm = buildRgnMap g
      in case findConstSwitch nm rm g.regions of
           Nothing => (g, anyC)
           Just (rn, cr) =>
             let chosen = cr.rgnId
                 nds' = map (\nd =>
                          if nd.nodeId == rn.term then
                            MkUOpNode nd.nodeId OpConst 0 TUnit rn.rgnId [] (ArgConst CUnit)
                          else if nd.home == chosen then
                            { home := rn.rgnId } nd
                          else nd) g.nodes
                 rn' = { stmts := rn.stmts ++ cr.stmts, term := cr.term } rn
                 cr' = MkRegionNode chosen Nothing RgnSwitchArm [] [] 0
                 rgs' = map (\r =>
                          if r.rgnId == rn.rgnId then rn'
                          else if r.rgnId == chosen then cr'
                          else if r.parent == Just chosen then { parent := Just rn.rgnId } r
                          else r) g.regions
             in go fuel ({ nodes := nds', regions := rgs' } g) True

-- Pure-arm boolean switch if-conversion (`Switch -> OpWhere`)

isManagedIfConvTy : Ty -> Bool
isManagedIfConvTy (TSum _)      = True
isManagedIfConvTy TStr          = True
isManagedIfConvTy TBig          = True
isManagedIfConvTy (TClosure _)  = True
isManagedIfConvTy (TMemo _)     = True
isManagedIfConvTy THandle       = True
isManagedIfConvTy (TArray _ _)  = True
isManagedIfConvTy (TLArray _ _) = True
isManagedIfConvTy (TIOArray _)  = True
isManagedIfConvTy TBuffer       = True
isManagedIfConvTy TBuilder      = True
isManagedIfConvTy (TProd es)    = anyM es
  where
    anyM : List Ty -> Bool
    anyM [] = False
    anyM (x :: xs) = isManagedIfConvTy x || anyM xs
isManagedIfConvTy _             = False

isSpeculatablePure : UOpNode -> Bool
isSpeculatablePure nd =
  case (nd.op, nd.arg) of
    (OpConst, _) => True
    (OpWhere, _) => True
    (OpCast, ArgCast cop) => cop /= CastNumWiden && cop /= CastNumNarrow
    (OpAlu, ArgAlu aop) =>
      case aop of
        AluUDiv      => False
        AluURem      => False
        AluEuclidDiv => False
        AluEuclidMod => False
        AluFDiv      => False
        AluRecip     => False
        AluFPow      => False
        AluSqrt      => False
        AluSin       => False
        AluCos       => False
        AluTan       => False
        AluASin      => False
        AluACos      => False
        AluATan      => False
        AluExp       => False
        AluLog       => False
        _            => True
    _ => False

||| If-convert pure-arm boolean `OpSwitch` terminators (<= 6 speculatable pure
||| ops per arm, non-managed results) into branchless `OpWhere`.
public export
ifConvertPureSwitches : FnGraph -> (FnGraph, Bool)
ifConvertPureSwitches fg0 =
  if any (\nd => nd.op == OpDup || nd.op == OpDrop || nd.op == OpReset
                 || nd.op == OpReuse || nd.op == OpHole) fg0.nodes
    then (fg0, False)
    else if not (any (\nd => nd.op == OpSwitch) fg0.nodes)
      then (fg0, False)
      else go (S (length fg0.regions)) fg0 False
  where
    buildHasChildSet : List RegionNode -> NatSet -> NatSet
    buildHasChildSet [] acc = acc
    buildHasChildSet (rn :: rest) acc =
      case rn.parent of
        Just p  => buildHasChildSet rest (nsInsert p acc)
        Nothing => buildHasChildSet rest acc

    otherArmDead : NatMap UOpNode -> NatMap RegionNode -> RegionId -> RegionId -> RegionId -> Bool
    otherArmDead nm rm armT armF ar =
      if ar == armT || ar == armF then True
      else case nmLookup ar rm >>= (\r => nmLookup r.term nm) of
             Just ot =>
               ot.op == OpUnreachable ||
               case (ot.op, ot.arg) of
                 (OpCrash, ArgCrash CrashPremiseFalse _) => True
                 _ => False
             Nothing => False

    argsOk : NatMap UOpNode -> List UOpId -> List UOpId -> Bool
    argsOk _ [] [] = True
    argsOk nm (a :: as) (b :: bs) =
      case (nmLookup a nm, nmLookup b nm) of
        (Just na, Just nb) =>
          na.ty == nb.ty && (a == b || not (isManagedIfConvTy na.ty)) && argsOk nm as bs
        _ => False
    argsOk _ _ _ = False

    mergeArgs : NatMap UOpNode -> RegionId -> UOpId -> List UOpId -> List UOpId ->
                Nat -> List UOpNode -> (List UOpId, Nat, List UOpNode)
    mergeArgs _ _ _ [] _ nextId addedRev = ([], nextId, addedRev)
    mergeArgs _ _ _ _ [] nextId addedRev = ([], nextId, addedRev)
    mergeArgs nm r cond (a :: as) (b :: bs) nextId addedRev =
      if a == b then
        let (rest, nid', add') = mergeArgs nm r cond as bs nextId addedRev
        in (a :: rest, nid', add')
      else
        let ty = maybe TUnit (.ty) (nmLookup a nm)
            wNd = MkUOpNode nextId OpWhere 0 ty r [cond, a, b] ArgNone
            (rest, nid', add') = mergeArgs nm r cond as bs (S nextId) (wNd :: addedRev)
        in (nextId :: rest, nid', add')

    findConvertible : NatMap UOpNode -> NatMap RegionNode -> NatSet -> NatMap (List UOpNode) ->
                      List RegionNode ->
                      Maybe (RegionNode, UOpId, RegionNode, RegionNode, UOpNode, UOpNode, Bool)
    findConvertible _ _ _ _ [] = Nothing
    findConvertible nm rm hasChild byRgn (rn :: rest) =
      case nmLookup rn.term nm of
        Nothing => findConvertible nm rm hasChild byRgn rest
        Just sw =>
          case (sw.op, sw.arg, sw.src) of
            (OpSwitch, ArgSwitch arms defR, [cond]) =>
              case nmLookup cond nm of
                Just cnd =>
                  if cnd.ty /= TBool then findConvertible nm rm hasChild byRgn rest
                  else
                    let armT = switchArmFor sw 1
                        armF = switchArmFor sw 0
                    in if armT == armF || armT == rn.rgnId || armF == rn.rgnId
                          || nsMember armT hasChild || nsMember armF hasChild
                         then findConvertible nm rm hasChild byRgn rest
                         else case (nmLookup armT rm, nmLookup armF rm) of
                                (Just rT, Just rF) =>
                                  if not (null rT.params) || not (null rF.params)
                                     || not (null rT.stmts) || not (null rF.stmts)
                                    then findConvertible nm rm hasChild byRgn rest
                                    else case (nmLookup rT.term nm, nmLookup rF.term nm) of
                                           (Just tnT, Just tnF) =>
                                             let bothRet = tnT.op == OpReturn && tnF.op == OpReturn
                                                           && length tnT.src == 1 && length tnF.src == 1
                                                 bothJmp = case (tnT.op, tnT.arg, tnF.op, tnF.arg) of
                                                             (OpJump, ArgJump j1, OpJump, ArgJump j2) =>
                                                               j1 == j2 && length tnT.src == length tnF.src
                                                             _ => False
                                                 defOk = all (otherArmDead nm rm armT armF) (defR :: map Builtin.snd arms)
                                                 armNodesT = filter (\nd => nd.nodeId /= rT.term) (fromMaybe [] (nmLookup armT byRgn))
                                                 armNodesF = filter (\nd => nd.nodeId /= rF.term) (fromMaybe [] (nmLookup armF byRgn))
                                                 pureOk = length armNodesT <= 6 && length armNodesF <= 6
                                                          && all isSpeculatablePure armNodesT
                                                          && all isSpeculatablePure armNodesF
                                             in if (bothRet || bothJmp) && defOk && argsOk nm tnT.src tnF.src && pureOk
                                                  then Just (rn, cond, rT, rF, tnT, tnF, bothRet)
                                                  else findConvertible nm rm hasChild byRgn rest
                                           _ => findConvertible nm rm hasChild byRgn rest
                                _ => findConvertible nm rm hasChild byRgn rest
                Nothing => findConvertible nm rm hasChild byRgn rest
            _ => findConvertible nm rm hasChild byRgn rest

    go : Nat -> FnGraph -> Bool -> (FnGraph, Bool)
    go Z g anyC = (g, anyC)
    go (S fuel) g anyC =
      let nm       = buildNodeMap g
          rm       = buildRgnMap g
          hasChild = buildHasChildSet g.regions nsEmpty
          byRgn    = buildNodesByRgnMap g.nodes
      in case findConvertible nm rm hasChild byRgn g.regions of
           Nothing => (g, anyC)
           Just (rn, cond, rT, rF, tnT, tnF, bothRet) =>
             let armT = rT.rgnId
                 armF = rF.rgnId
                 (merged, _, addedRev) = mergeArgs nm rn.rgnId cond tnT.src tnF.src (length g.nodes) []
                 newTerm =
                   if bothRet then MkUOpNode rn.term OpReturn 0 TUnit rn.rgnId merged ArgNone
                   else MkUOpNode rn.term OpJump 0 TUnit rn.rgnId merged tnT.arg
                 nds' = map (\nd =>
                          if nd.nodeId == rn.term then newTerm
                          else if nd.nodeId == rT.term then MkUOpNode rT.term OpConst 0 TUnit armT [] (ArgConst CUnit)
                          else if nd.nodeId == rF.term then MkUOpNode rF.term OpConst 0 TUnit armF [] (ArgConst CUnit)
                          else if nd.home == armT || nd.home == armF then { home := rn.rgnId } nd
                          else nd) g.nodes ++ reverse addedRev
                 dT = MkRegionNode armT Nothing RgnSwitchArm [] [] 0
                 dF = MkRegionNode armF Nothing RgnSwitchArm [] [] 0
                 rgs' = map (\r =>
                          if r.rgnId == armT then dT
                          else if r.rgnId == armF then dF
                          else r) g.regions
             in go fuel ({ nodes := nds', regions := rgs' } g) True

-- Boolean switch collapse (handles CBits, TBool, Where, and Tag(Con/Atom/Where))

record BoolBuild where
  constructor MkBoolBuild
  nextId   : UOpId
  nodeMap  : NatMap UOpNode
  addedRev : List UOpNode
  updates  : NatMap UOpNode

public export
collapseBoolSwitches : FnGraph -> (FnGraph, Bool)
collapseBoolSwitches fg =
  if not (any (\nd => nd.op == OpSwitch) fg.nodes) then (fg, False)
  else
    let nm = buildNodeMap fg
        rm = buildRgnMap fg
        b0 = MkBoolBuild (length fg.nodes) nm [] nmEmpty
        (b1, anyC) = walkRgns rm fg.regions b0 False
    in if not anyC then (fg, False)
       else
         let nds' = map (\nd => fromMaybe nd (nmLookup nd.nodeId b1.updates)) fg.nodes ++ reverse b1.addedRev
         in ({ nodes := nds' } fg, True)
  where
    addNodeB : Op -> Ty -> RegionId -> List UOpId -> ArgPayload -> BoolBuild -> (UOpId, BoolBuild)
    addNodeB op ty r src arg b =
      let nid = b.nextId
          nd  = MkUOpNode nid op 0 ty r src arg
      in (nid, { nextId := S nid, nodeMap := nmInsert nid nd b.nodeMap, addedRev := nd :: b.addedRev } b)

    pureBoolRet : NatMap RegionNode -> BoolBuild -> RegionId -> Maybe Bool
    pureBoolRet rm b ar =
      case nmLookup ar rm of
        Nothing => Nothing
        Just arn =>
          if not (null arn.params) || not (null arn.stmts) then Nothing
          else case nmLookup arn.term b.nodeMap of
                 Just at =>
                   case (at.op, at.src) of
                     (OpReturn, [rv]) =>
                       case nmLookup rv b.nodeMap of
                         Just rvNd => case (rvNd.op, rvNd.arg) of
                                        (OpConst, ArgConst (CBool bv)) => Just bv
                                        _ => Nothing
                         Nothing => Nothing
                     _ => Nothing
                 Nothing => Nothing

    constBool : BoolBuild -> UOpId -> Maybe Bool
    constBool b u =
      case nmLookup u b.nodeMap of
        Just nd => case (nd.op, nd.arg) of
                     (OpConst, ArgConst (CBool bv)) => Just bv
                     _ => Nothing
        Nothing => Nothing

    mkBool : RegionId -> Bool -> BoolBuild -> (UOpId, BoolBuild)
    mkBool r bv = addNodeB OpConst TBool r [] (ArgConst (CBool bv))

    combineWhere : RegionId -> UOpId -> UOpId -> UOpId -> BoolBuild -> (UOpId, BoolBuild)
    combineWhere r cond vt vf b =
      if vt == vf then (vt, b)
      else case (constBool b vt, constBool b vf) of
             (Just bt, Just bf) =>
               if bt == bf then mkBool r bt b
               else if bt then (cond, b)
               else addNodeB OpAlu TBool r [cond] (ArgAlu AluNot) b
             _ => addNodeB OpWhere TBool r [cond, vt, vf] ArgNone b

    evalTag : NatMap RegionNode -> Nat -> RegionId -> UOpNode -> UOpId -> BoolBuild ->
              Maybe (UOpId, BoolBuild)
    evalTag _ Z _ _ _ _ = Nothing
    evalTag rm (S d) r sw u b =
      case nmLookup u b.nodeMap of
        Nothing => Nothing
        Just un =>
          case matchConOrAtom un of
            Just (_, cid) =>
              case pureBoolRet rm b (switchArmFor sw (cast cid)) of
                Just bv => Just (mkBool r bv b)
                Nothing => Nothing
            Nothing =>
              case (un.op, un.src) of
                (OpWhere, [c, x, y]) =>
                  case nmLookup c b.nodeMap of
                    Just cnd =>
                      if cnd.ty /= TBool then Nothing
                      else do
                        (va, b1) <- evalTag rm d r sw x b
                        (vb, b2) <- evalTag rm d r sw y b1
                        Just (combineWhere r c va vb b2)
                    Nothing => Nothing
                _ => Nothing

    evalInt : NatMap RegionNode -> Nat -> RegionId -> UOpNode -> UOpId -> BoolBuild ->
              Maybe (UOpId, BoolBuild)
    evalInt _ Z _ _ _ _ = Nothing
    evalInt rm (S d) r sw u b =
      case nmLookup u b.nodeMap of
        Nothing => Nothing
        Just un =>
          case (un.op, un.arg) of
            (OpConst, ArgConst (CBits w s raw)) =>
              let k = if s == Signed then toSigned w raw else raw
              in case pureBoolRet rm b (switchArmFor sw k) of
                   Just bv => Just (mkBool r bv b)
                   Nothing => Nothing
            _ =>
              if un.ty == TBool then
                case (pureBoolRet rm b (switchArmFor sw 1), pureBoolRet rm b (switchArmFor sw 0)) of
                  (Just bT, Just bF) =>
                    let (vT, b1) = mkBool r bT b
                        (vF, b2) = mkBool r bF b1
                    in Just (combineWhere r u vT vF b2)
                  _ => Nothing
              else case (un.op, un.src) of
                (OpWhere, [c, x, y]) =>
                  case nmLookup c b.nodeMap of
                    Just cnd =>
                      if cnd.ty /= TBool then Nothing
                      else do
                        (va, b1) <- evalInt rm d r sw x b
                        (vb, b2) <- evalInt rm d r sw y b1
                        Just (combineWhere r c va vb b2)
                    Nothing => Nothing
                (OpTag, [x]) => evalTag rm (S d) r sw x b
                _ => Nothing

    walkRgns : NatMap RegionNode -> List RegionNode -> BoolBuild -> Bool -> (BoolBuild, Bool)
    walkRgns _ [] b anyC = (b, anyC)
    walkRgns rm (rn :: rest) b anyC =
      case nmLookup rn.term b.nodeMap of
        Nothing => walkRgns rm rest b anyC
        Just sw =>
          case (sw.op, sw.arg, sw.src) of
            (OpSwitch, ArgSwitch _ _, [sc]) =>
              case evalInt rm 5 rn.rgnId sw sc b of
                Nothing => walkRgns rm rest b anyC
                Just (resId, b1) =>
                  let retNd = MkUOpNode rn.term OpReturn 0 TUnit rn.rgnId [resId] ArgNone
                      b2 = { nodeMap := nmInsert rn.term retNd b1.nodeMap
                           , updates := nmInsert rn.term retNd b1.updates } b1
                  in walkRgns rm rest b2 True
            _ => walkRgns rm rest b anyC
