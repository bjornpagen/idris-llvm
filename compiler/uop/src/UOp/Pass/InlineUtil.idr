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

-- List & association helpers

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
startsWithStr pref s = isPrefixOf (unpack pref) (unpack s)

containsSubstr : String -> String -> Bool
containsSubstr needle hay = go (unpack needle) (unpack hay)
  where
    go : List Char -> List Char -> Bool
    go [] _ = True
    go _ [] = False
    go ns hs@(_ :: t) = isPrefixOf ns hs || go ns t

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
isRgnDescendantOf : FnGraph -> RegionId -> RegionId -> Bool
isRgnDescendantOf fg cur anc = go (S (length fg.regions)) cur
  where
    go : Nat -> RegionId -> Bool
    go Z r = r == anc
    go (S fuel) r =
      if r == anc then True
      else case lookupRegion r fg.regions of
             Just rn => case rn.parent of
                          Just p  => go fuel p
                          Nothing => False
             Nothing => False

isNestedScopeKind : RegionKind -> Bool
isNestedScopeKind RgnLambda     = True
isNestedScopeKind RgnMemo       = True
isNestedScopeKind RgnArrayBody  = True
isNestedScopeKind RgnRangeBody  = True
isNestedScopeKind RgnReduceBody = True
isNestedScopeKind RgnUpdateBody = True
isNestedScopeKind _             = False

public export
collectSubtreeRegions : Bool -> FnGraph -> RegionId -> List RegionId
collectSubtreeRegions stopAtNested fg start = go (S (length fg.regions)) [start] []
  where
    childrenOf : RegionId -> List RegionId
    childrenOf r =
      map (.rgnId) (filter (\rn =>
        rn.parent == Just r && not (stopAtNested && isNestedScopeKind rn.kind)) fg.regions)

    go : Nat -> List RegionId -> List RegionId -> List RegionId
    go _ [] acc = reverse acc
    go Z _ acc = reverse acc
    go (S fuel) (r :: stk) acc =
      if elem r acc then go fuel stk acc
      else go fuel (childrenOf r ++ stk) (r :: acc)

public export
collectReachableRegions : FnGraph -> List RegionId
collectReachableRegions fg = go (S (length fg.regions)) [fg.root] []
  where
    directChildren : RegionNode -> List RegionId
    directChildren rn =
      let stKids = concatMap (\s => maybe [] (\nd => argChildRegions nd.arg) (lookupNode s fg.nodes)) rn.stmts
          tmKids = maybe [] (\nd => argChildRegions nd.arg) (lookupNode rn.term fg.nodes)
      in stKids ++ tmKids

    go : Nat -> List RegionId -> List RegionId -> List RegionId
    go _ [] acc = reverse acc
    go Z _ acc = reverse acc
    go (S fuel) (r :: stk) acc =
      if elem r acc then go fuel stk acc
      else case lookupRegion r fg.regions of
             Nothing => go fuel stk acc
             Just rn => go fuel (stk ++ directChildren rn) (r :: acc)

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
findKnownCon : FnGraph -> RegionId -> UOpId -> Maybe (Nat, Nat, List UOpId)
findKnownCon fg curR val =
  case lookupNode val fg.nodes of
    Nothing => Nothing
    Just nd =>
      if not (isRgnDescendantOf fg curR nd.home) then Nothing
      else case matchConOrAtom nd of
             Nothing => Nothing
             Just (sid, cid) =>
               if nd.op == OpCon then Just (sid, cid, nd.src) else Just (sid, cid, [])

public export
normalizeDenseIds : FnGraph -> FnGraph
normalizeDenseIds fg =
  if isDense 0 fg.nodes && isDenseR 0 fg.regions && fg.root < length fg.regions
    then fg
    else
      let nMap = buildMap 0 (map (.nodeId) fg.nodes)
          rMap = buildMap 0 (map (.rgnId) fg.regions)
          mapN = \u => fromMaybe u (lookupAssoc u nMap)
          mapR = \r => fromMaybe r (lookupAssoc r rMap)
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

    buildMap : Nat -> List Nat -> List (Nat, Nat)
    buildMap _ [] = []
    buildMap i (k :: ks) = (k, i) :: buildMap (S i) ks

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

uniqueParamAlwaysLiveAtExit : FnGraph -> UOpId -> Nat -> Bool
uniqueParamAlwaysLiveAtExit fg pId pSumId = checkRgns fg.regions False
  where
    checkRgns : List RegionNode -> Bool -> Bool
    checkRgns [] anyRet = anyRet
    checkRgns (rn :: rest) anyRet =
      case lookupNode rn.term fg.nodes of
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
                  else case lookupNode rv fg.nodes of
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

public export
classifyFn : FnGraph -> FnInlineInfo
classifyFn fg =
  case lookupRegion fg.root fg.regions of
    Nothing => emptyInlineInfo
    Just root =>
      let hasSuBlock0 = any (\nd => nd.op == OpDup || nd.op == OpDrop || nd.op == OpReset
                                    || nd.op == OpReuse || isNoClauseCrash nd) fg.nodes
          hasMF       = any (\nd => nd.op == OpMemoForce) fg.nodes
          hasExit     = any (\nd => nd.op == OpReturn || nd.op == OpTailCall) fg.nodes
          hasJoin     = any (\nd => nd.op == OpJoin || nd.op == OpJump) fg.nodes
          anyBlock    = any (\nd => isBlockOp nd.op) fg.nodes
          isNonLeaf   = \nd : UOpNode =>
                          isBlockOp nd.op || nd.op == OpCall || nd.op == OpTailCall ||
                          (nd.op == OpCrash &&
                            case nd.arg of
                              ArgCrash CrashPremiseFalse _ => False
                              _ => True)
          leafOk      = not (any isNonLeaf fg.nodes)
          isNonCafDel = \nd : UOpNode =>
                          case (nd.op, nd.arg) of
                            (OpMemoDelay, ArgMemoDelay False _) => True
                            _ => False
          nonCafDels  = length (filter isNonCafDel fg.nodes)
          delayOther  = any (\nd => not (isNonCafDel nd) && isNonLeaf nd) fg.nodes
          helper      = isHelperName fg.fnName
          nRgns       = length fg.regions
          nNodes      = length fg.nodes
          (rebuildsU, hasSuBlock) = checkUniqueParams 0 fg.params root.params leafOk helper nRgns nNodes False hasSuBlock0
          rt          = lookupNode root.term fg.nodes
          ret1        = case rt of
                          Just tn => tn.op == OpReturn && length tn.src == 1
                          Nothing => False
          tail1       = case rt of
                          Just tn => tn.op == OpTailCall && isCallNode tn
                          Nothing => False
          rv0         = case rt of
                          Just tn => case tn.src of
                                       [v] => if ret1 then lookupNode v fg.nodes else Nothing
                                       _   => Nothing
                          Nothing => Nothing
          ok1Rgn      = not hasSuBlock && not anyBlock && nRgns == 1
          stmtLimit   : Nat
          stmtLimit   = case rv0 of
                          Just r => if r.op == OpCon then 48 else 24
                          Nothing => 24
          leafTiny1   = leafOk && not rebuildsU && nRgns == 1
                        && length root.stmts <= stmtLimit && nNodes <= 80 && ret1
          singleUse1  = ok1Rgn && (ret1 || tail1) && (leafOk || helper)
          tinyLam1    = ok1Rgn && ret1 && isLamHelperName fg.fnName && length root.stmts <= 4
          tinyDel     = not hasSuBlock && not delayOther && nonCafDels == 1
                        && nRgns == 2 && nNodes <= 12
                        && (case rv0 of Just r => r.op == OpMemoDelay; Nothing => False)
          noNonRootPs = not hasJoin && all (\rn => rn.rgnId == fg.root || null rn.params) fg.regions
          leafTinySw  = leafOk && not rebuildsU && noNonRootPs && nRgns >= 2 && nRgns <= 8 && nNodes <= 40
          singleUseSw = not hasSuBlock && not anyBlock && noNonRootPs && hasExit
                        && nRgns >= 2 && nRgns <= 16 && nNodes <= 80 && (leafOk || helper)
          swParamIdx  = findSwitchParam root rt
          conDisp     = swParamIdx == Just 0 && not hasSuBlock && nRgns >= 2 && nRgns <= 32
                        && checkConDispatch fg.regions False
      in MkFnInlineInfo hasSuBlock leafTiny1 leafTinySw singleUse1 singleUseSw
                        tinyLam1 tinyDel conDisp hasMF hasExit swParamIdx
  where
    checkUniqueParams : Nat -> List (Ty, OwnershipMode) -> List UOpId -> Bool -> Bool -> Nat -> Nat ->
                        Bool -> Bool -> (Bool, Bool)
    checkUniqueParams _ [] _ _ _ _ _ reb su = (reb, su)
    checkUniqueParams pi ((ty, mode) :: ps) rps leafOk helper nRgns nNodes reb su =
      case (mode, ty) of
        (Unique, TSum sid) =>
          let liveLeaf = leafOk && case nthList pi rps of
                                     Just pid => uniqueParamAlwaysLiveAtExit fg pid sid
                                     Nothing  => False
          in if liveLeaf
               then checkUniqueParams (S pi) ps rps leafOk helper nRgns nNodes reb su
               else let su' = if helper && nRgns <= 12 && nNodes <= 120 then su else True
                    in checkUniqueParams (S pi) ps rps leafOk helper nRgns nNodes True su'
        _ => checkUniqueParams (S pi) ps rps leafOk helper nRgns nNodes reb su

    findIdxOf : UOpId -> Nat -> List UOpId -> Maybe Nat
    findIdxOf _ _ [] = Nothing
    findIdxOf u i (x :: xs) = if x == u then Just i else findIdxOf u (S i) xs

    findSwitchParam : RegionNode -> Maybe UOpNode -> Maybe Nat
    findSwitchParam root (Just tn) =
      case (tn.op, tn.arg, tn.src) of
        (OpSwitch, ArgSwitch _ _, [sc]) =>
          let pureSt = all (\s => maybe False (\n => opRole n.op == RolePure) (lookupNode s fg.nodes)) root.stmts
          in if not pureSt then Nothing
             else case lookupNode sc fg.nodes of
                    Just sn => case (sn.op, sn.src) of
                                 (OpTag, [p]) => findIdxOf p 0 root.params
                                 _            => Nothing
                    Nothing => Nothing
        _ => Nothing
    findSwitchParam _ Nothing = Nothing

    checkConDispatch : List RegionNode -> Bool -> Bool
    checkConDispatch [] anyCon = anyCon
    checkConDispatch (rn :: rest) anyCon =
      if rn.rgnId == fg.root then checkConDispatch rest anyCon
      else if not (null rn.params) then False
      else case lookupNode rn.term fg.nodes of
             Nothing => False
             Just tn =>
               if tn.op == OpUnreachable || tn.op == OpCrash
                 then checkConDispatch rest anyCon
                 else case (tn.op, tn.src) of
                        (OpReturn, [retV]) =>
                          case lookupNode retV fg.nodes of
                            Nothing => False
                            Just rv =>
                              if rv.home /= rn.rgnId || isNothing (matchConOrAtom rv) then False
                              else
                                let stOk = all (\s => s == retV || maybe False (\n => n.op == OpField || n.op == OpConst) (lookupNode s fg.nodes)) rn.stmts
                                    srcOk = all (\s => maybe False (\n => n.home == fg.root || n.home == rn.rgnId) (lookupNode s fg.nodes)) rv.src
                                in if stOk && srcOk then checkConDispatch rest True else False
                        _ => False

-- Local constructor/field/tag folding (incl. OpCon eta-reduction)

eraseStmtEverywhere : UOpId -> List RegionNode -> List RegionNode
eraseStmtEverywhere uid = map (\rn => { stmts := filter (/= uid) rn.stmts } rn)

public export
foldLocalConFields : UIRModule -> FnGraph -> FnGraph
foldLocalConFields mod fg =
  if any (\nd => nd.op == OpReset || nd.op == OpReuse || nd.op == OpHole) fg.nodes
    then fg
    else go (S (length fg.nodes)) fg
  where
    checkEtaFields : List UOpNode -> Nat -> Nat -> Nat -> List UOpId -> Maybe UOpId -> Maybe UOpId
    checkEtaFields _ _ _ _ [] mBase = mBase
    checkEtaFields nodes sid cid fi (fv :: rest) mBase =
      case lookupNode fv nodes of
        Just fnd =>
          case (fnd.op, fnd.arg, fnd.src) of
            (OpField, ArgField s c f, [cand]) =>
              if s == sid && c == cid && f == fi then
                case mBase of
                  Nothing => checkEtaFields nodes sid cid (S fi) rest (Just cand)
                  Just b  => if b == cand then checkEtaFields nodes sid cid (S fi) rest (Just b) else Nothing
              else Nothing
            _ => Nothing
        Nothing => Nothing

    stepNodes : List UOpNode -> FnGraph -> (FnGraph, Bool)
    stepNodes [] g = (g, False)
    stepNodes (nd0 :: rest) g =
      case lookupNode nd0.nodeId g.nodes of
        Nothing => stepNodes rest g
        Just nd =>
          -- Case 1: OpCon eta-reduction: Con(Field 0 x, Field 1 x, ...) -> x
          let tryEta : Maybe FnGraph
              tryEta =
                case (nd.op, nd.arg) of
                  (OpCon, ArgCon sid cid 0) =>
                    if nd.flags /= 0 || null nd.src then Nothing
                    else case findSumCtors sid mod.sums >>= nthList cid of
                           Nothing => Nothing
                           Just ctorTys =>
                             if length ctorTys /= length nd.src then Nothing
                             else case checkEtaFields g.nodes sid cid 0 nd.src Nothing of
                                    Nothing => Nothing
                                    Just base =>
                                      case lookupNode base g.nodes of
                                        Nothing => Nothing
                                        Just bnd =>
                                          let bHasMask = case (bnd.op, bnd.arg) of
                                                           (OpCon, ArgCon _ _ m) => m /= 0
                                                           _ => False
                                          in if bnd.ty == nd.ty && isRgnDescendantOf g nd.home bnd.home && not bHasMask
                                               then
                                                 let g1 = replaceAllUses nd.nodeId base g
                                                     g2 = killNode nd.nodeId nd.home g1
                                                     g3 = { regions := eraseStmtEverywhere nd.nodeId g2.regions } g2
                                                 in Just g3
                                               else Nothing
                  _ => Nothing
          in case tryEta of
               Just g' => (g', True)
               Nothing =>
                 -- Case 2: Field(Con) -> field arg, Tag(Con/Atom) -> Const u32 cid
                 case (nd.op, nd.src) of
                   (OpField, [src0]) =>
                     case (nd.arg, findKnownCon g nd.home src0) of
                       (ArgField asid acid afi, Just (sid, cid, flds)) =>
                         if sid == asid && cid == acid then
                           case nthList afi flds of
                             Just rep =>
                               let g1 = replaceAllUses nd.nodeId rep g
                                   g2 = killNode nd.nodeId nd.home g1
                                   g3 = { regions := eraseStmtEverywhere nd.nodeId g2.regions } g2
                               in (g3, True)
                             Nothing => stepNodes rest g
                         else stepNodes rest g
                       _ => stepNodes rest g
                   (OpTag, [src0]) =>
                     case findKnownCon g nd.home src0 of
                       Just (_, cid, _) =>
                         let cNd = MkUOpNode nd.nodeId OpConst 0 (TInt W32 Unsigned) nd.home []
                                     (ArgConst (CBits W32 Unsigned (cast cid)))
                             g1  = { nodes := replaceNode cNd g.nodes
                                   , regions := eraseStmtEverywhere nd.nodeId g.regions } g
                         in (g1, True)
                       Nothing => stepNodes rest g
                   _ => stepNodes rest g

    go : Nat -> FnGraph -> FnGraph
    go Z g = g
    go (S fuel) g =
      let (g1, prog) = stepNodes g.nodes g
      in if prog then go fuel g1 else g1

-- Constant switch folding

public export
foldConstSwitches : FnGraph -> (FnGraph, Bool)
foldConstSwitches fg = go (S (length fg.regions)) fg False
  where
    constKey : UOpNode -> Maybe Integer
    constKey sc =
      case (sc.op, sc.arg) of
        (OpConst, ArgConst (CBits w s raw)) =>
          Just (if s == Signed then toSigned w raw else raw)
        (OpConst, ArgConst (CBool b)) =>
          Just (if b then 1 else 0)
        _ => Nothing

    stepRgns : List RegionNode -> FnGraph -> (FnGraph, Bool)
    stepRgns [] g = (g, False)
    stepRgns (rn0 :: rest) g =
      case lookupRegion rn0.rgnId g.regions of
        Nothing => stepRgns rest g
        Just rn =>
          case lookupNode rn.term g.nodes of
            Just sw =>
              case (sw.op, sw.arg, sw.src) of
                (OpSwitch, ArgSwitch _ _, [scId]) =>
                  case lookupNode scId g.nodes >>= constKey of
                    Nothing => stepRgns rest g
                    Just kv =>
                      let chosen = switchArmFor sw kv
                      in if chosen == rn.rgnId then stepRgns rest g
                         else case lookupRegion chosen g.regions of
                                Just cr =>
                                  if not (null cr.params) then stepRgns rest g
                                  else
                                    let g1  = reparentRegion chosen rn.rgnId g
                                        rn' = { stmts := rn.stmts ++ cr.stmts, term := cr.term } rn
                                        g2  = killNode rn.term rn.rgnId g1
                                        cr' = MkRegionNode chosen Nothing RgnSwitchArm [] [] 0
                                        g3  = { regions := replaceRegion cr' (replaceRegion rn' g2.regions) } g2
                                    in (g3, True)
                                Nothing => stepRgns rest g
                _ => stepRgns rest g
            Nothing => stepRgns rest g

    go : Nat -> FnGraph -> Bool -> (FnGraph, Bool)
    go Z g anyC = (g, anyC)
    go (S fuel) g anyC =
      let (g1, prog) = stepRgns g.regions g
      in if prog then go fuel g1 True else (g1, anyC)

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
    else go (S (length fg0.regions)) fg0 False
  where
    otherArmDead : FnGraph -> RegionId -> RegionId -> RegionId -> Bool
    otherArmDead g armT armF ar =
      if ar == armT || ar == armF then True
      else case lookupRegion ar g.regions >>= (\r => lookupNode r.term g.nodes) of
             Just ot =>
               ot.op == OpUnreachable ||
               case (ot.op, ot.arg) of
                 (OpCrash, ArgCrash CrashPremiseFalse _) => True
                 _ => False
             Nothing => False

    argsOk : FnGraph -> List UOpId -> List UOpId -> Bool
    argsOk _ [] [] = True
    argsOk g (a :: as) (b :: bs) =
      case (lookupNode a g.nodes, lookupNode b g.nodes) of
        (Just na, Just nb) =>
          na.ty == nb.ty && (a == b || not (isManagedIfConvTy na.ty)) && argsOk g as bs
        _ => False
    argsOk _ _ _ = False

    mergeArgs : RegionId -> UOpId -> List UOpId -> List UOpId -> FnGraph -> (List UOpId, FnGraph)
    mergeArgs _ _ [] _ g = ([], g)
    mergeArgs _ _ _ [] g = ([], g)
    mergeArgs r cond (a :: as) (b :: bs) g =
      let (v, g1) = if a == b then (a, g)
                    else let ty = maybe TUnit (.ty) (lookupNode a g.nodes)
                         in addDenseNode OpWhere 0 ty r [cond, a, b] ArgNone g
          (rest, g2) = mergeArgs r cond as bs g1
      in (v :: rest, g2)

    stepRgns : List RegionNode -> FnGraph -> (FnGraph, Bool)
    stepRgns [] g = (g, False)
    stepRgns (rn0 :: rest) g =
      let hasChild = \rid : RegionId => any (\x => x.parent == Just rid) g.regions
      in case lookupRegion rn0.rgnId g.regions of
           Nothing => stepRgns rest g
           Just rn =>
             case lookupNode rn.term g.nodes of
               Nothing => stepRgns rest g
               Just sw =>
                 case (sw.op, sw.arg, sw.src) of
                   (OpSwitch, ArgSwitch arms defR, [cond]) =>
                     case lookupNode cond g.nodes of
                       Just cnd =>
                         if cnd.ty /= TBool then stepRgns rest g
                         else
                           let armT = switchArmFor sw 1
                               armF = switchArmFor sw 0
                           in if armT == armF || armT == rn.rgnId || armF == rn.rgnId
                                 || hasChild armT || hasChild armF
                                then stepRgns rest g
                                else case (lookupRegion armT g.regions, lookupRegion armF g.regions) of
                                       (Just rT, Just rF) =>
                                         if not (null rT.params) || not (null rF.params)
                                            || not (null rT.stmts) || not (null rF.stmts)
                                           then stepRgns rest g
                                           else case (lookupNode rT.term g.nodes, lookupNode rF.term g.nodes) of
                                                  (Just tnT, Just tnF) =>
                                                    let bothRet = tnT.op == OpReturn && tnF.op == OpReturn
                                                                  && length tnT.src == 1 && length tnF.src == 1
                                                        bothJmp = case (tnT.op, tnT.arg, tnF.op, tnF.arg) of
                                                                    (OpJump, ArgJump j1, OpJump, ArgJump j2) =>
                                                                      j1 == j2 && length tnT.src == length tnF.src
                                                                    _ => False
                                                        defOk = all (otherArmDead g armT armF) (defR :: map Builtin.snd arms)
                                                        armNodesT = filter (\nd => nd.home == armT && nd.nodeId /= rT.term) g.nodes
                                                        armNodesF = filter (\nd => nd.home == armF && nd.nodeId /= rF.term) g.nodes
                                                        pureOk = length armNodesT <= 6 && length armNodesF <= 6
                                                                 && all isSpeculatablePure armNodesT
                                                                 && all isSpeculatablePure armNodesF
                                                    in if (bothRet || bothJmp) && defOk && argsOk g tnT.src tnF.src && pureOk then
                                                         let ndsMoved = map (\nd =>
                                                               if nd.nodeId /= rT.term && nd.nodeId /= rF.term
                                                                  && (nd.home == armT || nd.home == armF)
                                                                 then { home := rn.rgnId } nd
                                                                 else nd) g.nodes
                                                             g1 = { nodes := ndsMoved } g
                                                             (merged, g2) = mergeArgs rn.rgnId cond tnT.src tnF.src g1
                                                             newTerm =
                                                               if bothRet then MkUOpNode rn.term OpReturn 0 TUnit rn.rgnId merged ArgNone
                                                               else MkUOpNode rn.term OpJump 0 TUnit rn.rgnId merged tnT.arg
                                                             g3 = { nodes := replaceNode newTerm g2.nodes } g2
                                                             g4 = killNode rF.term armF (killNode rT.term armT g3)
                                                             dT = MkRegionNode armT Nothing RgnSwitchArm [] [] 0
                                                             dF = MkRegionNode armF Nothing RgnSwitchArm [] [] 0
                                                             g5 = { regions := replaceRegion dF (replaceRegion dT g4.regions) } g4
                                                         in (g5, True)
                                                       else stepRgns rest g
                                                  _ => stepRgns rest g
                                       _ => stepRgns rest g
                       Nothing => stepRgns rest g
                   _ => stepRgns rest g

    go : Nat -> FnGraph -> Bool -> (FnGraph, Bool)
    go Z g anyC = (g, anyC)
    go (S fuel) g anyC =
      let (g1, prog) = stepRgns g.regions g
      in if prog then go fuel g1 True else (g1, anyC)

-- Boolean switch collapse (handles CBits, TBool, Where, and Tag(Con/Atom/Where))

public export
collapseBoolSwitches : FnGraph -> (FnGraph, Bool)
collapseBoolSwitches fg = walkRgns fg.regions fg False
  where
    pureBoolRet : FnGraph -> RegionId -> Maybe Bool
    pureBoolRet g ar =
      case lookupRegion ar g.regions of
        Nothing => Nothing
        Just arn =>
          if not (null arn.params) || not (null arn.stmts) then Nothing
          else case lookupNode arn.term g.nodes of
                 Just at =>
                   case (at.op, at.src) of
                     (OpReturn, [rv]) =>
                       case lookupNode rv g.nodes of
                         Just rvNd => case (rvNd.op, rvNd.arg) of
                                        (OpConst, ArgConst (CBool b)) => Just b
                                        _ => Nothing
                         Nothing => Nothing
                     _ => Nothing
                 Nothing => Nothing

    constBool : FnGraph -> UOpId -> Maybe Bool
    constBool g u =
      case lookupNode u g.nodes of
        Just nd => case (nd.op, nd.arg) of
                     (OpConst, ArgConst (CBool b)) => Just b
                     _ => Nothing
        Nothing => Nothing

    mkBool : RegionId -> Bool -> FnGraph -> (UOpId, FnGraph)
    mkBool r b = addDenseNode OpConst 0 TBool r [] (ArgConst (CBool b))

    combineWhere : RegionId -> UOpId -> UOpId -> UOpId -> FnGraph -> (UOpId, FnGraph)
    combineWhere r cond vt vf g =
      if vt == vf then (vt, g)
      else case (constBool g vt, constBool g vf) of
             (Just bt, Just bf) =>
               if bt == bf then mkBool r bt g
               else if bt then (cond, g)
               else addDenseNode OpAlu 0 TBool r [cond] (ArgAlu AluNot) g
             _ => addDenseNode OpWhere 0 TBool r [cond, vt, vf] ArgNone g

    evalTag : Nat -> RegionId -> UOpNode -> UOpId -> FnGraph -> Maybe (UOpId, FnGraph)
    evalTag Z _ _ _ _ = Nothing
    evalTag (S d) r sw u g =
      case lookupNode u g.nodes of
        Nothing => Nothing
        Just un =>
          case matchConOrAtom un of
            Just (_, cid) =>
              case pureBoolRet g (switchArmFor sw (cast cid)) of
                Just b  => Just (mkBool r b g)
                Nothing => Nothing
            Nothing =>
              case (un.op, un.src) of
                (OpWhere, [c, a, b]) =>
                  case lookupNode c g.nodes of
                    Just cnd =>
                      if cnd.ty /= TBool then Nothing
                      else do
                        (va, g1) <- evalTag d r sw a g
                        (vb, g2) <- evalTag d r sw b g1
                        Just (combineWhere r c va vb g2)
                    Nothing => Nothing
                _ => Nothing

    evalInt : Nat -> RegionId -> UOpNode -> UOpId -> FnGraph -> Maybe (UOpId, FnGraph)
    evalInt Z _ _ _ _ = Nothing
    evalInt (S d) r sw u g =
      case lookupNode u g.nodes of
        Nothing => Nothing
        Just un =>
          case (un.op, un.arg) of
            (OpConst, ArgConst (CBits w s raw)) =>
              let k = if s == Signed then toSigned w raw else raw
              in case pureBoolRet g (switchArmFor sw k) of
                   Just b  => Just (mkBool r b g)
                   Nothing => Nothing
            _ =>
              if un.ty == TBool then
                case (pureBoolRet g (switchArmFor sw 1), pureBoolRet g (switchArmFor sw 0)) of
                  (Just bT, Just bF) =>
                    let (vT, g1) = mkBool r bT g
                        (vF, g2) = mkBool r bF g1
                    in Just (combineWhere r u vT vF g2)
                  _ => Nothing
              else case (un.op, un.src) of
                (OpWhere, [c, a, b]) =>
                  case lookupNode c g.nodes of
                    Just cnd =>
                      if cnd.ty /= TBool then Nothing
                      else do
                        (va, g1) <- evalInt d r sw a g
                        (vb, g2) <- evalInt d r sw b g1
                        Just (combineWhere r c va vb g2)
                    Nothing => Nothing
                (OpTag, [x]) => evalTag (S d) r sw x g
                _ => Nothing

    walkRgns : List RegionNode -> FnGraph -> Bool -> (FnGraph, Bool)
    walkRgns [] g anyC = (g, anyC)
    walkRgns (rn0 :: rest) g anyC =
      case lookupRegion rn0.rgnId g.regions of
        Nothing => walkRgns rest g anyC
        Just rn =>
          case lookupNode rn.term g.nodes of
            Nothing => walkRgns rest g anyC
            Just sw =>
              case (sw.op, sw.arg, sw.src) of
                (OpSwitch, ArgSwitch _ _, [sc]) =>
                  case evalInt 5 rn.rgnId sw sc g of
                    Nothing => walkRgns rest g anyC
                    Just (resId, g1) =>
                      let retNd = MkUOpNode rn.term OpReturn 0 TUnit rn.rgnId [resId] ArgNone
                          g2 = { nodes := replaceNode retNd g1.nodes } g1
                      in walkRgns rest g2 True
                _ => walkRgns rest g anyC
