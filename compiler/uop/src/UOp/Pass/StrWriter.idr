-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| String-writer lowering in `Linear.ST` transforms tail-recursive `TStr` accumulators and
||| self-recursive `SymStrConcat` builders into linear `SymStrPut*` + `TBuilder`
||| workers with tail-call promotion and canonical `SymStrFreeze` wrappers.
module UOp.Pass.StrWriter

import Data.List
import Data.Maybe
import Data.SortedSet
import Linear.ST
import UOp.Arena
import UOp.Effects
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types
import UOp.TargetProofs
import UOp.Pass.InlineCaf
import UOp.Pass
import UOp.Pass.InlineGraph
import UOp.Pass.InlineUtil
import UOp.Pass.OptNotes
import UOp.Pass.STTables
import UOp.Pass.Rewrite
import UOp.Pass.Zone

%hide Prelude.(>>)
%default total

public export
record StrWriterStats where
  constructor MkStrWriterStats
  tailAccLowered, selfRecLowered : Nat

public export Eq StrWriterStats where a == b = a.tailAccLowered == b.tailAccLowered && a.selfRecLowered == b.selfRecLowered
public export Show StrWriterStats where show s = "strWriter(tailAcc=" ++ show s.tailAccLowered ++ ",selfRec=" ++ show s.selfRecLowered ++ ")"
public export 0 strFreezeSymIdOk : symCode SymStrFreeze = 7; strFreezeSymIdOk = Refl
public export 0 strFreezeRetTyOk : (builtinExtSym SymStrFreeze).ret = TStr; strFreezeRetTyOk = Refl

-- Mutable `Linear.ST` graph state & helpers

record SwST (0 s : Type) where
  constructor MkSwST
  self : FnId; root : RegionNode
  nextId : STRef s (Bound Definitions); rgnCap : Bound Regions; nodes : STMap UOpId s UOpNode; rgns : STMap RegionId s RegionNode

loadSwST : FnGraph -> RegionNode -> ST s (SwST s)
loadSwST fg root = do
  let nCap = definitionCapacity fg
      rCap = regionCapacity fg
  nodes <- newSTNatMap nCap; rgns <- newSTNatMap rCap; nextRef <- newSTRef nCap
  forEachST fg.nodes (\nd => insertNatMap nodes nd.nodeId nd)
  forEachST fg.regions (\rn => insertNatMap rgns rn.rgnId rn)
  pure (MkSwST fg.fnId root nextRef rCap nodes rgns)

addSwStmtST : SwST s -> (ty : Ty) -> RegionId -> (xs : List UOpId) -> (ins : Instruction) ->
              {auto 0 ok : opRole (instructionOp ins) = RoleStmt} ->
              {auto 0 arity : Fits ins xs} -> {auto 0 result : Concludes ins ty} -> ST s UOpId
addSwStmtST g ty home src ins {ok} = do
  nid <- allotST g.nextId
  insertNatMap g.nodes nid (mkStmtNode nid ty home src ins {ok}).node
  pure nid

killSwNodeST : SwST s -> UOpId -> RegionId -> ST s ()
killSwNodeST g uid home = insertNatMap g.nodes uid (mkUnitTombstoneNode uid home)

isEmptyStrST : STMap UOpId s UOpNode -> UOpId -> ST s Bool
isEmptyStrST nodes uid = map (\m => case m of Just nd => nd.instr == InstConst (CStr ""); Nothing => False) (lookupNatMap nodes uid)

filterNonEmptyST : STMap UOpId s UOpNode -> List UOpId -> ST s (List UOpId)
filterNonEmptyST nodes = filterListST (map not . isEmptyStrST nodes)

||| Emit a chain of fixed-arity `OpExtCall SymStrPut* [bld, piece]` statements.
||| If `mReuseUid` is `Just uid` and `parts` is non-empty, the final node reuses `uid`
||| so downstream references stay intact without remapping.
emitStrPutChainST : SwST s -> RegionId -> UOpId -> List UOpId -> Maybe UOpId -> ST s (UOpId, List UOpId)
emitStrPutChainST _ _ bIn [] _ = pure (bIn, [])
emitStrPutChainST g rid bIn [p] (Just uid) = do
  insertNatMap g.nodes uid (mkStmtNode uid TBuilder rid [bIn, p] (InstExtCall (BuiltinCall SymStrPutS))).node
  pure (uid, [uid])
emitStrPutChainST g rid bIn (p :: ps) mReuse = do
  nid <- addSwStmtST g TBuilder rid [bIn, p] (InstExtCall (BuiltinCall SymStrPutS))
  (lastId, restIds) <- emitStrPutChainST g rid nid ps mReuse
  pure (lastId, nid :: restIds)

spliceStmt : UOpId -> List UOpId -> List UOpId -> List UOpId
spliceStmt _ _ [] = []
spliceStmt target repl (s :: ss) = if s == target then repl ++ ss else s :: spliceStmt target repl ss

calls : Op -> FnId -> UOpNode -> Bool; calls op fn nd = nd.op == op && maybe False ((== fn) . (.callee)) (directCall nd)

-- A direct recursive call excludes tail-accumulator lowering, even if the
-- tree has tail calls too. Classify the calls during the shape scan.
data Writer = Accumulator RegionNode | Recursive RegionNode Nat

writerFor : FnGraph -> Maybe Writer
writerFor fg = do
  let True = fg.retTy == TStr | False => Nothing
  root <- fastRootRegion fg
  let True = allList (\rn => null rn.decls && (rn.kind == RgnFnBody || rn.kind == RgnSwitchArm)
                && (rn.rgnId == fg.root || null rn.args)) fg.regions | False => Nothing
  scan root (length root.args) False False False fg.nodes
  where
    scan : RegionNode -> Nat -> Bool -> Bool -> Bool -> List UOpNode -> Maybe Writer
    scan r ar direct valid tail [] =
      if valid then Just (Recursive r ar) else if tail && not direct then Just (Accumulator r) else Nothing
    scan r ar direct valid tail (nd :: ns) = case nd.instr of
      InstCall f => let self = f == fg.fnId in
        scan r ar (direct || self) (valid || (self && length nd.src == ar)) tail ns
      InstTailCall f => scan r ar direct valid (tail || f == fg.fnId) ns
      _ => if elem nd.op [OpConst, OpAlu, OpCast, OpWhere, OpSwitch, OpReturn, OpGuard, OpCrash,
                          OpCon, OpField, OpTag, OpExtCall, OpMemoForce, OpArrayIndex, OpArrayView]
             then scan r ar direct valid tail ns else Nothing

-- The wrapper keeps the function's id and label, so its callers stay as they are.
buildWrapper : FnGraph -> List BlockArg -> FnId -> Maybe Nat -> FnGraph
buildWrapper fg params writer accIdx =
  let pIds = map argId params
      (b0Id, afterB0) = allot (spanning (.argId) emptyBound params)
      b0 = (mkStmtNode b0Id TBuilder rootId [] (InstAlloc AllocBuilder)).node
      (args, start, afterStart) = case accIdx >>= (\ai => map (ai,) (nthList ai pIds)) of
        Just (ai, pAcc) =>
          let (b1Id, afterB1) = allot afterB0
              b1 = (mkStmtNode b1Id TBuilder rootId [b0Id, pAcc] (InstExtCall (BuiltinCall SymStrPutS))).node
          in (setNth ai b1Id pIds, [b0, b1], afterB1)
        Nothing => (b0Id :: pIds, [b0], afterB0)
      (bOutId, afterOut) = allot afterStart; (sId, afterS) = allot afterOut; (retId, _) = allot afterS
      stmts = start ++ [ (mkStmtNode bOutId TBuilder rootId args (InstCall writer)).node
                       , (mkStmtNode sId TStr rootId [bOutId] (InstExtCall (BuiltinCall SymStrFreeze))).node ]
      ret = (mkTermNode retId rootId [sId] InstReturn).node
  in MkFnGraph fg.fnId fg.fnName fg.retTy rootId (stmts ++ [ret])
       [MkRegionNode rootId Nothing RgnFnBody params [] (map (.nodeId) stmts) retId]

-- Tail-recursive string accumulator lowering

-- The parameter is never a statement. Every statement in this set is a
-- concatenation the cursor reached by following the accumulator exactly once.
checkTailAccST : SwST s -> List UOpNode -> Nat -> UOpId -> ST s (Maybe (STSet UOpId s))
checkTailAccST g outside accIdx accId = do
  chain <- newSTBitSet !(readSTRef g.nextId)
  setBitST chain accId
  let advance : UOpId -> List UOpId -> ST s (Maybe UOpId)
      advance cur [] = pure (Just cur)
      advance cur (u :: us) = do
        Just nd <- lookupNatMap g.nodes u | Nothing => pure Nothing
        let follows = strConcat nd && head' nd.src == Just cur
        False <- anyListST (testBitST chain) (if follows then drop 1 nd.src else nd.src) | True => pure Nothing
        whenST follows (setBitST chain u)
        advance (if follows then u else cur) us

      forwards : UOpId -> Nat -> List BlockArg -> List UOpId -> ST s Bool
      forwards _ _ [] [] = pure True
      forwards cur i (_ :: ps) (u :: us) = do
        True <- ifST (i == accIdx) (pure (u == cur)) (map not (testBitST chain u)) | False => pure False
        forwards cur (S i) ps us
      forwards _ _ _ _ = pure False

      walk : Nat -> Bool -> List (RegionId, UOpId) -> ST s Bool
      walk _ found [] = pure found
      walk Z _ (_ :: _) = pure False
      walk (S k) found ((rid, start) :: todo) = do
        Just rn <- lookupNatMap g.rgns rid | Nothing => pure False
        Just cur <- advance start rn.stmts | Nothing => pure False
        Just tn <- lookupNatMap g.nodes rn.term | Nothing => pure False
        let seen = found || cur /= start
        case tn.instr of
          InstReturn => ifST (tn.src == [cur]) (walk k seen todo) (pure False)
          InstTailCall fn => do
            True <- forwards cur 0 g.root.args tn.src | False => pure False
            ifST (fn == g.self) (walk k seen todo) (pure False)
          InstSwitch arms def => do
            let [u] = tn.src | _ => pure False
            False <- testBitST chain u | True => pure False
            walk k seen (foldl (\xs, r => (r, cur) :: xs) todo (switchTargets arms def))
          InstCrash _ _ => do
            False <- anyListST (testBitST chain) tn.src | True => pure False
            walk k seen todo
          _ => pure False
  True <- walk (S g.rgnCap.size) False [(g.root.rgnId, accId)] | False => pure Nothing
  False <- anyListST (anyListST (testBitST chain) . (.src)) outside | True => pure Nothing
  pure (Just chain)

tryLowerTailAcc : FnId -> String -> RegionNode -> FnGraph -> Maybe (FnGraph, FnGraph)
tryLowerTailAcc writer label rootR fg =
  runST (\s => do
    g <- loadSwST {s} fg rootR
    nCap <- readSTRef g.nextId
    inSt <- newSTBitSet nCap
    forEachST fg.regions (\rn => do setBitST inSt rn.term; forEachST rn.stmts (setBitST inSt))
    outside <- filterListST (map not . testBitST inSt . (.nodeId)) fg.nodes
    tryParams g outside 0 rootR.args)
  where
    rewriteTailAccStmts : SwST s -> STSet UOpId s -> STMap UOpId s UOpId -> RegionId -> List UOpId -> ST s (List UOpId)
    rewriteTailAccStmts _ _ _ _ [] = pure []
    rewriteTailAccStmts g cats aliasMap rid (sid :: rest) = do
      isCat <- testBitST cats sid
      ifST isCat
        (do Just nd <- lookupNatMap g.nodes sid | Nothing => rewriteTailAccStmts g cats aliasMap rid rest
            case nd.src of
              (bIn0 :: parts) => do
                bIn <- lookupNatMapOr aliasMap bIn0 bIn0
                cl  <- filterNonEmptyST g.nodes parts
                ifST (null cl)
                  (do killSwNodeST g sid rid; insertNatMap aliasMap sid bIn; rewriteTailAccStmts g cats aliasMap rid rest)
                  (do (_, chainIds) <- emitStrPutChainST g rid bIn cl (Just sid)
                      more <- rewriteTailAccStmts g cats aliasMap rid rest
                      pure (chainIds ++ more))
              [] => map (sid ::) (rewriteTailAccStmts g cats aliasMap rid rest))
        (map (sid ::) (rewriteTailAccStmts g cats aliasMap rid rest))

    tryParams : SwST s -> List UOpNode -> Nat -> List BlockArg -> ST s (Maybe (FnGraph, FnGraph))
    tryParams g outside accIdx (a :: ps) =
      ifST (a.argTy /= TStr) (tryParams g outside (S accIdx) ps) (do
        Just cats <- checkTailAccST g outside accIdx a.argId | Nothing => tryParams g outside (S accIdx) ps
        nCap <- readSTRef g.nextId
        aliasMap <- newSTNatMap nCap
        let acc = { argTy := TBuilder, argMode := Owned } a
        forEachST fg.regions (\rn => do
          newStmts <- rewriteTailAccStmts g cats aliasMap rn.rgnId rn.stmts
          let body = if rn.rgnId == fg.root then { args $= setNth accIdx acc } rn else rn
          insertNatMap g.rgns rn.rgnId ({ stmts := newStmts } body))
        cleanNodes <- mapListST (\nd => do
          mapped@(Remapped src' _) <- remapSrcM (resolveAliasST nCap.size aliasMap) nd.src
          pure (if calls OpTailCall fg.fnId nd then retargetCall nd writer src'
                                            else withNodeSrc nd mapped)) !(valuesNatMap g.nodes)
        cleanRgns  <- valuesNatMap g.rgns
        let sw = MkFnGraph writer label TBuilder fg.root cleanNodes cleanRgns
        pure (Just (buildWrapper fg g.root.args writer (Just accIdx), sw)))
    tryParams _ _ _ _ = pure Nothing

-- Self-recursive `SymStrConcat` lowering

-- Expand single-use pure `SymStrConcat` nodes in `sufBits` around the unique
-- occurrence of `selfId`. Since every node in `sufBits` depends on `selfId`,
-- encountering any `sufBits` node after `selfId` aborts in O(|tail| + |src|).
data SplitState = BeforeSelf (List UOpId) | AfterSelf (List UOpId) (List UOpId)

splitExpandedST : Nat -> STSet UOpId s -> STMap UOpId s UOpNode -> UOpId -> List UOpId ->
                  ST s (Maybe (List UOpId, List UOpId))
splitExpandedST fuel sufBits nodes selfId srcs = do
  Just (AfterSelf preRev postRev) <- walk fuel (BeforeSelf []) srcs | _ => pure Nothing
  pre  <- filterNonEmptyST nodes (reverse preRev)
  post <- filterNonEmptyST nodes (reverse postRev)
  pure (Just (pre, post))
  where
    walk : Nat -> SplitState -> List UOpId -> ST s (Maybe SplitState)
    walk _ st [] = pure (Just st)
    walk Z _ _ = pure Nothing
    walk (S k) st (u :: us) =
      ifST (u == selfId)
        (case st of
           BeforeSelf preRev => walk (S k) (AfterSelf preRev []) us
           AfterSelf _ _     => pure Nothing)
        (do inSuf <- testBitST sufBits u
            ifST inSuf
              (case st of
                 AfterSelf _ _ => pure Nothing
                 BeforeSelf _  => do
                   Just nd <- lookupNatMap nodes u | Nothing => pure Nothing
                   Just st1 <- walk k st nd.src | Nothing => pure Nothing
                   walk (S k) st1 us)
              (let st1 = case st of
                     BeforeSelf preRev        => BeforeSelf (u :: preRev)
                     AfterSelf preRev postRev => AfterSelf preRev (u :: postRev)
               in walk (S k) st1 us))

-- Leaf return source when distributing a self-call across a switch tree whose
-- leaves each consume that single call through pure `SymStrConcat` chains.
data ArmReturn = RetFromParent | RetInArm UOpId

-- Validated post-self switch tree: intermediate branches retire only dependent
-- `SymStrConcat` nodes; leaves carry checked rewrite plans.
data PostSwitchPlan
  = PostLeaf RegionNode ArmReturn (List UOpId) (List UOpId)
  | PostBranch RegionNode (List PostSwitchPlan)

-- The builder needs every prefix value before the recursive call. Enclosing
-- ancestor statements and earlier statements in this region already supplied
-- their results. Only evaluate a fresh scalar expression when its entire
-- operand closure is available at this point.
readyBeforeST : SwST s -> STMap UOpId s BlockArg -> STMap UOpId s Bool -> List UOpId -> ST s Bool
readyBeforeST g args ready parts = readyValuesST g.nodes args !(readSTRef g.nextId) (lookupNatMap ready) parts

tryLowerSelfRec : FnId -> String -> RegionNode -> Nat -> FnGraph -> Maybe (FnGraph, FnGraph)
tryLowerSelfRec writer label rootR arity fg0 = runST (\s => do
  g <- loadSwST {s} fg0 rootR
  nCap <- readSTRef g.nextId
  uses <- newSTIdTable nCap (the Nat 0)
  forEachST fg0.nodes (\nd => forEachST nd.src (\u => modifyIdTable uses u S))
  bParam <- allotST g.nextId
  rootArgs <- argumentTableST nCap [rootR]
  insertNatMap g.rgns fg0.root ({ args $= (MkBlockArg bParam TBuilder Owned ::) } rootR)
  visited <- newSTBitSet g.rgnCap; ready <- newSTNatMap nCap; anyRecRef <- newSTRef False
  True <- transformTree (S g.rgnCap.size) fg0.fnId arity writer bParam nCap rootArgs uses visited ready anyRecRef g fg0.root
    | False => pure Nothing
  True <- readSTRef anyRecRef | False => pure Nothing
  True <- allListST (\rn => testBitST visited rn.rgnId) fg0.regions | False => pure Nothing
  ns <- valuesNatMap g.nodes; rs <- valuesNatMap g.rgns
  pure (Just (buildWrapper fg0 rootR.args writer Nothing, MkFnGraph writer label TBuilder fg0.root ns rs)))
  where
    extendSuffix : SwST s -> STSet UOpId s -> List UOpId -> ST s Bool
    extendSuffix g bits = allListST (\u => do
      Just nd <- lookupNatMap g.nodes u | Nothing => pure False
      True <- pure (strConcat nd) | False => pure False
      True <- anyListST (testBitST bits) nd.src | False => pure False
      setBitST bits u >> pure True)

    -- At most one recursive statement can be spliced. Keep its definition
    -- with its position while checking the rest of the unmodified spine.
    selfPosST : FnId -> Nat -> STMap UOpId s UOpNode -> Nat -> Maybe (Nat, UOpNode) ->
                List UOpId -> ST s (Maybe (Maybe (Nat, UOpNode)))
    selfPosST _ _ _ _ found [] = pure (Just found)
    selfPosST oN ar nodes idx found (u :: us) = do
      Just nd <- lookupNatMap nodes u | Nothing => pure Nothing
      let True = calls OpCall oN nd | False => selfPosST oN ar nodes (S idx) found us
      let True = isNothing found && length nd.src == ar | False => pure Nothing
      selfPosST oN ar nodes (S idx) (Just (idx, nd)) us

    rewritePostST : SwST s -> RegionId -> UOpId -> UOpId -> List UOpId -> UOpId -> List UOpId -> ST s (List UOpId)
    rewritePostST g rid builder retV post termId stmts =
      ifST (builder == retV) (pure stmts) $ do
        (_, ids) <- emitStrPutChainST g rid builder post (Just retV)
        whenST (null ids) $ do
          killSwNodeST g retV rid
          insertNatMap g.nodes termId (mkTermNode termId rid [builder] InstReturn).node
        pure (spliceStmt retV ids stmts)

    putResult : SwST s -> RegionNode -> UOpId -> UOpId -> List UOpId -> ST s ()
    putResult g rn b value added = do
      out <- addSwStmtST g TBuilder rn.rgnId [b, value] (InstExtCall (BuiltinCall SymStrPutS))
      insertNatMap g.nodes rn.term (mkTermNode rn.term rn.rgnId [out] InstReturn).node
      insertNatMap g.rgns rn.rgnId ({ stmts := rn.stmts ++ added ++ [out] } rn)

    -- Validate a post-self switch subtree before any graph mutation. Every
    -- intermediate branch may hold only dependent `SymStrConcat` nodes and a
    -- pre-self-ready scrutinee; every leaf must return through `selfId` once.
    planPostArmST : Nat -> FnId -> Nat -> RegionId -> Nat -> UOpId ->
                    STMap UOpId s BlockArg -> STIdTable UOpId s Nat -> STSet RegionId s -> STMap UOpId s Bool ->
                    STSet UOpId s -> STSet UOpId s -> SwST s ->
                    RegionId -> ST s (Maybe PostSwitchPlan)
    planPostArmST Z _ _ _ _ _ _ _ _ _ _ _ _ _ = pure Nothing
    planPostArmST (S k) oN ar parId sufDepth selfId rootArgs uses visited ready sufBits allowed g arId = do
      False <- testBitST visited arId | True => pure Nothing
      setBitST visited arId
      Just armRgn <- lookupNatMap g.rgns arId | Nothing => pure Nothing
      let True = armRgn.parent == Just parId && armRgn.kind == RgnSwitchArm
                 && null armRgn.args && null armRgn.decls | False => pure Nothing
      Just Nothing <- selfPosST oN ar g.nodes 0 Nothing armRgn.stmts | _ => pure Nothing
      Just armTerm <- lookupNatMap g.nodes armRgn.term | Nothing => pure Nothing
      case (armTerm.instr, armTerm.src) of
        (InstReturn, [retV]) => do
          inSuf <- testBitST sufBits retV
          Just (armRet, rawSrcs) <-
            (ifST inSuf
              (pure (Just (RetFromParent, [retV])))
              (do Just rv <- lookupNatMap g.nodes retV | Nothing => pure Nothing
                  Just 1 <- readIdTable uses retV | _ => pure Nothing
                  let True = strConcat rv && rv.home == arId && elem retV armRgn.stmts | False => pure Nothing
                  pure (Just (RetInArm retV, rv.src)))) | Nothing => pure Nothing
          Just (pre, post) <- splitExpandedST (S sufDepth) sufBits g.nodes selfId rawSrcs | Nothing => pure Nothing
          True <- readyBeforeST g rootArgs ready pre | False => pure Nothing
          case armRet of
            RetFromParent   => setBitST allowed armRgn.term
            RetInArm rvId   => setBitST allowed rvId
          pure (Just (PostLeaf armRgn armRet pre post))
        (InstSwitch subArms subDef, [subScrut]) => do
          let subTargets = switchTargets subArms subDef
          True <- readyBeforeST g rootArgs ready [subScrut] | False => pure Nothing
          True <- extendSuffix g sufBits armRgn.stmts | False => pure Nothing
          Just subPlans <- mapStrictST (planPostArmST k oN ar arId (sufDepth + length armRgn.stmts) selfId rootArgs uses visited ready sufBits allowed g) subTargets
            | Nothing => pure Nothing
          pure (Just (PostBranch armRgn subPlans))
        _ => pure Nothing

    commitPostArmST : Nat -> FnId -> UOpId -> STRef s Bool -> SwST s -> UOpNode -> PostSwitchPlan -> ST s ()
    commitPostArmST Z _ _ _ _ _ _ = pure ()
    commitPostArmST (S _) swN bP anyRecRef g selfNd (PostLeaf arm ret pre post) = do
      let arId = arm.rgnId; termId = arm.term; armSt = arm.stmts
      unlessST (null pre && null post) (writeSTRef anyRecRef True)
      (bIn, preIds) <- emitStrPutChainST g arId bP pre Nothing
      let atEnd = case ret of
            RetFromParent => null armSt
            RetInArm rvId => allList (== rvId) armSt
      ifST (null post && atEnd)
        (do case ret of
              RetFromParent => pure ()
              RetInArm rvId   => killSwNodeST g rvId arId
            insertNatMap g.nodes termId (mkTermNode termId arId (bIn :: selfNd.src) (InstTailCall swN)).node
            insertNatMap g.rgns arId ({ stmts := preIds } arm))
        (do armSelfId <- addSwStmtST g TBuilder arId (bIn :: selfNd.src) (InstCall swN)
            case ret of
              RetInArm rvId => do
                finalTail <- rewritePostST g arId armSelfId rvId post termId armSt
                insertNatMap g.rgns arId ({ stmts := preIds ++ (armSelfId :: finalTail) } arm)
              RetFromParent => do
                (lastPost, postIds) <- emitStrPutChainST g arId armSelfId post Nothing
                insertNatMap g.nodes termId (mkTermNode termId arId [lastPost] InstReturn).node
                insertNatMap g.rgns arId ({ stmts := preIds ++ (armSelfId :: postIds ++ armSt) } arm))
    commitPostArmST (S k) swN bP anyRecRef g selfNd (PostBranch rgn subPlans) = do
      forEachST rgn.stmts (\u => killSwNodeST g u rgn.rgnId)
      insertNatMap g.rgns rgn.rgnId ({ stmts := [] } rgn)
      forEachST subPlans (commitPostArmST k swN bP anyRecRef g selfNd)

    -- Distribute a self-call followed solely by dependent pure `SymStrConcat`s
    -- across an arbitrary-depth `InstSwitch` decision tree whose leaves all
    -- return through `selfId`. Every leaf runs the recursive call first (after
    -- ready prefix writes), preserving eager evaluation and effect order.
    transformSwitchSelfST : FnId -> Nat -> FnId -> UOpId -> Bound Definitions -> STMap UOpId s BlockArg ->
                            STIdTable UOpId s Nat -> STSet RegionId s -> STMap UOpId s Bool -> STRef s Bool -> SwST s ->
                            RegionNode -> Nat -> UOpNode -> UOpNode -> List (Integer, RegionId) -> RegionId -> ST s Bool
    transformSwitchSelfST oN ar swN bP nCap rootArgs uses visited ready anyRecRef g rn sp selfNd tn arms def = do
      let rid = rn.rgnId; oldSt = rn.stmts; selfId = selfNd.nodeId
      let [scrut] = tn.src | _ => pure False
      let (beforeSp, _ :: tailSt) = splitAtN sp oldSt | (_, []) => pure False
      let targets = switchTargets arms def
      sufBits <- newSTBitSet nCap
      setBitST sufBits selfId
      True <- extendSuffix g sufBits tailSt | False => pure False
      True <- readyBeforeST g rootArgs ready [scrut] | False => pure False
      allowed <- newSTBitSet nCap
      Just plans <- mapStrictST (planPostArmST (S g.rgnCap.size) oN ar rid (length tailSt) selfId rootArgs uses visited ready sufBits allowed g) targets
        | Nothing => pure False
      curNodes <- valuesNatMap g.nodes
      leakFree <- allListST (\nd => do
        isSuf <- testBitST sufBits nd.nodeId
        isOk  <- testBitST allowed nd.nodeId
        ifST (isSuf || isOk) (pure True) (map not (anyListST (testBitST sufBits) nd.src))) curNodes
      True <- pure leakFree | False => pure False
      killSwNodeST g selfId rid
      forEachST tailSt (\u => killSwNodeST g u rid)
      insertNatMap g.rgns rid ({ stmts := beforeSp } rn)
      forEachST plans (commitPostArmST (S g.rgnCap.size) swN bP anyRecRef g selfNd)
      pure True

    transformTree : Nat -> FnId -> Nat -> FnId -> UOpId -> Bound Definitions -> STMap UOpId s BlockArg ->
                    STIdTable UOpId s Nat -> STSet RegionId s -> STMap UOpId s Bool -> STRef s Bool -> SwST s -> RegionId -> ST s Bool
    transformTree Z _ _ _ _ _ _ _ _ _ _ _ _ = pure False
    transformTree (S fuel) oN ar swN bP nCap rootArgs uses visited ready anyRecRef g rid = do
      False <- testBitST visited rid | True => pure False
      setBitST visited rid
      Just rn <- lookupNatMap g.rgns rid | Nothing => pure False
      let oldSt = rn.stmts; termId = rn.term
      Just selfPos <- selfPosST oN ar g.nodes 0 Nothing oldSt | Nothing => pure False
      Just tn <- lookupNatMap g.nodes termId | Nothing => pure False
      -- Only the active path supplies statements. A later statement must
      -- give an explicit refusal, even when it also has a pure recipe.
      let track = isJust selfPos || tn.op == OpSwitch
      whenST track (ignore (foldListST (\i, u => do
        insertNatMap ready u (maybe True (\pos => i < fst pos) selfPos)
        pure (S i)) 0 oldSt))
      ok <- case (tn.instr, selfPos) of
        (InstSwitch arms def, Nothing) =>
          allListST (transformTree fuel oN ar swN bP nCap rootArgs uses visited ready anyRecRef g) (switchTargets arms def)
        (InstSwitch arms def, Just (sp, selfNd)) =>
          transformSwitchSelfST oN ar swN bP nCap rootArgs uses visited ready anyRecRef g rn sp selfNd tn arms def
        (InstCrash _ _, Nothing) => pure True
        (InstTailCall cn, Nothing) =>
          ifST (cn == oN)
            (ifST (length tn.src /= ar) (pure False) (do insertNatMap g.nodes termId (retargetCall tn swN (bP :: tn.src)); pure True))
            (do cId <- addSwStmtST g TStr rid tn.src (InstCall cn)
                putResult g rn bP cId [cId]
                pure True)
        (InstReturn, Nothing) => do
          let [retV] = tn.src | _ => pure False
          rv <- lookupNatMap g.nodes retV
          uCnt <- readIdTable uses retV
          case rv of
            Just n => ifST (n.instr == InstConst (CStr ""))
              (insertNatMap g.nodes termId (mkTermNode termId rid [bP] InstReturn).node)
              (ifST (strConcat n && n.home == rid && uCnt == Just 1)
                (do pieces <- filterNonEmptyST g.nodes n.src
                    stmts <- rewritePostST g rid bP retV pieces termId oldSt
                    insertNatMap g.rgns rid ({ stmts := stmts } rn))
                (putResult g rn bP retV []))
            Nothing => putResult g rn bP retV []
          pure True
        (InstReturn, Just (sp, selfNd)) => do
          let [retV] = tn.src | _ => pure False
          let selfId = selfNd.nodeId
          Just 1 <- readIdTable uses selfId | _ => pure False
          Just (pre, post) <-
            (ifST (retV == selfId) (pure (Just (the (List UOpId) [], the (List UOpId) []))) (do
              Just rv <- lookupNatMap g.nodes retV | Nothing => pure Nothing
              Just 1 <- readIdTable uses retV | _ => pure Nothing
              let True = strConcat rv && rv.home == rid | False => pure Nothing
              Just False <- lookupNatMap ready retV | _ => pure Nothing
              -- The exact single-use count above excludes a second occurrence.
              let (xs, _ :: ys) = break (== selfId) rv.src | _ => pure Nothing
              pure (Just (!(filterNonEmptyST g.nodes xs), !(filterNonEmptyST g.nodes ys))))) | Nothing => pure False
          True <- readyBeforeST g rootArgs ready pre | False => pure False
          unlessST (null pre && null post) (writeSTRef anyRecRef True)
          let (beforeSp, _ :: remSt) = splitAtN sp oldSt | (_, []) => pure False
          (bIn, newStPre) <- ifST (null pre) (pure (bP, beforeSp)) (do
            (wId, preIds) <- emitStrPutChainST g rid bP pre Nothing; pure (wId, beforeSp ++ preIds))
          ifST (null post && allList (== retV) remSt)
            (do killSwNodeST g selfId rid; whenST (retV /= selfId) (killSwNodeST g retV rid)
                insertNatMap g.nodes termId (mkTermNode termId rid (bIn :: selfNd.src) (InstTailCall swN)).node
                insertNatMap g.rgns rid ({ stmts := newStPre } rn); pure True)
            (do insertNatMap g.nodes selfId (mkStmtNode selfNd.nodeId TBuilder selfNd.home (bIn :: selfNd.src) (InstCall swN)).node
                finalTail <- rewritePostST g rid selfId retV post termId remSt
                insertNatMap g.rgns rid ({ stmts := newStPre ++ (selfId :: finalTail) } rn); pure True)
        _ => pure False
      whenST track (forEachST oldSt (deleteNatMap ready))
      pure ok

export
data Written : (0 hw : HwTarget) -> (0 cfg : OptNotesConfig) -> (0 input : UIRModule) -> Type where
  Writers : UIRModule -> StrWriterStats -> Written hw cfg input

export (.written) : Written hw cfg input -> UIRModule
(.written) (Writers m _) = m
export (.writerStats) : Written hw cfg input -> StrWriterStats
(.writerStats) (Writers _ stats) = stats

-- The wrapper calls a fresh helper. Neither can be installed separately.
export
lowerStringWriters : (0 src : SourceGraph hw imports) -> (prior : Memoized hw cfg input) ->
                     Change src Nothing PhPostArrays PhPostArrays prior.memoized (\(r : Written hw cfg input) => r.written)
lowerStringWriters src prior = runST (\s => do
  let m = prior.memoized
  names <- newSTRef {s} (the (Maybe (SortedSet String)) Nothing)
  facts <- newSTRef (the (Maybe (CallPermissions Discard)) Nothing)
  state <- newSTRef (m.nextFn, the (List FnGraph) [], MkStrWriterStats 0 0)
  let propose : FnGraph -> ST s FnGraph
      propose fg = do
        Just job <- pure (writerFor fg) | Nothing => pure fg
        (end, added, stats) <- readSTRef state
        used <- cached names (moduleLabels m)
        let (writer, next) = allot end
            label = freshLabel used (fg.fnName ++ "__sw")
            result = case job of
              Accumulator root => tryLowerTailAcc writer label root fg
              Recursive root ar => tryLowerSelfRec writer label root ar fg
        Just (wrapper, sw) <- pure result | Nothing => pure fg
        (worker, counts) <- case job of
          Accumulator _ => pure (sw, { tailAccLowered $= S } stats)
          Recursive _ _ => do
            permit <- cached facts (callPermissions m)
            pure (settleWriter (WriterBody permit sw), { selfRecLowered $= S } stats)
        writeSTRef names (Just (insert label used))
        writeSTRef state (next, worker :: added, counts)
        pure wrapper
  bodies <- mapListST propose m.fns
  (end, added, stats) <- readSTRef state
  pure (case added of
    [] => Revised (Writers m stats) unchanged
    _ => Revised (Writers ({ nextFn := end, fns := bodies ++ reverse added } m) stats)))
  where
    cached : STRef s (Maybe a) -> Lazy a -> ST s a
    cached ref make = do
      Nothing <- readSTRef ref | Just value => pure value
      let value = force make
      writeSTRef ref (Just value)
      pure value
