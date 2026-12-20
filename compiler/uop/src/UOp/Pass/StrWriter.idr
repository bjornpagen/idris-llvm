-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| String-writer lowering in `Linear.ST` (`STNatMap`, `STIdTable`, `STBitSet`,
||| `STWorklist`, `STVec`): transforms tail-recursive `TStr` accumulators and
||| self-recursive `SymStrConcat` builders into linear `SymStrPut*` + `TBuilder`
||| workers with tail-call promotion and canonical `SymStrFreeze` wrappers.
module UOp.Pass.StrWriter

import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.Effects
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types
import UOp.Pass.InlineGraph
import UOp.Pass.InlineUtil
import UOp.Pass.STTables
import UOp.Pass.Rewrite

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
  fnName : String; root : RegionNode
  nextId : STRef s UOpId; rgnCap : Nat; nodes : STNatMap s UOpNode; rgns : STNatMap s RegionNode

loadSwST : FnGraph -> RegionNode -> ST s (SwST s)
loadSwST fg root = do
  let nCap = definitionCapacity fg
      rCap = regionCapacity fg
  nodes <- newSTNatMap nCap; rgns <- newSTNatMap rCap; nextRef <- newSTRef nCap
  forEachST fg.nodes (\nd => insertNatMap nodes nd.nodeId nd)
  forEachST fg.regions (\rn => insertNatMap rgns rn.rgnId rn)
  pure (MkSwST fg.fnName root nextRef rCap nodes rgns)

allocSwIdST : SwST s -> ST s UOpId
allocSwIdST g = do nid <- readSTRef g.nextId; writeSTRef g.nextId (S nid); pure nid

addSwStmtST : SwST s -> (ty : Ty) -> RegionId -> (xs : List UOpId) -> (ins : Instruction) ->
              {auto 0 ok : opRole (instructionOp ins) = RoleStmt} ->
              {auto 0 arity : Fits ins xs} -> {auto 0 result : Concludes ins ty} -> ST s UOpId
addSwStmtST g ty home src ins {ok} = do
  nid <- allocSwIdST g
  insertNatMap g.nodes nid (mkStmtNode nid ty home src ins {ok}).node
  pure nid

killSwNodeST : SwST s -> UOpId -> RegionId -> ST s ()
killSwNodeST g uid home = insertNatMap g.nodes uid (mkPureNode uid TUnit home [] (InstConst CUnit)).node

isEmptyStrST : STNatMap s UOpNode -> UOpId -> ST s Bool
isEmptyStrST nodes uid = map (\m => case m of Just nd => nd.instr == InstConst (CStr ""); Nothing => False) (lookupNatMap nodes uid)

filterNonEmptyST : STNatMap s UOpNode -> List UOpId -> ST s (List UOpId)
filterNonEmptyST _ [] = pure []; filterNonEmptyST nodes (p :: ps) = do e <- isEmptyStrST nodes p; r <- filterNonEmptyST nodes ps; pure (if e then r else p :: r)
anyInBitsST : STBitSet s -> List UOpId -> ST s Bool
anyInBitsST _ [] = pure False; anyInBitsST bs (u :: us) = do b <- testBitST bs u; ifST b (pure True) (anyInBitsST bs us)

resolveSwAliasST : Nat -> STNatMap s UOpId -> UOpId -> ST s UOpId
resolveSwAliasST Z     _  u = pure u
resolveSwAliasST (S k) mp u = do
  mn <- lookupNatMap mp u
  case mn of
    Nothing => pure u
    Just u' => ifST (u' == u) (pure u) (resolveSwAliasST k mp u')


||| Emit a chain of fixed-arity `OpExtCall SymStrPut* [bld, piece]` statements.
||| If `mReuseUid` is `Just uid` and `parts` is non-empty, the final node reuses `uid`
||| so downstream references stay intact without remapping.
emitStrPutChainST : SwST s -> RegionId -> UOpId -> List UOpId -> Maybe UOpId -> ST s (UOpId, List UOpId)
emitStrPutChainST _ _ bIn [] _ = pure (bIn, [])
emitStrPutChainST g rid bIn [p] (Just uid) = do
  insertNatMap g.nodes uid (mkStmtNode uid TBuilder rid [bIn, p] (InstExtCall (BuiltinCall SymStrPutS))).node
  pure (uid, [uid])
emitStrPutChainST g rid bIn [p] Nothing = do
  nid <- addSwStmtST g TBuilder rid [bIn, p] (InstExtCall (BuiltinCall SymStrPutS))
  pure (nid, [nid])
emitStrPutChainST g rid bIn (p :: ps) mReuse = do
  nid <- addSwStmtST g TBuilder rid [bIn, p] (InstExtCall (BuiltinCall SymStrPutS))
  (lastId, restIds) <- emitStrPutChainST g rid nid ps mReuse
  pure (lastId, nid :: restIds)

spliceStmt : UOpId -> List UOpId -> List UOpId -> List UOpId
spliceStmt _ _ [] = []
spliceStmt target repl (s :: ss) = if s == target then repl ++ ss else s :: spliceStmt target repl ss

isNamedCall : Op -> String -> UOpNode -> Bool; isNamedCall op nm nd = nd.op == op && case directCall nd of Just ct => ct.callee == nm; _ => False

uniqueFnNameSet : CallPermissions -> Nat -> String -> String
uniqueFnNameSet used bound base = if not (nameOccupied used base) then base else go (S bound) 1 where
  go : Nat -> Nat -> String; go Z k = base ++ "_" ++ show k
  go (S fuel) k = let c = base ++ "_" ++ show k in if not (nameOccupied used c) then c else go fuel (S k)

isSimpleSwitchTree : FnGraph -> Bool
isSimpleSwitchTree fg =
  fg.retTy == TStr && not (null fg.regions)
  && all (\rn => null rn.decls && (rn.kind == RgnFnBody || rn.kind == RgnSwitchArm)
                 && (rn.rgnId == fg.root || null rn.args)) fg.regions
  && all (\nd => elem nd.op [ OpConst, OpAlu, OpCast, OpWhere, OpSwitch, OpReturn, OpCall, OpTailCall, OpGuard
                            , OpCrash, OpCon, OpField, OpTag, OpExtCall, OpMemoForce, OpArrayIndex, OpArrayView ]) fg.nodes

buildWrapper : String -> List BlockArg -> String -> Maybe Nat -> FnGraph
buildWrapper origName params swName accIdx =
  let pIds = map argId params
      b0Id = foldl (\n, p => max n (S p.argId)) 0 params
      b0 = (mkStmtNode b0Id TBuilder 0 [] (InstAlloc AllocBuilder)).node
      (args, start) = case accIdx >>= (\ai => map (ai,) (nthList ai pIds)) of
        Just (ai, pAcc) =>
          let b1Id = S b0Id
              b1 = (mkStmtNode b1Id TBuilder 0 [b0Id, pAcc] (InstExtCall (BuiltinCall SymStrPutS))).node
          in (setNth ai b1Id pIds, [b0, b1])
        Nothing => (b0Id :: pIds, [b0])
      bOutId = b0Id + length start; sId = S bOutId; retId = S sId
      stmts = start ++ [ (mkStmtNode bOutId TBuilder 0 args (InstCall swName)).node
                       , (mkStmtNode sId TStr 0 [bOutId] (InstExtCall (BuiltinCall SymStrFreeze))).node ]
      ret = (mkTermNode retId 0 [sId] InstReturn).node
  in MkFnGraph origName TStr 0 (stmts ++ [ret]) [MkRegionNode 0 Nothing RgnFnBody params [] (map (.nodeId) stmts) retId]

-- Pass 1: Tail-recursive String accumulator lowering (`STBitSet` + `STVec`)

checkTailAccST : SwST s -> STBitSet s -> Nat -> UOpId -> ST s (Maybe (STBitSet s))
checkTailAccST g inSt accIdx accId = do
  nCap <- readSTRef g.nextId; chain <- newSTBitSet nCap; cats <- newSTBitSet nCap; stk <- newSTVec g.rgnCap
  cntRef <- newSTRef (the Nat 0); okRef <- newSTRef True; curBRef <- newSTRef accId
  setBitST chain accId; _ <- pushSTVec stk (g.root.rgnId, accId)
  whileFuelST (S g.rgnCap) (do
    True <- readSTRef okRef | False => pure False
    Just (rid, curB0) <- popSTVec stk | Nothing => pure False
    Just rn <- lookupNatMap g.rgns rid | Nothing => do writeSTRef okRef False; pure False
    writeSTRef curBRef curB0
    forEachST rn.stmts (\sid => do
      True <- readSTRef okRef | False => pure ()
      Just nd <- lookupNatMap g.nodes sid | Nothing => writeSTRef okRef False
      curB <- readSTRef curBRef
      ifST (strConcat nd)
        (case nd.src of
          (s0 :: parts) =>
            ifST (s0 == curB)
              (do bad <- anyInBitsST chain parts
                  ifST bad (writeSTRef okRef False) (do setBitST chain sid; setBitST cats sid; modifySTRef cntRef S; writeSTRef curBRef sid))
              (do bad <- anyInBitsST chain nd.src; whenST bad (writeSTRef okRef False))
          [] => pure ())
        (do bad <- anyInBitsST chain nd.src; whenST bad (writeSTRef okRef False)))
    True <- readSTRef okRef | False => pure False
    Just tn <- lookupNatMap g.nodes rn.term | Nothing => do writeSTRef okRef False; pure False
    curB <- readSTRef curBRef
    case tn.instr of
      InstReturn => whenST (tn.src /= [curB]) (writeSTRef okRef False)
      InstTailCall _ => do
        ob <- otherUses 0 tn.src chain
        whenST (not (isNamedCall OpTailCall g.fnName tn && length tn.src == length g.root.args && nthList accIdx tn.src == Just curB && not ob)) (writeSTRef okRef False)
      InstSwitch arms def => case tn.src of
        [scrut] => do bad <- testBitST chain scrut
                      ifST bad (writeSTRef okRef False) (forEachST (switchTargets arms def) (\ar => do _ <- pushSTVec stk (ar, curB); pure ()))
        _ => writeSTRef okRef False
      InstCrash _ _ => do bad <- anyInBitsST chain tn.src; whenST bad (writeSTRef okRef False)
      _             => writeSTRef okRef False
    pure True)
  ok <- readSTRef okRef; rem <- lenSTVec stk; cnt <- readSTRef cntRef
  let True = ok && rem == 0 && cnt > 0 | False => pure Nothing
  allNodes <- valuesNatMap g.nodes
  forEachST allNodes (\nd => do
    True <- readSTRef okRef | False => pure ()
    False <- testBitST inSt nd.nodeId | True => pure ()
    bad <- anyInBitsST chain nd.src; whenST bad (writeSTRef okRef False))
  ok2 <- readSTRef okRef; pure (if ok2 then Just cats else Nothing)
  where
    otherUses : Nat -> List UOpId -> STBitSet s -> ST s Bool
    otherUses _ [] _ = pure False; otherUses idx (s :: ss) ch = ifST (idx == accIdx) (otherUses (S idx) ss ch) (do h <- testBitST ch s; ifST h (pure True) (otherUses (S idx) ss ch))

tryLowerTailAcc : CallPermissions -> Nat -> FnGraph -> Maybe (FnGraph, FnGraph, String)
tryLowerTailAcc usedNames swIdx fg =
  if any (isNamedCall OpCall fg.fnName) fg.nodes || not (any (isNamedCall OpTailCall fg.fnName) fg.nodes) then Nothing
  else runST (\s => do
    Just rootR <- pure (fastRootRegion fg) | Nothing => pure Nothing
    g <- loadSwST {s} fg rootR
    nCap <- readSTRef g.nextId
    inSt <- newSTBitSet nCap
    forEachST fg.regions (\rn => do setBitST inSt rn.term; forEachST rn.stmts (setBitST inSt))
    tryParams g inSt 0 rootR.args)
  where
    rewriteTailAccStmts : SwST s -> STBitSet s -> STNatMap s UOpId -> RegionId -> List UOpId -> ST s (List UOpId)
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

    tryParams : SwST s -> STBitSet s -> Nat -> List BlockArg -> ST s (Maybe (FnGraph, FnGraph, String))
    tryParams g inSt accIdx (a :: ps) =
      ifST (a.argTy /= TStr) (tryParams g inSt (S accIdx) ps) (do
        Just cats <- checkTailAccST g inSt accIdx a.argId | Nothing => tryParams g inSt (S accIdx) ps
        let swName = uniqueFnNameSet usedNames swIdx (fg.fnName ++ "__sw")
        nCap <- readSTRef g.nextId
        aliasMap <- newSTNatMap nCap
        let acc = { argTy := TBuilder, argMode := Owned } a
        forEachST fg.regions (\rn => do
          newStmts <- rewriteTailAccStmts g cats aliasMap rn.rgnId rn.stmts
          let body = if rn.rgnId == fg.root then { args $= setNth accIdx acc } rn else rn
          insertNatMap g.rgns rn.rgnId ({ stmts := newStmts } body))
        allN <- valuesNatMap g.nodes
        forEachST allN (\nd => do
          mapped@(Remapped src' _) <- remapSrcM (resolveSwAliasST nCap aliasMap) nd.src
          let changed = if isNamedCall OpTailCall fg.fnName nd
                           then retargetCall nd swName src'
                           else withNodeSrc nd mapped
          insertNatMap g.nodes nd.nodeId changed)
        cleanNodes <- valuesNatMap g.nodes
        cleanRgns  <- valuesNatMap g.rgns
        let sw = MkFnGraph swName TBuilder fg.root cleanNodes cleanRgns
        pure (Just (buildWrapper fg.fnName g.root.args swName (Just accIdx), sw, swName)))
    tryParams _ _ _ _ = pure Nothing

-- Pass 2: Self-recursive `SymStrConcat` lowering (`STIdTable` + `STWorklist VisitOnce`)

splitOnSelfST : STNatMap s UOpNode -> UOpId -> List UOpId -> ST s (Maybe (List UOpId, List UOpId))
splitOnSelfST nodes selfId srcs = go srcs [] where
  go : List UOpId -> List UOpId -> ST s (Maybe (List UOpId, List UOpId))
  go [] _ = pure Nothing
  go (x :: xs) preRev =
    ifST (x == selfId)
      (ifST (elem selfId xs) (pure Nothing) (do pre <- filterNonEmptyST nodes (reverse preRev); post <- filterNonEmptyST nodes xs; pure (Just (pre, post))))
      (go xs (x :: preRev))

-- Expand single-use pure `SymStrConcat` nodes in `sufBits` around the unique
-- occurrence of `selfId`. Since every node in `sufBits` depends on `selfId`,
-- encountering any `sufBits` node after `selfId` aborts in O(|tail| + |src|).
data SplitState = BeforeSelf (List UOpId) | AfterSelf (List UOpId) (List UOpId)

splitExpandedST : Nat -> STBitSet s -> STNatMap s UOpNode -> UOpId -> List UOpId ->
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
data ArmReturn = RetFromParent UOpId | RetInArm UOpId

record ArmPlan where
  constructor MkArmPlan
  arm    : RegionNode
  ret    : ArmReturn
  pre    : List UOpId
  post   : List UOpId
  didRec : Bool

-- Validated post-self switch tree: intermediate branches retire only dependent
-- `SymStrConcat` nodes; leaves carry checked rewrite plans.
data PostSwitchPlan
  = PostLeaf ArmPlan
  | PostBranch RegionNode (List UOpId) (List PostSwitchPlan)

-- The builder needs every prefix value before the recursive call. Enclosing
-- ancestor statements and earlier statements in this region already supplied
-- their results. Only evaluate a fresh scalar expression when its entire
-- operand closure is available at this point.
readyBeforeST : SwST s -> STNatMap s BlockArg -> STBitSet s -> STNatMap s Nat -> Nat -> List UOpId -> ST s Bool
readyBeforeST g args domStmts stmtIdx sp parts = do
  cap <- readSTRef g.nextId
  readyValuesST g.nodes args cap (\u => do
    inDom <- testBitST domStmts u
    ifST inDom (pure (Just True)) (map (map (< sp)) (lookupNatMap stmtIdx u))) parts

tryLowerSelfRec : CallPermissions -> Nat -> FnGraph -> Maybe (FnGraph, FnGraph, String)
tryLowerSelfRec usedNames swIdx fg0 = do
  rootR <- fastRootRegion fg0
  let origName = fg0.fnName; arity = length rootR.args
      swName = uniqueFnNameSet usedNames swIdx (origName ++ "__sw")
  if not (any (\nd => isNamedCall OpCall origName nd && length nd.src == arity) fg0.nodes) then Nothing
     else case runST (\s => do
            g <- loadSwST {s} fg0 rootR
            nCap <- readSTRef g.nextId; uses <- newSTIdTable nCap (the Nat 0); allN <- valuesNatMap g.nodes
            forEachST allN (\nd => forEachST nd.src (\u => modifyIdTable uses u S))
            bParam <- allocSwIdST g
            rootArgs <- argumentTableST nCap [rootR]
            insertNatMap g.rgns fg0.root ({ args $= (MkBlockArg bParam TBuilder Owned ::) } rootR)
            visited <- newSTBitSet g.rgnCap; domStmts <- newSTBitSet nCap; anyRecRef <- newSTRef False
            ok <- transformTree (S g.rgnCap) origName arity swName bParam nCap rootArgs uses visited domStmts anyRecRef g fg0.root
            allVisited <- ifST ok (allListST (\rn => testBitST visited rn.rgnId) fg0.regions) (pure False)
            anyRec <- readSTRef anyRecRef
            let True = ok && allVisited && anyRec | False => pure Nothing
            ns <- valuesNatMap g.nodes; rs <- valuesNatMap g.rgns
            pure (Just (MkFnGraph swName TBuilder fg0.root ns rs))) of
          Nothing => Nothing
          Just swRaw => let (swOpt, _) = dceAndCompactFn usedNames swRaw
                        in Just (buildWrapper origName rootR.args swName Nothing, swOpt, swName)
  where
    -- At most one recursive statement can be spliced. Keep its definition
    -- with its position while checking the rest of the unmodified spine.
    selfPosST : String -> Nat -> STNatMap s UOpNode -> Nat -> Maybe (Nat, UOpNode) ->
                List UOpId -> ST s (Maybe (Maybe (Nat, UOpNode)))
    selfPosST _ _ _ _ found [] = pure (Just found)
    selfPosST oN ar nodes idx found (u :: us) = do
      Just nd <- lookupNatMap nodes u | Nothing => pure Nothing
      let True = isNamedCall OpCall oN nd | False => selfPosST oN ar nodes (S idx) found us
      let True = isNothing found && length nd.src == ar | False => pure Nothing
      selfPosST oN ar nodes (S idx) (Just (idx, nd)) us

    rewritePostST : SwST s -> RegionId -> UOpId -> UOpId -> List UOpId -> UOpId -> List UOpId -> ST s (List UOpId)
    rewritePostST _ _ _ _ _ _ [] = pure []
    rewritePostST g rid selfId retV post termId (sid :: rest) =
      ifST (sid == retV && retV /= selfId)
        (ifST (not (null post))
          (do (_, chainIds) <- emitStrPutChainST g rid selfId post (Just sid)
              more <- rewritePostST g rid selfId retV post termId rest
              pure (chainIds ++ more))
          (do killSwNodeST g sid rid
              insertNatMap g.nodes termId (mkTermNode termId rid [selfId] InstReturn).node
              rewritePostST g rid selfId retV post termId rest))
        (map (sid ::) (rewritePostST g rid selfId retV post termId rest))

    -- Validate a post-self switch subtree before any graph mutation. Every
    -- intermediate branch may hold only dependent `SymStrConcat` nodes and a
    -- pre-self-ready scrutinee; every leaf must return through `selfId` once.
    planPostArmST : Nat -> String -> Nat -> RegionId -> Nat -> UOpId -> Nat ->
                    STNatMap s BlockArg -> STIdTable s Nat -> STBitSet s -> STBitSet s ->
                    STBitSet s -> STBitSet s -> STBitSet s -> STNatMap s Nat -> SwST s ->
                    RegionId -> ST s (Maybe PostSwitchPlan)
    planPostArmST Z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = pure Nothing
    planPostArmST (S k) oN ar parId sufDepth selfId sp rootArgs uses visited domStmts sufBits allowed seen stmtIdx g arId = do
      False <- testBitST visited arId | True => pure Nothing
      False <- testBitST seen arId | True => pure Nothing
      setBitST seen arId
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
              (pure (Just (RetFromParent retV, [retV])))
              (do Just rv <- lookupNatMap g.nodes retV | Nothing => pure Nothing
                  1 <- readIdTableOr uses retV 0 | _ => pure Nothing
                  let True = strConcat rv && rv.home == arId && elem retV armRgn.stmts | False => pure Nothing
                  pure (Just (RetInArm retV, rv.src)))) | Nothing => pure Nothing
          Just (pre, post) <- splitExpandedST (S sufDepth) sufBits g.nodes selfId rawSrcs | Nothing => pure Nothing
          True <- readyBeforeST g rootArgs domStmts stmtIdx sp pre | False => pure Nothing
          case armRet of
            RetFromParent _ => setBitST allowed armRgn.term
            RetInArm rvId   => setBitST allowed rvId
          pure (Just (PostLeaf (MkArmPlan armRgn armRet pre post (not (null pre) || not (null post)))))
        (InstSwitch subArms subDef, [subScrut]) => do
          let subTargets = nub (switchTargets subArms subDef)
          False <- pure (null subTargets) | True => pure Nothing
          True <- readyBeforeST g rootArgs domStmts stmtIdx sp [subScrut] | False => pure Nothing
          armTailOk <- allListST (\u => do
            Just nd <- lookupNatMap g.nodes u | Nothing => pure False
            dep <- anyInBitsST sufBits nd.src
            ifST (strConcat nd && dep) (setBitST sufBits u >> pure True) (pure False)) armRgn.stmts
          True <- pure armTailOk | False => pure Nothing
          Just subPlans <- mapStrictST (planPostArmST k oN ar arId (sufDepth + length armRgn.stmts) selfId sp rootArgs uses visited domStmts sufBits allowed seen stmtIdx g) subTargets
            | Nothing => pure Nothing
          pure (Just (PostBranch armRgn armRgn.stmts subPlans))
        _ => pure Nothing

    commitPostArmST : Nat -> String -> UOpId -> STBitSet s -> STRef s Bool -> SwST s -> UOpNode -> PostSwitchPlan -> ST s ()
    commitPostArmST Z _ _ _ _ _ _ _ = pure ()
    commitPostArmST (S _) swN bP visited anyRecRef g selfNd (PostLeaf plan) = do
      let arId = plan.arm.rgnId; termId = plan.arm.term; armSt = plan.arm.stmts
      setBitST visited arId
      whenST plan.didRec (writeSTRef anyRecRef True)
      (bIn, preIds) <- ifST (null plan.pre) (pure (bP, [])) (do
        (wId, ids) <- emitStrPutChainST g arId bP plan.pre Nothing; pure (wId, ids))
      let trailing = case plan.ret of
            RetFromParent _ => armSt
            RetInArm rvId   => filter (/= rvId) armSt
      ifST (null plan.post && null trailing)
        (do case plan.ret of
              RetFromParent _ => pure ()
              RetInArm rvId   => killSwNodeST g rvId arId
            insertNatMap g.nodes termId (mkTermNode termId arId (bIn :: selfNd.src) (InstTailCall swN)).node
            insertNatMap g.rgns arId ({ stmts := preIds } plan.arm))
        (do armSelfId <- addSwStmtST g TBuilder arId (bIn :: selfNd.src) (InstCall swN)
            case plan.ret of
              RetInArm rvId => do
                finalTail <- rewritePostST g arId armSelfId rvId plan.post termId armSt
                insertNatMap g.rgns arId ({ stmts := preIds ++ (armSelfId :: finalTail) } plan.arm)
              RetFromParent _ =>
                ifST (null plan.post)
                  (do insertNatMap g.nodes termId (mkTermNode termId arId [armSelfId] InstReturn).node
                      insertNatMap g.rgns arId ({ stmts := preIds ++ (armSelfId :: armSt) } plan.arm))
                  (do (lastPost, postIds) <- emitStrPutChainST g arId armSelfId plan.post Nothing
                      insertNatMap g.nodes termId (mkTermNode termId arId [lastPost] InstReturn).node
                      insertNatMap g.rgns arId ({ stmts := preIds ++ (armSelfId :: postIds ++ armSt) } plan.arm)))
    commitPostArmST (S k) swN bP visited anyRecRef g selfNd (PostBranch rgn killSt subPlans) = do
      setBitST visited rgn.rgnId
      forEachST killSt (\u => killSwNodeST g u rgn.rgnId)
      insertNatMap g.rgns rgn.rgnId ({ stmts := [] } rgn)
      forEachST subPlans (commitPostArmST k swN bP visited anyRecRef g selfNd)

    -- Distribute a self-call followed solely by dependent pure `SymStrConcat`s
    -- across an arbitrary-depth `InstSwitch` decision tree whose leaves all
    -- return through `selfId`. Every leaf runs the recursive call first (after
    -- ready prefix writes), preserving eager evaluation and effect order.
    transformSwitchSelfST : String -> Nat -> String -> UOpId -> Nat -> STNatMap s BlockArg -> STIdTable s Nat ->
                            STBitSet s -> STBitSet s -> STRef s Bool -> SwST s ->
                            RegionNode -> Nat -> UOpNode -> UOpNode -> List (Integer, RegionId) -> RegionId -> ST s Bool
    transformSwitchSelfST oN ar swN bP nCap rootArgs uses visited domStmts anyRecRef g rn sp selfNd tn arms def = do
      let rid = rn.rgnId; oldSt = rn.stmts; selfId = selfNd.nodeId
      let [scrut] = tn.src | _ => pure False
      let (beforeSp, _ :: tailSt) = splitAtN sp oldSt | (_, []) => pure False
      let targets = nub (switchTargets arms def)
      False <- pure (null targets) | True => pure False
      sufBits <- newSTBitSet nCap
      setBitST sufBits selfId
      tailOk <- allListST (\u => do
        Just nd <- lookupNatMap g.nodes u | Nothing => pure False
        dep <- anyInBitsST sufBits nd.src
        ifST (strConcat nd && dep) (setBitST sufBits u >> pure True) (pure False)) tailSt
      True <- pure tailOk | False => pure False
      stmtIdx <- newSTNatMap (length oldSt); iRef <- newSTRef (the Nat 0)
      forEachST oldSt (\u => do i <- readSTRef iRef; writeSTRef iRef (S i); insertNatMap stmtIdx u i)
      True <- readyBeforeST g rootArgs domStmts stmtIdx sp [scrut] | False => pure False
      allowed <- newSTBitSet nCap
      seen <- newSTBitSet g.rgnCap
      Just plans <- mapStrictST (planPostArmST (S g.rgnCap) oN ar rid (length tailSt) selfId sp rootArgs uses visited domStmts sufBits allowed seen stmtIdx g) targets
        | Nothing => pure False
      curNodes <- valuesNatMap g.nodes
      leakFree <- allListST (\nd => do
        isSuf <- testBitST sufBits nd.nodeId
        isOk  <- testBitST allowed nd.nodeId
        ifST (isSuf || isOk) (pure True) (map not (anyInBitsST sufBits nd.src))) curNodes
      True <- pure leakFree | False => pure False
      killSwNodeST g selfId rid
      forEachST tailSt (\u => killSwNodeST g u rid)
      insertNatMap g.rgns rid ({ stmts := beforeSp } rn)
      forEachST plans (commitPostArmST (S g.rgnCap) swN bP visited anyRecRef g selfNd)
      pure True

    transformTree : Nat -> String -> Nat -> String -> UOpId -> Nat -> STNatMap s BlockArg -> STIdTable s Nat ->
                    STBitSet s -> STBitSet s -> STRef s Bool -> SwST s -> RegionId -> ST s Bool
    transformTree Z _ _ _ _ _ _ _ _ _ _ _ _ = pure False
    transformTree (S fuel) oN ar swN bP nCap rootArgs uses visited domStmts anyRecRef g rid = do
      False <- testBitST visited rid | True => pure False
      setBitST visited rid
      Just rn <- lookupNatMap g.rgns rid | Nothing => pure False
      let oldSt = rn.stmts; termId = rn.term
      Just selfPos <- selfPosST oN ar g.nodes 0 Nothing oldSt | Nothing => pure False
      Just tn <- lookupNatMap g.nodes termId | Nothing => pure False
      case (tn.instr, selfPos) of
        (InstSwitch arms def, Nothing) => do
          forEachST oldSt (setBitST domStmts)
          ok <- allListST (transformTree fuel oN ar swN bP nCap rootArgs uses visited domStmts anyRecRef g) (nub (switchTargets arms def))
          forEachST oldSt (clearBitST domStmts)
          pure ok
        (InstSwitch arms def, Just (sp, selfNd)) =>
          transformSwitchSelfST oN ar swN bP nCap rootArgs uses visited domStmts anyRecRef g rn sp selfNd tn arms def
        (InstCrash _ _, Nothing) => pure True
        (InstCrash _ _, Just _)  => pure False
        (InstTailCall cn, Nothing) =>
          ifST (cn == oN)
            (ifST (length tn.src /= ar) (pure False) (do insertNatMap g.nodes termId (retargetCall tn swN (bP :: tn.src)); pure True))
            (do cId <- addSwStmtST g TStr rid tn.src (InstCall cn)
                bwId <- addSwStmtST g TBuilder rid [bP, cId] (InstExtCall (BuiltinCall SymStrPutS))
                insertNatMap g.nodes termId (mkTermNode termId rid [bwId] InstReturn).node
                insertNatMap g.rgns rid ({ stmts := oldSt ++ [cId, bwId] } rn); pure True)
        (InstTailCall _, Just _) => pure False
        (InstReturn, Nothing) => do
          let [retV] = tn.src | _ => pure False
          emp <- isEmptyStrST g.nodes retV
          ifST emp (do insertNatMap g.nodes termId (mkTermNode termId rid [bP] InstReturn).node; pure True) (do
            rv <- lookupNatMap g.nodes retV
            uCnt <- readIdTableOr uses retV 0
            ifST (maybe False (\n => strConcat n && n.home == rid && uCnt == 1) rv)
              (do Just cat <- pure rv | Nothing => pure False
                  cl <- filterNonEmptyST g.nodes cat.src
                  ifST (null cl)
                    (do killSwNodeST g retV rid
                        insertNatMap g.nodes termId (mkTermNode termId rid [bP] InstReturn).node
                        insertNatMap g.rgns rid ({ stmts := spliceStmt retV [] oldSt } rn); pure True)
                    (do (_, chainIds) <- emitStrPutChainST g rid bP cl (Just retV)
                        insertNatMap g.rgns rid ({ stmts := spliceStmt retV chainIds oldSt } rn); pure True))
              (do bwId <- addSwStmtST g TBuilder rid [bP, retV] (InstExtCall (BuiltinCall SymStrPutS))
                  insertNatMap g.nodes termId (mkTermNode termId rid [bwId] InstReturn).node; insertNatMap g.rgns rid ({ stmts := oldSt ++ [bwId] } rn); pure True))
        (InstReturn, Just (sp, selfNd)) => do
          let [retV] = tn.src | _ => pure False
          let selfId = selfNd.nodeId
          1 <- readIdTableOr uses selfId 0 | _ => pure False
          stmtIdx <- newSTNatMap (length oldSt); iRef <- newSTRef (the Nat 0)
          forEachST oldSt (\u => do i <- readSTRef iRef; writeSTRef iRef (S i); insertNatMap stmtIdx u i)
          Just (pre, post, didRec) <-
            (ifST (retV == selfId) (pure (Just (the (List UOpId) [], the (List UOpId) [], False))) (do
              Just rv <- lookupNatMap g.nodes retV | Nothing => pure Nothing
              1 <- readIdTableOr uses retV 0 | _ => pure Nothing
              let True = strConcat rv && rv.home == rid | False => pure Nothing
              Just cPos <- lookupNatMap stmtIdx retV | Nothing => pure Nothing
              let True = cPos > sp | False => pure Nothing
              Just (pre, post) <- splitOnSelfST g.nodes selfId rv.src | Nothing => pure Nothing
              pure (Just (pre, post, not (null pre) || not (null post))))) | Nothing => pure False
          True <- readyBeforeST g rootArgs domStmts stmtIdx sp pre | False => pure False
          whenST didRec (writeSTRef anyRecRef True)
          let (beforeSp, _ :: remSt) = splitAtN sp oldSt | (_, []) => pure False
          (bIn, newStPre) <- ifST (null pre) (pure (bP, beforeSp)) (do
            (wId, preIds) <- emitStrPutChainST g rid bP pre Nothing; pure (wId, beforeSp ++ preIds))
          let trailing = filter (/= retV) remSt
          ifST (null post && null trailing)
            (do killSwNodeST g selfId rid; whenST (retV /= selfId) (killSwNodeST g retV rid)
                insertNatMap g.nodes termId (mkTermNode termId rid (bIn :: selfNd.src) (InstTailCall swN)).node
                insertNatMap g.rgns rid ({ stmts := newStPre } rn); pure True)
            (do insertNatMap g.nodes selfId (mkStmtNode selfNd.nodeId TBuilder selfNd.home (bIn :: selfNd.src) (InstCall swN)).node
                finalTail <- rewritePostST g rid selfId retV post termId remSt
                insertNatMap g.rgns rid ({ stmts := newStPre ++ (selfId :: finalTail) } rn); pure True)
        _ => pure False

-- Module entry point

public export
lowerStringWritersWithStats : UIRModule -> (UIRModule, StrWriterStats)
lowerStringWritersWithStats mod =
  let (_, _, rewRev, addRev, st) = foldl step (callPermissions mod.fns, length mod.fns, [], [], MkStrWriterStats 0 0) mod.fns
  in ({ fns := reverse rewRev ++ reverse addRev } mod, st)
  where
    State : Type
    State = (CallPermissions, Nat, List FnGraph, List FnGraph, StrWriterStats)

    step : State -> FnGraph -> State
    step (used, idx, rew, add, st) fg =
      if not (isSimpleSwitchTree fg) then keep else case tryLowerTailAcc used idx fg of
        Just (w, sw, swN) => (reserveWorker swN used, S idx, w :: rew, sw :: add, { tailAccLowered $= S } st)
        Nothing => case tryLowerSelfRec used idx fg of
          Just (w, sw, swN) => (reserveWorker swN used, S idx, w :: rew, sw :: add, { selfRecLowered $= S } st)
          Nothing => keep
      where
        keep : State
        keep = (used, idx, fg :: rew, add, st)

public export lowerStringWriters : UIRModule -> UIRModule; lowerStringWriters = Builtin.fst . lowerStringWritersWithStats
