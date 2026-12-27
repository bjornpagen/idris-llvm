-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| String-writer lowering transforms tail-recursive `TStr` accumulators and
||| direct self-recursive `SymStrConcat` builders into linear `TBuilder` workers.
module UOp.Pass.StrWriter

import Data.List
import Data.Maybe
import Data.SortedSet
import Linear.ST
import UOp.Arena
import UOp.Effects
import UOp.ExtSym
import UOp.Op
import UOp.Pass
import UOp.Pass.Dce
import UOp.Pass.InlineCaf
import UOp.Pass.InlineGraph
import UOp.Pass.InlineUtil
import UOp.Pass.OptNotes
import UOp.Pass.Rewrite
import UOp.Pass.STTables
import UOp.Pass.Zone
import UOp.TargetProofs
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

public export
record StrWriterStats where
  constructor MkStrWriterStats
  tailAccLowered, selfRecLowered : Nat

public export Eq StrWriterStats where a == b = a.tailAccLowered == b.tailAccLowered && a.selfRecLowered == b.selfRecLowered
public export Show StrWriterStats where show s = "strWriter(tailAcc=" ++ show s.tailAccLowered ++ ",selfRec=" ++ show s.selfRecLowered ++ ")"

public export
record WriterEvidence where
  constructor MkWriterEvidence
  wrapperFn, workerFn : FnId
  isTailAcc : Bool

record SwST (0 s : Type) where
  constructor MkSwST
  self : FnId; root : RegionNode
  nextId : STRef s (Bound Definitions); rgnCap : Bound Regions
  nodes : STMap UOpId s UOpNode; rgns : STMap RegionId s RegionNode

loadSwST : FnGraph -> RegionNode -> ST s (SwST s)
loadSwST fg root = do
  let nCap = definitionCapacity fg
  nodes <- loadNodeTblST fg.nodes; rgns <- loadRgnTblST fg.regions; nextRef <- newSTRef nCap
  pure (MkSwST fg.fnId root nextRef (regionCapacity fg) nodes rgns)

addSwStmtST : SwST s -> (ty : Ty) -> RegionId -> (xs : List UOpId) -> (ins : Instruction) ->
              {auto 0 ok : opRole (instructionOp ins) = RoleStmt} ->
              {auto 0 arity : Fits ins xs} -> {auto 0 result : Concludes ins ty} -> ST s UOpId
addSwStmtST g ty home src ins {ok} = do
  nid <- allotST g.nextId
  insertNatMap g.nodes nid (mkStmtNode nid ty home src ins {ok}).node
  pure nid

killSwNodeST : SwST s -> UOpId -> RegionId -> ST s ()
killSwNodeST g uid home = insertNatMap g.nodes uid (mkUnitTombstoneNode uid home)

filterNonEmptyST : STMap UOpId s UOpNode -> List UOpId -> ST s (List UOpId)
filterNonEmptyST nodes = filterListST (\uid =>
  map (\m => case m of Just nd => nd.instr /= InstConst (CStr ""); Nothing => True) (lookupNatMap nodes uid))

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

calls : Op -> FnId -> UOpNode -> Bool
calls op fn nd = nd.op == op && maybe False ((== fn) . (.callee)) (directCall nd)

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

checkTailAccST : SwST s -> List UOpNode -> Nat -> UOpId -> ST s (Maybe (STSet UOpId s))
checkTailAccST g outside accIdx accId = do
  chain <- newSTBitSet !(readSTRef g.nextId); setBitST chain accId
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
tryLowerTailAcc writer label rootR fg = runST (\s => do
  g <- loadSwST {s} fg rootR; nCap <- readSTRef g.nextId
  inSt <- newSTBitSet nCap
  forEachST fg.regions (\rn => setBitST inSt rn.term >> forEachST rn.stmts (setBitST inSt))
  outside <- filterListST (map not . testBitST inSt . (.nodeId)) fg.nodes
  tryParams g outside 0 rootR.args)
  where
    rwStmts : SwST s -> STSet UOpId s -> STMap UOpId s UOpId -> RegionId -> List UOpId -> ST s (List UOpId)
    rwStmts _ _ _ _ [] = pure []
    rwStmts g cats aliasMap rid (sid :: rest) = do
      ifST !(testBitST cats sid)
        (do Just nd <- lookupNatMap g.nodes sid | Nothing => rwStmts g cats aliasMap rid rest
            case nd.src of
              (bIn0 :: parts) => do
                bIn <- lookupNatMapOr aliasMap bIn0 bIn0
                cl <- filterNonEmptyST g.nodes parts
                ifST (null cl)
                  (killSwNodeST g sid rid >> insertNatMap aliasMap sid bIn >> rwStmts g cats aliasMap rid rest)
                  (do (_, ids) <- emitStrPutChainST g rid bIn cl (Just sid)
                      map (ids ++) (rwStmts g cats aliasMap rid rest))
              [] => map (sid ::) (rwStmts g cats aliasMap rid rest))
        (map (sid ::) (rwStmts g cats aliasMap rid rest))
    tryParams : SwST s -> List UOpNode -> Nat -> List BlockArg -> ST s (Maybe (FnGraph, FnGraph))
    tryParams g outside accIdx (a :: ps) =
      ifST (a.argTy /= TStr) (tryParams g outside (S accIdx) ps) $ do
        Just cats <- checkTailAccST g outside accIdx a.argId | Nothing => tryParams g outside (S accIdx) ps
        nCap <- readSTRef g.nextId
        aliasMap <- newSTNatMap nCap
        vis <- newSTBitSet nCap
        let acc = { argTy := TBuilder, argMode := Owned } a
            resolveSrc : (xs : List UOpId) -> ST s (Maybe (Remap xs))
            resolveSrc [] = pure (Just (sameSrc []))
            resolveSrc (x :: xs) = do
              Just rx <- resolveSubstCapST nCap aliasMap vis (const (pure True)) x | Nothing => pure Nothing
              Just (Remapped rxs same) <- resolveSrc xs | Nothing => pure Nothing
              pure (Just (Remapped (rx :: rxs) (cong S same)))
        forEachST fg.regions (\rn => do
          newStmts <- rwStmts g cats aliasMap rn.rgnId rn.stmts
          let body = if rn.rgnId == fg.root then { args $= setNth accIdx acc } rn else rn
          insertNatMap g.rgns rn.rgnId ({ stmts := newStmts } body))
        mNodes <- mapStrictST (\nd => do
          Just mapped@(Remapped src' _) <- resolveSrc nd.src | Nothing => pure Nothing
          pure (Just (if calls OpTailCall fg.fnId nd then retargetCall nd writer src' else withNodeSrc nd mapped))) !(valuesNatMap g.nodes)
        Just cleanNodes <- pure mNodes | Nothing => tryParams g outside (S accIdx) ps
        cleanRgns <- valuesNatMap g.rgns
        pure (Just (buildWrapper fg g.root.args writer (Just accIdx), MkFnGraph writer label TBuilder fg.root cleanNodes cleanRgns))
    tryParams _ _ _ _ = pure Nothing

-- Direct self-recursive `SymStrConcat` lowering (speculative nested switch distribution removed).
tryLowerSelfRec : FnId -> String -> RegionNode -> Nat -> FnGraph -> Maybe (FnGraph, FnGraph)
tryLowerSelfRec writer label rootR arity fg0 = runST (\s => do
  g <- loadSwST {s} fg0 rootR; nCap <- readSTRef g.nextId
  uses <- newSTIdTable nCap (the Nat 0)
  forEachST fg0.nodes (\nd => forEachST nd.src (\u => modifyIdTable uses u S))
  bParam <- allotST g.nextId; rootArgs <- argumentTableST nCap [rootR]
  insertNatMap g.rgns fg0.root ({ args $= (MkBlockArg bParam TBuilder Owned ::) } rootR)
  visited <- newSTBitSet g.rgnCap; ready <- newSTNatMap nCap; anyRecRef <- newSTRef False
  True <- walk (S g.rgnCap.size) rootArgs uses visited ready anyRecRef g bParam nCap fg0.root | False => pure Nothing
  True <- readSTRef anyRecRef | False => pure Nothing
  True <- allListST (\rn => testBitST visited rn.rgnId) fg0.regions | False => pure Nothing
  ns <- valuesNatMap g.nodes; rs <- valuesNatMap g.rgns
  pure (Just (buildWrapper fg0 rootR.args writer Nothing, MkFnGraph writer label TBuilder fg0.root ns rs)))
  where
    selfPosST : STMap UOpId s UOpNode -> Nat -> Maybe (Nat, UOpNode) -> List UOpId -> ST s (Maybe (Maybe (Nat, UOpNode)))
    selfPosST _ _ found [] = pure (Just found)
    selfPosST nodes idx found (u :: us) = do
      Just nd <- lookupNatMap nodes u | Nothing => pure Nothing
      ifST (calls OpCall fg0.fnId nd)
        (ifST (isNothing found && length nd.src == arity) (selfPosST nodes (S idx) (Just (idx, nd)) us) (pure Nothing))
        (selfPosST nodes (S idx) found us)

    rewritePost : SwST s -> RegionId -> UOpId -> UOpId -> List UOpId -> UOpId -> List UOpId -> ST s (List UOpId)
    rewritePost g rid builder retV post termId stmts =
      ifST (builder == retV) (pure stmts) $ do
        (_, ids) <- emitStrPutChainST g rid builder post (Just retV)
        whenST (null ids) (killSwNodeST g retV rid >> insertNatMap g.nodes termId (mkTermNode termId rid [builder] InstReturn).node)
        pure (spliceStmt retV ids stmts)

    walk : Nat -> STMap UOpId s BlockArg -> STIdTable UOpId s Nat -> STSet RegionId s ->
           STMap UOpId s Bool -> STRef s Bool -> SwST s -> UOpId -> Bound Definitions -> RegionId -> ST s Bool
    walk Z _ _ _ _ _ _ _ _ _ = pure False
    walk (S fuel) rootArgs uses visited ready anyRecRef g bP nCap rid = do
      False <- testBitST visited rid | True => pure False
      setBitST visited rid
      Just rn <- lookupNatMap g.rgns rid | Nothing => pure False
      Just selfPos <- selfPosST g.nodes 0 Nothing rn.stmts | Nothing => pure False
      Just tn <- lookupNatMap g.nodes rn.term | Nothing => pure False
      let oldSt = rn.stmts; termId = rn.term
      whenST (isJust selfPos) $ ignore (foldListST (\i, u => insertNatMap ready u (maybe True (\p => i < fst p) selfPos) >> pure (S i)) 0 oldSt)
      ok <- case (tn.instr, selfPos) of
        (InstSwitch arms def, Nothing) => allListST (walk fuel rootArgs uses visited ready anyRecRef g bP nCap) (switchTargets arms def)
        (InstCrash _ _, Nothing) => pure True
        (InstTailCall cn, Nothing) =>
          ifST (cn == fg0.fnId)
            (ifST (length tn.src /= arity) (pure False) (insertNatMap g.nodes termId (retargetCall tn writer (bP :: tn.src)) >> pure True))
            (do cId <- addSwStmtST g TStr rid tn.src (InstCall cn)
                out <- addSwStmtST g TBuilder rid [bP, cId] (InstExtCall (BuiltinCall SymStrPutS))
                insertNatMap g.nodes termId (mkTermNode termId rid [out] InstReturn).node
                insertNatMap g.rgns rid ({ stmts := oldSt ++ [cId, out] } rn)
                pure True)
        (InstReturn, Nothing) => do
          let [retV] = tn.src | _ => pure False
          rv <- lookupNatMap g.nodes retV; uCnt <- readIdTable uses retV
          case rv of
            Just n => ifST (n.instr == InstConst (CStr ""))
              (insertNatMap g.nodes termId (mkTermNode termId rid [bP] InstReturn).node)
              (ifST (strConcat n && n.home == rid && uCnt == Just 1)
                (do pieces <- filterNonEmptyST g.nodes n.src
                    stmts <- rewritePost g rid bP retV pieces termId oldSt
                    insertNatMap g.rgns rid ({ stmts := stmts } rn))
                (do out <- addSwStmtST g TBuilder rid [bP, retV] (InstExtCall (BuiltinCall SymStrPutS))
                    insertNatMap g.nodes termId (mkTermNode termId rid [out] InstReturn).node
                    insertNatMap g.rgns rid ({ stmts := oldSt ++ [out] } rn)))
            Nothing => do
              out <- addSwStmtST g TBuilder rid [bP, retV] (InstExtCall (BuiltinCall SymStrPutS))
              insertNatMap g.nodes termId (mkTermNode termId rid [out] InstReturn).node
              insertNatMap g.rgns rid ({ stmts := oldSt ++ [out] } rn)
          pure True
        (InstReturn, Just (sp, selfNd)) => do
          let [retV] = tn.src | _ => pure False
              selfId = selfNd.nodeId
          Just 1 <- readIdTable uses selfId | _ => pure False
          Just (pre, post) <- ifST (retV == selfId) (pure (Just (the (List UOpId) [], the (List UOpId) []))) (do
            Just rv <- lookupNatMap g.nodes retV | Nothing => pure Nothing
            Just 1 <- readIdTable uses retV | _ => pure Nothing
            let True = strConcat rv && rv.home == rid | False => pure Nothing
            Just False <- lookupNatMap ready retV | _ => pure Nothing
            let (xs, _ :: ys) = break (== selfId) rv.src | _ => pure Nothing
            pure (Just (!(filterNonEmptyST g.nodes xs), !(filterNonEmptyST g.nodes ys)))) | Nothing => pure False
          True <- readyValuesST g.nodes rootArgs !(readSTRef g.nextId) (lookupNatMap ready) pre | False => pure False
          unlessST (null pre && null post) (writeSTRef anyRecRef True)
          let (beforeSp, _ :: remSt) = splitAtN sp oldSt | (_, []) => pure False
          (bIn, newStPre) <- ifST (null pre) (pure (bP, beforeSp)) (do
            (wId, preIds) <- emitStrPutChainST g rid bP pre Nothing; pure (wId, beforeSp ++ preIds))
          ifST (null post && allList (== retV) remSt)
            (do killSwNodeST g selfId rid; whenST (retV /= selfId) (killSwNodeST g retV rid)
                insertNatMap g.nodes termId (mkTermNode termId rid (bIn :: selfNd.src) (InstTailCall writer)).node
                insertNatMap g.rgns rid ({ stmts := newStPre } rn); pure True)
            (do insertNatMap g.nodes selfId (mkStmtNode selfNd.nodeId TBuilder selfNd.home (bIn :: selfNd.src) (InstCall writer)).node
                finalTail <- rewritePost g rid selfId retV post termId remSt
                insertNatMap g.rgns rid ({ stmts := newStPre ++ (selfId :: finalTail) } rn); pure True)
        _ => pure False
      whenST (isJust selfPos) (forEachST oldSt (deleteNatMap ready))
      pure ok

export
data Written : (0 hw : HwTarget) -> (0 cfg : OptNotesConfig) -> (0 input : UIRModule) -> Type where
  Writers : UIRModule -> StrWriterStats -> Written hw cfg input

export (.written) : Written hw cfg input -> UIRModule
(.written) (Writers m _) = m
export (.writerStats) : Written hw cfg input -> StrWriterStats
(.writerStats) (Writers _ stats) = stats

export
(.writerDeltas) : Written hw cfg input -> EditDeltas
(.writerDeltas) w =
  let s = w.writerStats
      n = s.tailAccLowered + s.selfRecLowered
  in MkEditDeltas 0 0 0 0 0 n 0 0 n

export
lowerStringWriters : (0 src : SourceGraph hw imports) -> (prior : Memoized hw cfg input) ->
                     (0 linked : LinkedProof PhPostArrays imports prior.memoized) ->
                     Change {a=Written hw cfg input} src Nothing Nothing PhPostArrays PhPostArrays prior.memoized (.written)
lowerStringWriters src prior linked = runST (\s => do
  let m = prior.memoized
  names <- newSTRef {s} (the (Maybe (SortedSet String)) Nothing)
  facts <- newSTRef (the (Maybe (CallPermissions Discard)) Nothing)
  state <- newSTRef (m.nextFn, the (List FnGraph) [], MkStrWriterStats 0 0)
  let cached : STRef s (Maybe a) -> Lazy a -> ST s a
      cached ref make = case !(readSTRef ref) of
        Just v => pure v
        Nothing => let v = force make in writeSTRef ref (Just v) >> pure v
  bodies <- mapListST (\fg => do
    Just job <- pure (writerFor fg) | Nothing => pure fg
    (end, added, stats) <- readSTRef state
    used <- cached names (moduleLabels m)
    let (writer, next) = allot end
        label = freshLabel used (fg.fnName ++ "__sw")
        result = case job of Accumulator r => tryLowerTailAcc writer label r fg; Recursive r ar => tryLowerSelfRec writer label r ar fg
    Just (wrapper, sw) <- pure result | Nothing => pure fg
    (worker, counts) <- case job of
      Accumulator _ => pure (sw, { tailAccLowered $= S } stats)
      Recursive _ _ => do
        permit <- cached facts (callPermissions m)
        pure (fst (dceAndCompact permit sw), { selfRecLowered $= S } stats)
    writeSTRef names (Just (insert label used))
    writeSTRef state (next, worker :: added, counts)
    pure wrapper) m.fns
  (end, added, stats) <- readSTRef state
  pure $ case added of
    [] => Revised (Writers m stats) (unchanged linked)
    _  => Revised (Writers ({ nextFn := end, fns := bodies ++ reverse added } m) stats))
