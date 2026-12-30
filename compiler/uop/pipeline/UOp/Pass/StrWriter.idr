-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| String-writer lowering transforms tail-recursive `TStr` accumulators and
||| direct self-recursive `SymStrConcat` builders into linear `TBuilder` workers.
module UOp.Pass.StrWriter

import Data.List
import Data.Maybe
import Data.SortedSet
import Data.SortedMap as SM
import UOp.Pass.STTables
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Body
import UOp.Pass.Dce
import UOp.Pass.Graph
import UOp.Pass.Rewrite.Body
import UOp.Pass.Tail.Loop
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

filterNonEmptyST : STMap UOpId s UOpNode -> List UOpId -> ST s (List UOpId)
filterNonEmptyST nodes = filterListST (\uid =>
  map (\m => case m of Just nd => nd.instr /= InstConst (CStr ""); Nothing => True) (lookupNatMap nodes uid))

emitStrPutChainST : STFnArena s -> RegionId -> UOpId -> List UOpId -> Maybe UOpId -> ST s (UOpId, List UOpId)
emitStrPutChainST _ _ bIn [] _ = pure (bIn, [])
emitStrPutChainST g rid bIn [p] (Just uid) = do
  putNodeST g (mkStmtNode uid TBuilder rid [bIn, p] (InstExtCall (BuiltinCall SymStrPutS))).node
  pure (uid, [uid])
emitStrPutChainST g rid bIn (p :: ps) mReuse = do
  nid <- appendFreshStmtST g TBuilder rid [bIn, p] (InstExtCall (BuiltinCall SymStrPutS))
  (lastId, restIds) <- emitStrPutChainST g rid nid ps mReuse
  pure (lastId, nid :: restIds)

calls : Op -> FnId -> UOpNode -> Bool
calls op fn nd = nd.op == op && maybe False ((== fn) . (.callee)) (directCall nd)

data Writer = Accumulator RegionNode | Recursive RegionNode Nat

-- A lifted leaf receives its explicit arguments before its captures.
-- Keep the concatenation order and the slots it leaves unused.
data TextLeaf = OpaqueCall | ForwardText | AppendText | Project (List Nat) (List Nat)

textLeaf : FnGraph -> TextLeaf
textLeaf fg = case fg.regions of
  [r] => if fg.retTy == TStr && null r.decls &&
            allList (\p => p.argMode /= Unique && not (isStrictlyLinearTy p.argTy)) r.args
    then case fg.nodes of
      [ret] => if null r.stmts && length r.args == 1 && returns r ret (map argId r.args)
                  then ForwardText else OpaqueCall
      [a, b] => if strConcat a then exact r a b else exact r b a
      _ => OpaqueCall
    else OpaqueCall
  _ => OpaqueCall
  where
    returns : RegionNode -> UOpNode -> List UOpId -> Bool
    returns r ret xs = r.term == ret.nodeId && ret.instr == InstReturn && ret.src == xs
    exact : RegionNode -> UOpNode -> UOpNode -> TextLeaf
    exact r cat ret = case cat.src of
      (_ :: _ :: _) =>
        if r.stmts /= [cat.nodeId] || not (strConcat cat && returns r ret [cat.nodeId]) then OpaqueCall
        else if cat.src == map argId r.args then AppendText
        else let slots = indexFrom 0 r.args
                 str = SM.fromList (map (\(i, p) => (p.argId, i)) (filter ((== TStr) . argTy . snd) slots))
                 live = Data.SortedSet.fromList cat.src
             in case traverse (flip SM.lookup str) cat.src of
                  Just order => Project order (map fst (filter (not . flip contains live . argId . snd) slots))
                  Nothing => OpaqueCall
      _ => OpaqueCall

pieceOp : FnFacts TextLeaf -> UOpNode -> TextLeaf
pieceOp leaves n = case n.instr of
  InstCall f => factAt leaves f
  InstTailCall f => factAt leaves f
  _ => if strConcat n then AppendText else OpaqueCall

writerFor : FnGraph -> Maybe Writer
writerFor fg = do
  let True = fg.retTy == TStr | False => Nothing
  root <- fastRootRegion fg
  let True = allList (\rn => rn.rgnId == fg.root || rn.kind == RgnJoin ||
                      (rn.kind == RgnSwitchArm && null rn.args)) fg.regions | False => Nothing
  scan root (length root.args) False False False fg.nodes
  where
    scan : RegionNode -> Nat -> Bool -> Bool -> Bool -> List UOpNode -> Maybe Writer
    scan r ar direct valid tail [] =
      if tail && not direct then Just (Accumulator r)
      else if valid then Just (Recursive r ar) else Nothing
    scan r ar direct valid tail (nd :: ns) = case nd.instr of
      InstCall f => let self = f == fg.fnId in
        scan r ar (direct || self) (valid || (self && length nd.src == ar)) tail ns
      InstTailCall f => scan r ar direct valid (tail || f == fg.fnId) ns
      _ => if elem nd.op [OpConst, OpAlu, OpCast, OpWhere, OpSwitch, OpJump, OpReturn, OpGuard, OpCrash,
                          OpCon, OpField, OpTag, OpExtCall, OpMemoForce, OpArrayIndex, OpArrayView]
             then scan r ar direct valid tail ns else Nothing

buildWrapper : FnGraph -> List BlockArg -> FnId -> Maybe Nat -> FnGraph
buildWrapper fg params writer accIdx =
  let pIds = map argId params
      (b0Id, afterB0) = allot (spanning (.argId) emptyBound params)
      b0 = (mkStmtNode b0Id TBuilder rootId [] (InstAlloc AllocBuilder)).node
      (args, start, afterStart) = case accIdx >>= (\ai => map (ai,) (listNth ai pIds)) of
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

checkTailAccST : FnFacts TextLeaf -> STFnArena s -> RegionNode -> List UOpNode -> Nat -> UOpId -> ST s (Maybe (STSet UOpId s))
checkTailAccST appends g rootR outside accIdx accId = do
  rgnCap <- readSTRef g.nextRgn
  chain <- newSTBitSet !(readSTRef g.nextNode); setBitST chain accId
  incoming <- newSTTable rgnCap
  insertST incoming rootR.rgnId accId
  let append : UOpNode -> Bool
      append n = case pieceOp appends n of AppendText => True; _ => False
      advance : UOpId -> List UOpId -> ST s (Maybe UOpId)
      advance cur [] = pure (Just cur)
      advance cur (u :: us) = do
        Just nd <- lookupNodeST g u | Nothing => pure Nothing
        let follows = append nd && head' nd.src == Just cur
        False <- anyListST (testBitST chain) (if follows then drop 1 nd.src else nd.src) | True => pure Nothing
        whenST follows (setBitST chain u)
        advance (if follows then u else cur) us
      forwards : UOpId -> Nat -> List BlockArg -> List UOpId -> ST s Bool
      forwards _ _ [] [] = pure True
      forwards cur i (_ :: ps) (u :: us) = do
        True <- ifST (i == accIdx) (pure (u == cur)) (map not (testBitST chain u)) | False => pure False
        forwards cur (S i) ps us
      forwards _ _ _ _ = pure False
      -- Enter a region once. A shared join can capture the same current
      -- accumulator on every edge, never a branch-local replacement.
      arrive : UOpId -> List RegionId -> List RegionId -> ST s (Maybe (List RegionId))
      arrive _ [] todo = pure (Just todo)
      arrive cur (r :: rs) todo = case !(lookupST incoming r) of
        Just v => ifST (v == cur) (arrive cur rs todo) (pure Nothing)
        Nothing => insertST incoming r cur >> arrive cur rs (r :: todo)
      walk : Nat -> Bool -> List RegionId -> ST s Bool
      walk _ found [] = pure found
      walk Z _ (_ :: _) = pure False
      walk (S k) found (rid :: todo) = do
        Just start <- lookupST incoming rid | Nothing => pure False
        Just rn <- lookupRegionST g rid | Nothing => pure False
        Just cur <- advance start rn.stmts | Nothing => pure False
        Just tn <- lookupNodeST g rn.term | Nothing => pure False
        let seen = found || cur /= start
        case tn.instr of
          InstReturn => ifST (tn.src == [cur]) (walk k seen todo) (pure False)
          InstTailCall fn => do
            True <- forwards cur 0 rootR.args tn.src | False => pure False
            ifST (fn == g.fnId) (walk k seen todo) (pure False)
          _ => do
            False <- anyListST (testBitST chain) tn.src | True => pure False
            Just next <- case tn.instr of
              InstSwitch arms def => arrive cur (switchTargets arms def) todo
              InstJump j => arrive cur [j] todo
              InstCrash _ _ => pure (Just todo)
              _ => pure Nothing
              | Nothing => pure False
            walk k seen next
  True <- walk rgnCap.size False [rootR.rgnId] | False => pure Nothing
  True <- allListST (containsST incoming . (.rgnId)) !(valuesNatMap g.rgnMap) | False => pure Nothing
  False <- anyListST (anyListST (testBitST chain) . (.src)) outside | True => pure Nothing
  pure (Just chain)

tryLowerTailAcc : FnFacts TextLeaf -> FnId -> String -> RegionNode -> FnGraph -> Maybe (FnGraph, FnGraph)
tryLowerTailAcc appends writer label rootR fg = runST (\s => do
  g <- loadFnArenaST {s} fg; nCap <- readSTRef g.nextNode
  inSt <- newSTBitSet nCap
  forEachST fg.regions (\rn => setBitST inSt rn.term >> forEachST rn.stmts (setBitST inSt))
  outside <- filterListST (map not . testBitST inSt . (.nodeId)) fg.nodes
  tryParams g outside 0 rootR.args)
  where
    rwStmts : STFnArena s -> STSet UOpId s -> STMap UOpId s UOpId -> RegionId -> List SpineItem -> ST s (List SpineItem)
    rwStmts _ _ _ _ [] = pure []
    rwStmts g cats aliasMap rid (Declare j :: rest) =
      map (Declare j ::) (rwStmts g cats aliasMap rid rest)
    rwStmts g cats aliasMap rid (Execute sid :: rest) = do
      ifST !(testBitST cats sid)
        (do Just nd <- lookupNodeST g sid | Nothing => rwStmts g cats aliasMap rid rest
            case nd.src of
              (bIn0 :: parts) => do
                bIn <- lookupNatMapOr aliasMap bIn0 bIn0
                cl <- filterNonEmptyST g.nodeMap parts
                ifST (null cl)
                  (putNodeST g (mkUnitTombstoneNode sid rid) >> insertNatMap aliasMap sid bIn >> rwStmts g cats aliasMap rid rest)
                  (do (_, ids) <- emitStrPutChainST g rid bIn cl (Just sid)
                      map (map Execute ids ++) (rwStmts g cats aliasMap rid rest))
              [] => map (Execute sid ::) (rwStmts g cats aliasMap rid rest))
        (map (Execute sid ::) (rwStmts g cats aliasMap rid rest))
    tryParams : STFnArena s -> List UOpNode -> Nat -> List BlockArg -> ST s (Maybe (FnGraph, FnGraph))
    tryParams g outside accIdx (a :: ps) =
      ifST (a.argTy /= TStr || a.argMode == Unique) (tryParams g outside (S accIdx) ps) $ do
        Just cats <- checkTailAccST appends g rootR outside accIdx a.argId | Nothing => tryParams g outside (S accIdx) ps
        nCap <- readSTRef g.nextNode
        aliasMap <- newSTNatMap nCap
        let acc = { argTy := TBuilder, argMode := Owned } a
        True <- allListST (\rn => do
          let Right items = orderedSpine rn | Left _ => pure False
          newStmts <- rwStmts g cats aliasMap rn.rgnId items
          let body = if rn.rgnId == fg.root then { args $= setNth accIdx acc } rn else rn
          putRegionST g (withSpine body newStmts)
          pure True) fg.regions | False => pure Nothing
        nCap' <- readSTRef g.nextNode
        vis <- newSTBitSet nCap'
        frozen <- freezeFnArenaST g
        mNodes <- mapStrictST (\nd => do
          Right mapped@(Remapped src' _) <- resolveRemapCapST nCap' aliasMap vis (const (pure True)) nd.src | Left _ => pure Nothing
          pure (Just (if calls OpTailCall fg.fnId nd then retargetCall nd writer src' else withNodeSrc nd mapped))) frozen.nodes
        Just cleanNodes <- pure mNodes | Nothing => pure Nothing
        pure (Just (buildWrapper fg rootR.args writer (Just accIdx), MkFnGraph writer label TBuilder fg.root cleanNodes frozen.regions))
    tryParams _ _ _ _ = pure Nothing

-- A use in each alternative counts once along a path. The suffix is
-- stored in reverse so extending either end shares the existing pieces.
data WriterFact = BeforeCall | AroundCall (List UOpId) (List UOpId)

tryLowerSelfRec : {0 s : Type} -> (FnId -> ST s Bool) -> FnFacts TextLeaf ->
                  FnId -> String -> RegionNode -> Nat -> FnGraph -> ST s (Maybe (FnGraph, FnGraph))
tryLowerSelfRec {s} separate leaves writer label rootR arity fg0 = do
  g <- loadFnArenaST {s} fg0; nCap <- readSTRef g.nextNode; rgnCap <- readSTRef g.nextRgn
  uses <- countNodeUsesTableST nCap fg0.nodes
  bParam <- allotST g.nextNode; args <- newSTTable nCap
  visited <- newSTBitSet rgnCap; ready <- newSTNatMap nCap; anyRecRef <- newSTRef False
  True <- walk (S rgnCap.size) args uses visited ready anyRecRef g bParam nCap Nothing Nothing fg0.root | False => pure Nothing
  True <- readSTRef anyRecRef | False => pure Nothing
  True <- allListST (\rn => testBitST visited rn.rgnId) fg0.regions | False => pure Nothing
  Just root <- lookupRegionST g fg0.root | Nothing => pure Nothing
  putRegionST g ({ args $= (MkBlockArg bParam TBuilder Owned ::) } root)
  out <- freezeFnArenaST g
  pure (Just (buildWrapper fg0 rootR.args writer Nothing, { fnId := writer, fnName := label, retTy := TBuilder } out))
  where
    earlier : STMap UOpId s WriterFact -> STMap UOpId s BlockArg -> UOpId -> ST s (Maybe Bool)
    earlier ready args u = do
      Just fact <- lookupST ready u | Nothing => map (map (\a => a.argMode /= Unique && not (isStrictlyLinearTy a.argTy))) (lookupST args u)
      pure (Just (case fact of BeforeCall => True; AroundCall _ _ => False))

    -- A string is managed. Its only floating producer is a literal, so
    -- no scalar recipe traversal is needed for an append's operands.
    pieceReady : STFnArena s -> STMap UOpId s WriterFact -> STMap UOpId s BlockArg -> UOpId -> ST s Bool
    pieceReady g ready args u = do
      Nothing <- earlier ready args u | Just ok => pure ok
      Just n <- lookupNodeST g u | Nothing => pure False
      pure (case n.instr of InstConst (CStr _) => True; _ => False)

    -- A second occurrence, even through an intermediate append, is
    -- never available before the recursive result.
    surround : STMap UOpId s WriterFact -> (UOpId -> ST s Bool) ->
               List UOpId -> List UOpId -> ST s (Maybe WriterFact)
    surround _ _ _ [] = pure Nothing
    surround ready available pre (u :: us) = do
      Just (AroundCall xs rev) <- lookupST ready u
        | _ => do True <- available u | False => pure Nothing
                  surround ready available (u :: pre) us
      True <- allListST available us | False => pure Nothing
      pure (Just (AroundCall (reverseOnto xs pre) (reverseOnto rev us)))

    -- Erase only invariant, non-exclusive environment arguments. An
    -- apparent last use at a Unique call can be exactly what forbids it.
    carried : UOpNode -> List UOpId -> Bool
    carried _ [] = True
    carried call unused =
      let forwarded = zip rootR.args call.src
          ownSlot = \(p, u) => p.argMode /= Unique && p.argId == u
          stable = Data.SortedSet.fromList (map snd (filter ownSlot forwarded))
          exclusive = Data.SortedSet.fromList (map snd (filter ((== Unique) . argMode . fst) forwarded))
      in allList (\u => contains u stable && not (contains u exclusive)) unused

    pieces : UOpNode -> UOpNode -> TextLeaf -> Maybe (List UOpId)
    pieces call n leaf = case leaf of
      AppendText => Just n.src
      Project order dropped => do
        let inputs = slotsOf n.src
        unused <- traverse (flip slotAt inputs) dropped
        let True = carried call unused | False => Nothing
        traverse (flip slotAt inputs) order
      _ => Nothing

    scan : STFnArena s -> STMap UOpId s WriterFact -> (UOpId -> ST s Bool) -> (RegionId -> ST s Bool) ->
           Maybe UOpNode -> List UOpId -> List SpineItem -> ST s (Maybe (List UOpId, Maybe UOpNode))
    scan _ _ _ _ pending kept [] = pure (Just (reverse kept, pending))
    scan g ready available enter Nothing kept (Declare j :: us) = do
      True <- enter j | False => pure Nothing
      scan g ready available enter Nothing kept us
    scan _ _ _ _ (Just _) _ (Declare _ :: _) = pure Nothing
    scan g ready available enter pending kept (Execute u :: us) = do
      Just nd <- lookupNodeST g u | Nothing => pure Nothing
      case pending of
        Nothing => ifST (calls OpCall fg0.fnId nd)
          (do True <- pure (length nd.src == arity) | False => pure Nothing
              insertST ready u (AroundCall [] [])
              scan g ready available enter (Just nd) kept us)
          (insertST ready u BeforeCall >> scan g ready available enter Nothing (u :: kept) us)
        Just call => case pieceOp leaves nd of
          ForwardText => do
            True <- allListST available nd.src | False => pure Nothing
            insertST ready u BeforeCall
            scan g ready available enter pending (u :: kept) us
          leaf => do
            Just parts <- pure (pieces call nd leaf) | Nothing => pure Nothing
            Just fact <- surround ready available [] parts | Nothing => pure Nothing
            insertST ready u fact
            scan g ready available enter pending kept us

    walk : Nat -> STMap UOpId s BlockArg -> STIdTable UOpId s Nat -> STSet RegionId s ->
           STMap UOpId s WriterFact -> STRef s Bool -> STFnArena s -> UOpId -> Bound Definitions ->
           Maybe RegionId -> Maybe UOpNode -> RegionId -> ST s Bool
    walk Z _ _ _ _ _ _ _ _ _ _ _ = pure False
    walk (S fuel) args uses visited ready anyRecRef g bP nCap parent incoming rid = do
      False <- testBitST visited rid | True => pure False
      setBitST visited rid
      Just rn <- lookupRegionST g rid | Nothing => pure False
      let True = rn.parent == parent | False => pure False
          available = pieceReady g ready args
      forEachST rn.args (\a => insertST args a.argId a)
      let Right items = orderedSpine rn | Left _ => pure False
          enter = walk fuel args uses visited ready anyRecRef g bP nCap (Just rid)
      Just (kept, pending) <- scan g ready available (enter Nothing) incoming [] items | Nothing => pure False
      Just tn <- lookupNodeST g rn.term | Nothing => pure False
      let oldSt = rn.stmts
          termId = rn.term
          putResult : List UOpId -> UOpId -> ST s Bool
          putResult extra u = do
            out <- appendFreshStmtST g TBuilder rid [bP, u] (InstExtCall (BuiltinCall SymStrPutS))
            putNodeST g (mkTermNode termId rid [out] InstReturn).node
            putRegionST g ({ stmts := oldSt ++ extra ++ [out] } rn)
            pure True
      ok <- case (tn.instr, pending) of
        (InstSwitch arms def, _) => do
          True <- case pending of
            Nothing => pure True
            Just call => readyValuesST g.nodeMap args nCap (earlier ready args)
                           (tn.src ++ if call.home == rid then call.src else [])
            | False => pure False
          putRegionST g ({ stmts := kept } rn)
          allListST (enter pending) (switchTargets arms def)
        (InstJump _, Nothing) => pure True
        (InstCrash _ _, Nothing) => pure True
        (InstTailCall cn, Nothing) =>
          ifST (cn == fg0.fnId)
            (ifST (length tn.src /= arity) (pure False) (putNodeST g (retargetCall tn writer (bP :: tn.src)) >> pure True))
            (do True <- separate cn | False => pure False
                cId <- appendFreshStmtST g TStr rid tn.src (InstCall cn)
                putResult [cId] cId)
        (InstReturn, Nothing) => do
          let [retV] = tn.src | _ => pure False
          Just n <- lookupNodeST g retV | Nothing => putResult [] retV
          False <- pure (n.instr == InstConst (CStr ""))
            | True => putNodeST g (mkTermNode termId rid [bP] InstReturn).node $> True
          True <- pure (null rn.decls && strConcat n && n.home == rid) | False => putResult [] retV
          Just 1 <- readIdTable uses retV | _ => putResult [] retV
          pieces <- filterNonEmptyST g.nodeMap n.src
          (out, ids) <- emitStrPutChainST g rid bP pieces (Just retV)
          whenST (null ids) (putNodeST g (mkUnitTombstoneNode retV rid) >> putNodeST g (mkTermNode termId rid [out] InstReturn).node)
          putRegionST g !(expandStmtsST (\u => pure (if u == retV then ids else [u])) rn)
          pure True
        (_, Just call) => do
          Just (AroundCall xs rev) <- case (tn.instr, tn.src) of
            (InstReturn, [retV]) => lookupST ready retV
            (InstTailCall fn, _) => case factAt leaves fn of
              ForwardText => surround ready available [] tn.src
              leaf => maybe (pure Nothing) (surround ready available []) (pieces call tn leaf)
            _ => pure Nothing
            | _ => pure False
          pre <- filterNonEmptyST g.nodeMap xs
          post <- filterNonEmptyST g.nodeMap (reverse rev)
          unlessST (null pre && null post) (writeSTRef anyRecRef True)
          (bIn, puts) <- emitStrPutChainST g rid bP pre Nothing
          tail <- ifST (null post)
            (putNodeST g (mkTermNode termId rid (bIn :: call.src) (InstTailCall writer)).node $> [])
            (do child <- appendFreshStmtST g TBuilder rid (bIn :: call.src) (InstCall writer)
                (out, ids) <- emitStrPutChainST g rid child post Nothing
                putNodeST g (mkTermNode termId rid [out] InstReturn).node
                pure (child :: ids))
          putRegionST g ({ stmts := kept ++ puts ++ tail } rn)
          pure True
        _ => pure False
      forEachST oldSt (deleteST ready)
      forEachST rn.args (deleteST args . argId)
      pure ok

public export
data Written : (0 input : UIRModule) -> Type where
  WritersUnchanged : (m : UIRModule) -> (0 same : m = input) -> Written input
  WritersChanged   : (base : UIRModule) -> (0 same : base = input) ->
                     (nextFn : Bound Functions) -> (outFns : List FnGraph) ->
                     (delta : DeltaRow base.fns outFns) -> StrWriterStats -> Written input

export (.written) : Written input -> UIRModule
(.written) (WritersUnchanged m _) = m
(.written) (WritersChanged base _ nextFn outFns _ _) =
  MkUIRModule base.roots nextFn base.sums base.closures outFns

export (.writerStats) : Written input -> StrWriterStats
(.writerStats) (WritersUnchanged _ _) = MkStrWriterStats 0 0
(.writerStats) (WritersChanged _ _ _ _ _ stats) = stats

export
lowerStringWriters : (m : UIRModule) -> Written m
lowerStringWriters m = runST (\s => do
  names <- newSTRef {s} (the (Maybe (SortedSet String)) Nothing)
  facts <- newSTRef (the (Maybe (CallPermissions Discard)) Nothing)
  leaves <- newSTRef (the (Maybe (FnFacts TextLeaf)) Nothing)
  components <- newSTRef (the (Maybe (STMap FnId s FnId)) Nothing)
  state <- newSTRef (m.nextFn, the (List FnGraph) [], MkStrWriterStats 0 0)
  let cached : STRef s (Maybe a) -> Lazy a -> ST s a
      cached ref make = case !(readSTRef ref) of
        Just v => pure v
        Nothing => let v = force make in writeSTRef ref (Just v) >> pure v
      -- Returning to append a different callee's result must never put
      -- a return frame on a tail cycle. Index only on the first such edge.
      separate : FnId -> FnId -> ST s Bool
      separate caller callee = do
        groups <- case !(readSTRef components) of
          Just table => pure table
          Nothing => do
            table <- newSTTable m.nextFn
            edges <- callEdgesST m
            forEachST !(callComponentsST edges) $ \case
              [] => pure ()
              fs@(first :: _) => forEachST fs (\f => insertST table f first)
            writeSTRef components (Just table)
            pure table
        Just a <- lookupST groups caller | Nothing => pure False
        Just b <- lookupST groups callee | Nothing => pure False
        pure (a /= b)
      visit : FnGraph -> ST s (Maybe FnGraph)
      visit fg = do
        Just job <- pure (writerFor fg) | Nothing => pure Nothing
        (end, added, stats) <- readSTRef state
        used <- cached names (moduleLabels m)
        let (writer, next) = allot end
            label = freshLabel used (fg.fnName ++ "__sw")
        text <- cached leaves (factsFrom OpaqueCall m.nextFn (map (\f => (f.fnId, textLeaf f)) m.fns))
        Just (wrapper, sw) <- case job of
          Accumulator r => pure (tryLowerTailAcc text writer label r fg)
          Recursive r ar => tryLowerSelfRec (separate fg.fnId) text writer label r ar fg
          | Nothing => pure Nothing
        Yes _ <- pure (sameSignatureDec wrapper fg) | No _ => pure Nothing
        permit <- cached facts (callPermissions m)
        let worker = fst (dceAndCompact permit sw)
            counts = case job of
              Accumulator _ => { tailAccLowered $= S } stats
              Recursive _ _ => { selfRecLowered $= S } stats
        writeSTRef names (Just (insert label used))
        writeSTRef state (next, worker :: added, counts)
        pure (Just wrapper)
      walk : (fs : List FnGraph) ->
             ((ys : List FnGraph) -> DeltaRow fs ys -> (outFns : List FnGraph ** DeltaRow m.fns outFns)) ->
             ST s (outFns : List FnGraph ** DeltaRow m.fns outFns)
      walk [] resume = do
        (_, added, _) <- readSTRef state
        pure (resume (reverse added) DeltaAdd)
      walk (fg :: rest) resume = do
        mWrapped <- visit fg
        case mWrapped of
          Nothing => walk rest (\ys, d => resume (fg :: ys) (DeltaKeep d))
          Just w  => walk rest (\ys, d => resume (w :: ys) (DeltaReplace d))
  (outFns ** delta) <- walk m.fns (\ys, d => (ys ** d))
  (end, added, stats) <- readSTRef state
  pure $ case added of
    [] => WritersUnchanged m Refl
    _  => WritersChanged m Refl end outFns delta stats)
