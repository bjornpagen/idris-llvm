-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Inline one entry and its lexical children using an exact substitution.
module UOp.Pass.Inline.Clone

import Data.Bits
import Data.List
import Data.Maybe
import Data.So
import Data.SortedMap as SM
import Data.SortedSet as SS
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Inline.Graph
import UOp.Pass.STTables
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

collectNodesInRgnsST : List RegionId -> STMap RegionId s (List UOpNode) -> ST s (List UOpNode)
collectNodesInRgnsST rs byRgn = do
  out <- newSTVec 32
  forEachST rs (\r => forEachST !(lookupNatMapOr byRgn r []) (ignore . pushSTVec out))
  toListSTVec out

public export
record PeelPlan a where
  constructor MkPeelPlan
  substitutions : List (UOpId, a)
  armNodes      : List UOpNode
  armRegions    : List RegionId

export
canPeelArmST : FnGraph -> RegionId -> UOpId -> Nat -> Nat -> Maybe (List a) -> Bool -> Bool ->
               ST s (Maybe (PeelPlan a))
canPeelArmST callee armR p0 sid cid fields isCall forbidP0Use = do
  let rCap = regionCapacity callee
  rm <- loadRgnTblST callee.regions
  case (!(lookupST rm armR), !(lookupST rm callee.root)) of
    (Just _, Just _) => do
      subRgns <- buildChildRgnTblST False callee.regions >>= \cm => collectSubtreeRegionsST rCap cm armR
      nm <- definitionTableST callee
      exitOk <- ifST (not isCall) (pure True) $ anyListST (\sr => do
        Just r <- lookupST rm sr | Nothing => pure False
        Just (Result tn) <- lookupST nm r.term | _ => pure False
        pure ((tn.op == OpReturn && length tn.src == 1) || (tn.op == OpTailCall && isCallNode tn))) subRgns
      ifST (not exitOk) (pure Nothing) $ do
        subBits <- newSTBitSet rCap
        forEachST subRgns (setBitST subBits)
        subNodes <- buildNodesByRgnTblST callee.nodes rCap >>= collectNodesInRgnsST subRgns
        let fieldSlots = map slotsOf fields
        okRef <- newSTRef True
        accVec <- newSTVec 8
        let srcAllowed = \s => ifST (forbidP0Use && s == p0) (pure False) $ do
              Just def <- lookupST nm s | Nothing => pure False
              inSub <- testBitST subBits (defHome def)
              pure (inSub || case def of
                Argument r _ => r == callee.root
                Result n => n.home == callee.root && n.op == OpConst)
        forEachST subNodes (\nd => whenST !(readSTRef okRef) $
          ifST (isBlockOp nd.op || isNoClauseCrash nd) (writeSTRef okRef False) $ case (nd.instr, nd.src) of
            (InstField asid acid afi, [src0]) =>
              ifST (src0 == p0 && asid == sid && acid == cid && isJust fieldSlots)
                (maybe (writeSTRef okRef False) (\fv => ignore (pushSTVec accVec (nd.nodeId, fv))) (fieldSlots >>= slotAt afi))
                (unlessST !(allListST srcAllowed nd.src) (writeSTRef okRef False))
            _ => unlessST !(allListST srcAllowed nd.src) (writeSTRef okRef False))
        ifST !(readSTRef okRef) (pure (Just (MkPeelPlan !(toListSTVec accVec) subNodes subRgns))) (pure Nothing)
    _ => pure Nothing

data CloneSite = BindCall Ty | CloneExit

record Fragment where
  constructor Cloned
  code      : List UOpNode
  nested    : List RegionNode
  entry     : List SpineItem
  result    : UOpId
  next      : Bound Definitions
  clonedMap : List (UOpId, UOpId)

clone : FnGraph -> RegionId -> RegionId -> List UOpId -> Maybe (PeelPlan UOpId) ->
        CloneSite -> Bound Definitions -> Bound Regions -> ST s (Maybe Fragment)
clone callee curR entryR args arm site startN startR = do
  let cRCap = regionCapacity callee
      cNCap = definitionCapacity callee
      fieldSubst = maybe [] (.substitutions) arm
  cRM <- loadRgnTblST callee.regions
  (Just cRoot, Just cEntry) <- pure (!(lookupST cRM callee.root), !(lookupST cRM entryR)) | _ => pure Nothing
  ifST (length cRoot.args /= length args || (entryR /= callee.root && not (null cEntry.args))) (pure Nothing) $ do
    cNM <- loadNodeTblST callee.nodes
    subRgns <- maybe (buildChildRgnTblST False callee.regions >>= \cm => collectSubtreeRegionsST cRCap cm entryR)
                     (pure . (.armRegions)) arm
    rMap <- newSTTable cRCap
    insertST rMap entryR curR
    nextRRef <- newSTRef startR
    addedRVec <- newSTVec (length subRgns)
    forEachST subRgns (\cr => whenST (cr /= entryR) $ whenJustST !(lookupST cRM cr) (\rn => do
      nr <- allotST nextRRef
      insertST rMap cr nr
      ignore (pushSTVec addedRVec rn)))
    addedRgns <- toListSTVec addedRVec
    fSubstTbl <- newSTTable cNCap
    nMap <- newSTTable cNCap
    forEachST fieldSubst (\(k, v) => insertST fSubstTbl k v >> insertST nMap k v)
    forEachST (zip cRoot.params args) (\(k, v) => insertST nMap k v)
    subNodeList <- maybe (buildNodesByRgnTblST callee.nodes cRCap >>= collectNodesInRgnsST subRgns)
                         (pure . (.armNodes)) arm
    cloneCBits <- newSTBitSet cNCap
    cloneCVec <- newSTVec 8
    unlessST (entryR == callee.root) $ forEachST subNodeList (\nd => unlessST !(containsST nMap nd.nodeId) $
      forEachST nd.src (\sv => unlessST !(containsST nMap sv) $ unlessST !(testBitST cloneCBits sv) $
        whenJustST !(lookupST cNM sv) (\sn => whenST (sn.home == callee.root && sn.op == OpConst)
          (setBitST cloneCBits sv >> ignore (pushSTVec cloneCVec sn)))))
    let candNodes = !(toListSTVec cloneCVec) ++ subNodeList
        entryTermId = cEntry.term
    mEntryTerm <- lookupST cNM entryTermId
    let binding = case site of
          BindCall _ => True
          _ => False
        dropRet = binding && maybe False (\tn => tn.op == OpReturn && length tn.src == 1) mEntryTerm
    True <- pure (not binding || dropRet || maybe False (\t => t.op == OpTailCall) mEntryTerm) | False => pure Nothing
    nextNRef <- newSTRef startN
    forEachST addedRgns (\r => forEachST r.args (\a => allotST nextNRef >>= insertST nMap a.argId))
    -- Assign in source order, then relocate the reversed worklist onto
    -- both outputs. The relocated id is the origin's exact destination.
    added <- foldListST (\rev, n =>
      ifST (!(containsST nMap n.nodeId) || (dropRet && n.nodeId == entryTermId)) (pure rev) $ do
        i <- allotST nextNRef
        insertST nMap n.nodeId i
        pure (n :: rev)) [] candNodes
    let move : List UOpNode -> List UOpNode -> List (UOpId, UOpId) -> ST s (Maybe (List UOpNode, List (UOpId, UOpId)))
        move [] out pairs = pure (Just (out, pairs))
        move (n :: ns) out pairs = do
          let src = if !(testBitST cloneCBits n.nodeId) then rehomeNode entryR n else n
          Right nd <- relocateNodeST nMap rMap src | Left _ => pure Nothing
          let emitted = case (site, n.nodeId == entryTermId, nd.instr) of
                (BindCall ty, True, InstTailCall nm) => (mkStmtNode nd.nodeId ty nd.home nd.src (InstCall nm)).node
                _ => nd
          move ns (emitted :: out) ((n.nodeId, nd.nodeId) :: pairs)
        retain = \rn => ifST (null fieldSubst) (pure rn) $
          map (retainBindings rn) (filterListST (map not . containsST fSubstTbl) rn.stmts)
    next <- readSTRef nextNRef
    mAddedNodes <- move added [] []
    mFixedRgns <- mapCheckedST (\rn => retain rn >>= relocateRegionST nMap rMap) addedRgns
    entry <- retain cEntry
    mEst0 <- mapStrictST (lookupST nMap) entry.stmts
    mDecls <- mapStrictST (\(i, r) => map (map (i,)) (lookupST rMap r)) entry.decls
    case (mAddedNodes, mFixedRgns, mEst0, mDecls) of
      (Just (addedNodes, originPairs), Right fixedRgns, Just est0, Just decls) => do
        Just mapped <- (case (dropRet, map (.src) mEntryTerm) of
          (True, Just [v]) => lookupST nMap v
          (False, _) => lookupST nMap entryTermId
          _ => pure Nothing) | Nothing => pure Nothing
        Right items <- pure (orderedSpine ({ stmts := if binding && not dropRet then est0 ++ [mapped] else est0, decls := decls } entry))
          | Left _ => pure Nothing
        pure (Just (Cloned addedNodes fixedRgns items mapped next originPairs))
      _ => pure Nothing

data Cursor = AtCut (List SpineItem) (List SpineItem)

record Located (0 u : UOpId) (0 incoming : List SpineItem) where
  constructor FoundAt
  leftRev  : List SpineItem
  right    : List SpineItem
  0 key    : UOpId
  0 matches : So (u == key)
  0 split  : incoming = reverseOnto (Execute key :: right) leftRev

seek : (u : UOpId) -> (acc, rest : List SpineItem) -> Maybe (Located u (reverseOnto rest acc))
seek _ _ [] = Nothing
seek u acc (Execute k :: xs) = case choose (u == k) of
  Left same => Just (FoundAt acc xs k same Refl)
  Right _ => seek u (Execute k :: acc) xs
seek u acc (Declare k :: xs) = seek u (Declare k :: acc) xs

export
record BodyIndex (0 s : Type) where
  constructor IndexedBody
  nodes      : STMap UOpId s UOpNode
  regions    : STMap RegionId s RegionNode
  spines     : STMap RegionId s Cursor
  pending    : STRef s (List UOpNode)
  readers    : STMap UOpId s (List UOpId)
  seen       : STMap UOpId s ()
  ancestors  : STRef s (Maybe (Nat, STSet RegionId s))
  retired    : STSet UOpId s
  nextNode   : STRef s (Bound Definitions)
  nextRegion : STRef s (Bound Regions)

requireReaders : BodyIndex s -> ST s ()
requireReaders ix = do
  pending <- readSTRef ix.pending
  unlessST (null pending) $ do
    forEachST pending (indexReaders ix.readers)
    writeSTRef ix.pending []

export
indexBody : FnGraph -> ST s (BodyIndex s)
indexBody g = do
  let n = definitionCapacity g
      rCap = regionCapacity g
  pure (IndexedBody
    !(loadNodeTblST g.nodes)
    !(loadRgnTblST g.regions)
    !(newSTTable rCap)
    !(newSTRef g.nodes)
    !(newSTTable n)
    !(newSTTable n)
    !(newSTRef Nothing)
    !(newSTBitSet n)
    !(newSTRef n)
    !(newSTRef rCap))

export
originalSite : BodyIndex s -> UOpId -> ST s Bool
originalSite ix u = map not (testBitST ix.retired u)

export
indexedNode : BodyIndex s -> UOpId -> ST s (Maybe UOpNode)
indexedNode ix = lookupST ix.nodes

export
discardActuals : BodyIndex s -> List UOpId -> ST s Bool
discardActuals ix roots = discardableST !(readSTRef ix.nextNode) roots $ \u => do
  Just n <- indexedNode ix u | Nothing => pure (Just [])
  pure (if floatingRecipe n then discardInputs n else Just [])

export
indexedConstructor : BodyIndex s -> RegionId -> UOpId -> ST s (Maybe (Nat, Nat, List UOpId))
indexedConstructor ix r u = do
  rCap <- readSTRef ix.nextRegion
  -- An ancestry walk clears every mark before returning. Splicing can
  -- extend the region numbering between walks, never during one.
  cached <- readSTRef ix.ancestors
  rVis <- case cached >>= (\(size, bits) => toMaybe (size == rCap.size) bits) of
    Just bits => pure bits
    Nothing => do
      bits <- newSTBitSet rCap
      writeSTRef ix.ancestors (Just (rCap.size, bits))
      pure bits
  findKnownConST rCap rVis ix.nodes ix.regions r u

liveReaders : BodyIndex s -> UOpId -> ST s (List UOpId)
liveReaders ix u = lookupNatMapOr ix.readers u [] >>= filterListST (originalSite ix)

uniqueReaders : BodyIndex s -> List UOpId -> ST s (List UOpId)
uniqueReaders _ [] = pure []
uniqueReaders _ [u] = pure [u]
uniqueReaders ix us = do
  ids <- filterListST (\u =>
    ifST !(containsST ix.seen u)
      (pure False)
      (insertST ix.seen u () >> pure True)) us
  forEachST ids (deleteST ix.seen)
  pure ids

skipRetired : BodyIndex s -> List UOpId -> ST s (List UOpId)
skipRetired _ [] = pure []
skipRetired ix xs@(u :: us) = ifST !(testBitST ix.retired u) (skipRetired ix us) (pure xs)

export
onlyReader : BodyIndex s -> UOpId -> UOpId -> ST s Bool
onlyReader ix arg user = do
  requireReaders ix
  rows <- lookupNatMapOr ix.readers arg []
  first :: more <- skipRetired ix rows | [] => deleteST ix.readers arg >> pure False
  rest <- skipRetired ix more
  insertST ix.readers arg (first :: rest)
  pure (null rest && first == user)

position : BodyIndex s -> RegionNode -> ST s (Maybe Cursor)
position ix r = case !(lookupST ix.spines r.rgnId) of
  Just c => pure (Just c)
  Nothing => pure (either (const Nothing) (Just . AtCut []) (orderedSpine r))

export
readBody : BodyIndex s -> FnGraph -> ST s FnGraph
readBody ix g = do
  nodes <- valuesNatMap ix.nodes
  regions <- valuesNatMap ix.regions
  finished <- mapListST (\r =>
    map (maybe r (\(AtCut acc rest) => withSpine r (reverseOnto rest acc))) (lookupST ix.spines r.rgnId)) regions
  pure ({ nodes := nodes, regions := finished } g)

export
record Splice where
  constructor Insert
  removed    : UOpNode
  substitute : Maybe (UOpId, List UOpId)
  changed    : List UOpNode
  added      : List UOpNode
  owner      : RegionNode
  cut        : Cursor
  written    : List RegionNode
  next       : Bound Definitions
  originMap  : List (UOpId, UOpId)

export
additions : Splice -> List UOpNode
additions = (.added)

export
spliceOriginMap : Splice -> List (UOpId, UOpId)
spliceOriginMap = (.originMap)

redirect : UOpId -> UOpId -> UOpNode -> UOpNode
redirect old new n = withNodeSrc n (remapSrc (\x => if x == old then new else x) n.src)

resumeAt : RegionId -> RegionId -> Ty -> Fragment -> ST s Fragment
resumeAt home joinR ty part = do
  let active = foldl (\seen, r => if isValueSubRgnKind r.kind || not (maybe False (`SS.contains` seen) r.parent)
                                    then seen else SS.insert r.rgnId seen) (SS.singleton home) part.nested
  calls <- newSTRef (the (SM.SortedMap RegionId UOpId) SM.empty)
  next <- newSTRef part.next
  extra <- newSTVec 4
  code <- mapListST (\n => if not (SS.contains n.home active) then pure n else case n.instr of
    InstReturn => pure (mkTermNode n.nodeId n.home n.src (InstJump joinR)).node
    InstTailCall name => do
      u <- allotST next
      modifySTRef calls (SM.insert n.home u)
      ignore (pushSTVec extra (mkStmtNode u ty n.home n.src (InstCall name)).node)
      pure (mkTermNode n.nodeId n.home [u] (InstJump joinR)).node
    _ => pure n) part.code
  more <- toListSTVec extra
  ifST (null more) (pure ({ code := code } part)) $ do
    added <- readSTRef calls
    let nested = map (\r => maybe r (\u => { stmts $= (++ [u]) } r) (SM.lookup r.rgnId added)) part.nested
    pure (Cloned (code ++ more) nested (maybe part.entry (\u => part.entry ++ [Execute u]) (SM.lookup home added)) part.result !(readSTRef next) part.clonedMap)

continuation : BodyIndex s -> UOpNode -> RegionNode -> RegionNode -> UOpId -> List UOpId ->
               ST s (Maybe (List UOpNode, List RegionNode))
continuation ix site r dest param direct = do
  nCap <- readSTRef ix.nextNode
  rCap <- readSTRef ix.nextRegion
  complete <- newSTRef True
  childSeeds <- newSTVec 8
  forEachST dest.decls (\(_, k) =>
    ifST (within rCap k) (ignore (pushSTVec childSeeds k)) (writeSTRef complete False))
  changes <- newSTRef []
  movedRes <- visitOnceCheckedST nCap (r.term :: dest.stmts ++ direct) (\u => do
    Just n <- lookupST ix.nodes u | Nothing => writeSTRef complete False >> pure []
    let replaced = redirect site.nodeId param n
    ifST (n.home == r.rgnId)
      (do modifySTRef changes (rehomeNode dest.rgnId replaced ::)
          forEachST (childRegionsOfNode n) (\k =>
            ifST (within rCap k) (ignore (pushSTVec childSeeds k)) (writeSTRef complete False))
          users <- liveReaders ix u
          ifST (null users) (deleteST ix.readers u) (insertST ix.readers u users)
          pure users)
      (do whenST (elem site.nodeId n.src) (modifySTRef changes (replaced ::))
          pure []))
  case movedRes of
    Left _ => writeSTRef complete False
    Right _ => pure ()
  touched <- newSTRef []
  childRes <- visitOnceCheckedST rCap !(toListSTVec childSeeds) (\k => do
    Just child <- lookupST ix.regions k | Nothing => writeSTRef complete False >> pure []
    whenST (child.parent == Just r.rgnId) (modifySTRef touched ({ parent := Just dest.rgnId } child ::))
    pure [])
  case childRes of
    Left _ => writeSTRef complete False
    Right _ => pure ()
  ifST !(readSTRef complete) (pure (Just (!(readSTRef changes), !(readSTRef touched)))) (pure Nothing)

export
spliceAt : BodyIndex s -> FnGraph -> UOpNode -> RegionId -> Maybe (PeelPlan UOpId) -> ST s (Maybe Splice)
spliceAt ix callee site entry arm = do
  Just r <- lookupST ix.regions site.home | Nothing => pure Nothing
  Just (AtCut back rest) <- position ix r | Nothing => pure Nothing
  first <- readSTRef ix.nextNode
  fresh <- readSTRef ix.nextRegion
  let copy = clone callee r.rgnId entry site.src arm
  case site.instr of
    InstTailCall _ => do
      True <- pure (site.nodeId == r.term) | False => pure Nothing
      Just part <- copy CloneExit first fresh | Nothing => pure Nothing
      requireReaders ix
      pure (Just (Insert site Nothing [] part.code ({ term := part.result } r)
                         (AtCut (reverseOnto (reverseOnto back rest) part.entry) []) part.nested part.next part.clonedMap))
    InstCall _ => do
      Just hit <- pure (seek site.nodeId back rest) | Nothing => pure Nothing
      let joined = maybe (length callee.regions > 1) (\p => length p.armRegions > 1) arm
      ifST joined
        (do let (param, free) = allot first
                (join, freeRegions) = allot fresh
            Just fragment <- copy CloneExit free freeRegions | Nothing => pure Nothing
            requireReaders ix
            part <- resumeAt r.rgnId join site.ty fragment
            let dest = regionFromSpine join (Just r.rgnId) RgnJoin [MkBlockArg param site.ty Owned] hit.right r.term
            direct <- liveReaders ix site.nodeId
            Just (updates, parents) <- continuation ix site r dest param direct | Nothing => pure Nothing
            pure (Just (Insert site (Just (param, direct)) updates part.code ({ term := part.result } r)
                               (AtCut (reverseOnto (Declare join :: hit.leftRev) part.entry) [])
                               (dest :: (parents ++ part.nested)) part.next part.clonedMap)))
        (do Just part <- copy (BindCall site.ty) first fresh | Nothing => pure Nothing
            requireReaders ix
            direct <- liveReaders ix site.nodeId
            users <- uniqueReaders ix direct
            Just changed <- mapStrictST (\u => map (map (redirect site.nodeId part.result)) (lookupST ix.nodes u)) users
              | Nothing => pure Nothing
            pure (Just (Insert site (Just (part.result, direct)) changed part.code r
                               (AtCut (reverseOnto hit.leftRev part.entry) hit.right) part.nested part.next part.clonedMap)))
    _ => pure Nothing

commitRows : STMap (Id space) s a -> (a -> Id space) -> (a -> ST s ()) ->
             Maybe (Id space) -> List a -> List a -> ST s ()
commitRows t key added removed kept fresh = do
  whenJustST removed (deleteST t)
  forEachST kept (\x => insertST t (key x) x)
  forEachST fresh (\x => insertST t (key x) x >> added x)

export
publish : BodyIndex s -> Splice -> ST s ()
publish ix edit = do
  let old = edit.removed.nodeId
  setBitST ix.retired old
  deleteST ix.readers old
  whenJustST edit.substitute (\(v, users) =>
    unlessST (null users) (modifyST ix.readers v (\xs => Just (users ++ fromMaybe [] xs))))
  commitRows ix.nodes nodeId (indexReaders ix.readers) (Just old) edit.changed edit.added
  insertST ix.spines edit.owner.rgnId edit.cut
  commitRows ix.regions rgnId (\_ => pure ()) Nothing (edit.owner :: edit.written) []
  modifySTRef ix.nextRegion (\b => spanning (.rgnId) b edit.written)
  writeSTRef ix.nextNode edit.next
