-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Inline one entry and its lexical children using an exact substitution.
||| Exits of isolated value bodies stay local to their activation.
module UOp.Pass.InlineClone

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
import UOp.Pass.InlineGraph
import UOp.Pass.Layout
import UOp.Pass.STTables
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

collectNodesInRgnsST : List RegionId -> STMap RegionId s (List UOpNode) -> ST s (List UOpNode)
collectNodesInRgnsST rs byRgn = do
  out <- newSTVec 32
  forEachST rs (\r => do
    mns <- lookupST byRgn r
    forEachST (fromMaybe [] mns) (\nd => do _ <- pushSTVec out nd; pure ()))
  toListSTVec out

public export
record PeelPlan a where
  constructor MkPeelPlan
  substitutions : List (UOpId, a)
  armNodes      : List UOpNode
  armRegions    : List RegionId

public export
canPeelArmST : FnGraph -> RegionId -> UOpId -> Nat -> Nat -> Maybe (List a) -> Bool -> Bool ->
               ST s (Maybe (PeelPlan a))
canPeelArmST callee armR p0 sid cid fields isCall forbidP0Use = do
  let rCap = regionCapacity callee
      rLim = S (length callee.regions)
  rm <- loadRgnTblST callee.regions
  mArm  <- lookupST rm armR
  mRoot <- lookupST rm callee.root
  case (mArm, mRoot) of
    (Just _, Just _) => do
      cMap    <- buildChildRgnTblST False callee.regions
      subRgns <- collectSubtreeRegionsST rLim rCap cMap armR
      let maxRgns  : Nat = if isCall then 8 else 12
          maxNodes : Nat = if isCall then 40 else 48
      ifST (length subRgns > maxRgns) (pure Nothing) (do
            nm <- definitionTableST callee
            exitOk <- ifST (not isCall) (pure True) (
              anyListST (\sr => do
                msr <- lookupST rm sr
                case msr of
                  Nothing => pure False
                  Just r  => do
                    mtn <- lookupST nm r.term
                    pure (case mtn of
                            Just (Result tn) => (tn.op == OpReturn && length tn.src == 1)
                                       || (tn.op == OpTailCall && isCallNode tn)
                            _ => False)) subRgns)
            ifST (not exitOk) (pure Nothing) (do
              subBits   <- newSTBitSet rCap
              forEachST subRgns (setBitST subBits)
              byRgn    <- buildNodesByRgnTblST callee.nodes rCap
              subNodes <- collectNodesInRgnsST subRgns byRgn
              let fieldSlots = map slotsOf fields
              okRef    <- newSTRef True
              cntRef   <- newSTRef (the Nat 0)
              accVec   <- newSTVec 8
              let srcAllowed : UOpId -> ST s Bool
                  srcAllowed s =
                    ifST (forbidP0Use && s == p0) (pure False) (do
                      msn <- lookupST nm s
                      case msn of
                        Nothing => pure False
                        Just def => do
                          inSub <- testBitST subBits (defHome def)
                          let fromRoot = case def of
                                Argument r _ => r == callee.root
                                Result n => n.home == callee.root && n.op == OpConst
                          pure (inSub || fromRoot))
              forEachST subNodes (\nd => do
                ok <- readSTRef okRef
                whenST ok (do
                  cnt <- readSTRef cntRef
                  let cnt1 = S cnt
                  writeSTRef cntRef cnt1
                  ifST (cnt1 > maxNodes || isBlockOp nd.op || isNoClauseCrash nd)
                    (writeSTRef okRef False)
                    (case (nd.instr, nd.src) of
                       (InstField asid acid afi, [src0]) =>
                         -- A tag inherited from another graph can select an
                         -- arm. Only an actual local constructor can stand
                         -- in for a field read of the original object.
                         ifST (src0 == p0 && asid == sid && acid == cid && isJust fieldSlots)
                           (case fieldSlots >>= slotAt afi of
                              Just fv => do _ <- pushSTVec accVec (nd.nodeId, fv); pure ()
                              Nothing => writeSTRef okRef False)
                           (do sa <- allListST srcAllowed nd.src; unlessST sa (writeSTRef okRef False))
                       _ => do sa <- allListST srcAllowed nd.src; unlessST sa (writeSTRef okRef False))))
              ok <- readSTRef okRef
              ifST ok (do acc <- toListSTVec accVec; pure (Just (MkPeelPlan acc subNodes subRgns))) (pure Nothing)))
    _ => pure Nothing

-- Splice discovery edits only detached rows. All local identities,
-- including the return target, are allocated before publication.
data CloneSite = BindCall Ty | CloneExit

record Fragment where
  constructor Cloned
  code : List UOpNode
  nested : List RegionNode
  entry : List SpineItem
  result : UOpId
  next : Bound Definitions

clone : FnGraph -> RegionId -> RegionId -> List UOpId -> Maybe (PeelPlan UOpId) ->
        CloneSite -> Bound Definitions -> Bound Regions -> ST s (Maybe Fragment)
clone callee curR entryR args arm site startN startR = do
  let cRCap = regionCapacity callee
      cNCap = definitionCapacity callee
      fieldSubst = maybe [] (.substitutions) arm
  cRM      <- loadRgnTblST callee.regions
  mCRoot   <- lookupST cRM callee.root
  mCEntry  <- lookupST cRM entryR
  case (mCRoot, mCEntry) of
    (Just cRoot, Just cEntry) =>
      ifST (length cRoot.args /= length args || (entryR /= callee.root && not (null cEntry.args)))
        (pure Nothing) (do
        cNM       <- loadNodeTblST callee.nodes
        subRgns <- case arm of
          Just p => pure p.armRegions
          Nothing => do
            children <- buildChildRgnTblST False callee.regions
            collectSubtreeRegionsST (S (length callee.regions)) cRCap children entryR
        rMap      <- newSTTable cRCap
        insertST rMap entryR curR
        nextRRef  <- newSTRef startR
        addedRVec <- newSTVec (length subRgns)
        forEachST subRgns (\cr =>
          whenST (cr /= entryR) (do
            mrn <- lookupST cRM cr
            whenJustST mrn (\rn => do
              nr <- allotST nextRRef
              insertST rMap cr nr
              _ <- pushSTVec addedRVec rn; pure ())))
        addedRgns <- toListSTVec addedRVec
        fSubstTbl <- newSTTable cNCap
        nMap      <- newSTTable cNCap
        forEachST fieldSubst (\(k, v) => do insertST fSubstTbl k v; insertST nMap k v)
        forEachST (zip cRoot.params args) (\(k, v) => insertST nMap k v)
        subNodeList <- case arm of
          Just p => pure p.armNodes
          Nothing => buildNodesByRgnTblST callee.nodes cRCap >>= collectNodesInRgnsST subRgns
        cloneCBits  <- newSTBitSet cNCap
        cloneCVec   <- newSTVec 8
        unlessST (entryR == callee.root) (
          forEachST subNodeList (\nd => do
            mapped <- containsST nMap nd.nodeId
            unlessST mapped (
              forEachST nd.src (\sv => do
                sMapped <- containsST nMap sv
                unlessST sMapped (do
                  already <- testBitST cloneCBits sv
                  unlessST already (do
                    msn <- lookupST cNM sv
                    whenJustST msn (\sn =>
                      whenST (sn.home == callee.root && sn.op == OpConst) (do
                        setBitST cloneCBits sv; _ <- pushSTVec cloneCVec sn; pure ()))))))))
        cloneConstNodes <- toListSTVec cloneCVec
        let candNodes   = cloneConstNodes ++ subNodeList
            entryTermId = cEntry.term
        mEntryTerm <- lookupST cNM entryTermId
        let binding = case site of BindCall _ => True; _ => False
            dropRet = binding && maybe False (\tn => tn.op == OpReturn && length tn.src == 1) mEntryTerm
        True <- pure (not binding || dropRet || maybe False (\t => t.op == OpTailCall) mEntryTerm)
          | False => pure Nothing
        nextNRef    <- newSTRef startN
        forEachST addedRgns (\r => forEachST r.args (\a => do
          i <- allotST nextNRef
          insertST nMap a.argId i))
        -- Allocate all identities before mapping even one use. This
        -- covers forward references without provisional source handles.
        added <- newSTVec (length candNodes)
        forEachST candNodes (\n => do
          supplied <- containsST nMap n.nodeId
          unlessST (supplied || (dropRet && n.nodeId == entryTermId)) $ do
            i <- allotST nextNRef
            insertST nMap n.nodeId i
            _ <- pushSTVec added n
            pure ())
        let move : UOpNode -> ST s (Maybe UOpNode)
            move n = do
              imported <- testBitST cloneCBits n.nodeId
              let src = if imported then rehomeNode entryR n else n
              Right nd <- relocateNodeST nMap rMap src | Left _ => pure Nothing
              pure $ Just $ case (site, n.nodeId == entryTermId, nd.instr) of
                (BindCall ty, True, InstTailCall nm) =>
                  (mkStmtNode nd.nodeId ty nd.home nd.src (InstCall nm)).node
                _ => nd
        next <- readSTRef nextNRef
        mAddedNodes <- toListSTVec added >>= mapStrictST move
        let retain : RegionNode -> ST s RegionNode
            retain rn = ifST (null fieldSubst) (pure rn) $ do
              ss <- filterListST (\sv => map not (containsST fSubstTbl sv)) rn.stmts
              pure (retainBindings rn ss)
        mFixedRgns <- mapCheckedST (\rn => retain rn >>= relocateRegionST nMap rMap) addedRgns
        entry <- retain cEntry
        mEst0 <- mapStrictST (lookupST nMap) entry.stmts
        mDecls <- mapStrictST (\(i, r) => map (map (\k => (i, k))) (lookupST rMap r)) entry.decls
        case (mAddedNodes, mFixedRgns, mEst0, mDecls) of
          (Just addedNodes, Right fixedRgns, Just est0, Just decls) => do
            Just mapped <- (case (dropRet, map (.src) mEntryTerm) of
              (True, Just [v]) => lookupST nMap v
              (False, _) => lookupST nMap entryTermId
              _ => pure Nothing) | Nothing => pure Nothing
            let stmts = if binding && not dropRet then est0 ++ [mapped] else est0
            Right items <- pure (orderedSpine ({stmts := stmts, decls := decls} entry))
              | Left _ => pure Nothing
            pure (Just (Cloned addedNodes fixedRgns items mapped next))
          _ => pure Nothing)
    _ => pure Nothing

-- A sweep visits a snapshot in statement order. Its left fragment has
-- already been emitted in reverse. Only the right fragment can contain
-- another snapshot site. Declarations are occurrences in this same order.
data Cursor = AtCut (List SpineItem) (List SpineItem)

-- The cursor advances only past actual occurrences. A failed seek
-- cannot change the caller. At a hit the two sides reconstruct the
-- complete incoming spine, including repeated declaration offsets.
record Located (0 u : UOpId) (0 incoming : List SpineItem) where
  constructor FoundAt
  leftRev : List SpineItem
  right : List SpineItem
  0 key : UOpId
  0 matches : So (u == key)
  0 split : incoming = reverseOnto (Execute key :: right) leftRev

seek : (u : UOpId) -> (acc, rest : List SpineItem) -> Maybe (Located u (reverseOnto rest acc))
seek _ _ [] = Nothing
seek u acc (Execute k :: xs) = case choose (u == k) of
  Left same => Just (FoundAt acc xs k same Refl)
  Right _ => seek u (Execute k :: acc) xs
seek u acc (Declare k :: xs) = seek u (Declare k :: acc) xs

export
record BodyIndex (0 s : Type) where
  constructor IndexedBody
  nodes : STMap UOpId s UOpNode
  regions : STMap RegionId s RegionNode
  spines : STMap RegionId s Cursor
  pending : STRef s (List UOpNode)
  readers : STMap UOpId s (List UOpId)
  seen : STMap UOpId s ()
  calls : STRef s (SM.SortedMap FnId Nat)
  retired : STSet UOpId s
  nextNode : STRef s (Bound Definitions)
  nextRegion : STRef s (Bound Regions)

account : BodyIndex s -> UOpNode -> (Nat -> Nat) -> ST s ()
account ix n f = whenJustST (directCall n) (\ct =>
  modifySTRef ix.calls (\m => SM.insert ct.callee (f (fromMaybe 0 (SM.lookup ct.callee m))) m))

indexSources : BodyIndex s -> UOpNode -> ST s ()
indexSources ix n = do
  forEachST n.src (\v => consNatMap ix.readers v n.nodeId)
  account ix n S

-- Rejected bodies often need only the forward index. Install the reverse
-- edges on first use, always before publishing even the first edit.
requireReaders : BodyIndex s -> ST s ()
requireReaders ix = do
  pending <- readSTRef ix.pending
  unlessST (null pending) (do
    forEachST pending (indexSources ix)
    writeSTRef ix.pending [])

export
indexBody : FnGraph -> ST s (BodyIndex s)
indexBody g = do
  let n = definitionCapacity g
  ns <- newSTTable n
  forEachST g.nodes (\v => insertST ns v.nodeId v)
  rs <- loadRgnTblST g.regions
  cursors <- newSTTable emptyBound
  pending <- newSTRef g.nodes
  readers <- newSTTable emptyBound
  seen <- newSTTable emptyBound
  counts <- newSTRef SM.empty
  gone <- newSTBitSet n
  nRef <- newSTRef n
  rRef <- newSTRef (regionCapacity g)
  pure (IndexedBody ns rs cursors pending readers seen counts gone nRef rRef)

-- No id is issued twice, so a retired one never names a later occurrence.
export
originalSite : BodyIndex s -> UOpId -> ST s Bool
originalSite ix u = map not (testBitST ix.retired u)

export
indexedNode : BodyIndex s -> UOpId -> ST s (Maybe UOpNode)
indexedNode ix = lookupST ix.nodes

export
indexedRegion : BodyIndex s -> RegionId -> ST s (Maybe RegionNode)
indexedRegion ix = lookupST ix.regions

export
indexedConstructor : BodyIndex s -> RegionId -> UOpId -> ST s (Maybe (Nat, Nat, List UOpId))
indexedConstructor ix r u = do
  limit <- readSTRef ix.nextRegion
  findKnownConST (S limit.size) ix.nodes ix.regions r u

export
onlyCallerSite : BodyIndex s -> FnId -> ST s Bool
onlyCallerSite ix fn = do
  requireReaders ix
  map (\m => SM.lookup fn m == Just 1) (readSTRef ix.calls)

-- Keep every occurrence, in order. Deleting a reader costs one bit instead
-- of traversing every other reader of every operand of the removed site.
liveReaders : BodyIndex s -> UOpId -> ST s (List UOpId)
liveReaders ix u = lookupOrST ix.readers u [] >>= filterListST (originalSite ix)

-- Redirect changes all occurrences in a single node. Preserve first-reader
-- order here, keeping the complete sequence for transfer to the new result.
uniqueReaders : BodyIndex s -> List UOpId -> ST s (List UOpId)
uniqueReaders _ [] = pure []
uniqueReaders ix [u] = pure [u]
uniqueReaders ix us = do
  ids <- filterListST (\u => do
    False <- containsST ix.seen u | True => pure False
    insertST ix.seen u ()
    pure True) us
  forEachST ids (deleteST ix.seen)
  pure ids

skipRetired : BodyIndex s -> List UOpId -> ST s (List UOpId)
skipRetired _ [] = pure []
skipRetired ix xs@(u :: us) = do
  False <- testBitST ix.retired u | True => skipRetired ix us
  pure xs

export
onlyReader : BodyIndex s -> UOpId -> UOpId -> ST s Bool
onlyReader ix arg user = do
  requireReaders ix
  rows <- lookupOrST ix.readers arg []
  first :: more <- skipRetired ix rows | [] => deleteST ix.readers arg >> pure False
  rest <- skipRetired ix more
  -- Trim both prefixes so a surviving first reader never hides a dead run.
  insertST ix.readers arg (first :: rest)
  pure (null rest && first == user)

export
onlyFields : BodyIndex s -> UOpNode -> (Nat, Nat) -> ST s Bool
onlyFields ix site key = do
  requireReaders ix
  readers <- liveReaders ix site.nodeId
  False <- pure (null readers) | True => pure False
  allListST (\k => do
    Just n <- indexedNode ix k | Nothing => pure False
    InstField s c _ <- pure n.instr | _ => pure False
    pure (n.home == site.home && key == (s,c))) readers

position : BodyIndex s -> RegionNode -> ST s (Maybe Cursor)
position ix r = do
  Nothing <- lookupST ix.spines r.rgnId | Just c => pure (Just c)
  Right items <- pure (orderedSpine r) | Left _ => pure Nothing
  pure (Just (AtCut [] items))

-- A normalized caller starts in ascending ID order. Removing an occupant
-- preserves that order, and every addition gets an ID above all others.
export
readBody : BodyIndex s -> FnGraph -> ST s FnGraph
readBody ix g = do
  nodes <- valuesNatMap ix.nodes
  regions <- valuesNatMap ix.regions
  finished <- mapListST (\r => do
    Just (AtCut acc rest) <- lookupST ix.spines r.rgnId | Nothing => pure r
    pure (withSpine r (reverseOnto rest acc))) regions
  pure ({ nodes := nodes, regions := finished } g)

export
record Splice where
  constructor Insert
  removed : UOpNode
  substitute : Maybe (UOpId, List UOpId)
  changed : List UOpNode
  added : List UOpNode
  owner : RegionNode
  cut : Cursor
  written : List RegionNode
  next : Bound Definitions

export
additions : Splice -> List UOpNode
additions edit = edit.added

redirect : UOpId -> UOpId -> UOpNode -> UOpNode
redirect old new n = withNodeSrc n (remapSrc (\x => if x == old then new else x) n.src)

-- Only the returned value of the immediate activation resumes this join.
-- Cloned regions arrive parent before child.
resumeAt : RegionId -> RegionId -> Ty -> Fragment -> ST s Fragment
resumeAt home joinR ty part = do
  let active = foldl (\seen, r => if isValueSubRgnKind r.kind || not (maybe False (`SS.contains` seen) r.parent)
                                    then seen else SS.insert r.rgnId seen) (SS.singleton home) part.nested
  calls <- newSTRef (the (SM.SortedMap RegionId UOpId) SM.empty)
  next <- newSTRef part.next
  extra <- newSTVec 4
  code <- mapListST (\n => do
    True <- pure (SS.contains n.home active) | False => pure n
    let jump = \us => (mkTermNode n.nodeId n.home us (InstJump joinR)).node
    case n.instr of
      InstReturn => pure (jump n.src)
      InstTailCall name => do
        u <- allotST next
        modifySTRef calls (SM.insert n.home u)
        _ <- pushSTVec extra (mkStmtNode u ty n.home n.src (InstCall name)).node
        pure (jump [u])
      _ => pure n) part.code
  more <- toListSTVec extra
  ifST (null more) (pure ({code := code} part)) $ do
    added <- readSTRef calls
    fresh <- readSTRef next
    let nested = map (\r => maybe r (\u => {stmts $= (++ [u])} r) (SM.lookup r.rgnId added)) part.nested
        body = maybe part.entry (\u => part.entry ++ [Execute u]) (SM.lookup home added)
    pure (Cloned (code ++ more) nested body part.result fresh)

-- A use in another region needs substitution but cannot move its home.
-- Within this region the displaced statements, old exit and result uses
-- seed precisely the forward dependency closure of the continuation.
continuation : BodyIndex s -> UOpNode -> RegionNode -> RegionNode -> UOpId -> List UOpId ->
               ST s (Maybe (List UOpNode, List RegionNode))
continuation ix site r dest param direct = do
  moved <- newVisitWorklist !(readSTRef ix.nextNode)
  complete <- newSTRef True
  pushAllWorklist moved (r.term :: dest.stmts)
  pushAllWorklist moved direct
  children <- newVisitWorklist !(readSTRef ix.nextRegion)
  forEachST dest.decls (\(_, k) => do _ <- pushWorklist children k; pure ())
  changes <- newSTRef []
  drainVisitOnce moved (\u => do
    Just n <- lookupST ix.nodes u | Nothing => writeSTRef complete False
    let replaced = redirect site.nodeId param n
    ifST (n.home == r.rgnId) (do
      modifySTRef changes (rehomeNode dest.rgnId replaced ::)
      pushAllWorklist children (childRegionsOfNode n)
      users <- liveReaders ix u
      -- A later join can move this same suffix. Forget the dead edges now.
      ifST (null users) (deleteST ix.readers u) (insertST ix.readers u users)
      pushAllWorklist moved users)
      (whenST (elem site.nodeId n.src) (modifySTRef changes (replaced ::))))
  touched <- newSTRef []
  drainVisitOnce children (\k => do
    Just child <- lookupST ix.regions k | Nothing => writeSTRef complete False
    whenST (child.parent == Just r.rgnId)
      (modifySTRef touched (({parent := Just dest.rgnId} child) ::)))
  True <- readSTRef complete | False => pure Nothing
  ns <- readSTRef changes
  rs <- readSTRef touched
  pure (Just (ns, rs))

-- The accepted edit is detached from the index until the signature,
-- relocation and lexical checks have all succeeded.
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
      let cut = AtCut (reverseOnto (reverseOnto back rest) part.entry) []
      pure (Just (Insert site Nothing [] part.code ({term := part.result} r) cut part.nested part.next))
    InstCall _ => do
      Just hit <- pure (seek site.nodeId back rest) | Nothing => pure Nothing
      let before = hit.leftRev
          after = hit.right
          joined = case arm of
            Just p => length p.armRegions > 1
            Nothing => length callee.regions > 1
      ifST joined (do
        let (param, free) = allot first
            (join, freeRegions) = allot fresh
        Just fragment <- copy CloneExit free freeRegions | Nothing => pure Nothing
        requireReaders ix
        part <- resumeAt r.rgnId join site.ty fragment
        let dest = regionFromSpine join (Just r.rgnId) RgnJoin [MkBlockArg param site.ty Owned] after r.term
            cut = AtCut (reverseOnto (Declare join :: before) part.entry) []
        direct <- liveReaders ix site.nodeId
        Just (updates, parents) <- continuation ix site r dest param direct | Nothing => pure Nothing
        pure (Just (Insert site (Just (param, direct)) updates part.code ({term := part.result} r)
                     cut (dest :: (parents ++ part.nested)) part.next))) (do
        Just part <- copy (BindCall site.ty) first fresh | Nothing => pure Nothing
        requireReaders ix
        direct <- liveReaders ix site.nodeId
        users <- uniqueReaders ix direct
        Just changed <- mapStrictST (\u => map (map (redirect site.nodeId part.result)) (lookupST ix.nodes u)) users
          | Nothing => pure Nothing
        let cut = AtCut (reverseOnto before part.entry) after
        pure (Just (Insert site (Just (part.result, direct)) changed part.code r cut part.nested part.next)))
    _ => pure Nothing

-- The first range overwrites surviving rows. Only the second introduces
-- new source occurrences. A deletion and a negative lookup are distinct.
data Writes : IdSpace -> Type -> Type where
  Batch : Maybe (Id space) -> List a -> List a -> Writes space a

nodeWrites : Splice -> Writes Definitions UOpNode
nodeWrites e = Batch (Just e.removed.nodeId) e.changed e.added

regionWrites : Splice -> Writes Regions RegionNode
regionWrites e = Batch Nothing (e.owner :: e.written) []

commitRows : STMap (Id space) s a -> (a -> Id space) -> (a -> ST s ()) -> Writes space a -> ST s ()
commitRows t key added (Batch removed kept fresh) = do
  whenJustST removed (deleteST t)
  forEachST kept (\x => insertST t (key x) x)
  forEachST fresh (\x => insertST t (key x) x >> added x)

-- Project the same batches as commitRows at one address. A later write
-- shadows every earlier occurrence, including a prior tombstone. Folding
-- any prefix gives exactly its sequential readback, for either table.
data Change a = Keep | Write (Maybe a)

0 observe : Maybe a -> Change a -> Maybe a
observe old Keep = old
observe _ (Write v) = v

0 followedBy : Change a -> Change a -> Change a
followedBy x Keep = x
followedBy _ (Write v) = Write v

0 associate : (x, y, z : Change a) ->
              followedBy (followedBy x y) z = followedBy x (followedBy y z)
associate _ _ Keep = Refl
associate _ _ (Write _) = Refl

0 composeRead : (v : Maybe a) -> (a1, a2 : Change a) ->
                observe v (followedBy a1 a2) = observe (observe v a1) a2
composeRead _ _ Keep = Refl
composeRead _ _ (Write _) = Refl

0 editsAt : (a -> Id space) -> Id space -> Change a -> List a -> Change a
editsAt _ _ c [] = c
editsAt key q c (x :: xs) = editsAt key q (if key x == q then Write (Just x) else c) xs

0 writesAt : (a -> Id space) -> Id space -> Writes space a -> Change a
writesAt key q (Batch old kept fresh) =
  editsAt key q (editsAt key q (if old == Just q then Write Nothing else Keep) kept) fresh

0 putRows : (a -> Id space) -> Id space -> Maybe a -> List a -> Maybe a
putRows _ _ v [] = v
putRows key q v (x :: xs) = putRows key q (if key x == q then Just x else v) xs

0 putExact : (key : a -> Id space) -> (q : Id space) -> (v : Maybe a) -> (c : Change a) ->
             (xs : List a) -> observe v (editsAt key q c xs) = putRows key q (observe v c) xs
putExact _ _ _ _ [] = Refl
putExact key q v c (x :: xs) with (key x == q)
  _ | True = putExact key q v (Write (Just x)) xs
  _ | False = putExact key q v c xs

0 applyAt : (a -> Id space) -> Id space -> Maybe a -> Writes space a -> Maybe a
applyAt key q v (Batch old kept fresh) =
  putRows key q (putRows key q (if old == Just q then Nothing else v) kept) fresh

0 batchExact : (key : a -> Id space) -> (q : Id space) -> (v : Maybe a) -> (w : Writes space a) ->
               observe v (writesAt key q w) = applyAt key q v w
batchExact key q v (Batch old kept fresh) with (old == Just q)
  _ | True = trans (putExact key q v (editsAt key q (Write Nothing) kept) fresh)
                   (cong (\x => putRows key q x fresh) (putExact key q v (Write Nothing) kept))
  _ | False = trans (putExact key q v (editsAt key q Keep kept) fresh)
                    (cong (\x => putRows key q x fresh) (putExact key q v Keep kept))

0 combined : (Splice -> Change a) -> List Splice -> Change a
combined _ [] = Keep
combined delta (e :: es) = followedBy (delta e) (combined delta es)

0 prefixExact : (key : a -> Id space) -> (q : Id space) -> (v : Maybe a) ->
                (rows : Splice -> Writes space a) -> (es : List Splice) ->
                observe v (combined (\e => writesAt key q (rows e)) es) =
                foldl (\x, e => applyAt key q x (rows e)) v es
prefixExact _ _ _ _ [] = Refl
prefixExact key q v rows (e :: es) =
  trans (composeRead v (writesAt key q (rows e)) (combined (\x => writesAt key q (rows x)) es))
        (trans (prefixExact key q (observe v (writesAt key q (rows e))) rows es)
               (cong (\z => foldl (\x, i => applyAt key q x (rows i)) z es) (batchExact key q v (rows e))))

export
publish : BodyIndex s -> Splice -> ST s ()
publish ix edit = do
  let old = edit.removed.nodeId
  setBitST ix.retired old
  account ix edit.removed pred
  deleteST ix.readers old
  whenJustST edit.substitute (\(v, users) =>
    unlessST (null users) (modifyST ix.readers v (\xs => Just (users ++ fromMaybe [] xs))))
  commitRows ix.nodes nodeId (indexSources ix) (nodeWrites edit)
  insertST ix.spines edit.owner.rgnId edit.cut
  commitRows ix.regions rgnId (\_ => pure ()) (regionWrites edit)
  modifySTRef ix.nextRegion (\b => spanning (.rgnId) b edit.written)
  writeSTRef ix.nextNode edit.next
