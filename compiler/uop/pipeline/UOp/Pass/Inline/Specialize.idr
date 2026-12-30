-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Positional constructor specialization origins, exact region cloning/splicing,
||| switch-arm peeling, and worker planning (`compactInlineMap` + positional
||| `SpecOrigin` preserved).
module UOp.Pass.Inline.Specialize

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
import UOp.Module
import UOp.Op
import UOp.Pass.Carrier
import UOp.Pass.Dce
import public UOp.Pass.Graph
import UOp.Pass.Inline.Rules
import UOp.Pass.Layout.Representation
import UOp.Pass.OptNotes
import UOp.Pass.Rewrite.Body
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

-- ---------------------------------------------------------------------------
-- 1. Pass accounting and canonical positional specialization keys
-- ---------------------------------------------------------------------------

public export
record InlineStats where
  constructor MkInlineStats
  callsInlined, tailCallsInlined, armsPeeled, dispatchesFused : Nat
  specsCreated, memosInlined, cafsMemoized, joinsSimplified : Nat

public export emptyInlineStats : InlineStats
emptyInlineStats = MkInlineStats 0 0 0 0 0 0 0 0

public export combineInlineStats : InlineStats -> InlineStats -> InlineStats
combineInlineStats a b = MkInlineStats
  (a.callsInlined + b.callsInlined) (a.tailCallsInlined + b.tailCallsInlined)
  (a.armsPeeled + b.armsPeeled) (a.dispatchesFused + b.dispatchesFused)
  (a.specsCreated + b.specsCreated) (a.memosInlined + b.memosInlined)
  (a.cafsMemoized + b.cafsMemoized) (a.joinsSimplified + b.joinsSimplified)

public export
Eq InlineStats where
  a == b = a.callsInlined == b.callsInlined && a.tailCallsInlined == b.tailCallsInlined
        && a.armsPeeled == b.armsPeeled && a.dispatchesFused == b.dispatchesFused
        && a.specsCreated == b.specsCreated && a.memosInlined == b.memosInlined
        && a.cafsMemoized == b.cafsMemoized && a.joinsSimplified == b.joinsSimplified

public export
Show InlineStats where
  show s = "inline(calls=" ++ show s.callsInlined ++ ",tails=" ++ show s.tailCallsInlined
        ++ ",peels=" ++ show s.armsPeeled ++ ",fused=" ++ show s.dispatchesFused
        ++ ",specs=" ++ show s.specsCreated ++ ",memos=" ++ show s.memosInlined
        ++ ",cafs=" ++ show s.cafsMemoized ++ ",joins=" ++ show s.joinsSimplified ++ ")"

public export OrigConId : Type
OrigConId = (FnId, UOpId)
public export
data SpecPat : Type where
  PAny : SpecPat
  PCtor : (sid, cid : Nat) -> (fields : List SpecPat) -> SpecPat

mutual
  eqPat : SpecPat -> SpecPat -> Bool
  eqPat PAny PAny = True
  eqPat (PCtor s1 c1 fs1) (PCtor s2 c2 fs2) = s1 == s2 && c1 == c2 && eqPats fs1 fs2
  eqPat _ _ = False
  eqPats : List SpecPat -> List SpecPat -> Bool
  eqPats [] [] = True; eqPats (x :: xs) (y :: ys) = eqPat x y && eqPats xs ys; eqPats _ _ = False

mutual
  cmpPat : SpecPat -> SpecPat -> Ordering
  cmpPat PAny PAny = EQ; cmpPat PAny (PCtor _ _ _) = LT; cmpPat (PCtor _ _ _) PAny = GT
  cmpPat (PCtor s1 c1 fs1) (PCtor s2 c2 fs2) = case compare s1 s2 of EQ => (case compare c1 c2 of EQ => cmpPats fs1 fs2; o => o); o => o
  cmpPats : List SpecPat -> List SpecPat -> Ordering
  cmpPats [] [] = EQ; cmpPats [] (_ :: _) = LT; cmpPats (_ :: _) [] = GT
  cmpPats (x :: xs) (y :: ys) = case cmpPat x y of EQ => cmpPats xs ys; o => o

public export Eq SpecPat where (==) = eqPat
public export Ord SpecPat where compare = cmpPat

public export FormalPath : Type
FormalPath = (Nat, List Nat)
public export SpecKey : Type
SpecKey = (FnId, List SpecPat)
public export InlineKey : Type
InlineKey = (SpecKey, SpecKey, Maybe Nat)

||| Positional slot origins (exact length = length root.args, never keyed by UOpId).
public export
record SpecOrigin where
  constructor MkSpecOrigin
  origFn    : FnId
  pat       : List SpecPat
  slotPaths : List (FormalPath, List OrigConId)

baseSlotPaths : Nat -> Nat -> List (FormalPath, List OrigConId)
baseSlotPaths _ Z = []; baseSlotPaths i (S k) = ((i, []), []) :: baseSlotPaths (S i) k

public export baseOriginOf : FnId -> Nat -> SpecOrigin
baseOriginOf fn arity = MkSpecOrigin fn (replicate arity PAny) (baseSlotPaths 0 arity)

public export originSpecKey : SpecOrigin -> SpecKey
originSpecKey o = (o.origFn, o.pat)

elemOrigCon : OrigConId -> List OrigConId -> Bool
elemOrigCon _ [] = False
elemOrigCon t@(f1, u1) ((f2, u2) :: rest) = (f1.ordinal == f2.ordinal && u1.ordinal == u2.ordinal) || elemOrigCon t rest

public export admitConOpening : OrigConId -> List OrigConId -> Bool
admitConOpening site ancs = not (elemOrigCon site ancs)

setPatAt : List Nat -> SpecPat -> SpecPat -> SpecPat
setPatAt [] newPat _ = newPat
setPatAt (i :: rest) newPat (PCtor s c fs) = PCtor s c (go i fs) where
  go : Nat -> List SpecPat -> List SpecPat
  go _ [] = []; go Z (x :: xs) = setPatAt rest newPat x :: xs; go (S k) (x :: xs) = x :: go k xs
setPatAt _ _ p = p

extendPat : List SpecPat -> FormalPath -> SpecPat -> List SpecPat
extendPat pats (oi, path) newPat = go oi pats where
  go : Nat -> List SpecPat -> List SpecPat
  go _ [] = []; go Z (x :: xs) = setPatAt path newPat x :: xs; go (S k) (x :: xs) = x :: go k xs

childSlotOrigins : FormalPath -> Nat -> Nat -> List OrigConId -> List (FormalPath, List OrigConId)
childSlotOrigins _ _ Z _ = []
childSlotOrigins (oi, path) fi (S rem) ancs = ((oi, path ++ [fi]), ancs) :: childSlotOrigins (oi, path) (S fi) rem ancs

public export
extendSlotPositional : List (FormalPath, List OrigConId) -> List (Maybe (Nat, Nat, Nat, OrigConId)) -> List (FormalPath, List OrigConId)
extendSlotPositional [] _ = []
extendSlotPositional ((fp, ancs) :: rest) [] = (fp, ancs) :: extendSlotPositional rest []
extendSlotPositional ((fp, ancs) :: rest) (Nothing :: ops) = (fp, ancs) :: extendSlotPositional rest ops
extendSlotPositional ((fp, ancs) :: rest) (Just (_, _, arity, site) :: ops) = childSlotOrigins fp 0 arity (site :: ancs) ++ extendSlotPositional rest ops

public export
mergeSpecPatPositional : List SpecPat -> List (FormalPath, List OrigConId) -> List (Maybe (Nat, Nat, Nat, OrigConId)) -> List SpecPat
mergeSpecPatPositional pats [] _ = pats
mergeSpecPatPositional pats _ [] = pats
mergeSpecPatPositional pats ((_, _) :: rest) (Nothing :: ops) = mergeSpecPatPositional pats rest ops
mergeSpecPatPositional pats ((fp, _) :: rest) (Just (sid, cid, arity, _) :: ops) =
  mergeSpecPatPositional (extendPat pats fp (PCtor sid cid (replicate arity PAny))) rest ops

-- ---------------------------------------------------------------------------
-- 2. Exact region cloning, switch-arm peeling, and call-site splicing (Clone)
-- ---------------------------------------------------------------------------

collectNodesInRgnsST : List RegionId -> STMap RegionId s (List UOpNode) -> ST s (List UOpNode)
collectNodesInRgnsST rs byRgn = do
  out <- newSTVec 32
  forEachST rs (\r => forEachST !(lookupNatMapOr byRgn r []) (ignore . pushSTVec out))
  toListSTVec out

public export record PeelPlan a where { constructor MkPeelPlan; substitutions : List (UOpId, a); armNodes : List UOpNode; armRegions : List RegionId }

export canPeelArmST : FnGraph -> RegionId -> UOpId -> Nat -> Nat -> Maybe (List a) -> Bool -> Bool -> ST s (Maybe (PeelPlan a))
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
        subBits <- newSTBitSet rCap; forEachST subRgns (setBitST subBits)
        subNodes <- buildNodesByRgnTblST callee.nodes rCap >>= collectNodesInRgnsST subRgns
        let fieldSlots = map slotsOf fields
        okRef <- newSTRef True; accVec <- newSTVec 8
        let srcAllowed = \s => ifST (forbidP0Use && s == p0) (pure False) $ do
              Just def <- lookupST nm s | Nothing => pure False
              inSub <- testBitST subBits (defHome def)
              pure (inSub || case def of Argument r _ => r == callee.root; Result n => n.home == callee.root && n.op == OpConst)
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
record Fragment where { constructor Cloned; code : List UOpNode; nested : List RegionNode; entry : List SpineItem; result : UOpId; next : Bound Definitions; clonedMap : List (UOpId, UOpId) }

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
    subRgns <- maybe (buildChildRgnTblST False callee.regions >>= \cm => collectSubtreeRegionsST cRCap cm entryR) (pure . (.armRegions)) arm
    rMap <- newSTTable cRCap; insertST rMap entryR curR
    nextRRef <- newSTRef startR; addedRVec <- newSTVec (length subRgns)
    forEachST subRgns (\cr => whenST (cr /= entryR) $ whenJustST !(lookupST cRM cr) (\rn => do
      nr <- allotST nextRRef; insertST rMap cr nr; ignore (pushSTVec addedRVec rn)))
    addedRgns <- toListSTVec addedRVec
    fSubstTbl <- newSTTable cNCap; nMap <- newSTTable cNCap
    forEachST fieldSubst (\(k, v) => insertST fSubstTbl k v >> insertST nMap k v)
    forEachST (zip cRoot.params args) (\(k, v) => insertST nMap k v)
    subNodeList <- maybe (buildNodesByRgnTblST callee.nodes cRCap >>= collectNodesInRgnsST subRgns) (pure . (.armNodes)) arm
    cloneCBits <- newSTBitSet cNCap; cloneCVec <- newSTVec 8
    unlessST (entryR == callee.root) $ forEachST subNodeList (\nd => unlessST !(containsST nMap nd.nodeId) $
      forEachST nd.src (\sv => unlessST !(containsST nMap sv) $ unlessST !(testBitST cloneCBits sv) $
        whenJustST !(lookupST cNM sv) (\sn => whenST (sn.home == callee.root && sn.op == OpConst) (setBitST cloneCBits sv >> ignore (pushSTVec cloneCVec sn)))))
    let candNodes = !(toListSTVec cloneCVec) ++ subNodeList
        entryTermId = cEntry.term
    mEntryTerm <- lookupST cNM entryTermId
    let binding = case site of { BindCall _ => True; _ => False }
        dropRet = binding && maybe False (\tn => tn.op == OpReturn && length tn.src == 1) mEntryTerm
    True <- pure (not binding || dropRet || maybe False (\t => t.op == OpTailCall) mEntryTerm) | False => pure Nothing
    nextNRef <- newSTRef startN
    forEachST addedRgns (\r => forEachST r.args (\a => allotST nextNRef >>= insertST nMap a.argId))
    added <- foldListST (\rev, n => ifST (!(containsST nMap n.nodeId) || (dropRet && n.nodeId == entryTermId)) (pure rev) $ do
      i <- allotST nextNRef; insertST nMap n.nodeId i; pure (n :: rev)) [] candNodes
    let move : List UOpNode -> List UOpNode -> List (UOpId, UOpId) -> ST s (Maybe (List UOpNode, List (UOpId, UOpId)))
        move [] out pairs = pure (Just (out, pairs))
        move (n :: ns) out pairs = do
          Right nd <- relocateNodeST nMap rMap (if !(testBitST cloneCBits n.nodeId) then rehomeNode entryR n else n) | Left _ => pure Nothing
          let emitted = case (site, n.nodeId == entryTermId, nd.instr) of
                (BindCall ty, True, InstTailCall nm) => (mkStmtNode nd.nodeId ty nd.home nd.src (InstCall nm)).node
                _ => nd
          move ns (emitted :: out) ((n.nodeId, nd.nodeId) :: pairs)
        retain = \rn => ifST (null fieldSubst) (pure rn) $ map (retainBindings rn) (filterListST (map not . containsST fSubstTbl) rn.stmts)
    next <- readSTRef nextNRef
    mAdded <- move added [] []
    mFixed <- mapCheckedST (\rn => retain rn >>= relocateRegionST nMap rMap) addedRgns
    entry <- retain cEntry
    mEst0 <- mapStrictST (lookupST nMap) entry.stmts
    mDecls <- mapStrictST (\(i, r) => map (map (i,)) (lookupST rMap r)) entry.decls
    case (mAdded, mFixed, mEst0, mDecls) of
      (Just (addedNodes, originPairs), Right fixedRgns, Just est0, Just decls) => do
        Just mapped <- (case (dropRet, map (.src) mEntryTerm) of
          (True, Just [v]) => lookupST nMap v; (False, _) => lookupST nMap entryTermId; _ => pure Nothing) | Nothing => pure Nothing
        Right items <- pure (orderedSpine ({ stmts := if binding && not dropRet then est0 ++ [mapped] else est0, decls := decls } entry)) | Left _ => pure Nothing
        pure (Just (Cloned addedNodes fixedRgns items mapped next originPairs))
      _ => pure Nothing

data Cursor = AtCut (List SpineItem) (List SpineItem)
record Located (0 u : UOpId) (0 incoming : List SpineItem) where
  constructor FoundAt
  leftRev : List SpineItem
  right : List SpineItem
  0 key : UOpId
  0 matches : So (u == key)
  0 split : incoming = reverseOnto (Execute key :: right) leftRev

seek : (u : UOpId) -> (acc, rest : List SpineItem) -> Maybe (Located u (reverseOnto rest acc))
seek _ _ [] = Nothing
seek u acc (Execute k :: xs) = case choose (u == k) of Left same => Just (FoundAt acc xs k same Refl); Right _ => seek u (Execute k :: acc) xs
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
  ancestors : STRef s (Maybe (Nat, STSet RegionId s))
  retired : STSet UOpId s
  nextNode : STRef s (Bound Definitions)
  nextRegion : STRef s (Bound Regions)

requireReaders : BodyIndex s -> ST s ()
requireReaders ix = do
  pending <- readSTRef ix.pending
  unlessST (null pending) (forEachST pending (indexReaders ix.readers) >> writeSTRef ix.pending [])

export indexBody : FnGraph -> ST s (BodyIndex s)
indexBody g = let n = definitionCapacity g; rCap = regionCapacity g in
  pure (IndexedBody !(loadNodeTblST g.nodes) !(loadRgnTblST g.regions) !(newSTTable rCap) !(newSTRef g.nodes)
          !(newSTTable n) !(newSTTable n) !(newSTRef Nothing) !(newSTBitSet n) !(newSTRef n) !(newSTRef rCap))

export originalSite : BodyIndex s -> UOpId -> ST s Bool
originalSite ix u = map not (testBitST ix.retired u)
export indexedNode : BodyIndex s -> UOpId -> ST s (Maybe UOpNode)
indexedNode ix = lookupST ix.nodes

export discardActuals : BodyIndex s -> List UOpId -> ST s Bool
discardActuals ix roots = discardableST !(readSTRef ix.nextNode) roots (\u => do
  Just n <- indexedNode ix u | Nothing => pure (Just [])
  pure (if floatingRecipe n then discardInputs n else Just []))

export indexedConstructor : BodyIndex s -> RegionId -> UOpId -> ST s (Maybe (Nat, Nat, List UOpId))
indexedConstructor ix r u = do
  rCap <- readSTRef ix.nextRegion
  cached <- readSTRef ix.ancestors
  rVis <- case cached >>= (\(size, bits) => toMaybe (size == rCap.size) bits) of
    Just bits => pure bits
    Nothing => do bits <- newSTBitSet rCap; writeSTRef ix.ancestors (Just (rCap.size, bits)); pure bits
  findKnownConST rCap rVis ix.nodes ix.regions r u

liveReaders : BodyIndex s -> UOpId -> ST s (List UOpId); liveReaders ix u = lookupNatMapOr ix.readers u [] >>= filterListST (originalSite ix)
uniqueReaders : BodyIndex s -> List UOpId -> ST s (List UOpId)
uniqueReaders _ [] = pure []; uniqueReaders _ [u] = pure [u]
uniqueReaders ix us = do
  ids <- filterListST (\u => ifST !(containsST ix.seen u) (pure False) (insertST ix.seen u () >> pure True)) us
  forEachST ids (deleteST ix.seen); pure ids

skipRetired : BodyIndex s -> List UOpId -> ST s (List UOpId)
skipRetired _ [] = pure []; skipRetired ix xs@(u :: us) = ifST !(testBitST ix.retired u) (skipRetired ix us) (pure xs)

export onlyReader : BodyIndex s -> UOpId -> UOpId -> ST s Bool
onlyReader ix arg user = do
  requireReaders ix; rows <- lookupNatMapOr ix.readers arg []
  first :: more <- skipRetired ix rows | [] => deleteST ix.readers arg >> pure False
  rest <- skipRetired ix more; insertST ix.readers arg (first :: rest); pure (null rest && first == user)

position : BodyIndex s -> RegionNode -> ST s (Maybe Cursor)
position ix r = case !(lookupST ix.spines r.rgnId) of
  Just c => pure (Just c); Nothing => pure (either (const Nothing) (Just . AtCut []) (orderedSpine r))

export readBody : BodyIndex s -> FnGraph -> ST s FnGraph
readBody ix g = do
  nodes <- valuesNatMap ix.nodes; regions <- valuesNatMap ix.regions
  finished <- mapListST (\r => map (maybe r (\(AtCut acc rest) => withSpine r (reverseOnto rest acc))) (lookupST ix.spines r.rgnId)) regions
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
  originMap : List (UOpId, UOpId)

export additions : Splice -> List UOpNode
additions = (.added)
export spliceOriginMap : Splice -> List (UOpId, UOpId)
spliceOriginMap = (.originMap)

redirect : UOpId -> UOpId -> UOpNode -> UOpNode; redirect old new n = withNodeSrc n (remapSrc (\x => if x == old then new else x) n.src)

resumeAt : RegionId -> RegionId -> Ty -> Fragment -> ST s Fragment
resumeAt home joinR ty part = do
  let active = foldl (\seen, r => if isValueSubRgnKind r.kind || not (maybe False (`SS.contains` seen) r.parent) then seen else SS.insert r.rgnId seen) (SS.singleton home) part.nested
  calls <- newSTRef (the (SM.SortedMap RegionId UOpId) SM.empty); next <- newSTRef part.next; extra <- newSTVec 4
  code <- mapListST (\n => if not (SS.contains n.home active) then pure n else case n.instr of
    InstReturn => pure (mkTermNode n.nodeId n.home n.src (InstJump joinR)).node
    InstTailCall name => do
      u <- allotST next; modifySTRef calls (SM.insert n.home u)
      ignore (pushSTVec extra (mkStmtNode u ty n.home n.src (InstCall name)).node)
      pure (mkTermNode n.nodeId n.home [u] (InstJump joinR)).node
    _ => pure n) part.code
  more <- toListSTVec extra
  ifST (null more) (pure ({ code := code } part)) $ do
    added <- readSTRef calls
    let nested = map (\r => maybe r (\u => { stmts $= (++ [u]) } r) (SM.lookup r.rgnId added)) part.nested
    pure (Cloned (code ++ more) nested (maybe part.entry (\u => part.entry ++ [Execute u]) (SM.lookup home added)) part.result !(readSTRef next) part.clonedMap)

continuation : BodyIndex s -> UOpNode -> RegionNode -> RegionNode -> UOpId -> List UOpId -> ST s (Maybe (List UOpNode, List RegionNode))
continuation ix site r dest param direct = do
  nCap <- readSTRef ix.nextNode; rCap <- readSTRef ix.nextRegion
  complete <- newSTRef True; childSeeds <- newSTVec 8
  forEachST dest.decls (\(_, k) => ifST (within rCap k) (ignore (pushSTVec childSeeds k)) (writeSTRef complete False))
  changes <- newSTRef []
  movedRes <- visitOnceCheckedST nCap (r.term :: dest.stmts ++ direct) (\u => do
    Just n <- lookupST ix.nodes u | Nothing => writeSTRef complete False >> pure []
    let replaced = redirect site.nodeId param n
    ifST (n.home == r.rgnId)
      (do modifySTRef changes (rehomeNode dest.rgnId replaced ::)
          forEachST (childRegionsOfNode n) (\k => ifST (within rCap k) (ignore (pushSTVec childSeeds k)) (writeSTRef complete False))
          users <- liveReaders ix u
          ifST (null users) (deleteST ix.readers u) (insertST ix.readers u users)
          pure users)
      (do whenST (elem site.nodeId n.src) (modifySTRef changes (replaced ::)); pure []))
  case movedRes of Left _ => writeSTRef complete False; Right _ => pure ()
  touched <- newSTRef []
  childRes <- visitOnceCheckedST rCap !(toListSTVec childSeeds) (\k => do
    Just child <- lookupST ix.regions k | Nothing => writeSTRef complete False >> pure []
    whenST (child.parent == Just r.rgnId) (modifySTRef touched ({ parent := Just dest.rgnId } child ::)); pure [])
  case childRes of Left _ => writeSTRef complete False; Right _ => pure ()
  ifST !(readSTRef complete) (pure (Just (!(readSTRef changes), !(readSTRef touched)))) (pure Nothing)

export spliceAt : BodyIndex s -> FnGraph -> UOpNode -> RegionId -> Maybe (PeelPlan UOpId) -> ST s (Maybe Splice)
spliceAt ix callee site entry arm = do
  Just r <- lookupST ix.regions site.home | Nothing => pure Nothing
  Just (AtCut back rest) <- position ix r | Nothing => pure Nothing
  first <- readSTRef ix.nextNode; fresh <- readSTRef ix.nextRegion
  let copy = clone callee r.rgnId entry site.src arm
  case site.instr of
    InstTailCall _ => do
      True <- pure (site.nodeId == r.term) | False => pure Nothing
      Just part <- copy CloneExit first fresh | Nothing => pure Nothing
      requireReaders ix
      pure (Just (Insert site Nothing [] part.code ({ term := part.result } r) (AtCut (reverseOnto (reverseOnto back rest) part.entry) []) part.nested part.next part.clonedMap))
    InstCall _ => do
      Just hit <- pure (seek site.nodeId back rest) | Nothing => pure Nothing
      let joined = maybe (length callee.regions > 1) (\p => length p.armRegions > 1) arm
      ifST joined
        (do let (param, free) = allot first
                (join, freeRegions) = allot fresh
            Just fragment <- copy CloneExit free freeRegions | Nothing => pure Nothing
            requireReaders ix; part <- resumeAt r.rgnId join site.ty fragment
            let dest = regionFromSpine join (Just r.rgnId) RgnJoin [MkBlockArg param site.ty Owned] hit.right r.term
            direct <- liveReaders ix site.nodeId
            Just (updates, parents) <- continuation ix site r dest param direct | Nothing => pure Nothing
            pure (Just (Insert site (Just (param, direct)) updates part.code ({ term := part.result } r)
                               (AtCut (reverseOnto (Declare join :: hit.leftRev) part.entry) []) (dest :: (parents ++ part.nested)) part.next part.clonedMap)))
        (do Just part <- copy (BindCall site.ty) first fresh | Nothing => pure Nothing
            requireReaders ix; direct <- liveReaders ix site.nodeId; users <- uniqueReaders ix direct
            Just changed <- mapStrictST (\u => map (map (redirect site.nodeId part.result)) (lookupST ix.nodes u)) users | Nothing => pure Nothing
            pure (Just (Insert site (Just (part.result, direct)) changed part.code r (AtCut (reverseOnto hit.leftRev part.entry) hit.right) part.nested part.next part.clonedMap)))
    _ => pure Nothing

export publish : BodyIndex s -> Splice -> ST s ()
publish ix edit = do
  let old = edit.removed.nodeId
  setBitST ix.retired old; deleteST ix.readers old
  whenJustST edit.substitute (\(v, users) => unlessST (null users) (modifyST ix.readers v (\xs => Just (users ++ fromMaybe [] xs))))
  whenJustST (Just old) (deleteST ix.nodes)
  forEachST edit.changed (\x => insertST ix.nodes x.nodeId x)
  forEachST edit.added (\x => insertST ix.nodes x.nodeId x >> indexReaders ix.readers x)
  insertST ix.spines edit.owner.rgnId edit.cut
  forEachST (edit.owner :: edit.written) (\x => insertST ix.regions x.rgnId x)
  modifySTRef ix.nextRegion (\b => spanning (.rgnId) b edit.written)
  writeSTRef ix.nextNode edit.next

-- ---------------------------------------------------------------------------
-- 3. Constructor-opening worker specialization planner (Workers)
-- ---------------------------------------------------------------------------

public export
data InlineFailure = DemandFailure VerifyError | PlanFailure VerifyError | InlineFailureAtLink VerifyError | InlineResidualFrontier Nat | InlineRewriteFailed RewriteError

public export
Show InlineFailure where
  show (DemandFailure e) = "cannot plan constructor demand: " ++ show e
  show (PlanFailure e) = "verify failed at constructor-plan(PostDefunc): " ++ show e
  show (InlineFailureAtLink e) = "verify failed at inline(PostDefunc): " ++ show e
  show (InlineResidualFrontier n) = "inline frontier non-empty at stop: " ++ show n
  show (InlineRewriteFailed e) = "local rewrite failed during inline: " ++ show e

export isSelfCall : FnId -> UOpNode -> Bool
isSelfCall nm n = maybe False ((== nm) . (.callee)) (directCall n)

data OpenMode : OwnershipMode -> Type where ModeOwned : OpenMode Owned; ModeBorrow : OpenMode Borrow
openMode : (m : OwnershipMode) -> Maybe (OpenMode m); openMode Owned = Just ModeOwned; openMode Borrow = Just ModeBorrow; openMode Unique = Nothing

fieldAllowed : TypeEnv -> {0 m : OwnershipMode} -> OpenMode m -> Ty -> Bool
fieldAllowed _ ModeOwned t = not (isStrictlyLinearTy t)
fieldAllowed env ModeBorrow t = isUnboxedScalar t && isSendTy env t

checkPayload : ConstructorRows -> TypeEnv -> {0 mode : OwnershipMode} -> OpenMode mode -> Nat -> UOpNode -> Nat -> Either (Maybe OptDeclineReason) ConstructorPayload
checkPayload rows env om sid n uses = case matchPayload rows sid n of
  Nothing => Left Nothing
  Just p@(MkPayload _ []) => Right p
  Just p@(MkPayload _ fs) => if uses /= 1 then Left (Just DeclClosMultiUseVal) else if all (fieldAllowed env om . fst) fs then Right p else Left (Just DeclClosFieldNotAllowed)

data ParamArg = PassArg BlockArg UOpId | OpenArg BlockArg Nat OrigConId ConstructorPayload

argFormal : ParamArg -> BlockArg; argFormal (PassArg a _) = a; argFormal (OpenArg a _ _ _) = a
argOpening : ParamArg -> Maybe (Nat, Nat, Nat, OrigConId)
argOpening (PassArg _ _) = Nothing; argOpening (OpenArg _ sid site (MkPayload c pfs)) = Just (sid, c, length pfs, site)

actuals : List ParamArg -> List UOpId
actuals [] = []; actuals (PassArg _ u :: ps) = u :: actuals ps; actuals (OpenArg _ _ _ (MkPayload _ fs) :: ps) = map snd fs ++ actuals ps

bindFormals : Bound Definitions -> List BlockArg -> List ParamArg -> Maybe (List BlockArg, List (UOpId, Nat, Nat, OrigConId, List UOpId))
bindFormals _ [] [] = Just ([], [])
bindFormals fresh (ra :: ras) (p :: rest) =
  let fa = argFormal p in if fa.argId /= ra.argId || argSpec fa /= argSpec ra then Nothing else case p of
    PassArg a _ => map (\(fs, os) => (a :: fs, os)) (bindFormals fresh ras rest)
    OpenArg a sid site (MkPayload cid pfs) =>
      let fs = freshArgs fresh (map (\(t, _) => (t, a.argMode)) pfs)
      in map (\(mfs, mos) => (fs ++ mfs, (a.argId, sid, cid, site, map argId fs) :: mos)) (bindFormals (spanning (.argId) fresh fs) ras rest)
bindFormals _ _ _ = Nothing

specializeST : FnId -> String -> FnGraph -> List ParamArg -> SM.SortedMap UOpId OrigConId -> ST s (Either InlineFailure (FnGraph, SM.SortedMap UOpId OrigConId))
specializeST fn name f args calConMap = do
  Just (formals, opened) <- pure (fastRootRegion f >>= (\r => bindFormals (definitionCapacity f) r.args args))
    | Nothing => pure (Left (PlanFailure (ErrInFunction name (ErrBadRootRegion f.root))))
  let om = SM.fromList (map (\o@(u, _, _, _, _) => (u, o)) opened)
      (sub, tags) = foldl (\st@(sb, tg), n => case (n.instr, n.src) of
        (InstTag, [p]) => maybe st (\(_, _, c, _, _) => (sb, SM.insert n.nodeId c tg)) (SM.lookup p om)
        (InstField s c fi, [p]) => maybe st (\fv => (SM.insert n.nodeId fv sb, tg)) (SM.lookup p om >>= (\(_, os, oc0, _, fs) => if os == s && oc0 == c then listNth fi fs else Nothing))
        _ => st) (the (SM.SortedMap UOpId UOpId, SM.SortedMap UOpId Nat) (SM.empty, SM.empty)) f.nodes
      nodes1 = mapMaybe (\n => case SM.lookup n.nodeId tags of
        Just c => Just (knownTag n c)
        Nothing => if isJust (SM.lookup n.nodeId sub) then Nothing
                   else let n1 = withNodeSrc n (remapSrc (\u => fromMaybe u (SM.lookup u sub)) n.src)
                        in Just (if isSelfCall f.fnId n1 then retargetCall n1 fn (concatMap (\u => maybe [u] (\(_, _, _, _, fs) => fs) (SM.lookup u om)) n1.src) else n1)) f.nodes
      rgns1 = map (\r => let r1 = retainBindings r (filter (\u => isNothing (SM.lookup u sub) && isNothing (SM.lookup u tags)) r.stmts) in if r1.rgnId == f.root then { args := formals } r1 else r1) f.regions
  Right folded <- foldLocalST LocalSwitches (MkFnGraph fn name f.retTy f.root nodes1 rgns1) | Left rwErr => pure (Left (InlineRewriteFailed rwErr))
  let g2 = folded.graph
      unused = if null opened then om else foldl (\m, n => foldl (flip SM.delete) m n.src) om g2.nodes
      rebuilt = filter (\(u, _, _, _, _) => isNothing (SM.lookup u unused)) opened
      conMap1 = foldl (\m, (u, _, _, site, _) => SM.insert u site m) calConMap rebuilt
  pure . Right $ (, conMap1) $ case (rebuilt, fastRootRegion g2) of
    (need@(_ :: _), Just r0) =>
      let built = map (\(u, s, c, _, fs) => if null fs then ((mkPureNode u (TSum s) g2.root [] (InstConst (CAtom s c))).node, Nothing) else ((mkStmtNode u (TSum s) g2.root fs (InstCon s c FreshCell)).node, Just u)) need
      in { nodes := map Builtin.fst built ++ g2.nodes, regions := replaceRegion (insertBindings r0 (mapMaybe Builtin.snd built ++ r0.stmts)) g2.regions } g2
    _ => g2

export seedModuleCons : UIRModule -> SM.SortedMap FnId (SM.SortedMap UOpId OrigConId)
seedModuleCons m = foldl (\acc, fg => SM.insert fg.fnId (foldl (\cm, nd => if isJust (matchConOrAtom nd) then SM.insert nd.nodeId (fg.fnId, nd.nodeId) cm else cm) SM.empty fg.nodes) acc) SM.empty m.fns

export baseOrigin : FnGraph -> SpecOrigin
baseOrigin f = baseOriginOf f.fnId (maybe 0 (length . (.args)) (fastRootRegion f))

data DemandUse = Inspect | ForwardAtom
data ConsumerSlot = PlainSlot BlockArg | ObservedSlot DemandUse BlockArg Nat OwnershipMode
isActiveSlot : ConsumerSlot -> Bool; isActiveSlot (PlainSlot _) = False; isActiveSlot _ = True

export data Reservation = RetiredSpec | LiveSpec FnId
public export SpecCache : Type
SpecCache = SM.SortedMap SpecKey Reservation
carrySpec : FnFacts (Maybe (FnGraph, Bool)) -> Reservation -> Reservation
carrySpec _ RetiredSpec = RetiredSpec; carrySpec bodies live@(LiveSpec fn) = maybe RetiredSpec (const live) (factAt bodies fn)

record Planner (0 s : Type) (rows : ConstructorRows) (env : TypeEnv) where
  constructor Search
  nameFor : FnId -> String
  originals : FnFacts (Maybe (FnGraph, Bool))
  promised : VisitedView FnId s
  consumers : STMap FnId s (Maybe (List ConsumerSlot))
  emit : STRef s (SpecCache, List FnGraph, Bound Functions, InlineStats, SM.SortedMap FnId SpecOrigin, SM.SortedMap FnId (SM.SortedMap UOpId OrigConId))
  optNotes : OptNoteLog s
  error : STRef s (Maybe InlineFailure)

data SlotUse = Watching Nat Nat Nat (Maybe DemandUse)

consumerST : FnGraph -> ST s (Maybe (List ConsumerSlot))
consumerST f = do
  Just root <- pure (fastRootRegion f) | Nothing => pure Nothing
  let candidates = mapMaybe (\(k, MkBlockArg aid ty _) => case ty of TSum sid => Just (aid, Watching k sid 0 Nothing); _ => Nothing) (indexFrom 0 root.args)
  False <- pure (null candidates) | True => pure Nothing
  uses <- fromListNatMap (spanning fst emptyBound candidates) candidates
  calls <- foldListST (\num, n =>
    if isSelfCall f.fnId n then do
      forEachST (indexFrom 0 n.src) (\(i, u) => modifyST uses u (\cur => do Watching k sid hits seen <- cur; if i == k then Just (Watching k sid (S hits) seen) else Nothing))
      pure (S num)
    else do
      forEachST n.src (\u => modifyST uses u (\cur => do
        Watching k sid hits prev <- cur
        let seen = Just (Watching k sid hits (prev <|> Just Inspect))
        case n.instr of InstTag => seen; InstCall _ => Just (Watching k sid hits (Just ForwardAtom)); InstField s _ _ => if s == sid then seen else Nothing; _ => Nothing))
      pure num) Z f.nodes
  slots <- mapListST (\a => case a of
    MkBlockArg aid (TSum sid) am => do
      Just (Watching _ _ hits (Just use)) <- lookupST uses aid | _ => pure (PlainSlot a)
      False <- pure (case (use, calls) of (ForwardAtom, Z) => True; _ => False) | _ => pure (PlainSlot a)
      pure (if isJust (openMode am) && hits == calls then ObservedSlot use a sid am else PlainSlot a)
    _ => pure (PlainSlot a)) root.args
  pure (if any isActiveSlot slots then Just slots else Nothing)

openingNode : CallScope s -> DemandUse -> UOpNode -> ST s (Maybe UOpNode)
openingNode scope use n = case (n.instr, n.src) of
  (InstField sid cid 0, [base]) => do
    Just 1 <- readIdTable scope.uses base | _ => pure Nothing
    Just parent <- lookupST scope.nodes base | _ => pure Nothing
    (InstCon t c FreshCell, [x]) <- pure (parent.instr, parent.src) | _ => pure Nothing
    True <- pure (t == sid && c == cid && parent.home == n.home) | False => pure Nothing
    Just leaf <- lookupST scope.nodes x | _ => pure Nothing
    InstConst (CAtom _ _) <- pure leaf.instr | _ => pure Nothing
    pure (Just leaf)
  (InstConst (CAtom _ _), _) => pure (Just n)
  _ => pure $ case use of Inspect => Just n; ForwardAtom => Nothing

argument : {rows : ConstructorRows} -> {env : TypeEnv} -> Planner s rows env -> String -> CallScope s ->
           SM.SortedMap UOpId OrigConId -> UOpNode -> ((ConsumerSlot, (FormalPath, List OrigConId)), UOpId) -> ST s ParamArg
argument st callerNm scope callerCons site ((ObservedSlot use a sid am, (_, ancSites)), u) = do
  let pass = PassArg a u
  Just om <- pure (openMode am) | Nothing => pure pass
  Just actual <- lookupST scope.nodes u | Nothing => pure pass
  True <- pure (actual.home == site.home) | False => pure pass
  Just n <- openingNode scope use actual | Nothing => pure pass
  True <- pure (n.home == site.home) | False => pure pass
  Just uses <- readIdTable scope.uses u | Nothing => pure pass
  Just origSite <- pure (SM.lookup n.nodeId callerCons) | Nothing => pure pass
  case checkPayload rows env om sid n uses of
    Left mWhy => maybe (pure ()) (\why => emitOptNoteST st.optNotes PassClosureSpec callerNm (SubjNode n.nodeId) (OptDeclined why)) mWhy >> pure pass
    Right pay => pure (if admitConOpening origSite ancSites then OpenArg a sid origSite pay else pass)
argument _ _ _ _ _ ((PlainSlot a, _), u) = pure (PassArg a u)

hasUniqueRgn : FnGraph -> Bool; hasUniqueRgn f = any (\r => any (\a => a.argMode == Unique) r.args) f.regions

keepsPromises : Planner s rows env -> FnGraph -> FnGraph -> ST s Bool
keepsPromises st orig spec = do
  needed <- foldListST (\acc, n => do
    Just ct <- pure (directCall n) | Nothing => pure acc
    if !(memberVisited st.promised ct.callee) then pure (SM.insert ct.callee () acc) else pure acc) SM.empty orig.nodes
  pure (null needed || null (foldl (\acc, n => maybe acc (\ct => SM.delete ct.callee acc) (directCall n)) needed spec.nodes))

requestSpec : Planner s rows env -> FnGraph -> List ParamArg -> ST s (Maybe FnId)
requestSpec st body args = do
  let slotOps = map argOpening args
  True <- pure (any isJust slotOps) | False => pure Nothing
  (sel, ws, end, sts, origs, conMap) <- readSTRef st.emit
  let calOrigin = fromMaybe (baseOrigin body) (SM.lookup body.fnId origs)
      newPat = mergeSpecPatPositional calOrigin.pat calOrigin.slotPaths slotOps
      key = (calOrigin.origFn, newPat)
  case SM.lookup key sel of
    Just (LiveSpec w) => pure (Just w)
    _ => do
      let (fn, next) = allot end
          calCons = fromMaybe SM.empty (SM.lookup body.fnId conMap)
      Right (made, madeCons) <- specializeST fn (st.nameFor fn) body args calCons | Left err => writeSTRef st.error (Just err) >> pure Nothing
      let MkCompactedMap f carriedCons = compactInlineMap madeCons made
          newOrigin = MkSpecOrigin calOrigin.origFn newPat (extendSlotPositional calOrigin.slotPaths slotOps)
      if not !(keepsPromises st body f) then pure Nothing
        else writeSTRef st.emit (SM.insert key (LiveSpec fn) sel, f :: ws, next, { specsCreated $= S } sts, SM.insert fn newOrigin origs, SM.insert fn carriedCons conMap) $> Just fn

planBody : {rows : ConstructorRows} -> {env : TypeEnv} -> Planner s rows env -> CallEdges s m -> STRef s Bool ->
           {ds : Declarations} -> Function PhPostDefunc ds -> ST s (Function PhPostDefunc ds)
planBody st edges editedRef held = do
  let f = held.graph
  False <- pure (null !(calleesST edges f.fnId) || isGpuKernelFn f) | True => pure held
  (_, _, _, _, known, sites) <- readSTRef st.emit
  Just callerCons <- pure (SM.lookup f.fnId sites) | Nothing => pure held
  False <- pure (null callerCons) | True => pure held
  scope <- indexScope f; changed <- newSTRef False
  visitCalls scope f (\site, _ => do
    Just ct <- pure (directCall site) | Nothing => pure ()
    Just (cal, True) <- pure (factAt st.originals ct.callee) | _ => pure ()
    mc <- lookupST st.consumers cal.fnId >>= maybe (consumerST cal >>= (\c => insertST st.consumers cal.fnId c >> pure c)) pure
    whenJustST mc (\calSlots => whenST (length site.src == length calSlots) $ do
      let calOrigin = fromMaybe (baseOrigin cal) (SM.lookup cal.fnId known)
      whenST (length calOrigin.slotPaths == length calSlots) $ do
        args <- mapListST (argument st f.fnName scope callerCons site) (zip (zip calSlots calOrigin.slotPaths) site.src)
        whenJustST !(requestSpec st cal args) (\fn =>
          emitOptNoteST st.optNotes PassClosureSpec f.fnName (SubjCallee cal.fnName) (OptApplied AppClosureSpecialized) >>
          writeSTRef changed True >> insertST scope.nodes site.nodeId (retargetCall site fn (actuals args)))))
  True <- readSTRef changed | False => pure held
  writeSTRef editedRef True
  ns <- mapListST (\n => lookupNatMapOr scope.nodes n.nodeId n) f.nodes
  (sel, ws, end, sts, origs, conMap) <- readSTRef st.emit
  let MkCompactedMap c carried = compactInlineMap callerCons ({ nodes := ns } f)
  writeSTRef st.emit (sel, ws, end, sts, origs, SM.insert f.fnId carried conMap)
  pure (fresh c)

export
planWorkersWith : ((q : Program PhPostDefunc imports) -> LinkedProof PhPostDefunc imports (programModule q) ->
                   (0 pinned : q.roots = roots) -> ConstructorRows -> InlineStats -> Bound Functions ->
                   List FnId -> SM.SortedMap FnId SpecOrigin -> SM.SortedMap FnId (SM.SortedMap UOpId OrigConId) ->
                   SpecCache -> plan) ->
                  OptNotesConfig -> SM.SortedMap FnId SpecOrigin ->
                  SM.SortedMap FnId (SM.SortedMap UOpId OrigConId) -> SpecCache ->
                  (p : Program PhPostDefunc imports) -> (demands : Demands) ->
                  (0 observed : demandProgram demands = programModule p) ->
                  LinkedProof PhPostDefunc imports (programModule p) -> (0 pinned : p.roots = roots) ->
                  Either InlineFailure (plan, List OptNote)
planWorkersWith make cfg priorOrigins priorCons priorSpecs p demands _ valid pinned = runST (\s => do
  let m = programModule p
      used = moduleLabels m
      label = \fn => freshLabel used ("__idris_demand_" ++ show fn.ordinal)
      rows = constructorRows m.sums
  edges <- callEdgesST {s} m; promised <- carriersST hasUniqueRgn m edges
  (targets, fixed) <- foldListST (\(ts, roots), f => let local = privateBoundary demands f.fnId in
    pure ((f.fnId, Just (f, local && not (hasUniqueRgn f))) :: ts, if local then roots else f.fnId :: roots)) ([], []) m.fns
  err <- newSTRef (the (Maybe InlineFailure) Nothing)
  let current = factsFrom Nothing m.nextFn targets
  st <- pure (Search {rows} {env = moduleTypeEnvOf m} label current promised !(newSTTable m.nextFn)
    !(newSTRef (map (carrySpec current) priorSpecs, [], m.nextFn, emptyInlineStats, priorOrigins, priorCons)) !(newOptNoteLog cfg) err)
  editedRef <- newSTRef False
  bodies <- mapListST (planBody st edges editedRef) p.bodies
  Nothing <- readSTRef err | Just e => pure (Left e)
  (specs, ws, end, stats, origins, conMap) <- readSTRef st.emit
  if not !(readSTRef editedRef)
    then pure (Right (make p valid pinned rows stats m.nextFn fixed origins conMap specs, !(readOptNotesST st.optNotes)))
    else do
      let updated = bodies ++ map fresh (reverse ws)
      Right ok' <- pure (linkProgram (withBodies p end updated)) | Left e => pure (Left (PlanFailure e))
      pure (Right (make (withBodies p end updated) ok' pinned rows stats m.nextFn fixed origins conMap specs, !(readOptNotesST st.optNotes))))
