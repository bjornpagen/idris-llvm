-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Expand reset/reuse and check its branch-local ownership transfers.
module UOp.Pass.ExpandReuse

import Data.Bits
import Data.DPair
import Data.Nat
import Data.List
import Data.Maybe
import Data.SortedSet as SS
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Types
import UOp.Pass.Layout
import UOp.Pass.Destination
import UOp.Pass.Graph
import UOp.Pass.STTables
import UOp.Props
import public UOp.Pass.ExpandReuse.Ledger

%hide Prelude.(>>)
%default total

-- Sparse BodyTx-backed editor (zero STFnArena/homes/children duplication).

record ReuseTx (0 s : Type) (0 ph : Phase) (0 ds : Declarations) where
  constructor MkReuseTx
  tx         : BodyTx s ph ds
  users      : STMap UOpId s (List UOpId)
  nodesByRgn : STMap RegionId s (List UOpId)

usersOfST : ReuseTx s ph ds -> UOpId -> ST s (List UOpId)
usersOfST st at = lookupNatMapOr st.users at [] >>= filterListST (\u => map isJust (txNodeST st.tx u))

unlinkSlot : Id space -> Maybe (List (Id space)) -> Maybe (List (Id space))
unlinkSlot _ Nothing = Nothing
unlinkSlot u (Just xs) = Just (filter (\x => not (x == u)) xs)

putNodeST : ReuseTx s ph ds -> UOpNode -> ST s ()
putNodeST st nd = do
  Just old <- txNodeST st.tx nd.nodeId
    | Nothing => do
        indexReaders st.users nd
        consNatMap st.nodesByRgn nd.home nd.nodeId
        txPutNodeST st.tx nd
  unlessST (old.src == nd.src) $ do
    forEachST old.src (\v => modifyST st.users v (unlinkSlot old.nodeId))
    indexReaders st.users nd
  unlessST (old.home == nd.home) (consNatMap st.nodesByRgn nd.home nd.nodeId)
  txPutNodeST st.tx nd

initReuseTxST : CheckedBody ph ds -> ST s (ReuseTx s ph ds)
initReuseTxST cb = do
  tx <- thawBodyST cb
  users <- newSTNatMap !(txNodeBoundST tx)
  nodesByRgn <- newSTNatMap !(txRgnBoundST tx)
  forEachST (checkedGraph cb).nodes (\nd => indexReaders users nd >> consNatMap nodesByRgn nd.home nd.nodeId)
  pure (MkReuseTx tx users nodesByRgn)

numberClone : ReuseTx s ph ds -> STMap UOpId s UOpId -> UOpId -> ST s ()
numberClone st nm u = do
  False <- containsST nm u | True => pure ()
  v <- txFreshNodeST st.tx
  insertST nm u v

freshStmtNodeST : ReuseTx s ph ds -> (ty : Ty) -> RegionId -> (xs : List UOpId) -> (ins : Instruction) ->
                  {auto 0 ok : opRole (instructionOp ins) = RoleStmt} ->
                  {auto 0 arity : Fits ins xs} -> {auto 0 result : Concludes ins ty} -> ST s UOpId
freshStmtNodeST st ty home srcs ins {ok} = do
  nid <- txFreshNodeST st.tx
  let nd = (mkStmtNode nid ty home srcs ins {ok}).node
  indexReaders st.users nd
  consNatMap st.nodesByRgn home nid
  txPutNodeST st.tx nd
  pure nid

freshTermNodeST : ReuseTx s ph ds -> RegionId -> (xs : List UOpId) -> (ins : Instruction) ->
                  {auto 0 ok : opRole (instructionOp ins) = RoleTerm} ->
                  {auto 0 arity : Fits ins xs} -> ST s UOpId
freshTermNodeST st home srcs ins {ok} = do
  nid <- txFreshNodeST st.tx
  let nd = (mkTermNode nid home srcs ins {ok}).node
  indexReaders st.users nd
  consNatMap st.nodesByRgn home nid
  txPutNodeST st.tx nd
  pure nid

fullDropsST : ReuseTx s ph ds -> ST s Nat
fullDropsST st = txFoldNodesST st.tx 0 (\i, nd => case nd.instr of InstDrop DropFull => S i; _ => i)

remapIdsST : STMap UOpId s UOpId -> List UOpId -> ST s (List UOpId)
remapIdsST nm = mapListST (\u => lookupNatMapOr nm u u)

lookupNodesST : ReuseTx s ph ds -> List UOpId -> ST s (List UOpNode)
lookupNodesST st = map reverse . foldListST (\ns, u => map (maybe ns (:: ns)) (txNodeST st.tx u)) []

subtreeST : ReuseTx s ph ds -> Bound Regions -> List RegionId -> ST s (Maybe (VisitedView RegionId s, List RegionNode))
subtreeST st cap roots = do
  found <- newSTRef (the (List RegionNode) [])
  res <- visitOnceCheckedST cap roots (\r => do
    Just rn <- txRegionST st.tx r | Nothing => pure []
    modifySTRef found (rn ::)
    foldListST (\acc, u => do
      Just nd <- txNodeST st.tx u | Nothing => pure acc
      pure (childRegionsOfNode nd ++ acc)) (map snd rn.decls) (rn.term :: rn.stmts))
  case res of
    Left _ => pure Nothing
    Right inside => map (\rs => Just (inside, sortBy (\a, b => compare a.rgnId b.rgnId) rs)) (readSTRef found)

regionNodesST : ReuseTx s ph ds -> List RegionNode -> ST s (List UOpNode)
regionNodesST st regions = do
  seen <- newSTRef (the (SS.SortedSet UOpId) SS.empty)
  out <- newSTVec 16
  forEachST regions (\r => do
    uids <- lookupNatMapOr st.nodesByRgn r.rgnId []
    forEachST uids (\u => do
      s <- readSTRef seen
      unlessST (SS.contains u s) $ do
        Just nd <- txNodeST st.tx u | Nothing => pure ()
        whenST (nd.home == r.rgnId) $ do
          writeSTRef seen (SS.insert u s)
          ignore (pushSTVec out nd)))
  map (sortBy (\a, b => compare a.nodeId b.nodeId)) (toListSTVec out)

makeCloneBitsST : Bound Definitions -> List UOpId -> List UOpNode -> ST s (STSet UOpId s)
makeCloneBitsST nCap ids nds = do
  bs <- newSTBitSet nCap; forEachST ids (setBitST bs); forEachST nds (\n => setBitST bs n.nodeId); pure bs

editKnownTagST : LayoutTable -> ReuseTx s ph ds -> Nat -> RegionId -> UOpId -> ST s (Maybe KnownTag)
editKnownTagST layouts st =
  inferKnownTagWithST layouts (txNodeST st.tx) (map (map defTy) . txDefST st.tx) (txRegionST st.tx)

isFieldConsumeOp : Instruction -> Bool
isFieldConsumeOp ins@(InstAlloc _) = instrRetainsInSlot ins
isFieldConsumeOp InstWhere         = True
isFieldConsumeOp (InstGuard _ _ _) = True
isFieldConsumeOp (InstExtCall _)   = True
isFieldConsumeOp (InstLambda _ _)  = False
isFieldConsumeOp (InstHole h)      = case h of HoleFill => True; _ => False
isFieldConsumeOp InstDup           = False
isFieldConsumeOp (InstFrameOp _ _) = False
isFieldConsumeOp (InstSync _)      = False
isFieldConsumeOp (InstShuffle _)   = False
isFieldConsumeOp ins               = case (instrProps ins).memory of IMemPure => False; _ => True

isEffectBarrier : UOpNode -> Bool
isEffectBarrier n = case n.instr of
  InstCall _ => True
  InstExtCall _ => True
  InstGuard _ _ _ => True
  InstStore => True
  InstExchange _ _ => True
  InstArrayUpdate _ => True
  InstSync _ => True
  InstCrash _ _ => True
  InstMemoForce _ => True
  _ => False

isCellBarrier : UOpId -> UOpNode -> Bool
isCellBarrier xId nd =
  not (null (childRegionsOfNode nd))
  || isEffectBarrier nd
  || (elem xId nd.src && (nd.op == OpDup || isFieldConsumeOp nd.instr))

fieldIdxOfCellST : ReuseTx s ph ds -> UOpId -> KnownTag -> UOpId -> ST s (Maybe (Nat, Ty))
fieldIdxOfCellST st xId kt uid = map (\mnd => mnd >>= (\nd => case (nd.instr, nd.src) of
  (InstField sid cid fi, [c]) => if c == xId && sid == kt.sumId && cid == kt.ctorId then Just (fi, nd.ty) else Nothing
  _ => Nothing)) (txNodeST st.tx uid)

-- A call can split this region into two functions. Only reads in the
-- same uninterrupted suffix can witness a reset or supply a removed dup.
unpackReadsST : LayoutTable -> ReuseTx s ph ds -> UOpId -> KnownTag -> List UOpId ->
                ST s (STNatMap s UOpId, List FieldTransfer)
unpackReadsST layouts st xId kt preRev = do
  let size = S (foldl (\m, sl => max m sl.logicalIdx) 0 (ctorFields kt.ctor))
  blocked <- newSTBitSet size
  reads <- newSTNatMap size
  candidates <- walk reads blocked preRev []
  transfers <- filterListST (\t => map (== Just t.projectionId) (lookupST reads t.fieldIdx)) candidates
  pure (reads, transfers)
  where
    walk : STNatMap s UOpId -> STBitSet s -> List UOpId -> List FieldTransfer -> ST s (List FieldTransfer)
    walk _ _ [] acc = pure acc
    walk reads blocked (uid :: rest) acc = do
      Just nd <- txNodeST st.tx uid | Nothing => pure acc
      False <- pure (isCellBarrier xId nd) | True => pure acc
      case (nd.instr, nd.src) of
        (InstField sid cid i, [x]) => do
          whenST (x == xId && sid == kt.sumId && cid == kt.ctorId) $
            unlessST !(containsST reads i) (insertST reads i uid)
          walk reads blocked rest acc
        (InstDup, [v]) => do
          Just (i, ty) <- fieldIdxOfCellST st xId kt v | Nothing => walk reads blocked rest acc
          used <- testBitST blocked i
          setBitST blocked i
          walk reads blocked rest (if used || not (isTrackedLayoutTy ty layouts) then acc else Transfer i v uid :: acc)
        _ => do
          whenST (isFieldConsumeOp nd.instr) $ forEachST nd.src (\v =>
            whenJustST !(fieldIdxOfCellST st xId kt v) (\p => setBitST blocked (fst p)))
          walk reads blocked rest acc

emitHotUnpackPrefixST : LayoutTable -> UOpId -> KnownTag -> List FieldTransfer ->
                        STNatMap s UOpId -> RegionId -> ReuseTx s ph ds -> ST s (UOpId, List UOpId)
emitHotUnpackPrefixST layouts xId kt absorbed existing hotR st = do
  loads <- newSTVec 8
  drops <- newSTVec 8
  grants <- mapListST (\sl => do
    Nothing <- pure (transferred sl.logicalIdx absorbed) | Just u => pure u
    v <- case !(lookupST existing sl.logicalIdx) of
      Just u => pure u
      Nothing => do
        u <- freshStmtNodeST st sl.ty hotR [xId] (InstField kt.sumId kt.ctorId sl.logicalIdx) {result = Refl}
        ignore (pushSTVec loads u)
        pure u
    drop <- freshStmtNodeST st TUnit hotR [v] (InstDrop DropFull)
    ignore (pushSTVec drops drop)
    pure v) (transferSlots layouts kt)
  tok <- freshStmtNodeST st TReuseTok hotR (xId :: grants) (InstReset (TakeFields kt.sumId kt.ctorId))
  ls <- toListSTVec loads
  ds <- toListSTVec drops
  pure (tok, ls ++ (tok :: ds))

emitColdUnsharePrefixST : UOpId -> List FieldTransfer -> RegionId -> ReuseTx s ph ds -> ST s (List UOpId)
emitColdUnsharePrefixST xId absorbed coldR st = do
  copies <- mapListST (\x => freshStmtNodeST st TUnit coldR [x.projectionId] InstDup) absorbed
  unshare <- freshStmtNodeST st TUnit coldR [xId] (InstDrop DropUnshare)
  pure (copies ++ [unshare])

visitSlice : ReuseTx s ph ds -> RegionId -> List UOpId -> (UOpNode -> ST s ()) -> ST s (Maybe (VisitedView UOpId s))
visitSlice st curR roots visit = do
  cap <- txNodeBoundST st.tx
  res <- visitOnceCheckedST cap roots (\u => do
    whenJustST !(txNodeST st.tx u) visit
    deps <- lookupNatMapOr st.users u []
    filterListST (\v => map (maybe False (\n => n.home == curR && floatingRecipe n)) (txNodeST st.tx v)) deps)
  pure (either (const Nothing) Just res)

record TailPlan where
  constructor SealedTail
  owner     : RegionId
  remaining : List (Nat, RegionId)
  rest      : List UOpId
  final     : UOpId
  moved     : List UOpNode
  children  : List RegionId

planTailST : ReuseTx s ph ds -> RegionNode -> List UOpId -> List UOpId ->
             Maybe UOpId -> ST s (Maybe TailPlan)
planTailST st rn keep post param = do
  let roots = rn.term :: post
  moving <- newSTRef (the (List UOpNode) [])
  Just moved <- visitSlice st rn.rgnId (maybe roots (:: roots) param) (\n => modifySTRef moving (n ::)) | Nothing => pure Nothing
  True <- allListST (\u => not <$> memberVisited moved u) keep | False => pure Nothing
  nodes <- readSTRef moving
  let cut = minus (length rn.stmts) (length post)
      tailDecls = mapMaybe (\(pos, r) => if pos >= cut then Just (minus pos cut, r) else Nothing) rn.decls
      kids = map snd tailDecls ++ concatMap childRegionsOfNode nodes
  cap <- txRgnBoundST st.tx
  kidSet <- newSTBitSet cap
  forEachST kids (\k => whenST (k /= rn.rgnId && within cap k) (setBitST kidSet k))
  vis <- newSTBitSet cap
  dirty <- newSTVec 8
  True <- closed moved kidSet vis dirty cap nodes | False => pure Nothing
  pure (Just (SealedTail rn.rgnId tailDecls post rn.term nodes kids))
  where
    below : STSet RegionId s -> STSet RegionId s -> STVec s RegionId -> Bound Regions -> RegionId -> ST s Bool
    below kidSet vis dirty cap atR =
      ifST (atR == rn.rgnId) (pure False) $ do
        curRef <- newSTRef atR
        hitRef <- newSTRef False
        _ <- whileFuelST (S cap.size) $ do
          r <- readSTRef curRef
          ifST (r.ordinal >= cap.size) (pure False) $ do
            False <- testBitST vis r | True => pure False
            setBitST vis r
            ignore (pushSTVec dirty r)
            ifST !(testBitST kidSet r) (writeSTRef hitRef True >> pure False) $ do
              Just reg <- txRegionST st.tx r | Nothing => pure False
              case reg.parent of
                Nothing => pure False
                Just p => ifST (p == rn.rgnId) (pure False) (writeSTRef curRef p >> pure True)
        nD <- lenSTVec dirty
        forRangeST 0 nD (\i => whenJustST !(readSTVec dirty i) (clearBitST vis))
        clearSTVec dirty
        readSTRef hitRef

    checkUses : VisitedView UOpId s -> STSet RegionId s -> STSet RegionId s -> STVec s RegionId ->
                Bound Regions -> List UOpId -> ST s Bool
    checkUses _ _ _ _ _ [] = pure True
    checkUses moved kidSet vis dirty cap (u :: us) = do
      ifST !(memberVisited moved u) (checkUses moved kidSet vis dirty cap us) $ do
        Just user <- txNodeST st.tx u | Nothing => checkUses moved kidSet vis dirty cap us
        let False = user.home == rn.rgnId | True => pure False
        True <- below kidSet vis dirty cap user.home | False => pure False
        checkUses moved kidSet vis dirty cap us

    closed : VisitedView UOpId s -> STSet RegionId s -> STSet RegionId s -> STVec s RegionId ->
             Bound Regions -> List UOpNode -> ST s Bool
    closed _ _ _ _ _ [] = pure True
    closed moved kidSet vis dirty cap (n :: ns) = do
      uses <- lookupNatMapOr st.users n.nodeId []
      True <- checkUses moved kidSet vis dirty cap uses | False => pure False
      closed moved kidSet vis dirty cap ns

directReturnTailST : ReuseTx s ph ds -> TailPlan -> UOpId -> ST s (Maybe UOpId)
directReturnTailST st tail resId =
  if not (null tail.rest && null tail.remaining && null tail.children) then pure Nothing else do
    mTerm <- txNodeST st.tx tail.final
    pure (case mTerm of
      Just tn => if tn.instr == InstReturn && tn.src == [resId] then Just tail.final else Nothing
      Nothing => Nothing)

moveTailToJoinST : TailPlan -> RegionId -> Maybe (UOpId, BlockArg) -> ReuseTx s ph ds -> ST s ()
moveTailToJoinST plan joinR param st = do
  forEachST plan.moved (\n => do
    txPutNodeST st.tx (rehomeNode joinR n)
    consNatMap st.nodesByRgn joinR n.nodeId)
  forEachST plan.children (\rid => whenJustST !(txRegionST st.tx rid) (\cr => txPutRegionST st.tx ({ parent := Just joinR } cr)))
  whenJustST param (\(old, new) =>
    forEachST !(lookupNatMapOr st.users old []) (\u =>
      whenJustST !(txNodeST st.tx u) (\nd =>
        putNodeST st (withNodeSrc nd (remapSrc (\v => if v == old then new.argId else v) nd.src)))))
  txPutRegionST st.tx (MkRegionNode joinR (Just plan.owner) RgnJoin (maybe [] (\(_, v) => [v]) param) plan.remaining plan.rest plan.final)

branchAt : RegionNode -> TailPlan -> List UOpId -> RegionId -> UOpId -> UOpId -> RegionNode
branchAt rn plan kept joinR probe sw =
  let cut = minus (length rn.stmts) (length plan.rest)
      prior = takeWhile (\(pos, _) => pos < cut) rn.decls
      start = retainBindings ({decls := prior} rn) kept
  in {decls $= (++ [(length kept, joinR)]), stmts $= (++ [probe]), term := sw} start

isSafeFlatStmt : UOpId -> UOpNode -> Bool
isSafeFlatStmt xId nd = nd.op /= OpReset && not (elem xId nd.src) && null (childRegionsOfNode nd)

collectMidPuresST : ReuseTx s ph ds -> RegionId -> List UOpId -> ST s (Maybe (List UOpNode))
collectMidPuresST st curR seedIds = do
  let seeds = SS.fromList seedIds
  nodes <- newSTRef (the (List UOpNode) [])
  Just _ <- visitSlice st curR seedIds (\nd =>
    whenST (not (SS.contains nd.nodeId seeds)) (modifySTRef nodes (nd ::))) | Nothing => pure Nothing
  ps <- readSTRef nodes
  pure (Just (sortBy (\a, b => compare a.nodeId b.nodeId) ps))

noDeadOrCellRefST : LayoutTable -> ReuseTx s ph ds -> UOpId -> KnownTag -> List FieldTransfer -> List UOpNode -> ST s Bool
noDeadOrCellRefST layouts st xId kt absorbed = allListST (allListST live . (.src))
  where
    live : UOpId -> ST s Bool
    live u = do
      let False = u == xId | True => pure False
      Just (i, ty) <- fieldIdxOfCellST st xId kt u | Nothing => pure True
      pure (not (isTrackedLayoutTy ty layouts) || transferred i absorbed == Just u)

cloneFlatSliceST : RegionId -> List UOpNode -> List (UOpId, UOpId) -> ReuseTx s ph ds -> ST s (STMap UOpId s UOpId)
cloneFlatSliceST dstR nodes initPairs st = do
  nMap <- fromListNatMap !(txNodeBoundST st.tx) initPairs
  forEachST nodes (numberClone st nMap . (.nodeId))
  forEachST nodes (\nd => do
    nid <- lookupNatMapOr nMap nd.nodeId nd.nodeId
    inputs <- remapSrcM (\u => lookupNatMapOr nMap u u) nd.src
    putNodeST st (relabelNode nid dstR nd inputs))
  pure nMap

data SplitStage = ExpandResets | SpecializeDrops

data CloneSlice = Cloned (List UOpId) (List UOpNode) (List UOpId)

data CellPlan
  = PlanSameRegion UOpId UOpId UOpId KnownTag (List UOpId) CloneSlice TailPlan (List FieldTransfer) Nat Nat Bits64 (List UOpId)
  | PlanCrossSubtree UOpId UOpId KnownTag (List UOpId) CloneSlice (List FieldTransfer) (List RegionNode)
  | PlanDrop UOpId UOpId KnownTag (List UOpId) TailPlan (List FieldTransfer)

noEscapeST : ReuseTx s ph ds -> Bound Definitions -> List UOpId -> List UOpNode -> List UOpId ->
             (UOpNode -> ST s Bool) -> ST s Bool
noEscapeST st cap ids ps post allowed = do
  cloned <- makeCloneBitsST cap ids ps
  False <- anyListST (testBitST cloned) post | True => pure False
  let checkUser : UOpId -> ST s Bool
      checkUser u = do
        False <- testBitST cloned u | True => pure True
        Just n <- txNodeST st.tx u | Nothing => pure False
        allowed n
      safe : UOpId -> ST s Bool
      safe u = usersOfST st u >>= allListST checkUser
  True <- allListST safe ids | False => pure False
  allListST (safe . (.nodeId)) ps

findCellST : SplitStage -> LayoutTable -> ReuseTx s ph ds -> STRef s (SS.SortedSet RegionId) -> STRef s Nat ->
             Bound Definitions -> Bound Regions -> RegionNode -> ST s (Maybe (CellPlan, STNatMap s UOpId))
findCellST stage layouts st crossCloned crossBudget nCap rCap rn = go [] rn.stmts
  where
    scanReuse : UOpId -> List UOpId -> List UOpId -> ST s (Maybe (List UOpId, UOpNode, List UOpId))
    scanReuse _ _ [] = pure Nothing
    scanReuse tokId rev (s :: ss) = do
      mnd <- txNodeST st.tx s
      maybe (scanReuse tokId (s :: rev) ss) (\nd => case (nd.op, nd.src) of
        (OpReuse, t :: _) => if t == tokId then pure (Just (reverse rev, nd, ss)) else scanReuse tokId (s :: rev) ss
        _ => scanReuse tokId (s :: rev) ss) mnd
    trySameRegion : UOpId -> UOpId -> KnownTag -> List UOpId -> List UOpId -> List FieldTransfer -> ST s (Maybe CellPlan)
    trySameRegion resetId xId kt pre after absGrps = do
      Just (ids, nd, post) <- scanReuse resetId [] after | Nothing => pure Nothing
      let (InstReuse sid cid (TryReuse mask), _ :: fields) = (nd.instr, nd.src) | _ => pure Nothing
      let start = length pre; end = S (start + length ids)
      let False = any (\(i, _) => i > start && i <= end) rn.decls | True => pure Nothing
      nodes <- lookupNodesST st ids
      let True = all (isSafeFlatStmt xId) nodes | False => pure Nothing
      Just ps <- collectMidPuresST st rn.rgnId ids | Nothing => pure Nothing
      True <- map (all (== nd.nodeId)) (usersOfST st resetId) | False => pure Nothing
      True <- noEscapeST st nCap ids ps (pre ++ post) (\n => pure (n.nodeId == nd.nodeId)) | False => pure Nothing
      True <- noDeadOrCellRefST layouts st xId kt absGrps (nd :: nodes ++ ps) | False => pure Nothing
      Just tail <- planTailST st rn (pre ++ ids) post (Just nd.nodeId) | Nothing => pure Nothing
      let slice = Cloned ids (ps ++ nodes) (ids ++ map (.nodeId) ps)
      pure (Just (PlanSameRegion resetId nd.nodeId xId kt pre slice tail absGrps sid cid mask fields))
    tryCrossSubtree : UOpId -> UOpId -> KnownTag -> List UOpId -> List UOpId -> List FieldTransfer -> ST s (Maybe CellPlan)
    tryCrossSubtree resetId xId kt pre midIds absGrps = do
      clonedSet <- readSTRef crossCloned
      False <- pure (SS.contains rn.rgnId clonedSet) | True => pure Nothing
      Just term <- txNodeST st.tx rn.term | Nothing => pure Nothing
      let start = length pre
      let False = term.op /= OpSwitch || any (\(i, _) => i > start) rn.decls | True => pure Nothing
      nodes <- lookupNodesST st midIds
      Just (inside, regions) <- subtreeST st rCap (childRegionsOfNode term) | Nothing => pure Nothing
      let True = length regions <= 28 && all (isSafeFlatStmt xId) nodes | False => pure Nothing
      children <- regionNodesST st regions
      Just ps <- collectMidPuresST st rn.rgnId (resetId :: midIds) | Nothing => pure Nothing
      let sliceCost = S (length nodes + length ps + length children)
      remBudget <- readSTRef crossBudget
      let True = sliceCost <= remBudget
              && all (\r => r.kind == RgnSwitchArm || r.kind == RgnJoin) regions
              && any (\n => n.op == OpReuse && head' n.src == Just resetId) children
              && sliceCost <= 160 | False => pure Nothing
      let valid : UOpId -> ST s Bool
          valid u = do
            Just n <- txNodeST st.tx u | Nothing => pure False
            True <- memberVisited inside n.home | False => pure False
            pure (case (n.instr, n.src) of
              (InstReuse _ _ _, t :: _) => t == resetId
              (InstDrop DropMaybeToken, [t]) => t == resetId
              _ => False)
      True <- allListST valid !(usersOfST st resetId) | False => pure Nothing
      True <- noEscapeST st nCap midIds ps pre (\n => ifST (n.nodeId == rn.term) (pure True) (memberVisited inside n.home))
        | False => pure Nothing
      True <- noDeadOrCellRefST layouts st xId kt absGrps (term :: nodes ++ ps ++ children) | False => pure Nothing
      let slice = Cloned midIds (ps ++ nodes ++ (term :: children)) (midIds ++ map (.nodeId) ps ++ map (.nodeId) children)
      pure (Just (PlanCrossSubtree resetId xId kt pre slice absGrps regions))
    plan : UOpId -> UOpId -> KnownTag -> List UOpId -> List UOpId -> List FieldTransfer -> ST s (Maybe CellPlan)
    plan sid x kt pre rest absorbed = case stage of
      ExpandResets => do
        Nothing <- trySameRegion sid x kt pre rest absorbed | Just p => pure (Just p)
        tryCrossSubtree sid x kt pre rest absorbed
      SpecializeDrops => do
        let fields = ctorFields kt.ctor
        let True = any (\sl => isTrackedLayoutTy sl.ty layouts) fields | False => pure Nothing
        let False = isNil absorbed && (any (\sl => sl.ty == TSum kt.sumId) fields ||
                        case sumKind kt.sumInfo of Single => True; _ => False) | True => pure Nothing
        map (map (\tail => PlanDrop sid x kt pre tail absorbed)) (planTailST st rn pre rest Nothing)

    cell : UOpNode -> Maybe UOpId
    cell nd = case (stage, nd.instr, nd.src) of
      (ExpandResets, InstReset ReleaseFields, [x]) => Just x
      (SpecializeDrops, InstDrop DropFull, [x]) => Just x
      _ => Nothing

    go : List UOpId -> List UOpId -> ST s (Maybe (CellPlan, STNatMap s UOpId))
    go _ [] = pure Nothing
    go preRev (sid :: rest) = do
      Just x <- map (\node => node >>= cell) (txNodeST st.tx sid) | Nothing => go (sid :: preRev) rest
      Just kt <- editKnownTagST layouts st rCap.size rn.rgnId x | Nothing => go (sid :: preRev) rest
      (reads, absorbed) <- unpackReadsST layouts st x kt preRev
      Just p <- plan sid x kt (reverse preRev) rest absorbed | Nothing => go (sid :: preRev) rest
      pure (Just (p, reads))

setupHotST : LayoutTable -> STNatMap s UOpId -> RegionId -> UOpId -> KnownTag -> List UOpId -> List FieldTransfer ->
             RegionId -> ReuseTx s ph ds -> ST s (List UOpId, UOpId, UOpId, List UOpId)
setupHotST layouts existing curR x kt pre absorbed hotR st = do
  kept <- ifST (isNil absorbed) (pure pre) $ do
    bits <- newSTBitSet !(txNodeBoundST st.tx)
    forEachST absorbed (setBitST bits . dupId)
    filterListST (map not . testBitST bits) pre
  uniq <- freshStmtNodeST st TBool curR [x] InstIsUnique
  (tok, hot) <- emitHotUnpackPrefixST layouts x kt absorbed existing hotR st
  pure (kept, uniq, tok, hot)

heldReuse : KnownTag -> Nat -> Nat -> Bits64 -> ReusePlan
heldReuse kt sid cid bits =
  if sid == kt.sumId && cid == kt.ctorId then SameCtor bits else RetagCell

cloneSubtreeArmST : Bool -> UOpId -> KnownTag -> RegionNode -> RegionId -> CloneSlice ->
                    List RegionNode -> UOpId -> List UOpId -> ReuseTx s ph ds -> ST s ()
cloneSubtreeArmST isHot resetId kt rn armR (Cloned midIds nodes _) descRgns tokHot pfxStmts st = do
  let curR = rn.rgnId
  rCap <- txRgnBoundST st.tx; nCap <- txNodeBoundST st.tx
  rMap <- fromListNatMap rCap [(curR, armR)]; forEachST descRgns (\r => do nr <- txFreshRegionST st.tx; insertST rMap r.rgnId nr)
  let skipCold : UOpNode -> Bool; skipCold n = not isHot && n.instr == InstDrop DropMaybeToken && n.src == [resetId]
      keptNodes = if isHot then nodes else filter (not . skipCold) nodes
  nMap <- fromListNatMap nCap (if isHot then [(resetId, tokHot)] else [])
  forEachST keptNodes (numberClone st nMap . (.nodeId))
  forEachST descRgns (\r => forEachST r.args (numberClone st nMap . argId))
  forEachST keptNodes (\nd => do
    nid <- lookupNatMapOr nMap nd.nodeId nd.nodeId; hm <- lookupNatMapOr rMap nd.home nd.home
    let copyNode = do ss <- remapSrcM (\u => lookupNatMapOr nMap u u) nd.src
                      moved <- traverseNodeRegions (\r => lookupNatMapOr rMap r r) (relabelNode nid hm nd ss)
                      putNodeST st moved
    case (nd.instr, nd.src) of
      (InstReuse rSid rCid (TryReuse uMask), t :: fs) => ifST (t /= resetId) copyNode
        (ifST isHot
          (do fs' <- remapIdsST nMap fs
              putNodeST st (mkStmtNode nid (TSum rSid) hm (tokHot :: fs') (InstReuse rSid rCid (heldReuse kt rSid rCid uMask))).node)
          (do fs' <- remapIdsST nMap fs; putNodeST st (mkStmtNode nid (TSum rSid) hm fs' (InstCon rSid rCid FreshCell)).node))
      (InstDrop DropMaybeToken, [t]) => ifST (isHot && t == resetId)
        (putNodeST st (mkStmtNode nid TUnit hm [tokHot] (InstDrop DropToken)).node) copyNode
      _ => copyNode)
  mids' <- remapIdsST nMap midIds; tm' <- lookupNatMapOr nMap rn.term rn.term
  txPutRegionST st.tx (MkRegionNode armR (Just curR) RgnSwitchArm [] [] (pfxStmts ++ mids') tm')
  forEachST descRgns (\r => do
    ids <- if isHot then pure r.stmts else filterListST (map (not . maybe False skipCold) . txNodeST st.tx) r.stmts
    let trimmed = retainBindings r ids
    Right mv <- relocateRegionST nMap rMap ({ parent := Just (fromMaybe curR r.parent) } trimmed) | Left _ => pure ()
    txPutRegionST st.tx mv)

applyCellST : LayoutTable -> ReuseTx s ph ds -> RegionNode -> STNatMap s UOpId -> CellPlan -> ST s ()
applyCellST layouts st rn reads (PlanSameRegion resetId reuseId xId kt pre (Cloned midIds nodes old)
                                         tail absGrps rSid rCid uMask rFields) = do
  let curR = rn.rgnId
  let plan = heldReuse kt rSid rCid uMask
  mDirectTerm <- directReturnTailST st tail reuseId
  hotR <- txFreshRegionST st.tx; coldR <- txFreshRegionST st.tx
  (preAnc, uniqNd, tokHot, hotPfx) <- setupHotST layouts reads curR xId kt pre absGrps hotR st
  coldPfx <- emitColdUnsharePrefixST xId absGrps coldR st
  nMapH <- cloneFlatSliceST hotR nodes [(resetId, tokHot)] st; hFields <- remapIdsST nMapH rFields; hMids <- remapIdsST nMapH midIds
  resHot <- freshStmtNodeST st (TSum rSid) hotR (tokHot :: hFields) (InstReuse rSid rCid plan)
  nMapC <- cloneFlatSliceST coldR nodes [] st; cFields <- remapIdsST nMapC rFields; cMids <- remapIdsST nMapC midIds
  resCold <- freshStmtNodeST st (TSum rSid) coldR cFields (InstCon rSid rCid FreshCell)
  swId <- freshTermNodeST st curR [uniqNd] (InstSwitch [(1, hotR)] coldR)
  let retired = resetId :: reuseId :: (map dupId absGrps ++ old)
      arm : RegionId -> List UOpId -> List UOpId -> UOpId -> UOpId -> ST s ()
      arm r pfx mids res term =
        txPutRegionST st.tx (MkRegionNode r (Just curR) RgnSwitchArm [] [] (pfx ++ mids ++ [res]) term)
      emit : (RegionId -> UOpId -> ST s UOpId) -> ST s ()
      emit exit = do
        arm hotR hotPfx hMids resHot !(exit hotR resHot)
        arm coldR coldPfx cMids resCold !(exit coldR resCold)
  case mDirectTerm of
    Just termId => do
      emit (\r, v => freshTermNodeST st r [v] InstReturn)
      txPutRegionST st.tx ({ stmts $= (++ [uniqNd]), term := swId } (retainBindings rn preAnc))
      forEachST (termId :: retired) (txDeleteNodeST st.tx)
    Nothing => do
      joinR <- txFreshRegionST st.tx
      u <- txFreshNodeST st.tx
      emit (\r, v => freshTermNodeST st r [v] (InstJump joinR))
      moveTailToJoinST tail joinR (Just (reuseId, MkBlockArg u (TSum rSid) Owned)) st
      txPutRegionST st.tx (branchAt rn tail preAnc joinR uniqNd swId)
      forEachST retired (txDeleteNodeST st.tx)
applyCellST layouts st rn reads (PlanCrossSubtree rid x kt pre slice@(Cloned _ _ old) ds rs) = do
  let curR = rn.rgnId
  hotR <- txFreshRegionST st.tx; coldR <- txFreshRegionST st.tx
  (kept, uniq, tok, hot) <- setupHotST layouts reads curR x kt pre ds hotR st
  cold <- emitColdUnsharePrefixST x ds coldR st
  cloneSubtreeArmST True rid kt rn hotR slice rs tok hot st
  cloneSubtreeArmST False rid kt rn coldR slice rs tok cold st
  sw <- freshTermNodeST st curR [uniq] (InstSwitch [(1, hotR)] coldR)
  txPutRegionST st.tx ({ stmts $= (++ [uniq]), term := sw } (retainBindings rn kept))
  forEachST (rid :: rn.term :: (map dupId ds ++ old)) (txDeleteNodeST st.tx)
  forEachST rs (txDeleteRegionST st.tx . (.rgnId))
applyCellST layouts st rn reads (PlanDrop dropId x kt pre tail absorbed) = do
  let curR = rn.rgnId
  joinR <- txFreshRegionST st.tx; uniqR <- txFreshRegionST st.tx; sharedR <- txFreshRegionST st.tx
  (kept, uniq, tok, hot) <- setupHotST layouts reads curR x kt pre absorbed uniqR st
  release <- freshStmtNodeST st TUnit uniqR [tok] (InstDrop DropToken)
  let arm : RegionId -> List UOpId -> ST s ()
      arm r body = do
        jump <- freshTermNodeST st r [] (InstJump joinR)
        txPutRegionST st.tx (MkRegionNode r (Just curR) RgnSwitchArm [] [] body jump)
  arm uniqR (hot ++ [release])
  arm sharedR !(emitColdUnsharePrefixST x absorbed sharedR st)
  sw <- freshTermNodeST st curR [uniq] (InstSwitch [(1, uniqR)] sharedR)
  moveTailToJoinST tail joinR Nothing st
  txPutRegionST st.tx (branchAt rn tail kept joinR uniq sw)
  forEachST (dropId :: map dupId absorbed) (txDeleteNodeST st.tx)

-- Visit regions strictly top-down (dominator / parent-before-child order) so
-- any `PlanSameRegion` split replaces its `reuseId` with the join `BlockArg`
-- before descendant regions are inspected for `TakeFields` specialization.
splitCellsST : LayoutTable -> ReuseTx s ph ds -> RegionId -> SplitStage -> Nat -> ST s Bool
splitCellsST _ _ _ _ Z = pure False
splitCellsST layouts st root stage n = do
  crossCloned <- newSTRef (the (SS.SortedSet RegionId) SS.empty)
  crossBudget <- newSTRef (the Nat 256)
  cap0 <- txRgnBoundST st.tx
  let maxEdits = S n
  visit crossCloned crossBudget (cap0.size + 5 * maxEdits + 1024) maxEdits SS.empty [root] False
  where
    markNew : Nat -> Bound Regions -> SS.SortedSet RegionId -> SS.SortedSet RegionId
    markNew Z _ acc = acc
    markNew (S k) at acc =
      let (rid, next) = allot at in markNew k next (SS.insert rid acc)

    markCrossST : STRef s (SS.SortedSet RegionId) -> STRef s Nat -> Bound Regions -> Bound Regions -> CellPlan -> ST s ()
    markCrossST cloned budget prevCap newCap (PlanCrossSubtree _ _ _ _ (Cloned _ ns _) _ _) = do
      modifySTRef cloned (markNew (minus newCap.size prevCap.size) prevCap)
      modifySTRef budget (\b => minus b (S (length ns)))
    markCrossST _ _ _ _ _ = pure ()

    childrenOfST : RegionNode -> ST s (List RegionId)
    childrenOfST rn =
      foldListST (\acc, u => do
        Just nd <- txNodeST st.tx u | Nothing => pure acc
        pure (childRegionsOfNode nd ++ acc)) (map snd rn.decls) (rn.term :: rn.stmts)

    visit : STRef s (SS.SortedSet RegionId) -> STRef s Nat -> Nat -> Nat ->
            SS.SortedSet RegionId -> List RegionId -> Bool -> ST s Bool
    visit _ _ Z _ _ _ changed = pure changed
    visit _ _ _ Z _ _ changed = pure changed
    visit _ _ _ _ _ [] changed = pure changed
    visit cloned budget (S fuel) editsLeft done (rid :: work) changed =
      if SS.contains rid done
        then visit cloned budget fuel editsLeft done work changed
        else do
          Just rn <- txRegionST st.tx rid
            | Nothing => visit cloned budget fuel editsLeft (SS.insert rid done) work changed
          cap <- txRgnBoundST st.tx
          nCap <- txNodeBoundST st.tx
          mHit <- findCellST stage layouts st cloned budget nCap cap rn
          case mHit of
            Just (p, reads) => do
              applyCellST layouts st rn reads p
              newCap <- txRgnBoundST st.tx
              markCrossST cloned budget cap newCap p
              visit cloned budget fuel (pred editsLeft) done (rid :: work) True
            Nothing => do
              kids <- childrenOfST rn
              visit cloned budget fuel editsLeft (SS.insert rid done) (kids ++ work) changed

countCellOps : CheckedBody ph ds -> List UOpNode -> (Nat, Nat)
countCellOps cb = go 0 0
  where
    go : Nat -> Nat -> List UOpNode -> (Nat, Nat)
    go r d [] = (r, d)
    go r d (n :: ns) = case (n.instr, n.src) of
      (InstReset ReleaseFields, _) => go (S r) d ns
      (InstDrop DropFull, [x]) => case bodyDef cb x of
        Just def => case defTy def of
          TSum _ => go r (S d) ns
          _      => go r d ns
        Nothing => go r d ns
      _ => go r d ns

editCells : LayoutTable -> CheckedBody ph ds -> Maybe (List UOpNode, List RegionNode)
editCells layouts cb =
  let f = checkedGraph cb
      (resets, drops) = countCellOps cb f.nodes in
  if (drops == 0 && resets == 0) || isNil f.regions then Nothing else runST (\s => do
    st <- initReuseTxST {s} cb
    expanded <- splitCellsST layouts st f.root ExpandResets resets
    n <- if expanded then fullDropsST st else pure drops
    specialized <- splitCellsST layouts st f.root SpecializeDrops n
    ifST (expanded || specialized)
      (map Just (commitTxST st.tx))
      (pure Nothing))

rootBinders : (root : RegionId) -> (args : List BlockArg) -> List RegionNode ->
              Either VerifyError (Subset (List RegionNode)
                (\rs => map (.args) (lookupRegion root rs) = Just args))
rootBinders root args [] = Left (ErrMissingRegion root)
rootBinders root args (r :: rs) with (r.rgnId == root) proof here
  _ | True = do
    True <- pure (args == r.args) | False => Left (ErrBadRootRegion root)
    let 0 ok : (map (.args) (lookupRegion root
                  (MkRegionNode r.rgnId r.parent r.kind args r.decls r.stmts r.term :: rs)) = Just args)
        ok = rewrite here in Refl
    Right (Element (MkRegionNode r.rgnId r.parent r.kind args r.decls r.stmts r.term :: rs) ok)
  _ | False = do
    Element tail ok <- rootBinders root args rs
    let 0 same : (map (.args) (lookupRegion root (r :: tail)) = Just args)
        same = rewrite here in ok
    Right (Element (r :: tail) same)

newBody : (f : FnGraph) -> List UOpNode -> List RegionNode ->
          Either VerifyError (Subset FnGraph (\g => graphSignature g = graphSignature f))
newBody f ns rs = attach f.rootArgs Refl
  where
    attach : (binders : Maybe (List BlockArg)) -> (0 old : f.rootArgs = binders) ->
             Either VerifyError (Subset FnGraph (\g => graphSignature g = graphSignature f))
    attach Nothing _ = Left (ErrMissingRegion f.root)
    attach (Just args) old = do
      Element fresh now <- rootBinders f.root args rs
      Right (Element (MkFnGraph f.fnId f.fnName f.retTy f.root ns fresh)
        (cong (\bindings => MkFnSig f.fnId (maybe [] (map argSpec) bindings) f.retTy)
              (trans now (sym old))))

cellAction : LayoutTable -> (cb : CheckedBody PhPostMemory ds) ->
             Either VerifyError (Maybe FnGraph)
cellAction layouts cb = case editCells layouts cb of
  Nothing =>
    if null (pendingChecks (checkedGraph cb)).shallowResets
      then Right Nothing
      else Right (Just (checkedGraph cb))
  Just (ns, rs) => case newBody (checkedGraph cb) ns rs of
    Left err => Left (ErrInFunction (checkedGraph cb).fnName err)
    Right (Element g _) => Right (Just g)

walkReuse : LayoutTable -> (cbs : List (CheckedBody PhPostMemory ds)) ->
            Either VerifyError (ReuseRevision (map UOp.Arena.Body.checkedGraph cbs))
walkReuse _ [] = Right (MkReuseRevision [] [] DeltaNil)
walkReuse table (cb :: cbs) = do
  step <- cellAction table cb
  MkReuseRevision ys todo d <- walkReuse table cbs
  case step of
    Nothing => Right (MkReuseRevision (checkedGraph cb :: ys) todo (DeltaKeep d))
    Just g  => Right (MkReuseRevision (g :: ys) (g :: todo) (DeltaReplace d))

export
runDropSpecAndExpandReuse : {0 imports : RustRegistry} ->
  (table : LayoutTable) -> (m : UIRModule) ->
  (linked : LinkedProof PhPostMemory imports m) ->
  (0 paid : Charged table m.roots (linkedSignatures linked) m.fns) ->
  Either VerifyError (ReuseRevision m.fns)
runDropSpecAndExpandReuse table _ linked _ =
  replace {p = \fs => Either VerifyError (ReuseRevision fs)}
          (linkedBodiesGraphs linked)
          (walkReuse table (linkedBodies linked))
