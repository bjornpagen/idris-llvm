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
import UOp.Pass.Body
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Types
import UOp.Pass.Layout
import UOp.Pass.Destination
import UOp.Pass.Inline.Graph
import UOp.Pass.Inline.Util
import UOp.Pass.STTables
import UOp.Pass.Tail.Loop
import UOp.Props
import public UOp.Pass.ExpandReuse.Ledger

%hide Prelude.(>>)
%default total

-- Compact arena editor, absorbed-dup unpack, and tail-join splitting.

record EditST (0 s : Type) where
  constructor MkEditST
  arena    : STFnArena s
  users    : STMap UOpId s (List UOpId)
  homes    : STMap RegionId s (List UOpId)
  children : STMap RegionId s (List RegionId)

nodeBoundST : EditST s -> ST s (Bound Definitions)
nodeBoundST st = readSTRef st.arena.nextNode

regionBoundST : EditST s -> ST s (Bound Regions)
regionBoundST st = readSTRef st.arena.nextRgn

nodeAtST : EditST s -> UOpId -> ST s (Maybe UOpNode)
nodeAtST st = lookupNodeST st.arena

regionAtST : EditST s -> RegionId -> ST s (Maybe RegionNode)
regionAtST st = lookupRegionST st.arena

usersOfST : EditST s -> UOpId -> ST s (List UOpId)
usersOfST st at = lookupNatMapOr st.users at [] >>= filterListST (containsST st.arena.nodeMap)

unlinkSlot : Id space -> Maybe (List (Id space)) -> Maybe (List (Id space))
unlinkSlot _ Nothing = Nothing
unlinkSlot u (Just xs) = Just (filter (\x => not (x == u)) xs)

storeNode : EditST s -> Maybe RegionId -> UOpNode -> ST s ()
storeNode st old n = do
  unlessST (old == Just n.home) $ do
    whenJustST old (\r => modifyST st.homes r (unlinkSlot n.nodeId))
    consNatMap st.homes n.home n.nodeId
  Tail.Loop.putNodeST st.arena n

insertNode : EditST s -> UOpNode -> ST s ()
insertNode st n = indexReaders st.users n >> storeNode st Nothing n

putNodeST : EditST s -> UOpNode -> ST s ()
putNodeST st nd = do
  Just old <- lookupNodeST st.arena nd.nodeId | Nothing => insertNode st nd
  unlessST (old.src == nd.src) $ do
    forEachST old.src (\v => modifyST st.users v (unlinkSlot old.nodeId))
    indexReaders st.users nd
  storeNode st (Just old.home) nd

putRgnST : EditST s -> RegionNode -> ST s ()
putRgnST st rn = do
  old <- lookupRegionST st.arena rn.rgnId
  let parent = old >>= (.parent)
  unlessST (parent == rn.parent) $ do
    whenJustST parent (\p => modifyST st.children p (unlinkSlot rn.rgnId))
    whenJustST rn.parent (\p => consNatMap st.children p rn.rgnId)
  Tail.Loop.putRegionST st.arena rn

initEditST : FnGraph -> ST s (EditST s)
initEditST fg = do
  arena <- loadFnArenaST fg
  st <- MkEditST arena <$> newSTNatMap !(readSTRef arena.nextNode)
                       <*> newSTNatMap !(readSTRef arena.nextRgn)
                       <*> newSTNatMap !(readSTRef arena.nextRgn)
  forEachST fg.nodes (\nd => indexReaders st.users nd >> consNatMap st.homes nd.home nd.nodeId)
  forEachST fg.regions (\rn => whenJustST rn.parent (\p => consNatMap st.children p rn.rgnId))
  pure st

freshNodeIdST : EditST s -> ST s UOpId
freshNodeIdST st = allotST st.arena.nextNode

freshRgnIdST : EditST s -> ST s RegionId
freshRgnIdST st = allotST st.arena.nextRgn

numberClone : EditST s -> STMap UOpId s UOpId -> UOpId -> ST s ()
numberClone st = numberValueST st.arena.nextNode

freshStmtNodeST : EditST s -> (ty : Ty) -> RegionId -> (xs : List UOpId) -> (ins : Instruction) ->
                  {auto 0 ok : opRole (instructionOp ins) = RoleStmt} ->
                  {auto 0 arity : Fits ins xs} -> {auto 0 result : Concludes ins ty} -> ST s UOpId
freshStmtNodeST st ty home srcs ins {ok} = do
  nid <- freshNodeIdST st
  insertNode st (mkStmtNode nid ty home srcs ins {ok}).node
  pure nid

freshTermNodeST : EditST s -> RegionId -> (xs : List UOpId) -> (ins : Instruction) ->
                  {auto 0 ok : opRole (instructionOp ins) = RoleTerm} ->
                  {auto 0 arity : Fits ins xs} -> ST s UOpId
freshTermNodeST st home srcs ins {ok} = do
  nid <- freshNodeIdST st
  insertNode st (mkTermNode nid home srcs ins {ok}).node
  pure nid

delNodesST : EditST s -> List UOpId -> ST s ()
delNodesST st ids = forEachST ids (deleteNodeST st.arena)

delRgnsST : EditST s -> List RegionId -> ST s ()
delRgnsST st ids = forEachST ids (deleteRegionST st.arena)

materializeBodyST : EditST s -> ST s (List UOpNode, List RegionNode)
materializeBodyST st = map (\fg => (fg.nodes, fg.regions)) (freezeFnArenaST st.arena)

fullDropsST : EditST s -> ST s Nat
fullDropsST st = foldIdMap (\i, _, nd => case nd.instr of InstDrop DropFull => S i; _ => i) 0 st.arena.nodeMap

remapIdsST : STMap UOpId s UOpId -> List UOpId -> ST s (List UOpId)
remapIdsST nm = mapListST (\u => lookupNatMapOr nm u u)

lookupNodesST : EditST s -> List UOpId -> ST s (List UOpNode)
lookupNodesST st = map reverse . foldListST (\ns, u => map (maybe ns (:: ns)) (nodeAtST st u)) []

subtreeST : EditST s -> Bound Regions -> List RegionId -> ST s (Maybe (VisitedView RegionId s, List RegionNode))
subtreeST st cap roots = do
  found <- newSTRef (the (List RegionNode) [])
  res <- visitOnceCheckedST cap roots (\r => do
    Just rn <- lookupRegionST st.arena r | Nothing => pure []
    modifySTRef found (rn ::)
    lookupNatMapOr st.children r [])
  case res of
    Left _ => pure Nothing
    Right inside => map (\rs => Just (inside, sortBy (\a, b => compare a.rgnId b.rgnId) rs)) (readSTRef found)

regionNodesST : EditST s -> List RegionNode -> ST s (List UOpNode)
regionNodesST st regions = do
  ns <- foldListST (\acc, r => map (++ acc) (lookupNatMapOr st.homes r.rgnId [])) [] regions
  lookupNodesST st (sort ns)

makeCloneBitsST : Bound Definitions -> List UOpId -> List UOpNode -> ST s (STSet UOpId s)
makeCloneBitsST nCap ids nds = do
  bs <- newSTBitSet nCap; forEachST ids (setBitST bs); forEachST nds (\n => setBitST bs n.nodeId); pure bs

editKnownTagST : LayoutTable -> EditST s -> Nat -> RegionId -> UOpId -> ST s (Maybe KnownTag)
editKnownTagST layouts st = inferKnownTagST layouts st.arena.nodeMap st.arena.argMap st.arena.rgnMap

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

isCellBarrier : UOpId -> UOpNode -> Bool
isCellBarrier xId nd = not (null (childRegionsOfNode nd)) || (elem xId nd.src && (nd.op == OpDup || isFieldConsumeOp nd.instr))

fieldIdxOfCellST : EditST s -> UOpId -> KnownTag -> UOpId -> ST s (Maybe (Nat, Ty))
fieldIdxOfCellST st xId kt uid = map (\mnd => mnd >>= (\nd => case (nd.instr, nd.src) of
  (InstField sid cid fi, [c]) => if c == xId && sid == kt.sumId && cid == kt.ctorId then Just (fi, nd.ty) else Nothing
  _ => Nothing)) (nodeAtST st uid)

absorbReversedST : LayoutTable -> EditST s -> UOpId -> KnownTag -> List UOpId -> ST s (List FieldTransfer)
absorbReversedST layouts st xId kt preRev = do
  blocked <- newSTBitSet (length (ctorFields kt.ctor))
  walk blocked preRev []
  where
    walk : STBitSet s -> List UOpId -> List FieldTransfer -> ST s (List FieldTransfer)
    walk _ [] acc = pure acc
    walk blocked (uid :: rest) acc = do
      Just nd <- nodeAtST st uid | Nothing => pure acc
      False <- pure (isCellBarrier xId nd) | True => pure acc
      case (nd.instr, nd.src) of
        (InstDup, [v]) => do
          Just (i, ty) <- fieldIdxOfCellST st xId kt v | Nothing => walk blocked rest acc
          used <- testBitST blocked i
          setBitST blocked i
          walk blocked rest (if used || not (isTrackedLayoutTy ty layouts) then acc else Transfer i v uid :: acc)
        _ => do
          whenST (isFieldConsumeOp nd.instr) $ forEachST nd.src (\v =>
            whenJustST !(fieldIdxOfCellST st xId kt v) (\p => setBitST blocked (fst p)))
          walk blocked rest acc

anchoredFieldsOfCellST : EditST s -> UOpId -> KnownTag -> List UOpId -> ST s (STNatMap s UOpId)
anchoredFieldsOfCellST st xId kt preKeep = do
  ex <- newSTNatMap (S (foldl (\m, sl => max m sl.logicalIdx) 0 (ctorFields kt.ctor)))
  forEachST preKeep (\s => whenJustST !(fieldIdxOfCellST st xId kt s) (\(fi, _) => insertST ex fi s))
  pure ex

emitHotUnpackPrefixST : LayoutTable -> UOpId -> KnownTag -> List FieldTransfer ->
                        STNatMap s UOpId -> RegionId -> EditST s -> ST s (UOpId, List UOpId)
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

emitColdUnsharePrefixST : UOpId -> List FieldTransfer -> RegionId -> EditST s -> ST s (List UOpId)
emitColdUnsharePrefixST xId absorbed coldR st = do
  copies <- mapListST (\x => freshStmtNodeST st TUnit coldR [x.projectionId] InstDup) absorbed
  unshare <- freshStmtNodeST st TUnit coldR [xId] (InstDrop DropUnshare)
  pure (copies ++ [unshare])

visitSlice : EditST s -> RegionId -> List UOpId -> (UOpNode -> ST s ()) -> ST s (Maybe (VisitedView UOpId s))
visitSlice st curR roots visit = do
  cap <- readSTRef st.arena.nextNode
  res <- visitOnceCheckedST cap roots (\u => do
    whenJustST !(lookupNodeST st.arena u) visit
    deps <- lookupNatMapOr st.users u []
    filterListST (\v => map (maybe False (\n => n.home == curR && floatingRecipe n)) (lookupNodeST st.arena v)) deps)
  pure (either (const Nothing) Just res)

record TailPlan where
  constructor SealedTail
  owner     : RegionId
  remaining : List (Nat, RegionId)
  rest      : List UOpId
  final     : UOpId
  moved     : List UOpNode
  children  : List RegionId

planTailST : EditST s -> RegionNode -> List UOpId -> List UOpId ->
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
  cap <- regionBoundST st
  True <- closed moved kids cap nodes | False => pure Nothing
  pure (Just (SealedTail rn.rgnId tailDecls post rn.term nodes kids))
  where
    below : List RegionId -> Bound Regions -> RegionId -> ST s Bool
    below kids cap atR =
      ifST (atR == rn.rgnId) (pure False) $
        anyListST (\k => ifST (k == rn.rgnId) (pure False)
          (map (== AncestorFound) (checkRegionAncestorST cap (lookupRegionST st.arena) atR k))) kids

    checkUses : VisitedView UOpId s -> List RegionId -> Bound Regions -> List UOpId -> ST s Bool
    checkUses _ _ _ [] = pure True
    checkUses moved kids cap (u :: us) = do
      ifST !(memberVisited moved u) (checkUses moved kids cap us) $ do
        Just user <- nodeAtST st u | Nothing => checkUses moved kids cap us
        let False = user.home == rn.rgnId | True => pure False
        True <- below kids cap user.home | False => pure False
        checkUses moved kids cap us

    closed : VisitedView UOpId s -> List RegionId -> Bound Regions -> List UOpNode -> ST s Bool
    closed _ _ _ [] = pure True
    closed moved kids cap (n :: ns) = do
      uses <- lookupNatMapOr st.users n.nodeId []
      True <- checkUses moved kids cap uses | False => pure False
      closed moved kids cap ns

directReturnTailST : EditST s -> TailPlan -> UOpId -> ST s (Maybe UOpId)
directReturnTailST st tail resId =
  if not (null tail.rest && null tail.remaining && null tail.children) then pure Nothing else do
    mTerm <- nodeAtST st tail.final
    pure (case mTerm of
      Just tn => if tn.instr == InstReturn && tn.src == [resId] then Just tail.final else Nothing
      Nothing => Nothing)

moveTailToJoinST : TailPlan -> RegionId -> Maybe (UOpId, BlockArg) -> EditST s -> ST s ()
moveTailToJoinST plan joinR param st = do
  forEachST plan.moved (\n => storeNode st (Just n.home) (rehomeNode joinR n))
  forEachST plan.children (\rid => whenJustST !(lookupRegionST st.arena rid) (\cr => putRgnST st ({ parent := Just joinR } cr)))
  whenJustST param (\(old, new) =>
    forEachST !(lookupNatMapOr st.users old []) (\u =>
      whenJustST !(lookupNodeST st.arena u) (\nd =>
        putNodeST st (withNodeSrc nd (remapSrc (\v => if v == old then new.argId else v) nd.src)))))
  putRgnST st (MkRegionNode joinR (Just plan.owner) RgnJoin (maybe [] (\(_, v) => [v]) param) plan.remaining plan.rest plan.final)

branchAt : RegionNode -> TailPlan -> List UOpId -> RegionId -> UOpId -> UOpId -> RegionNode
branchAt rn plan kept joinR probe sw =
  let cut = minus (length rn.stmts) (length plan.rest)
      prior = takeWhile (\(pos, _) => pos < cut) rn.decls
      start = retainBindings ({decls := prior} rn) kept
  in {decls $= (++ [(length kept, joinR)]), stmts $= (++ [probe]), term := sw} start

isSafeFlatStmt : UOpId -> UOpNode -> Bool
isSafeFlatStmt xId nd = nd.op /= OpReset && not (elem xId nd.src) && null (childRegionsOfNode nd)

collectMidPuresST : EditST s -> RegionId -> List UOpId -> ST s (Maybe (List UOpNode))
collectMidPuresST st curR seedIds = do
  let seeds = SS.fromList seedIds
  nodes <- newSTRef (the (List UOpNode) [])
  Just _ <- visitSlice st curR seedIds (\nd =>
    whenST (not (SS.contains nd.nodeId seeds)) (modifySTRef nodes (nd ::))) | Nothing => pure Nothing
  ps <- readSTRef nodes
  pure (Just (sortBy (\a, b => compare a.nodeId b.nodeId) ps))

noDeadOrCellRefST : LayoutTable -> EditST s -> UOpId -> KnownTag -> List FieldTransfer -> List UOpNode -> ST s Bool
noDeadOrCellRefST layouts st xId kt absorbed = allListST (allListST live . (.src))
  where
    live : UOpId -> ST s Bool
    live u = do
      let False = u == xId | True => pure False
      Just (i, ty) <- fieldIdxOfCellST st xId kt u | Nothing => pure True
      pure (not (isTrackedLayoutTy ty layouts) || transferred i absorbed == Just u)

cloneFlatSliceST : RegionId -> List UOpNode -> List (UOpId, UOpId) -> EditST s -> ST s (STMap UOpId s UOpId)
cloneFlatSliceST dstR nodes initPairs st = do
  nMap <- fromListNatMap !(nodeBoundST st) initPairs
  forEachST nodes (numberClone st nMap . (.nodeId))
  forEachST nodes (\nd => do
    nid <- lookupNatMapOr nMap nd.nodeId nd.nodeId
    inputs <- remapSrcM (\u => lookupNatMapOr nMap u u) nd.src
    putNodeST st (relabelNode nid dstR nd inputs))
  pure nMap

data SplitStage = ExpandResets | SpecializeDrops

-- The hot and cold arms clone the very nodes checked by the planner.
-- Statement order and the placement of floating recipes are distinct.
data CloneSlice = Cloned (List UOpId) (List UOpNode) (List UOpId)

data CellPlan
  = PlanSameRegion UOpId UOpId UOpId KnownTag (List UOpId) CloneSlice TailPlan (List FieldTransfer) Nat Nat Bits64 (List UOpId)
  | PlanCrossSubtree UOpId UOpId KnownTag (List UOpId) CloneSlice (List FieldTransfer) (List RegionNode)
  | PlanDrop UOpId UOpId KnownTag (List UOpId) TailPlan (List FieldTransfer)

-- Every use of a cloned value must either move with the slice or be
-- consumed by the chosen continuation. Check only edges leaving it.
noEscapeST : EditST s -> Bound Definitions -> List UOpId -> List UOpNode -> List UOpId ->
             (UOpNode -> ST s Bool) -> ST s Bool
noEscapeST st cap ids ps post allowed = do
  cloned <- makeCloneBitsST cap ids ps
  -- A scheduled pure node is also a use by the continuation itself.
  False <- anyListST (testBitST cloned) post | True => pure False
  let checkUser : UOpId -> ST s Bool
      checkUser u = do
        False <- testBitST cloned u | True => pure True
        Just n <- nodeAtST st u | Nothing => pure False
        allowed n
      safe : UOpId -> ST s Bool
      safe u = usersOfST st u >>= allListST checkUser
  True <- allListST safe ids | False => pure False
  allListST (safe . (.nodeId)) ps

findCellST : SplitStage -> LayoutTable -> EditST s -> STRef s (SS.SortedSet RegionId) -> STRef s Nat ->
             Bound Definitions -> Bound Regions -> RegionNode -> ST s (Maybe CellPlan)
findCellST stage layouts st crossCloned crossBudget nCap rCap rn = go [] rn.stmts
  where
    scanReuse : UOpId -> List UOpId -> List UOpId -> ST s (Maybe (List UOpId, UOpNode, List UOpId))
    scanReuse _ _ [] = pure Nothing
    scanReuse tokId rev (s :: ss) = do
      mnd <- nodeAtST st s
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
      -- Refuse nested cross-subtree cloning so nested resets cannot blow up 2^D.
      clonedSet <- readSTRef crossCloned
      False <- pure (SS.contains rn.rgnId clonedSet) | True => pure Nothing
      Just term <- nodeAtST st rn.term | Nothing => pure Nothing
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
            Just n <- nodeAtST st u | Nothing => pure False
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

    go : List UOpId -> List UOpId -> ST s (Maybe CellPlan)
    go _ [] = pure Nothing
    go preRev (sid :: rest) = do
      Just x <- map (\node => node >>= cell) (nodeAtST st sid) | Nothing => go (sid :: preRev) rest
      Just kt <- editKnownTagST layouts st rCap.size rn.rgnId x | Nothing => go (sid :: preRev) rest
      absorbed <- absorbReversedST layouts st x kt preRev
      Just p <- plan sid x kt (reverse preRev) rest absorbed | Nothing => go (sid :: preRev) rest
      pure (Just p)

setupHotST : LayoutTable -> RegionId -> UOpId -> KnownTag -> List UOpId -> List FieldTransfer ->
             RegionId -> EditST s -> ST s (List UOpId, UOpId, UOpId, List UOpId)
setupHotST layouts curR x kt pre absorbed hotR st = do
  kept <- ifST (isNil absorbed) (pure pre) $ do
    bits <- newSTBitSet !(nodeBoundST st)
    forEachST absorbed (setBitST bits . dupId)
    filterListST (map not . testBitST bits) pre
  existing <- anchoredFieldsOfCellST st x kt kept
  uniq <- freshStmtNodeST st TBool curR [x] InstIsUnique
  (tok, hot) <- emitHotUnpackPrefixST layouts x kt absorbed existing hotR st
  pure (kept, uniq, tok, hot)

-- Specializing the token proves it present. Only the matching
-- constructor may inherit the old tag and the skipped writes.
heldReuse : KnownTag -> Nat -> Nat -> Bits64 -> ReusePlan
heldReuse kt sid cid bits =
  if sid == kt.sumId && cid == kt.ctorId then SameCtor bits else RetagCell

cloneSubtreeArmST : Bool -> UOpId -> KnownTag -> RegionNode -> RegionId -> CloneSlice ->
                    List RegionNode -> UOpId -> List UOpId -> EditST s -> ST s ()
cloneSubtreeArmST isHot resetId kt rn armR (Cloned midIds nodes _) descRgns tokHot pfxStmts st = do
  let curR = rn.rgnId
  rCap <- regionBoundST st; nCap <- nodeBoundST st
  rMap <- fromListNatMap rCap [(curR, armR)]; forEachST descRgns (\r => do nr <- freshRgnIdST st; insertST rMap r.rgnId nr)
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
              let plan = heldReuse kt rSid rCid uMask
              putNodeST st (mkStmtNode nid (TSum rSid) hm (tokHot :: fs') (InstReuse rSid rCid plan)).node)
          (do fs' <- remapIdsST nMap fs; putNodeST st (mkStmtNode nid (TSum rSid) hm fs' (InstCon rSid rCid FreshCell)).node))
      (InstDrop DropMaybeToken, [t]) => ifST (isHot && t == resetId)
        (putNodeST st (mkStmtNode nid TUnit hm [tokHot] (InstDrop DropToken)).node) copyNode
      _ => copyNode)
  mids' <- remapIdsST nMap midIds; tm' <- lookupNatMapOr nMap rn.term rn.term
  putRgnST st (MkRegionNode armR (Just curR) RgnSwitchArm [] [] (pfxStmts ++ mids') tm')
  forEachST descRgns (\r => do
    ids <- if isHot then pure r.stmts else filterListST (map (not . maybe False skipCold) . nodeAtST st) r.stmts
    let trimmed = retainBindings r ids
    Right mv <- relocateRegionST nMap rMap ({ parent := Just (fromMaybe curR r.parent) } trimmed) | Left _ => pure ()
    putRgnST st mv)

applyCellST : LayoutTable -> EditST s -> RegionNode -> CellPlan -> ST s ()
applyCellST layouts st rn (PlanSameRegion resetId reuseId xId kt pre (Cloned midIds nodes old)
                                         tail absGrps rSid rCid uMask rFields) = do
  let curR = rn.rgnId
  let plan = heldReuse kt rSid rCid uMask
  mDirectTerm <- directReturnTailST st tail reuseId
  hotR <- freshRgnIdST st; coldR <- freshRgnIdST st
  (preAnc, uniqNd, tokHot, hotPfx) <- setupHotST layouts curR xId kt pre absGrps hotR st
  coldPfx <- emitColdUnsharePrefixST xId absGrps coldR st
  nMapH <- cloneFlatSliceST hotR nodes [(resetId, tokHot)] st; hFields <- remapIdsST nMapH rFields; hMids <- remapIdsST nMapH midIds
  resHot <- freshStmtNodeST st (TSum rSid) hotR (tokHot :: hFields) (InstReuse rSid rCid plan)
  nMapC <- cloneFlatSliceST coldR nodes [] st; cFields <- remapIdsST nMapC rFields; cMids <- remapIdsST nMapC midIds
  resCold <- freshStmtNodeST st (TSum rSid) coldR cFields (InstCon rSid rCid FreshCell)
  swId <- freshTermNodeST st curR [uniqNd] (InstSwitch [(1, hotR)] coldR)
  let retired = resetId :: reuseId :: (map dupId absGrps ++ old)
  let arm : RegionId -> List UOpId -> List UOpId -> UOpId -> UOpId -> ST s ()
      arm r pfx mids res term =
        putRgnST st (MkRegionNode r (Just curR) RgnSwitchArm [] [] (pfx ++ mids ++ [res]) term)
      emit : (RegionId -> UOpId -> ST s UOpId) -> ST s ()
      emit exit = do
        arm hotR hotPfx hMids resHot !(exit hotR resHot)
        arm coldR coldPfx cMids resCold !(exit coldR resCold)
  case mDirectTerm of
    Just termId => do
      emit (\r, v => freshTermNodeST st r [v] InstReturn)
      putRgnST st ({ stmts $= (++ [uniqNd]), term := swId } (retainBindings rn preAnc))
      delNodesST st (termId :: retired)
    Nothing => do
      joinR <- freshRgnIdST st
      u <- freshNodeIdST st
      let resParam = MkBlockArg u (TSum rSid) Owned
      emit (\r, v => freshTermNodeST st r [v] (InstJump joinR))
      moveTailToJoinST tail joinR (Just (reuseId, resParam)) st
      putRgnST st (branchAt rn tail preAnc joinR uniqNd swId)
      delNodesST st retired
applyCellST layouts st rn (PlanCrossSubtree rid x kt pre slice@(Cloned _ _ old) ds rs) = do
  let curR = rn.rgnId
  hotR <- freshRgnIdST st; coldR <- freshRgnIdST st
  (kept, uniq, tok, hot) <- setupHotST layouts curR x kt pre ds hotR st
  cold <- emitColdUnsharePrefixST x ds coldR st
  cloneSubtreeArmST True rid kt rn hotR slice rs tok hot st
  cloneSubtreeArmST False rid kt rn coldR slice rs tok cold st
  sw <- freshTermNodeST st curR [uniq] (InstSwitch [(1, hotR)] coldR)
  putRgnST st ({ stmts $= (++ [uniq]), term := sw } (retainBindings rn kept))
  delNodesST st (rid :: rn.term :: (map dupId ds ++ old))
  delRgnsST st (map (.rgnId) rs)
applyCellST layouts st rn (PlanDrop dropId x kt pre tail absorbed) = do
  let curR = rn.rgnId
  joinR <- freshRgnIdST st; uniqR <- freshRgnIdST st; sharedR <- freshRgnIdST st
  (kept, uniq, tok, hot) <- setupHotST layouts curR x kt pre absorbed uniqR st
  release <- freshStmtNodeST st TUnit uniqR [tok] (InstDrop DropToken)
  let arm : RegionId -> List UOpId -> ST s ()
      arm r body = do
        jump <- freshTermNodeST st r [] (InstJump joinR)
        putRgnST st (MkRegionNode r (Just curR) RgnSwitchArm [] [] body jump)
  arm uniqR (hot ++ [release])
  arm sharedR !(emitColdUnsharePrefixST x absorbed sharedR st)
  sw <- freshTermNodeST st curR [uniq] (InstSwitch [(1, uniqR)] sharedR)
  moveTailToJoinST tail joinR Nothing st
  putRgnST st (branchAt rn tail kept joinR uniq sw)
  delNodesST st (dropId :: map dupId absorbed)

-- Reconsider the edited region and refresh both bounds after a split.
-- IDs grow monotonically and each stage starts at the first region.
-- Regions produced by cross-subtree cloning are marked in `crossCloned`
-- and charged against `crossBudget` so nested resets stay linearly bounded.
splitCellsST : LayoutTable -> EditST s -> SplitStage -> Nat -> ST s Bool
splitCellsST _ _ _ Z = pure False
splitCellsST layouts st stage n = do
  crossCloned <- newSTRef (the (SS.SortedSet RegionId) SS.empty)
  crossBudget <- newSTRef (the Nat 256)
  visit crossCloned crossBudget emptyBound (S n) False
  where
    markCrossST : STRef s (SS.SortedSet RegionId) -> STRef s Nat -> Bound Regions -> Bound Regions -> CellPlan -> ST s ()
    markCrossST cloned budget prevCap newCap (PlanCrossSubtree _ _ _ _ (Cloned _ ns _) _ _) = do
      modifySTRef cloned (\s0 => foldl (\acc, rid => SS.insert (idAt rid) acc) s0
        (if newCap.size > prevCap.size then [prevCap.size .. minus newCap.size 1] else []))
      modifySTRef budget (\b => minus b (S (length ns)))
    markCrossST _ _ _ _ _ = pure ()

    search : STRef s (SS.SortedSet RegionId) -> STRef s Nat -> Bound Definitions -> Bound Regions -> Bound Regions -> Nat ->
             ST s (Maybe (Bound Regions, RegionNode, CellPlan))
    search _ _ _ _ _ Z = pure Nothing
    search cloned budget nodes regions at (S rest) = do
      let (i, next) = allot at
      Just rn <- regionAtST st i | Nothing => search cloned budget nodes regions next rest
      Just p <- findCellST stage layouts st cloned budget nodes regions rn | Nothing => search cloned budget nodes regions next rest
      pure (Just (at, rn, p))

    visit : STRef s (SS.SortedSet RegionId) -> STRef s Nat -> Bound Regions -> Nat -> Bool -> ST s Bool
    visit _ _ _ Z changed = pure changed
    visit cloned budget first (S k) changed = do
      cap <- regionBoundST st
      Just (at, rn, p) <- search cloned budget !(nodeBoundST st) cap first (minus cap.size first.size)
        | Nothing => pure changed
      applyCellST layouts st rn p
      newCap <- regionBoundST st
      markCrossST cloned budget cap newCap p
      visit cloned budget at k True

-- Count ReleaseFields resets and DropFull drops in one pass over `f.nodes`.
countCellOps : List UOpNode -> (Nat, Nat)
countCellOps [] = (0, 0)
countCellOps (n :: ns) =
  let (r, d) = countCellOps ns in
  case n.instr of
    InstReset ReleaseFields => (S r, d)
    InstDrop DropFull       => (r, S d)
    _                       => (r, d)

-- Both stages own the same arena. Only expansion invalidates the initial
-- drop count, and rebuilding the graph between them would lose the index.
editCells : LayoutTable -> FnGraph -> Maybe (List UOpNode, List RegionNode)
editCells layouts f =
  let (resets, drops) = countCellOps f.nodes in
  if (drops == 0 && resets == 0) || isNil f.regions then Nothing else runST (\s => do
    st <- initEditST {s} f
    expanded <- splitCellsST layouts st ExpandResets resets
    n <- if expanded then fullDropsST st else pure drops
    specialized <- splitCellsST layouts st SpecializeDrops n
    ifST (expanded || specialized) (map Just (materializeBodyST st)) (pure Nothing))

-- The editor may split the root's body but cannot issue new binders.
-- Retain the original arguments at their actual position in the inventory.
-- The equality below follows from construction, independently of Eq Ty.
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

cellAction : LayoutTable -> (f : FnGraph) -> Either VerifyError (BodyAction NoShallow f)
cellAction layouts f with (editCells layouts f)
  _ | Nothing = Right (untouchedCell f)
  _ | Just (ns, rs) = case newBody f ns rs of
    Left err => Left (ErrInFunction f.fnName err)
    Right (Element g same) => Right (Recheck g same)

export
runDropSpecAndExpandReuse : (table : LayoutTable) -> (m : UIRModule) ->
  (0 paid : Charged table m.roots sigs m.fns) -> Either VerifyError (BodyRevision NoShallow m.fns)
runDropSpecAndExpandReuse table m _ = runST (\s => editBodies {s} m.fns (\f => pure (cellAction table f)))
