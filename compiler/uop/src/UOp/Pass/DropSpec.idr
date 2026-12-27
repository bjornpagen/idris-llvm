-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| IR-level Perceus Drop Specialization (`specializeDrops`) over the closed
||| 38-family Scoped-Region UOp IR (zero new opcodes) backed by flat O(1) `Linear.ST`
||| arenas (`EditST`), shared known-tag inference, barrier-safe absorbed-dup
||| analysis, and region-splitting helpers.
module UOp.Pass.DropSpec

import Data.Bits
import Data.DPair
import Data.Fin
import Data.List
import Data.List.Quantifiers
import Data.Maybe
import Concurrent.Parallel
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.Types
import public UOp.Pass.Layout
import UOp.Pass.Destination
import UOp.Pass.InlineGraph
import UOp.Pass.InlineUtil
import UOp.Pass.STTables
import UOp.Pass.TailLoop
import UOp.Props

%hide Prelude.(>>)
%default total

-- Each logical field owns one credit. Only one retain can be
-- replaced by that transfer. Other retains keep their original order.
public export
record FieldTransfer where
  constructor Transfer
  fieldIdx : Nat
  projectionId : UOpId
  dupId : UOpId

export
transferSlots : LayoutTable -> KnownTag -> List FieldSlot
transferSlots layouts kt = filter (requiresCredit layouts . (.ty)) (ctorFields kt.ctor)

-- 2. Flat `Linear.ST` Arena Edit State & Known-Tag Inference

-- Only this module holds write access to the arena and reverse indices.
export
record EditST (0 s : Type) where
  constructor MkEditST
  arena    : STFnArena s
  users    : STMap UOpId s (List UOpId)
  homes    : STMap RegionId s (List UOpId)
  children : STMap RegionId s (List RegionId)

export nodeBoundST : EditST s -> ST s (Bound Definitions)
nodeBoundST st = readSTRef st.arena.nextNode

export regionBoundST : EditST s -> ST s (Bound Regions)
regionBoundST st = readSTRef st.arena.nextRgn

export nodeAtST : EditST s -> UOpId -> ST s (Maybe UOpNode)
nodeAtST st = lookupNodeST st.arena

-- IDs are never recycled. Removing a consumer retires all its edges
-- with a single node-table deletion. Compact a reverse row when read,
-- instead of copying a high-fanout row after every single removal.
liveRow : Key k => STMap k s a -> STMap k s (List k) -> k -> ST s (List k)
liveRow nodes rows at = lookupNatMapOr rows at [] >>= filterListST (containsNatMap nodes)

export usersOfST : EditST s -> UOpId -> ST s (List UOpId)
usersOfST st = liveRow st.arena.nodeMap st.users

export regionAtST : EditST s -> RegionId -> ST s (Maybe RegionNode)
regionAtST st = lookupRegionST st.arena

-- An operand may occur more than once. Remaining consumers keep order & multiplicity.
unlinkSlot : Id space -> Maybe (List (Id space)) -> Maybe (List (Id space))
unlinkSlot _ Nothing = Nothing
unlinkSlot u (Just xs) = Just (filter (\x => not (x == u)) xs)

removeUses : EditST s -> UOpNode -> ST s ()
removeUses st n = forEachST n.src (\v => modifyNatMap st.users v (unlinkSlot n.nodeId))

-- Both field discovery and cross-arm cloning read exactly the relevant
-- home rows. Moving a node changes the row even with unchanged operands.
storeNode : EditST s -> Maybe RegionId -> UOpNode -> ST s ()
storeNode st old n = do
  unlessST (old == Just n.home) (do
    whenJustST old (\r => modifyNatMap st.homes r (unlinkSlot n.nodeId))
    consNatMap st.homes n.home n.nodeId)
  TailLoop.putNodeST st.arena n

insertNode : EditST s -> UOpNode -> ST s ()
insertNode st n = do
  indexReaders st.users n
  storeNode st Nothing n

public export putNodeST : EditST s -> UOpNode -> ST s ()
putNodeST st nd = do
  Just old <- lookupNodeST st.arena nd.nodeId | Nothing => insertNode st nd
  unlessST (old.src == nd.src) (do removeUses st old; indexReaders st.users nd)
  storeNode st (Just old.home) nd

public export
putRgnST : EditST s -> RegionNode -> ST s ()
putRgnST st rn = do
  old <- lookupRegionST st.arena rn.rgnId
  let parent = old >>= (.parent)
  unlessST (parent == rn.parent) (do
    whenJustST parent (\p => modifyNatMap st.children p (unlinkSlot rn.rgnId))
    whenJustST rn.parent (\p => consNatMap st.children p rn.rgnId))
  TailLoop.putRegionST st.arena rn

export initEditST : FnGraph -> ST s (EditST s)
initEditST fg = do
  arena <- loadFnArenaST fg
  uses <- newSTNatMap !(readSTRef arena.nextNode)
  homes <- newSTNatMap !(readSTRef arena.nextRgn)
  children <- newSTNatMap !(readSTRef arena.nextRgn)
  let st = MkEditST arena uses homes children
  forEachST fg.nodes (\nd => do
    indexReaders st.users nd
    consNatMap st.homes nd.home nd.nodeId)
  forEachST fg.regions (\rn =>
    whenJustST rn.parent (\p => consNatMap st.children p rn.rgnId))
  pure st

public export freshNodeIdST : EditST s -> ST s UOpId
freshNodeIdST st = allotST st.arena.nextNode

public export freshStmtNodeST : EditST s -> (ty : Ty) -> RegionId -> (xs : List UOpId) -> (ins : Instruction) ->
                                {auto 0 ok : opRole (instructionOp ins) = RoleStmt} ->
                                {auto 0 arity : Fits ins xs} -> {auto 0 result : Concludes ins ty} -> ST s UOpId
freshStmtNodeST st ty home srcs ins {ok} = do
  nid <- freshNodeIdST st
  insertNode st (mkStmtNode nid ty home srcs ins {ok}).node
  pure nid

public export freshTermNodeST : EditST s -> RegionId -> (xs : List UOpId) -> (ins : Instruction) ->
                                {auto 0 ok : opRole (instructionOp ins) = RoleTerm} ->
                                {auto 0 arity : Fits ins xs} -> ST s UOpId
freshTermNodeST st home srcs ins {ok} = do
  nid <- freshNodeIdST st
  insertNode st (mkTermNode nid home srcs ins {ok}).node
  pure nid

public export freshRgnIdST : EditST s -> ST s RegionId
freshRgnIdST st = allotST st.arena.nextRgn
public export delNodesST : EditST s -> List UOpId -> ST s ()
delNodesST st ids = forEachST ids (deleteNodeST st.arena)
public export delRgnsST : EditST s -> List RegionId -> ST s ()
delRgnsST st ids = forEachST ids (deleteRegionST st.arena)

export
materializeBodyST : EditST s -> ST s (List UOpNode, List RegionNode)
materializeBodyST st = do
  fg <- freezeFnArenaST st.arena
  pure (fg.nodes, fg.regions)

export
fullDropsST : EditST s -> ST s Nat
fullDropsST st = foldIdMap (\i, _, nd => case nd.instr of InstDrop DropFull => S i; _ => i) 0 st.arena.nodeMap

export remapIdsST : STMap UOpId s UOpId -> List UOpId -> ST s (List UOpId)
remapIdsST nm = mapListST (\u => lookupNatMapOr nm u u)

export lookupNodesST : EditST s -> List UOpId -> ST s (List UOpNode)
lookupNodesST st = map reverse . foldListST (\ns, u => map (maybe ns (:: ns)) (nodeAtST st u)) []

-- Only the selected subtree is traversed. The local sorts recover the
-- dense arena's canonical ordinal order for region and node assignment.
export
subtreeST : EditST s -> Bound Regions -> List RegionId -> ST s (VisitedView RegionId s, List RegionNode)
subtreeST st cap roots = do
  found <- newSTRef (the (List RegionNode) [])
  res <- visitOnceCheckedST cap roots (\r => do
    Just rn <- lookupRegionST st.arena r | Nothing => pure []
    modifySTRef found (rn ::)
    lookupNatMapOr st.children r [])
  case res of
    Left _ => pure (!(emptyVisitedView cap), [])
    Right inside => do
      regions <- readSTRef found
      pure (inside, sortBy (\a, b => compare a.rgnId b.rgnId) regions)

export
regionNodesST : EditST s -> List RegionNode -> ST s (List UOpNode)
regionNodesST st regions = do
  ns <- foldListST (\acc, r => map (++ acc) (lookupNatMapOr st.homes r.rgnId [])) [] regions
  lookupNodesST st (sort ns)

public export makeCloneBitsST : Bound Definitions -> List UOpId -> List UOpNode -> ST s (STSet UOpId s)
makeCloneBitsST nCap ids nds = do
  bs <- newSTBitSet nCap; forEachST ids (setBitST bs); forEachST nds (\n => setBitST bs n.nodeId); pure bs

||| Infer proven non-atom heap constructor tag for `xId` inside `rgnId` via
||| direct producers, single-ctor sums, explicit switch arms, and sole default arms.
public export
inferKnownTagST : LayoutTable -> STMap UOpId s UOpNode -> STMap UOpId s BlockArg -> STMap RegionId s RegionNode ->
                  Nat -> RegionId -> UOpId -> ST s (Maybe KnownTag)
inferKnownTagST layouts nMap args rMap maxSteps rgnId xId = do
  Just (TSum sid) <- lookupValueTyST nMap args xId | _ => pure Nothing
  producer <- lookupNatMap nMap xId
  False <- pure (maybe False isImmortalVal producer) | True => pure Nothing
  let Just si = findSum sid layouts | Nothing => pure Nothing
  cid <- knownCtorIdST si (lookupNatMap nMap) (lookupNatMap rMap) maxSteps rgnId xId
  pure (cid >>= mkKnownTag layouts sid)

export
editKnownTagST : LayoutTable -> EditST s -> Nat -> RegionId -> UOpId -> ST s (Maybe KnownTag)
editKnownTagST layouts st = inferKnownTagST layouts st.arena.nodeMap st.arena.argMap st.arena.rgnMap

-- 3. Soundness Barriers, Absorbed Dup Collection & Shared Unpack Emitters

-- Delegates memory classification directly to A4's canonical `UOp.Props`.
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
isFieldConsumeOp ins               = case (instrProps ins).memory of
  IMemPure => False
  _        => True

isCellBarrier : UOpId -> UOpNode -> Bool
isCellBarrier xId nd =
  not (null (childRegionsOfNode nd)) ||
  (elem xId nd.src && (nd.op == OpDup || isFieldConsumeOp nd.instr))

public export fieldIdxOfCellST : EditST s -> UOpId -> KnownTag -> UOpId -> ST s (Maybe (Nat, Ty))
fieldIdxOfCellST st xId kt uid = map (\mnd => mnd >>= (\nd => case (nd.instr, nd.src) of
  (InstField sid cid fi, [c]) => if c == xId && sid == kt.sumId && cid == kt.ctorId then Just (fi, nd.ty) else Nothing
  _ => Nothing)) (nodeAtST st uid)

-- Visit consumers backwards so an intervening use blocks absorption.
export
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
          whenST (isFieldConsumeOp nd.instr) $ forEachST nd.src $ \v => do
            mf <- fieldIdxOfCellST st xId kt v
            whenJustST mf (\p => setBitST blocked (fst p))
          walk blocked rest acc

public export
transferred : Nat -> List FieldTransfer -> Maybe UOpId
transferred i xs = map projectionId (find (\x => x.fieldIdx == i) xs)

public export anchoredFieldsOfCellST : EditST s -> UOpId -> KnownTag -> List UOpId -> ST s (STNatMap s UOpId)
anchoredFieldsOfCellST st xId kt preKeep = do
  ex <- newSTNatMap (S (foldl (\m, sl => max m sl.logicalIdx) 0 (ctorFields kt.ctor)))
  forEachST preKeep (\s => do mf <- fieldIdxOfCellST st xId kt s; whenJustST mf (\(fi, _) => insertNatMap ex fi s))
  pure ex

-- A successful probe transfers one credit per tracked field to the
-- named projection. The reset carries these in physical layout order.
public export
emitHotUnpackPrefixST : LayoutTable -> UOpId -> KnownTag -> List FieldTransfer ->
                        STNatMap s UOpId -> RegionId -> EditST s -> ST s (UOpId, List UOpId)
emitHotUnpackPrefixST layouts xId kt absorbed existing hotR st = do
  loads <- newSTVec 8
  drops <- newSTVec 8
  let slots = transferSlots layouts kt
  grants <- mapListST (\sl => do
    Nothing <- pure (transferred sl.logicalIdx absorbed) | Just u => pure u
    found <- lookupNatMap existing sl.logicalIdx
    v <- case found of
      Just u => pure u
      Nothing => do
        u <- freshStmtNodeST st sl.ty hotR [xId] (InstField kt.sumId kt.ctorId sl.logicalIdx) {result = Refl}
        _ <- pushSTVec loads u
        pure u
    drop <- freshStmtNodeST st TUnit hotR [v] (InstDrop DropFull)
    _ <- pushSTVec drops drop
    pure v) slots
  tok <- freshStmtNodeST st TReuseTok hotR (xId :: grants) (InstReset (TakeFields kt.sumId kt.ctorId))
  ls <- toListSTVec loads
  ds <- toListSTVec drops
  pure (tok, ls ++ (tok :: ds))

public export
emitColdUnsharePrefixST : UOpId -> List FieldTransfer -> RegionId -> EditST s -> ST s (List UOpId)
emitColdUnsharePrefixST xId absorbed coldR st = do
  copies <- mapListST (\x => freshStmtNodeST st TUnit coldR [x.projectionId] InstDup) absorbed
  unshare <- freshStmtNodeST st TUnit coldR [xId] (InstDrop DropUnshare)
  pure (copies ++ [unshare])

-- Traverse exactly the forward slice of floating users owned here.
-- Every ID enters the worklist once, even across a diamond of uses.
public export
visitSlice : EditST s -> RegionId -> List UOpId -> (UOpNode -> ST s ()) -> ST s (VisitedView UOpId s)
visitSlice st curR roots visit = do
  cap <- readSTRef st.arena.nextNode
  res <- visitOnceCheckedST cap roots (\u => do
    mn <- lookupNodeST st.arena u
    whenJustST mn visit
    deps <- lookupNatMapOr st.users u []
    filterListST (\v => map (maybe False (\n => n.home == curR && floatingRecipe n)) (lookupNodeST st.arena v)) deps)
  case res of
    Left _ => emptyVisitedView cap
    Right view => pure view

-- Moving a node can bypass reindexing only when it retains its key
-- and every operand in the same order.
relocateST : EditST s -> (old, new : UOpNode) ->
             (0 key : new.nodeId = old.nodeId) -> (0 inputs : new.src = old.src) -> ST s ()
relocateST st old new _ _ = storeNode st (Just old.home) new

-- A prefix join can still reference a value defined in the tail. It
-- remains a sibling of the new join, hence cannot observe its locals.
-- Seal exactly the moves and child edges before issuing any new IDs.
export
record TailPlan where
  constructor SealedTail
  owner : RegionId
  remaining : List (Nat, RegionId)
  rest : List UOpId
  final : UOpId
  moved : List UOpNode
  children : List RegionId

export
planTailST : EditST s -> RegionNode -> List UOpId -> List UOpId ->
             Maybe UOpId -> ST s (Maybe TailPlan)
planTailST st rn keep post param = do
  let roots = rn.term :: post
  moving <- newSTRef (the (List UOpNode) [])
  moved <- visitSlice st rn.rgnId (maybe roots (:: roots) param)
              (\n => modifySTRef moving (n ::))
  True <- unchanged moved keep | False => pure Nothing
  nodes <- readSTRef moving
  let cut = minus (length rn.stmts) (length post)
      tailDecls = mapMaybe (\(pos, r) => if pos >= cut then Just (minus pos cut, r) else Nothing) rn.decls
      kids = map snd tailDecls ++ concatMap childRegionsOfNode nodes
  cap <- regionBoundST st
  True <- closed moved kids cap nodes | False => pure Nothing
  pure (Just (SealedTail rn.rgnId tailDecls post rn.term nodes kids))
  where
    unchanged : VisitedView UOpId s -> List UOpId -> ST s Bool
    unchanged _ [] = pure True
    unchanged moved (u :: us) = do
      False <- memberVisited moved u | True => pure False
      unchanged moved us

    below : List RegionId -> Bound Regions -> RegionId -> ST s Bool
    below kids cap atR =
      ifST (atR == rn.rgnId) (pure False) $
        anyListST (\k => ifST (k == rn.rgnId) (pure False)
          (map (== AncestorFound) (checkRegionAncestorST cap (lookupRegionST st.arena) atR k))) kids

    checkUses : VisitedView UOpId s -> List RegionId -> Bound Regions -> List UOpId -> ST s Bool
    checkUses _ _ _ [] = pure True
    checkUses moved kids cap (u :: us) = do
      inside <- memberVisited moved u
      if inside then checkUses moved kids cap us else do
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

export
directReturnTailST : EditST s -> TailPlan -> UOpId -> ST s (Maybe UOpId)
directReturnTailST st tail resId =
  if not (null tail.rest && null tail.remaining && null tail.children) then pure Nothing else do
    mTerm <- nodeAtST st tail.final
    pure (case mTerm of
      Just tn => if tn.instr == InstReturn && tn.src == [resId] then Just tail.final else Nothing
      Nothing => Nothing)

export
moveTailToJoinST : TailPlan -> RegionId -> Maybe (UOpId, BlockArg) -> EditST s -> ST s ()
moveTailToJoinST plan joinR param st = do
  forEachST plan.moved (\n =>
    relocateST st n (rehomeNode joinR n) Refl Refl)
  forEachST plan.children (\rid => do
    mcr <- lookupRegionST st.arena rid
    whenJustST mcr (\cr => putRgnST st ({ parent := Just joinR } cr)))
  whenJustST param (\(old, new) => do
    uses <- lookupNatMapOr st.users old []
    forEachST uses (\u => do
      mu <- lookupNodeST st.arena u
      whenJustST mu (\nd => putNodeST st (withNodeSrc nd (remapSrc (\v => if v == old then new.argId else v) nd.src)))))
  putRgnST st (MkRegionNode joinR (Just plan.owner) RgnJoin (maybe [] (\(_, v) => [v]) param) plan.remaining plan.rest plan.final)

-- The inspected prefix and the new join share one lexical cut. A declaration
-- belonging to the moved suffix is installed by moveTailToJoinST instead.
export
branchAt : RegionNode -> TailPlan -> List UOpId -> RegionId -> UOpId -> UOpId -> RegionNode
branchAt rn plan kept joinR probe sw =
  let cut = minus (length rn.stmts) (length plan.rest)
      prior = takeWhile (\(pos, _) => pos < cut) rn.decls
      start = retainBindings ({decls := prior} rn) kept
  in {decls $= (++ [(length kept, joinR)]), stmts $= (++ [probe]), term := sw} start

-- Single transitive reuse-taint authority on final physical graph + exact layout
-- (retires emit-time `unsizedCtors` scans in `LLVM/Types.idr`).
public export
data SumUnsizedState = RawSumUnsized | ReusedCtorIds (List Nat)

export
data UnsizedCtors : (0 table : LayoutTable) -> (0 m : UIRModule) -> Type where
  MkUnsizedCtors : (owner : LayoutTable) -> List (Nat, SumUnsizedState) -> UnsizedCtors owner m

public export
isRawUnsized : UnsizedCtors table m -> Nat -> Bool
isRawUnsized (MkUnsizedCtors _ entries) sid = case lookup sid entries of
  Just RawSumUnsized => True
  _                  => False

-- Fails closed (`True`) when `sid` is absent from the owning `LayoutTable`.
public export
isUnsizedCtor : UnsizedCtors table m -> Nat -> Nat -> Bool
isUnsizedCtor (MkUnsizedCtors owner entries) sid cid =
  if isNothing (findSum sid owner) then True
  else case lookup sid entries of
    Just RawSumUnsized      => True
    Just (ReusedCtorIds cs) => elem cid cs
    Nothing                 => False

export
unsizedEntries : UnsizedCtors table m -> List (Nat, SumUnsizedState)
unsizedEntries (MkUnsizedCtors _ entries) = entries

private
data UnsizedCellST : (0 s : Type) -> Type where
  RawCell : UnsizedCellST s
  ReusedCell : STNatMap s () -> UnsizedCellST s

export
computeUnsizedCtors : (table : LayoutTable) -> (m : UIRModule) -> UnsizedCtors table m
computeUnsizedCtors table m = MkUnsizedCtors table $ runST (\s => do
  unsized <- newSTArray {s} table.sumCount (the (Maybe (UnsizedCellST s)) Nothing)
  depsRef <- newSTRef (the (List (Nat, Maybe Nat, Nat, Nat)) [])
  anyMarkedRef <- newSTRef False
  let lookupSC : Nat -> Nat -> Maybe (SumLayoutInfo, CtorLayout)
      lookupSC sid cid = do
        si <- findSum sid table
        cl <- findCtor cid si
        Just (si, cl)
      markRaw : Nat -> ST s ()
      markRaw sid = whenJustST (sumPosition sid table) (\(Element sl ok) =>
        writeSTArray unsized sl {ok} (Just RawCell) >> writeSTRef anyMarkedRef True)
      markCtor : Nat -> Nat -> ST s ()
      markCtor sid cid = whenJustST (sumPosition sid table) (\(Element sl ok) => do
        cur <- readSTArray unsized sl {ok}
        case cur of
          Just RawCell => pure ()
          Just (ReusedCell cs) =>
            unlessST !(containsNatMap cs cid)
              (insertNatMap cs cid () >> writeSTRef anyMarkedRef True)
          Nothing => do
            cs <- newSTNatMap (the Nat 4)
            insertNatMap cs cid ()
            writeSTArray unsized sl {ok} (Just (ReusedCell cs))
            writeSTRef anyMarkedRef True)
  forEachST m.fns (\fg =>
    whenST (any (\nd => nd.op == OpReuse || nd.op == OpAlloc) fg.nodes) $ do
      defs <- definitionTableST fg
      forEachST fg.nodes (\nd => case nd.instr of
        InstReuse sid cid plan =>
          unlessST (keepsTag plan) $ case nd.src of
            tok :: _ => do
              let dstBytes = do
                    (_, cl) <- lookupSC sid cid
                    if ctorIsAtom cl then Nothing else Just (ctorTotalBytes cl)
              orig <- case !(lookupST defs tok) of
                Just (Result rst) => case (rst.instr, rst.src) of
                  (InstReset ReleaseFields, src :: _) => do
                    mSrc <- lookupST defs src
                    pure $ case map defTy mSrc of
                      Just (TSum srcSid) =>
                        map (\b => [(srcSid, the (Maybe Nat) Nothing, b)]) (findSum srcSid table >>= (.uniformCellBytes))
                      _ => Nothing
                  (InstReset (TakeFields srcSid srcCid), _) =>
                    pure $ do
                      (_, cl) <- lookupSC srcSid srcCid
                      if ctorIsAtom cl then Nothing else Just [(srcSid, Just srcCid, ctorTotalBytes cl)]
                  _ => pure Nothing
                _ => pure Nothing
              case orig of
                Just srcs@(_ :: _) =>
                  if isJust dstBytes && all (\(_, _, b) => Just b == dstBytes) srcs
                    then forEachST srcs (\(srcSid, mSrcCid, _) =>
                           unlessST (srcSid == sid && mSrcCid == Just cid)
                             (modifySTRef depsRef ((srcSid, mSrcCid, sid, cid) ::)))
                    else markCtor sid cid
                _ => markCtor sid cid
            [] => markCtor sid cid
        InstAlloc _ => case nd.ty of
          TSum sid => markRaw sid
          _ => pure ()
        _ => pure ()))
  whenST !(readSTRef anyMarkedRef) $ do
    deps <- readSTRef depsRef
    offArr <- newSTArray {s} table.sumCount (the Nat 0)
    totalCtors <- foldListST (\off, si => do
      whenJustST (sumPosition si.sumId table) (\(Element sl ok) =>
        writeSTArray offArr sl {ok} off)
      pure (off + length si.ctors)) 0 table.sums
    let findCtorIdx : Nat -> Nat -> List CtorLayout -> Maybe Nat
        findCtorIdx _ _ [] = Nothing
        findCtorIdx i cid (c :: cs) = if c.ctorId == cid then Just i else findCtorIdx (S i) cid cs
        nodeKey : Nat -> Maybe Nat -> ST s (List Nat)
        nodeKey sid mCid = case (sumPosition sid table, findSum sid table) of
          (Just (Element sl ok), Just si) => do
            off <- readSTArray offArr sl {ok}
            pure $ case mCid of
              Nothing  => case length si.ctors of Z => []; S k => map (off +) [0 .. k]
              Just cid => maybe [] (\i => [off + i]) (findCtorIdx 0 cid si.ctors)
          _ => pure []
    adj <- newSTIdTable {s} totalCtors (the (List (Nat, Nat, Nat)) [])
    forEachST deps (\(srcSid, mSrcCid, dstSid, dstCid) => do
      us <- nodeKey srcSid mSrcCid
      vs <- nodeKey dstSid (Just dstCid)
      forEachST us (\u => forEachST vs (\v =>
        modifyIdTable adj u ((v, dstSid, dstCid) ::))))
    wlSeeds <- newSTVec 16
    forEachST table.sums (\si => whenJustST (sumPosition si.sumId table) (\(Element sl ok) => do
      cur <- readSTArray unsized sl {ok}
      case cur of
        Nothing => pure ()
        Just RawCell => nodeKey si.sumId Nothing >>= flip forEachST (\u => ignore (pushSTVec wlSeeds u))
        Just (ReusedCell cs) => forEachST !(toListNatMap cs) (\(cid, _) =>
          nodeKey si.sumId (Just cid) >>= flip forEachST (\u => ignore (pushSTVec wlSeeds u)))))
    seeds <- toListSTVec wlSeeds
    ignore $ visitOnceCheckedST totalCtors seeds (\u => do
      es <- readIdTableOr adj u []
      forEachST es (\(_, dstSid, dstCid) => markCtor dstSid dstCid)
      pure (map fst es))
  foldListST (\acc, si => case sumPosition si.sumId table of
    Nothing => pure acc
    Just (Element sl ok) => do
      cur <- readSTArray unsized sl {ok}
      case cur of
        Nothing => pure acc
        Just RawCell => pure ((si.sumId, RawSumUnsized) :: acc)
        Just (ReusedCell cm) => map (\cs => (si.sumId, ReusedCtorIds (map fst cs)) :: acc) (toListNatMap cm)) [] table.sums)
