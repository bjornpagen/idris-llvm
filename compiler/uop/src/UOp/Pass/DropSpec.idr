-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| IR-level Perceus Drop Specialization (`specializeDrops`) over the closed
||| 38-family Scoped-Region UOp IR (zero new opcodes) backed by flat O(1) `Linear.ST`
||| arenas (`EditST`), shared known-tag inference, barrier-safe absorbed-dup
||| analysis, and region-splitting helpers.
module UOp.Pass.DropSpec

import Data.Bits
import Data.List
import Data.List.Quantifiers
import Data.Maybe
import Concurrent.Parallel
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.Types
import UOp.Pass.Layout
import UOp.Pass.Borrow
import UOp.Pass.Destination
import UOp.Pass.STTables

%hide Prelude.(>>)
%default total

||| Non-atom heap constructor proof: atoms and pure-atom enums are unrepresentable.
public export
record KnownTag where
  constructor MkKnownTag
  sumId, ctorId   : Nat
  sumInfo         : SumLayoutInfo
  ctor            : CtorLayout
  0 heapPayloadOk : not (ctorIsAtom ctor) = True

public export
mkKnownTag : LayoutTable -> Nat -> Nat -> Maybe KnownTag
mkKnownTag layouts sid cid = do
  si <- findSum sid layouts
  if si.maxCellBytes == 0 then Nothing else do
    cl <- findCtor cid si
    if ctorTotalBytes cl < cellHeaderBytes then Nothing else checkPayload si cl
  where
    checkPayload : SumLayoutInfo -> CtorLayout -> Maybe KnownTag
    checkPayload si cl with (ctorIsAtom cl) proof eq
      _ | True  = Nothing
      _ | False = Just (MkKnownTag sid cid si cl (rewrite eq in Refl))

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

public export
record DropSpecStats where
  constructor MkDropSpecStats
  dropsSpecialized, dupsEliminatedOnUnique, deadFieldDropsInlined, tokenDropsEmitted, unsharesEmitted : Nat

public export
Eq DropSpecStats where
  a == b = [a.dropsSpecialized, a.dupsEliminatedOnUnique, a.deadFieldDropsInlined, a.tokenDropsEmitted, a.unsharesEmitted]
        == [b.dropsSpecialized, b.dupsEliminatedOnUnique, b.deadFieldDropsInlined, b.tokenDropsEmitted, b.unsharesEmitted]

public export
Show DropSpecStats where
  show s = "DropSpec{drops=" ++ show s.dropsSpecialized ++ ", dupsSaved=" ++ show s.dupsEliminatedOnUnique
        ++ ", deadDrops=" ++ show s.deadFieldDropsInlined ++ ", tokDrops=" ++ show s.tokenDropsEmitted
        ++ ", unshares=" ++ show s.unsharesEmitted ++ "}"

public export zeroDropSpecStats : DropSpecStats; zeroDropSpecStats = MkDropSpecStats 0 0 0 0 0
public export addDropSpecStats : DropSpecStats -> DropSpecStats -> DropSpecStats
addDropSpecStats a b = MkDropSpecStats
  (a.dropsSpecialized + b.dropsSpecialized) (a.dupsEliminatedOnUnique + b.dupsEliminatedOnUnique)
  (a.deadFieldDropsInlined + b.deadFieldDropsInlined) (a.tokenDropsEmitted + b.tokenDropsEmitted)
  (a.unsharesEmitted + b.unsharesEmitted)

-- 2. Flat `Linear.ST` Arena Edit State & Known-Tag Inference

-- Only this module holds write access to the forward and reverse maps.
export
record EditST (0 s : Type) where
  constructor MkEditST
  nextNode : STRef s UOpId; nextRgn : STRef s RegionId
  nodeMap  : STNatMap s UOpNode; rgnMap : STNatMap s RegionNode
  argMap   : STNatMap s BlockArg
  users    : STNatMap s (List UOpId)
  homes    : STNatMap s (List UOpId)
  children : STNatMap s (List RegionId)

export nodeBoundST : EditST s -> ST s UOpId
nodeBoundST st = readSTRef st.nextNode

export regionBoundST : EditST s -> ST s RegionId
regionBoundST st = readSTRef st.nextRgn

export nodeAtST : EditST s -> UOpId -> ST s (Maybe UOpNode)
nodeAtST st = lookupNatMap st.nodeMap

-- IDs are never recycled. Removing a consumer retires all its edges
-- with a single node-table deletion. Compact a reverse row when read,
-- instead of copying a high-fanout row after every single removal.
liveRow : STNatMap s a -> STNatMap s (List Nat) -> Nat -> ST s (List Nat)
liveRow nodes rows k = do
  xs <- lookupNatMapOr rows k []
  ys <- live xs
  pure ys
  where
    live : List Nat -> ST s (List Nat)
    live [] = pure []
    live (x :: xs) = do
      present <- containsNatMap nodes x
      tail <- live xs
      pure (if present then x :: tail else tail)

export usersOfST : EditST s -> UOpId -> ST s (List UOpId)
usersOfST st = liveRow st.nodeMap st.users

-- Region IDs grow monotonically. Search in ID order without allocating
-- a snapshot of the whole region table after every split.
export
findSplitST : EditST s -> Nat -> Nat -> (RegionNode -> ST s (Maybe a)) ->
              ST s (Maybe (RegionNode, a))
findSplitST st first cap plan = search first (minus cap first)
  where
    search : Nat -> Nat -> ST s (Maybe (RegionNode, a))
    search _ Z = pure Nothing
    search i (S rest) = do
      Just rn <- lookupNatMap st.rgnMap i | Nothing => search (S i) rest
      Just pl <- plan rn | Nothing => search (S i) rest
      pure (Just (rn, pl))

-- An operand may occur more than once. The remaining consumers keep
-- their order and multiplicity, even when other operands alias.
data Unlinked : UOpId -> List UOpId -> List UOpId -> Type where
  Empty : Unlinked u [] []
  Omit : (0 same : (x == u) = True) -> Unlinked u xs ys -> Unlinked u (x :: xs) ys
  Keep : (0 diff : (x == u) = False) -> Unlinked u xs ys -> Unlinked u (x :: xs) (x :: ys)

unlink : UOpId -> List UOpId -> List UOpId
unlink u = filter (\x => not (x == u))

0 unlinkExact : (u : UOpId) -> (xs : List UOpId) -> Unlinked u xs (unlink u xs)
unlinkExact u [] = Empty
unlinkExact u (x :: xs) with (x == u) proof eq
  _ | True = Omit eq (unlinkExact u xs)
  _ | False = Keep eq (unlinkExact u xs)

-- A present row remains present even after its last reader leaves.
unlinkSlot : UOpId -> Maybe (List UOpId) -> Maybe (List UOpId)
unlinkSlot u Nothing = Nothing
unlinkSlot u (Just xs) = Just (unlink u xs)

0 unlinkSlotLaw : (u : UOpId) -> (row : Maybe (List UOpId)) ->
                  unlinkSlot u row = map (unlink u) row
unlinkSlotLaw u Nothing = Refl
unlinkSlotLaw u (Just xs) = Refl

addUses : EditST s -> UOpNode -> ST s ()
addUses st n = forEachST n.src (\v => consNatMap st.users v n.nodeId)

removeUses : EditST s -> UOpNode -> ST s ()
removeUses st n = forEachST n.src (\v => modifyNatMap st.users v (unlinkSlot n.nodeId))

-- Both field discovery and cross-arm cloning read exactly the relevant
-- home rows. Moving a node changes the row even with unchanged operands.
storeNode : EditST s -> Maybe RegionId -> UOpNode -> ST s ()
storeNode st old n = do
  unlessST (old == Just n.home) (do
    whenJustST old (\r => modifyNatMap st.homes r (unlinkSlot n.nodeId))
    consNatMap st.homes n.home n.nodeId)
  insertNatMap st.nodeMap n.nodeId n

insertNode : EditST s -> UOpNode -> ST s ()
insertNode st n = do
  addUses st n
  storeNode st Nothing n

public export putNodeST : EditST s -> UOpNode -> ST s ()
putNodeST st nd = do
  Just old <- lookupNatMap st.nodeMap nd.nodeId | Nothing => insertNode st nd
  unlessST (old.src == nd.src) (do removeUses st old; addUses st nd)
  storeNode st (Just old.home) nd

public export
putRgnST : EditST s -> RegionNode -> ST s ()
putRgnST st rn = do
  old <- lookupNatMap st.rgnMap rn.rgnId
  let parent = old >>= (.parent)
  unlessST (parent == rn.parent) (do
    whenJustST parent (\p => modifyNatMap st.children p (unlinkSlot rn.rgnId))
    whenJustST rn.parent (\p => consNatMap st.children p rn.rgnId))
  forEachST rn.args (\a => insertNatMap st.argMap a.argId a)
  insertNatMap st.rgnMap rn.rgnId rn

public export initEditST : FnGraph -> ST s (EditST s)
initEditST fg = do
  let nCap = definitionCapacity fg
      rCap = regionCapacity fg
  nxtN <- newSTRef nCap; nxtR <- newSTRef rCap; nMap <- newSTNatMap nCap; rMap <- newSTNatMap rCap
  args <- newSTNatMap nCap
  uses <- newSTNatMap nCap
  homes <- newSTNatMap rCap
  children <- newSTNatMap rCap
  let st = MkEditST nxtN nxtR nMap rMap args uses homes children
  forEachST fg.nodes (insertNode st)
  forEachST fg.regions (putRgnST st)
  pure st

public export freshNodeIdST : EditST s -> ST s UOpId
freshNodeIdST st = do nid <- readSTRef st.nextNode; writeSTRef st.nextNode (S nid); pure nid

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
freshRgnIdST st = do rid <- readSTRef st.nextRgn; writeSTRef st.nextRgn (S rid); pure rid
public export delNodesST : EditST s -> List UOpId -> ST s ()
delNodesST st ids = forEachST ids (deleteNatMap st.nodeMap)
public export delRgnsST : EditST s -> List RegionId -> ST s (); delRgnsST st ids = forEachST ids (deleteNatMap st.rgnMap)

materializeBodyST : EditST s -> ST s (List UOpNode, List RegionNode)
materializeBodyST st = do
  ns <- valuesNatMap st.nodeMap
  rs <- valuesNatMap st.rgnMap
  pure (ns, rs)

public export materializeFnST : FnGraph -> EditST s -> ST s FnGraph
materializeFnST fg st = do
  (ns, rs) <- materializeBodyST st
  pure ({ nodes := ns, regions := rs } fg)

public export remapIdsST : STNatMap s UOpId -> List UOpId -> ST s (List UOpId)
remapIdsST _ [] = pure []
remapIdsST nm (u :: us) = do u' <- lookupNatMapOr nm u u; map (u' ::) (remapIdsST nm us)

public export filterNotBitST : STBitSet s -> List UOpId -> ST s (List UOpId)
filterNotBitST _ [] = pure []
filterNotBitST bs (u :: us) = do b <- testBitST bs u; rest <- filterNotBitST bs us; pure (if b then rest else u :: rest)

public export lookupNodesST : EditST s -> List UOpId -> ST s (List UOpNode)
lookupNodesST st ids = do
  out <- newSTVec (length ids)
  forEachST ids (\u => do mu <- nodeAtST st u; whenJustST mu (\n => do _ <- pushSTVec out n; pure ()))
  toListSTVec out

-- Only the selected subtree is traversed. The local sorts recover the
-- dense arena's canonical ordinal order for region and node assignment.
export
subtreeST : EditST s -> Nat -> List RegionId -> ST s (STBitSet s, List RegionNode)
subtreeST st cap roots = do
  work <- newVisitWorklist cap
  ids <- newSTRef (the (List Nat) [])
  pushAllWorklist work roots
  drainVisitOnce work (\r => do
    Just _ <- lookupNatMap st.rgnMap r | Nothing => pure ()
    modifySTRef ids (r ::)
    kids <- lookupNatMapOr st.children r []
    pushAllWorklist work kids)
  out <- newSTVec 8
  rs <- readSTRef ids
  forEachST (sort rs) (\r => do
    Just n <- lookupNatMap st.rgnMap r | Nothing => pure ()
    _ <- pushSTVec out n
    pure ())
  regions <- toListSTVec out
  pure (visitedSet work, regions)

export
regionNodesST : EditST s -> List RegionNode -> ST s (List UOpNode)
regionNodesST st regions = do
  ids <- newSTRef (the (List Nat) [])
  forEachST regions (\r => do
    ns <- lookupNatMapOr st.homes r.rgnId []
    modifySTRef ids (ns ++))
  ns <- readSTRef ids
  lookupNodesST st (sort ns)

public export makeCloneBitsST : Nat -> List UOpId -> List UOpNode -> ST s (STBitSet s)
makeCloneBitsST nCap ids nds = do
  bs <- newSTBitSet nCap; forEachST ids (setBitST bs); forEachST nds (\n => setBitST bs n.nodeId); pure bs

public export collectSubtreeRgnsST : List RegionNode -> Nat -> List RegionId -> ST s (STBitSet s)
collectSubtreeRgnsST rs cap0 roots = do
  let cap = foldl (\m, r => max m (S r.rgnId)) cap0 rs
  kids <- newSTNatMap cap; forEachST rs (\r => whenJustST r.parent (\p => consNatMap kids p r.rgnId))
  wl <- newVisitWorklist cap; pushAllWorklist wl roots
  drainVisitOnce wl (\r => do cs <- lookupNatMapOr kids r []; pushAllWorklist wl cs)
  pure (visitedSet wl)

||| Infer proven non-atom heap constructor tag for `xId` inside `rgnId` via
||| direct producers, single-ctor sums, explicit switch arms, and sole default arms.
public export
inferKnownTagST : LayoutTable -> STNatMap s UOpNode -> STNatMap s BlockArg -> STNatMap s RegionNode ->
                  Nat -> RegionId -> UOpId -> ST s (Maybe KnownTag)
inferKnownTagST layouts nMap args rMap maxSteps rgnId xId = do
  Just (TSum sid) <- lookupValueTyST nMap args xId | _ => pure Nothing
  producer <- lookupNatMap nMap xId
  False <- pure (maybe False isImmortalVal producer) | True => pure Nothing
  let Just si = findSum sid layouts | Nothing => pure Nothing
  cid <- findKnownCtorIdST si (lookupNatMap nMap) (lookupNatMap rMap) maxSteps rgnId xId
  pure (cid >>= mkKnownTag layouts sid)

export
editKnownTagST : LayoutTable -> EditST s -> Nat -> RegionId -> UOpId -> ST s (Maybe KnownTag)
editKnownTagST layouts st = inferKnownTagST layouts st.nodeMap st.argMap st.rgnMap

-- 3. Soundness Barriers, Absorbed Dup Collection & Shared Unpack Emitters

public export isFieldConsumeOp : UOpNode -> Bool
isFieldConsumeOp nd = case nd.op of
  OpDrop => True; OpReset => True; OpReuse => True; OpCon => True
  OpCall => True; OpTailCall => True; OpExtCall => True
  OpIsUnique => True; OpExchange => True; OpArrayUpdate => True
  OpHole => case nd.instr of InstHole HoleFill => True; _ => False
  _ => retainsInSlot nd.instr

public export isCellBarrier : UOpId -> UOpNode -> Bool
isCellBarrier xId nd = (elem xId nd.src && (nd.op == OpDup || isFieldConsumeOp nd))

public export fieldIdxOfCellST : EditST s -> UOpId -> KnownTag -> UOpId -> ST s (Maybe (Nat, Ty))
fieldIdxOfCellST st xId kt uid = map (\mnd => mnd >>= (\nd => case (nd.instr, nd.src) of
  (InstField sid cid fi, [c]) => if c == xId && sid == kt.sumId && cid == kt.ctorId then Just (fi, nd.ty) else Nothing
  _ => Nothing)) (nodeAtST st uid)

-- Visit consumers backwards so an intervening use blocks absorption.
public export
collectAbsorbedDupsST : LayoutTable -> EditST s -> UOpId -> KnownTag ->
                        List UOpId -> ST s (List FieldTransfer)
collectAbsorbedDupsST layouts st xId kt preStmts = do
  blocked <- newSTBitSet (length (ctorFields kt.ctor))
  walk blocked (reverse preStmts) []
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
          whenST (isFieldConsumeOp nd) $ forEachST nd.src $ \v => do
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
                        STNatMap s UOpId -> RegionId -> EditST s -> ST s (UOpId, List UOpId, Nat, Nat)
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
  pure (tok, ls ++ (tok :: ds), length ds, length absorbed)

public export
emitColdUnsharePrefixST : UOpId -> List FieldTransfer -> RegionId -> EditST s -> ST s (List UOpId)
emitColdUnsharePrefixST xId absorbed coldR st = do
  copies <- mapListST (\x => freshStmtNodeST st TUnit coldR [x.projectionId] InstDup) absorbed
  unshare <- freshStmtNodeST st TUnit coldR [xId] (InstDrop DropUnshare)
  pure (copies ++ [unshare])

-- Traverse exactly the forward slice of floating users owned here.
-- Every ID enters the worklist once, even across a diamond of uses.
public export
visitSlice : EditST s -> RegionId -> List UOpId -> (UOpNode -> ST s ()) -> ST s (STBitSet s)
visitSlice st curR roots visit = do
  cap <- readSTRef st.nextNode
  wl <- newVisitWorklist cap
  pushAllWorklist wl roots
  drainVisitOnce wl (\u => do
    mn <- lookupNatMap st.nodeMap u
    whenJustST mn visit
    deps <- lookupNatMapOr st.users u []
    forEachST deps (\v => do
      mv <- lookupNatMap st.nodeMap v
      whenJustST mv (\n => whenST (n.home == curR && floatingRecipe n)
        (do _ <- pushWorklist wl v; pure ()))))
  pure (visitedSet wl)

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
    unchanged : STBitSet s -> List UOpId -> ST s Bool
    unchanged _ [] = pure True
    unchanged moved (u :: us) = do
      False <- testBitST moved u | True => pure False
      unchanged moved us

    below : List RegionId -> Nat -> RegionId -> ST s Bool
    below _ Z _ = pure False
    below kids (S n) atR = do
      Just r <- lookupNatMap st.rgnMap atR | Nothing => pure False
      let Just p = r.parent | Nothing => pure False
      if p == rn.rgnId then pure (elem atR kids) else below kids n p

    checkUses : STBitSet s -> List RegionId -> Nat -> List UOpId -> ST s Bool
    checkUses _ _ _ [] = pure True
    checkUses moved kids cap (u :: us) = do
      inside <- testBitST moved u
      if inside then checkUses moved kids cap us else do
        Just user <- nodeAtST st u | Nothing => checkUses moved kids cap us
        let False = user.home == rn.rgnId | True => pure False
        True <- below kids cap user.home | False => pure False
        checkUses moved kids cap us

    closed : STBitSet s -> List RegionId -> Nat -> List UOpNode -> ST s Bool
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
    mcr <- lookupNatMap st.rgnMap rid
    whenJustST mcr (\cr => putRgnST st ({ parent := Just joinR } cr)))
  whenJustST param (\(old, new) => do
    uses <- lookupNatMapOr st.users old []
    forEachST uses (\u => do
      mu <- lookupNatMap st.nodeMap u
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

-- 4. Pass 1: IR-Level Drop Specialization (`specializeDrops`)

record DropSpecPlan where
  constructor MkDropSpecPlan
  dropNodeId, cellId : UOpId; knownTag : KnownTag; preStmts : List UOpId; tail : TailPlan
  absorbed : List FieldTransfer

findDropSpecInRegionST : LayoutTable -> EditST s -> Nat -> RegionNode -> ST s (Maybe DropSpecPlan)
findDropSpecInRegionST layouts st rCap rn = go [] rn.stmts
  where
    go : List UOpId -> List UOpId -> ST s (Maybe DropSpecPlan)
    go _ [] = pure Nothing
    go preRev (sid :: rest) = do
      mnd <- lookupNatMap st.nodeMap sid
      maybe (go (sid :: preRev) rest) (\nd => case (nd.instr, nd.src) of
        (InstDrop DropFull, [xId]) => do
          mkt <- editKnownTagST layouts st rCap rn.rgnId xId
          maybe (go (sid :: preRev) rest) (\kt => do
            let pre = reverse preRev
            absGrps <- collectAbsorbedDupsST layouts st xId kt pre
            let hasManaged = any (\sl => isTrackedLayoutTy sl.ty layouts) (ctorFields kt.ctor)
                hasSelf = any (\sl => sl.ty == TSum kt.sumId) (ctorFields kt.ctor)
            ifST (hasManaged && (not (isNil absGrps) || (not hasSelf && sumKind kt.sumInfo /= Single)))
              (do
                Just tail <- planTailST st rn pre rest Nothing | Nothing => go (sid :: preRev) rest
                pure (Just (MkDropSpecPlan sid xId kt pre tail absGrps))) (go (sid :: preRev) rest)) mkt
        _ => go (sid :: preRev) rest) mnd

applyDropSpecPlanST : LayoutTable -> RegionNode -> DropSpecPlan -> EditST s -> ST s DropSpecStats
applyDropSpecPlanST layouts rn plan st = do
  let curR = rn.rgnId
  nCap <- readSTRef st.nextNode; absBits <- newSTBitSet nCap; forEachST (map dupId plan.absorbed) (setBitST absBits)
  preKeep <- filterNotBitST absBits plan.preStmts
  existingF <- anchoredFieldsOfCellST st plan.cellId plan.knownTag preKeep
  joinR <- freshRgnIdST st; uniqR <- freshRgnIdST st; sharedR <- freshRgnIdST st
  uniqNd <- freshStmtNodeST st TBool curR [plan.cellId] InstIsUnique
  (tokId, hotPfx, deadCnt, savedCnt) <- emitHotUnpackPrefixST layouts plan.cellId plan.knownTag plan.absorbed existingF uniqR st
  tokDrop <- freshStmtNodeST st TUnit uniqR [tokId] (InstDrop DropToken)
  jmpU <- freshTermNodeST st uniqR [] (InstJump joinR)
  putRgnST st (MkRegionNode uniqR (Just curR) RgnSwitchArm [] [] (hotPfx ++ [tokDrop]) jmpU)
  coldPfx <- emitColdUnsharePrefixST plan.cellId plan.absorbed sharedR st
  jmpS <- freshTermNodeST st sharedR [] (InstJump joinR)
  putRgnST st (MkRegionNode sharedR (Just curR) RgnSwitchArm [] [] coldPfx jmpS)
  swId <- freshTermNodeST st curR [uniqNd] (InstSwitch [(1, uniqR)] sharedR)
  moveTailToJoinST plan.tail joinR Nothing st
  putRgnST st (branchAt rn plan.tail preKeep joinR uniqNd swId)
  delNodesST st (plan.dropNodeId :: (map dupId plan.absorbed))
  pure (MkDropSpecStats 1 savedCnt deadCnt 1 1)

-- One observation per node. An open destination makes the initial
-- ownership check fail, so only complete rows can authorize edits.
public export
data Census = Counts Nat Nat Nat Nat

public export
census : Nat -> Nat -> Nat -> Nat -> List UOpNode -> Census
census a b d t [] = Counts a b d t
census a b d t (n :: ns) = case event n.ty n.instr of
  Pending => census a b (S d) t ns
  Release => census (S a) b d t ns
  Dispose => census a (S b) d t ns
  Shallow => census a b d (S t) ns
  Skip => census a b d t ns

public export
measureBody : FnGraph -> Census
measureBody f = census Z Z Z Z f.nodes

openCount : Census -> Nat
openCount (Counts _ _ d _) = d

transfers : Census -> Nat
transfers (Counts _ _ _ t) = t

0 Exact : Nat -> Nat -> List UOpNode -> List UOpNode -> Census -> Type
Exact d t ns shallow c =
  ( (d = 0, All (\n => Ordinary n) ns) -> openCount c = 0
  , openCount c = 0 -> (d = 0, All (\n => Ordinary n) ns)
  , openCount c = 0 -> transfers c = 0 -> (t = 0, shallow = []) )

0 advance : {0 n : UOpNode} -> Ordinary n ->
            Exact d t ns ts c -> Exact d t (n :: ns) ts c
advance ok (forward,back,clear) =
  ( \(z,_ :: rest) => forward (z,rest)
  , \z => let (p,ps) = back z in (p,ok :: ps)
  , \z,q => clear z q )

0 exact : (a,b,d,t : Nat) -> (ns : List UOpNode) -> Exact d t ns (filter Destination.takesFields ns) (census a b d t ns)
exact a b d t [] = (fst, \z => (z,[]), \_,q => (q,Refl))
exact a b d t (n :: ns) with (event n.ty n.instr) proof tag
  _ | Pending =
    let (_,back,_) = exact a b (S d) t ns
        voidAt = \z => absurd (fst (back z))
    in (\(_,ok :: _) => absurd (trans (sym (cong opens tag)) ok), \z => void (voidAt z), \z,_ => void (voidAt z))
  _ | Release = advance (cong opens tag) (exact (S a) b d t ns)
  _ | Dispose = advance (cong opens tag) (exact a (S b) d t ns)
  _ | Shallow =
    let (forward,back,clear) = exact a b d (S t) ns
    in ( \(z,_ :: rest) => forward (z,rest)
       , \z => let (p,ps) = back z in (p,cong opens tag :: ps)
       , \z,q => absurd (fst (clear z q)) )
  _ | Skip = advance (cong opens tag) (exact a b d t ns)

0 observed : (f : FnGraph) -> (c : Census) -> measureBody f = c -> Exact 0 0 f.nodes (filter Destination.takesFields f.nodes) c
observed f _ Refl = exact 0 0 0 0 f.nodes

export
measuredNodes : (f : FnGraph) -> (c : Census) -> (0 same : measureBody f = c) ->
                ErasedDec (All (\n => Ordinary n) f.nodes)
measuredNodes f c@(Counts _ _ Z _) same =
  EYes (snd (fst (snd (observed f c same)) Refl))
measuredNodes f c@(Counts _ _ (S _) _) same =
  ENo (\ok => absurd (fst (observed f c same) (Refl,ok)))

export
0 noTransfers : (f : FnGraph) -> measureBody f = Counts a b 0 0 -> filter Destination.takesFields f.nodes = []
noTransfers f same = snd (snd (snd (observed f _ same)) Refl Refl)

specializeST : LayoutTable -> EditST s -> Nat -> ST s DropSpecStats
specializeST layouts st drops =
  ifST (drops == 0) (pure zeroDropSpecStats) (do
    accRef <- newSTRef zeroDropSpecStats
    cursor <- newSTRef Z
    whileFuelST (S drops) (do
      rCap <- readSTRef st.nextRgn
      first <- readSTRef cursor
      mFound <- findSplitST st first rCap (findDropSpecInRegionST layouts st rCap)
      case mFound of
        Nothing => pure False
        Just (rn, pl) => do
          ds <- applyDropSpecPlanST layouts rn pl st
          writeSTRef cursor rn.rgnId
          modifySTRef accRef (\a => addDropSpecStats a ds)
          pure True)
    readSTRef accRef)

-- The two edits own one arena. A nonempty expansion creates new cells
-- and removes old ones. Count the live drops at that boundary without
-- materializing, sorting and re-indexing the graph between the edits.
export
withDrops : LayoutTable -> (fg : FnGraph) -> (counts : Census) ->
            (0 current : measureBody fg = counts) ->
            ({0 s : Type} -> Nat -> EditST s -> ST s (Maybe a)) ->
            Maybe (List UOpNode, List RegionNode)
withDrops layouts fg (Counts resets drops _ _) _ expand =
  if (drops == 0 && resets == 0) || isNil fg.regions then Nothing
  else runST (\s => do
    st <- initEditST {s} fg
    edits <- expand resets st
    n <- case edits of
      Nothing => pure drops
      Just _ => foldNatMap (\i, _, nd => case nd.instr of InstDrop DropFull => S i; _ => i) 0 st.nodeMap
    stats <- specializeST layouts st n
    ifST (isNothing edits && stats.dropsSpecialized == 0)
      (pure Nothing) (map Just (materializeBodyST st)))

public export specializeDropsFnWithStats : LayoutTable -> FnGraph -> (FnGraph, DropSpecStats)
specializeDropsFnWithStats layouts fg =
  let drops = foldl (\n, nd => case nd.instr of InstDrop DropFull => S n; _ => n) 0 fg.nodes in
  if drops == 0 || isNil fg.regions then (fg, zeroDropSpecStats)
  else runST (\s => do
    st <- initEditST {s} fg
    stats <- specializeST layouts st drops
    g <- ifST (stats.dropsSpecialized == 0) (pure fg) (materializeFnST fg st)
    pure (g, stats))

public export specializeDropsWithStats : LayoutTable -> UIRModule -> (UIRModule, DropSpecStats)
specializeDropsWithStats layouts mod =
  let (fns', st) = foldl (\(fs, acc), fg => let (fg', ds) = specializeDropsFnWithStats layouts fg in (the (List FnGraph) (fg' :: fs), addDropSpecStats acc ds)) ([], zeroDropSpecStats) mod.fns
  in ({ fns := reverse fns' } mod, st)

public export specializeDrops : LayoutTable -> UIRModule -> UIRModule
specializeDrops layouts mod = Builtin.fst (specializeDropsWithStats layouts mod)
