-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| IR-level Perceus Drop Specialization (`specializeDrops`) over the closed
||| 45-op Scoped-Region UOp IR (zero new opcodes) backed by flat O(1) `Linear.ST`
||| arenas (`EditST`), shared known-tag inference, barrier-safe absorbed-dup
||| analysis, and region-splitting helpers.
module UOp.Pass.DropSpec

import Data.Bits
import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Types
import UOp.Wire
import UOp.Pass.Layout
import UOp.Pass.Borrow
import UOp.Pass.STTables

%hide Prelude.(>>)
%default total

-- 1. Node Flags (0 new opcodes) & Parsed Boundary Representations

||| `OpReset` on a proven-unique known-tag cell (children handled inline; 0 child drops).
public export nfShallowReset : Bits16; nfShallowReset = 512
||| `OpReuse` on a proven non-null token (skips `tok != null` branch; keeps launder.invariant.group).
public export nfReuseKnownNonNull : Bits16; nfReuseKnownNonNull = 1024
||| `OpReuse` with `reuseCtor == resetCtor` (skips tag write & masked unchanged field stores).
public export nfReuseSameCtor : Bits16; nfReuseSameCtor = 2048

public export hasFlagBit : Bits16 -> Bits16 -> Bool
hasFlagBit fl bit = (fl .&. bit) /= 0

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

||| Absorbed `OpDup [OpField x]` entries grouped by logical field index.
public export
record FieldDupGroup where
  constructor MkFieldDupGroup
  fieldIdx : Nat; fieldTy : Ty; entries : List (UOpId, UOpId)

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

addUses : EditST s -> UOpNode -> ST s ()
addUses st n = forEachST n.src (\v => consNatMap st.users v n.nodeId)

removeUses : EditST s -> UOpNode -> ST s ()
removeUses st n = forEachST n.src (\v =>
  modifyNatMap st.users v (map (unlink n.nodeId)))

-- Both field discovery and cross-arm cloning read exactly the relevant
-- home rows. Moving a node changes the row even with unchanged operands.
storeNode : EditST s -> Maybe RegionId -> UOpNode -> ST s ()
storeNode st old n = do
  unlessST (old == Just n.home) (do
    whenJustST old (\r => modifyNatMap st.homes r (map (unlink n.nodeId)))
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
    whenJustST parent (\p => modifyNatMap st.children p (map (unlink rn.rgnId)))
    whenJustST rn.parent (\p => consNatMap st.children p rn.rgnId))
  insertNatMap st.rgnMap rn.rgnId rn

public export initEditST : FnGraph -> ST s (EditST s)
initEditST fg = do
  let nCap = foldl (\m, n => max m (S n.nodeId)) 0 fg.nodes
      rCap = foldl (\m, r => max m (S r.rgnId)) (S fg.root) fg.regions
  nxtN <- newSTRef nCap; nxtR <- newSTRef rCap; nMap <- newSTNatMap nCap; rMap <- newSTNatMap rCap
  uses <- newSTNatMap nCap
  homes <- newSTNatMap rCap
  children <- newSTNatMap rCap
  let st = MkEditST nxtN nxtR nMap rMap uses homes children
  forEachST fg.nodes (insertNode st)
  forEachST fg.regions (putRgnST st)
  pure st

public export freshNodeIdST : EditST s -> ST s UOpId
freshNodeIdST st = do nid <- readSTRef st.nextNode; writeSTRef st.nextNode (S nid); pure nid

public export freshParamNodeST : EditST s -> Ty -> RegionId -> Nat -> OwnershipMode -> ST s UOpId
freshParamNodeST st ty home slot mode = do
  nid <- freshNodeIdST st
  insertNode st (mkParamNode nid ty home slot mode).node
  pure nid

public export freshPureNodeST : EditST s -> Bits16 -> Ty -> RegionId -> List UOpId -> (ins : Instruction) ->
                                {auto 0 ok : opRole (instructionOp ins) = RolePure} -> ST s UOpId
freshPureNodeST st fl ty home srcs ins {ok} = do
  nid <- freshNodeIdST st
  insertNode st (mkPureNode nid fl ty home srcs ins {ok}).node
  pure nid

public export freshStmtNodeST : EditST s -> Bits16 -> Ty -> RegionId -> List UOpId -> (ins : Instruction) ->
                                {auto 0 ok : opRole (instructionOp ins) = RoleStmt} -> ST s UOpId
freshStmtNodeST st fl ty home srcs ins {ok} = do
  nid <- freshNodeIdST st
  insertNode st (mkStmtNode nid fl ty home srcs ins {ok}).node
  pure nid

public export freshTermNodeST : EditST s -> Bits16 -> Ty -> RegionId -> List UOpId -> (ins : Instruction) ->
                                {auto 0 ok : opRole (instructionOp ins) = RoleTerm} ->
                                {auto 0 trOk : InstTrustedUnreachable ins} -> ST s UOpId
freshTermNodeST st fl ty home srcs ins {ok} {trOk} = do
  nid <- freshNodeIdST st
  insertNode st (mkTermNode nid fl ty home srcs ins {ok} {trOk}).node
  pure nid

public export freshRgnIdST : EditST s -> ST s RegionId
freshRgnIdST st = do rid <- readSTRef st.nextRgn; writeSTRef st.nextRgn (S rid); pure rid
public export delNodesST : EditST s -> List UOpId -> ST s ()
delNodesST st ids = forEachST ids (deleteNatMap st.nodeMap)
public export delRgnsST : EditST s -> List RegionId -> ST s (); delRgnsST st ids = forEachST ids (deleteNatMap st.rgnMap)

public export materializeFnST : FnGraph -> EditST s -> ST s FnGraph
materializeFnST fg st = do ns <- valuesNatMap st.nodeMap; rs <- valuesNatMap st.rgnMap; pure ({ nodes := ns, regions := rs } fg)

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
inferKnownTagST : LayoutTable -> STNatMap s UOpNode -> STNatMap s RegionNode ->
                  Nat -> RegionId -> UOpId -> ST s (Maybe KnownTag)
inferKnownTagST layouts nMap rMap maxSteps rgnId xId = do
  Just xNd <- lookupNatMap nMap xId | Nothing => pure Nothing
  let False = isImmortalVal xNd | True => pure Nothing
  let TSum sid = xNd.ty | _ => pure Nothing
  let Just si = findSum sid layouts | Nothing => pure Nothing
  cid <- findKnownCtorIdST si (lookupNatMap nMap) (lookupNatMap rMap) maxSteps rgnId xNd
  pure (cid >>= mkKnownTag layouts sid)

export
editKnownTagST : LayoutTable -> EditST s -> Nat -> RegionId -> UOpId -> ST s (Maybe KnownTag)
editKnownTagST layouts st = inferKnownTagST layouts st.nodeMap st.rgnMap

-- 3. Soundness Barriers, Absorbed Dup Collection & Shared Unpack Emitters

public export isFieldConsumeOp : UOpNode -> Bool
isFieldConsumeOp nd = case nd.op of
  OpWait => True; OpDrop => True; OpReset => True; OpReuse => True; OpCon => True
  OpCall => True; OpTailCall => True; OpExtCall => True; OpApply => True
  OpIsUnique => True; OpLambda => True; OpMemoDelay => True; OpStore => True
  OpExchange => True; OpArrayUpdate => True; OpAsyncCopy => True
  OpMemoForce => case nd.instr of InstMemoForce MemoConsume _ => True; _ => False
  OpHole => case nd.arg of ArgHole HoleFill => True; _ => False
  _ => False

public export isCellBarrier : UOpId -> UOpNode -> Bool
isCellBarrier xId nd = nd.op == OpWait || (elem xId nd.src && (nd.op == OpDup || isFieldConsumeOp nd))

public export fieldIdxOfCellST : EditST s -> UOpId -> KnownTag -> UOpId -> ST s (Maybe (Nat, Ty))
fieldIdxOfCellST st xId kt uid = map (\mnd => mnd >>= (\nd => case (nd.op, nd.arg, nd.src) of
  (OpField, ArgField sid cid fi, [c]) => if c == xId && sid == kt.sumId && cid == kt.ctorId then Just (fi, nd.ty) else Nothing
  _ => Nothing)) (nodeAtST st uid)

||| Walk `preStmts` backwards from `DropFull`/`Reset` of `xId`, absorbing every
||| `OpDup [OpField xId]` with zero intervening cell or logical-slot barriers.
public export
collectAbsorbedDupsST : LayoutTable -> EditST s -> UOpId -> KnownTag ->
                        List UOpId -> ST s (List FieldDupGroup, List UOpId)
collectAbsorbedDupsST layouts st xId kt preStmts = do
  let fCap = S (foldl (\m, sl => max m sl.logicalIdx) 0 (ctorFields kt.ctor))
  blocked <- newSTBitSet fCap; stopped <- newSTRef False
  accRef <- newSTRef (the (List FieldDupGroup) []); idsRef <- newSTRef (the (List UOpId) [])
  forEachST (reverse preStmts) (\sid => do
    stp <- readSTRef stopped
    unlessST stp (do
      mnd <- nodeAtST st sid
      whenJustST mnd (\nd =>
        ifST (isCellBarrier xId nd) (writeSTRef stopped True) (case (nd.op, nd.src) of
          (OpDup, [fId]) => do
            mf <- fieldIdxOfCellST st xId kt fId
            whenJustST mf (\(fi, fty) => do
              blk <- testBitST blocked fi
              whenST (not blk && isTrackedLayoutTy fty layouts) (do modifySTRef accRef (addEntry fi fty fId sid); modifySTRef idsRef (sid ::)))
          _ => whenST (isFieldConsumeOp nd) (forEachST nd.src (\u => do
            mf <- fieldIdxOfCellST st xId kt u; whenJustST mf (\(fi, _) => setBitST blocked fi)))))))
  acc <- readSTRef accRef; ids <- readSTRef idsRef; pure (acc, ids)
  where
    addEntry : Nat -> Ty -> UOpId -> UOpId -> List FieldDupGroup -> List FieldDupGroup
    addEntry fi ft fid did [] = [MkFieldDupGroup fi ft [(fid, did)]]
    addEntry fi ft fid did (g :: gs) =
      if g.fieldIdx == fi then ({ entries := (fid, did) :: g.entries } g) :: gs else g :: addEntry fi ft fid did gs

public export lookupDupGroup : Nat -> List FieldDupGroup -> Maybe FieldDupGroup
lookupDupGroup _ [] = Nothing
lookupDupGroup fi (g :: gs) = if g.fieldIdx == fi then Just g else lookupDupGroup fi gs

public export anchoredFieldsOfCellST : EditST s -> UOpId -> KnownTag -> List UOpId -> ST s (STNatMap s UOpId)
anchoredFieldsOfCellST st xId kt preAnc = do
  ex <- newSTNatMap (S (foldl (\m, sl => max m sl.logicalIdx) 0 (ctorFields kt.ctor)))
  forEachST preAnc (\s => do mf <- fieldIdxOfCellST st xId kt s; whenJustST mf (\(fi, _) => insertNatMap ex fi s))
  pure ex

||| Anchor every `OpField [xId]` in `curR` before `OpIsUnique` so no floating
||| field read can evaluate after `OpReset [xId]` or `OpDrop [xId]`.
public export anchorCellFieldsST : EditST s -> RegionId -> UOpId -> KnownTag -> List UOpId -> ST s (List UOpId)
anchorCellFieldsST st curR xId kt preStmts = do
  nCap <- readSTRef st.nextNode
  sc <- newSTBitSet nCap
  Just rn <- lookupNatMap st.rgnMap curR | Nothing => pure preStmts
  forEachST rn.stmts (setBitST sc)
  deps <- lookupNatMapOr st.homes curR []
  extra <- newSTRef (the (List UOpId) [])
  forEachST deps (\u => do
    inSc <- testBitST sc u
    unlessST inSc (do
      Just (MkUOpNode _ _ _ _ [cell] (InstField sid cid _)) <- lookupNatMap st.nodeMap u | _ => pure ()
      whenST (cell == xId && sid == kt.sumId && cid == kt.ctorId) (modifySTRef extra (u ::))))
  exL <- readSTRef extra
  pure (preStmts ++ sort exL)

||| 64-bit `ArgReuse` unchanged-field bitmask when `rSid == xSid && rCid == xCid`.
public export computeUnchangedMaskST : EditST s -> UOpId -> KnownTag -> Nat -> Nat -> List UOpId -> ST s Bits64
computeUnchangedMaskST st xId kt rSid rCid fs =
  ifST (rSid /= kt.sumId || rCid /= kt.ctorId) (pure 0) (do
    idxRef <- newSTRef (the Nat 0); accRef <- newSTRef (the Bits64 0)
    forEachST fs (\u => do
      idx <- readSTRef idxRef
      whenST (idx < 64) (do
        mf <- fieldIdxOfCellST st xId kt u
        whenJustST mf (\(fi, _) => whenST (fi == idx) (modifySTRef accRef (\a => prim__or_Bits64 a (prim__shl_Bits64 1 (cast (cast {to = Integer} idx))))))
        writeSTRef idxRef (S idx)))
    readSTRef accRef)

||| Unique fast-path unpack prefix in `hotR`: anchor unprojected dead managed
||| `OpField` reads before `OpReset`, emit `nfShallowReset`, then drop dead / emit extra dups.
public export emitHotUnpackPrefixST : LayoutTable -> UOpId -> KnownTag -> List FieldDupGroup ->
                        STNatMap s UOpId -> RegionId -> EditST s -> ST s (UOpId, List UOpId, Nat, Nat)
emitHotUnpackPrefixST layouts xId kt absorbed existing hotR st = do
  loads <- newSTVec 8; post <- newSTVec 8; deadC <- newSTRef (the Nat 0); savedC <- newSTRef (the Nat 0)
  forEachST (ctorFields kt.ctor) (\sl => whenST (isTrackedLayoutTy sl.ty layouts) (case lookupDupGroup sl.logicalIdx absorbed of
    Nothing => do
      mex <- lookupNatMap existing sl.logicalIdx
      fId <- maybe (do nf <- freshPureNodeST st 0 sl.ty hotR [xId] (InstField kt.sumId kt.ctorId sl.logicalIdx); _ <- pushSTVec loads nf; pure nf) pure mex
      drId <- freshStmtNodeST st 0 TUnit hotR [fId] (InstDrop DropFull)
      _ <- pushSTVec post drId; modifySTRef deadC S
    Just grp => case grp.entries of
      [] => pure ()
      (_ :: extra) => do
        forEachST extra (\(fid, _) => do dId <- freshStmtNodeST st 0 TUnit hotR [fid] InstDup; _ <- pushSTVec post dId; pure ())
        modifySTRef savedC S))
  tokId <- freshStmtNodeST st nfShallowReset TReuseTok hotR [xId] InstReset
  ls <- toListSTVec loads; ps <- toListSTVec post; dc <- readSTRef deadC; sc <- readSTRef savedC
  pure (tokId, ls ++ (tokId :: ps), dc, sc)

||| Shared slow-path prefix in `coldR`: re-emit absorbed `OpDup`s + `OpDrop DropUnshare [xId]`.
public export emitColdUnsharePrefixST : UOpId -> List FieldDupGroup -> RegionId -> EditST s -> ST s (List UOpId)
emitColdUnsharePrefixST xId absorbed coldR st = do
  out <- newSTVec 8
  forEachST absorbed (\g => forEachST g.entries (\(fid, _) => do d <- freshStmtNodeST st 0 TUnit coldR [fid] InstDup; _ <- pushSTVec out d; pure ()))
  unshId <- freshStmtNodeST st 0 TUnit coldR [xId] (InstDrop DropUnshare)
  _ <- pushSTVec out unshId; toListSTVec out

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
      whenJustST mv (\n => whenST (n.home == curR && floating n)
        (do _ <- pushWorklist wl v; pure ()))))
  pure (visitedSet wl)
  where
    floating : UOpNode -> Bool
    floating n = case n.instr of
      InstExtCall sid nm => maybe False (extCanHashCons . builtinExtSym) (resolveBuiltinSym sid nm)
      _ => opRole n.op == RolePure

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
  let kids = concatMap childRegionsOfNode nodes
  cap <- regionBoundST st
  True <- closed moved kids cap nodes | False => pure Nothing
  pure (Just (SealedTail rn.rgnId post rn.term nodes kids))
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
moveTailToJoinST : TailPlan -> RegionId -> Maybe (UOpId, UOpId) -> EditST s -> ST s ()
moveTailToJoinST plan joinR param st = do
  forEachST plan.moved (\n@(MkUOpNode _ _ _ _ _ _) =>
    relocateST st n ({ home := joinR } n) Refl Refl)
  forEachST plan.children (\rid => do
    mcr <- lookupNatMap st.rgnMap rid
    whenJustST mcr (\cr => putRgnST st ({ parent := Just joinR } cr)))
  whenJustST param (\(old, new) => do
    uses <- lookupNatMapOr st.users old []
    forEachST uses (\u => do
      mu <- lookupNatMap st.nodeMap u
      whenJustST mu (\nd => putNodeST st ({ src $= map (\v => if v == old then new else v) } nd))))
  putRgnST st (mkChildRegion joinR plan.owner RgnJoin (maybe [] (\(_, v) => [v]) param) plan.rest plan.final)

-- 4. Pass 1: IR-Level Drop Specialization (`specializeDrops`)

record DropSpecPlan where
  constructor MkDropSpecPlan
  dropNodeId, cellId : UOpId; knownTag : KnownTag; preStmts : List UOpId; tail : TailPlan
  absorbed : List FieldDupGroup; absorbedIds : List UOpId

findDropSpecInRegionST : LayoutTable -> EditST s -> Nat -> RegionNode -> ST s (Maybe DropSpecPlan)
findDropSpecInRegionST layouts st rCap rn = go [] rn.stmts
  where
    go : List UOpId -> List UOpId -> ST s (Maybe DropSpecPlan)
    go _ [] = pure Nothing
    go preRev (sid :: rest) = do
      mnd <- lookupNatMap st.nodeMap sid
      maybe (go (sid :: preRev) rest) (\nd => case (nd.op, nd.arg, nd.src) of
        (OpDrop, ArgDrop DropFull, [xId]) => do
          mkt <- editKnownTagST layouts st rCap rn.rgnId xId
          maybe (go (sid :: preRev) rest) (\kt => do
            let pre = reverse preRev
            (absGrps, absIds) <- collectAbsorbedDupsST layouts st xId kt pre
            let hasManaged = any (\sl => isTrackedLayoutTy sl.ty layouts) (ctorFields kt.ctor)
                hasSelf = any (\sl => sl.ty == TSum kt.sumId) (ctorFields kt.ctor)
            ifST (hasManaged && (not (isNil absGrps) || (not hasSelf && sumKind kt.sumInfo /= Single)))
              (do
                Just tail <- planTailST st rn pre rest Nothing | Nothing => go (sid :: preRev) rest
                pure (Just (MkDropSpecPlan sid xId kt pre tail absGrps absIds))) (go (sid :: preRev) rest)) mkt
        _ => go (sid :: preRev) rest) mnd

applyDropSpecPlanST : LayoutTable -> RegionNode -> DropSpecPlan -> EditST s -> ST s DropSpecStats
applyDropSpecPlanST layouts rn plan st = do
  let curR = rn.rgnId
  nCap <- readSTRef st.nextNode; absBits <- newSTBitSet nCap; forEachST plan.absorbedIds (setBitST absBits)
  preKeep <- filterNotBitST absBits plan.preStmts
  preAnc <- anchorCellFieldsST st curR plan.cellId plan.knownTag preKeep
  existingF <- anchoredFieldsOfCellST st plan.cellId plan.knownTag preAnc
  joinR <- freshRgnIdST st; uniqR <- freshRgnIdST st; sharedR <- freshRgnIdST st
  joinNd <- freshStmtNodeST st 0 TUnit curR [] (InstJoin joinR)
  uniqNd <- freshStmtNodeST st 0 TBool curR [plan.cellId] InstIsUnique
  (tokId, hotPfx, deadCnt, savedCnt) <- emitHotUnpackPrefixST layouts plan.cellId plan.knownTag plan.absorbed existingF uniqR st
  tokDrop <- freshStmtNodeST st 0 TUnit uniqR [tokId] (InstDrop DropToken)
  jmpU <- freshTermNodeST st 0 TUnit uniqR [] (InstJump joinR)
  putRgnST st (mkChildRegion uniqR curR RgnSwitchArm [] (hotPfx ++ [tokDrop]) jmpU)
  coldPfx <- emitColdUnsharePrefixST plan.cellId plan.absorbed sharedR st
  jmpS <- freshTermNodeST st 0 TUnit sharedR [] (InstJump joinR)
  putRgnST st (mkChildRegion sharedR curR RgnSwitchArm [] coldPfx jmpS)
  swId <- freshTermNodeST st 0 TUnit curR [uniqNd] (InstSwitch [(1, uniqR)] sharedR)
  moveTailToJoinST plan.tail joinR Nothing st
  putRgnST st ({ stmts := preAnc ++ [joinNd, uniqNd], term := swId } rn)
  delNodesST st (plan.dropNodeId :: plan.absorbedIds)
  pure (MkDropSpecStats 1 savedCnt deadCnt 1 1)

-- Natural counts make the result independent of the source file format
-- and of any increase in graph size during specialization.
public export
data Census = Counts Nat Nat

public export
census : Nat -> Nat -> List UOpNode -> Census
census a b [] = Counts a b
census a b (n :: ns) = case n.instr of
  InstReset => if hasFlagBit n.flags nfShallowReset
                 then census a b ns else census (S a) b ns
  InstDrop DropFull => census a (S b) ns
  _ => census a b ns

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
            (0 current : census 0 0 fg.nodes = counts) ->
            ({0 s : Type} -> Nat -> EditST s -> ST s (Maybe a)) ->
            (FnGraph, Maybe a, DropSpecStats)
withDrops layouts fg (Counts resets drops) _ expand =
  if (drops == 0 && resets == 0) || isNil fg.regions then (fg, Nothing, zeroDropSpecStats)
  else runST (\s => do
    st <- initEditST {s} fg
    edits <- expand resets st
    n <- case edits of
      Nothing => pure drops
      Just _ => foldNatMap (\i, _, nd => case nd.instr of InstDrop DropFull => S i; _ => i) 0 st.nodeMap
    stats <- specializeST layouts st n
    g <- ifST (isNothing edits && stats.dropsSpecialized == 0) (pure fg) (materializeFnST fg st)
    pure (g, edits, stats))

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
  let (fns', st) = foldl (\(fs, acc), fg => let (fg', ds) = specializeDropsFnWithStats layouts fg in (fg' :: fs, addDropSpecStats acc ds)) ([], zeroDropSpecStats) mod.fns
  in ({ fns := reverse fns' } mod, st)

public export specializeDrops : LayoutTable -> UIRModule -> UIRModule
specializeDrops layouts mod = Builtin.fst (specializeDropsWithStats layouts mod)
