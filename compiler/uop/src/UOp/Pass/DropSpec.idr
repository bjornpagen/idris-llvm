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

public export
record EditST (0 s : Type) where
  constructor MkEditST
  nextNode : STRef s UOpId; nextRgn : STRef s RegionId
  nodeMap  : STNatMap s UOpNode; rgnMap : STNatMap s RegionNode

public export initEditST : FnGraph -> ST s (EditST s)
initEditST fg = do
  let nCap = foldl (\m, n => max m (S n.nodeId)) 0 fg.nodes
      rCap = foldl (\m, r => max m (S r.rgnId)) (S fg.root) fg.regions
  nxtN <- newSTRef nCap; nxtR <- newSTRef rCap; nMap <- newSTNatMap nCap; rMap <- newSTNatMap rCap
  forEachST fg.nodes (\n => insertNatMap nMap n.nodeId n); forEachST fg.regions (\r => insertNatMap rMap r.rgnId r)
  pure (MkEditST nxtN nxtR nMap rMap)

public export freshNodeST : EditST s -> Op -> Bits16 -> Ty -> RegionId -> List UOpId -> ArgPayload -> ST s UOpId
freshNodeST st op fl ty home srcs arg = do
  nid <- readSTRef st.nextNode; writeSTRef st.nextNode (S nid)
  insertNatMap st.nodeMap nid (MkUOpNode nid op fl ty home srcs arg); pure nid

public export freshRgnIdST : EditST s -> ST s RegionId
freshRgnIdST st = do rid <- readSTRef st.nextRgn; writeSTRef st.nextRgn (S rid); pure rid
public export putNodeST : EditST s -> UOpNode -> ST s (); putNodeST st nd = insertNatMap st.nodeMap nd.nodeId nd
public export putRgnST : EditST s -> RegionNode -> ST s (); putRgnST st rn = insertNatMap st.rgnMap rn.rgnId rn
public export delNodesST : EditST s -> List UOpId -> ST s (); delNodesST st ids = forEachST ids (deleteNatMap st.nodeMap)
public export delRgnsST : EditST s -> List RegionId -> ST s (); delRgnsST st ids = forEachST ids (deleteNatMap st.rgnMap)

public export materializeFnST : FnGraph -> EditST s -> ST s FnGraph
materializeFnST fg st = do ns <- valuesNatMap st.nodeMap; rs <- valuesNatMap st.rgnMap; pure ({ nodes := ns, regions := rs } fg)

public export remapIdsST : STNatMap s UOpId -> List UOpId -> ST s (List UOpId)
remapIdsST _ [] = pure []
remapIdsST nm (u :: us) = do u' <- lookupNatMapOr nm u u; map (u' ::) (remapIdsST nm us)

public export filterNotBitST : STBitSet s -> List UOpId -> ST s (List UOpId)
filterNotBitST _ [] = pure []
filterNotBitST bs (u :: us) = do b <- testBitST bs u; rest <- filterNotBitST bs us; pure (if b then rest else u :: rest)

public export lookupNodesST : STNatMap s UOpNode -> List UOpId -> ST s (List UOpNode)
lookupNodesST nMap ids = do
  out <- newSTVec (length ids)
  forEachST ids (\u => do mu <- lookupNatMap nMap u; whenJustST mu (\n => do _ <- pushSTVec out n; pure ()))
  toListSTVec out

public export filterBitVecST : STBitSet s -> (a -> Nat) -> List a -> ST s (List a)
filterBitVecST bs key xs = do
  out <- newSTVec 16; forEachST xs (\x => do b <- testBitST bs (key x); whenST b (do _ <- pushSTVec out x; pure ())); toListSTVec out

public export makeCloneBitsST : Nat -> List UOpId -> List UOpNode -> ST s (STBitSet s)
makeCloneBitsST nCap ids nds = do
  bs <- newSTBitSet nCap; forEachST ids (setBitST bs); forEachST nds (\n => setBitST bs n.nodeId); pure bs

public export childRegionsOfNode : UOpNode -> List RegionId
childRegionsOfNode nd = case nd.arg of
  ArgRegion r => [r]; ArgSwitch arms d => d :: map Builtin.snd arms; ArgWait r c => [r, c]
  ArgLambda _ r => [r]; ArgMemoDelay _ r => [r]; ArgArrayBuild _ r => [r]
  ArgRange _ r => [r]; ArgReduce _ r => [r]; ArgArrayUpdate r => [r]; _ => []

public export remapArgRgnsST : STNatMap s RegionId -> ArgPayload -> ST s ArgPayload
remapArgRgnsST rm arg = case arg of
  ArgRegion r => map ArgRegion (lu r); ArgJump r => map ArgJump (lu r)
  ArgSwitch arms d => do arms' <- mapArms arms; d' <- lu d; pure (ArgSwitch arms' d')
  ArgWait r c => do r' <- lu r; c' <- lu c; pure (ArgWait r' c')
  ArgLambda c r => map (ArgLambda c) (lu r); ArgMemoDelay b r => map (ArgMemoDelay b) (lu r)
  ArgArrayBuild k r => map (ArgArrayBuild k) (lu r); ArgRange ax r => map (ArgRange ax) (lu r)
  ArgReduce ac r => map (ArgReduce ac) (lu r); ArgArrayUpdate r => map ArgArrayUpdate (lu r); other => pure other
  where
    lu : RegionId -> ST s RegionId; lu r = lookupNatMapOr rm r r
    mapArms : List (Integer, RegionId) -> ST s (List (Integer, RegionId))
    mapArms [] = pure []
    mapArms ((k, r) :: rs) = do r' <- lu r; map ((k, r') ::) (mapArms rs)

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
  mxNd <- lookupNatMap nMap xId
  maybe (pure Nothing) (\xNd => ifST (isImmortalVal xNd) (pure Nothing) (case xNd.ty of
    TSum sid => case (xNd.op, xNd.arg) of
      (OpCon, ArgCon _ cid _)     => pure (mkKnownTag layouts sid cid)
      (OpReuse, ArgReuse _ cid _) => pure (mkKnownTag layouts sid cid)
      _ => maybe (pure Nothing) (\si => ifST (sumKind si == Single) (pure (mkKnownTag layouts sid 0)) (do
        curRef <- newSTRef (Just rgnId); resRef <- newSTRef (the (Maybe KnownTag) Nothing)
        whileFuelST maxSteps (do
          mc <- readSTRef curRef
          maybe (pure False) (\cur => do
            mrn <- lookupNatMap rMap cur
            maybe (do writeSTRef curRef Nothing; pure False) (\pr => do
              mcid <- armCid si pr cur
              maybe (do writeSTRef curRef (Just pr); pure True)
                    (\cid => do writeSTRef resRef (mkKnownTag layouts sid cid); writeSTRef curRef Nothing; pure False) mcid)
              (mrn >>= (.parent))) mc)
        readSTRef resRef)) (findSum sid layouts)
    _ => pure Nothing)) mxNd
  where
    matchArm : RegionId -> List (Integer, RegionId) -> Maybe Nat
    matchArm _ [] = Nothing
    matchArm r ((k, tgt) :: rest) = if tgt == r && k >= 0 then Just (cast k) else matchArm r rest
    soleUncovered : List Integer -> List CtorLayout -> Maybe Nat
    soleUncovered cov cls = case filter (\cl => not (elem (cast cl.ctorId) cov)) cls of [sole] => Just sole.ctorId; _ => Nothing
    armCid : SumLayoutInfo -> RegionId -> RegionId -> ST s (Maybe Nat)
    armCid si pr cur = do
      mprn <- lookupNatMap rMap pr
      maybe (pure Nothing) (\prn => do
        mpt <- lookupNatMap nMap prn.term
        maybe (pure Nothing) (\pt => case (pt.op, pt.arg, pt.src) of
          (OpSwitch, ArgSwitch arms defR, [scId]) => do
            msc <- lookupNatMap nMap scId
            pure (msc >>= (\sc => case (sc.op, sc.src) of
              (OpTag, [tVal]) => if tVal /= xId then Nothing
                else maybe (if cur == defR then soleUncovered (map Builtin.fst arms) si.ctors else Nothing) Just (matchArm cur arms)
              _ => Nothing))
          _ => pure Nothing) mpt) mprn

-- 3. Soundness Barriers, Absorbed Dup Collection & Shared Unpack Emitters

public export isFieldConsumeOp : UOpNode -> Bool
isFieldConsumeOp nd = case nd.op of
  OpWait => True; OpDrop => True; OpReset => True; OpReuse => True; OpCon => True
  OpCall => True; OpTailCall => True; OpExtCall => True; OpApply => True
  OpIsUnique => True; OpLambda => True; OpMemoDelay => True; OpStore => True
  OpExchange => True; OpSwap => True; OpArrayUpdate => True; OpStrWrite => True
  OpHole => case nd.arg of ArgHole HoleFill => True; _ => False
  _ => False

public export isCellBarrier : UOpId -> UOpNode -> Bool
isCellBarrier xId nd = nd.op == OpWait || (elem xId nd.src && (nd.op == OpDup || isFieldConsumeOp nd))

public export fieldIdxOfCellST : STNatMap s UOpNode -> UOpId -> KnownTag -> UOpId -> ST s (Maybe (Nat, Ty))
fieldIdxOfCellST nMap xId kt uid = map (\mnd => mnd >>= (\nd => case (nd.op, nd.arg, nd.src) of
  (OpField, ArgField sid cid fi, [c]) => if c == xId && sid == kt.sumId && cid == kt.ctorId then Just (fi, nd.ty) else Nothing
  _ => Nothing)) (lookupNatMap nMap uid)

||| Walk `preStmts` backwards from `DropFull`/`Reset` of `xId`, absorbing every
||| `OpDup [OpField xId]` with zero intervening cell or logical-slot barriers.
public export
collectAbsorbedDupsST : LayoutTable -> STNatMap s UOpNode -> UOpId -> KnownTag ->
                        List UOpId -> ST s (List FieldDupGroup, List UOpId)
collectAbsorbedDupsST layouts nMap xId kt preStmts = do
  let fCap = S (foldl (\m, sl => max m sl.logicalIdx) 0 (ctorFields kt.ctor))
  blocked <- newSTBitSet fCap; stopped <- newSTRef False
  accRef <- newSTRef (the (List FieldDupGroup) []); idsRef <- newSTRef (the (List UOpId) [])
  forEachST (reverse preStmts) (\sid => do
    stp <- readSTRef stopped
    unlessST stp (do
      mnd <- lookupNatMap nMap sid
      whenJustST mnd (\nd =>
        ifST (isCellBarrier xId nd) (writeSTRef stopped True) (case (nd.op, nd.src) of
          (OpDup, [fId]) => do
            mf <- fieldIdxOfCellST nMap xId kt fId
            whenJustST mf (\(fi, fty) => do
              blk <- testBitST blocked fi
              whenST (not blk && isTrackedLayoutTy fty layouts) (do modifySTRef accRef (addEntry fi fty fId sid); modifySTRef idsRef (sid ::)))
          _ => whenST (isFieldConsumeOp nd) (forEachST nd.src (\u => do
            mf <- fieldIdxOfCellST nMap xId kt u; whenJustST mf (\(fi, _) => setBitST blocked fi)))))))
  acc <- readSTRef accRef; ids <- readSTRef idsRef; pure (acc, ids)
  where
    addEntry : Nat -> Ty -> UOpId -> UOpId -> List FieldDupGroup -> List FieldDupGroup
    addEntry fi ft fid did [] = [MkFieldDupGroup fi ft [(fid, did)]]
    addEntry fi ft fid did (g :: gs) =
      if g.fieldIdx == fi then ({ entries := (fid, did) :: g.entries } g) :: gs else g :: addEntry fi ft fid did gs

public export lookupDupGroup : Nat -> List FieldDupGroup -> Maybe FieldDupGroup
lookupDupGroup _ [] = Nothing
lookupDupGroup fi (g :: gs) = if g.fieldIdx == fi then Just g else lookupDupGroup fi gs

public export anchoredFieldsOfCellST : STNatMap s UOpNode -> UOpId -> KnownTag -> List UOpId -> ST s (STNatMap s UOpId)
anchoredFieldsOfCellST nMap xId kt preAnc = do
  ex <- newSTNatMap (S (foldl (\m, sl => max m sl.logicalIdx) 0 (ctorFields kt.ctor)))
  forEachST preAnc (\s => do mf <- fieldIdxOfCellST nMap xId kt s; whenJustST mf (\(fi, _) => insertNatMap ex fi s))
  pure ex

||| Anchor every `OpField [xId]` in `curR` before `OpIsUnique` so no floating
||| field read can evaluate after `OpReset [xId]` or `OpDrop [xId]`.
public export anchorCellFieldsST : EditST s -> RegionId -> UOpId -> KnownTag -> List UOpId -> ST s (List UOpId)
anchorCellFieldsST st curR xId kt preStmts = do
  nCap <- readSTRef st.nextNode; sc <- newSTBitSet nCap; forEachST preStmts (setBitST sc)
  allN <- valuesNatMap st.nodeMap; extra <- newSTVec 8
  forEachST allN (\nd => whenST (nd.home == curR) (do
    inSc <- testBitST sc nd.nodeId
    unlessST inSc (do mf <- fieldIdxOfCellST st.nodeMap xId kt nd.nodeId; whenST (isJust mf) (do _ <- pushSTVec extra nd.nodeId; pure ()))))
  exL <- toListSTVec extra; pure (preStmts ++ exL)

||| 64-bit `ArgReuse` unchanged-field bitmask when `rSid == xSid && rCid == xCid`.
public export computeUnchangedMaskST : STNatMap s UOpNode -> UOpId -> KnownTag -> Nat -> Nat -> List UOpId -> ST s Bits64
computeUnchangedMaskST nMap xId kt rSid rCid fs =
  ifST (rSid /= kt.sumId || rCid /= kt.ctorId) (pure 0) (do
    idxRef <- newSTRef (the Nat 0); accRef <- newSTRef (the Bits64 0)
    forEachST fs (\u => do
      idx <- readSTRef idxRef
      whenST (idx < 64) (do
        mf <- fieldIdxOfCellST nMap xId kt u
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
      fId <- maybe (do nf <- freshNodeST st OpField 0 sl.ty hotR [xId] (ArgField kt.sumId kt.ctorId sl.logicalIdx); _ <- pushSTVec loads nf; pure nf) pure mex
      drId <- freshNodeST st OpDrop 0 TUnit hotR [fId] (ArgDrop DropFull)
      _ <- pushSTVec post drId; modifySTRef deadC S
    Just grp => case grp.entries of
      [] => pure ()
      (_ :: extra) => do
        forEachST extra (\(fid, _) => do dId <- freshNodeST st OpDup 0 TUnit hotR [fid] ArgNone; _ <- pushSTVec post dId; pure ())
        modifySTRef savedC S))
  tokId <- freshNodeST st OpReset nfShallowReset TReuseTok hotR [xId] ArgNone
  ls <- toListSTVec loads; ps <- toListSTVec post; dc <- readSTRef deadC; sc <- readSTRef savedC
  pure (tokId, ls ++ (tokId :: ps), dc, sc)

||| Shared slow-path prefix in `coldR`: re-emit absorbed `OpDup`s + `OpDrop DropUnshare [xId]`.
public export emitColdUnsharePrefixST : UOpId -> List FieldDupGroup -> RegionId -> EditST s -> ST s (List UOpId)
emitColdUnsharePrefixST xId absorbed coldR st = do
  out <- newSTVec 8
  forEachST absorbed (\g => forEachST g.entries (\(fid, _) => do d <- freshNodeST st OpDup 0 TUnit coldR [fid] ArgNone; _ <- pushSTVec out d; pure ()))
  unshId <- freshNodeST st OpDrop 0 TUnit coldR [xId] (ArgDrop DropUnshare)
  _ <- pushSTVec out unshId; toListSTVec out

||| Move `postStmts`, `oldTerm`, dependent floating pure nodes in `curR`, and owned
||| child regions into `joinR`, applying `subst` across `joinR`'s subtree.
public export moveTailToJoinST : RegionId -> RegionId -> List UOpId -> List UOpId -> UOpId ->
                   List (UOpId, UOpId) -> EditST s -> ST s ()
moveTailToJoinST curR joinR joinParams postStmts oldTerm subst st = do
  nCap <- readSTRef st.nextNode; rCap <- readSTRef st.nextRgn; allN <- valuesNatMap st.nodeMap; pureDeps <- newSTNatMap nCap
  forEachST allN (\nd => whenST (nd.home == curR && opRole nd.op == RolePure) (forEachST nd.src (\u => consNatMap pureDeps u nd.nodeId)))
  wl <- newVisitWorklist nCap; _ <- pushWorklist wl oldTerm; pushAllWorklist wl postStmts; pushAllWorklist wl (map Builtin.fst subst)
  drainVisitOnce wl (\u => do ds <- lookupNatMapOr pureDeps u []; pushAllWorklist wl ds)
  let movedBits = visitedSet wl
  kidsVec <- newSTVec 8
  forEachST (oldTerm :: postStmts) (\u => do
    mu <- lookupNatMap st.nodeMap u
    whenJustST mu (\nd => forEachST (childRegionsOfNode nd) (\rid => do
      _ <- pushSTVec kidsVec rid; mcr <- lookupNatMap st.rgnMap rid; whenJustST mcr (\cr => putRgnST st ({ parent := Just joinR } cr)))))
  directKids <- toListSTVec kidsVec; allR <- valuesNatMap st.rgnMap
  subRgns <- collectSubtreeRgnsST allR (max rCap (S joinR)) (joinR :: directKids)
  let hasSub = not (isNil subst)
  subMap <- fromListNatMap (if hasSub then nCap else 0) subst
  forEachST allN (\nd => do
    mv <- testBitST movedBits nd.nodeId; let h1 = if mv then joinR else nd.home
    inSubR <- testBitST subRgns h1; let inS = mv || inSubR
    whenST (mv || (hasSub && inS)) (do
      src' <- ifST (hasSub && inS) (remapIdsST subMap nd.src) (pure nd.src)
      putNodeST st ({ home := h1, src := src' } nd)))
  putRgnST st (MkRegionNode joinR (Just curR) RgnJoin joinParams postStmts oldTerm)

-- 4. Pass 1: IR-Level Drop Specialization (`specializeDrops`)

record DropSpecPlan where
  constructor MkDropSpecPlan
  dropNodeId, cellId : UOpId; knownTag : KnownTag; preStmts, postStmts : List UOpId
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
          mkt <- inferKnownTagST layouts st.nodeMap st.rgnMap rCap rn.rgnId xId
          maybe (go (sid :: preRev) rest) (\kt => do
            let pre = reverse preRev
            (absGrps, absIds) <- collectAbsorbedDupsST layouts st.nodeMap xId kt pre
            let hasManaged = any (\sl => isTrackedLayoutTy sl.ty layouts) (ctorFields kt.ctor)
                hasSelf = any (\sl => sl.ty == TSum kt.sumId) (ctorFields kt.ctor)
            ifST (hasManaged && (not (isNil absGrps) || (not hasSelf && sumKind kt.sumInfo /= Single)))
              (pure (Just (MkDropSpecPlan sid xId kt pre rest absGrps absIds))) (go (sid :: preRev) rest)) mkt
        _ => go (sid :: preRev) rest) mnd

applyDropSpecPlanST : LayoutTable -> RegionNode -> DropSpecPlan -> EditST s -> ST s DropSpecStats
applyDropSpecPlanST layouts rn plan st = do
  let curR = rn.rgnId
  nCap <- readSTRef st.nextNode; absBits <- newSTBitSet nCap; forEachST plan.absorbedIds (setBitST absBits)
  preKeep <- filterNotBitST absBits plan.preStmts
  preAnc <- anchorCellFieldsST st curR plan.cellId plan.knownTag preKeep
  existingF <- anchoredFieldsOfCellST st.nodeMap plan.cellId plan.knownTag preAnc
  joinR <- freshRgnIdST st; uniqR <- freshRgnIdST st; sharedR <- freshRgnIdST st
  joinNd <- freshNodeST st OpJoin 0 TUnit curR [] (ArgRegion joinR)
  uniqNd <- freshNodeST st OpIsUnique 0 TBool curR [plan.cellId] ArgNone
  (tokId, hotPfx, deadCnt, savedCnt) <- emitHotUnpackPrefixST layouts plan.cellId plan.knownTag plan.absorbed existingF uniqR st
  tokDrop <- freshNodeST st OpDrop 0 TUnit uniqR [tokId] (ArgDrop DropToken)
  jmpU <- freshNodeST st OpJump 0 TUnit uniqR [] (ArgJump joinR)
  putRgnST st (MkRegionNode uniqR (Just curR) RgnSwitchArm [] (hotPfx ++ [tokDrop]) jmpU)
  coldPfx <- emitColdUnsharePrefixST plan.cellId plan.absorbed sharedR st
  jmpS <- freshNodeST st OpJump 0 TUnit sharedR [] (ArgJump joinR)
  putRgnST st (MkRegionNode sharedR (Just curR) RgnSwitchArm [] coldPfx jmpS)
  swId <- freshNodeST st OpSwitch 0 TUnit curR [uniqNd] (ArgSwitch [(1, uniqR)] sharedR)
  moveTailToJoinST curR joinR [] plan.postStmts rn.term [] st
  putRgnST st ({ stmts := preAnc ++ [joinNd, uniqNd], term := swId } rn)
  delNodesST st (plan.dropNodeId :: plan.absorbedIds)
  pure (MkDropSpecStats 1 savedCnt deadCnt 1 1)

public export specializeDropsFnWithStats : LayoutTable -> FnGraph -> (FnGraph, DropSpecStats)
specializeDropsFnWithStats layouts fg =
  if isNil fg.nodes || isNil fg.regions then (fg, zeroDropSpecStats)
  else runST (\s => do
    st <- initEditST {s} fg; accRef <- newSTRef {s} zeroDropSpecStats
    whileFuelST (S (length (filter (\n => n.op == OpDrop && n.arg == ArgDrop DropFull) fg.nodes))) (do
      rCap <- readSTRef st.nextRgn; rs <- valuesNatMap st.rgnMap; mFound <- findAny st rCap rs
      maybe (pure False) (\(rn, pl) => do ds <- applyDropSpecPlanST layouts rn pl st; modifySTRef accRef (\a => addDropSpecStats a ds); pure True) mFound)
    stats <- readSTRef accRef
    ifST (stats.dropsSpecialized == 0) (pure (fg, stats)) (do fg' <- materializeFnST fg st; pure (fg', stats)))
  where
    findAny : EditST s -> Nat -> List RegionNode -> ST s (Maybe (RegionNode, DropSpecPlan))
    findAny _ _ [] = pure Nothing
    findAny st rCap (rn :: rs) = do mp <- findDropSpecInRegionST layouts st rCap rn; maybe (findAny st rCap rs) (\pl => pure (Just (rn, pl))) mp

public export specializeDropsWithStats : LayoutTable -> UIRModule -> (UIRModule, DropSpecStats)
specializeDropsWithStats layouts mod =
  let (fns', st) = foldl (\(fs, acc), fg => let (fg', ds) = specializeDropsFnWithStats layouts fg in (fg' :: fs, addDropSpecStats acc ds)) ([], zeroDropSpecStats) mod.fns
  in ({ fns := reverse fns' } mod, st)

public export specializeDrops : LayoutTable -> UIRModule -> UIRModule
specializeDrops layouts mod = Builtin.fst (specializeDropsWithStats layouts mod)
