-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Flat O(1) `Linear.ST` graph tables, iterative region reachability/subtree
||| traversals, known-constructor lookup, and dense ID normalization for
||| `UOp.Pass.Inline` (100% total, zero escape hatches).
module UOp.Pass.InlineGraph

import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.Op
import public UOp.Pass.InlineUtil
import UOp.Types

%hide Prelude.(>>)
%default total

public export
maxNodeCapI : List UOpNode -> Nat
maxNodeCapI = foldl (\m, nd => max m (S nd.nodeId)) 0

public export
maxRgnCapI : List RegionNode -> Nat
maxRgnCapI = foldl (\m, rn => max m (S rn.rgnId)) 0

public export
allListST : (a -> ST s Bool) -> List a -> ST s Bool
allListST _ [] = pure True
allListST p xs = do
  okRef <- newSTRef True
  forEachST xs (\x => do
    ok <- readSTRef okRef
    whenST ok (do b <- p x; unlessST b (writeSTRef okRef False)))
  readSTRef okRef

public export
anyListST : (a -> ST s Bool) -> List a -> ST s Bool
anyListST _ [] = pure False
anyListST p xs = do
  foundRef <- newSTRef False
  forEachST xs (\x => do
    f <- readSTRef foundRef
    unlessST f (do b <- p x; whenST b (writeSTRef foundRef True)))
  readSTRef foundRef

public export
lookupOrST : STTable s a -> Nat -> a -> ST s a
lookupOrST tbl k def = do mv <- lookupST tbl k; pure (fromMaybe def mv)

public export
loadNodeTblST : List UOpNode -> ST s (STTable s UOpNode)
loadNodeTblST nds = do
  tbl <- newSTTable (maxNodeCapI nds)
  forEachST nds (\nd => insertST tbl nd.nodeId nd)
  pure tbl

public export
loadRgnTblST : List RegionNode -> ST s (STTable s RegionNode)
loadRgnTblST rgns = do
  tbl <- newSTTable (maxRgnCapI rgns)
  forEachST rgns (\rn => insertST tbl rn.rgnId rn)
  pure tbl

public export
buildChildRgnTblST : Bool -> List RegionNode -> ST s (STTable s (List RegionId))
buildChildRgnTblST stopAtNested rgns = do
  tbl <- newSTTable (maxRgnCapI rgns)
  forEachST (reverse rgns) (\rn =>
    unlessST (stopAtNested && isNested rn.kind) (
      whenJustST rn.parent (\p => modifyST tbl p (\cur => Just (rn.rgnId :: fromMaybe [] cur)))))
  pure tbl
  where
    isNested : RegionKind -> Bool
    isNested RgnLambda     = True
    isNested RgnMemo       = True
    isNested RgnArrayBody  = True
    isNested RgnRangeBody  = True
    isNested RgnReduceBody = True
    isNested RgnUpdateBody = True
    isNested _             = False

public export
buildNodesByRgnTblST : List UOpNode -> Nat -> ST s (STTable s (List UOpNode))
buildNodesByRgnTblST nds rCap = do
  tbl <- newSTTable rCap
  forEachST (reverse nds) (\nd => modifyST tbl nd.home (\cur => Just (nd :: fromMaybe [] cur)))
  pure tbl

public export
buildSumCtorsTblST : List (Nat, List (List Ty)) -> ST s (STTable s (List (List Ty)))
buildSumCtorsTblST sums = do
  tbl <- newSTTable (length sums)
  forEachST sums (\(sid, cs) => insertST tbl sid cs)
  pure tbl

record STMaybe (0 s : Type) (a : Type) where
  constructor MkSTMaybe
  runSTMaybe : ST s (Maybe a)

Functor (STMaybe s) where
  map f (MkSTMaybe m) = MkSTMaybe (map (map f) m)

Applicative (STMaybe s) where
  pure x = MkSTMaybe (pure (Just x))
  (MkSTMaybe mf) <*> (MkSTMaybe mx) = MkSTMaybe $ do
    f <- mf
    case f of
      Nothing => pure Nothing
      Just g  => map (map g) mx

public export
mapStrictST : (a -> ST s (Maybe b)) -> List a -> ST s (Maybe (List b))
mapStrictST _ [] = pure (Just [])
mapStrictST f xs = do
  okRef <- newSTRef True
  acc   <- newSTRef (the (List b) [])
  forEachST xs (\x => do
    ok <- readSTRef okRef
    whenST ok (do
      my <- f x
      case my of
        Just y  => modifySTRef acc (y ::)
        Nothing => writeSTRef okRef False))
  ok <- readSTRef okRef
  ifST ok (do rev <- readSTRef acc; pure (Just (reverse rev))) (pure Nothing)

||| Strict region-ID remapping over an instruction via `traverseInstrRegions`.
||| Returns `Nothing` if any referenced `RegionId` is absent from `rm` so stale
||| or out-of-subtree region handles can never leak into the destination graph.
public export
remapInstructionStrictST : STTable s RegionId -> Instruction -> ST s (Maybe Instruction)
remapInstructionStrictST rm ins =
  runSTMaybe (traverseInstrRegions (\r => MkSTMaybe (lookupST rm r)) ins)

public export
resolveSubstST : Nat -> STTable s UOpId -> UOpId -> ST s UOpId
resolveSubstST limit subst u = do
  curRef <- newSTRef u
  whileFuelST limit (do
    c <- readSTRef curRef
    mv <- lookupST subst c
    case mv of
      Nothing => pure False
      Just v  => ifST (v == c) (pure False) (do writeSTRef curRef v; pure True))
  readSTRef curRef

public export
isRgnDescendantST : Nat -> STTable s RegionNode -> RegionId -> RegionId -> ST s Bool
isRgnDescendantST limit rm cur anc = do
  curRef <- newSTRef (Just cur)
  resRef <- newSTRef False
  whileFuelST limit (do
    mr <- readSTRef curRef
    case mr of
      Nothing => pure False
      Just r  =>
        ifST (r == anc)
          (do writeSTRef resRef True; writeSTRef curRef Nothing; pure False)
          (do mrn <- lookupST rm r
              case mrn of
                Nothing => do writeSTRef curRef Nothing; pure False
                Just rn => do writeSTRef curRef rn.parent; pure (isJust rn.parent)))
  readSTRef resRef

public export
collectSubtreeRegionsST : Nat -> Nat -> STTable s (List RegionId) -> RegionId -> ST s (List RegionId)
collectSubtreeRegionsST limit rCap childTbl start = do
  vis <- newSTBitSet (max (S start) rCap)
  stk <- newSTVec 16
  out <- newSTVec 16
  setBitST vis start
  _ <- pushSTVec stk start
  whileFuelST limit (do
    mr <- popSTVec stk
    case mr of
      Nothing => pure False
      Just r  => do
        _ <- pushSTVec out r
        mkids <- lookupST childTbl r
        forEachST (reverse (fromMaybe [] mkids)) (\c => do
          seen <- testBitST vis c
          unlessST seen (do setBitST vis c; _ <- pushSTVec stk c; pure ()))
        pure True)
  toListSTVec out

public export
collectSubtreeRegions : Bool -> FnGraph -> RegionId -> List RegionId
collectSubtreeRegions stopAtNested fg start = runST (\s => do
  cTbl <- buildChildRgnTblST {s} stopAtNested fg.regions
  collectSubtreeRegionsST (S (length fg.regions)) (regionCapacity fg) cTbl start)

public export
collectReachableRegionsST : Nat -> Nat -> STTable s UOpNode -> STTable s RegionNode ->
                            RegionId -> ST s (List RegionId)
collectReachableRegionsST limit rCap nm rm rootR = do
  vis <- newSTBitSet (max (S rootR) rCap)
  stk <- newSTVec 16
  out <- newSTVec 16
  setBitST vis rootR
  _ <- pushSTVec stk rootR
  let pushR : RegionId -> ST s ()
      pushR r = do
        seen <- testBitST vis r
        unlessST seen (do setBitST vis r; _ <- pushSTVec stk r; pure ())
  whileFuelST limit (do
    mr <- popSTVec stk
    case mr of
      Nothing => pure False
      Just r  => do
        mrn <- lookupST rm r
        whenJustST mrn (\rn => do
          _ <- pushSTVec out r
          forEachST (reverse rn.decls) (pushR . snd)
          mTerm <- lookupST nm rn.term
          whenJustST mTerm (\tn => forEachST (reverse (childRegionsOfNode tn)) pushR)
          forEachST (reverse rn.stmts) (\sid => do
            mnd <- lookupST nm sid
            whenJustST mnd (\nd => forEachST (reverse (childRegionsOfNode nd)) pushR)))
        pure True)
  toListSTVec out

public export
findKnownConST : Nat -> STTable s UOpNode -> STTable s RegionNode -> RegionId -> UOpId ->
                 ST s (Maybe (Nat, Nat, List UOpId))
findKnownConST rLim nm rm curR val = do
  mnd <- lookupST nm val
  case mnd of
    Nothing => pure Nothing
    Just nd => do
      ok <- isRgnDescendantST rLim rm curR nd.home
      ifST (not ok) (pure Nothing) (
        case matchConOrAtom nd of
          Nothing         => pure Nothing
          Just (sid, cid) => pure (Just (sid, cid, if nd.op == OpCon then nd.src else [])))

-- Only complete relocations may construct a node or a region. The source
-- and destination graphs can reuse the same number for unrelated values.
export
relocateNodeST : STTable s UOpId -> STTable s RegionId -> UOpNode -> ST s (Maybe UOpNode)
relocateNodeST nMap rMap n = do
  mId   <- lookupST nMap n.nodeId
  mHm   <- lookupST rMap n.home
  mSs   <- mapStrictST (lookupST nMap) n.src
  mInst <- remapInstructionStrictST rMap n.instr
  pure (case (mId, mHm, mSs, mInst) of
          (Just id', Just hm', Just ss', Just inst) =>
            rebuildNodeChecked id' n.flags n.ty hm' ss' inst
          _ => Nothing)

export
relocateRegionST : STTable s UOpId -> STTable s RegionId -> RegionNode -> ST s (Maybe RegionNode)
relocateRegionST nMap rMap r =
  let value : UOpId -> STMaybe s UOpId
      value = \u => MkSTMaybe (lookupST nMap u)
      label : RegionId -> STMaybe s RegionId
      label = \k => MkSTMaybe (lookupST rMap k)
      decl : (Nat, RegionId) -> STMaybe s (Nat, RegionId)
      decl = \(i, k) => map (\j => (i, j)) (label k)
  in runSTMaybe $ MkRegionNode <$> label r.rgnId <*> traverse label r.parent <*> pure r.kind
           <*> traverse (traverseBlockArg value) r.args <*> traverse decl r.decls
           <*> MkSTMaybe (mapStrictST (lookupST nMap) r.stmts) <*> value r.term

public export
normalizeDenseIds : FnGraph -> FnGraph
normalizeDenseIds fg =
  if isDense 0 fg.nodes && isDenseR 0 (length fg.nodes) fg.regions && fg.root < length fg.regions
    then fg
    else runST (\s => do
      nMap <- newSTTable {s} (definitionCapacity fg)
      rMap <- newSTTable (regionCapacity fg)
      niRef <- newSTRef (the Nat 0)
      forEachST fg.nodes (\nd => do i <- readSTRef niRef; insertST nMap nd.nodeId i; writeSTRef niRef (S i))
      riRef <- newSTRef (the Nat 0)
      forEachST fg.regions (\rn => do
        i <- readSTRef riRef
        insertST rMap rn.rgnId i
        writeSTRef riRef (S i)
        forEachST rn.args (\a => do
          u <- readSTRef niRef
          insertST nMap a.argId u
          writeSTRef niRef (S u)))
      mNds <- mapStrictST (relocateNodeST nMap rMap) fg.nodes
      mRgs <- mapStrictST (relocateRegionST nMap rMap) fg.regions
      mRoot <- lookupST rMap fg.root
      pure (case (mNds, mRgs, mRoot) of
              (Just nds', Just rgs', Just root') =>
                MkFnGraph fg.fnName fg.retTy root' nds' rgs'
              _ => fg))
  where
    isDense : Nat -> List UOpNode -> Bool
    isDense _ [] = True
    isDense i (n :: ns) = n.nodeId == i && isDense (S i) ns

    isDenseR : Nat -> Nat -> List RegionNode -> Bool
    isDenseR _ _ [] = True
    isDenseR i j (r :: rs) = r.rgnId == i && go j r.args && isDenseR (S i) (j + length r.args) rs
      where
        go : Nat -> List BlockArg -> Bool
        go _ [] = True
        go k (a :: as) = a.argId == k && go (S k) as
