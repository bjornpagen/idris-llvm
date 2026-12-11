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
mapListST : (a -> ST s b) -> List a -> ST s (List b)
mapListST _ [] = pure []
mapListST f xs = do
  acc <- newSTRef (the (List b) [])
  forEachST xs (\x => do y <- f x; modifySTRef acc (y ::))
  rev <- readSTRef acc
  pure (reverse rev)

public export
filterListST : (a -> ST s Bool) -> List a -> ST s (List a)
filterListST _ [] = pure []
filterListST p xs = do
  acc <- newSTRef (the (List a) [])
  forEachST xs (\x => do ok <- p x; whenST ok (modifySTRef acc (x ::)))
  rev <- readSTRef acc
  pure (reverse rev)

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

public export
remapArgPayloadST : STTable s RegionId -> ArgPayload -> ST s ArgPayload
remapArgPayloadST rm (ArgRegion r)       = do r' <- lookupOrST rm r r; pure (ArgRegion r')
remapArgPayloadST rm (ArgJump r)         = do r' <- lookupOrST rm r r; pure (ArgJump r')
remapArgPayloadST rm (ArgSwitch arms d)  = do
  arms' <- mapListST (\(k, r) => do r' <- lookupOrST rm r r; pure (k, r')) arms
  d' <- lookupOrST rm d d
  pure (ArgSwitch arms' d')
remapArgPayloadST rm (ArgWait r c)       = do r' <- lookupOrST rm r r; c' <- lookupOrST rm c c; pure (ArgWait r' c')
remapArgPayloadST rm (ArgLambda cid r)   = do r' <- lookupOrST rm r r; pure (ArgLambda cid r')
remapArgPayloadST rm (ArgMemoDelay fl r) = do r' <- lookupOrST rm r r; pure (ArgMemoDelay fl r')
remapArgPayloadST rm (ArgArrayBuild k r) = do r' <- lookupOrST rm r r; pure (ArgArrayBuild k r')
remapArgPayloadST rm (ArgRange ax r)     = do r' <- lookupOrST rm r r; pure (ArgRange ax r')
remapArgPayloadST rm (ArgReduce op r)    = do r' <- lookupOrST rm r r; pure (ArgReduce op r')
remapArgPayloadST rm (ArgArrayUpdate r)  = do r' <- lookupOrST rm r r; pure (ArgArrayUpdate r')
remapArgPayloadST _  other               = pure other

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
isRgnDescendantOf : FnGraph -> RegionId -> RegionId -> Bool
isRgnDescendantOf fg cur anc = runST (\s => do
  rm <- loadRgnTblST {s} fg.regions
  isRgnDescendantST (S (length fg.regions)) rm cur anc)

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
  collectSubtreeRegionsST (S (length fg.regions)) (maxRgnCapI fg.regions) cTbl start)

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
          mTerm <- lookupST nm rn.term
          whenJustST mTerm (\tn => forEachST (reverse (argChildRegions tn.arg)) pushR)
          forEachST (reverse rn.stmts) (\sid => do
            mnd <- lookupST nm sid
            whenJustST mnd (\nd => forEachST (reverse (argChildRegions nd.arg)) pushR)))
        pure True)
  toListSTVec out

public export
collectReachableRegions : FnGraph -> List RegionId
collectReachableRegions fg = runST (\s => do
  nm <- loadNodeTblST {s} fg.nodes
  rm <- loadRgnTblST fg.regions
  collectReachableRegionsST (S (length fg.regions)) (maxRgnCapI fg.regions) nm rm fg.root)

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

public export
findKnownCon : FnGraph -> RegionId -> UOpId -> Maybe (Nat, Nat, List UOpId)
findKnownCon fg curR val = runST (\s => do
  nm <- loadNodeTblST {s} fg.nodes
  rm <- loadRgnTblST fg.regions
  findKnownConST (S (length fg.regions)) nm rm curR val)

public export
normalizeDenseIds : FnGraph -> FnGraph
normalizeDenseIds fg =
  if isDense 0 fg.nodes && isDenseR 0 fg.regions && fg.root < length fg.regions
    then fg
    else runST (\s => do
      nMap <- newSTTable {s} (maxNodeCapI fg.nodes)
      rMap <- newSTTable (maxRgnCapI fg.regions)
      niRef <- newSTRef (the Nat 0)
      forEachST fg.nodes (\nd => do i <- readSTRef niRef; insertST nMap nd.nodeId i; writeSTRef niRef (S i))
      riRef <- newSTRef (the Nat 0)
      forEachST fg.regions (\rn => do i <- readSTRef riRef; insertST rMap rn.rgnId i; writeSTRef riRef (S i))
      nds' <- mapListST (\n => do
        id' <- lookupOrST nMap n.nodeId n.nodeId
        hm' <- lookupOrST rMap n.home n.home
        ss' <- mapListST (\u => lookupOrST nMap u u) n.src
        ag' <- remapArgPayloadST rMap n.arg
        pure (MkUOpNode id' n.op n.flags n.ty hm' ss' ag')) fg.nodes
      rgs' <- mapListST (\r => do
        id' <- lookupOrST rMap r.rgnId r.rgnId
        p'  <- case r.parent of Nothing => pure Nothing; Just p => do pm <- lookupOrST rMap p p; pure (Just pm)
        ps' <- mapListST (\u => lookupOrST nMap u u) r.params
        ss' <- mapListST (\u => lookupOrST nMap u u) r.stmts
        tm' <- lookupOrST nMap r.term r.term
        pure (MkRegionNode id' p' r.kind ps' ss' tm')) fg.regions
      root' <- lookupOrST rMap fg.root fg.root
      pure (MkFnGraph fg.fnName fg.params fg.retTy root' nds' rgs'))
  where
    isDense : Nat -> List UOpNode -> Bool
    isDense _ [] = True
    isDense i (n :: ns) = n.nodeId == i && isDense (S i) ns

    isDenseR : Nat -> List RegionNode -> Bool
    isDenseR _ [] = True
    isDenseR i (r :: rs) = r.rgnId == i && isDenseR (S i) rs
