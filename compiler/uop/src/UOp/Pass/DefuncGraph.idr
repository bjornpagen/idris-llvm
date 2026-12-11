-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Flat `Linear.ST` graph compaction, region ancestry queries, and O(1)
||| closure-type / region-ID remapping primitives for `UOp.Pass.Defunc`.
module UOp.Pass.DefuncGraph

import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.Op
import UOp.Pass.DefuncTypes
import UOp.Pass.Layout
import UOp.Types

%hide Prelude.(>>)
%default total

public export
isValueSubRegion : RegionKind -> Bool
isValueSubRegion RgnLambda     = True
isValueSubRegion RgnMemo       = True
isValueSubRegion RgnArrayBody  = True
isValueSubRegion RgnRangeBody  = True
isValueSubRegion RgnReduceBody = True
isValueSubRegion RgnUpdateBody = True
isValueSubRegion _             = False

public export
zipPairs : List a -> List b -> List (a, b)
zipPairs [] _ = []
zipPairs _ [] = []
zipPairs (x :: xs) (y :: ys) = (x, y) :: zipPairs xs ys

public export
takeNat : Nat -> List a -> List a
takeNat Z     _         = []
takeNat _     []        = []
takeNat (S k) (x :: xs) = x :: takeNat k xs

public export
dropNat : Nat -> List a -> List a
dropNat Z     xs        = xs
dropNat _     []        = []
dropNat (S k) (_ :: xs) = dropNat k xs

public export
indexFrom : Nat -> List a -> List (Nat, a)
indexFrom _ []        = []
indexFrom i (x :: xs) = (i, x) :: indexFrom (S i) xs

public export
lookupIdMap : Nat -> List (Nat, Nat) -> Nat
lookupIdMap x [] = x
lookupIdMap x ((k, v) :: rest) = if x == k then v else lookupIdMap x rest

public export
maxNodeCap : List UOpNode -> Nat
maxNodeCap = foldl (\m, nd => max m (S nd.nodeId)) 0

public export
maxRgnCap : List RegionNode -> Nat
maxRgnCap = foldl (\m, rn => max m (S rn.rgnId)) 0

public export
mapListST : (a -> ST s b) -> List a -> ST s (List b)
mapListST _ [] = pure []
mapListST f xs = do
  acc <- newSTRef (the (List b) [])
  forEachST xs (\x => do y <- f x; modifySTRef acc (y ::))
  rev <- readSTRef acc
  pure (reverse rev)

public export
lookupIdST : STTable s Nat -> Nat -> ST s Nat
lookupIdST tbl x = do mv <- lookupST tbl x; pure (fromMaybe x mv)

public export
loadNodeTableST : List UOpNode -> ST s (STTable s UOpNode)
loadNodeTableST nds = do
  tbl <- newSTTable (maxNodeCap nds)
  forEachST nds (\nd => insertST tbl nd.nodeId nd)
  pure tbl

public export
loadRgnTableST : List RegionNode -> ST s (STTable s RegionNode)
loadRgnTableST rgns = do
  tbl <- newSTTable (maxRgnCap rgns)
  forEachST rgns (\rn => insertST tbl rn.rgnId rn)
  pure tbl

mutual
  public export
  rewriteClosureTyST : STTable s Nat -> Ty -> ST s Ty
  rewriteClosureTyST c2s t =
    ifST (not (tyHasClosure t)) (pure t) $
      case t of
        TClosure cid => do ms <- lookupST c2s cid; pure (case ms of Just sid => TSum sid; Nothing => TClosure cid)
        TProd xs     => do xs' <- rewriteClosureTyListST c2s xs; pure (TProd xs')
        TArray r a   => do a' <- rewriteClosureTyST c2s a; pure (TArray r a')
        TLArray r a  => do a' <- rewriteClosureTyST c2s a; pure (TLArray r a')
        TIORef a     => do a' <- rewriteClosureTyST c2s a; pure (TIORef a')
        TIOArray a   => do a' <- rewriteClosureTyST c2s a; pure (TIOArray a')
        TMemo a      => do a' <- rewriteClosureTyST c2s a; pure (TMemo a')
        THolePtr a   => do a' <- rewriteClosureTyST c2s a; pure (THolePtr a')
        other        => pure other

  public export
  rewriteClosureTyListST : STTable s Nat -> List Ty -> ST s (List Ty)
  rewriteClosureTyListST _ [] = pure []
  rewriteClosureTyListST c2s (t :: ts) = do
    t' <- rewriteClosureTyST c2s t
    ts' <- rewriteClosureTyListST c2s ts
    pure (t' :: ts')

public export
remapArgRegionsST : STTable s RegionId -> ArgPayload -> ST s ArgPayload
remapArgRegionsST rm (ArgRegion r)        = do r' <- lookupIdST rm r; pure (ArgRegion r')
remapArgRegionsST rm (ArgJump r)          = do r' <- lookupIdST rm r; pure (ArgJump r')
remapArgRegionsST rm (ArgSwitch arms d)   = do
  arms' <- mapListST (\(k, r) => do r' <- lookupIdST rm r; pure (k, r')) arms
  d' <- lookupIdST rm d
  pure (ArgSwitch arms' d')
remapArgRegionsST rm (ArgWait r1 r2)      = do r1' <- lookupIdST rm r1; r2' <- lookupIdST rm r2; pure (ArgWait r1' r2')
remapArgRegionsST rm (ArgLambda c r)      = do r' <- lookupIdST rm r; pure (ArgLambda c r')
remapArgRegionsST rm (ArgMemoDelay b r)   = do r' <- lookupIdST rm r; pure (ArgMemoDelay b r')
remapArgRegionsST rm (ArgArrayBuild rk r) = do r' <- lookupIdST rm r; pure (ArgArrayBuild rk r')
remapArgRegionsST rm (ArgRange ax r)      = do r' <- lookupIdST rm r; pure (ArgRange ax r')
remapArgRegionsST rm (ArgReduce ac r)     = do r' <- lookupIdST rm r; pure (ArgReduce ac r')
remapArgRegionsST rm (ArgArrayUpdate r)   = do r' <- lookupIdST rm r; pure (ArgArrayUpdate r')
remapArgRegionsST _  a                    = pure a

public export
remapArgRegions : List (RegionId, RegionId) -> ArgPayload -> ArgPayload
remapArgRegions pairs arg = runST (\s => do
  rm <- newSTTable {s} (length pairs)
  forEachST pairs (\(k, v) => insertST rm k v)
  remapArgRegionsST rm arg)

public export
regionDepthST : Nat -> STTable s RegionNode -> RegionId -> ST s Nat
regionDepthST limit rm start = do
  mr <- lookupST rm start
  case mr of
    Nothing => pure 0
    Just rn => do
      curRef <- newSTRef rn.parent
      accRef <- newSTRef (the Nat 0)
      whileFuelST limit (do
        mp <- readSTRef curRef
        case mp of
          Nothing => pure False
          Just p  => do
            modifySTRef accRef S
            mpn <- lookupST rm p
            case mpn of
              Nothing => do writeSTRef curRef Nothing; pure False
              Just pn => do writeSTRef curRef pn.parent; pure True)
      readSTRef accRef

public export
isFnReturningRegionST : Nat -> RegionId -> STTable s RegionNode -> RegionId -> ST s Bool
isFnReturningRegionST limit rootR rm start = do
  curRef <- newSTRef (Just start)
  resRef <- newSTRef False
  whileFuelST limit (do
    mr <- readSTRef curRef
    case mr of
      Nothing => pure False
      Just r  => do
        mrn <- lookupST rm r
        case mrn of
          Nothing => do writeSTRef curRef Nothing; pure False
          Just rn =>
            ifST (isValueSubRegion rn.kind)
              (do writeSTRef curRef Nothing; pure False)
              (ifST (r == rootR)
                (do writeSTRef resRef True; writeSTRef curRef Nothing; pure False)
                (do writeSTRef curRef rn.parent; pure (isJust rn.parent))))
  readSTRef resRef

public export
inSameValueBodyST : Nat -> STTable s RegionNode -> RegionId -> RegionId -> ST s Bool
inSameValueBodyST limit rm bodyRgn start = do
  curRef <- newSTRef (Just start)
  resRef <- newSTRef False
  whileFuelST limit (do
    mr <- readSTRef curRef
    case mr of
      Nothing => pure False
      Just cur =>
        ifST (cur == bodyRgn)
          (do writeSTRef resRef True; writeSTRef curRef Nothing; pure False)
          (do mrn <- lookupST rm cur
              case mrn of
                Nothing => do writeSTRef curRef Nothing; pure False
                Just cr =>
                  ifST (isValueSubRegion cr.kind)
                    (do writeSTRef curRef Nothing; pure False)
                    (do writeSTRef curRef cr.parent; pure (isJust cr.parent))))
  readSTRef resRef

public export
isInSubtree : FnGraph -> RegionId -> RegionId -> Bool
isInSubtree fg start anc = runST (\s => do
  rm <- loadRgnTableST {s} fg.regions
  curRef <- newSTRef (Just start)
  resRef <- newSTRef False
  whileFuelST (S (length fg.regions)) (do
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
  readSTRef resRef)

public export
regionDepth : FnGraph -> RegionId -> Nat
regionDepth fg start = runST (\s => do
  rm <- loadRgnTableST {s} fg.regions
  regionDepthST (length fg.regions) rm start)

public export
isFnReturningRegion : FnGraph -> RegionId -> Bool
isFnReturningRegion fg start = runST (\s => do
  rm <- loadRgnTableST {s} fg.regions
  isFnReturningRegionST (S (length fg.regions)) fg.root rm start)

public export
compactFnGraphST : FnGraph -> STBitSet s -> STBitSet s -> ST s FnGraph
compactFnGraphST fg rmNodeBits rmRgnBits = do
  rMap <- newSTTable (maxRgnCap fg.regions)
  nMap <- newSTTable (maxNodeCap fg.nodes)
  keptRgns <- newSTVec (length fg.regions)
  keptNodes <- newSTVec (length fg.nodes)
  nextR <- newSTRef (the Nat 0)
  nextN <- newSTRef (the Nat 0)
  forEachST fg.regions (\rn => do
    rm <- testBitST rmRgnBits rn.rgnId
    unlessST rm (do
      nid <- readSTRef nextR; insertST rMap rn.rgnId nid
      _ <- pushSTVec keptRgns ({ rgnId := nid } rn); writeSTRef nextR (S nid)))
  forEachST fg.nodes (\nd => do
    rm <- testBitST rmNodeBits nd.nodeId
    unlessST rm (do
      nid <- readSTRef nextN; insertST nMap nd.nodeId nid
      _ <- pushSTVec keptNodes ({ nodeId := nid } nd); writeSTRef nextN (S nid)))
  kNodes <- toListSTVec keptNodes
  kRgns  <- toListSTVec keptRgns
  outNodes <- newSTVec (length kNodes)
  forEachST kNodes (\nd => do
    h'  <- lookupIdST rMap nd.home
    ss' <- mapListST (lookupIdST nMap) nd.src
    ag' <- remapArgRegionsST rMap nd.arg
    _ <- pushSTVec outNodes ({ home := h', src := ss', arg := ag' } nd); pure ())
  outRgns <- newSTVec (length kRgns)
  forEachST kRgns (\rn => do
    p' <- case rn.parent of
            Nothing => pure Nothing
            Just p  => do pm <- lookupIdST rMap p; pure (Just pm)
    psAcc <- newSTRef (the (List UOpId) [])
    forEachST rn.params (\u => do
      rm <- testBitST rmNodeBits u
      unlessST rm (do u' <- lookupIdST nMap u; modifySTRef psAcc (u' ::)))
    stAcc <- newSTRef (the (List UOpId) [])
    forEachST rn.stmts (\u => do
      rm <- testBitST rmNodeBits u
      unlessST rm (do u' <- lookupIdST nMap u; modifySTRef stAcc (u' ::)))
    tm' <- lookupIdST nMap rn.term
    psRev <- readSTRef psAcc; stRev <- readSTRef stAcc
    _ <- pushSTVec outRgns ({ parent := p', params := reverse psRev, stmts := reverse stRev, term := tm' } rn)
    pure ())
  newRoot <- lookupIdST rMap fg.root
  nsOut <- toListSTVec outNodes
  rsOut <- toListSTVec outRgns
  pure (MkFnGraph fg.fnName fg.params fg.retTy newRoot nsOut rsOut)

public export
compactFnGraphSets : FnGraph -> NatSet -> NatSet -> FnGraph
compactFnGraphSets fg rmNodeSet rmRgnSet = runST (\s => do
  rmN <- newSTBitSet {s} (maxNodeCap fg.nodes)
  rmR <- newSTBitSet {s} (maxRgnCap fg.regions)
  forEachST (nmToList rmNodeSet) (\(u, _) => setBitST rmN u)
  forEachST (nmToList rmRgnSet)  (\(r, _) => setBitST rmR r)
  compactFnGraphST fg rmN rmR)

public export
compactFnGraph : FnGraph -> List UOpId -> List RegionId -> FnGraph
compactFnGraph fg rmNodes rmRgns = runST (\s => do
  rmN <- newSTBitSet {s} (maxNodeCap fg.nodes)
  rmR <- newSTBitSet {s} (maxRgnCap fg.regions)
  forEachST rmNodes (setBitST rmN)
  forEachST rmRgns  (setBitST rmR)
  compactFnGraphST fg rmN rmR)
