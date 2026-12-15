-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Flat O(1) `Linear.ST` graph tables, iterative region reachability/subtree
||| traversals, known-constructor lookup, and dense ID normalization for
||| `UOp.Pass.Inline` (100% total, zero escape hatches).
module UOp.Pass.InlineGraph

import Array
import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Linear.ST
import UOp.Arena
import UOp.Pass.STTables
import UOp.Op
import public UOp.Pass.InlineUtil
import UOp.Types

%hide Prelude.(>>)
%default total

-- Build the bound projection once for a family read at many positions.
-- A missing coordinate never selects an element in another family.
export
record Slots a where
  constructor BoundSlots
  width : Nat
  values : Vector width a

export
slotsOf : List a -> Slots a
slotsOf xs = BoundSlots (length xs) (Array.fromList xs)

export
slotAt : Nat -> Slots a -> Maybe a
slotAt k (BoundSlots n xs) = map (index1 xs) (checkIndex n k)

public export
ConstructorRows : Type
ConstructorRows = SM.SortedMap Nat (Slots (List Ty))

export
constructorRows : List (Nat, List (List Ty)) -> ConstructorRows
constructorRows = foldl (\rows, (sid, cs) => SM.insert sid (slotsOf cs) rows) SM.empty

export
fieldsAt : ConstructorRows -> Nat -> Nat -> Maybe (List Ty)
fieldsAt rows sid cid = SM.lookup sid rows >>= slotAt cid

-- A single call operand need not allocate an index. Consume it in the
-- arity walk. Missing operands still return the width actually supplied.
export
selectInput : Nat -> List UOpId -> (Nat, Maybe UOpId)
selectInput k xs = select k xs
  where
    select : Nat -> List UOpId -> (Nat, Maybe UOpId)
    select i [] = (minus k i, Nothing)
    select 0 (u :: us) = (S k + length us, Just u)
    select (S i) (_ :: us) = select i us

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
    unlessST (stopAtNested && isValueSubRgnKind rn.kind) (
      whenJustST rn.parent (\p => modifyST tbl p (\cur => Just (rn.rgnId :: fromMaybe [] cur)))))
  pure tbl

public export
buildNodesByRgnTblST : List UOpNode -> Nat -> ST s (STTable s (List UOpNode))
buildNodesByRgnTblST nds rCap = do
  tbl <- newSTTable rCap
  forEachST (reverse nds) (\nd => modifyST tbl nd.home (\cur => Just (nd :: fromMaybe [] cur)))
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

Monad (STMaybe s) where
  MkSTMaybe m >>= f = MkSTMaybe $ do
    Just x <- m | Nothing => pure Nothing
    runSTMaybe (f x)

-- Finish in the required order before constructing the sole success value.
finishMapST : (List b -> c) -> (a -> ST s (Maybe b)) -> List b -> List a -> ST s (Maybe c)
finishMapST done f rev [] = pure (Just (done rev))
finishMapST done f rev (x :: xs) = do
  Just y <- f x | Nothing => pure Nothing
  finishMapST done f (y :: rev) xs

-- Each visit runs the head action first. Failure runs no suffix and
-- success passes the actual returned value to the next visit.
data Visits : (List b -> c) -> (a -> ST s (Maybe b)) -> List b -> List a ->
              ST s (Maybe c) -> Type where
  Finished : {0 f : a -> ST s (Maybe b)} -> Visits done f rev [] (pure (Just (done rev)))
  Visit : {0 f : a -> ST s (Maybe b)} -> {0 next : Maybe b -> ST s (Maybe c)} ->
          (0 stop : next Nothing = pure Nothing) ->
          (0 step : (y : b) -> Visits done f (y :: rev) xs (next (Just y))) ->
          Visits done f rev (x :: xs) (f x >>= next)

0 visitOrder : (done : List b -> c) -> (f : a -> ST s (Maybe b)) -> (rev : List b) ->
               (xs : List a) -> Visits done f rev xs (finishMapST done f rev xs)
visitOrder done f rev [] = Finished
visitOrder done f rev (x :: xs) = Visit Refl (\y => visitOrder done f (y :: rev) xs)

public export
mapStrictST : (a -> ST s (Maybe b)) -> List a -> ST s (Maybe (List b))
mapStrictST f xs = finishMapST reverse f [] xs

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

-- Cloning and compaction use the same partial substitution. A missing
-- edge denies the entire edit, including when its old index is still live.
Rename : Type -> Type
Rename s = Nat -> ST s (Maybe Nat)

renameNode : Rename s -> Rename s -> UOpNode -> ST s (Maybe UOpNode)
renameNode value label n = do
  Just u <- value n.nodeId | _ => pure Nothing
  Just h <- label n.home | _ => pure Nothing
  Just inputs <- runSTMaybe (remapSrcM (MkSTMaybe . value) n.src) | _ => pure Nothing
  runSTMaybe (traverseNodeRegions (MkSTMaybe . label) (relabelNode u h n inputs))

renameRegion : Rename s -> Rename s -> RegionNode -> ST s (Maybe RegionNode)
renameRegion value label r = do
  Just i <- label r.rgnId | _ => pure Nothing
  Just p <- runSTMaybe (traverse (MkSTMaybe . label) r.parent) | _ => pure Nothing
  Just args <- mapStrictST (\a => map (map (\u => {argId := u} a)) (value a.argId)) r.args
    | _ => pure Nothing
  Just ds <- mapStrictST (\(j,x) => map (map (j,)) (label x)) r.decls | _ => pure Nothing
  Just ss <- mapStrictST value r.stmts | _ => pure Nothing
  Just t <- value r.term | _ => pure Nothing
  pure (Just (MkRegionNode i p r.kind args ds ss t))

export
relocateNodeST : STTable s UOpId -> STTable s RegionId -> UOpNode -> ST s (Maybe UOpNode)
relocateNodeST ns rs = renameNode (lookupST ns) (lookupST rs)

export
relocateRegionST : STTable s UOpId -> STTable s RegionId -> RegionNode -> ST s (Maybe RegionNode)
relocateRegionST ns rs = renameRegion (lookupST ns) (lookupST rs)

||| Instructions occupy the dense prefix. Block arguments follow, in
||| region order. All consumers use the same enumeration, including DCE.
export
definitionsOf : FnGraph -> List Definition
definitionsOf fg = foldr (\n, rest => Result n :: rest)
  (concatMap (\r => map (Argument r.rgnId) r.args) fg.regions) fg.nodes

rebuildST : FnGraph -> Rename s -> Rename s -> List Definition -> List RegionNode ->
            (RegionNode -> ST s RegionNode) -> ST s (Maybe FnGraph)
rebuildST fg value label ns rs trim = do
  Just root <- label fg.root | _ => pure Nothing
  Just nodes <- move value label [] ns | _ => pure Nothing
  finishMapST (MkFnGraph fg.fnName fg.retTy root nodes)
              (\r => trim r >>= renameRegion value label) [] rs
  where
    move : Rename s -> Rename s -> List UOpNode -> List Definition -> ST s (Maybe (List UOpNode))
    move _ _ out [] = pure (Just out)
    move v l out (Argument _ _ :: rest) = move v l out rest
    move v l out (Result n :: rest) = do
      Just m <- renameNode v l n | _ => pure Nothing
      move v l (m :: out) rest

export
packGraphST : FnGraph -> Survivors s Definition -> Survivors s RegionNode ->
              (RegionNode -> ST s RegionNode) -> ST s (Maybe FnGraph)
packGraphST fg ns rs = rebuildST fg (relocate ns.ranks) (relocate rs.ranks) ns.newest rs.newest

-- The wire can give any number to a definition. The inverse map stores
-- only a declaration ordinal, with the occurrence itself erased.
record Rank (0 rows : List a) where
  constructor SourceOrdinal
  ordinal : Nat
  0 row : a
  0 rest : List a
  0 here : SuffixAt rows ordinal (row :: rest)

sourceRanks : (key : a -> Nat) -> (rows : List a) -> Rename s
sourceRanks key rows =
  let table = number 0 rows Start SM.empty in
  \u => pure (map (.ordinal) (SM.lookup u table))
  where
    number : (i : Nat) -> (xs : List a) -> (0 at : SuffixAt rows i xs) ->
             SM.SortedMap Nat (Rank rows) -> SM.SortedMap Nat (Rank rows)
    number _ [] _ m = m
    number i (x :: xs) at m =
      number (S i) xs (Next at) (SM.insert (key x) (SourceOrdinal i x xs at) m)

-- Admission on the original coordinates has already established uniqueness
-- and resolution. A permutation of [0,n) needs no writes.
export
packedSource : FnGraph -> Bool
packedSource g =
  definitionCapacity g == foldl (\n, r => n + length r.args) (length g.nodes) g.regions &&
  regionCapacity g == length g.regions

-- If either namespace has holes, project every edge through the two
-- complete declaration tables before allocating any dense pass storage.
export
packSourceST : FnGraph -> ST s (Maybe FnGraph)
packSourceST fg =
  let ds = definitionsOf fg in
  rebuildST fg (sourceRanks defId ds) (sourceRanks (.rgnId) fg.regions)
            (reverse ds) (reverse fg.regions) pure

public export
normalizeDenseIds : FnGraph -> FnGraph
normalizeDenseIds fg =
  if isDense 0 fg.nodes
    then fg
    else runST (\s => do
      let ds = definitionsOf fg
      ns <- rankLive {s} defId ds (idExtent defId ds 0) (\_ => pure True)
      rs <- rankLive (.rgnId) fg.regions (idExtent (.rgnId) fg.regions 0) (\_ => pure True)
      map (fromMaybe fg) (packGraphST fg ns rs pure))
  where
    isDenseR : Nat -> Nat -> List RegionNode -> Bool
    isDenseR i _ [] = fg.root < i
    isDenseR i j (r :: rs) = r.rgnId == i && go j r.args
      where
        go : Nat -> List BlockArg -> Bool
        go k [] = isDenseR (S i) k rs
        go k (a :: as) = a.argId == k && go (S k) as

    isDense : Nat -> List UOpNode -> Bool
    isDense i [] = isDenseR 0 i fg.regions
    isDense i (n :: ns) = n.nodeId == i && isDense (S i) ns
