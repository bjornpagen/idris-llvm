-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Flat O(1) `Linear.ST` graph tables, iterative region traversals,
||| cycle-detecting ancestry checks, known-constructor lookup, and dense ID normalization.
module UOp.Pass.Inline.Graph

import Array
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.SortedMap as SM
import Linear.ST
import UOp.Arena
import UOp.Pass.STTables
import UOp.Op
import public UOp.Pass.Inline.Util
import UOp.Types

%hide Prelude.(>>)
%default total

export
data Slots : Type -> Type where
  BoundSlots : (width : Nat) -> Vector width a -> Slots a

export
slotCount : Slots a -> Nat
slotCount (BoundSlots n _) = n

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

export
selectInput : Nat -> List UOpId -> (Nat, Maybe UOpId)
selectInput k = select k
  where
    select : Nat -> List UOpId -> (Nat, Maybe UOpId)
    select i [] = (minus k i, Nothing)
    select 0 (u :: us) = (S k + length us, Just u)
    select (S i) (_ :: us) = select i us

public export
allListST : (a -> ST s Bool) -> List a -> ST s Bool
allListST _ [] = pure True
allListST p (x :: xs) = p x >>= \ok => ifST ok (allListST p xs) (pure False)

public export
anyListST : (a -> ST s Bool) -> List a -> ST s Bool
anyListST _ [] = pure False
anyListST p (x :: xs) = p x >>= \found => ifST found (pure True) (anyListST p xs)

public export
loadNodeTblST : List UOpNode -> ST s (STMap UOpId s UOpNode)
loadNodeTblST nds = do
  tbl <- newSTTable (spanning (.nodeId) emptyBound nds)
  forEachST nds (\nd => insertST tbl nd.nodeId nd)
  pure tbl

public export
loadRgnTblST : List RegionNode -> ST s (STMap RegionId s RegionNode)
loadRgnTblST rgns = do
  tbl <- newSTTable (spanning (.rgnId) emptyBound rgns)
  forEachST rgns (\rn => insertST tbl rn.rgnId rn)
  pure tbl

public export
buildChildRgnTblST : Bool -> List RegionNode -> ST s (STMap RegionId s (List RegionId))
buildChildRgnTblST stopAtNested rgns = do
  tbl <- newSTTable (spanning (.rgnId) emptyBound rgns)
  forEachST (reverse rgns) (\rn =>
    unlessST (stopAtNested && isValueSubRgnKind rn.kind)
      (whenJustST rn.parent (\p => modifyST tbl p (\cur => Just (rn.rgnId :: fromMaybe [] cur)))))
  pure tbl

public export
buildNodesByRgnTblST : List UOpNode -> Bound Regions -> ST s (STMap RegionId s (List UOpNode))
buildNodesByRgnTblST nds rCap = do
  tbl <- newSTTable rCap
  forEachST (reverse nds) (\nd => modifyST tbl nd.home (\cur => Just (nd :: fromMaybe [] cur)))
  pure tbl

finishMapST : (List b -> c) -> (a -> ST s (Maybe b)) -> List b -> List a -> ST s (Maybe c)
finishMapST done _ rev [] = pure (Just (done rev))
finishMapST done f rev (x :: xs) = do
  Just y <- f x | Nothing => pure Nothing
  finishMapST done f (y :: rev) xs

public export
mapStrictST : (a -> ST s (Maybe b)) -> List a -> ST s (Maybe (List b))
mapStrictST f = finishMapST reverse f []

revCheckedST : (a -> ST s (Either e b)) -> List b -> List a -> ST s (Either e (List b))
revCheckedST _ out [] = pure (Right out)
revCheckedST f out (x :: xs) = do
  Right y <- f x | Left err => pure (Left err)
  revCheckedST f (y :: out) xs

export
mapCheckedST : (a -> ST s (Either e b)) -> List a -> ST s (Either e (List b))
mapCheckedST f xs = map (map reverse) (revCheckedST f [] xs)

export
orMissing : (k -> e) -> (k -> ST s (Maybe a)) -> k -> ST s (Either e a)
orMissing missing find key = map (maybe (Left (missing key)) Right) (find key)

-- Cycle-detecting parent walk (clears only touched visited bits on exit).
export
walkParentST : Nat -> STSet RegionId s -> (RegionId -> ST s (Maybe RegionNode)) ->
               (RegionId -> ST s (Either e RegionId)) ->
               (RegionId -> e) -> (RegionId -> e) ->
               RegionId -> RegionId -> ST s (Either e Bool)
walkParentST fuel vis lookupRgn resolve errMissing errCycle start target = go fuel [] start
  where
    finish : List RegionId -> Either e Bool -> ST s (Either e Bool)
    finish trail res = forEachST trail (clearBitST vis) $> res
    go : Nat -> List RegionId -> RegionId -> ST s (Either e Bool)
    go Z trail cur = finish trail (Left (errCycle cur))
    go (S k) trail cur = do
      Right r <- resolve cur | Left err => finish trail (Left err)
      False <- pure (r == target) | True => finish trail (Right True)
      Just rn <- lookupRgn r | Nothing => finish trail (Left (errMissing r))
      False <- testBitST vis r | True => finish trail (Left (errCycle r))
      Just p <- pure rn.parent | Nothing => finish trail (Right False)
      setBitST vis r >> go k (r :: trail) p

public export
collectSubtreeRegionsST : Bound Regions -> STMap RegionId s (List RegionId) -> RegionId -> ST s (List RegionId)
collectSubtreeRegionsST rCap childTbl start = do
  let bound = widen rCap start
  out <- newSTVec 16
  _ <- visitOnceCheckedST bound [start] (\r => do
    ignore (pushSTVec out r)
    kids <- lookupNatMapOr childTbl r []
    pure (filter (within bound) (reverse kids)))
  toListSTVec out

export
inheritST : (Maybe a -> RegionNode -> ST s a) -> STMap RegionId s RegionNode ->
            List RegionNode -> Bound Regions -> ST s (STMap RegionId s a)
inheritST step rgnMap rgns rCap = do
  inner <- buildChildRgnTblST False rgns
  taken <- newSTTable rCap
  roots <- newSTVec 8
  let enter = \outer, r => do
        insertST taken r.rgnId !(step outer r)
        pure (within rCap r.rgnId)
  forEachST rgns (\r => whenST (isNothing r.parent) $ do
    ok <- enter Nothing r
    whenST ok (ignore (pushSTVec roots r.rgnId)))
  _ <- visitOnceCheckedST rCap !(toListSTVec roots) (\r => do
    here <- lookupST taken r
    next <- newSTVec 4
    forEachST !(lookupNatMapOr inner r []) (\k => whenJustST !(lookupST rgnMap k) (\rn => do
      ok <- enter here rn
      whenST ok (ignore (pushSTVec next rn.rgnId))))
    toListSTVec next)
  pure taken

export
regionsWhereST : (Maybe Bool -> RegionNode -> Bool) -> STMap RegionId s RegionNode ->
                 List RegionNode -> Bound Regions -> ST s (STSet RegionId s)
regionsWhereST step rgnMap rgns rCap = do
  taken <- inheritST (\outer, r => pure (step outer r)) rgnMap rgns rCap
  out <- newSTBitSet rCap
  forEachST rgns (\r => whenST !(lookupNatMapOr taken r.rgnId False) (setBitST out r.rgnId))
  pure out

public export
collectReachableRegionsST : (UOpNode -> List RegionId) -> Bound Regions -> STMap UOpId s UOpNode ->
                            STMap RegionId s RegionNode -> RegionId -> ST s (List RegionId)
collectReachableRegionsST edges rCap nm rm rootR = do
  let bound = widen rCap rootR
  out <- newSTVec 16
  _ <- visitOnceCheckedST bound [rootR] (\r => case !(lookupST rm r) of
    Nothing => pure []
    Just rn => do
      ignore (pushSTVec out r)
      next <- newSTVec 8
      forEachST (reverse (map snd rn.decls)) (\k => whenST (within bound k) (ignore (pushSTVec next k)))
      forEachST (rn.term :: reverse rn.stmts) (\u =>
        whenJustST !(lookupST nm u) (\nd =>
          forEachST (reverse (edges nd)) (\k => whenST (within bound k) (ignore (pushSTVec next k)))))
      toListSTVec next)
  toListSTVec out

public export
findKnownConST : Bound Regions -> STSet RegionId s -> STMap UOpId s UOpNode ->
                 STMap RegionId s RegionNode -> RegionId -> UOpId -> ST s (Maybe (Nat, Nat, List UOpId))
findKnownConST rCap vis nm rm curR val = do
  Just nd <- lookupST nm val | Nothing => pure Nothing
  Right True <- walkParentST rCap.size vis (lookupST rm) (pure . Right) (const ()) (const ()) curR nd.home
    | _ => pure Nothing
  let Just (sid, cid) = matchConOrAtom nd | Nothing => pure Nothing
  pure (Just (sid, cid, if nd.op == OpCon then nd.src else []))

Rename : IdSpace -> Type -> Type
Rename space s = Id space -> ST s (Either VerifyError (Id space))

record ErrST (0 s : Type) (a : Type) where
  constructor MkE
  runE : ST s (Either VerifyError a)

Functor (ErrST s) where
  map f (MkE m) = MkE (map (map f) m)

Applicative (ErrST s) where
  pure x = MkE (pure (Right x))
  MkE mf <*> MkE mx = MkE $ do
    Right f <- mf | Left e => pure (Left e)
    map (map f) mx

Monad (ErrST s) where
  MkE m >>= f = MkE $ do
    Right x <- m | Left e => pure (Left e)
    runE (f x)

renameNode : Rename Definitions s -> Rename Regions s -> UOpNode -> ST s (Either VerifyError UOpNode)
renameNode value label n = runE $ do
  u <- MkE (value n.nodeId)
  h <- MkE (label n.home)
  inputs <- remapSrcM (MkE . value) n.src
  traverseNodeRegions (MkE . label) (relabelNode u h n inputs)

renameRegion : Rename Definitions s -> Rename Regions s -> RegionNode -> ST s (Either VerifyError RegionNode)
renameRegion value label r = do
  Right i <- label r.rgnId | Left e => pure (Left e)
  Right p <- runE (traverse (MkE . label) r.parent) | Left e => pure (Left e)
  Right args <- mapCheckedST (\a => map (map (\u => {argId := u} a)) (value a.argId)) r.args | Left e => pure (Left e)
  Right ds <- mapCheckedST (\(j, x) => map (map (j,)) (label x)) r.decls | Left e => pure (Left e)
  Right ss <- mapCheckedST value r.stmts | Left e => pure (Left e)
  Right t <- value r.term | Left e => pure (Left e)
  pure (Right (MkRegionNode i p r.kind args ds ss t))

export
relocateNodeST : STMap UOpId s UOpId -> STMap RegionId s RegionId -> UOpNode -> ST s (Either VerifyError UOpNode)
relocateNodeST ns rs = renameNode (orMissing ErrMissingNode (lookupST ns)) (orMissing ErrMissingRegion (lookupST rs))

export
relocateRegionST : STMap UOpId s UOpId -> STMap RegionId s RegionId -> RegionNode -> ST s (Either VerifyError RegionNode)
relocateRegionST ns rs = renameRegion (orMissing ErrMissingNode (lookupST ns)) (orMissing ErrMissingRegion (lookupST rs))

export
definitionsOf : FnGraph -> List Definition
definitionsOf fg =
  foldr (\n, rest => Result n :: rest)
        (concatMap (\r => map (Argument r.rgnId) r.args) fg.regions) fg.nodes

rebuildST : FnGraph -> (UOpId -> ST s (Maybe UOpId)) -> (RegionId -> ST s (Maybe RegionId)) ->
            List Definition -> List RegionNode -> (RegionNode -> ST s RegionNode) ->
            ST s (Either VerifyError FnGraph)
rebuildST fg findNode findRegion ns rs trim = map (mapFst (ErrInFunction fg.fnName)) $ do
  let value = orMissing ErrMissingNode findNode
      label = orMissing ErrMissingRegion findRegion
  Right root <- label fg.root | Left err => pure (Left err)
  Right nodes <- move value label [] ns | Left err => pure (Left err)
  map (map (MkFnGraph fg.fnId fg.fnName fg.retTy root nodes))
      (revCheckedST (\r => trim r >>= renameRegion value label) [] rs)
  where
    move : Rename Definitions s -> Rename Regions s -> List UOpNode -> List Definition ->
           ST s (Either VerifyError (List UOpNode))
    move _ _ out [] = pure (Right out)
    move v l out (Argument _ _ :: rest) = move v l out rest
    move v l out (Result n :: rest) = do
      Right m <- renameNode v l n | Left err => pure (Left err)
      move v l (m :: out) rest

export
packGraphST : FnGraph -> Survivors s UOpId Definition -> Survivors s RegionId RegionNode ->
              (RegionNode -> ST s RegionNode) -> ST s (Either VerifyError FnGraph)
packGraphST fg ns rs = rebuildST fg (relocate ns.ranks) (relocate rs.ranks) ns.newest rs.newest

record Rank (space : IdSpace) (0 rows : List a) where
  constructor SourceOrdinal
  name : Id space
  0 row : a
  0 rest : List a
  0 here : SuffixAt rows name.ordinal (row :: rest)

sourceRanks : (key : a -> Id space) -> (rows : List a) -> Id space -> ST s (Maybe (Id space))
sourceRanks key rows =
  let table = number emptyBound rows Start SM.empty
  in \u => pure (map (.name) (SM.lookup u table))
  where
    number : (end : Bound space) -> (xs : List a) -> (0 at : SuffixAt rows end.size xs) ->
             SM.SortedMap (Id space) (Rank space rows) -> SM.SortedMap (Id space) (Rank space rows)
    number _ [] _ m = m
    number end (x :: xs) at m =
      number (snd (allot end)) xs (Next at) (SM.insert (key x) (SourceOrdinal (fst (allot end)) x xs at) m)

export
packedSource : FnGraph -> Bool
packedSource g =
  (definitionCapacity g).size == foldl (\n, r => n + length r.args) (length g.nodes) g.regions &&
  (regionCapacity g).size == length g.regions

export
packSourceST : FnGraph -> ST s (Either VerifyError FnGraph)
packSourceST fg =
  let ds = definitionsOf fg
  in rebuildST fg (sourceRanks defId ds) (sourceRanks (.rgnId) fg.regions) (reverse ds) (reverse fg.regions) pure

public export
isDense : FnGraph -> Bool
isDense fg = go 0 fg.nodes
  where
    isDenseR : Nat -> Nat -> List RegionNode -> Bool
    isDenseR i _ [] = fg.root.ordinal < i
    isDenseR i j (r :: rs) = r.rgnId.ordinal == i && args j r.args
      where
        args : Nat -> List BlockArg -> Bool
        args k [] = isDenseR (S i) k rs
        args k (a :: as) = a.argId.ordinal == k && args (S k) as

    go : Nat -> List UOpNode -> Bool
    go i [] = isDenseR 0 i fg.regions
    go i (n :: ns) = n.nodeId.ordinal == i && go (S i) ns

export
relocateIdsST : STIdTable UOpId s Nat -> List UOpId -> ST s (Either UOpId (List UOpId))
relocateIdsST _ [] = pure (Right [])
relocateIdsST ranks (u :: rest) = do
  Just v <- relocate ranks u | Nothing => pure (Left u)
  map (map (v ::)) (relocateIdsST ranks rest)

||| Single dense-pack producer that packs `preNorm` and relocates `sites` in the
||| same `ST` pass without materializing a full renaming table (HQ 17:20 / 17:28 UTC).
public export
packWithSites : (preNorm : FnGraph) -> (sites : List UOpId) ->
                Either (Either VerifyError UOpId) (FnGraph, List UOpId)
packWithSites preNorm sites = runST (\s => do
  let ds = definitionsOf preNorm
  ns <- rankLive {s} defId ds (idExtent defId ds emptyBound) (\_ => pure True)
  rs <- rankLive (.rgnId) preNorm.regions (idExtent (.rgnId) preNorm.regions emptyBound) (\_ => pure True)
  Right packed <- packGraphST preNorm ns rs pure
    | Left err => pure (Left (Left err))
  map (mapFst Right . map (packed,)) (relocateIdsST ns.ranks sites))

public export
normalizeDenseIds : FnGraph -> FnGraph
normalizeDenseIds fg =
  if isDense fg then fg else either (const fg) fst (packWithSites fg [])

||| Input/output-bound witness tying `(preNorm, packed, beforeSite, afterSite)`
||| directly to `isDense` / `packWithSites` (HQ 17:20 / 17:28 UTC).
public export
data DensePackedSite : (0 preNorm, packed : FnGraph) -> (0 beforeSite, afterSite : UOpId) -> Type where
  DensePackId  : {0 preNorm : FnGraph} -> {0 site : UOpId} ->
                 (0 dense : isDense preNorm = True) ->
                 DensePackedSite preNorm preNorm site site
  DensePackRun : {0 preNorm, packed : FnGraph} ->
                 {0 sites, afterSites : List UOpId} ->
                 {0 beforeSite, afterSite : UOpId} ->
                 (0 notDense : isDense preNorm = False) ->
                 (0 exactPack : packWithSites preNorm sites = Right (packed, afterSites)) ->
                 (0 atSite : Elem (beforeSite, afterSite) (zip sites afterSites)) ->
                 DensePackedSite preNorm packed beforeSite afterSite

export
data CallEdges : (0 s : Type) -> (0 m : UIRModule) -> Type where
  Calls : STIdTable FnId s (List FnId) -> CallEdges s m

export
callEdgesST : (m : UIRModule) -> ST s (CallEdges s m)
callEdgesST m = do
  edges <- newSTIdTable m.nextFn (the (List FnId) [])
  forEachST m.fns (\f => targetsST f.nodes (\fn => modifyIdTable edges f.fnId (fn ::)))
  pure (Calls edges)

export
calleesST : CallEdges s m -> FnId -> ST s (List FnId)
calleesST (Calls edges) fn = map (fromMaybe []) (readIdTable edges fn)

export
callComponentsST : CallEdges s m -> ST s (List (List FnId))
callComponentsST (Calls edges) = idComponentsST edges

-- Singletons are recursive exactly when they have a self-edge.
export
forRecursiveST : CallEdges s m -> List (List FnId) -> (FnId -> ST s ()) -> ST s ()
forRecursiveST edges components visit =
  forEachST components $ \case
    [u] => whenST (elem u !(calleesST edges u)) (visit u)
    comp => forEachST comp visit

export
carriersST : (FnGraph -> Bool) -> (m : UIRModule) -> CallEdges s m -> ST s (VisitedView FnId s)
carriersST asks m edges = case filter asks m.fns of
  [] => emptyVisitedView m.nextFn
  fns => do
    callers <- newSTIdTable m.nextFn (the (List FnId) [])
    forEachST m.fns (\f => forEachST !(calleesST edges f.fnId) (\fn => modifyIdTable callers fn (f.fnId ::)))
    res <- visitOnceCheckedST m.nextFn (filter (within m.nextFn) (map (.fnId) fns))
             (\fn => map (filter (within m.nextFn) . fromMaybe []) (readIdTable callers fn))
    case res of
      Right view => pure view
      Left _ => do
        -- Fail closed: conservatively mark every in-bound function when traversal aborts.
        fallback <- visitOnceCheckedST m.nextFn (filter (within m.nextFn) (map (.fnId) m.fns)) (\_ => pure [])
        either (const (emptyVisitedView m.nextFn)) pure fallback

||| A static cell is a closed constant expression. Traverse a cut's lexical
||| prefix backwards to close the needed set over its fields. The returned
||| cells run in definition order, with their literals marked in needed.
export
staticDependencies : (UOpId -> ST s (Maybe UOpNode)) -> STSet UOpId s -> List UOpId -> ST s (List UOpNode)
staticDependencies nodeAt needed spine = do
  cells <- newSTRef []
  forEachST (reverse spine) (\u => do
    True <- testBitST needed u | False => pure ()
    Just n <- nodeAt u | Nothing => pure ()
    whenST (n.op == OpCon && isImmortalVal n) $ do
      forEachST n.src (setBitST needed)
      modifySTRef cells (n ::))
  readSTRef cells
