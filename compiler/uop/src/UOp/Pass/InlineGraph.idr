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

export
slotsList : Slots a -> List a
slotsList row = mapMaybe (\k => slotAt k row) [0 .. row.width]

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
allListST : (a -> ST s Bool) -> List a -> ST s Bool
allListST _ [] = pure True
allListST p (x :: xs) = p x >>= \ok => ifST ok (allListST p xs) (pure False)

public export
anyListST : (a -> ST s Bool) -> List a -> ST s Bool
anyListST _ [] = pure False
anyListST p (x :: xs) = p x >>= \found => ifST found (pure True) (anyListST p xs)

public export
lookupOrST : Key k => STMap k s a -> k -> a -> ST s a
lookupOrST = lookupNatMapOr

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
    unlessST (stopAtNested && isValueSubRgnKind rn.kind) (
      whenJustST rn.parent (\p => modifyST tbl p (\cur => Just (rn.rgnId :: fromMaybe [] cur)))))
  pure tbl

public export
buildNodesByRgnTblST : List UOpNode -> Bound Regions -> ST s (STMap RegionId s (List UOpNode))
buildNodesByRgnTblST nds rCap = do
  tbl <- newSTTable rCap
  forEachST (reverse nds) (\nd => modifyST tbl nd.home (\cur => Just (nd :: fromMaybe [] cur)))
  pure tbl

record Checked (0 s : Type) (a : Type) where
  constructor Check
  runChecked : ST s (Either VerifyError a)

Functor (Checked s) where
  map f (Check m) = Check (map (map f) m)

Applicative (Checked s) where
  pure x = Check (pure (Right x))
  (Check mf) <*> (Check mx) = Check $ do
    Right f <- mf | Left err => pure (Left err)
    map (map f) mx

Monad (Checked s) where
  Check m >>= f = Check $ do
    Right x <- m | Left err => pure (Left err)
    runChecked (f x)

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

-- Put the results in front of `out`, the last one first.
revCheckedST : (a -> ST s (Either e b)) -> List b -> List a -> ST s (Either e (List b))
revCheckedST _ out [] = pure (Right out)
revCheckedST f out (x :: xs) = do
  Right y <- f x | Left err => pure (Left err)
  revCheckedST f (y :: out) xs

||| Abort on the first failed edit. A missing body never shifts a later
||| function or constructor into the failed slot.
export
mapCheckedST : (a -> ST s (Either e b)) -> List a -> ST s (Either e (List b))
mapCheckedST f xs = map (map reverse) (revCheckedST f [] xs)

||| A lookup that must succeed. The error names the missing key.
export
orMissing : (k -> e) -> (k -> ST s (Maybe a)) -> k -> ST s (Either e a)
orMissing missing find key = map (maybe (Left (missing key)) Right) (find key)

public export
resolveSubstST : Nat -> STMap UOpId s UOpId -> UOpId -> ST s UOpId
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
isRgnDescendantST : Nat -> STMap RegionId s RegionNode -> RegionId -> RegionId -> ST s Bool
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
collectSubtreeRegionsST : Bound Regions -> STMap RegionId s (List RegionId) -> RegionId -> ST s (List RegionId)
collectSubtreeRegionsST rCap childTbl start = do
  out <- newSTVec 16
  todo <- newVisitWorklist (widen rCap start)
  _ <- pushWorklist todo start
  drainVisitOnce todo (\r => do
    _ <- pushSTVec out r
    kids <- lookupNatMapOr childTbl r []
    pushAllWorklist todo (reverse kids))
  toListSTVec out

||| What each region takes from the one around it, outermost first. A region
||| that no root contains takes nothing.
export
inheritST : (Maybe a -> RegionNode -> ST s a) -> STMap RegionId s RegionNode -> List RegionNode -> Bound Regions ->
            ST s (STMap RegionId s a)
inheritST step rgnMap rgns rCap = do
  inner <- buildChildRgnTblST False rgns
  taken <- newSTTable rCap
  todo <- newVisitWorklist rCap
  let enter : Maybe a -> RegionNode -> ST s ()
      enter outer r = do insertST taken r.rgnId !(step outer r); ignore (pushWorklist todo r.rgnId)
  forEachST rgns (\r => whenST (isNothing r.parent) (enter Nothing r))
  drainVisitOnce todo (\r => do
    here <- lookupST taken r
    kids <- lookupNatMapOr inner r []
    forEachST kids (\k => whenJustST !(lookupST rgnMap k) (enter here)))
  pure taken

||| The regions whose inherited answer is yes.
export
regionsWhereST : (Maybe Bool -> RegionNode -> Bool) -> STMap RegionId s RegionNode -> List RegionNode ->
                 Bound Regions -> ST s (STSet RegionId s)
regionsWhereST step rgnMap rgns rCap = do
  taken <- inheritST (\outer, r => pure (step outer r)) rgnMap rgns rCap
  out <- newSTBitSet rCap
  forEachST rgns (\r => whenST !(lookupNatMapOr taken r.rgnId False) (setBitST out r.rgnId))
  pure out

public export
collectSubtreeRegions : Bool -> FnGraph -> RegionId -> List RegionId
collectSubtreeRegions stopAtNested fg start = runST (\s => do
  cTbl <- buildChildRgnTblST {s} stopAtNested fg.regions
  collectSubtreeRegionsST (regionCapacity fg) cTbl start)

public export
collectReachableRegionsST : Bound Regions -> STMap UOpId s UOpNode -> STMap RegionId s RegionNode ->
                            RegionId -> ST s (List RegionId)
collectReachableRegionsST rCap nm rm rootR = do
  out <- newSTVec 16
  todo <- newVisitWorklist (widen rCap rootR)
  _ <- pushWorklist todo rootR
  drainVisitOnce todo (\r => whenJustST !(lookupST rm r) (\rn => do
    _ <- pushSTVec out r
    pushAllWorklist todo (reverse (map snd rn.decls))
    forEachST (rn.term :: reverse rn.stmts) (\u =>
      whenJustST !(lookupST nm u) (pushAllWorklist todo . reverse . childRegionsOfNode))))
  toListSTVec out

public export
findKnownConST : Nat -> STMap UOpId s UOpNode -> STMap RegionId s RegionNode -> RegionId -> UOpId ->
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
-- edge denies the entire edit, including when its old index is still live,
-- and the error names that edge.
Rename : IdSpace -> Type -> Type
Rename space s = Id space -> ST s (Either VerifyError (Id space))

renameNode : Rename Definitions s -> Rename Regions s -> UOpNode -> ST s (Either VerifyError UOpNode)
renameNode value label n = do
  Right u <- value n.nodeId | Left err => pure (Left err)
  Right h <- label n.home | Left err => pure (Left err)
  Right inputs <- runChecked (remapSrcM (Check . value) n.src) | Left err => pure (Left err)
  runChecked (traverseNodeRegions (Check . label) (relabelNode u h n inputs))

renameRegion : Rename Definitions s -> Rename Regions s -> RegionNode -> ST s (Either VerifyError RegionNode)
renameRegion value label r = do
  Right i <- label r.rgnId | Left err => pure (Left err)
  Right p <- runChecked (traverse (Check . label) r.parent) | Left err => pure (Left err)
  Right args <- mapCheckedST (\a => map (map (\u => {argId := u} a)) (value a.argId)) r.args
    | Left err => pure (Left err)
  Right ds <- mapCheckedST (\(j,x) => map (map (j,)) (label x)) r.decls | Left err => pure (Left err)
  Right ss <- mapCheckedST value r.stmts | Left err => pure (Left err)
  Right t <- value r.term | Left err => pure (Left err)
  pure (Right (MkRegionNode i p r.kind args ds ss t))

export
relocateNodeST : STMap UOpId s UOpId -> STMap RegionId s RegionId -> UOpNode -> ST s (Either VerifyError UOpNode)
relocateNodeST ns rs = renameNode (orMissing ErrMissingNode (lookupST ns)) (orMissing ErrMissingRegion (lookupST rs))

export
relocateRegionST : STMap UOpId s UOpId -> STMap RegionId s RegionId -> RegionNode -> ST s (Either VerifyError RegionNode)
relocateRegionST ns rs = renameRegion (orMissing ErrMissingNode (lookupST ns)) (orMissing ErrMissingRegion (lookupST rs))

||| Instructions occupy the dense prefix. Block arguments follow, in
||| region order. All consumers use the same enumeration, including DCE.
export
definitionsOf : FnGraph -> List Definition
definitionsOf fg = foldr (\n, rest => Result n :: rest)
  (concatMap (\r => map (Argument r.rgnId) r.args) fg.regions) fg.nodes

rebuildST : FnGraph -> (UOpId -> ST s (Maybe UOpId)) -> (RegionId -> ST s (Maybe RegionId)) ->
            List Definition -> List RegionNode ->
            (RegionNode -> ST s RegionNode) -> ST s (Either VerifyError FnGraph)
rebuildST fg findNode findRegion ns rs trim = map (mapFst (ErrInFunction fg.fnName)) $ do
  let value = orMissing ErrMissingNode findNode
      label = orMissing ErrMissingRegion findRegion
  Right root <- label fg.root | Left err => pure (Left err)
  Right nodes <- move value label [] ns | Left err => pure (Left err)
  map (map (MkFnGraph fg.fnId fg.fnName fg.retTy root nodes))
      (revCheckedST (\r => trim r >>= renameRegion value label) [] rs)
  where
    move : Rename Definitions s -> Rename Regions s -> List UOpNode -> List Definition -> ST s (Either VerifyError (List UOpNode))
    move _ _ out [] = pure (Right out)
    move v l out (Argument _ _ :: rest) = move v l out rest
    move v l out (Result n :: rest) = do
      Right m <- renameNode v l n | Left err => pure (Left err)
      move v l (m :: out) rest

export
packGraphST : FnGraph -> Survivors s UOpId Definition -> Survivors s RegionId RegionNode ->
              (RegionNode -> ST s RegionNode) -> ST s (Either VerifyError FnGraph)
packGraphST fg ns rs = rebuildST fg (relocate ns.ranks) (relocate rs.ranks) ns.newest rs.newest

-- The wire can give any number to a definition. The inverse map stores
-- only a declaration ordinal, with the occurrence itself erased.
record Rank (space : IdSpace) (0 rows : List a) where
  constructor SourceOrdinal
  name : Id space
  0 row : a
  0 rest : List a
  0 here : SuffixAt rows name.ordinal (row :: rest)

sourceRanks : (key : a -> Id space) -> (rows : List a) -> Id space -> ST s (Maybe (Id space))
sourceRanks key rows =
  let table = number emptyBound rows Start SM.empty in
  \u => pure (map (.name) (SM.lookup u table))
  where
    number : (end : Bound space) -> (xs : List a) -> (0 at : SuffixAt rows end.size xs) ->
             SM.SortedMap (Id space) (Rank space rows) -> SM.SortedMap (Id space) (Rank space rows)
    number _ [] _ m = m
    number end (x :: xs) at m =
      number (snd (allot end)) xs (Next at) (SM.insert (key x) (SourceOrdinal (fst (allot end)) x xs at) m)

-- Admission on the original coordinates has already established uniqueness
-- and resolution. A permutation of [0,n) needs no writes.
export
packedSource : FnGraph -> Bool
packedSource g =
  (definitionCapacity g).size == foldl (\n, r => n + length r.args) (length g.nodes) g.regions &&
  (regionCapacity g).size == length g.regions

-- If either namespace has holes, project every edge through the two
-- complete declaration tables before allocating any dense pass storage.
export
packSourceST : FnGraph -> ST s (Either VerifyError FnGraph)
packSourceST fg =
  let ds = definitionsOf fg in
  rebuildST fg (sourceRanks defId ds) (sourceRanks (.rgnId) fg.regions)
            (reverse ds) (reverse fg.regions) pure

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

public export
normalizeDenseIds : FnGraph -> FnGraph
normalizeDenseIds fg =
  if isDense fg
    then fg
    else runST (\s => do
      let ds = definitionsOf fg
      ns <- rankLive {s} defId ds (idExtent defId ds emptyBound) (\_ => pure True)
      rs <- rankLive (.rgnId) fg.regions (idExtent (.rgnId) fg.regions emptyBound) (\_ => pure True)
      map (either (const fg) id) (packGraphST fg ns rs pure))

||| The calls inside one module. Rewriting the module gives a value of
||| another type, so old edges cannot answer for new bodies.
export
data CallEdges : (0 s : Type) -> (0 m : UIRModule) -> Type where
  Calls : STIdTable FnId s (List FnId) -> CallEdges s m

||| The callees of every body, one entry per call.
export
callEdgesST : (m : UIRModule) -> ST s (CallEdges s m)
callEdgesST m = do
  edges <- newSTIdTable m.nextFn (the (List FnId) [])
  forEachST m.fns (\f => targetsST f.nodes (\fn => modifyIdTable edges f.fnId (fn ::)))
  pure (Calls edges)

export
calleesST : CallEdges s m -> FnId -> ST s (List FnId)
calleesST (Calls edges) fn = map (fromMaybe []) (readIdTable edges fn)

||| Strong components, callees first.
export
callComponentsST : CallEdges s m -> ST s (List (List FnId))
callComponentsST (Calls edges) = idComponentsST edges

||| `fns` and everything that calls them, directly or not.
export
callersST : (m : UIRModule) -> CallEdges s m -> List FnGraph -> ST s (STSet FnId s)
callersST m edges fns = do
  callers <- newSTIdTable m.nextFn (the (List FnId) [])
  reached <- newVisitWorklist m.nextFn
  forEachST m.fns (\f => do
    fs <- calleesST edges f.fnId
    forEachST fs (\fn => modifyIdTable callers fn (f.fnId ::)))
  pushAllWorklist reached (map (.fnId) fns)
  drainVisitOnce reached (\fn => whenJustST !(readIdTable callers fn) (pushAllWorklist reached))
  pure (visitedSet reached)

-- A reset can require exclusive access at a Unique parameter. Any
-- transitive caller may carry that obligation, even from an uncalled body.
-- Verification roots do not fix an external ABI.
export
carriersST : (FnGraph -> Bool) -> (m : UIRModule) -> CallEdges s m -> ST s (STSet FnId s)
carriersST asks m edges = callersST m edges (filter asks m.fns)
