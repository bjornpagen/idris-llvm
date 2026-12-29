-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Flat O(1) mutable compiler data structures in rank-2 `Linear.ST`:
||| `STMap` (growable dense map), `STSet`, `STIdTable` (fixed `[0, cap)` array),
||| `STWorklist` (requeue worklist), and closed zero-escape one-shot traversals.
module UOp.Pass.STTables

import Concurrent.Parallel
import Data.List
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Id.Numbered
import UOp.Types

%hide Prelude.(>>)
%default total

-- O(1) erased LTE decision (shared by STTables, Layout, Drop, RcFast)

public export
0 lteBoolSound : (m, n : Nat) -> lte m n = True -> LTE m n
lteBoolSound Z     _     _  = LTEZero
lteBoolSound (S _) Z     eq = absurd eq
lteBoolSound (S m) (S n) eq = LTESucc (lteBoolSound m n eq)

0 lteBoolFalse : (m, n : Nat) -> lte m n = False -> Not (LTE m n)
lteBoolFalse Z     Z     eq _           = absurd eq
lteBoolFalse Z     (S _) eq _           = absurd eq
lteBoolFalse (S _) Z     _  p           = absurd p
lteBoolFalse (S m) (S n) eq (LTESucc p) = lteBoolFalse m n eq p

public export
decLTE : (m, n : Nat) -> ErasedDec (LTE m n)
decLTE m n with (lte m n) proof eq
  _ | True  = EYes (lteBoolSound m n eq)
  _ | False = ENo  (lteBoolFalse m n eq)

-- An ordinal always names a position in one specific source inventory.
public export
data SuffixAt : List a -> Nat -> List a -> Type where
  Start : SuffixAt fs 0 fs
  Next : SuffixAt fs i (f :: xs) -> SuffixAt fs (S i) xs

-- A left fold over actions builds a growing closure around the entire
-- prefix. Run each step before recursing, carrying only the actual value.
export
foldListST : (b -> a -> ST s b) -> b -> List a -> ST s b
foldListST _ z [] = pure z
foldListST step z (x :: xs) = do
  next <- step z x
  foldListST step next xs

export
mapReverseST : (a -> ST s b) -> List a -> ST s (List b)
mapReverseST f = foldListST (\acc, x => do y <- f x; pure (y :: acc)) []

export
mapListST : (a -> ST s b) -> List a -> ST s (List b)
mapListST f xs = map reverse (mapReverseST f xs)

-- Substitution may fail on an unresolved edge. Count and order are
-- preserved by the traversal itself, with no post-pass over the operands.
renameOnto : Monad m => (UOpId -> m UOpId) -> (us, acc : List UOpId) ->
             (0 count : length us + length acc = length xs) -> m (Remap xs)
renameOnto f [] acc count = pure (Remapped (reverse acc)
  (trans (reversed acc []) (trans (plusZeroRightNeutral (length acc)) count)))
  where
    0 reversed : (us, acc : List UOpId) ->
                 length (reverseOnto acc us) = length us + length acc
    reversed [] acc = Refl
    reversed (u :: us) acc = trans (reversed us (u :: acc))
                                    (sym (plusSuccRightSucc (length us) (length acc)))

renameOnto f (u :: us) acc count = do
  v <- f u
  renameOnto f us (v :: acc) (trans (sym (plusSuccRightSucc (length us) (length acc))) count)

export
remapSrcM : Monad m => (UOpId -> m UOpId) -> (xs : List UOpId) -> m (Remap xs)
remapSrcM f xs = renameOnto f xs [] (plusZeroRightNeutral (length xs))

-- Every pass that adds a declaration takes its id from the one supply it keeps.
export
allotST : STRef s (Bound space) -> ST s (Id space)
allotST supply = do
  (u, end) <- map allot (readSTRef supply)
  writeSTRef supply end
  pure u

export
forIdsST : Bound space -> (Id space -> ST s ()) -> ST s ()
forIdsST end f = forRangeST 0 end.size (\i => f (idAt i))

-- 1. STMap: growable dense map over a table of `Linear.ST`. The key type says
-- what the slots number, so an instruction never reads a region's slot.

export
data STMap : Type -> (0 s : Type) -> Type -> Type where
  Slots : STTable s a -> STMap k s a

public export STNatMap : (0 s : Type) -> Type -> Type
STNatMap = STMap Nat

export newSTNatMap : Extent end k => end -> ST s (STMap k s a)
newSTNatMap end = map Slots (newSTTable (slots end))

-- One name serves both tables: ids for a map here, numbers for a raw table.
export newSTTable : Bound space -> ST s (STMap (Id space) s a); newSTTable = newSTNatMap

export lookupST : Key k => STMap k s a -> k -> ST s (Maybe a)
lookupST (Slots t) k = lookupST t (slot k)

export insertST : Key k => STMap k s a -> k -> a -> ST s ()
insertST (Slots t) k = insertST t (slot k)

export deleteST : Key k => STMap k s a -> k -> ST s ()
deleteST (Slots t) k = deleteST t (slot k)

export containsST : Key k => STMap k s a -> k -> ST s Bool
containsST (Slots t) k = containsST t (slot k)

export modifyST : Key k => STMap k s a -> k -> (Maybe a -> Maybe a) -> ST s ()
modifyST (Slots t) k = modifyST t (slot k)

export clearST : STMap k s a -> ST s ()
clearST (Slots t) = clearST t

export lookupNatMap : Key k => STMap k s a -> k -> ST s (Maybe a); lookupNatMap = lookupST
export insertNatMap : Key k => STMap k s a -> k -> a -> ST s ();   insertNatMap = insertST
export deleteNatMap : Key k => STMap k s a -> k -> ST s ();        deleteNatMap = deleteST
export containsNatMap : Key k => STMap k s a -> k -> ST s Bool;    containsNatMap = containsST
export modifyNatMap : Key k => STMap k s a -> k -> (Maybe a -> Maybe a) -> ST s (); modifyNatMap = modifyST

export toListNatMap : STNatMap s a -> ST s (List (Nat, a))
toListNatMap (Slots t) = toListST t

export foldIdMap : (acc -> Id space -> a -> acc) -> acc -> STMap (Id space) s a -> ST s acc
foldIdMap f z (Slots t) = foldST (\acc, i => f acc (idAt i)) z t

export lookupNatMapOr : Key k => STMap k s a -> k -> a -> ST s a
lookupNatMapOr t k def = do mv <- lookupST t k; pure (fromMaybe def mv)

export consNatMap : Key k => STMap k s (List a) -> k -> a -> ST s ()
consNatMap t k x = modifyST t k (\cur => Just (x :: fromMaybe [] cur))

-- One edge per occurrence. A single instruction can consume a value twice.
export
indexReaders : STMap UOpId s (List UOpId) -> UOpNode -> ST s ()
indexReaders users n = forEachST n.src (\v => consNatMap users v n.nodeId)

export valuesNatMap : STMap k s a -> ST s (List a)
valuesNatMap (Slots t) = do rev <- foldST (\acc, _, v => v :: acc) [] t; pure (reverse rev)

export fromListNatMap : Extent end k => end -> List (k, a) -> ST s (STMap k s a)
fromListNatMap initCap kvs = do
  m <- newSTNatMap initCap
  forEachST kvs (\(k, v) => insertST m k v)
  pure m

public export
indexFrom : Nat -> List a -> List (Nat, a)
indexFrom _ []        = []
indexFrom i (x :: xs) = (i, x) :: indexFrom (S i) xs

||| Give `old` the next name.
export
numberValueST : STRef s (Bound space) -> STMap (Id space) s (Id space) -> Id space -> ST s ()
numberValueST next tbl old = allotST next >>= insertST tbl old

export
data STSet : Type -> (0 s : Type) -> Type where
  Marks : STBitSet s -> STSet k s

export newSTBitSet : Bound space -> ST s (STSet (Id space) s)
newSTBitSet end = map Marks (newSTBitSet end.size)

export testBitST : STSet (Id space) s -> Id space -> ST s Bool
testBitST (Marks b) u = testBitST b u.ordinal

export setBitST : STSet (Id space) s -> Id space -> ST s ()
setBitST (Marks b) u = setBitST b u.ordinal

export clearBitST : STSet (Id space) s -> Id space -> ST s ()
clearBitST (Marks b) u = clearBitST b u.ordinal

export clearAllST : STSet k s -> ST s ()
clearAllST (Marks b) = clearAllST b

export unionInPlaceST : STSet k s -> STSet k s -> ST s ()
unionInPlaceST (Marks a) (Marks b) = unionInPlaceST a b

export unionInPlaceChangedST : STSet k s -> STSet k s -> ST s Bool
unionInPlaceChangedST (Marks a) (Marks b) = unionInPlaceChangedST a b

export intersectInPlaceST : STSet k s -> STSet k s -> ST s ()
intersectInPlaceST (Marks a) (Marks b) = intersectInPlaceST a b

export isEmptyST : STSet k s -> ST s Bool
isEmptyST (Marks b) = isEmptyST b

export forEachBitST : STSet (Id space) s -> (Id space -> ST s ()) -> ST s ()
forEachBitST (Marks b) f = forEachBitST b (\i => f (idAt i))

-- An identity transfers existing ownership but never starts a reset
-- obligation. Its parameter still has its declared mode for call lowering.
export uniqueSumId : BlockArg -> Maybe Nat
uniqueSumId (MkBlockArg _ (TSum sid) Unique) = Just sid
uniqueSumId _ = Nothing

export promisedSum : FnGraph -> BlockArg -> Maybe Nat
promisedSum f = if isUniqueIdentityFn f then const Nothing else uniqueSumId

export forPromisedSumsST : FnGraph -> (Nat -> ST s ()) -> ST s ()
forPromisedSumsST f act =
  let root = promisedSum f in
  forEachST f.regions (\r => forEachST r.args (\a => whenJustST (root a) act))

export
argumentTableST : Bound Definitions -> List RegionNode -> ST s (STMap UOpId s BlockArg)
argumentTableST cap regions = do
  args <- newSTTable cap
  forEachST regions (\r => forEachST r.args (\a => insertST args a.argId a))
  pure args

export
lookupValueTyST : STMap UOpId s UOpNode -> STMap UOpId s BlockArg -> UOpId -> ST s (Maybe Ty)
lookupValueTyST ns args u = do
  Just n <- lookupST ns u | Nothing => map (map argTy) (lookupST args u)
  pure (Just n.ty)

export
definitionTableST : FnGraph -> ST s (STMap UOpId s Definition)
definitionTableST fg = do
  defs <- newSTTable (definitionCapacity fg)
  forEachST fg.nodes (\n => insertST defs n.nodeId (Result n))
  forEachST fg.regions (\r => forEachST r.args (\a => insertST defs a.argId (Argument r.rgnId a)))
  pure defs

||| Rewrite one statement at a time, preserving the declaration boundary
||| before each expansion, including when the old instruction disappears.
export
expandStmtsST : (UOpId -> ST s (List UOpId)) -> RegionNode -> ST s RegionNode
expandStmtsST expand r = go 0 0 r.stmts r.decls [] []
  where
    go : Nat -> Nat -> List UOpId -> List (Nat, RegionId) ->
         List UOpId -> List (Nat, RegionId) -> ST s RegionNode
    go _ j [] ds ss acc =
      pure ({stmts := reverse ss, decls := reverseOnto (map (\(_, k) => (j, k)) ds) acc} r)
    go i j (u :: us) ds ss acc = do
      xs <- expand u
      let (here, later) = span (\(offset, _) => offset == i) ds
      go (S i) (j + length xs) us later (reverseOnto ss xs)
         (foldl (\as, (_, k) => (j, k) :: as) acc here)

-- 2. STIdTable: fixed-capacity [0, cap) dense table backed directly by STArray

export
data STIdTable : Type -> (0 s : Type) -> Type -> Type where
  MkSTIdTable : (cap : Nat) -> (arr : STArray s cap a) -> STIdTable k s a

export newSTIdTable : Extent end k => end -> a -> ST s (STIdTable k s a)
newSTIdTable end initVal = do a <- newSTArray (slots end) initVal; pure (MkSTIdTable (slots end) a)

export idTableCap : STIdTable k s a -> Nat
idTableCap (MkSTIdTable cap _) = cap

export readIdTable : Key k => STIdTable k s a -> k -> ST s (Maybe a)
readIdTable (MkSTIdTable _ arr) i = readSTArrayNat arr (slot i)

-- For numbers only: an id outside its table belongs to another graph.
export readIdTableOr : STIdTable Nat s a -> Nat -> a -> ST s a
readIdTableOr t i def = do mv <- readIdTable t i; pure (fromMaybe def mv)

export writeIdTable : Key k => STIdTable k s a -> k -> a -> ST s ()
writeIdTable (MkSTIdTable _ arr) i = writeSTArrayNat arr (slot i)

export modifyIdTable : Key k => STIdTable k s a -> k -> (a -> a) -> ST s ()
modifyIdTable (MkSTIdTable _ arr) i = modifySTArrayNat arr (slot i)

export fromPairsIdTable : Extent end k => end -> a -> List (k, a) -> ST s (STIdTable k s a)
fromPairsIdTable end def kvs = do
  tbl <- newSTIdTable end def
  forEachST kvs (\(k, v) => writeIdTable tbl k v)
  pure tbl

-- The same extent that sizes the visited set bounds every scatter key.
-- Its evidence is computed at quantity zero, including for sparse rows.
public export
record IdExtent (0 key : a -> Id space) (0 rows : List a) where
  constructor SizedIds
  extent : Bound space
  0 covers : All (\x => LT (key x).ordinal extent.size) rows

0 maxBounds : (x, y : Nat) -> (LTE x (max x y), LTE y (max x y))
maxBounds Z Z = (LTEZero, LTEZero)
maxBounds Z (S y) = (LTEZero, reflexive)
maxBounds (S x) Z = (reflexive, LTEZero)
maxBounds (S x) (S y) =
  let (l, r) = maxBounds x y
  in (replace {p = LTE (S x)} (lift x y) (LTESucc l),
      replace {p = LTE (S y)} (lift x y) (LTESucc r))
  where
    lift : (a, b : Nat) -> S (max a b) = max (S a) (S b)
    lift a b with (compareNat a b)
      _ | LT = Refl
      _ | EQ = Refl
      _ | GT = Refl

export
idExtent : (key : a -> Id space) -> (rows : List a) -> Bound space -> IdExtent key rows
idExtent key rows start = SizedIds (spanning key start rows) (snd (bounds start rows))
  where
    0 bounds : (end : Bound space) -> (xs : List a) ->
               (LTE end.size (spanning key end xs).size, All (\x => LT (key x).ordinal (spanning key end xs).size) xs)
    bounds end [] = (reflexive, [])
    bounds end (x :: xs) =
      let (prev, here) = maxBounds end.size (S (key x).ordinal)
          (later, rest) = bounds (widen end (key x)) xs
      in (transitive prev later, transitive here later :: rest)

-- An ordinal is stored as the length of the surviving prefix through
-- that element. Zero is the empty slot, including holes below the limit.
public export
record Survivors (0 s : Type) k a where
  constructor Kept
  ranks : STIdTable k s Nat
  newest : List a
  count : Nat
  0 measured : count = length newest

||| A width witness for the inventory bounds every scatter, regardless
||| of the subset selected. Only live rows advance the output ordinal.
export
rankLive : (key : a -> Id space) -> (rows : List a) -> IdExtent key rows ->
           (a -> ST s Bool) -> ST s (Survivors s (Id space) a)
rankLive key rows (SizedIds end covers) live = do
  slots <- newSTArray end.size Z
  scan slots rows covers [] 0 Refl
  where
    scan : STArray s end.size Nat -> (xs : List a) -> (0 within : All (\x => LT (key x).ordinal end.size) xs) ->
           (rev : List a) -> (n : Nat) -> (0 exact : n = length rev) -> ST s (Survivors s (Id space) a)
    scan slots [] _ rev n exact = pure (Kept (MkSTIdTable end.size slots) rev n exact)
    scan slots (x :: xs) (here :: rest) rev n exact = do
      True <- live x | False => scan slots xs rest rev n exact
      writeSTArray slots (key x).ordinal {ok = here} (S n)
      scan slots xs rest (x :: rev) (S n) (cong S exact)

decodeRank : Nat -> Maybe (Id space)
decodeRank Z = Nothing
decodeRank (S index) = Just (idAt index)

-- An old number is never a substitute for a missing edge in the new graph.
export
relocate : STIdTable (Id space) s Nat -> Id space -> ST s (Maybe (Id space))
relocate slots k = map (>>= decodeRank) (readIdTable slots k)

-- 3. STWorklist: sealed mode-indexed deduplicating worklist (STVec + STBitSet)

||| Closed, proven-injective ordinal universe for dense worklists.
public export
data SlotSpace : Type -> Type where
  NatSpace : SlotSpace Nat
  IdSpaceK : SlotSpace (Id space)

public export
slotOrd : SlotSpace k -> k -> Nat
slotOrd NatSpace n = n
slotOrd IdSpaceK u = u.ordinal

public export
slotKey : SlotSpace k -> Nat -> k
slotKey NatSpace n = n
slotKey IdSpaceK n = idAt n

public export
interface DenseExtent end k | end where
  denseSpace : SlotSpace k
  denseCap   : end -> Nat

public export
DenseExtent Nat Nat where
  denseSpace = NatSpace
  denseCap n = n

public export
DenseExtent (Bound space) (Id space) where
  denseSpace = IdSpaceK
  denseCap b = b.size

public export
data EnqueueResult = Enqueued | AlreadySeen | InvalidSlot

public export
Eq EnqueueResult where
  Enqueued    == Enqueued    = True
  AlreadySeen == AlreadySeen = True
  InvalidSlot == InvalidSlot = True
  _           == _           = False

||| Requeueing deduplicating worklist (for monotone fixpoints like `Perceus.drainDomainST`).
||| One-shot traversals use `visitOnceCheckedST` or `visitTwoOnceCheckedST`.
export
data STWorklist : Type -> (0 s : Type) -> Type where
  MkSTWorklist : (space : SlotSpace k) -> (cap : Nat) ->
                 (stack : STVec s k) -> (bits : STBitSet s) -> STWorklist k s

export newSTWorklist : DenseExtent e k => e -> ST s (STWorklist k s)
newSTWorklist {e} {k} bound = do
  let cap = denseCap {end = e} {k} bound
  stk <- newSTVec (min cap 64)
  bs <- newSTBitSet cap
  pure (MkSTWorklist (denseSpace {end = e} {k}) cap stk bs)

export worklistPending : STWorklist k s -> ST s Nat
worklistPending (MkSTWorklist _ _ stk _) = lenSTVec stk

export pushWorklist : STWorklist k s -> k -> ST s EnqueueResult
pushWorklist (MkSTWorklist sp cap stk bs) x =
  let ord = slotOrd sp x
  in ifST (ord >= cap) (pure InvalidSlot) $ do
       seen <- testBitST bs ord
       ifST seen (pure AlreadySeen) $ do
         setBitST bs ord
         ignore (pushSTVec stk x)
         pure Enqueued

export popWorklist : STWorklist k s -> ST s (Maybe k)
popWorklist (MkSTWorklist sp _ stk bs) = do
  mx <- popSTVec stk
  whenJustST mx (\x => clearBitST bs (slotOrd sp x))
  pure mx

||| Zero-copy sealed read-only view of a completed one-shot traversal.
||| Private constructor prevents any external mutation.
export
data VisitedView : Type -> (0 s : Type) -> Type where
  MkVisitedView : (space : SlotSpace k) -> (cap : Nat) -> (bits : STBitSet s) -> VisitedView k s

export
emptyVisitedView : DenseExtent e k => e -> ST s (VisitedView k s)
emptyVisitedView {e} {k} bound = do
  let cap = denseCap {end = e} {k} bound
  bs <- newSTBitSet cap
  pure (MkVisitedView (denseSpace {end = e} {k}) cap bs)

offerListChecked : SlotSpace k -> Nat -> STVec s k -> STBitSet s -> List k -> ST s (Maybe k)
offerListChecked _ _ _ _ [] = pure Nothing
offerListChecked sp cap stk bs (x :: xs) =
  let ord = slotOrd sp x
  in ifST (ord >= cap) (pure (Just x)) $ do
       seen <- testBitST bs ord
       unlessST seen $ do
         setBitST bs ord
         ignore (pushSTVec stk x)
       offerListChecked sp cap stk bs xs

||| Closed zero-escape one-shot traversal. Callbacks NEVER receive any queue,
||| pop, or seal handle; invalid slots abort immediately with `Left bad`.
export
visitOnceCheckedST : DenseExtent e k => e -> List k -> (k -> ST s (List k)) -> ST s (Either k (VisitedView k s))
visitOnceCheckedST {e} {k} bound roots step = do
  let sp  = denseSpace {end = e} {k}
      cap = denseCap {end = e} {k} bound
  stk <- newSTVec (min cap 64)
  bs  <- newSTBitSet cap
  Nothing <- offerListChecked sp cap stk bs roots | Just bad => pure (Left bad)
  go sp cap stk bs cap
  where
    go : SlotSpace k -> Nat -> STVec s k -> STBitSet s -> Nat -> ST s (Either k (VisitedView k s))
    go sp cap stk bs Z = pure (Right (MkVisitedView sp cap bs))
    go sp cap stk bs (S rem) = do
      Just x <- popSTVec stk | Nothing => pure (Right (MkVisitedView sp cap bs))
      ns <- step x
      Nothing <- offerListChecked sp cap stk bs ns | Just bad => pure (Left bad)
      go sp cap stk bs rem

||| Closed zero-escape joint two-frontier one-shot traversal (for A5 `Dce.idr`).
||| Both frontiers share one private tail-recursive loop; callbacks never hold a queue handle.
export
visitTwoOnceCheckedST : (DenseExtent e1 k1, DenseExtent e2 k2) =>
                        e1 -> e2 -> List k1 -> List k2 ->
                        (k1 -> ST s (List k1, List k2)) ->
                        (k2 -> ST s (List k1, List k2)) ->
                        ST s (Either (Either k1 k2) (VisitedView k1 s, VisitedView k2 s))
visitTwoOnceCheckedST {e1} {k1} {e2} {k2} b1 b2 roots1 roots2 step1 step2 = do
  let sp1  = denseSpace {end = e1} {k = k1}
      cap1 = denseCap {end = e1} {k = k1} b1
      sp2  = denseSpace {end = e2} {k = k2}
      cap2 = denseCap {end = e2} {k = k2} b2
  stk1 <- newSTVec (min cap1 64)
  bs1  <- newSTBitSet cap1
  stk2 <- newSTVec (min cap2 64)
  bs2  <- newSTBitSet cap2
  Nothing <- offerListChecked sp1 cap1 stk1 bs1 roots1 | Just bad1 => pure (Left (Left bad1))
  Nothing <- offerListChecked sp2 cap2 stk2 bs2 roots2 | Just bad2 => pure (Left (Right bad2))
  go sp1 cap1 stk1 bs1 sp2 cap2 stk2 bs2 (cap1 + cap2)
  where
    go : SlotSpace k1 -> Nat -> STVec s k1 -> STBitSet s ->
         SlotSpace k2 -> Nat -> STVec s k2 -> STBitSet s ->
         Nat -> ST s (Either (Either k1 k2) (VisitedView k1 s, VisitedView k2 s))
    go sp1 cap1 _ bs1 sp2 cap2 _ bs2 Z =
      pure (Right (MkVisitedView sp1 cap1 bs1, MkVisitedView sp2 cap2 bs2))
    go sp1 cap1 stk1 bs1 sp2 cap2 stk2 bs2 (S rem) = do
      stepRes <- case !(popSTVec stk2) of
        Just y  => Just <$> step2 y
        Nothing => case !(popSTVec stk1) of
          Just x  => Just <$> step1 x
          Nothing => pure Nothing
      case stepRes of
        Nothing => pure (Right (MkVisitedView sp1 cap1 bs1, MkVisitedView sp2 cap2 bs2))
        Just (ns1, ns2) => do
          Nothing <- offerListChecked sp1 cap1 stk1 bs1 ns1 | Just bad1 => pure (Left (Left bad1))
          Nothing <- offerListChecked sp2 cap2 stk2 bs2 ns2 | Just bad2 => pure (Left (Right bad2))
          go sp1 cap1 stk1 bs1 sp2 cap2 stk2 bs2 rem

export
memberVisited : VisitedView k s -> k -> ST s Bool
memberVisited (MkVisitedView sp cap bs) x =
  let ord = slotOrd sp x
  in ifST (ord < cap) (testBitST bs ord) (pure False)

-- 4. Iterative Tarjan SCC over dense vertex IDs
export
strongComponentsST : STIdTable Nat s (List Nat) -> ST s (List (List Nat))
strongComponentsST adjTbl@(MkSTIdTable nFns arr) = do
  totalEdges <- foldSTArray (\n, _, vs => n + length vs) 0 arr
  -- Each iteration consumes an edge or closes a vertex, plus one empty pop.
  let dfsFuel = S (nFns + totalEdges)
  disc      <- newSTIdTable nFns (the Nat 0)
  low       <- newSTIdTable nFns (the Nat 0)
  onStk     <- newSTBitSet nFns
  tarjanStk <- newSTVec (max 4 (min nFns 64))
  callStk   <- newSTVec (max 4 (min nFns 64))
  sccsVec   <- newSTVec (max 4 (min nFns 64))
  timerRef  <- newSTRef (the Nat 1)
  let discover : Nat -> ST s ()
      discover v = do
        tv <- readSTRef timerRef
        writeSTRef timerRef (S tv)
        writeIdTable disc v tv
        writeIdTable low  v tv
        setBitST onStk v
        ignore (pushSTVec tarjanStk v)
        nvs <- readIdTableOr adjTbl v []
        ignore (pushSTVec callStk (v, nvs))
  forRangeST 0 nFns (\start => do
    d0 <- readIdTableOr disc start 0
    whenST (d0 == 0) $ do
      discover start
      whileFuelST dfsFuel $ do
        mTop <- popSTVec callStk
        case mTop of
          Nothing => pure False
          Just (u, []) => do
            du <- readIdTableOr disc u 0
            lu <- readIdTableOr low  u 0
            whenST (lu == du) $ do
              compRef <- newSTRef (the (List Nat) [])
              whileFuelST (S nFns) $ do
                mW <- popSTVec tarjanStk
                case mW of
                  Nothing => pure False
                  Just w  => do
                    clearBitST onStk w
                    modifySTRef compRef (w ::)
                    pure (w /= u)
              comp <- readSTRef compRef
              ignore (pushSTVec sccsVec comp)
            mPar <- popSTVec callStk
            case mPar of
              Nothing => pure True
              Just (p, pRem) => do
                lp <- readIdTableOr low p 0
                whenST (lu < lp) (writeIdTable low p lu)
                ignore (pushSTVec callStk (p, pRem))
                pure True
          Just (u, v :: rest) => do
            ignore (pushSTVec callStk (u, rest))
            dv <- readIdTableOr disc v 0
            ifST (dv == 0)
              (discover v >> pure True)
              (do inS <- testBitST onStk v
                  whenST inS $ do
                    lu <- readIdTableOr low u 0
                    whenST (dv < lu) (writeIdTable low u dv)
                  pure True))
  toListSTVec sccsVec

||| The strong components of a graph whose vertices are ids, sink first.
export
idComponentsST : STIdTable (Id space) s (List (Id space)) -> ST s (List (List (Id space)))
idComponentsST edges = do
  numbers <- newSTIdTable (idTableCap edges) (the (List Nat) [])
  forRangeST 0 (idTableCap edges) (\i =>
    whenJustST !(readIdTable edges (idAt i)) (writeIdTable numbers i . map (.ordinal)))
  map (map (map idAt)) (strongComponentsST numbers)

-- 5. Single rank-2 ST edit transaction over one dense immutable `CheckedBody`.
--    Base rows are borrowed read-only; only mutated/added/deleted keys live in
--    sparse overlays. Unedited commits preserve the exact base `FnGraph`.

public export
record SparseDelta where
  constructor MkSparseDelta
  upsertedNodes   : List UOpNode
  deletedNodes    : List UOpId
  upsertedRegions : List RegionNode
  deletedRegions  : List RegionId
  txDirty         : Bool

public export
record Relocation where
  constructor MkRelocation
  nodeReloc   : List (UOpId, UOpId)
  regionReloc : List (RegionId, RegionId)

public export
record CommittedTx where
  constructor MkCommittedTx
  txGraph      : FnGraph
  txDelta      : SparseDelta
  txRelocation : Maybe Relocation

export
data BodyTx : (0 s : Type) -> (0 ph : Phase) -> (0 ds : Declarations) -> Type where
  MkBodyTx :
    (base       : CheckedBody ph ds) ->
    (nodePatch  : STMap UOpId s (Maybe UOpNode)) ->
    (rgnPatch   : STMap RegionId s (Maybe RegionNode)) ->
    (argPatch   : STMap UOpId s (Maybe (RegionId, BlockArg))) ->
    (nodeSupply : STRef s (Bound Definitions)) ->
    (rgnSupply  : STRef s (Bound Regions)) ->
    (dirty      : STRef s Bool) ->
    BodyTx s ph ds

||| Open a sparse rank-2 ST edit transaction over a verified `CheckedBody`.
||| Does not copy unchanged nodes or regions.
export
thawBodyST : CheckedBody ph ds -> ST s (BodyTx s ph ds)
thawBodyST cb = do
  let fg = checkedGraph cb
  np <- newSTTable emptyBound
  rp <- newSTTable emptyBound
  ap <- newSTTable emptyBound
  ns <- newSTRef (definitionCapacity fg)
  rs <- newSTRef (regionCapacity fg)
  df <- newSTRef False
  pure (MkBodyTx cb np rp ap ns rs df)

export
txBase : BodyTx s ph ds -> CheckedBody ph ds
txBase (MkBodyTx base _ _ _ _ _ _) = base

export
txNodeBoundST : BodyTx s ph ds -> ST s (Bound Definitions)
txNodeBoundST (MkBodyTx _ _ _ _ ns _ _) = readSTRef ns

export
txRgnBoundST : BodyTx s ph ds -> ST s (Bound Regions)
txRgnBoundST (MkBodyTx _ _ _ _ _ rs _) = readSTRef rs

export
txDirtyST : BodyTx s ph ds -> ST s Bool
txDirtyST (MkBodyTx _ _ _ _ _ _ df) = readSTRef df

export
txNodeST : BodyTx s ph ds -> UOpId -> ST s (Maybe UOpNode)
txNodeST (MkBodyTx base np _ _ _ _ _) u = do
  case !(lookupST np u) of
    Just entry => pure entry
    Nothing    => pure (bodyNode base u)

export
txRegionST : BodyTx s ph ds -> RegionId -> ST s (Maybe RegionNode)
txRegionST (MkBodyTx base _ rp _ _ _ _) r = do
  case !(lookupST rp r) of
    Just entry => pure entry
    Nothing    => pure (bodyRegion base r)

export
txDefST : BodyTx s ph ds -> UOpId -> ST s (Maybe Definition)
txDefST tx@(MkBodyTx base _ _ ap _ _ _) u = do
  case !(txNodeST tx u) of
    Just n  => pure (Just (Result n))
    Nothing => case !(lookupST ap u) of
      Just (Just (r, a)) => pure (Just (Argument r a))
      Just Nothing       => pure Nothing
      Nothing => case bodyDef base u of
        Just arg@(Argument r _) => do
          case !(txRegionST tx r) of
            Just _  => pure (Just arg)
            Nothing => pure Nothing
        _ => pure Nothing

export
txPutNodeST : BodyTx s ph ds -> UOpNode -> ST s ()
txPutNodeST (MkBodyTx _ np _ _ ns _ df) nd = do
  insertST np nd.nodeId (Just nd)
  modifySTRef ns (`widen` nd.nodeId)
  writeSTRef df True

export
txPutRegionST : BodyTx s ph ds -> RegionNode -> ST s ()
txPutRegionST tx@(MkBodyTx _ _ rp ap ns rs df) rn = do
  whenJustST !(txRegionST tx rn.rgnId) (\old =>
    forEachST old.args (\a => insertST ap a.argId Nothing))
  insertST rp rn.rgnId (Just rn)
  modifySTRef rs (`widen` rn.rgnId)
  forEachST rn.args (\a => do
    insertST ap a.argId (Just (rn.rgnId, a))
    modifySTRef ns (`widen` a.argId))
  writeSTRef df True

export
txDeleteNodeST : BodyTx s ph ds -> UOpId -> ST s ()
txDeleteNodeST (MkBodyTx _ np _ _ _ _ df) u = do
  insertST np u Nothing
  writeSTRef df True

export
txDeleteRegionST : BodyTx s ph ds -> RegionId -> ST s ()
txDeleteRegionST tx@(MkBodyTx _ _ rp ap _ _ df) r = do
  whenJustST !(txRegionST tx r) (\old =>
    forEachST old.args (\a => insertST ap a.argId Nothing))
  insertST rp r Nothing
  writeSTRef df True

export
txFreshNodeST : BodyTx s ph ds -> ST s UOpId
txFreshNodeST (MkBodyTx _ _ _ _ ns _ df) = do
  writeSTRef df True
  allotST ns

export
txFreshRegionST : BodyTx s ph ds -> ST s RegionId
txFreshRegionST (MkBodyTx _ _ _ _ _ rs df) = do
  writeSTRef df True
  allotST rs

export
txSubtreeST : BodyTx s ph ds -> RegionId -> ST s (Maybe SubtreeSpan)
txSubtreeST (MkBodyTx base _ _ _ _ _ _) r = pure (bodySubtreeSpan base r)

export
txFoldNodesST : BodyTx s ph ds -> a -> (a -> UOpNode -> a) -> ST s a
txFoldNodesST (MkBodyTx base np _ _ _ _ _) init step = do
  accRef <- newSTRef init
  forEachST (checkedGraph base).nodes (\row => do
    case !(lookupST np row.nodeId) of
      Just (Just n) => modifySTRef accRef (\st => step st n)
      Just Nothing  => pure ()
      Nothing       => modifySTRef accRef (\st => step st row))
  acc <- readSTRef accRef
  foldIdMap (\st, k, mv => case mv of
    Just n  => if isNothing (bodyNode base k) then step st n else st
    Nothing => st) acc np

export
txLiveNodesST : BodyTx s ph ds -> ST s (List UOpNode)
txLiveNodesST tx = reverse <$> txFoldNodesST tx [] (\acc, n => n :: acc)

partitionPatch : STMap (Id space) s (Maybe a) -> ST s (List (Id space, a), List (Id space))
partitionPatch m = do
  (ups, dels) <- foldIdMap (\acc, k, mv => case mv of
    Just v  => ((k, v) :: fst acc, snd acc)
    Nothing => (fst acc, k :: snd acc)) ([], []) m
  pure (reverse ups, reverse dels)

mergeRows : Key k => (a -> k) -> (k -> Bool) -> List a -> STMap k s (Maybe a) ->
            List (k, a) -> ST s (List a)
mergeRows key isBase base patch upserts = do
  kept <- mapReverseST (\row => do
    let k = key row
    case !(lookupST patch k) of
      Just (Just newRow) => pure (Just newRow)
      Just Nothing       => pure Nothing
      Nothing            => pure (Just row)) base
  let added = map snd (filter (\(k, _) => not (isBase k)) upserts)
  pure (catMaybes (reverse kept) ++ added)

||| Materialize the transaction's `FnGraph` and `SparseDelta`.
||| Clean transactions return the original immutable graph with zero rebuild.
export
commitTxST : BodyTx s ph ds -> ST s CommittedTx
commitTxST (MkBodyTx base np rp _ _ _ df) = do
  let fg = checkedGraph base
  isDirty <- readSTRef df
  ifST (not isDirty)
    (pure (MkCommittedTx fg (MkSparseDelta [] [] [] [] False) Nothing))
    (do (upNodes, delNodes) <- partitionPatch np
        (upRgns, delRgns)   <- partitionPatch rp
        nodes <- mergeRows (.nodeId) (isJust . bodyNode base) fg.nodes np upNodes
        rgns  <- mergeRows (.rgnId) (isJust . bodyRegion base) fg.regions rp upRgns
        let fg' = { nodes := nodes, regions := rgns } fg
            delta = MkSparseDelta (map snd upNodes) delNodes (map snd upRgns) delRgns True
        pure (MkCommittedTx fg' delta Nothing))

export
txReverseUsesST : BodyTx s ph ds -> ST s ReverseUses
txReverseUsesST tx@(MkBodyTx base _ _ _ _ _ df) = do
  isDirty <- readSTRef df
  ifST isDirty
    (do com <- commitTxST tx
        pure (buildReverseUses com.txGraph.nodes))
    (pure (bodyReverseUses base))

remapInstrRegionsST : (RegionId -> ST s RegionId) -> Instruction -> ST s Instruction
remapInstrRegionsST ren (InstSwitch arms defR) = do
  arms' <- mapListST (\(k, r) => do r' <- ren r; pure (k, r')) arms
  def' <- ren defR
  pure (InstSwitch arms' def')
remapInstrRegionsST ren (InstLambda cid r)    = map (InstLambda cid) (ren r)
remapInstrRegionsST ren (InstMemoDelay caf r) = map (InstMemoDelay caf) (ren r)
remapInstrRegionsST ren (InstArrayBuild rk r) = map (InstArrayBuild rk) (ren r)
remapInstrRegionsST ren (InstRange ax r)      = map (InstRange ax) (ren r)
remapInstrRegionsST ren (InstReduce st fc r)  = map (InstReduce st fc) (ren r)
remapInstrRegionsST ren (InstArrayUpdate r)   = map InstArrayUpdate (ren r)
remapInstrRegionsST ren (InstJump r)          = map InstJump (ren r)
remapInstrRegionsST _   other                 = pure other

||| Commit and compact surviving node and region IDs densely from `0`,
||| recording the explicit `Relocation` mapping old IDs to compacted IDs.
export
compactTxST : BodyTx s ph ds -> ST s CommittedTx
compactTxST tx = do
  com <- commitTxST tx
  let fg = com.txGraph
      allDefIds = concatMap (\r => map (.argId) r.args) fg.regions ++ map (.nodeId) fg.nodes
      defPairs  = map (\(i, u) => (u, idAt i)) (indexFrom 0 allDefIds)
      rgnPairs  = map (\(i, r) => (r.rgnId, idAt i)) (indexFrom 0 fg.regions)
  nMap <- fromListNatMap (definitionCapacity fg) defPairs
  rMap <- fromListNatMap (regionCapacity fg) rgnPairs
  let renNode : UOpId -> ST s UOpId
      renNode u = map (fromMaybe u) (lookupST nMap u)
      renRgn : RegionId -> ST s RegionId
      renRgn r = map (fromMaybe r) (lookupST rMap r)
  nodes' <- mapListST (\n => do
    nid <- renNode n.nodeId
    hid <- renRgn n.home
    src <- mapListST renNode n.src
    instr' <- remapInstrRegionsST renRgn n.instr
    pure ({ nodeId := nid, home := hid, src := src, instr := instr' } n)) fg.nodes
  rgns' <- mapListST (\r => do
    rid <- renRgn r.rgnId
    par <- case r.parent of
             Nothing => pure Nothing
             Just p  => map Just (renRgn p)
    args' <- mapListST (\a => do aid <- renNode a.argId; pure ({ argId := aid } a)) r.args
    decls' <- mapListST (\(off, d) => do d' <- renRgn d; pure (off, d')) r.decls
    stmts' <- mapListST renNode r.stmts
    term' <- renNode r.term
    pure ({ rgnId := rid, parent := par, args := args', decls := decls', stmts := stmts', term := term' } r)) fg.regions
  root' <- renRgn fg.root
  let fg' = { root := root', nodes := nodes', regions := rgns' } fg
  pure (MkCommittedTx fg' com.txDelta (Just (MkRelocation defPairs rgnPairs)))
