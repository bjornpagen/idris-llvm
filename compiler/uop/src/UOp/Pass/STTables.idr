-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Flat O(1) mutable compiler data structures in rank-2 `Linear.ST`:
||| `STMap` (growable dense map), `STSet`, `STIdTable` (fixed `[0, cap)` array),
||| `STWorklist` (mode-indexed dedup worklist), and `STUnionFind` (path-halving DSU).
module UOp.Pass.STTables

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

-- An ordinal always names a position in one specific source inventory.
public export
data SuffixAt : List a -> Nat -> List a -> Type where
  Start : SuffixAt fs 0 fs
  Next : SuffixAt fs i (f :: xs) -> SuffixAt fs (S i) xs

export
0 uniqueSuffix : {0 xs, ys : List a} -> SuffixAt fs i xs -> SuffixAt fs i ys -> xs = ys
uniqueSuffix Start Start = Refl
uniqueSuffix (Next l) (Next r) = tails (uniqueSuffix l r)
  where
    tails : {0 xs, ys : List a} -> x :: xs = y :: ys -> xs = ys
    tails Refl = Refl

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

-- If each successful lookup supplies the original value, simultaneous
-- substitution preserves the entire operand vector, including repeats.
-- This is the actual partial traversal used for cloning and projection.
0 mapBack : (f : UOpId -> a) -> (ys, acc : List UOpId) ->
            map f (reverseOnto ys acc) = reverseOnto (map f ys) (map f acc)
mapBack f ys [] = Refl
mapBack f ys (x :: xs) = mapBack f (x :: ys) xs

export
0 projectionReads : (resolveId : UOpId -> Maybe UOpId) -> (oldValue, newValue : UOpId -> a) ->
                    (pays : (u, v : UOpId) -> resolveId u = Just v -> newValue v = oldValue u) ->
                    (n : UOpNode) -> (moved : Remap n.src) ->
                    remapSrcM resolveId n.src = Just moved ->
                    map newValue (withNodeSrc n moved).src = map oldValue n.src
projectionReads resolveId oldValue newValue pays n moved ok =
  consume n.src [] (plusZeroRightNeutral (length n.src)) moved ok
  where
    0 consume : (us, acc : List UOpId) ->
                (count : length us + length acc = length n.src) -> (r : Remap n.src) ->
                renameOnto resolveId us acc count = Just r ->
                map newValue (withNodeSrc n r).src = reverseOnto (map oldValue us) (map newValue acc)
    consume [] acc count _ Refl = mapBack newValue [] acc
    consume (u :: us) acc count r done with (resolveId u) proof found
      consume (u :: us) acc count r Refl | Nothing impossible
      _ | Just v =
        rewrite sym (pays u v found) in
        consume us (v :: acc) (trans (sym (plusSuccRightSucc (length us) (length acc))) count) r done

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
export clearNatMap : STMap k s a -> ST s ();                       clearNatMap = clearST

export toListNatMap : STNatMap s a -> ST s (List (Nat, a))
toListNatMap (Slots t) = toListST t

export foldNatMap : (acc -> Nat -> a -> acc) -> acc -> STNatMap s a -> ST s acc
foldNatMap f z (Slots t) = foldST f z t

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
  forEachST kvs (\(k, v) => insertNatMap m k v)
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

export foldIdTable : (acc -> Nat -> a -> acc) -> acc -> STIdTable Nat s a -> ST s acc
foldIdTable f z (MkSTIdTable _ arr) = foldSTArray f z arr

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

export
0 rankStep : (x : a) -> (rev : List a) -> (n : Nat) -> n = length rev ->
             (decodeRank (S n) = Just (idAt (length rev)), reverse (x :: rev) = reverse rev ++ [x])
rankStep x rev _ exact = (cong (Just . idAt) exact, sym (revAppend [x] rev))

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

export
0 slotOrdInjective : (sp : SlotSpace k) -> {a, b : k} -> slotOrd sp a = slotOrd sp b -> a = b
slotOrdInjective NatSpace eq = eq
slotOrdInjective IdSpaceK eq = ordinalInjective eq

export
0 slotKeyOrd : (sp : SlotSpace k) -> (x : k) -> slotKey sp (slotOrd sp x) = x
slotKeyOrd NatSpace _ = Refl
slotKeyOrd IdSpaceK _ = ordinalInjective Refl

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
data EnqueueResult = Enqueued | AlreadySeen | InvalidSlot | SealedQueue

public export
Eq EnqueueResult where
  Enqueued    == Enqueued    = True
  AlreadySeen == AlreadySeen = True
  InvalidSlot == InvalidSlot = True
  SealedQueue == SealedQueue = True
  _           == _           = False

||| `Requeue` clears membership on pop (fixpoints); `VisitOnce` charges each
||| first insertion against `unseen` and seals permanently on `sealVisited` /
||| `drainVisitOnce` / `drainToVisited` (no mutable bitset projection escapes).
public export
data WorkMode = Requeue | VisitOnce

data WorkState : WorkMode -> (0 s : Type) -> Type where
  OnceState    : (unseen : STRef s Nat) -> (closed : STRef s Bool) -> WorkState VisitOnce s
  RequeueState : WorkState Requeue s

export
data STWorklist : Type -> (0 s : Type) -> (0 m : WorkMode) -> Type where
  MkSTWorklist : (space : SlotSpace k) -> (cap : Nat) ->
                 (stack : STVec s k) -> (bits : STBitSet s) ->
                 WorkState m s -> STWorklist k s m

export newSTWorklist : DenseExtent e k => e -> ST s (STWorklist k s Requeue)
newSTWorklist {e} {k} bound = do
  let cap = denseCap {end = e} {k} bound
  stk <- newSTVec (min cap 64)
  bs <- newSTBitSet cap
  pure (MkSTWorklist (denseSpace {end = e} {k}) cap stk bs RequeueState)

export newVisitWorklist : DenseExtent e k => e -> ST s (STWorklist k s VisitOnce)
newVisitWorklist {e} {k} bound = do
  let cap = denseCap {end = e} {k} bound
  stk <- newSTVec (min cap 64)
  bs <- newSTBitSet cap
  unseen <- newSTRef cap
  closed <- newSTRef False
  pure (MkSTWorklist (denseSpace {end = e} {k}) cap stk bs (OnceState unseen closed))

export worklistCap : STWorklist k s m -> Nat
worklistCap (MkSTWorklist _ cap _ _ _) = cap

export worklistOrdinal : STWorklist k s m -> k -> Nat
worklistOrdinal (MkSTWorklist sp _ _ _ _) = slotOrd sp

export worklistPending : STWorklist k s m -> ST s Nat
worklistPending (MkSTWorklist _ _ stk _ _) = lenSTVec stk

export worklistUnseen : STWorklist k s VisitOnce -> ST s Nat
worklistUnseen (MkSTWorklist _ _ _ _ (OnceState unseen _)) = readSTRef unseen

export worklistSealed : STWorklist k s VisitOnce -> ST s Bool
worklistSealed (MkSTWorklist _ _ _ _ (OnceState _ closed)) = readSTRef closed

export pushWorklist : STWorklist k s m -> k -> ST s EnqueueResult
pushWorklist (MkSTWorklist sp cap stk bs st) x =
  let ord = slotOrd sp x
  in case st of
       OnceState unseen closed => do
         False <- readSTRef closed | True => pure SealedQueue
         ifST (ord >= cap) (pure InvalidSlot) $ do
           seen <- testBitST bs ord
           ifST seen (pure AlreadySeen) $ do
             S rem <- readSTRef unseen | Z => pure InvalidSlot
             writeSTRef unseen rem
             setBitST bs ord
             ignore (pushSTVec stk x)
             pure Enqueued
       RequeueState =>
         ifST (ord >= cap) (pure InvalidSlot) $ do
           seen <- testBitST bs ord
           ifST seen (pure AlreadySeen) $ do
             setBitST bs ord
             ignore (pushSTVec stk x)
             pure Enqueued

export enqueueIn : (wl : STWorklist k s VisitOnce) -> (x : k) ->
                   (0 inBounds : LT (worklistOrdinal wl x) (worklistCap wl)) -> ST s EnqueueResult
enqueueIn wl x _ = pushWorklist wl x

export pushAllChecked : STWorklist k s m -> List k -> ST s (Maybe (k, EnqueueResult))
pushAllChecked _ [] = pure Nothing
pushAllChecked wl (x :: xs) = case !(pushWorklist wl x) of
  InvalidSlot => pure (Just (x, InvalidSlot))
  SealedQueue => pure (Just (x, SealedQueue))
  _           => pushAllChecked wl xs

export pushAllWorklist : STWorklist k s m -> List k -> ST s ()
pushAllWorklist wl xs = forEachST xs (\x => ignore (pushWorklist wl x))

export popWorklist : STWorklist k s Requeue -> ST s (Maybe k)
popWorklist (MkSTWorklist sp _ stk bs RequeueState) = do
  mx <- popSTVec stk
  whenJustST mx (\x => clearBitST bs (slotOrd sp x))
  pure mx

export popVisitOnce : STWorklist k s VisitOnce -> ST s (Maybe k)
popVisitOnce (MkSTWorklist _ _ stk _ (OnceState _ closed)) = do
  True <- readSTRef closed | False => popSTVec stk
  pure Nothing

export isVisited : STWorklist k s VisitOnce -> k -> ST s Bool
isVisited (MkSTWorklist sp cap _ bs _) x =
  let ord = slotOrd sp x
  in ifST (ord < cap) (testBitST bs ord) (pure False)

||| Drains every reachable item in a direct tail-recursive loop bounded by `cap`
||| and seals the queue on exit so no post-drain mutation is possible.
export drainVisitOnce : STWorklist k s VisitOnce -> (k -> ST s ()) -> ST s ()
drainVisitOnce (MkSTWorklist _ cap stk _ (OnceState _ closed)) f = go cap
  where
    go : Nat -> ST s ()
    go Z = writeSTRef closed True
    go (S rem) = do
      False <- readSTRef closed | True => pure ()
      Just x <- popSTVec stk | Nothing => writeSTRef closed True
      f x
      go rem

||| Zero-copy sealed read-only view of a `VisitOnce` visited set.
||| Private constructor and queue sealing prevent any post-seal mutation.
export
data VisitedView : Type -> (0 s : Type) -> Type where
  MkVisitedView : (space : SlotSpace k) -> (cap : Nat) -> (bits : STBitSet s) -> VisitedView k s

export
sealVisited : STWorklist k s VisitOnce -> ST s (VisitedView k s)
sealVisited (MkSTWorklist sp cap _ bs (OnceState _ closed)) = do
  writeSTRef closed True
  pure (MkVisitedView sp cap bs)

export
drainToVisited : STWorklist k s VisitOnce -> (k -> ST s ()) -> ST s (VisitedView k s)
drainToVisited wl f = drainVisitOnce wl f >> sealVisited wl

export
memberVisited : VisitedView k s -> k -> ST s Bool
memberVisited (MkVisitedView sp cap bs) x =
  let ord = slotOrd sp x
  in ifST (ord < cap) (testBitST bs ord) (pure False)

export
forEachVisited : VisitedView k s -> (k -> ST s ()) -> ST s ()
forEachVisited (MkVisitedView sp _ bs) f = forEachBitST bs (f . slotKey sp)

export
foldVisited : (acc -> k -> ST s acc) -> acc -> VisitedView k s -> ST s acc
foldVisited step z (MkVisitedView sp _ bs) = do
  accRef <- newSTRef z
  forEachBitST bs (\i => do a <- readSTRef accRef; writeSTRef accRef !(step a (slotKey sp i)))
  readSTRef accRef

-- 4. STUnionFind: flat negative-size + path-halving DSU (zero-alloc find)

||| Roots store `-(classSize)` (< 0); non-roots store parent index (>= 0).
export
data STUnionFind : (0 s : Type) -> Type where
  MkSTUnionFind : (cap : Nat) -> (parent : STArray s cap Int) ->
                  (cur : STRef s Nat) -> STUnionFind s

readParent : STUnionFind s -> Nat -> ST s Int
readParent (MkSTUnionFind _ arr _) i = do mv <- readSTArrayNat arr i; pure (fromMaybe (-1) mv)

export newSTUnionFind : (cap : Nat) -> ST s (STUnionFind s)
newSTUnionFind cap = do
  arr <- newSTArray cap (the Int (-1)); cur <- newSTRef (the Nat 0)
  pure (MkSTUnionFind cap arr cur)

export findUF : STUnionFind s -> Nat -> ST s Nat
findUF uf@(MkSTUnionFind cap arr curRef) x =
  ifST (x < cap)
    (do writeSTRef curRef x
        whileFuelST cap (do
          c <- readSTRef curRef; p <- readParent uf c
          ifST (p < 0) (pure False)
            (do let pn : Nat = cast p
                gp <- readParent uf pn
                ifST (gp < 0) (do writeSTRef curRef pn; pure False)
                  (do writeSTArrayNat arr c gp; writeSTRef curRef (cast gp); pure True)))
        readSTRef curRef)
    (pure x)

export unionUF : STUnionFind s -> Nat -> Nat -> ST s Bool
unionUF uf@(MkSTUnionFind cap arr _) x y =
  ifST (x < cap && y < cap)
    (do rx <- findUF uf x; ry <- findUF uf y
        ifST (rx == ry) (pure False)
          (do sx <- readParent uf rx; sy <- readParent uf ry
              let merged = sx + sy
              ifST (sx <= sy)
                (do writeSTArrayNat arr rx merged; writeSTArrayNat arr ry (cast rx))
                (do writeSTArrayNat arr ry merged; writeSTArrayNat arr rx (cast ry))
              pure True))
    (pure False)

||| Iterative Tarjan over dense vertex IDs. Components are returned sink first.
export
strongComponentsST : STIdTable Nat s (List Nat) -> ST s (List (List Nat))
strongComponentsST adjTbl = do
  let nFns = idTableCap adjTbl
  totalEdges <- foldIdTable (\n, _, vs => n + length vs) 0 adjTbl
  -- Each iteration consumes an edge or closes a vertex, plus one empty pop.
  let dfsFuel = S (nFns + totalEdges)
  disc      <- newSTIdTable nFns (the Nat 0)
  low       <- newSTIdTable nFns (the Nat 0)
  onStk     <- newSTBitSet nFns
  tarjanStk <- newSTVec (max 4 (min nFns 64))
  callStk   <- newSTVec (max 4 (min nFns 64))
  sccsVec   <- newSTVec (max 4 (min nFns 64))
  timerRef  <- newSTRef (the Nat 1)
  forRangeST 0 nFns (\start => do
    d0 <- readIdTableOr disc start 0
    whenST (d0 == 0) $ do
      t0 <- readSTRef timerRef
      writeSTRef timerRef (S t0)
      writeIdTable disc start t0
      writeIdTable low  start t0
      setBitST onStk start
      _ <- pushSTVec tarjanStk start
      ns0 <- readIdTableOr adjTbl start []
      _ <- pushSTVec callStk (start, ns0)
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
              _ <- pushSTVec sccsVec comp
              pure ()
            mPar <- popSTVec callStk
            case mPar of
              Nothing => pure True
              Just (p, pRem) => do
                lp <- readIdTableOr low p 0
                whenST (lu < lp) (writeIdTable low p lu)
                _ <- pushSTVec callStk (p, pRem)
                pure True
          Just (u, v :: rest) => do
            _ <- pushSTVec callStk (u, rest)
            dv <- readIdTableOr disc v 0
            ifST (dv == 0)
              (do tv <- readSTRef timerRef
                  writeSTRef timerRef (S tv)
                  writeIdTable disc v tv
                  writeIdTable low  v tv
                  setBitST onStk v
                  _ <- pushSTVec tarjanStk v
                  nvs <- readIdTableOr adjTbl v []
                  _ <- pushSTVec callStk (v, nvs)
                  pure True)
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
