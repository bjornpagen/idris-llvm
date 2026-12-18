-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Flat O(1) mutable compiler data structures in rank-2 `Linear.ST`:
||| `STNatMap` (growable dense `Nat` map), `STIdTable` (fixed `[0, cap)` array),
||| `STWorklist` (mode-indexed dedup worklist), and `STUnionFind` (path-halving DSU).
module UOp.Pass.STTables

import Data.List
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Linear.ST
import UOp.Arena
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

-- 1. STNatMap: growable dense Nat -> a slot map (zero-wrapper alias over STTable)

public export STNatMap : (0 s : Type) -> Type -> Type
STNatMap s a = STTable s a

export newSTNatMap : Nat -> ST s (STNatMap s a);            newSTNatMap = newSTTable
export lookupNatMap : STNatMap s a -> Nat -> ST s (Maybe a); lookupNatMap = lookupST
export insertNatMap : STNatMap s a -> Nat -> a -> ST s ();   insertNatMap = insertST
export deleteNatMap : STNatMap s a -> Nat -> ST s ();        deleteNatMap = deleteST
export containsNatMap : STNatMap s a -> Nat -> ST s Bool;    containsNatMap = containsST
export modifyNatMap : STNatMap s a -> Nat -> (Maybe a -> Maybe a) -> ST s (); modifyNatMap = modifyST
export clearNatMap : STNatMap s a -> ST s ();                clearNatMap = clearST
export toListNatMap : STNatMap s a -> ST s (List (Nat, a));  toListNatMap = toListST
export foldNatMap : (acc -> Nat -> a -> acc) -> acc -> STNatMap s a -> ST s acc; foldNatMap = foldST

export lookupNatMapOr : STNatMap s a -> Nat -> a -> ST s a
lookupNatMapOr t k def = do mv <- lookupST t k; pure (fromMaybe def mv)

export consNatMap : STNatMap s (List a) -> Nat -> a -> ST s ()
consNatMap t k x = modifyST t k (\cur => Just (x :: fromMaybe [] cur))

export valuesNatMap : STNatMap s a -> ST s (List a)
valuesNatMap t = do rev <- foldST (\acc, _, v => v :: acc) [] t; pure (reverse rev)

export fromListNatMap : Nat -> List (Nat, a) -> ST s (STNatMap s a)
fromListNatMap initCap kvs = do
  m <- newSTNatMap initCap
  forEachST kvs (\(k, v) => insertNatMap m k v)
  pure m

export
argumentTableST : Nat -> List RegionNode -> ST s (STNatMap s BlockArg)
argumentTableST cap regions = do
  args <- newSTTable cap
  forEachST regions (\r => forEachST r.args (\a => insertST args a.argId a))
  pure args

export
lookupValueTyST : STNatMap s UOpNode -> STNatMap s BlockArg -> UOpId -> ST s (Maybe Ty)
lookupValueTyST ns args u = do
  Just n <- lookupST ns u | Nothing => map (map argTy) (lookupST args u)
  pure (Just n.ty)

export
definitionTableST : FnGraph -> ST s (STNatMap s Definition)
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
data STIdTable : (0 s : Type) -> Type -> Type where
  MkSTIdTable : (cap : Nat) -> (arr : STArray s cap a) -> STIdTable s a

export newSTIdTable : (cap : Nat) -> a -> ST s (STIdTable s a)
newSTIdTable cap initVal = do a <- newSTArray cap initVal; pure (MkSTIdTable cap a)

export idTableCap : STIdTable s a -> Nat
idTableCap (MkSTIdTable cap _) = cap

export readIdTable : STIdTable s a -> Nat -> ST s (Maybe a)
readIdTable (MkSTIdTable _ arr) = readSTArrayNat arr

export readIdTableOr : STIdTable s a -> Nat -> a -> ST s a
readIdTableOr (MkSTIdTable _ arr) i def = do mv <- readSTArrayNat arr i; pure (fromMaybe def mv)

export writeIdTable : STIdTable s a -> Nat -> a -> ST s ()
writeIdTable (MkSTIdTable _ arr) = writeSTArrayNat arr

export modifyIdTable : STIdTable s a -> Nat -> (a -> a) -> ST s ()
modifyIdTable (MkSTIdTable _ arr) = modifySTArrayNat arr

export foldIdTable : (acc -> Nat -> a -> acc) -> acc -> STIdTable s a -> ST s acc
foldIdTable f z (MkSTIdTable _ arr) = foldSTArray f z arr

export fromPairsIdTable : (cap : Nat) -> a -> List (Nat, a) -> ST s (STIdTable s a)
fromPairsIdTable cap def kvs = do
  tbl <- newSTIdTable cap def
  forEachST kvs (\(k, v) => writeIdTable tbl k v)
  pure tbl

-- The same extent that sizes the visited set bounds every scatter key.
-- Its evidence is computed at quantity zero, including for sparse rows.
public export
record IdExtent (0 key : a -> Nat) (0 rows : List a) where
  constructor SizedIds
  extent : Nat
  0 covers : All (\x => LT (key x) extent) rows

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
idExtent : (key : a -> Nat) -> (rows : List a) -> Nat -> IdExtent key rows
idExtent key rows start = SizedIds (width start rows) (snd (bounds start rows))
  where
    width : Nat -> List a -> Nat
    width = foldl (\n, x => max n (S (key x)))

    0 bounds : (n : Nat) -> (xs : List a) ->
               (LTE n (width n xs), All (\x => LT (key x) (width n xs)) xs)
    bounds n [] = (reflexive, [])
    bounds n (x :: xs) =
      let (prev, here) = maxBounds n (S (key x))
          (later, rest) = bounds (max n (S (key x))) xs
      in (transitive prev later, transitive here later :: rest)

-- An ordinal is stored as the length of the surviving prefix through
-- that element. Zero is the empty slot, including holes below the limit.
public export
record Survivors (0 s : Type) a where
  constructor Kept
  ranks : STIdTable s Nat
  newest : List a
  count : Nat
  0 measured : count = length newest

||| A width witness for the inventory bounds every scatter, regardless
||| of the subset selected. Only live rows advance the output ordinal.
export
rankLive : (key : a -> Nat) -> (rows : List a) -> IdExtent key rows ->
           (a -> ST s Bool) -> ST s (Survivors s a)
rankLive key rows (SizedIds widthN covers) live = do
  slots <- newSTArray widthN Z
  scan slots rows covers [] 0 Refl
  where
    scan : STArray s widthN Nat -> (xs : List a) -> (0 within : All (\x => LT (key x) widthN) xs) ->
           (rev : List a) -> (n : Nat) -> (0 exact : n = length rev) -> ST s (Survivors s a)
    scan slots [] _ rev n exact = pure (Kept (MkSTIdTable widthN slots) rev n exact)
    scan slots (x :: xs) (here :: rest) rev n exact = do
      True <- live x | False => scan slots xs rest rev n exact
      writeSTArray slots (key x) {ok = here} (S n)
      scan slots xs rest (x :: rev) (S n) (cong S exact)

decodeRank : Nat -> Maybe Nat
decodeRank Z = Nothing
decodeRank (S index) = Just index

export
0 rankStep : (x : a) -> (rev : List a) -> (n : Nat) -> n = length rev ->
             (decodeRank (S n) = Just (length rev), reverse (x :: rev) = reverse rev ++ [x])
rankStep x rev _ exact = (cong Just exact, sym (revAppend [x] rev))

-- An old number is never a substitute for a missing edge in the new graph.
export
relocate : STIdTable s Nat -> Nat -> ST s (Maybe Nat)
relocate slots k = map decodeRank (readIdTableOr slots k 0)

-- 3. STWorklist: mode-indexed deduplicating worklist (STVec + STBitSet)

||| `Requeue` clears membership on pop (fixpoints); `VisitOnce` retains bits so
||| the bitset is the exact reachability visited set.
public export
data WorkMode = Requeue | VisitOnce

export
data STWorklist : (0 s : Type) -> (0 m : WorkMode) -> Type where
  MkSTWorklist : (cap : Nat) -> (stack : STVec s Nat) -> (bits : STBitSet s) -> STWorklist s m

newWorklistAny : (cap : Nat) -> ST s (STWorklist s m)
newWorklistAny cap = do
  stk <- newSTVec (min cap 64); bs <- newSTBitSet cap; pure (MkSTWorklist cap stk bs)

export newSTWorklist : (cap : Nat) -> ST s (STWorklist s Requeue)
newSTWorklist = newWorklistAny

export newVisitWorklist : (cap : Nat) -> ST s (STWorklist s VisitOnce)
newVisitWorklist = newWorklistAny

export worklistCap : STWorklist s m -> Nat
worklistCap (MkSTWorklist cap _ _) = cap

export pushWorklist : STWorklist s m -> Nat -> ST s Bool
pushWorklist (MkSTWorklist cap stk bs) x =
  ifST (x < cap)
    (do seen <- testBitST bs x
        ifST seen (pure False) (do setBitST bs x; _ <- pushSTVec stk x; pure True))
    (pure False)

export pushAllWorklist : STWorklist s m -> List Nat -> ST s ()
pushAllWorklist wl xs = forEachST xs (\x => do _ <- pushWorklist wl x; pure ())

export popWorklist : STWorklist s Requeue -> ST s (Maybe Nat)
popWorklist (MkSTWorklist _ stk bs) = do
  mx <- popSTVec stk; whenJustST mx (\x => clearBitST bs x); pure mx

export popVisitOnce : STWorklist s VisitOnce -> ST s (Maybe Nat)
popVisitOnce (MkSTWorklist _ stk _) = popSTVec stk

export isQueued : STWorklist s Requeue -> Nat -> ST s Bool
isQueued (MkSTWorklist _ _ bs) = testBitST bs

export isVisited : STWorklist s VisitOnce -> Nat -> ST s Bool
isVisited (MkSTWorklist _ _ bs) = testBitST bs

export visitedSet : STWorklist s VisitOnce -> STBitSet s
visitedSet (MkSTWorklist _ _ bs) = bs

export worklistLen : STWorklist s m -> ST s Nat
worklistLen (MkSTWorklist _ stk _) = lenSTVec stk

export worklistEmpty : STWorklist s m -> ST s Bool
worklistEmpty wl = do n <- worklistLen wl; pure (n == 0)

export clearWorklist : STWorklist s m -> ST s ()
clearWorklist (MkSTWorklist _ stk bs) = do clearSTVec stk; clearAllST bs

export drainWorklist : (maxSteps : Nat) -> STWorklist s Requeue -> (Nat -> ST s ()) -> ST s ()
drainWorklist maxSteps wl f =
  whileFuelST maxSteps (do mx <- popWorklist wl; whenJustST mx f; pure (isJust mx))

||| Drains every reachable item: `cap` is an exact upper bound for `VisitOnce`.
export drainVisitOnce : STWorklist s VisitOnce -> (Nat -> ST s ()) -> ST s ()
drainVisitOnce wl@(MkSTWorklist cap _ _) f =
  whileFuelST cap (do mx <- popVisitOnce wl; whenJustST mx f; pure (isJust mx))

-- 4. STUnionFind: flat negative-size + path-halving DSU (zero-alloc find)

||| Roots store `-(classSize)` (< 0); non-roots store parent index (>= 0).
export
data STUnionFind : (0 s : Type) -> Type where
  MkSTUnionFind : (cap : Nat) -> (parent : STArray s cap Int) ->
                  (comps : STRef s Nat) -> (cur : STRef s Nat) -> STUnionFind s

readParent : STUnionFind s -> Nat -> ST s Int
readParent (MkSTUnionFind _ arr _ _) i = do mv <- readSTArrayNat arr i; pure (fromMaybe (-1) mv)

export newSTUnionFind : (cap : Nat) -> ST s (STUnionFind s)
newSTUnionFind cap = do
  arr <- newSTArray cap (the Int (-1)); comps <- newSTRef cap; cur <- newSTRef (the Nat 0)
  pure (MkSTUnionFind cap arr comps cur)

export ufCap : STUnionFind s -> Nat
ufCap (MkSTUnionFind cap _ _ _) = cap

export findUF : STUnionFind s -> Nat -> ST s Nat
findUF uf@(MkSTUnionFind cap arr _ curRef) x =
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
unionUF uf@(MkSTUnionFind cap arr comps _) x y =
  ifST (x < cap && y < cap)
    (do rx <- findUF uf x; ry <- findUF uf y
        ifST (rx == ry) (pure False)
          (do sx <- readParent uf rx; sy <- readParent uf ry
              let merged = sx + sy
              ifST (sx <= sy)
                (do writeSTArrayNat arr rx merged; writeSTArrayNat arr ry (cast rx))
                (do writeSTArrayNat arr ry merged; writeSTArrayNat arr rx (cast ry))
              modifySTRef comps pred; pure True))
    (pure False)

export sameClassUF : STUnionFind s -> Nat -> Nat -> ST s Bool
sameClassUF uf x y = do rx <- findUF uf x; ry <- findUF uf y; pure (rx == ry)

export classSizeUF : STUnionFind s -> Nat -> ST s Nat
classSizeUF uf@(MkSTUnionFind cap _ _ _) x =
  ifST (x < cap) (do r <- findUF uf x; p <- readParent uf r; pure (cast (negate p))) (pure 1)

export numComponentsUF : STUnionFind s -> ST s Nat
numComponentsUF (MkSTUnionFind _ _ comps _) = readSTRef comps

export resetUF : STUnionFind s -> ST s ()
resetUF (MkSTUnionFind cap arr comps _) = do
  fillSTArray arr (-1); writeSTRef comps cap

||| Iterative Tarjan over dense vertex IDs. Components are returned sink first.
export
strongComponentsST : STIdTable s (List Nat) -> ST s (List (List Nat))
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
