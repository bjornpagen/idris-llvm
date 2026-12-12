-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Flat O(1) mutable compiler data structures in rank-2 `Linear.ST`:
||| `STNatMap` (growable dense `Nat` map), `STIdTable` (fixed `[0, cap)` array),
||| `STWorklist` (mode-indexed dedup worklist), and `STUnionFind` (path-halving DSU).
module UOp.Pass.STTables

import Data.List
import Data.Maybe
import Data.Nat
import Linear.ST

%hide Prelude.(>>)
%default total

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
