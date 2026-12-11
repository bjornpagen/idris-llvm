-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Flat O(1) mutable compiler data structures in rank-2 `Linear.ST`:
||| `STNatMap` (growable dense `Nat` map), `STIdTable` (fixed `[0, cap)` array),
||| `STWorklist` (mode-indexed dedup worklist), `STUnionFind` (path-halving DSU),
||| and `STBitMatrix` (packed `Bits64` matrix with Warshall transitive closure).
||| Loops use `Linear.ST` tail-recursive combinators so binaries emit zero `__fr`.
module UOp.Pass.STTables

import Data.Bits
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

export fillIdTable : STIdTable s a -> a -> ST s ()
fillIdTable (MkSTIdTable cap arr) v = forRangeST 0 cap (\i => writeSTArrayNat arr i v)

export foldIdTable : (acc -> Nat -> a -> acc) -> acc -> STIdTable s a -> ST s acc
foldIdTable f z (MkSTIdTable cap arr) =
  foldRangeST 0 cap z (\acc, i => do
    mv <- readSTArrayNat arr i
    pure (case mv of Just v => f acc i v; Nothing => acc))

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
  forRangeST 0 cap (\i => writeSTArrayNat arr i (-1)); writeSTRef comps cap

-- 5. STBitMatrix: flat packed Bits64 matrix with Warshall transitive closure

||| Contiguous `rows x cols` bit-matrix; trailing bits `>= cols` stay zero so
||| whole-row bitwise scans and unions need no per-word tail masks.
export
data STBitMatrix : (0 s : Type) -> Type where
  MkSTBitMatrix : (rows, cols, rowWords, totalWords : Nat) ->
                  (words : STArray s totalWords Bits64) -> STBitMatrix s

wordsPerRow : Nat -> Nat
wordsPerRow cols = cast (prim__shr_Bits64 (cast (cols + 63)) 6)

colWord : Nat -> Nat
colWord c = cast (prim__shr_Bits64 (cast c) 6)

colMask : Nat -> Bits64
colMask c = prim__shl_Bits64 1 (prim__and_Bits64 (cast c) 63)

swarPopcount : Bits64 -> Nat
swarPopcount x0 =
  let x1 = x0 - prim__and_Bits64 (prim__shr_Bits64 x0 1) 0x5555555555555555
      x2 = prim__and_Bits64 x1 0x3333333333333333 + prim__and_Bits64 (prim__shr_Bits64 x1 2) 0x3333333333333333
      x3 = prim__and_Bits64 (x2 + prim__shr_Bits64 x2 4) 0x0f0f0f0f0f0f0f0f
  in cast (prim__shr_Bits64 (x3 * 0x0101010101010101) 56)

readMatWord : STBitMatrix s -> Nat -> ST s Bits64
readMatWord (MkSTBitMatrix _ _ _ _ arr) idx = do mv <- readSTArrayNat arr idx; pure (fromMaybe 0 mv)

export newSTBitMatrix : (rows, cols : Nat) -> ST s (STBitMatrix s)
newSTBitMatrix rows cols = do
  let rw = wordsPerRow cols; tw = rows * rw
  arr <- newSTArray tw (the Bits64 0)
  pure (MkSTBitMatrix rows cols rw tw arr)

export matrixRows : STBitMatrix s -> Nat
matrixRows (MkSTBitMatrix r _ _ _ _) = r

export matrixCols : STBitMatrix s -> Nat
matrixCols (MkSTBitMatrix _ c _ _ _) = c

export setMatrixBit : STBitMatrix s -> (r, c : Nat) -> ST s ()
setMatrixBit bm@(MkSTBitMatrix rows cols rw _ arr) r c =
  whenST (r < rows && c < cols) (do
    let idx = r * rw + colWord c
    cur <- readMatWord bm idx; writeSTArrayNat arr idx (prim__or_Bits64 cur (colMask c)))

export clearMatrixBit : STBitMatrix s -> (r, c : Nat) -> ST s ()
clearMatrixBit bm@(MkSTBitMatrix rows cols rw _ arr) r c =
  whenST (r < rows && c < cols) (do
    let idx = r * rw + colWord c
    cur <- readMatWord bm idx
    writeSTArrayNat arr idx (prim__and_Bits64 cur (prim__xor_Bits64 0xffffffffffffffff (colMask c))))

export testMatrixBit : STBitMatrix s -> (r, c : Nat) -> ST s Bool
testMatrixBit bm@(MkSTBitMatrix rows cols rw _ _) r c =
  ifST (r < rows && c < cols)
    (do cur <- readMatWord bm (r * rw + colWord c); pure (prim__and_Bits64 cur (colMask c) /= 0))
    (pure False)

export clearMatrixRow : STBitMatrix s -> (r : Nat) -> ST s ()
clearMatrixRow (MkSTBitMatrix rows _ rw _ arr) r =
  whenST (r < rows) (forRangeST 0 rw (\w => writeSTArrayNat arr (r * rw + w) 0))

export clearMatrixAll : STBitMatrix s -> ST s ()
clearMatrixAll (MkSTBitMatrix _ _ _ tw arr) = forRangeST 0 tw (\i => writeSTArrayNat arr i 0)

export copyMatrixRow : STBitMatrix s -> (dstR, srcR : Nat) -> ST s ()
copyMatrixRow bm@(MkSTBitMatrix rows _ rw _ arr) dstR srcR =
  whenST (dstR < rows && srcR < rows && dstR /= srcR) (
    forRangeST 0 rw (\w => do sv <- readMatWord bm (srcR * rw + w); writeSTArrayNat arr (dstR * rw + w) sv))

export orMatrixRow : STBitMatrix s -> (dstR, srcR : Nat) -> ST s Bool
orMatrixRow bm@(MkSTBitMatrix rows _ rw _ arr) dstR srcR =
  ifST (dstR < rows && srcR < rows && dstR /= srcR)
    (foldRangeST 0 rw False (\chg, w => do
      dv <- readMatWord bm (dstR * rw + w); sv <- readMatWord bm (srcR * rw + w)
      let u = prim__or_Bits64 dv sv
      ifST (u /= dv) (do writeSTArrayNat arr (dstR * rw + w) u; pure True) (pure chg)))
    (pure False)

export andMatrixRow : STBitMatrix s -> (dstR, srcR : Nat) -> ST s ()
andMatrixRow bm@(MkSTBitMatrix rows _ rw _ arr) dstR srcR =
  whenST (dstR < rows && srcR < rows && dstR /= srcR) (
    forRangeST 0 rw (\w => do
      dv <- readMatWord bm (dstR * rw + w); sv <- readMatWord bm (srcR * rw + w)
      writeSTArrayNat arr (dstR * rw + w) (prim__and_Bits64 dv sv)))

export diffMatrixRow : STBitMatrix s -> (dstR, srcR : Nat) -> ST s ()
diffMatrixRow bm@(MkSTBitMatrix rows _ rw _ arr) dstR srcR =
  whenST (dstR < rows && srcR < rows) (
    forRangeST 0 rw (\w => do
      dv <- readMatWord bm (dstR * rw + w); sv <- readMatWord bm (srcR * rw + w)
      writeSTArrayNat arr (dstR * rw + w) (prim__and_Bits64 dv (prim__xor_Bits64 0xffffffffffffffff sv))))

export rowIsEmptyMatrix : STBitMatrix s -> (r : Nat) -> ST s Bool
rowIsEmptyMatrix bm@(MkSTBitMatrix rows _ rw _ _) r =
  ifST (r < rows)
    (foldRangeST 0 rw True (\empty, w =>
      ifST empty (do v <- readMatWord bm (r * rw + w); pure (v == 0)) (pure False)))
    (pure True)

export rowCountMatrix : STBitMatrix s -> (r : Nat) -> ST s Nat
rowCountMatrix bm@(MkSTBitMatrix rows _ rw _ _) r =
  ifST (r < rows)
    (foldRangeST 0 rw 0 (\acc, w => do v <- readMatWord bm (r * rw + w); pure (acc + swarPopcount v)))
    (pure 0)

export forEachRowBit : STBitMatrix s -> (r : Nat) -> (Nat -> ST s ()) -> ST s ()
forEachRowBit bm@(MkSTBitMatrix rows _ rw _ _) r f =
  whenST (r < rows) (forRangeST 0 rw (\wIdx => do
    word <- readMatWord bm (r * rw + wIdx)
    whenST (word /= 0) (forRangeST 0 8 (\byteIdx => do
      let bv = prim__and_Bits64 (prim__shr_Bits64 word (cast (byteIdx * 8))) 0xff
      whenST (bv /= 0) (forRangeST 0 8 (\bitIdx =>
        whenST (prim__and_Bits64 bv (prim__shl_Bits64 1 (cast bitIdx)) /= 0)
          (f (wIdx * 64 + byteIdx * 8 + bitIdx))))))))

export transitiveClosureMatrix : STBitMatrix s -> ST s ()
transitiveClosureMatrix bm@(MkSTBitMatrix rows cols _ _ _) =
  forRangeST 0 (min rows cols) (\k => forRangeST 0 (min rows cols) (\i => do
    edge <- testMatrixBit bm i k; whenST edge (do _ <- orMatrixRow bm i k; pure ())))
