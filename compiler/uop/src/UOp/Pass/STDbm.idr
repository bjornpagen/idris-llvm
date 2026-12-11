-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Flat `48x48` (2,304-entry) `STArray s Int` Miné Difference-Bound Matrix
||| (DBM) zone engine in `Linear.ST` (slot `0` = constant `0`).
|||
||| O(1) interning, O(1) redundant-edge & negative-cycle fast paths, incremental
||| Floyd-Warshall closure, O(1) snapshot + edit-proportional trail rollback,
||| and O(1) bounds/disjointness/guard queries with overflow-free arithmetic on
||| both 61-bit fixnum Chez and 64-bit native LLVM.
module UOp.Pass.STDbm

import Data.List
import Data.Maybe
import Linear.ST

%hide Prelude.(>>)
%default total

-- Constants, boundary parsing, and upward-clamping saturating addition

public export maxDbmVars : Nat
maxDbmVars = 48

public export dbmCells : Nat
dbmCells = 2304

-- 2^58: sums of finite bounds in [-(2^58-1), 2^58-1] stay inside [-2^59, 2^59].
public export dbmInf : Int
dbmInf = 288230376151711744

dbmMinFinite : Int
dbmMinFinite = -288230376151711743

public export dbmMaxBound : Int
dbmMaxBound = 144115188075855871

public export inDbmRange : Int -> Bool
inDbmRange c = c >= negate dbmMaxBound && c <= dbmMaxBound

public export integerToDbmInt : Integer -> Maybe Int
integerToDbmInt c =
  let hi : Integer = cast dbmMaxBound
  in if c >= negate hi && c <= hi then Just (cast c) else Nothing

-- Every clamp rounds an upper bound upward (weaker), preserving soundness and
-- keeping every negative cycle strictly `< 0`.
satAdd : Int -> Int -> Int
satAdd a b =
  if a >= dbmInf || b >= dbmInf then dbmInf
  else let s = a + b in if s >= dbmInf then dbmInf else if s <= dbmMinFinite then dbmMinFinite else s

public export
data DbmBound = DbmFin Int | DbmInf

public export
Eq DbmBound where
  DbmInf   == DbmInf   = True
  DbmFin a == DbmFin b = a == b
  _        == _        = False

public export
Show DbmBound where
  show DbmInf     = "+inf"
  show (DbmFin x) = show x

-- Flat 48x48 state & O(1) snapshot / edit-proportional rollback trail

record DbmUndo where
  constructor MkDbmUndo
  cell   : Nat
  oldVal : Int

public export
record DbmSnapshot where
  constructor MkDbmSnapshot
  savedDim        : Nat
  savedInfeasible : Bool
  savedMatTrail   : Nat
  savedNzTrail    : Nat

||| Invariant: diagonals `mat[i, i] == 0`; off-diagonals with `i >= dim` or
||| `j >= dim` are `dbmInf`. Every write pushes its prior value to `matTrail`.
export
data STDbm : (0 s : Type) -> Type where
  MkSTDbm : (mat : STArray s 2304 Int) -> (dimRef : STRef s Nat) ->
            (infRef : STRef s Bool) -> (slots : STTable s Nat) ->
            (slotKeys : STArray s 48 Nat) -> (nonZero : STTable s ()) ->
            (matTrail : STVec s DbmUndo) -> (nzTrail : STVec s Nat) -> STDbm s

cellIdx : Nat -> Nat -> Nat
cellIdx i j = i * maxDbmVars + j

readCell : STDbm s -> Nat -> ST s Int
readCell (MkSTDbm mat _ _ _ _ _ _ _) idx = do mv <- readSTArrayNat mat idx; pure (fromMaybe dbmInf mv)

setCellTracked : STDbm s -> Nat -> Int -> Int -> ST s ()
setCellTracked (MkSTDbm mat _ _ _ _ _ mTrail _) idx oldVal newVal = do
  _ <- pushSTVec mTrail (MkDbmUndo idx oldVal)
  writeSTArrayNat mat idx newVal

export newSTDbm : ST s (STDbm s)
newSTDbm = do
  mat <- newSTArray dbmCells dbmInf
  forRangeST 0 maxDbmVars (\i => writeSTArrayNat mat (cellIdx i i) 0)
  dimRef   <- newSTRef (the Nat 1); infRef   <- newSTRef False
  slots    <- newSTTable 64;        slotKeys <- newSTArray maxDbmVars (the Nat 0)
  nonZero  <- newSTTable 64;        mTrail   <- newSTVec 64; nTrail <- newSTVec 32
  pure (MkSTDbm mat dimRef infRef slots slotKeys nonZero mTrail nTrail)

export snapshotDbm : STDbm s -> ST s DbmSnapshot
snapshotDbm (MkSTDbm _ dimRef infRef _ _ _ mTrail nTrail) = do
  d <- readSTRef dimRef; inf <- readSTRef infRef
  mt <- lenSTVec mTrail; nt <- lenSTVec nTrail
  pure (MkDbmSnapshot d inf mt nt)

export rollbackDbm : STDbm s -> DbmSnapshot -> ST s ()
rollbackDbm (MkSTDbm mat dimRef infRef slots slotKeys nonZero mTrail nTrail) snap = do
  curMt <- lenSTVec mTrail
  forRangeST snap.savedMatTrail curMt (\_ => do
    mu <- popSTVec mTrail; whenJustST mu (\u => writeSTArrayNat mat u.cell u.oldVal))
  curNt <- lenSTVec nTrail
  forRangeST snap.savedNzTrail curNt (\_ => do
    mu <- popSTVec nTrail; whenJustST mu (\u => deleteST nonZero u))
  curDim <- readSTRef dimRef
  forRangeST snap.savedDim curDim (\idx => do
    mk <- readSTArrayNat slotKeys idx; whenJustST mk (\k => deleteST slots k))
  whenST (snap.savedDim < curDim) (writeSTRef dimRef snap.savedDim)
  writeSTRef infRef snap.savedInfeasible

export resetDbm : STDbm s -> ST s ()
resetDbm dbm = rollbackDbm dbm (MkDbmSnapshot 1 False 0 0)

export withDbmScope : STDbm s -> ST s a -> ST s a
withDbmScope dbm act = do snap <- snapshotDbm dbm; res <- act; rollbackDbm dbm snap; pure res

export dbmDim : STDbm s -> ST s Nat
dbmDim (MkSTDbm _ dimRef _ _ _ _ _ _) = readSTRef dimRef

export dbmIsInfeasible : STDbm s -> ST s Bool
dbmIsInfeasible (MkSTDbm _ _ infRef _ _ _ _ _) = readSTRef infRef

-- Variable interning & incremental Floyd-Warshall constraint assertion

export lookupVarDbm : STDbm s -> Nat -> ST s (Maybe Nat)
lookupVarDbm (MkSTDbm _ _ _ slots _ _ _ _) = lookupST slots

export internVarDbm : STDbm s -> Nat -> ST s (Maybe Nat)
internVarDbm (MkSTDbm _ dimRef _ slots slotKeys _ _ _) u = do
  cur <- lookupST slots u
  ifST (isJust cur) (pure cur)
    (do d <- readSTRef dimRef
        ifST (d >= maxDbmVars) (pure Nothing)
          (do insertST slots u d; writeSTArrayNat slotKeys d u; writeSTRef dimRef (S d); pure (Just d)))

closeDiffEdge : STDbm s -> (d, u, v : Nat) -> Int -> ST s ()
closeDiffEdge dbm@(MkSTDbm _ _ infRef _ _ _ _ _) d u v c =
  forRangeST 0 d (\i => do
    iu <- readCell dbm (cellIdx i u)
    whenST (iu < dbmInf) (do
      let iuc = satAdd iu c
      whenST (iuc < dbmInf) (forRangeST 0 d (\j => do
        vj <- readCell dbm (cellIdx v j)
        whenST (vj < dbmInf) (do
          let cand = satAdd iuc vj
          ifST (i == j) (whenST (cand < 0) (writeSTRef infRef True))
            (do let k = cellIdx i j
                old <- readCell dbm k
                whenST (cand < old) (setCellTracked dbm k old cand)))))))

export addDiffDbm : STDbm s -> (u, v : Nat) -> Int -> ST s ()
addDiffDbm dbm@(MkSTDbm _ dimRef infRef _ _ _ _ _) u v c = do
  inf <- readSTRef infRef
  whenST (not inf) (do
    d <- readSTRef dimRef
    whenST (u < d && v < d) (
      ifST (u == v) (whenST (c < 0) (writeSTRef infRef True))
        (whenST (inDbmRange c) (do
          cur <- readCell dbm (cellIdx u v)
          whenST (c < cur) (do
            back <- readCell dbm (cellIdx v u)
            -- Closed DBM: adding (u, v, c) creates a negative cycle iff c + mat[v, u] < 0.
            ifST (back < dbmInf && satAdd c back < 0)
              (writeSTRef infRef True)
              (closeDiffEdge dbm d u v c))))))

export addNonZeroDbm : STDbm s -> Nat -> ST s ()
addNonZeroDbm (MkSTDbm _ _ _ _ _ nonZero _ nTrail) x = do
  has <- containsST nonZero x
  whenST (not has) (do insertST nonZero x (); _ <- pushSTVec nTrail x; pure ())

export addLeConstDbm : STDbm s -> Nat -> Int -> ST s ()
addLeConstDbm dbm x hi =
  whenST (inDbmRange hi) (do mx <- internVarDbm dbm x; whenJustST mx (\ix => addDiffDbm dbm ix 0 hi))

export addGeConstDbm : STDbm s -> Nat -> Int -> ST s ()
addGeConstDbm dbm x lo =
  whenST (inDbmRange lo) (do mx <- internVarDbm dbm x; whenJustST mx (\ix => addDiffDbm dbm 0 ix (negate lo)))

export addEqConstDbm : STDbm s -> Nat -> Int -> ST s ()
addEqConstDbm dbm x c = do
  addLeConstDbm dbm x c; addGeConstDbm dbm x c; whenST (c /= 0) (addNonZeroDbm dbm x)

export addVarDiffDbm : STDbm s -> Nat -> Nat -> Int -> ST s ()
addVarDiffDbm dbm x y c =
  whenST (inDbmRange c) (do
    mx <- internVarDbm dbm x
    whenJustST mx (\ix => do my <- internVarDbm dbm y; whenJustST my (\iy => addDiffDbm dbm ix iy c)))

export addAliasDbm : STDbm s -> Nat -> Nat -> ST s ()
addAliasDbm dbm@(MkSTDbm _ _ _ _ _ nonZero _ _) x y = do
  addVarDiffDbm dbm x y 0; addVarDiffDbm dbm y x 0
  nzY <- containsST nonZero y; whenST nzY (addNonZeroDbm dbm x)
  nzX <- containsST nonZero x; whenST nzX (addNonZeroDbm dbm y)

export addLeIntegerDbm : STDbm s -> Nat -> Integer -> ST s ()
addLeIntegerDbm dbm x hi = whenJustST (integerToDbmInt hi) (\c => addLeConstDbm dbm x c)

export addGeIntegerDbm : STDbm s -> Nat -> Integer -> ST s ()
addGeIntegerDbm dbm x lo = whenJustST (integerToDbmInt lo) (\c => addGeConstDbm dbm x c)

export addEqIntegerDbm : STDbm s -> Nat -> Integer -> ST s ()
addEqIntegerDbm dbm x c = do
  whenJustST (integerToDbmInt c) (\ci => do addLeConstDbm dbm x ci; addGeConstDbm dbm x ci)
  whenST (c /= 0) (addNonZeroDbm dbm x)

export addVarDiffIntegerDbm : STDbm s -> Nat -> Nat -> Integer -> ST s ()
addVarDiffIntegerDbm dbm x y c = whenJustST (integerToDbmInt c) (\ci => addVarDiffDbm dbm x y ci)

-- O(1) bounds, disjointness, and guard entailment queries

ifFeasible : STDbm s -> ST s Bool -> ST s Bool
ifFeasible dbm act = do inf <- dbmIsInfeasible dbm; ifST inf (pure False) act

withSlot : STDbm s -> Nat -> a -> (Nat -> ST s a) -> ST s a
withSlot dbm x def f = do mx <- lookupVarDbm dbm x; ifST (isJust mx) (f (fromMaybe 0 mx)) (pure def)

withSlots2 : STDbm s -> Nat -> Nat -> a -> (Nat -> Nat -> ST s a) -> ST s a
withSlots2 dbm x y def f = do
  mx <- lookupVarDbm dbm x; my <- lookupVarDbm dbm y
  ifST (isJust mx && isJust my) (f (fromMaybe 0 mx) (fromMaybe 0 my)) (pure def)

export queryDiffDbm : STDbm s -> (u, v : Nat) -> ST s DbmBound
queryDiffDbm dbm@(MkSTDbm _ dimRef _ _ _ _ _ _) u v = do
  d <- readSTRef dimRef
  ifST (u < d && v < d)
    (do val <- readCell dbm (cellIdx u v); pure (if val >= dbmInf then DbmInf else DbmFin val))
    (pure (if u == v then DbmFin 0 else DbmInf))

export queryVarDiffDbm : STDbm s -> (x, y : Nat) -> ST s DbmBound
queryVarDiffDbm dbm x y =
  ifST (x == y) (pure (DbmFin 0)) (withSlots2 dbm x y DbmInf (\ix, iy => queryDiffDbm dbm ix iy))

export queryUpperDbm : STDbm s -> Nat -> ST s (Maybe Int)
queryUpperDbm dbm x =
  withSlot dbm x Nothing (\ix => do v <- readCell dbm (cellIdx ix 0); pure (if v < dbmInf then Just v else Nothing))

export queryLowerDbm : STDbm s -> Nat -> ST s (Maybe Int)
queryLowerDbm dbm x =
  withSlot dbm x Nothing (\ix => do v <- readCell dbm (cellIdx 0 ix); pure (if v < dbmInf then Just (negate v) else Nothing))

export queryBoundsDbm : STDbm s -> Nat -> ST s (Maybe Int, Maybe Int)
queryBoundsDbm dbm x = do lo <- queryLowerDbm dbm x; hi <- queryUpperDbm dbm x; pure (lo, hi)

-- Soundness: every `implies*` query gates on `ifFeasible` so contradictory zones
-- never license dropping runtime guards.

export impliesLeDbm : STDbm s -> (x, y : Nat) -> ST s Bool
impliesLeDbm dbm x y =
  ifFeasible dbm (ifST (x == y) (pure True)
    (withSlots2 dbm x y False (\ix, iy => do d <- readCell dbm (cellIdx ix iy); pure (d <= 0))))

export impliesLtDbm : STDbm s -> (x, y : Nat) -> ST s Bool
impliesLtDbm dbm x y =
  ifFeasible dbm (withSlots2 dbm x y False (\ix, iy => do d <- readCell dbm (cellIdx ix iy); pure (d <= -1)))

export impliesEqDbm : STDbm s -> (x, y : Nat) -> ST s Bool
impliesEqDbm dbm x y = do le1 <- impliesLeDbm dbm x y; ifST le1 (impliesLeDbm dbm y x) (pure False)

export impliesDisjointDbm : STDbm s -> (x, y : Nat) -> ST s Bool
impliesDisjointDbm dbm x y = do lt1 <- impliesLtDbm dbm x y; ifST lt1 (pure True) (impliesLtDbm dbm y x)

export impliesIntervalsDisjointDbm : STDbm s -> (aLo, aHi, bLo, bHi : Nat) -> ST s Bool
impliesIntervalsDisjointDbm dbm aLo aHi bLo bHi = do
  eA <- impliesLeDbm dbm aHi aLo
  ifST eA (pure True) (do
    eB <- impliesLeDbm dbm bHi bLo
    ifST eB (pure True) (do
      ab <- impliesLeDbm dbm aHi bLo
      ifST ab (pure True) (impliesLeDbm dbm bHi aLo)))

export impliesNonZeroDbm : STDbm s -> Nat -> ST s Bool
impliesNonZeroDbm dbm@(MkSTDbm _ _ _ _ _ nonZero _ _) x =
  ifFeasible dbm (do
    nz <- containsST nonZero x
    ifST nz (pure True) (withSlot dbm x False (\ix => do
      hi <- readCell dbm (cellIdx ix 0); lo <- readCell dbm (cellIdx 0 ix)
      pure (hi <= -1 || lo <= -1))))

export impliesInBoundsDbm : STDbm s -> (idx, len : Nat) -> ST s Bool
impliesInBoundsDbm dbm idx len =
  ifFeasible dbm (withSlots2 dbm idx len False (\ii, il => do
    nonNeg <- readCell dbm (cellIdx 0 ii); ltLen <- readCell dbm (cellIdx ii il)
    pure (nonNeg <= 0 && ltLen <= -1)))

export impliesFitsByteDbm : STDbm s -> Nat -> ST s Bool
impliesFitsByteDbm dbm x =
  ifFeasible dbm (withSlot dbm x False (\ix => do
    lo <- readCell dbm (cellIdx 0 ix); hi <- readCell dbm (cellIdx ix 0)
    pure (lo <= 0 && hi <= 255)))

export impliesInRangeDbm : STDbm s -> (off, cnt, sz : Nat) -> ST s Bool
impliesInRangeDbm dbm off cnt sz =
  ifFeasible dbm (do
    mo <- lookupVarDbm dbm off; mc <- lookupVarDbm dbm cnt; ms <- lookupVarDbm dbm sz
    ifST (isJust mo && isJust mc && isJust ms)
      (do let io = fromMaybe 0 mo; ic = fromMaybe 0 mc; is = fromMaybe 0 ms
          oNN <- readCell dbm (cellIdx 0 io); cNN <- readCell dbm (cellIdx 0 ic)
          oLeS <- readCell dbm (cellIdx io is)
          ifST (oNN > 0 || cNN > 0 || oLeS > 0) (pure False)
            (do ch <- readCell dbm (cellIdx ic 0); oh <- readCell dbm (cellIdx io 0)
                cs <- readCell dbm (cellIdx ic is); sln <- readCell dbm (cellIdx 0 is)
                pure (ch <= 0 || (oh <= 0 && cs <= 0)
                   || (oLeS < dbmInf && ch < dbmInf && oLeS + ch <= 0)
                   || (oh < dbmInf && ch < dbmInf && sln < dbmInf && oh + ch <= negate sln))))
      (pure False))
