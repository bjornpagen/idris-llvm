-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Flat `48x48` (2,304-entry) `STArray s Int` Miné Difference-Bound Matrix
||| (DBM) zone engine in `Linear.ST` (slot `0` = constant `0`).
|||
||| O(1) interning, O(1) redundant-edge & negative-cycle fast paths, incremental
||| Floyd-Warshall closure, O(1) snapshot and edit-proportional trail rollback,
||| and O(1) bounds and guard queries with overflow-free arithmetic on
||| both 61-bit fixnum Chez and 64-bit native LLVM.
module UOp.Pass.STDbm

import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.Pass.STTables

%hide Prelude.(>>)
%default total

-- Constants, boundary parsing, and upward-clamping saturating addition

maxDbmVars : Nat
maxDbmVars = 48

dbmCells : Nat
dbmCells = maxDbmVars * maxDbmVars

-- 2^58: sums of finite bounds in [-(2^58-1), 2^58-1] stay inside [-2^59, 2^59].
dbmInf : Int
dbmInf = 288230376151711744

dbmMinFinite : Int
dbmMinFinite = -288230376151711743

dbmMaxBound : Int
dbmMaxBound = 144115188075855871

inDbmRange : Int -> Bool
inDbmRange c = c >= negate dbmMaxBound && c <= dbmMaxBound

integerToDbmInt : Integer -> Maybe Int
integerToDbmInt c =
  let hi : Integer = cast dbmMaxBound
  in if c >= negate hi && c <= hi then Just (cast c) else Nothing

-- Every clamp rounds an upper bound upward (weaker), preserving soundness and
-- keeping every negative cycle strictly `< 0`.
satAdd : Int -> Int -> Int
satAdd a b =
  if a >= dbmInf || b >= dbmInf then dbmInf
  else let s = a + b in if s >= dbmInf then dbmInf else if s <= dbmMinFinite then dbmMinFinite else s

-- Flat 48x48 state & O(1) snapshot / edit-proportional rollback trail

record DbmUndo where
  constructor MkDbmUndo
  cell   : Nat
  oldVal : Int

record DbmSnapshot where
  constructor MkDbmSnapshot
  savedDim        : Nat
  savedInfeasible : Bool
  savedMatTrail   : Nat

||| Invariant: diagonals `mat[i, i] == 0`; off-diagonals with `i >= dim` or
||| `j >= dim` are `dbmInf`. Every write pushes its prior value to `matTrail`.
export
data STDbm : (0 s : Type) -> Type where
  MkSTDbm : (mat : STArray s STDbm.dbmCells Int) -> (dimRef : STRef s Nat) ->
            (infRef : STRef s Bool) -> (slots : STMap UOpId s Nat) ->
            (slotKeys : STVec s UOpId) ->
            (matTrail : STVec s DbmUndo) -> STDbm s

cellIdx : Nat -> Nat -> Nat
cellIdx i j = i * maxDbmVars + j

readCell : STDbm s -> Nat -> ST s Int
readCell (MkSTDbm mat _ _ _ _ _) idx = do mv <- readSTArrayNat mat idx; pure (fromMaybe dbmInf mv)

setCellTracked : STDbm s -> Nat -> Int -> Int -> ST s ()
setCellTracked (MkSTDbm mat _ _ _ _ mTrail) idx oldVal newVal = do
  _ <- pushSTVec mTrail (MkDbmUndo idx oldVal)
  writeSTArrayNat mat idx newVal

export newSTDbm : ST s (STDbm s)
newSTDbm = do
  mat <- newSTArray dbmCells dbmInf
  forRangeST 0 maxDbmVars (\i => writeSTArrayNat mat (cellIdx i i) 0)
  dimRef   <- newSTRef (the Nat 1); infRef   <- newSTRef False
  slots    <- newSTTable emptyBound; slotKeys <- newSTVec maxDbmVars
  mTrail   <- newSTVec 64
  pure (MkSTDbm mat dimRef infRef slots slotKeys mTrail)

snapshotDbm : STDbm s -> ST s DbmSnapshot
snapshotDbm (MkSTDbm _ dimRef infRef _ _ mTrail) = do
  d <- readSTRef dimRef; inf <- readSTRef infRef
  mt <- lenSTVec mTrail
  pure (MkDbmSnapshot d inf mt)

rollbackDbm : STDbm s -> DbmSnapshot -> ST s ()
rollbackDbm (MkSTDbm mat dimRef infRef slots slotKeys mTrail) snap = do
  curMt <- lenSTVec mTrail
  forRangeST snap.savedMatTrail curMt (\_ => do
    mu <- popSTVec mTrail; whenJustST mu (\u => writeSTArrayNat mat u.cell u.oldVal))
  curDim <- readSTRef dimRef
  forRangeST snap.savedDim curDim (\_ => do
    mk <- popSTVec slotKeys; whenJustST mk (\k => deleteST slots k))
  whenST (snap.savedDim < curDim) (writeSTRef dimRef snap.savedDim)
  writeSTRef infRef snap.savedInfeasible

export withDbmScope : STDbm s -> ST s a -> ST s a
withDbmScope dbm act = do snap <- snapshotDbm dbm; res <- act; rollbackDbm dbm snap; pure res

dbmIsInfeasible : STDbm s -> ST s Bool
dbmIsInfeasible (MkSTDbm _ _ infRef _ _ _) = readSTRef infRef

-- Variable interning & incremental Floyd-Warshall constraint assertion

export lookupVarDbm : STDbm s -> UOpId -> ST s (Maybe Nat)
lookupVarDbm (MkSTDbm _ _ _ slots _ _) = lookupST slots

internVarDbm : STDbm s -> UOpId -> ST s (Maybe Nat)
internVarDbm (MkSTDbm _ dimRef _ slots slotKeys _) u = do
  cur <- lookupST slots u
  ifST (isJust cur) (pure cur)
    (do d <- readSTRef dimRef
        ifST (d >= maxDbmVars) (pure Nothing)
          (do insertST slots u d; _ <- pushSTVec slotKeys u; writeSTRef dimRef (S d); pure (Just d)))

closeDiffEdge : STDbm s -> (d, u, v : Nat) -> Int -> ST s ()
closeDiffEdge dbm@(MkSTDbm _ _ infRef _ _ _) d u v c =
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

addDiffDbm : STDbm s -> (u, v : Nat) -> Int -> ST s ()
addDiffDbm dbm@(MkSTDbm _ dimRef infRef _ _ _) u v c = do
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

export addLeConstDbm : STDbm s -> UOpId -> Int -> ST s ()
addLeConstDbm dbm x hi =
  whenST (inDbmRange hi) (do mx <- internVarDbm dbm x; whenJustST mx (\ix => addDiffDbm dbm ix 0 hi))

export addGeConstDbm : STDbm s -> UOpId -> Int -> ST s ()
addGeConstDbm dbm x lo =
  whenST (inDbmRange lo) (do mx <- internVarDbm dbm x; whenJustST mx (\ix => addDiffDbm dbm 0 ix (negate lo)))

export addEqConstDbm : STDbm s -> UOpId -> Int -> ST s ()
addEqConstDbm dbm x c = do
  addLeConstDbm dbm x c; addGeConstDbm dbm x c

export addVarDiffDbm : STDbm s -> UOpId -> UOpId -> Int -> ST s ()
addVarDiffDbm dbm x y c =
  whenST (inDbmRange c) (do
    mx <- internVarDbm dbm x
    whenJustST mx (\ix => do my <- internVarDbm dbm y; whenJustST my (\iy => addDiffDbm dbm ix iy c)))

export addAliasDbm : STDbm s -> UOpId -> UOpId -> ST s ()
addAliasDbm dbm x y = do
  addVarDiffDbm dbm x y 0; addVarDiffDbm dbm y x 0

export addLeIntegerDbm : STDbm s -> UOpId -> Integer -> ST s ()
addLeIntegerDbm dbm x hi = whenJustST (integerToDbmInt hi) (\c => addLeConstDbm dbm x c)

export addEqIntegerDbm : STDbm s -> UOpId -> Integer -> ST s ()
addEqIntegerDbm dbm x c = do
  whenJustST (integerToDbmInt c) (\ci => do addLeConstDbm dbm x ci; addGeConstDbm dbm x ci)

-- O(1) bounds and guard entailment queries

ifFeasible : STDbm s -> ST s Bool -> ST s Bool
ifFeasible dbm act = do inf <- dbmIsInfeasible dbm; ifST inf (pure False) act

withSlot : STDbm s -> UOpId -> a -> (Nat -> ST s a) -> ST s a
withSlot dbm x def f = do
  Just ix <- lookupVarDbm dbm x | Nothing => pure def
  f ix

withSlots2 : STDbm s -> UOpId -> UOpId -> a -> (Nat -> Nat -> ST s a) -> ST s a
withSlots2 dbm x y def f = do
  Just ix <- lookupVarDbm dbm x | Nothing => pure def
  Just iy <- lookupVarDbm dbm y | Nothing => pure def
  f ix iy

export queryLowerDbm : STDbm s -> UOpId -> ST s (Maybe Int)
queryLowerDbm dbm x =
  withSlot dbm x Nothing (\ix => do v <- readCell dbm (cellIdx 0 ix); pure (if v < dbmInf then Just (negate v) else Nothing))

-- Contradictory zones never license deleting a guard.

export impliesInBoundsDbm : STDbm s -> (idx, len : UOpId) -> ST s Bool
impliesInBoundsDbm dbm idx len =
  ifFeasible dbm (withSlots2 dbm idx len False (\ii, il => do
    nonNeg <- readCell dbm (cellIdx 0 ii); ltLen <- readCell dbm (cellIdx ii il)
    pure (nonNeg <= 0 && ltLen <= -1)))

export impliesFitsByteDbm : STDbm s -> UOpId -> ST s Bool
impliesFitsByteDbm dbm x =
  ifFeasible dbm (withSlot dbm x False (\ix => do
    lo <- readCell dbm (cellIdx 0 ix); hi <- readCell dbm (cellIdx ix 0)
    pure (lo <= 0 && hi <= 255)))

export impliesInRangeDbm : STDbm s -> (off, cnt, sz : UOpId) -> ST s Bool
impliesInRangeDbm dbm off cnt sz =
  ifFeasible dbm (do
    Just io <- lookupVarDbm dbm off | Nothing => pure False
    Just ic <- lookupVarDbm dbm cnt | Nothing => pure False
    Just ix <- lookupVarDbm dbm sz | Nothing => pure False
    oNN <- readCell dbm (cellIdx 0 io)
    cNN <- readCell dbm (cellIdx 0 ic)
    oLeS <- readCell dbm (cellIdx io ix)
    ifST (oNN > 0 || cNN > 0 || oLeS > 0) (pure False)
      (do ch <- readCell dbm (cellIdx ic 0)
          oh <- readCell dbm (cellIdx io 0)
          cs <- readCell dbm (cellIdx ic ix)
          sln <- readCell dbm (cellIdx 0 ix)
          pure (ch <= 0 || (oh <= 0 && cs <= 0)
             || (oLeS < dbmInf && ch < dbmInf && oLeS + ch <= 0)
             || (oh < dbmInf && ch < dbmInf && sln < dbmInf && oh + ch <= negate sln))))
