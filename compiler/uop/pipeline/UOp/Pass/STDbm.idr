-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Flat `48x48` `STArray s Int` Miné DBM zone engine in `Linear.ST`
||| with O(1) snapshot/rollback and overflow-free 61/64-bit arithmetic.
module UOp.Pass.STDbm

import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.Pass.STTables

%hide Prelude.(>>)
%default total

maxDbmVars : Nat; maxDbmVars = 48
dbmCells : Nat; dbmCells = maxDbmVars * maxDbmVars
dbmInf : Int; dbmInf = 288230376151711744
dbmMinFinite : Int; dbmMinFinite = -288230376151711743
dbmMaxBound : Int; dbmMaxBound = 144115188075855871

inDbmRange : Int -> Bool
inDbmRange c = c >= negate dbmMaxBound && c <= dbmMaxBound

integerToDbmInt : Integer -> Maybe Int
integerToDbmInt c = let hi : Integer = cast dbmMaxBound in if c >= negate hi && c <= hi then Just (cast c) else Nothing

satAdd : Int -> Int -> Int
satAdd a b = if a >= dbmInf || b >= dbmInf then dbmInf
  else let s = a + b in if s >= dbmInf then dbmInf else if s <= dbmMinFinite then dbmMinFinite else s

record DbmUndo where { constructor MkDbmUndo; cell : Nat; oldVal : Int }
record DbmSnapshot where { constructor MkDbmSnapshot; savedDim : Nat; savedInfeasible : Bool; savedMatTrail : Nat }

export
data STDbm : (0 s : Type) -> Type where
  MkSTDbm : STArray s STDbm.dbmCells Int -> STRef s Nat -> STRef s Bool ->
            STMap UOpId s Nat -> STVec s UOpId -> STVec s DbmUndo -> STDbm s

cellIdx : Nat -> Nat -> Nat; cellIdx i j = i * maxDbmVars + j
readCell : STDbm s -> Nat -> ST s Int; readCell (MkSTDbm mat _ _ _ _ _) idx = map (fromMaybe dbmInf) (readSTArrayNat mat idx)
setCellTracked : STDbm s -> Nat -> Int -> Int -> ST s ()
setCellTracked (MkSTDbm mat _ _ _ _ mTrail) idx old new = ignore (pushSTVec mTrail (MkDbmUndo idx old)) >> writeSTArrayNat mat idx new

export newSTDbm : ST s (STDbm s)
newSTDbm = do
  mat <- newSTArray dbmCells dbmInf
  forRangeST 0 maxDbmVars (\i => writeSTArrayNat mat (cellIdx i i) 0)
  pure (MkSTDbm mat !(newSTRef (the Nat 1)) !(newSTRef False) !(newSTTable emptyBound) !(newSTVec maxDbmVars) !(newSTVec 64))

rollbackDbm : STDbm s -> DbmSnapshot -> ST s ()
rollbackDbm (MkSTDbm mat dimRef infRef slots slotKeys mTrail) snap = do
  forRangeST snap.savedMatTrail !(lenSTVec mTrail) (\_ => whenJustST !(popSTVec mTrail) (\u => writeSTArrayNat mat u.cell u.oldVal))
  curDim <- readSTRef dimRef
  forRangeST snap.savedDim curDim (\_ => whenJustST !(popSTVec slotKeys) (deleteST slots))
  whenST (snap.savedDim < curDim) (writeSTRef dimRef snap.savedDim)
  writeSTRef infRef snap.savedInfeasible

export withDbmScope : STDbm s -> ST s a -> ST s a
withDbmScope dbm@(MkSTDbm _ dimRef infRef _ _ mTrail) act = do
  snap <- pure (MkDbmSnapshot !(readSTRef dimRef) !(readSTRef infRef) !(lenSTVec mTrail))
  res <- act; rollbackDbm dbm snap; pure res

export lookupVarDbm : STDbm s -> UOpId -> ST s (Maybe Nat)
lookupVarDbm (MkSTDbm _ _ _ slots _ _) = lookupST slots

internVarDbm : STDbm s -> UOpId -> ST s (Maybe Nat)
internVarDbm (MkSTDbm _ dimRef _ slots slotKeys _) u = do
  Nothing <- lookupST slots u | Just ix => pure (Just ix)
  d <- readSTRef dimRef
  ifST (d >= maxDbmVars) (pure Nothing) (insertST slots u d >> ignore (pushSTVec slotKeys u) >> writeSTRef dimRef (S d) >> pure (Just d))

closeDiffEdge : STDbm s -> (d, u, v : Nat) -> Int -> ST s ()
closeDiffEdge dbm@(MkSTDbm _ _ infRef _ _ _) d u v c =
  forRangeST 0 d (\i => do
    iu <- readCell dbm (cellIdx i u)
    whenST (iu < dbmInf) $ let iuc = satAdd iu c in whenST (iuc < dbmInf) $ forRangeST 0 d (\j => do
      vj <- readCell dbm (cellIdx v j)
      whenST (vj < dbmInf) $ let cand = satAdd iuc vj in
        ifST (i == j) (whenST (cand < 0) (writeSTRef infRef True))
          (let k = cellIdx i j in readCell dbm k >>= \old => whenST (cand < old) (setCellTracked dbm k old cand))))

addDiffDbm : STDbm s -> (u, v : Nat) -> Int -> ST s ()
addDiffDbm dbm@(MkSTDbm _ dimRef infRef _ _ _) u v c = unlessST !(readSTRef infRef) $ do
  d <- readSTRef dimRef
  whenST (u < d && v < d) $ ifST (u == v) (whenST (c < 0) (writeSTRef infRef True)) $
    whenST (inDbmRange c) $ whenST (c < !(readCell dbm (cellIdx u v))) $ do
      back <- readCell dbm (cellIdx v u)
      ifST (back < dbmInf && satAdd c back < 0) (writeSTRef infRef True) (closeDiffEdge dbm d u v c)

export addLeConstDbm : STDbm s -> UOpId -> Int -> ST s ()
addLeConstDbm dbm x hi = whenST (inDbmRange hi) (whenJustST !(internVarDbm dbm x) (\ix => addDiffDbm dbm ix 0 hi))

export addGeConstDbm : STDbm s -> UOpId -> Int -> ST s ()
addGeConstDbm dbm x lo = whenST (inDbmRange lo) (whenJustST !(internVarDbm dbm x) (\ix => addDiffDbm dbm 0 ix (negate lo)))

export addEqConstDbm : STDbm s -> UOpId -> Int -> ST s ()
addEqConstDbm dbm x c = addLeConstDbm dbm x c >> addGeConstDbm dbm x c

export addVarDiffDbm : STDbm s -> UOpId -> UOpId -> Int -> ST s ()
addVarDiffDbm dbm x y c = whenST (inDbmRange c) $ whenJustST !(internVarDbm dbm x) (\ix =>
  whenJustST !(internVarDbm dbm y) (\iy => addDiffDbm dbm ix iy c))

export addAliasDbm : STDbm s -> UOpId -> UOpId -> ST s ()
addAliasDbm dbm x y = addVarDiffDbm dbm x y 0 >> addVarDiffDbm dbm y x 0

export addLeIntegerDbm : STDbm s -> UOpId -> Integer -> ST s ()
addLeIntegerDbm dbm x hi = whenJustST (integerToDbmInt hi) (addLeConstDbm dbm x)

export addEqIntegerDbm : STDbm s -> UOpId -> Integer -> ST s ()
addEqIntegerDbm dbm x c = whenJustST (integerToDbmInt c) (addEqConstDbm dbm x)

ifFeasible : STDbm s -> ST s Bool -> ST s Bool
ifFeasible dbm@(MkSTDbm _ _ infRef _ _ _) act = ifST !(readSTRef infRef) (pure False) act

export queryLowerDbm : STDbm s -> UOpId -> ST s (Maybe Int)
queryLowerDbm dbm x = do
  Just ix <- lookupVarDbm dbm x | Nothing => pure Nothing
  v <- readCell dbm (cellIdx 0 ix); pure (if v < dbmInf then Just (negate v) else Nothing)

-- Contradictory zones never license deleting a guard.
export impliesInBoundsDbm : STDbm s -> (idx, len : UOpId) -> ST s Bool
impliesInBoundsDbm dbm idx len = ifFeasible dbm $ do
  (Just ii, Just il) <- pure (!(lookupVarDbm dbm idx), !(lookupVarDbm dbm len)) | _ => pure False
  pure (!(readCell dbm (cellIdx 0 ii)) <= 0 && !(readCell dbm (cellIdx ii il)) <= -1)

export impliesFitsByteDbm : STDbm s -> UOpId -> ST s Bool
impliesFitsByteDbm dbm x = ifFeasible dbm $ do
  Just ix <- lookupVarDbm dbm x | Nothing => pure False
  pure (!(readCell dbm (cellIdx 0 ix)) <= 0 && !(readCell dbm (cellIdx ix 0)) <= 255)

export impliesInRangeDbm : STDbm s -> (off, cnt, sz : UOpId) -> ST s Bool
impliesInRangeDbm dbm off cnt sz = ifFeasible dbm $ do
  (Just io, Just ic, Just ix) <- pure (!(lookupVarDbm dbm off), !(lookupVarDbm dbm cnt), !(lookupVarDbm dbm sz)) | _ => pure False
  oNN <- readCell dbm (cellIdx 0 io); cNN <- readCell dbm (cellIdx 0 ic); oLeS <- readCell dbm (cellIdx io ix)
  ifST (oNN > 0 || cNN > 0 || oLeS > 0) (pure False) $ do
    ch <- readCell dbm (cellIdx ic 0); oh <- readCell dbm (cellIdx io 0)
    cs <- readCell dbm (cellIdx ic ix); sln <- readCell dbm (cellIdx 0 ix)
    pure (ch <= 0 || (oh <= 0 && cs <= 0)
       || (oLeS < dbmInf && ch < dbmInf && oLeS + ch <= 0)
       || (oh < dbmInf && ch < dbmInf && sln < dbmInf && oh + ch <= negate sln))
