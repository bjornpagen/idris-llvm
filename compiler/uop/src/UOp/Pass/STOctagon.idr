-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| L1-resident `32x32` (1,024-entry) `STArray s Int` Miné sparse integer
||| Octagon domain (`k <= 16` active variables per cluster, `+-x_i +- x_j <= c`)
||| in rank-2 `Linear.ST`.
|||
||| Overflow-free on 61-bit Chez fixnums and 64-bit native LLVM, with branchless
||| parity tightening (`x & -2`), Bagnara-Hill-Zaffanella single-pass tight
||| closure, O(1) snapshot / edit-proportional rollback, and affine transfer for
||| reverse (`n - 1 - i`), triangular (`i + j < n`), and tiled (`b*B + t < n`)
||| bounds elimination.
module UOp.Pass.STOctagon

import Data.List
import Data.Maybe
import Linear.ST

%hide Prelude.(>>)
%default total

-- Constants, signed polarity, and overflow-safe arithmetic
public export maxOctVars  : Nat; maxOctVars  = 16
public export maxOctNodes : Nat; maxOctNodes = 32
public export octCells    : Nat; octCells    = 1024
-- 2^57: headroom for 2*c unary bounds and 3-way sums on 61-bit Chez fixnums.
public export octInf      : Int; octInf       = 144115188075855872
octMinFinite              : Int; octMinFinite = -144115188075855872
public export octEdgeMax  : Int; octEdgeMax   = 72057594037927935
public export octMaxBound : Int; octMaxBound  = 36028797018963967
public export inOctEdgeRange : Int -> Bool; inOctEdgeRange c = c >= negate octEdgeMax && c <= octEdgeMax
public export inOctRange     : Int -> Bool; inOctRange     c = c >= negate octMaxBound && c <= octMaxBound
public export integerToOctInt : Integer -> Maybe Int
integerToOctInt c = let hi : Integer = cast octMaxBound in if c >= negate hi && c <= hi then Just (cast c) else Nothing

-- Clamps strictly upward (weaker bound = sound) while keeping negative cycles < 0.
satAddOct : Int -> Int -> Int
satAddOct a b =
  if a >= octInf || b >= octInf then octInf
  else let s = a + b in if s >= octInf then octInf else if s <= octMinFinite then octMinFinite else s

||| Exact `2 * floor(x / 2)` (branchless) and `floor(x / 2)` (arith shift).
public export evenFloor : Int -> Int; evenFloor x = prim__and_Int x (-2)
public export halfFloor : Int -> Int; halfFloor x = prim__shr_Int x 1
floorDivPos : Integer -> Integer -> Integer
floorDivPos a d = let q = a `div` d; r = a `mod` d in if r < 0 then q - 1 else q
negNode    : Nat -> Nat; negNode i = cast (prim__xor_Int (cast i) 1)
cellIdxOct : Nat -> Nat -> Nat; cellIdxOct i j = i * maxOctNodes + j

public export
data OctSign = OctPos | OctNeg
public export
Eq OctSign where
  OctPos == OctPos = True; OctNeg == OctNeg = True; _ == _ = False
nodeOf : Nat -> OctSign -> Nat; nodeOf s OctPos = s * 2; nodeOf s OctNeg = S (s * 2)

public export
data OctBound = OctFin Int | OctInf
public export
Eq OctBound where
  OctInf == OctInf = True; OctFin a == OctFin b = a == b; _ == _ = False
public export
Show OctBound where
  show OctInf = "+inf"; show (OctFin x) = show x

||| Tracked SSA affine definitions for reverse, triangular, and tiled transfer.
public export
data AffDef
  = AffAdd           Nat Nat  -- z = x + y
  | AffSub           Nat Nat  -- z = x - y
  | AffAddConst      Nat Int  -- z = x + c
  | AffSubConst      Int Nat  -- z = c - y
  | AffMulConst      Nat Int  -- z = x * c (c > 0)
  | AffFloorDivConst Nat Int  -- z = floor(x / c) (c > 0)

-- Flat 32x32 state & O(1) snapshot / edit-proportional LIFO rollback trail
record OctUndo where { constructor MkOctUndo; cell : Nat; oldVal : Int }
record AffUndo where { constructor MkAffUndo; varKey : Nat; oldDef : Maybe AffDef }
public export
record OctSnapshot where { constructor MkOctSnapshot; savedVars : Nat; savedInfeasible : Bool; savedMatTrail, savedNzTrail, savedAffTrail : Nat }

||| Invariant: diagonals `mat[i,i] == 0`; live `2*nVars x 2*nVars` block is
||| coherent (`M[i,j] == M[j^1,i^1]`) and tightly closed when feasible.
export
data STOctagon : (0 s : Type) -> Type where
  MkSTOct : (mat : STArray s 1024 Int) -> (nVarsRef : STRef s Nat) ->
            (infRef : STRef s Bool) -> (slots : STTable s Nat) ->
            (slotKeys : STArray s 16 Nat) -> (nonZero : STTable s ()) ->
            (affDefs : STTable s AffDef) -> (matTrail : STVec s OctUndo) ->
            (nzTrail : STVec s Nat) -> (affTrail : STVec s AffUndo) -> STOctagon s

readOct  : STOctagon s -> Nat -> ST s Int; readOct (MkSTOct m _ _ _ _ _ _ _ _ _) i = map (fromMaybe octInf) (readSTArrayNat m i)
readPair : STOctagon s -> Nat -> Nat -> ST s Int; readPair oct i j = readOct oct (cellIdxOct i j)
setOctTracked : STOctagon s -> Nat -> Int -> Int -> ST s ()
setOctTracked (MkSTOct m _ _ _ _ _ _ mt _ _) idx oldV newV = do _ <- pushSTVec mt (MkOctUndo idx oldV); writeSTArrayNat m idx newV
whenFin : OctBound -> (Int -> ST s ()) -> ST s (); whenFin (OctFin c) f = f c; whenFin OctInf _ = pure ()

export newSTOctagon : ST s (STOctagon s)
newSTOctagon = do
  mat <- newSTArray octCells octInf
  forRangeST 0 maxOctNodes (\i => writeSTArrayNat mat (cellIdxOct i i) 0)
  nvr <- newSTRef (the Nat 0); inf <- newSTRef False
  sl  <- newSTTable 32; sk <- newSTArray maxOctVars (the Nat 0)
  nz  <- newSTTable 32; ad <- newSTTable 32
  mt  <- newSTVec 64;   nt <- newSTVec 16; at <- newSTVec 16
  pure (MkSTOct mat nvr inf sl sk nz ad mt nt at)

export snapshotOct : STOctagon s -> ST s OctSnapshot
snapshotOct (MkSTOct _ nvr inf _ _ _ _ mt nt at) = do
  nv <- readSTRef nvr; b <- readSTRef inf; ml <- lenSTVec mt; nl <- lenSTVec nt; al <- lenSTVec at
  pure (MkOctSnapshot nv b ml nl al)

export rollbackOct : STOctagon s -> OctSnapshot -> ST s ()
rollbackOct (MkSTOct mat nvr inf sl sk nz ad mt nt at) snap = do
  curMt <- lenSTVec mt
  forRangeST snap.savedMatTrail curMt (\_ => do mu <- popSTVec mt; whenJustST mu (\u => writeSTArrayNat mat u.cell u.oldVal))
  curNt <- lenSTVec nt
  forRangeST snap.savedNzTrail curNt (\_ => do mu <- popSTVec nt; whenJustST mu (\u => deleteST nz u))
  curAt <- lenSTVec at
  forRangeST snap.savedAffTrail curAt (\_ => do
    mu <- popSTVec at
    whenJustST mu (\u => case u.oldDef of Nothing => deleteST ad u.varKey; Just d => insertST ad u.varKey d))
  curV <- readSTRef nvr
  forRangeST snap.savedVars curV (\v => do mk <- readSTArrayNat sk v; whenJustST mk (\k => deleteST sl k))
  whenST (snap.savedVars < curV) (writeSTRef nvr snap.savedVars)
  writeSTRef inf snap.savedInfeasible

export resetOct        : STOctagon s -> ST s (); resetOct oct = rollbackOct oct (MkOctSnapshot 0 False 0 0 0)
export withOctScope    : STOctagon s -> ST s a -> ST s a; withOctScope oct act = do s <- snapshotOct oct; r <- act; rollbackOct oct s; pure r
export octNumVars      : STOctagon s -> ST s Nat; octNumVars (MkSTOct _ nvr _ _ _ _ _ _ _ _) = readSTRef nvr
export octIsInfeasible : STOctagon s -> ST s Bool; octIsInfeasible (MkSTOct _ _ inf _ _ _ _ _ _ _) = readSTRef inf
export lookupVarOct    : STOctagon s -> Nat -> ST s (Maybe Nat); lookupVarOct (MkSTOct _ _ _ sl _ _ _ _ _ _) = lookupST sl

-- Variable interning & incremental Bagnara-Hill-Zaffanella tight closure

export internVarOct : STOctagon s -> Nat -> ST s (Maybe Nat)
internVarOct (MkSTOct _ nvr _ sl sk _ _ _ _ _) x = do
  cur <- lookupST sl x
  ifST (isJust cur) (pure cur) (do
    nv <- readSTRef nvr
    ifST (nv >= maxOctVars) (pure Nothing)
      (do insertST sl x nv; writeSTArrayNat sk nv x; writeSTRef nvr (S nv); pure (Just nv)))

closeOneOctEdge : STOctagon s -> (d, u, v : Nat) -> Int -> ST s ()
closeOneOctEdge oct@(MkSTOct _ _ infRef _ _ _ _ _ _ _) d u v c =
  forRangeST 0 d (\i => do
    iu <- readPair oct i u
    whenST (iu < octInf) (do
      let iuc = satAddOct iu c
      whenST (iuc < octInf) (forRangeST 0 d (\j => do
        vj <- readPair oct v j
        whenST (vj < octInf) (do
          let cand = satAddOct iuc vj
          ifST (i == j) (whenST (cand < 0) (writeSTRef infRef True))
            (do let k = cellIdxOct i j
                old <- readOct oct k; whenST (cand < old) (setOctTracked oct k old cand)))))))

tightenAndStrengthenOct : STOctagon s -> (nv : Nat) -> ST s ()
tightenAndStrengthenOct oct@(MkSTOct _ _ infRef _ _ _ _ _ _ _) nv = do
  let d = nv * 2
  -- 1. Branchless integer parity tightening: M[i, i^1] <- M[i, i^1] & -2.
  forRangeST 0 d (\i => do
    let k = cellIdxOct i (negNode i)
    v <- readOct oct k
    whenST (v < octInf) (let tv = evenFloor v in whenST (tv < v) (setOctTracked oct k v tv)))
  -- 2. Integer feasibility: 2x <= hi2 && -2x <= lo2 requires hi2 + lo2 >= 0.
  forRangeST 0 nv (\p => do
    let pos = p * 2; neg = S pos
    hi2 <- readPair oct pos neg; lo2 <- readPair oct neg pos
    whenST (hi2 < octInf && lo2 < octInf && satAddOct hi2 lo2 < 0) (writeSTRef infRef True))
  -- 3. Single strengthening pass (preserves triangle inequality; no 2nd FW).
  inf <- readSTRef infRef
  unlessST inf (forRangeST 0 d (\i => do
    hiI <- readPair oct i (negNode i)
    whenST (hiI < octInf) (do
      let bi = halfFloor hiI
      forRangeST 0 d (\j => unlessST (i == j) (do
        loJ <- readPair oct (negNode j) j
        whenST (loJ < octInf) (do
          let cand = satAddOct bi (halfFloor loJ); k = cellIdxOct i j
          old <- readOct oct k; whenST (cand < old) (setOctTracked oct k old cand)))))))

||| Assert coherent octagonal edge `e_u - e_v <= c` with O(k^2) tight closure.
export addOctEdge : STOctagon s -> (u, v : Nat) -> Int -> ST s ()
addOctEdge oct@(MkSTOct _ nvr infRef _ _ _ _ _ _ _) u v c = do
  inf <- readSTRef infRef
  whenST (not inf && inOctEdgeRange c) (do
    nv <- readSTRef nvr; let d = nv * 2
    whenST (u < d && v < d) (
      ifST (u == v) (whenST (c < 0) (writeSTRef infRef True))
        (do cur <- readPair oct u v
            whenST (c < cur) (do
              back <- readPair oct v u
              ifST (back < octInf && satAddOct c back < 0) (writeSTRef infRef True)
                (do closeOneOctEdge oct d u v c
                    let du = negNode v; dv = negNode u
                    unlessST (du == u && dv == v) (do
                      inf1 <- readSTRef infRef
                      unlessST inf1 (do
                        back2 <- readPair oct dv du
                        ifST (back2 < octInf && satAddOct c back2 < 0)
                          (writeSTRef infRef True) (closeOneOctEdge oct d du dv c)))
                    inf2 <- readSTRef infRef
                    unlessST inf2 (tightenAndStrengthenOct oct nv))))))

-- Unified signed constraint builders
export addSignedOct : STOctagon s -> Nat -> OctSign -> Nat -> OctSign -> Int -> ST s ()
addSignedOct oct x sx y sy c = whenST (inOctEdgeRange c) (do
  mx <- internVarOct oct x; whenJustST mx (\px => do
    my <- internVarOct oct y; whenJustST my (\py => addOctEdge oct (nodeOf px sx) (nodeOf py sy) c)))

export addNonZeroOct : STOctagon s -> Nat -> ST s ()
addNonZeroOct (MkSTOct _ _ _ _ _ nz _ _ nt _) x = do has <- containsST nz x; whenST (not has) (do insertST nz x (); _ <- pushSTVec nt x; pure ())

export addLeConstOct   : STOctagon s -> Nat -> Int -> ST s (); addLeConstOct   o x hi = whenST (inOctRange hi) (addSignedOct o x OctPos x OctNeg (hi + hi))
export addGeConstOct   : STOctagon s -> Nat -> Int -> ST s (); addGeConstOct   o x lo = whenST (inOctRange lo) (addSignedOct o x OctNeg x OctPos (negate lo + negate lo))
export addEqConstOct   : STOctagon s -> Nat -> Int -> ST s (); addEqConstOct   o x c  = do addLeConstOct o x c; addGeConstOct o x c; whenST (c /= 0) (addNonZeroOct o x)
export addVarDiffOct   : STOctagon s -> Nat -> Nat -> Int -> ST s (); addVarDiffOct   o x y c = whenST (inOctRange c) (addSignedOct o x OctPos y OctPos c)
export addVarSumOct    : STOctagon s -> Nat -> Nat -> Int -> ST s (); addVarSumOct    o x y c = whenST (inOctRange c) (addSignedOct o x OctPos y OctNeg c)
export addVarNegSumOct : STOctagon s -> Nat -> Nat -> Int -> ST s (); addVarNegSumOct o x y c = whenST (inOctRange c) (addSignedOct o x OctNeg y OctPos c)
export addLeIntegerOct : STOctagon s -> Nat -> Integer -> ST s (); addLeIntegerOct o x hi = whenJustST (integerToOctInt hi) (addLeConstOct o x)
export addGeIntegerOct : STOctagon s -> Nat -> Integer -> ST s (); addGeIntegerOct o x lo = whenJustST (integerToOctInt lo) (addGeConstOct o x)
export addEqIntegerOct : STOctagon s -> Nat -> Integer -> ST s (); addEqIntegerOct o x c  = do whenJustST (integerToOctInt c) (\ci => do addLeConstOct o x ci; addGeConstOct o x ci); whenST (c /= 0) (addNonZeroOct o x)

export addAliasOct : STOctagon s -> Nat -> Nat -> ST s ()
addAliasOct oct@(MkSTOct _ _ _ _ _ nz _ _ _ _) x y = do
  addVarDiffOct oct x y 0; addVarDiffOct oct y x 0
  nzY <- containsST nz y; whenST nzY (addNonZeroOct oct x); nzX <- containsST nz x; whenST nzX (addNonZeroOct oct y)

-- O(1) bounds queries & active affine scan helpers
ifFeasibleOct : STOctagon s -> ST s Bool -> ST s Bool; ifFeasibleOct o a = do i <- octIsInfeasible o; ifST i (pure False) a
withOctSlot   : STOctagon s -> Nat -> a -> (Nat -> ST s a) -> ST s a; withOctSlot o x d f = do mx <- lookupVarOct o x; ifST (isJust mx) (f (fromMaybe 0 mx)) (pure d)
withOctSlots2 : STOctagon s -> Nat -> Nat -> a -> (Nat -> Nat -> ST s a) -> ST s a
withOctSlots2 oct x y def f = do mx <- lookupVarOct oct x; my <- lookupVarOct oct y; ifST (isJust mx && isJust my) (f (fromMaybe 0 mx) (fromMaybe 0 my)) (pure def)

forActiveAffs : STOctagon s -> (Nat -> AffDef -> ST s ()) -> ST s ()
forActiveAffs (MkSTOct _ nvr _ _ sk _ ad _ _ _) f = do
  nv <- readSTRef nvr; forRangeST 0 nv (\slot => do mk <- readSTArrayNat sk slot; whenJustST mk (\k => do md <- lookupST ad k; whenJustST md (f k)))

anyActiveAff : STOctagon s -> (Nat -> AffDef -> ST s Bool) -> ST s Bool
anyActiveAff (MkSTOct _ nvr _ _ sk _ ad _ _ _) p = do
  nv <- readSTRef nvr
  foldRangeST 0 nv False (\ok, slot => ifST ok (pure True) (do
    mk <- readSTArrayNat sk slot
    case mk of Nothing => pure False; Just k => do md <- lookupST ad k; case md of Nothing => pure False; Just d => p k d))

export querySignedOct : STOctagon s -> Nat -> OctSign -> Nat -> OctSign -> ST s OctBound
querySignedOct oct x sx y sy = ifST (x == y && sx == sy) (pure (OctFin 0)) (withOctSlots2 oct x y OctInf (\px, py => do
  v <- readPair oct (nodeOf px sx) (nodeOf py sy); pure (if v < octInf then OctFin v else OctInf)))

export queryVarDiffOct   : STOctagon s -> Nat -> Nat -> ST s OctBound; queryVarDiffOct   o x y = querySignedOct o x OctPos y OctPos
export queryVarSumOct    : STOctagon s -> Nat -> Nat -> ST s OctBound; queryVarSumOct    o x y = querySignedOct o x OctPos y OctNeg
export queryVarNegSumOct : STOctagon s -> Nat -> Nat -> ST s OctBound; queryVarNegSumOct o x y = querySignedOct o x OctNeg y OctPos
export queryUpperOct     : STOctagon s -> Nat -> ST s (Maybe Int); queryUpperOct o x = withOctSlot o x Nothing (\p => do v <- readPair o (p * 2) (S (p * 2)); pure (if v < octInf then Just (halfFloor v) else Nothing))
export queryLowerOct     : STOctagon s -> Nat -> ST s (Maybe Int); queryLowerOct o x = withOctSlot o x Nothing (\p => do v <- readPair o (S (p * 2)) (p * 2); pure (if v < octInf then Just (negate (halfFloor v)) else Nothing))
export queryBoundsOct    : STOctagon s -> Nat -> ST s (Maybe Int, Maybe Int); queryBoundsOct o x = do l <- queryLowerOct o x; h <- queryUpperOct o x; pure (l, h)

-- Affine definition transfer (reverse, triangular, and tiled indexing)

transferAffDef : STOctagon s -> Nat -> AffDef -> ST s ()
transferAffDef oct z (AffAddConst x c) = do addVarDiffOct oct z x c; addVarDiffOct oct x z (negate c)
transferAffDef oct z (AffSubConst c y) = do addVarSumOct oct z y c; addVarNegSumOct oct z y (negate c)
transferAffDef oct z (AffSub x y) = do
  (ly, hy) <- queryBoundsOct oct y; (lx, hx) <- queryBoundsOct oct x
  whenJustST ly (\lo => addVarDiffOct oct z x (negate lo)); whenJustST hy (addVarDiffOct oct x z)
  whenJustST hx (addVarSumOct oct z y); whenJustST lx (\lo => addVarNegSumOct oct z y (negate lo))
  dXY <- queryVarDiffOct oct x y; whenFin dXY (addLeConstOct oct z)
  dYX <- queryVarDiffOct oct y x; whenFin dYX (\d => addGeConstOct oct z (negate d))
transferAffDef oct z (AffAdd x y) = do
  (lx, hx) <- queryBoundsOct oct x; (ly, hy) <- queryBoundsOct oct y
  whenJustST ly (\lo => addVarDiffOct oct x z (negate lo)); whenJustST hy (addVarDiffOct oct z x)
  whenJustST lx (\lo => addVarDiffOct oct y z (negate lo)); whenJustST hx (addVarDiffOct oct z y)
  sHi <- queryVarSumOct oct x y;    whenFin sHi (addLeConstOct oct z)
  sLo <- queryVarNegSumOct oct x y; whenFin sLo (\l => addGeConstOct oct z (negate l))
  -- 1-step symbolic cancellation: m = n - x => (x + y) - n = y - m.
  forActiveAffs oct (\m, d => case d of
    AffSub n a => whenST (a == x || a == y) (do
      let other = if a == x then y else x
      u <- queryVarDiffOct oct other m; whenFin u (addVarDiffOct oct z n)
      l <- queryVarDiffOct oct m other; whenFin l (addVarDiffOct oct n z))
    _ => pure ())
transferAffDef oct z (AffFloorDivConst n b) =
  whenST (b > 0) (do
    _ <- internVarOct oct z; _ <- internVarOct oct n; (ln, hn) <- queryBoundsOct oct n
    whenJustST ln (\lo => do addGeIntegerOct oct z (floorDivPos (cast lo) (cast b)); whenST (lo >= 0) (addVarDiffOct oct z n 0))
    whenJustST hn (\hi => addLeIntegerOct oct z (floorDivPos (cast hi) (cast b))))
transferAffDef oct z (AffMulConst b stride) =
  whenST (stride > 0) (do
    (lb, hb) <- queryBoundsOct oct b
    whenJustST lb (\lo => do addGeIntegerOct oct z (cast lo * cast stride); whenST (lo >= 0) (addVarDiffOct oct b z 0))
    whenJustST hb (\hi => addLeIntegerOct oct z (cast hi * cast stride))
    -- Tiled bound: q = floor(n / stride) && b - q <= k => b*stride - n <= k*stride.
    forActiveAffs oct (\q, d => case d of
      AffFloorDivConst n s => whenST (s == stride) (do
        bq <- queryVarDiffOct oct b q
        whenFin bq (\k => whenJustST (integerToOctInt (cast k * cast stride)) (addVarDiffOct oct z n)))
      _ => pure ()))

export recordAffDefOct : STOctagon s -> Nat -> AffDef -> ST s ()
recordAffDefOct oct@(MkSTOct _ _ _ _ _ _ ad _ _ at) z def = do
  prev <- lookupST ad z; _ <- pushSTVec at (MkAffUndo z prev); insertST ad z def; transferAffDef oct z def

export refreshAffOct : STOctagon s -> Nat -> ST s ()
refreshAffOct oct@(MkSTOct _ _ _ _ _ _ ad _ _ _) z = do md <- lookupST ad z; whenJustST md (transferAffDef oct z)

-- Guard & symbolic entailment queries (every query gates on `ifFeasibleOct`)
export impliesLeOct : STOctagon s -> Nat -> Nat -> ST s Bool
impliesLeOct oct x y = ifFeasibleOct oct (ifST (x == y) (pure True) (withOctSlots2 oct x y False (\px, py => do v <- readPair oct (px * 2) (py * 2); pure (v <= 0))))
export impliesLtOct : STOctagon s -> Nat -> Nat -> ST s Bool
impliesLtOct oct x y = ifFeasibleOct oct (withOctSlots2 oct x y False (\px, py => do v <- readPair oct (px * 2) (py * 2); pure (v <= -1)))
export impliesEqOct       : STOctagon s -> Nat -> Nat -> ST s Bool; impliesEqOct       o x y = do a <- impliesLeOct o x y; ifST a (impliesLeOct o y x) (pure False)
export impliesDisjointOct : STOctagon s -> Nat -> Nat -> ST s Bool; impliesDisjointOct o x y = do a <- impliesLtOct o x y; ifST a (pure True) (impliesLtOct o y x)

export impliesNonZeroOct : STOctagon s -> Nat -> ST s Bool
impliesNonZeroOct oct@(MkSTOct _ _ _ _ _ nz _ _ _ _) x = ifFeasibleOct oct (do
  has <- containsST nz x
  ifST has (pure True) (withOctSlot oct x False (\p => do h <- readPair oct (p * 2) (S (p * 2)); l <- readPair oct (S (p * 2)) (p * 2); pure (h <= -2 || l <= -2))))

export impliesFitsByteOct : STOctagon s -> Nat -> ST s Bool
impliesFitsByteOct oct x = ifFeasibleOct oct (withOctSlot oct x False (\p => do l <- readPair oct (S (p * 2)) (p * 2); h <- readPair oct (p * 2) (S (p * 2)); pure (l <= 0 && h <= 510)))

export impliesInBoundsOct : STOctagon s -> (idx, len : Nat) -> ST s Bool
impliesInBoundsOct oct idx len = ifFeasibleOct oct (withOctSlots2 oct idx len False (\pi, pl => do nn <- readPair oct (S (pi * 2)) (pi * 2); lt <- readPair oct (pi * 2) (pl * 2); pure (nn <= 0 && lt <= -1)))

hasSubUpper : STOctagon s -> (target, sub, other : Nat) -> Int -> ST s Bool
hasSubUpper oct target sub other bound = anyActiveAff oct (\m, d => case d of
  AffSub n a => ifST (n == target && a == sub)
                  (do diff <- queryVarDiffOct oct other m; pure (case diff of OctFin c => c <= bound; OctInf => False))
                  (pure False)
  _ => pure False)

||| Proves `0 <= i + j < n` from octagonal sum bounds or `AffSub` cancellation.
export impliesSumInBoundsOct : STOctagon s -> (i, j, n : Nat) -> ST s Bool
impliesSumInBoundsOct oct i j n =
  ifFeasibleOct oct (do
    sLo <- queryVarNegSumOct oct i j
    ifST (case sLo of OctFin v => v <= 0; OctInf => False) (do
      sHi <- queryVarSumOct oct i j; loN <- queryLowerOct oct n
      ifST (case (sHi, loN) of (OctFin u, Just ln) => u < ln; _ => False) (pure True) (do
        c1 <- hasSubUpper oct n i j (-1); ifST c1 (pure True) (hasSubUpper oct n j i (-1))))
      (pure False))

||| Proves `0 <= b * stride + t < n` directly for tiled indexing (`stride > 0`).
export impliesTiledInBoundsOct : STOctagon s -> (b : Nat) -> (stride : Int) -> (t, n : Nat) -> ST s Bool
impliesTiledInBoundsOct oct b stride t n =
  ifFeasibleOct oct (ifST (stride <= 0) (pure False) (do
    loB <- queryLowerOct oct b; (loT, hiT) <- queryBoundsOct oct t
    let laneOk = case (loB, loT, hiT) of (Just lb, Just lt, Just ht) => lb >= 0 && lt >= 0 && ht < stride; _ => False
    ifST (not laneOk) (pure False) (anyActiveAff oct (\k, d => case d of
      AffFloorDivConst n' s => ifST (n' == n && s == stride) (impliesLtOct oct b k) (pure False)
      AffMulConst b' s      => ifST (b' == b && s == stride)
        (do diff <- queryVarDiffOct oct k n; pure (case diff of OctFin c => c <= negate stride; OctInf => False))
        (pure False)
      _ => pure False))))

export impliesInRangeOct : STOctagon s -> (off, cnt, sz : Nat) -> ST s Bool
impliesInRangeOct oct off cnt sz =
  ifFeasibleOct oct (do
    mo <- lookupVarOct oct off; mc <- lookupVarOct oct cnt; ms <- lookupVarOct oct sz
    ifST (isJust mo && isJust mc && isJust ms) (do
      let po = fromMaybe 0 mo; pc = fromMaybe 0 mc; ps = fromMaybe 0 ms
      oNN <- readPair oct (S (po * 2)) (po * 2); cNN <- readPair oct (S (pc * 2)) (pc * 2)
      oLeS <- readPair oct (po * 2) (ps * 2)
      ifST (oNN > 0 || cNN > 0 || oLeS > 0) (pure False) (do
        cHi2 <- readPair oct (pc * 2) (S (pc * 2)); oHi2 <- readPair oct (po * 2) (S (po * 2))
        cLeS <- readPair oct (pc * 2) (ps * 2);     sLo2 <- readPair oct (S (ps * 2)) (ps * 2)
        sumOC <- readPair oct (po * 2) (S (pc * 2))
        let direct = cHi2 <= 0 || (oHi2 <= 0 && cLeS <= 0)
              || (oLeS < octInf && cHi2 < octInf && satAddOct oLeS (halfFloor cHi2) <= 0)
              || (cLeS < octInf && oHi2 < octInf && satAddOct cLeS (halfFloor oHi2) <= 0)
              || (sumOC < octInf && sLo2 < octInf && satAddOct sumOC (halfFloor sLo2) <= 0)
        ifST direct (pure True) (do
          s1 <- hasSubUpper oct sz off cnt 0; ifST s1 (pure True) (hasSubUpper oct sz cnt off 0))))
      (pure False))
