-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Contract & oracle-based differential test suite for `STTables` and `STDbm`.
||| Tests growth/clear, worklist dedup/requeue/visit-once, union-find path
||| halving, bit-matrix Warshall closure, and DBM closure/contradiction/rollback
||| against independent pure reference models (100% total, tail-recursive).
module UOp.Pass.STTablesTest

import Data.Bits
import Data.List
import Data.Maybe
import Data.Nat
import Linear.ST
import System
import UOp.Pass.STTables
import UOp.Pass.STDbm

%hide Prelude.(>>)
%default total

-- Tail-recursive PRNG & pure reference helpers
nextSeed : Bits64 -> Bits64; nextSeed s = s * 6364136223846793005 + 1442695040888963407
-- Lemire O(1) total range reduction: ((u32 * m) >> 32) in [0, m) with zero division.
drawMod : Bits64 -> Bits64 -> (Nat, Bits64)
drawMod s m = let s1 = nextSeed s in (cast (prim__shr_Bits64 (prim__and_Bits64 (prim__shr_Bits64 s1 16) 0xffffffff * m) 32), s1)

wrapAdd : Nat -> Nat -> Nat -> Nat
wrapAdd x d m = let s = x + d in if s >= m then minus s m else s

revGo : List a -> List a -> List a
revGo [] acc = acc; revGo (x :: xs) acc = revGo xs (x :: acc)

assocGet : Nat -> List (Nat, a) -> Maybe a
assocGet _ [] = Nothing
assocGet k ((x, v) :: rest) = if k == x then Just v else assocGet k rest

assocDelGo : Nat -> List (Nat, a) -> List (Nat, a) -> List (Nat, a)
assocDelGo _ [] acc = revGo acc []
assocDelGo k ((x, v) :: rest) acc = if k == x then assocDelGo k rest acc else assocDelGo k rest ((x, v) :: acc)

assocSet : Nat -> a -> List (Nat, a) -> List (Nat, a); assocSet k v xs = (k, v) :: assocDelGo k xs []

natMem : Nat -> List Nat -> Bool
natMem _ [] = False; natMem k (x :: xs) = if k == x then True else natMem k xs

natAdd : Nat -> List Nat -> List Nat; natAdd k xs = if natMem k xs then xs else k :: xs

natDelGo : Nat -> List Nat -> List Nat -> List Nat
natDelGo _ [] acc = revGo acc []
natDelGo k (x :: xs) acc = if k == x then natDelGo k xs acc else natDelGo k xs (x :: acc)

eqListNat : List Nat -> List Nat -> Bool
eqListNat [] [] = True; eqListNat (x :: xs) (y :: ys) = if x == y then eqListNat xs ys else False; eqListNat _ _ = False

allList : (a -> Bool) -> List a -> Bool
allList _ [] = True; allList p (x :: xs) = if p x then allList p xs else False

isSortedStrict : List (Nat, a) -> Bool
isSortedStrict [] = True
isSortedStrict ((k, _) :: rest) = go k rest where
  go : Nat -> List (Nat, a) -> Bool
  go _ [] = True; go prev ((n, _) :: xs) = if prev < n then go n xs else False

-- 1. STNatMap & STIdTable differential oracle + edge cases

testNatMapAndIdTable : Either String String
testNatMapAndIdTable = runST (\s => do
  m <- newSTNatMap {s} 0
  ref <- newSTRef (the (List (Nat, Nat)) [])
  seedRef <- newSTRef (the Bits64 0x123456789abcdef1)
  okRef <- newSTRef True
  forRangeST 0 220 (\step => do
    sd <- readSTRef seedRef
    let (op, sd1) = drawMod sd 6; (k, sd2) = drawMod sd1 280; (v, sd3) = drawMod sd2 1000
    writeSTRef seedRef sd3; cur <- readSTRef ref
    ifST (op == 0 || op == 1) (do insertNatMap m k v; writeSTRef ref (assocSet k v cur))
      (ifST (op == 2) (do deleteNatMap m k; writeSTRef ref (assocDelGo k cur []))
        (ifST (op == 3)
          (do modifyNatMap m k (\mv => Just (case mv of Nothing => v; Just old => old + 1))
              let nxt = case assocGet k cur of Nothing => assocSet k v cur; Just old => assocSet k (old + 1) cur
              writeSTRef ref nxt)
          (ifST (op == 4 && prim__and_Bits64 (cast step) 31 == 0)
            (do clearNatMap m; writeSTRef ref [])
            (do got <- lookupNatMap m k; has <- containsNatMap m k
                let want = assocGet k cur
                whenST (got /= want || has /= isJust want) (writeSTRef okRef False))))))
  pairs <- toListNatMap m; vals <- valuesNatMap m; refM <- readSTRef ref
  let allMatch = isSortedStrict pairs && length pairs == length refM
        && allList (\(k, v) => assocGet k refM == Just v) pairs
        && eqListNat vals (foldl (\acc, (_, v) => v :: acc) (the (List Nat) []) (reverse pairs))
  cm <- newSTNatMap 2; consNatMap cm 70 1; consNatMap cm 70 2; consNatMap cm 70 3
  c70 <- lookupNatMapOr cm 70 []
  t0 <- newSTIdTable 0 (the Nat 9); r0 <- readIdTable t0 0; writeIdTable t0 0 5
  t <- fromPairsIdTable 16 (the Nat 10) [(0, 1), (15, 2), (16, 99), (99, 88)]
  modifyIdTable t 15 (+ 5); modifyIdTable t 16 (+ 5)
  a0 <- readIdTableOr t 0 0; a1 <- readIdTableOr t 1 0
  a15 <- readIdTableOr t 15 0; a16 <- readIdTable t 16
  tot <- foldIdTable (\acc, _, x => acc + x) 0 t
  fillIdTable t 3; tot2 <- foldIdTable (\acc, _, x => acc + x) 0 t
  ok <- readSTRef okRef
  pure (if ok && allMatch && eqListNat c70 [3, 2, 1] && isNothing r0 && a0 == 1 && a1 == 10 && a15 == 7
           && isNothing a16 && tot == 148 && tot2 == 48
          then Right "PASS: STNatMap + STIdTable (220-op oracle, growth, cons, cap=0)" else Left "FAIL: STNatMap + STIdTable"))

-- 2. STWorklist (Requeue fixpoint + VisitOnce reachability + edge cases)

testWorklist : Either String String
testWorklist = runST (\s => do
  w0 <- newSTWorklist {s} 0; p0 <- pushWorklist w0 0; pop0 <- popWorklist w0
  wl <- newSTWorklist 32
  a1 <- pushWorklist wl 5; a2 <- pushWorklist wl 5; aOob <- pushWorklist wl 32
  q5a <- isQueued wl 5; len1 <- worklistLen wl
  p5 <- popWorklist wl; q5b <- isQueued wl 5; a3 <- pushWorklist wl 5
  clearWorklist wl; emp <- worklistEmpty wl
  -- Cyclic 32-node max-label fixpoint vs 32-pass Bellman-Ford oracle
  lbl <- newSTIdTable 32 (the Nat 0); writeIdTable lbl 0 100; _ <- pushWorklist wl 0
  drainWorklist 4096 wl (\u => do
    lu <- readIdTableOr lbl u 0
    whenST (lu > 1) (do
      let nxt = pred lu; v1 = wrapAdd u 1 32; v2 = wrapAdd u 7 32
      l1 <- readIdTableOr lbl v1 0
      whenST (nxt > l1) (do writeIdTable lbl v1 nxt; _ <- pushWorklist wl v1; pure ())
      whenST (u < 20) (do l2 <- readIdTableOr lbl v2 0
                          whenST (nxt > l2) (do writeIdTable lbl v2 nxt; _ <- pushWorklist wl v2; pure ()))))
  bf <- newSTIdTable 32 (the Nat 0); writeIdTable bf 0 100
  forRangeST 0 32 (\_ => forRangeST 0 32 (\u => do
    lu <- readIdTableOr bf u 0
    whenST (lu > 1) (do
      let nxt = pred lu; v1 = wrapAdd u 1 32; v2 = wrapAdd u 7 32
      l1 <- readIdTableOr bf v1 0; whenST (nxt > l1) (writeIdTable bf v1 nxt)
      whenST (u < 20) (do l2 <- readIdTableOr bf v2 0; whenST (nxt > l2) (writeIdTable bf v2 nxt)))))
  bfEq <- foldRangeST 0 32 True (\acc, i => do
    x <- readIdTableOr lbl i 0; y <- readIdTableOr bf i 0; pure (acc && x == y))
  -- VisitOnce across 96 nodes (crosses 64-bit word boundary)
  vw <- newVisitWorklist 96
  vPush1 <- pushWorklist vw 0; vPop <- popVisitOnce vw; vRePush <- pushWorklist vw 0
  clearWorklist vw; _ <- pushWorklist vw 0; cntRef <- newSTRef (the Nat 0)
  drainVisitOnce vw (\u => do
    modifySTRef cntRef S
    _ <- pushWorklist vw (wrapAdd u 2 96); _ <- pushWorklist vw (wrapAdd u 6 96); pure ())
  visCnt <- readSTRef cntRef; bitCnt <- countBitsST (visitedSet vw)
  visEvenOk <- foldRangeST 0 96 True (\acc, i => do
    v <- isVisited vw i; pure (acc && v == (prim__and_Bits64 (cast i) 1 == 0)))
  pure (if not p0 && isNothing pop0 && a1 && not a2 && not aOob && q5a && len1 == 1 && p5 == Just 5 && not q5b && a3
           && emp && bfEq && vPush1 && vPop == Just 0 && not vRePush && visCnt == 48 && bitCnt == 48 && visEvenOk
          then Right "PASS: STWorklist (Requeue Bellman-Ford + VisitOnce 96-node cycle)" else Left "FAIL: STWorklist"))

-- 3. STUnionFind differential oracle + path-halving chain + reset

recolor : Nat -> Nat -> List (Nat, Nat) -> List (Nat, Nat) -> List (Nat, Nat)
recolor _ _ [] acc = revGo acc []
recolor old new ((k, c) :: rest) acc = recolor old new rest ((k, if c == old then new else c) :: acc)

countColor : Nat -> List (Nat, Nat) -> Nat -> Nat
countColor _ [] acc = acc; countColor t ((_, c) :: rest) acc = countColor t rest (if c == t then S acc else acc)

initColors : Nat -> List (Nat, Nat) -> List (Nat, Nat)
initColors Z acc = acc; initColors (S k) acc = initColors k ((k, k) :: acc)

testUnionFind : Either String String
testUnionFind = runST (\s => do
  uf0 <- newSTUnionFind {s} 0
  u0 <- unionUF uf0 0 0; f0 <- findUF uf0 3; s0 <- classSizeUF uf0 3; c0 <- numComponentsUF uf0
  uf <- newSTUnionFind 64
  forRangeST 0 63 (\i => do _ <- unionUF uf i (S i); pure ())
  sameEnd <- sameClassUF uf 0 63; sz0 <- classSizeUF uf 0; nc1 <- numComponentsUF uf
  rA <- findUF uf 0; rB <- findUF uf 0
  resetUF uf; ncReset <- numComponentsUF uf; szReset <- classSizeUF uf 0
  colRef <- newSTRef (initColors 40 []); compRef <- newSTRef (the Nat 40)
  ufR <- newSTUnionFind 40; seedRef <- newSTRef (the Bits64 0xfeedfacecafebeef); okRef <- newSTRef True
  forRangeST 0 240 (\_ => do
    sd <- readSTRef seedRef
    let (x, sd1) = drawMod sd 40; (y, sd2) = drawMod sd1 40; (act, sd3) = drawMod sd2 3
    writeSTRef seedRef sd3; cols <- readSTRef colRef
    let cx = fromMaybe x (assocGet x cols); cy = fromMaybe y (assocGet y cols)
    ifST (act == 0)
      (do merged <- unionUF ufR x y
          ifST (cx == cy) (whenST merged (writeSTRef okRef False))
            (do whenST (not merged) (writeSTRef okRef False)
                writeSTRef colRef (recolor cy cx cols []); modifySTRef compRef pred))
      (do sm <- sameClassUF ufR x y; sz <- classSizeUF ufR x
          nc <- numComponentsUF ufR; wantNc <- readSTRef compRef
          whenST (sm /= (cx == cy) || sz /= countColor cx cols 0 || nc /= wantNc) (writeSTRef okRef False)))
  ok <- readSTRef okRef
  pure (if not u0 && f0 == 3 && s0 == 1 && c0 == 0 && sameEnd && sz0 == 64 && nc1 == 1 && rA == rB && ncReset == 64
           && szReset == 1 && ok
          then Right "PASS: STUnionFind (64-chain path halving + 240-op partition oracle)" else Left "FAIL: STUnionFind"))

-- 4. STBitMatrix row-op differential oracle + 70-node Warshall transitive closure

testBitMatrix : Either String String
testBitMatrix = runST (\s => do
  m0 <- newSTBitMatrix {s} 0 70; setMatrixBit m0 0 0; t0 <- testMatrixBit m0 0 0
  bm <- newSTBitMatrix 12 130; ref <- newSTIdTable 12 (the (List Nat) [])
  seedRef <- newSTRef (the Bits64 0x9e3779b97f4a7c15); okRef <- newSTRef True
  forRangeST 0 180 (\_ => do
    sd <- readSTRef seedRef
    let (op, sd1) = drawMod sd 7; (r1, sd2) = drawMod sd1 12
        (r2, sd3) = drawMod sd2 12; (c, sd4) = drawMod sd3 130
    writeSTRef seedRef sd4; l1 <- readIdTableOr ref r1 []; l2 <- readIdTableOr ref r2 []
    ifST (op == 0 || op == 1) (do setMatrixBit bm r1 c; writeIdTable ref r1 (natAdd c l1))
      (ifST (op == 2) (do clearMatrixBit bm r1 c; writeIdTable ref r1 (natDelGo c l1 []))
        (ifST (op == 3)
          (do chg <- orMatrixRow bm r1 r2
              let merged = foldl (\acc, x => natAdd x acc) l1 l2
                  wantChg = r1 /= r2 && length merged /= length l1
              writeIdTable ref r1 (if r1 == r2 then l1 else merged)
              whenST (chg /= wantChg) (writeSTRef okRef False))
          (ifST (op == 4) (do diffMatrixRow bm r1 r2; writeIdTable ref r1 (foldl (\acc, x => natDelGo x acc []) l1 l2))
            (ifST (op == 5)
              (do andMatrixRow bm r1 r2
                  whenST (r1 /= r2) (writeIdTable ref r1 (foldl (\acc, x => if natMem x l2 then x :: acc else acc) [] l1)))
              (do copyMatrixRow bm r1 r2; whenST (r1 /= r2) (writeIdTable ref r1 l2)))))))
  forRangeST 0 12 (\r => do
    want <- readIdTableOr ref r []; cnt <- rowCountMatrix bm r; emp <- rowIsEmptyMatrix bm r
    whenST (cnt /= length want || emp /= null want) (writeSTRef okRef False)
    seenRef <- newSTRef (the (List Nat) [])
    forEachRowBit bm r (\c => modifySTRef seenRef (c ::))
    got <- map (\xs => revGo xs []) (readSTRef seenRef)
    whenST (length got /= length want || not (allList (\c => natMem c want) got)) (writeSTRef okRef False))
  -- 70-node Warshall closure (crossing word boundary) vs independent VisitOnce BFS
  g <- newSTBitMatrix 70 70; adj <- newSTIdTable 70 (the (List Nat) []); sdG <- newSTRef (the Bits64 0x0123456789abcdef)
  forRangeST 0 110 (\_ => do
    sd <- readSTRef sdG; let (u, sd1) = drawMod sd 70; (v, sd2) = drawMod sd1 70
    writeSTRef sdG sd2; setMatrixBit g u v; modifyIdTable adj u (natAdd v))
  setMatrixBit g 0 33; modifyIdTable adj 0 (natAdd 33); setMatrixBit g 33 69; modifyIdTable adj 33 (natAdd 69)
  setMatrixBit g 69 0; modifyIdTable adj 69 (natAdd 0); transitiveClosureMatrix g; bfs <- newVisitWorklist 70
  forRangeST 0 70 (\src => do
    clearWorklist bfs; ns0 <- readIdTableOr adj src []; pushAllWorklist bfs ns0
    drainVisitOnce bfs (\u => do ns <- readIdTableOr adj u []; pushAllWorklist bfs ns)
    forRangeST 0 70 (\dst => do
      got <- testMatrixBit g src dst; want <- isVisited bfs dst; whenST (got /= want) (writeSTRef okRef False)))
  ok <- readSTRef okRef
  pure (if not t0 && ok
          then Right "PASS: STBitMatrix (180-op 12x130 row oracle + 70-node Warshall closure)" else Left "FAIL: STBitMatrix"))

-- 5. STDbm: pure mathematical Floyd-Warshall oracle + targeted edge/soundness tests

minOpt : Maybe Integer -> Maybe Integer -> Maybe Integer
minOpt Nothing b = b; minOpt a Nothing = a; minOpt (Just a) (Just b) = Just (if a <= b then a else b)

record PureDbm where
  constructor MkPureDbm
  edges : List (Nat, Maybe Integer); nz : List Nat; bad : Bool

pAt : PureDbm -> Nat -> Nat -> Maybe Integer
pAt p i j = case assocGet (i * 8 + j) p.edges of Just v => v; Nothing => if i == j then Just 0 else Nothing

-- Structurally total countdown Floyd-Warshall over 8x8 Integer DBM
pClose : PureDbm -> PureDbm
pClose p0 = if p0.bad then p0 else loopK 8 p0 where
  loopJ : Nat -> Nat -> Integer -> Nat -> PureDbm -> PureDbm
  loopJ _ _ _ Z p = p
  loopJ k i aik (S j) p =
    case pAt p k j of
      Nothing => loopJ k i aik j p
      Just bkj =>
        let cand = aik + bkj; bad' = p.bad || (i == j && cand < 0)
            p1 = case pAt p i j of
                   Just cur => if cand < cur then MkPureDbm (assocSet (i * 8 + j) (Just cand) p.edges) p.nz bad' else MkPureDbm p.edges p.nz bad'
                   Nothing  => MkPureDbm (assocSet (i * 8 + j) (Just cand) p.edges) p.nz bad'
        in loopJ k i aik j p1
  loopI : Nat -> Nat -> PureDbm -> PureDbm
  loopI _ Z p = p
  loopI k (S i) p = case pAt p i k of Nothing => loopI k i p; Just aik => loopI k i (loopJ k i aik 8 p)
  loopK : Nat -> PureDbm -> PureDbm
  loopK Z p = p; loopK (S k) p = if p.bad then p else loopK k (loopI k 8 p)

pAddDiff : Nat -> Nat -> Integer -> PureDbm -> PureDbm
pAddDiff u v c p = if p.bad then p else pClose (MkPureDbm (assocSet (u * 8 + v) (minOpt (pAt p u v) (Just c)) p.edges) p.nz p.bad)

pLeC : Maybe Integer -> Integer -> Bool
pLeC (Just a) c = a <= c; pLeC Nothing _ = False

testDbmContractsAndOracle : Either String String
testDbmContractsAndOracle = runST (\s => do
  dbm <- newSTDbm {s}
  addGeConstDbm dbm 1 0; addVarDiffDbm dbm 1 2 0; addVarDiffDbm dbm 2 3 (-1); addVarDiffDbm dbm 3 4 0
  ib14 <- impliesInBoundsDbm dbm 1 4; disj13 <- impliesDisjointDbm dbm 1 3
  intDisj <- impliesIntervalsDisjointDbm dbm 1 3 3 4; intUnint <- impliesIntervalsDisjointDbm dbm 90 91 91 92
  addEqConstDbm dbm 5 200; fb5 <- impliesFitsByteDbm dbm 5; nz5 <- impliesNonZeroDbm dbm 5
  addAliasDbm dbm 6 5; eq56 <- impliesEqDbm dbm 5 6; nz6 <- impliesNonZeroDbm dbm 6
  addGeConstDbm dbm 10 0; addLeConstDbm dbm 10 5; addGeConstDbm dbm 11 0; addLeConstDbm dbm 11 10
  addGeConstDbm dbm 12 15; addVarDiffDbm dbm 10 12 0; irOk <- impliesInRangeDbm dbm 10 11 12
  infOk <- withDbmScope dbm (do
    addLeConstDbm dbm 1 (-1); inf <- dbmIsInfeasible dbm
    g1 <- impliesInBoundsDbm dbm 1 4; g2 <- impliesNonZeroDbm dbm 5; g3 <- impliesFitsByteDbm dbm 5
    g4 <- impliesInRangeDbm dbm 10 11 12; g5 <- impliesLeDbm dbm 1 1; g6 <- impliesDisjointDbm dbm 1 3
    pure (inf && not g1 && not g2 && not g3 && not g4 && not g5 && not g6))
  stillFeas <- dbmIsInfeasible dbm; stillIb <- impliesInBoundsDbm dbm 1 4
  resetDbm dbm; dimR <- dbmDim dbm
  addEqIntegerDbm dbm 500 1000000000000000000000000000000; nzHuge <- impliesNonZeroDbm dbm 500
  resetDbm dbm; forRangeST 1 48 (\k => do _ <- internVarDbm dbm k; pure ())
  dimFull <- dbmDim dbm; extraSlot <- internVarDbm dbm 999
  addEqConstDbm dbm 999 7; nzExtra <- impliesNonZeroDbm dbm 999
  -- Differential oracle: 35 random scenarios with nested scopes vs PureDbm
  resetDbm dbm; seedRef <- newSTRef (the Bits64 0xdeadbeef12345678); okRef <- newSTRef True
  forRangeST 0 35 (\_ => do
    resetDbm dbm; pRef <- newSTRef (MkPureDbm [] [] False)
    forRangeST 0 7 (\_ => do
      sd <- readSTRef seedRef
      let (op, sd1) = drawMod sd 5; (x, sd2) = drawMod sd1 7; (y, sd3) = drawMod sd2 7
          (raw, sd4) = drawMod sd3 41; vx = S x; vy = S y; c : Int = cast raw - 15
      writeSTRef seedRef sd4; p <- readSTRef pRef
      ifST (op == 0) (do addLeConstDbm dbm vx c; writeSTRef pRef (pAddDiff vx 0 (cast c) p))
        (ifST (op == 1) (do addGeConstDbm dbm vx c; writeSTRef pRef (pAddDiff 0 vx (negate (cast c)) p))
          (ifST (op == 2) (do addVarDiffDbm dbm vx vy c; writeSTRef pRef (pAddDiff vx vy (cast c) p))
            (ifST (op == 3) (do addEqConstDbm dbm vx c
                                let p1 = pAddDiff 0 vx (negate (cast c)) (pAddDiff vx 0 (cast c) p)
                                writeSTRef pRef (if c /= 0 then { nz := natAdd vx p1.nz } p1 else p1))
              (do addNonZeroDbm dbm vx; writeSTRef pRef ({ nz := natAdd vx p.nz } p))))))
    outerP <- readSTRef pRef
    withDbmScope dbm (do
      pInRef <- newSTRef outerP
      forRangeST 0 4 (\_ => do
        sd <- readSTRef seedRef
        let (x, sd1) = drawMod sd 7; (y, sd2) = drawMod sd1 7; (raw, sd3) = drawMod sd2 25
            vx = S x; vy = S y; c : Int = cast raw - 10
        writeSTRef seedRef sd3; addVarDiffDbm dbm vx vy c; modifySTRef pInRef (pAddDiff vx vy (cast c)))
      pIn <- readSTRef pInRef; infIn <- dbmIsInfeasible dbm
      whenST (infIn /= pIn.bad) (writeSTRef okRef False)
      whenST (not pIn.bad) (forRangeST 1 8 (\i => forRangeST 1 8 (\j => do
        got <- queryVarDiffDbm dbm i j
        let want = case pAt pIn i j of Nothing => DbmInf; Just w => DbmFin (cast w)
        whenST (got /= want) (writeSTRef okRef False)))))
    infOut <- dbmIsInfeasible dbm; whenST (infOut /= outerP.bad) (writeSTRef okRef False)
    forRangeST 1 8 (\i => do
      nzG <- impliesNonZeroDbm dbm i; fbG <- impliesFitsByteDbm dbm i
      let wantNz = not outerP.bad && (natMem i outerP.nz || pLeC (pAt outerP i 0) (-1) || pLeC (pAt outerP 0 i) (-1))
          wantFb = not outerP.bad && pLeC (pAt outerP 0 i) 0 && pLeC (pAt outerP i 0) 255
      whenST (nzG /= wantNz || fbG /= wantFb) (writeSTRef okRef False)
      forRangeST 1 8 (\j => do
        ibG <- impliesInBoundsDbm dbm i j
        let wantIb = not outerP.bad && pLeC (pAt outerP 0 i) 0 && pLeC (pAt outerP i j) (-1)
        whenST (ibG /= wantIb) (writeSTRef okRef False))))
  ok <- readSTRef okRef
  pure (if ib14 && disj13 && intDisj && intUnint && fb5 && nz5 && eq56 && nz6 && irOk && infOk && not stillFeas
           && stillIb && dimR == 1 && nzHuge && dimFull == 48 && isNothing extraSlot && nzExtra && ok
          then Right "PASS: STDbm (guards, disjointness, 48-cap, rollback, 35-scenario FW oracle)" else Left "FAIL: STDbm"))

report : List (Either String String) -> Bool -> IO Bool
report [] ok = pure ok
report (Right msg :: rest) ok = do _ <- putStrLn msg; report rest ok
report (Left  msg :: rest) _  = do _ <- putStrLn msg; report rest False
export main : IO ()
main = do
  ok <- report [testNatMapAndIdTable, testWorklist, testUnionFind, testBitMatrix, testDbmContractsAndOracle] True
  if ok then putStrLn "ALL STTables + STDbm TESTS PASSED" else exitFailure
