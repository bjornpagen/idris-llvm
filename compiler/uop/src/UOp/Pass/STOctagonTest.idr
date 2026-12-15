-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Contract, differential-oracle, and bit-exact verification suite for
||| `UOp.Pass.STOctagon` and `UOp.Pass.DivConst` (total, dual-host Chez + LLVM).
module UOp.Pass.STOctagonTest

import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types
import UOp.Pass.STOctagon
import UOp.Pass.DivConst
import UOp.Pass.Rewrite
import UOp.TargetProofs

%hide Prelude.(>>)
%default total

-- Shared PRNG & pure association helpers (tail-recursive, zero-division Lemire draw)
nextSeed : Bits64 -> Bits64; nextSeed s = s * 6364136223846793005 + 1442695040888963407
drawMod : Bits64 -> Bits64 -> (Nat, Bits64)
drawMod s m = let s1 = nextSeed s in (cast (prim__shr_Bits64 (prim__and_Bits64 (prim__shr_Bits64 s1 16) 0xffffffff * m) 32), s1)
allL : (a -> Bool) -> List a -> Bool; allL _ [] = True; allL p (x :: xs) = if p x then allL p xs else False
assocGet : Nat -> List (Nat, a) -> Maybe a; assocGet _ [] = Nothing; assocGet k ((x, v) :: r) = if k == x then Just v else assocGet k r
assocSet : Nat -> a -> List (Nat, a) -> List (Nat, a)
assocSet k v xs = (k, v) :: go xs [] where
  go : List (Nat, a) -> List (Nat, a) -> List (Nat, a)
  go [] acc = reverse acc; go ((x, y) :: r) acc = if x == k then go r acc else go r ((x, y) :: acc)

-- 1. STOctagon: parity tightening, integer contradictions, scopes, 16-cap, overflow
testOctParityAndScopes : Either String String
testOctParityAndScopes = runST (\s => do
  oct <- newSTOctagon {s}
  -- Parity tightening: 2x <= 5 => x <= 2; -2x <= -1 => x >= 1; 2y <= -1 => y <= -1
  _ <- internVarOct oct 1; _ <- internVarOct oct 2
  addSignedOct oct 1 OctPos 1 OctNeg 5; hi1 <- queryUpperOct oct 1
  addSignedOct oct 1 OctNeg 1 OctPos (-1); lo1 <- queryLowerOct oct 1
  addSignedOct oct 2 OctPos 2 OctNeg (-1); hi2 <- queryUpperOct oct 2
  nz2 <- impliesNonZeroOct oct 2; nz1 <- impliesNonZeroOct oct 1
  -- Classic R-feasible, Z-infeasible octagon: x+y<=1, x-y<=0, y-x<=0, -x-y<=-1
  infOk <- withOctScope oct (do
    addVarSumOct oct 3 4 1; addVarDiffOct oct 3 4 0; addVarDiffOct oct 4 3 0; addVarNegSumOct oct 3 4 (-1)
    inf <- octIsInfeasible oct
    g1 <- impliesInBoundsOct oct 1 2; g2 <- impliesNonZeroOct oct 1
    g3 <- impliesFitsByteOct oct 1;   g4 <- impliesLeOct oct 1 1
    pure (inf && not g1 && not g2 && not g3 && not g4))
  -- Rollback restored exact outer state & nested scopes
  outerFeas <- map not (octIsInfeasible oct); nvOut <- octNumVars oct
  hi1A <- queryUpperOct oct 1; lo1A <- queryLowerOct oct 1
  nestOk <- withOctScope oct (do
    addEqConstOct oct 5 42; recordAffDefOct oct 6 (AffAddConst 5 1)
    innerOk <- withOctScope oct (do addLeConstOct oct 6 10; octIsInfeasible oct)
    feasMid <- map not (octIsInfeasible oct); hi6 <- queryUpperOct oct 6
    pure (innerOk && feasMid && hi6 == Just 43))
  nvAfterNest <- octNumVars oct; v5Gone <- map isNothing (lookupVarOct oct 5)
  -- Huge Integer bounds & 16-variable cluster capacity
  resetOct oct; nv0 <- octNumVars oct
  addEqIntegerOct oct 500 1000000000000000000000000000000; nzHuge <- impliesNonZeroOct oct 500
  addGeConstOct oct 1 (negate octMaxBound); addLeConstOct oct 1 octMaxBound
  (loMax, hiMax) <- queryBoundsOct oct 1; feasMax <- map not (octIsInfeasible oct)
  resetOct oct; forRangeST 1 17 (\k => do _ <- internVarOct oct k; pure ())
  nvFull <- octNumVars oct; extra <- internVarOct oct 999
  addEqConstOct oct 999 7; nzExtra <- impliesNonZeroOct oct 999
  pure (if hi1 == Just 2 && lo1 == Just 1 && hi2 == Just (-1) && nz1 && nz2 && infOk && outerFeas
           && nvOut == 2 && hi1A == Just 2 && lo1A == Just 1 && nestOk && nvAfterNest == 2 && v5Gone
           && nv0 == 0 && nzHuge && loMax == Just (negate octMaxBound) && hiMax == Just octMaxBound
           && feasMax && nvFull == 16 && isNothing extra && nzExtra
          then Right "PASS: STOctagon parity tightening, Z-contradictions, nested rollback, 16-cap"
          else Left "FAIL: STOctagon parity/scopes"))

-- 2. STOctagon: reverse (n-1-i), triangular (i+j<n), tiled (b*B+t<n), standard guards
testOctSymbolicBounds : Either String String
testOctSymbolicBounds = runST (\s => do
  oct <- newSTOctagon {s}
  -- Reverse Form A: 0 <= i < n, m = n - 1, rev = m - i; negative check revBad = n - i
  revA <- withOctScope oct (do
    addGeConstOct oct 1 0; addVarDiffOct oct 1 2 (-1)
    recordAffDefOct oct 3 (AffAddConst 2 (-1)); recordAffDefOct oct 4 (AffSub 3 1)
    ok <- impliesInBoundsOct oct 4 2; recordAffDefOct oct 5 (AffSub 2 1); bad <- impliesInBoundsOct oct 5 2
    pure (ok && not bad))
  -- Reverse Form B (t = n - i, rev = t - 1) & Form C (constant N = 10, rev = 9 - i)
  revB <- withOctScope oct (do
    addGeConstOct oct 1 0; addVarDiffOct oct 1 2 (-1)
    recordAffDefOct oct 3 (AffSub 2 1); recordAffDefOct oct 4 (AffAddConst 3 (-1)); impliesInBoundsOct oct 4 2)
  revC <- withOctScope oct (do
    addEqConstOct oct 2 10; addGeConstOct oct 1 0; addVarDiffOct oct 1 2 (-1)
    recordAffDefOct oct 4 (AffSubConst 9 1); impliesInBoundsOct oct 4 2)
  -- Causal / Triangular: 0 <= i, rem = n - i, 0 <= j < rem, idx = i + j
  triSym <- withOctScope oct (do
    addGeConstOct oct 1 0; addGeConstOct oct 2 0; recordAffDefOct oct 4 (AffSub 3 1); addVarDiffOct oct 2 4 (-1)
    recordAffDefOct oct 5 (AffAdd 1 2); a <- impliesInBoundsOct oct 5 3; b <- impliesSumInBoundsOct oct 1 2 3; pure (a && b))
  triConst <- withOctScope oct (do
    addEqConstOct oct 3 16; addGeConstOct oct 1 0; addGeConstOct oct 2 0; addVarSumOct oct 1 2 15
    recordAffDefOct oct 5 (AffAdd 1 2); a <- impliesInBoundsOct oct 5 3; b <- impliesSumInBoundsOct oct 1 2 3; pure (a && b))
  triBad <- withOctScope oct (do
    addGeConstOct oct 1 0; addGeConstOct oct 2 0; recordAffDefOct oct 4 (AffSub 3 1); addVarDiffOct oct 2 4 0
    recordAffDefOct oct 5 (AffAdd 1 2); a <- impliesInBoundsOct oct 5 3; b <- impliesSumInBoundsOct oct 1 2 3; pure (not a && not b))
  -- Tiled indexing: q = floor(n/8), 0 <= b < q, base = b*8, 0 <= t < 8, idx = base + t + off-by-one checks
  tileOk <- withOctScope oct (do
    addGeConstOct oct 1 0; recordAffDefOct oct 2 (AffFloorDivConst 1 8)
    addGeConstOct oct 3 0; addVarDiffOct oct 3 2 (-1); recordAffDefOct oct 4 (AffMulConst 3 8)
    addGeConstOct oct 5 0; addLeConstOct oct 5 7; recordAffDefOct oct 6 (AffAdd 4 5)
    a <- impliesInBoundsOct oct 6 1; b <- impliesTiledInBoundsOct oct 3 8 5 1
    addGeConstOct oct 7 0; addLeConstOct oct 7 8; recordAffDefOct oct 8 (AffAdd 4 7)
    bad1 <- impliesInBoundsOct oct 8 1; bad2 <- impliesTiledInBoundsOct oct 3 8 7 1
    pure (a && b && not bad1 && not bad2))
  tileNeg <- withOctScope oct (do
    addGeConstOct oct 1 0; recordAffDefOct oct 2 (AffFloorDivConst 1 8)
    addGeConstOct oct 3 0; addVarDiffOct oct 3 2 0; recordAffDefOct oct 4 (AffMulConst 3 8)
    addGeConstOct oct 5 0; addLeConstOct oct 5 7; recordAffDefOct oct 6 (AffAdd 4 5)
    a <- impliesInBoundsOct oct 6 1; b <- impliesTiledInBoundsOct oct 3 8 5 1; pure (not a && not b))
  -- Standard guards: GuardInRange (native octagon sum & symbolic sub), NonZero, FitsByte
  guardsOk <- withOctScope oct (do
    addGeConstOct oct 1 0; addGeConstOct oct 2 0; addVarSumOct oct 1 2 64; addGeConstOct oct 3 64
    irSum <- impliesInRangeOct oct 1 2 3
    addGeConstOct oct 4 0; addGeConstOct oct 5 0; recordAffDefOct oct 7 (AffSub 6 4)
    addVarDiffOct oct 5 7 0; addVarDiffOct oct 4 6 0; irSym <- impliesInRangeOct oct 4 5 6
    addGeConstOct oct 8 0; addLeConstOct oct 8 255; fbOk <- impliesFitsByteOct oct 8
    addGeConstOct oct 9 0; addLeConstOct oct 9 256; fbBad <- impliesFitsByteOct oct 9
    addEqConstOct oct 10 5; addAliasOct oct 11 10; eq1011 <- impliesEqOct oct 10 11; nz11 <- impliesNonZeroOct oct 11
    pure (irSum && irSym && fbOk && not fbBad && eq1011 && nz11))
  pure (if revA && revB && revC && triSym && triConst && triBad && tileOk && tileNeg && guardsOk
          then Right "PASS: STOctagon symbolic reverse (n-1-i), triangular (i+j<n), tiled (b*B+t<n), guards"
          else Left "FAIL: STOctagon symbolic bounds"))

-- 3. STOctagon differential oracle: independent pure Integer tight-closure Octagon (4 vars = 8 nodes)
pEvenFloor : Integer -> Integer; pEvenFloor x = if x `mod` 2 == 0 then x else x - 1
pHalfFloor : Integer -> Integer; pHalfFloor x = pEvenFloor x `div` 2
pNeg : Nat -> Nat; pNeg i = cast (prim__xor_Int (cast i) 1)
minOptI : Maybe Integer -> Maybe Integer -> Maybe Integer; minOptI Nothing b = b; minOptI a Nothing = a; minOptI (Just a) (Just b) = Just (min a b)

record PureOct where { constructor MkPureOct; cells : List (Nat, Maybe Integer); bad : Bool }
pAt  : PureOct -> Nat -> Nat -> Maybe Integer; pAt p i j = case assocGet (i * 8 + j) p.cells of Just v => v; Nothing => if i == j then Just 0 else Nothing
pSet : Nat -> Nat -> Maybe Integer -> PureOct -> PureOct; pSet i j v p = { cells := assocSet (i * 8 + j) v p.cells } p

pCloseOct : PureOct -> PureOct
pCloseOct p0 = if p0.bad then p0 else let p1 = fwK 8 p0 in if p1.bad then p1 else strengthen 8 (tighten 8 p1) where
  fwJ : Nat -> Nat -> Integer -> Nat -> PureOct -> PureOct
  fwJ _ _ _ Z p = p
  fwJ k i aik (S j) p = case pAt p k j of
    Nothing => fwJ k i aik j p
    Just bkj => let c = aik + bkj; b' = p.bad || (i == j && c < 0)
                    p' = case pAt p i j of Just cur => if c < cur then pSet i j (Just c) ({ bad := b' } p) else { bad := b' } p
                                           Nothing  => pSet i j (Just c) ({ bad := b' } p)
                in fwJ k i aik j p'
  fwI : Nat -> Nat -> PureOct -> PureOct; fwI _ Z p = p; fwI k (S i) p = case pAt p i k of Nothing => fwI k i p; Just aik => fwI k i (fwJ k i aik 8 p)
  fwK : Nat -> PureOct -> PureOct; fwK Z p = p; fwK (S k) p = if p.bad then p else fwK k (fwI k 8 p)
  tighten : Nat -> PureOct -> PureOct
  tighten Z p = checkF 4 p where
    checkF : Nat -> PureOct -> PureOct; checkF Z q = q
    checkF (S v) q = checkF v ({ bad := case (pAt q (v * 2) (S (v * 2)), pAt q (S (v * 2)) (v * 2)) of (Just h, Just l) => q.bad || (h + l < 0); _ => q.bad } q)
  tighten (S i) p = let ci = pNeg i in tighten i (case pAt p i ci of Just v => pSet i ci (Just (pEvenFloor v)) p; Nothing => p)
  strengthen : Nat -> PureOct -> PureOct
  strengthen Z p = p
  strengthen (S i) p = if p.bad then p else case pAt p i (pNeg i) of
    Nothing => strengthen i p
    Just hiI => strengthen i (strJ i (pHalfFloor hiI) 8 p) where
      strJ : Nat -> Integer -> Nat -> PureOct -> PureOct; strJ _ _ Z q = q
      strJ ii bi (S j) q = if ii == j then strJ ii bi j q else case pAt q (pNeg j) j of
        Nothing => strJ ii bi j q; Just loJ => strJ ii bi j (pSet ii j (minOptI (pAt q ii j) (Just (bi + pHalfFloor loJ))) q)

pAddEdge : Nat -> Nat -> Integer -> PureOct -> PureOct
pAddEdge u v c p = if p.bad then p else
  let du = pNeg v; dv = pNeg u; p1 = pSet u v (minOptI (pAt p u v) (Just c)) p
  in pCloseOct (pSet du dv (minOptI (pAt p1 du dv) (Just c)) p1)

testOctDiffOracle : Either String String
testOctDiffOracle = runST (\s => do
  oct <- newSTOctagon {s}; seedRef <- newSTRef (the Bits64 0xc0ffee1234567891); okRef <- newSTRef True
  forRangeST 0 35 (\_ => do
    resetOct oct; pRef <- newSTRef (MkPureOct [] False)
    forRangeST 0 6 (\_ => do
      sd <- readSTRef seedRef
      let (op, s1) = drawMod sd 5; (x, s2) = drawMod s1 4; (y, s3) = drawMod s2 4; (raw, s4) = drawMod s3 21
          c : Int = cast raw - 8; ci : Integer = cast c; px = x * 2; py = y * 2
      writeSTRef seedRef s4; p <- readSTRef pRef
      ifST (op == 0) (do addLeConstOct oct x c; writeSTRef pRef (pAddEdge px (S px) (2 * ci) p))
        (ifST (op == 1) (do addGeConstOct oct x c; writeSTRef pRef (pAddEdge (S px) px (negate (2 * ci)) p))
          (ifST (op == 2) (do addVarDiffOct oct x y c; writeSTRef pRef (pAddEdge px py ci p))
            (ifST (op == 3) (do addVarSumOct oct x y c; writeSTRef pRef (pAddEdge px (S py) ci p))
              (do addVarNegSumOct oct x y c; writeSTRef pRef (pAddEdge (S px) py ci p))))))
    outerP <- readSTRef pRef
    withOctScope oct (do
      pInR <- newSTRef outerP
      forRangeST 0 3 (\_ => do
        sd <- readSTRef seedRef
        let (op, s1) = drawMod sd 3; (x, s2) = drawMod s1 4; (y, s3) = drawMod s2 4; (raw, s4) = drawMod s3 17
            c : Int = cast raw - 6; ci : Integer = cast c; px = x * 2; py = y * 2
        writeSTRef seedRef s4; p <- readSTRef pInR
        ifST (op == 0) (do addVarDiffOct oct x y c; writeSTRef pInR (pAddEdge px py ci p))
          (ifST (op == 1) (do addVarSumOct oct x y c; writeSTRef pInR (pAddEdge px (S py) ci p))
            (do addVarNegSumOct oct x y c; writeSTRef pInR (pAddEdge (S px) py ci p))))
      pIn <- readSTRef pInR; infIn <- octIsInfeasible oct; whenST (infIn /= pIn.bad) (writeSTRef okRef False)
      whenST (not pIn.bad) (forRangeST 0 4 (\i => forRangeST 0 4 (\j => do
        d1 <- queryVarDiffOct oct i j; d2 <- queryVarSumOct oct i j; d3 <- queryVarNegSumOct oct i j
        let chk : OctBound -> Maybe Integer -> Bool; chk OctInf Nothing = True; chk (OctFin a) (Just b) = cast a == b; chk _ _ = False
        whenST (not (chk d1 (pAt pIn (i * 2) (j * 2)) && chk d2 (pAt pIn (i * 2) (S (j * 2))) && chk d3 (pAt pIn (S (i * 2)) (j * 2)))) (writeSTRef okRef False)))))
    infOut <- octIsInfeasible oct; whenST (infOut /= outerP.bad) (writeSTRef okRef False)
    forRangeST 0 4 (\i => forRangeST 0 4 (\j => do
      ib <- impliesInBoundsOct oct i j
      let want = not outerP.bad && (case pAt outerP (S (i * 2)) (i * 2) of Just v => v <= 0; Nothing => False)
                 && (case pAt outerP (i * 2) (j * 2) of Just v => v <= -1; Nothing => False)
      whenST (ib /= want) (writeSTRef okRef False))))
  ok <- readSTRef okRef
  pure (if ok then Right "PASS: STOctagon 35-scenario differential tight-closure oracle + rollback"
              else Left "FAIL: STOctagon differential oracle"))

-- 4. DivConst: exhaustive & edge-case bit-exact verification against UOp.Bits
trickyDivs : List Integer
trickyDivs = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 24, 31, 32, 63, 64, 100, 127, 255, 1000]

edgeInputs : Width -> Integer -> List Integer
edgeInputs w d =
  let minS = negate (widthSignBit w); maxS = widthSignBit w - 1; maxU = widthMod w - 1
  in [0, 1, -1, minS, maxS, minS + 1, maxS - 1, maxU, maxU - 1, d, d - 1, d + 1, 2 * d, -d, -(2 * d), -d - 1, -d + 1]

checkUnsignedDiv : Width -> Integer -> List Integer -> Bool
checkUnsignedDiv w d xs = case (planUDivConst w d (widthMod w - 1), planURemConst w d (widthMod w - 1), planDivisibleConst w d) of
  (Just dp, Just rp, Just vp) => allL (\n => evalUDivPlan w dp n == bitUDiv w n d && evalURemPlan w rp n == bitURem w n d && evalDivisibilityPlan w vp n == (bitURem w n d == 0)) xs
  _ => False

checkSignedEuclid : Width -> Integer -> List Integer -> Bool
checkSignedEuclid w d xs = case (planEuclidDivConst w d, planEuclidModConst w d) of
  (Just dp, Just ep) => allL (\a => let (qR, rR) = bitEuclidDivMod w a d in evalEuclidDivPlan w dp a == qR && evalEuclidModPlan w ep a == rR) xs
  _ => False

rangeInts : Nat -> Integer -> List Integer -> List Integer
rangeInts Z _ acc = acc; rangeInts (S k) cur acc = rangeInts k (cur + 1) (cur :: acc)

testDivConstExact : Either String String
testDivConstExact =
  let zeroNone = isNothing (planUDivConst W64 0 100) && isNothing (planURemConst W64 0 100)
        && isNothing (planDivisibleConst W64 0) && isNothing (planEuclidDivConst W64 0) && isNothing (planEuclidModConst W64 0)
      allU8 = rangeInts 256 0 []
      u8Divs = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 24, 31, 32, 63, 64, 100, 127, 128, 129, 254, 255]
      s8Divs = [-128, -127, -100, -64, -63, -32, -31, -16, -12, -10, -7, -6, -5, -4, -3, -2, -1, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 24, 31, 32, 63, 64, 100, 127]
      okW8 = allL (\d => checkUnsignedDiv W8 d allU8) u8Divs && allL (\d => checkSignedEuclid W8 d allU8) s8Divs
      goRnd : Nat -> Bits64 -> List Integer -> List Integer
      goRnd Z _ acc = acc; goRnd (S k) sd acc = let s1 = nextSeed sd in goRnd k s1 (cast s1 :: acc)
      rnd64 = goRnd 16 0x9e3779b97f4a7c15 []
      checkW : Width -> Bool
      checkW w =
        let maxU = widthMod w - 1; maxS = widthSignBit w - 1; minS = negate (widthSignBit w)
            uDs = trickyDivs ++ [maxS, maxS + 1, maxU]; sDs = minS :: maxS :: (trickyDivs ++ map negate trickyDivs)
        in allL (\d => checkUnsignedDiv w d (edgeInputs w d ++ rnd64)) uDs && allL (\d => checkSignedEuclid w d (edgeInputs w d ++ rnd64)) sDs
      fast7 = case planUDivConst W64 7 (widthSignBit W64 - 1) of
        Just p@(UDivFastMul _ _) => allL (\n => evalUDivPlan W64 p n == bitUDiv W64 n 7) [0, 1, 6, 7, 8, 13, 14, widthSignBit W64 - 2, widthSignBit W64 - 1]
        _ => False
  in if zeroNone && okW8 && checkW W16 && checkW W32 && checkW W64 && fast7
       then Right "PASS: DivConst exact UDiv/URem/fastmod/Divisible/EuclidDivMod (W8 exhaustive + W16/W32/W64)"
       else Left "FAIL: DivConst exact bit-level verification"

-- 5. DivConst pure UOp peephole transformer differential evaluation
data PVal = PInt Width Signedness Integer | PBool Bool
Eq PVal where
  PInt w1 s1 a == PInt w2 s2 b = w1 == w2 && s1 == s2 && maskBits w1 a == maskBits w2 b
  PBool a == PBool b = a == b; _ == _ = False

evalPureFn : FnGraph -> List PVal -> Maybe PVal
evalPureFn fg args = do
  rn <- lookupRegion fg.root fg.regions; tnd <- lookupNode rn.term fg.nodes
  case (tnd.instr, tnd.src) of (InstReturn, [retId]) => go (S (length fg.nodes)) retId; _ => Nothing
  where
    getArg : Nat -> List PVal -> Maybe PVal; getArg _ [] = Nothing; getArg Z (v :: _) = Just v; getArg (S k) (_ :: vs) = getArg k vs
    go : Nat -> UOpId -> Maybe PVal
    go Z _ = Nothing
    go (S f) u = do
      Just nd <- pure (lookupNode u fg.nodes)
        | Nothing => do
          root <- fastRootRegion fg
          (idx, _) <- parameterAt root u
          getArg idx args
      case (nd.instr, nd.src) of
        (InstConst (CBits w s r), _) => Just (PInt w s (maskBits w r))
        (InstConst (CBool b), _) => Just (PBool b)
        (InstCast cop, [s0]) => case go f s0 of
          Just (PInt w1 _ a) => case (cop, nd.ty) of
            (CastZExt, TInt w2 s2)    => Just (PInt w2 s2 (castZExtBits w1 w2 a))
            (CastTrunc, TInt w2 s2)   => Just (PInt w2 s2 (castTruncBits w1 w2 a))
            (CastBitcast, TInt w2 s2) => Just (PInt w2 s2 (maskBits w2 a))
            _                         => Nothing
          _ => Nothing
        (InstWhere, [c, t, e]) => case go f c of Just (PBool b) => if b then go f t else go f e; _ => Nothing
        (InstAlu AluNeg, [a]) => case go f a of Just (PInt w s x) => Just (PInt w s (bitNeg w x)); _ => Nothing
        (InstAlu AluBitNot, [a]) => case go f a of Just (PInt w s x) => Just (PInt w s (bitNot w x)); _ => Nothing
        (InstAlu aop, [a, b]) => case (go f a, go f b) of
          (Just (PInt w s x), Just (PInt _ _ y)) => case aop of
            AluAdd => Just (PInt w s (bitAdd w x y)); AluSub => Just (PInt w s (bitSub w x y))
            AluMul => Just (PInt w s (bitMul w x y)); AluAnd => Just (PInt w s (bitAnd w x y))
            AluOr  => Just (PInt w s (bitOr w x y));  AluXor => Just (PInt w s (bitXor w x y))
            AluShlU => Just (PInt w Unsigned (bitShl w Unsigned x y)); AluShrU => Just (PInt w Unsigned (bitShr w Unsigned x y))
            AluShrS => Just (PInt w Signed (bitShr w Signed x y)); AluMax => Just (PInt w s (bitMax w s x y))
            AluUDiv => Just (PInt w Unsigned (bitUDiv w x y)); AluURem => Just (PInt w Unsigned (bitURem w x y))
            AluEuclidDiv => Just (PInt w Signed (bitEuclidDiv w x y)); AluEuclidMod => Just (PInt w Signed (bitEuclidMod w x y))
            AluEq => Just (PBool (bitEq w x y)); AluNe => Just (PBool (not (bitEq w x y)))
            AluSLt => Just (PBool (bitSLt w x y)); AluSLe => Just (PBool (bitSLe w x y))
            AluULt => Just (PBool (bitULt w x y)); AluULe => Just (PBool (bitULe w x y))
            _ => Nothing
          _ => Nothing
        _ => Nothing

mkFn : List Ty -> Ty -> List UOpNode -> UOpId -> FnGraph
mkFn ps ret ns resId =
  let retId = S (foldl (\m, n => max m n.nodeId) (length ps) ns)
  in MkFnGraph "t" ret 0 (ns ++ [(mkTermNode retId 0 [resId] InstReturn).node])
       [MkRegionNode 0 Nothing RgnFnBody (goP 0 ps) [] [] retId]
  where
    goP : Nat -> List Ty -> List BlockArg
    goP _ [] = []
    goP i (t :: ts) = MkBlockArg i t Owned :: goP (S i) ts

rewriteScalar : FnGraph -> Either String FnGraph
rewriteScalar f = do
  let input = MkUIRModule f.fnName [] [] [f]
  Right _ <- pure (checkLinked PhPreDefunc noImports input) | Left err => Left (show err)
  let (output, _) = rewriteModuleWithStats targetAppleHost input
  Right _ <- pure (checkLinked PhPreDefunc noImports output) | Left err => Left (show err)
  case output.fns of
    [g] => Right g
    _ => Left "scalar rewrite lost the sole definition"

reachAny : (UOpNode -> Bool) -> FnGraph -> Bool
reachAny p fg = case lookupRegion fg.root fg.regions of
  Nothing => False; Just rn => go (S (length fg.nodes)) rn.term where
    go : Nat -> UOpId -> Bool
    go Z _ = False; go (S f) u = case lookupNode u fg.nodes of Nothing => False; Just nd => p nd || any (go f) nd.src

sameEval : FnGraph -> FnGraph -> List (List PVal) -> Bool
sameEval orig opt inputs = allL (\xs => evalPureFn orig xs == evalPureFn opt xs && isJust (evalPureFn opt xs)) inputs

-- The scalar selector can decline an expensive replacement. Check
-- recognition at the returned expression independently of that price.
recognized : FnGraph -> Bool
recognized g = isJust $ do
  let node = \u => lookupNode u g.nodes
  root <- fastRootRegion g
  term <- node root.term
  [u] <- pure term.src | _ => Nothing
  n <- node u
  tryPeepNodeWith node id node n n

testDivConstPeepholes : Either String String
testDivConstPeepholes = do
  let i64 = TInt W64 Signed; u64 = TInt W64 Unsigned; i32 = TInt W32 Signed; u32 = TInt W32 Unsigned
      cN : UOpId -> ConstVal -> UOpNode
      cN i v = bindNode i (constTy v) 0 [] (InstConst v)
      aN : UOpId -> (o : AluOp) -> Ty -> (ss : List UOpId) -> {auto 0 arity : Fits (InstAlu o) ss} -> UOpNode
      aN i o t ss = bindNode i t 0 ss (InstAlu o)
      hasA : AluOp -> FnGraph -> Bool; hasA a = reachAny (\n => n.instr == InstAlu a)
      hasW : FnGraph -> Bool; hasW = reachAny (\n => n.instr == InstWhere)
      fU32 = mkFn [u32] u32 [cN 1 (CBits W32 Unsigned 7), aN 2 AluUDiv u32 [0, 1]] 2
      fE32 = mkFn [i32] i32 [cN 1 (CBits W32 Signed (-7)), aN 2 AluEuclidDiv i32 [0, 1]] 2
      fM64 = mkFn [i64] i64 [cN 1 (CBits W64 Signed (negate (widthSignBit W64))), aN 2 AluEuclidMod i64 [0, 1]] 2
      fD64 = mkFn [i64] i64 [cN 1 (CBits W64 Signed (-8)), aN 2 AluEuclidDiv i64 [0, 1]] 2
      fDiv7  = mkFn [u64] TBool [cN 1 (CBits W64 Unsigned 7), aN 2 AluURem u64 [0, 1], cN 3 (CBits W64 Unsigned 0), aN 4 AluEq TBool [2, 3]] 4
      fDiv12 = mkFn [u64] TBool [cN 1 (CBits W64 Unsigned 12), aN 2 AluURem u64 [0, 1], cN 3 (CBits W64 Unsigned 0), aN 4 AluNe TBool [2, 3]] 4
      fDiv32 = mkFn [u32] TBool [cN 1 (CBits W32 Unsigned 7), aN 2 AluURem u32 [0, 1], cN 3 (CBits W32 Unsigned 0), aN 4 AluEq TBool [2, 3]] 4
      fRng = mkFn [i64] TBool [cN 1 (CBits W64 Signed (-10)), cN 2 (CBits W64 Signed 10), aN 3 AluSLe TBool [1, 0], aN 4 AluSLt TBool [0, 2], cN 5 (CBool False), bindNode 6 TBool 0 [3, 4, 5] InstWhere] 6
      fAbs = mkFn [i64] i64 [cN 1 (CBits W64 Signed 0), aN 2 AluSLt TBool [0, 1], aN 3 AluNeg i64 [0], bindNode 4 i64 0 [2, 3, 0] InstWhere] 4
      fMon = mkFn [u64, u64] u64 [aN 2 AluULt TBool [0, 1], cN 3 (CBits W64 Unsigned 0), aN 4 AluSub u64 [0, 1], bindNode 5 u64 0 [2, 3, 4] InstWhere] 5
      fSel = mkFn [u64, u64, u64] u64 [aN 3 AluAnd u64 [0, 2], aN 4 AluBitNot u64 [2], aN 5 AluAnd u64 [1, 4], aN 6 AluOr u64 [3, 5]] 6
  oU32 <- rewriteScalar fU32; oE32 <- rewriteScalar fE32; oM64 <- rewriteScalar fM64; oD64 <- rewriteScalar fD64
  oDiv7 <- rewriteScalar fDiv7; oDiv12 <- rewriteScalar fDiv12; oDiv32 <- rewriteScalar fDiv32
  oRng <- rewriteScalar fRng; oAbs <- rewriteScalar fAbs; oMon <- rewriteScalar fMon; oSel <- rewriteScalar fSel
  let
      s64Vs = map (\x => [PInt W64 Signed x]) [0, 1, -1, -11, -10, -9, 9, 10, 11, -8, -16, -7, -9, negate (widthSignBit W64), widthSignBit W64 - 1]
      u64Vs = map (\x => [PInt W64 Unsigned x]) [0, 1, 6, 7, 8, 12, 14, 24, 25, widthMod W64 - 1]
      u32Vs = map (\x => [PInt W32 Unsigned x]) [0, 1, 6, 7, 8, 14, 251, 252, widthMod W32 - 1]
      i32Vs = map (\x => [PInt W32 Signed x]) [0, 1, -1, -7, -14, -8, -6, 7, 14, negate (widthSignBit W32), widthSignBit W32 - 1]
      monVs = [[PInt W64 Unsigned 0, PInt W64 Unsigned 0], [PInt W64 Unsigned 3, PInt W64 Unsigned 10], [PInt W64 Unsigned 10, PInt W64 Unsigned 3], [PInt W64 Unsigned (widthMod W64 - 1), PInt W64 Unsigned 1]]
      selVs = [[PInt W64 Unsigned 0x123456789abcdef0, PInt W64 Unsigned 0xfedcba9876543210, PInt W64 Unsigned 0x0f0f0f0f0f0f0f0f]]
      cases = [("udiv", hasA AluUDiv oU32, sameEval fU32 oU32 u32Vs)
              ,("ediv32", hasA AluEuclidDiv oE32, sameEval fE32 oE32 i32Vs)
              ,("emod", hasA AluEuclidMod oM64, sameEval fM64 oM64 s64Vs)
              ,("ediv64", hasA AluEuclidDiv oD64, sameEval fD64 oD64 s64Vs)
              ,("divisible7", hasA AluURem oDiv7, sameEval fDiv7 oDiv7 u64Vs)
              ,("divisible12", hasA AluURem oDiv12, sameEval fDiv12 oDiv12 u64Vs)
              ,("divisible32", hasA AluURem oDiv32 || hasA AluSub oDiv32, sameEval fDiv32 oDiv32 u32Vs)
              ,("range", hasW oRng, sameEval fRng oRng s64Vs)
              ,("abs", not (recognized fAbs), sameEval fAbs oAbs s64Vs)
              ,("monus", hasW oMon, sameEval fMon oMon monVs)
              ,("mask-select", not (recognized fSel), sameEval fSel oSel selVs)]
  case filter (\(_, missed, same) => missed || not same) cases of
    [] => Right "PASS: DivConst pure UOp peepholes (div/mod, divisibility, range, abs, monus, mask-select)"
    failures => Left ("FAIL: DivConst (case, missed, same result): " ++ show failures)

export
runOctagonSuite : Either String (List String)
runOctagonSuite = sequence
  [testOctParityAndScopes, testOctSymbolicBounds, testOctDiffOracle,
   testDivConstExact, testDivConstPeepholes]
