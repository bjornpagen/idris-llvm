-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Exact branchless constant division/modulo magic-number synthesizer and pure
||| `UOp` peephole transformer.
|||
||| Implements Granlund-Montgomery unsigned division (`UDivPlan`), Lemire
||| `fastmod` unsigned remainder (`URemPlan`), modular-inverse divisibility
||| testing (`DivisibilityPlan`, `x % d == 0`), exact signed Euclidean
||| division/modulo (`UOp.Bits.bitEuclidDivMod`) via Warren §10-6 XOR-symmetry,
||| and Minotaur/Hydra branchless range-check / `abs` / monus / mask-select.
module UOp.Pass.DivConst

import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.Module
import UOp.Op
import UOp.Pass.Layout
import UOp.Pass.STTables
import UOp.Typed
import UOp.Types
import UOp.Wire

%hide Prelude.(>>)
%default total

-- Exact bitwidth arithmetic helpers (total, structural recursion only)
pow2I : Nat -> Integer; pow2I Z = 1; pow2I (S k) = 2 * pow2I k
ceilLog2Go : Nat -> Integer -> Integer -> Nat -> Nat
ceilLog2Go k _ _ Z = k; ceilLog2Go k p d (S f) = if p >= d then k else ceilLog2Go (S k) (p * 2) d f
public export ceilLog2 : Width -> Integer -> Nat; ceilLog2 w d = ceilLog2Go 0 1 d (S (widthBits w))
ctzGo : Nat -> Integer -> Nat
ctzGo Z _ = 0; ctzGo (S f) d = if d > 0 && d `mod` 2 == 0 then S (ctzGo f (d `div` 2)) else 0
public export countTrailingZeros : Width -> Integer -> Nat; countTrailingZeros w d = ctzGo (widthBits w) d

||| Exact upper `w` bits of unsigned `2w`-bit product `floor((a * b) / 2^w)`.
public export bitMulHiU : Width -> Integer -> Integer -> Integer
bitMulHiU w a b = maskBits w ((maskBits w a * maskBits w b) `div` widthMod w)

public export bitRotR : Width -> Integer -> Nat -> Integer
bitRotR w x k = let bw : Integer = cast (widthBits w); s = (the Integer (cast k)) `mod` bw; u = maskBits w x in if s == 0 then u else bitOr w (bitShr w Unsigned u s) (bitShl w Unsigned u (bw - s))

||| Modular inverse `d^(-1) mod 2^w` for odd `d` via 6-step Hensel lifting.
public export modInvPow2 : Width -> Integer -> Integer
modInvPow2 w d = go 6 1 where
  go : Nat -> Integer -> Integer; go Z x = maskBits w x; go (S k) x = go k (maskBits w (x * (2 - d * x)))

-- 1. Unsigned constant division (Granlund-Montgomery PLDI 1994 + Warren Ch. 10)
public export
data UDivPlan = UDivId | UDivShift Nat | UDivFastMul Integer Nat | UDivPreShiftMul Nat Integer Nat | UDivFullGM Integer Nat
public export
Eq UDivPlan where
  UDivId == UDivId = True; UDivShift a == UDivShift b = a == b
  UDivFastMul m1 s1 == UDivFastMul m2 s2 = m1 == m2 && s1 == s2
  UDivPreShiftMul k1 m1 s1 == UDivPreShiftMul k2 m2 s2 = k1 == k2 && m1 == m2 && s1 == s2
  UDivFullGM m1 s1 == UDivFullGM m2 s2 = m1 == m2 && s1 == s2; _ == _ = False

||| Exact branchless unsigned division plan for `n / d` with `0 <= n <= maxN`.
public export planUDivConst : (w : Width) -> (d, maxN : Integer) -> Maybe UDivPlan
planUDivConst w dRaw maxNRaw =
  let bw = widthBits w; wMod = widthMod w; d = maskBits w dRaw
      maxN = min (wMod - 1) (max 0 maxNRaw)
  in if d == 0 then Nothing else if d == 1 then Just UDivId
     else let tz = countTrailingZeros w d
          in if pow2I tz == d then Just (UDivShift tz)
             else let l = ceilLog2 w d; s = minus l 1; p = pow2I (bw + s)
                      m = (p `div` d) + 1; e = d - (p `mod` d)
                      nc = if maxN < d - 1 then 0 else maxN - ((maxN + 1) `mod` d)
                  in if m < wMod && e * nc < p then Just (UDivFastMul m s)
                     else if tz > 0 then
                       let dOdd = d `div` pow2I tz; s' = minus (ceilLog2 w dOdd) 1
                       in Just (UDivPreShiftMul tz ((pow2I (bw + s') `div` dOdd) + 1) s')
                     else Just (UDivFullGM (((wMod * (pow2I l - d)) `div` d) + 1) s)

public export evalUDivPlan : Width -> UDivPlan -> Integer -> Integer
evalUDivPlan w UDivId                  n = maskBits w n
evalUDivPlan w (UDivShift k)           n = bitShr w Unsigned n (cast k)
evalUDivPlan w (UDivFastMul m s)       n = bitShr w Unsigned (bitMulHiU w n m) (cast s)
evalUDivPlan w (UDivPreShiftMul k m s) n = bitShr w Unsigned (bitMulHiU w (bitShr w Unsigned n (cast k)) m) (cast s)
evalUDivPlan w (UDivFullGM m s)        n =
  let u = maskBits w n; t = bitMulHiU w u m
  in bitShr w Unsigned (bitAdd w t (bitShr w Unsigned (bitSub w u t) 1)) (cast s)

-- 2. Unsigned constant remainder (Lemire SPE 2019 `fastmod` + quotient fallback)
public export data URemPlan = URemZero | URemMask Integer | URemFastMod64 Integer Integer | URemViaDiv UDivPlan Integer
public export planURemConst : (w : Width) -> (d, maxN : Integer) -> Maybe URemPlan
planURemConst w dRaw maxN =
  let d = maskBits w dRaw
  in if d == 0 then Nothing else if d == 1 then Just URemZero
     else let tz = countTrailingZeros w d
          in if pow2I tz == d then Just (URemMask (d - 1))
             else case w of W64 => map (\p => URemViaDiv p d) (planUDivConst W64 d maxN); _ => Just (URemFastMod64 (((widthMod W64 - 1) `div` d) + 1) d)

public export evalURemPlan : Width -> URemPlan -> Integer -> Integer
evalURemPlan _ URemZero _ = 0; evalURemPlan w (URemMask mask) n = bitAnd w n mask
evalURemPlan w (URemFastMod64 m64 d) n = maskBits w (bitMulHiU W64 (bitMul W64 (maskBits w n) m64) d)
evalURemPlan w (URemViaDiv dp d) n = bitSub w n (bitMul w (evalUDivPlan w dp n) d)

-- 3. Exact modular-inverse divisibility test `n % d == 0` (Granlund-Montgomery Thm 9.1)
public export data DivisibilityPlan = DivAlways | DivMaskZero Integer | DivModInvOdd Integer Integer | DivModInvEven Nat Integer Integer
public export planDivisibleConst : (w : Width) -> (d : Integer) -> Maybe DivisibilityPlan
planDivisibleConst w dRaw =
  let d = maskBits w dRaw
  in if d == 0 then Nothing else if d == 1 then Just DivAlways
     else let tz = countTrailingZeros w d
          in if pow2I tz == d then Just (DivMaskZero (d - 1))
             else let dInv = modInvPow2 w (d `div` pow2I tz); qMax = (widthMod w - 1) `div` d
                  in Just (if tz == 0 then DivModInvOdd dInv qMax else DivModInvEven tz dInv qMax)

public export evalDivisibilityPlan : Width -> DivisibilityPlan -> Integer -> Bool
evalDivisibilityPlan _ DivAlways _ = True; evalDivisibilityPlan w (DivMaskZero m) n = bitAnd w n m == 0
evalDivisibilityPlan w (DivModInvOdd dInv qMax) n = bitULe w (bitMul w n dInv) qMax
evalDivisibilityPlan w (DivModInvEven k dInv qMax) n = bitULe w (bitRotR w (bitMul w n dInv) k) qMax

-- 4. Exact signed Euclidean division/modulo (Warren §10-6 XOR-symmetry)
public export data EuclidDivPlan = EDivId | EDivNeg | EDivShrS Nat | EDivNegShrS Nat | EDivIntMin | EDivXorMul Bool Integer Nat
public export data EuclidModPlan = EModZero | EModMask Integer | EModFastMod64 Integer Integer | EModViaDiv EuclidDivPlan Integer

||| Exact branchless signed Euclidean division matching `UOp.Bits.bitEuclidDiv`
||| on every bit pattern (including `INT_MIN` and negative multiples `-k*d`).
public export planEuclidDivConst : (w : Width) -> (d : Integer) -> Maybe EuclidDivPlan
planEuclidDivConst w dRaw =
  let d = toSigned w dRaw; signB = widthSignBit w
  in if d == 0 then Nothing else if d == 1 then Just EDivId else if d == (-1) then Just EDivNeg
     else if d == negate signB then Just EDivIntMin
     else let absD = abs d; tz = countTrailingZeros w absD
          in if pow2I tz == absD then Just (if d > 0 then EDivShrS tz else EDivNegShrS tz)
             else let s = minus (ceilLog2 w absD) 1; m = (pow2I (widthBits w + s) `div` absD) + 1
                  in Just (EDivXorMul (d < 0) m s)

public export planEuclidModConst : (w : Width) -> (d : Integer) -> Maybe EuclidModPlan
planEuclidModConst w dRaw =
  let d = toSigned w dRaw; absD = abs d
  in if d == 0 then Nothing else if absD == 1 then Just EModZero
     else let tz = countTrailingZeros w absD
          in if pow2I tz == absD then Just (EModMask (absD - 1))
             else case w of
               W64 => map (\p => EModViaDiv p absD) (planEuclidDivConst W64 absD)
               _   => Just (EModFastMod64 (((widthMod W64 - 1) `div` absD) + 1) absD)

public export evalEuclidDivPlan : Width -> EuclidDivPlan -> Integer -> Integer
evalEuclidDivPlan w EDivId a = maskBits w a; evalEuclidDivPlan w EDivNeg a = bitNeg w a
evalEuclidDivPlan w (EDivShrS k) a = bitShr w Signed a (cast k)
evalEuclidDivPlan w (EDivNegShrS k) a = bitNeg w (bitShr w Signed a (cast k))
evalEuclidDivPlan w EDivIntMin a = bitShr w Unsigned a (cast (minus (widthBits w) 1))
evalEuclidDivPlan w (EDivXorMul neg m sh) a =
  let s = bitShr w Signed a (cast (minus (widthBits w) 1))
      q = bitXor w (bitShr w Unsigned (bitMulHiU w (bitXor w a s) m) (cast sh)) s
  in if neg then bitNeg w q else q

public export evalEuclidModPlan : Width -> EuclidModPlan -> Integer -> Integer
evalEuclidModPlan _ EModZero _ = 0; evalEuclidModPlan w (EModMask mask) a = bitAnd w a mask
evalEuclidModPlan w (EModFastMod64 m64 absD) a =
  let s = bitShr w Signed a (cast (minus (widthBits w) 1)); r' = maskBits w (bitMulHiU W64 (bitMul W64 (bitXor w a s) m64) absD)
  in bitAdd w (bitXor w r' s) (bitAnd w absD s)
evalEuclidModPlan w (EModViaDiv dp absD) a = bitSub w a (bitMul w (evalEuclidDivPlan w dp a) absD)

-- 5. Pure UOp peephole transformer (DivConst + Minotaur/Hydra branchless idioms)
public export data PeepExpr = PVar UOpId | PConst Ty ConstVal | PAlu AluOp Ty (List PeepExpr) | PCast CastOp Ty PeepExpr

widenW : Width -> Maybe Width; widenW W8 = Just W16; widenW W16 = Just W32; widenW W32 = Just W64; widenW W64 = Nothing
pBits  : Width -> Signedness -> Integer -> PeepExpr; pBits w s r = PConst (TInt w s) (CBits w s (interpBits w s r))
pBin   : AluOp -> Ty -> PeepExpr -> PeepExpr -> PeepExpr; pBin o t a b = PAlu o t [a, b]

peepMulHiU : Width -> PeepExpr -> Integer -> Maybe PeepExpr
peepMulHiU w x m = map (\w2 => let t2 = TInt w2 Unsigned in
  PCast CastTrunc (TInt w Unsigned) (pBin AluShrU t2 (pBin AluMul t2 (PCast CastZExt t2 x) (pBits w2 Unsigned m)) (pBits w2 Unsigned (cast (widthBits w))))) (widenW w)

peepUDiv : Width -> PeepExpr -> UDivPlan -> Maybe PeepExpr
peepUDiv _ x UDivId                  = Just x
peepUDiv w x (UDivShift k)           = Just (pBin AluShrU (TInt w Unsigned) x (pBits w Unsigned (cast k)))
peepUDiv w x (UDivFastMul m s)       = map (\h => pBin AluShrU (TInt w Unsigned) h (pBits w Unsigned (cast s))) (peepMulHiU w x m)
peepUDiv w x (UDivPreShiftMul k m s) = map (\h => pBin AluShrU (TInt w Unsigned) h (pBits w Unsigned (cast s))) (peepMulHiU w (pBin AluShrU (TInt w Unsigned) x (pBits w Unsigned (cast k))) m)
peepUDiv w x (UDivFullGM m s)        = map (\t => let u = TInt w Unsigned in
  pBin AluShrU u (pBin AluAdd u t (pBin AluShrU u (pBin AluSub u x t) (pBits w Unsigned 1))) (pBits w Unsigned (cast s))) (peepMulHiU w x m)

peepEuclidDiv : Width -> PeepExpr -> EuclidDivPlan -> Maybe PeepExpr
peepEuclidDiv _ a EDivId              = Just a
peepEuclidDiv w a EDivNeg             = Just (PAlu AluNeg (TInt w Signed) [a])
peepEuclidDiv w a (EDivShrS k)        = Just (pBin AluShrS (TInt w Signed) a (pBits w Signed (cast k)))
peepEuclidDiv w a (EDivNegShrS k)     = Just (PAlu AluNeg (TInt w Signed) [pBin AluShrS (TInt w Signed) a (pBits w Signed (cast k))])
peepEuclidDiv w a EDivIntMin          = let s = TInt w Signed; u = TInt w Unsigned in
  Just (PCast CastBitcast s (pBin AluShrU u (PCast CastBitcast u a) (pBits w Unsigned (cast (minus (widthBits w) 1)))))
peepEuclidDiv w a (EDivXorMul ng m sh) = let sT = TInt w Signed; uT = TInt w Unsigned; s = pBin AluShrS sT a (pBits w Signed (cast (minus (widthBits w) 1))) in
  map (\h => let q = pBin AluXor sT (PCast CastBitcast sT (pBin AluShrU uT h (pBits w Unsigned (cast sh)))) s
             in if ng then PAlu AluNeg sT [q] else q) (peepMulHiU w (PCast CastBitcast uT (pBin AluXor sT a s)) m)

peepDivisible : Width -> Bool -> PeepExpr -> DivisibilityPlan -> PeepExpr
peepDivisible _ eqZ _ DivAlways = PConst TBool (CBool eqZ)
peepDivisible w eqZ x (DivMaskZero mask) = pBin (if eqZ then AluEq else AluNe) TBool (pBin AluAnd (TInt w Unsigned) x (pBits w Unsigned mask)) (pBits w Unsigned 0)
peepDivisible w eqZ x (DivModInvOdd dInv qMax) =
  let p = pBin AluMul (TInt w Unsigned) x (pBits w Unsigned dInv); q = pBits w Unsigned qMax
  in if eqZ then pBin AluULe TBool p q else pBin AluULt TBool q p
peepDivisible w eqZ x (DivModInvEven k dInv qMax) =
  let u = TInt w Unsigned; p = pBin AluMul u x (pBits w Unsigned dInv); q = pBits w Unsigned qMax
      r = pBin AluOr u (pBin AluShrU u p (pBits w Unsigned (cast k))) (pBin AluShlU u p (pBits w Unsigned (cast (minus (widthBits w) k))))
  in if eqZ then pBin AluULe TBool r q else pBin AluULt TBool q r

-- Branchless boundary parsers & peephole rules
data BoundDir = BLo | BHi
record CmpBound where { constructor MkCmpBound; varId : UOpId; width : Width; varSign, cmpSign : Signedness; dir : BoundDir; strict : Bool; bound : Integer }

getIntC : (UOpId -> Maybe UOpNode) -> UOpId -> Maybe (Width, Signedness, Integer)
getIntC g u = case g u of Just n => (case (n.op, n.arg) of (OpConst, ArgConst (CBits w s r)) => Just (w, s, r); _ => Nothing); Nothing => Nothing
isZeroId : (UOpId -> Maybe UOpNode) -> UOpId -> Bool; isZeroId g u = case getIntC g u of Just (w, _, r) => maskBits w r == 0; Nothing => False
isOpSrc  : (UOpId -> Maybe UOpNode) -> UOpId -> AluOp -> List UOpId -> Bool; isOpSrc g u a ss = case g u of Just n => n.op == OpAlu && n.arg == ArgAlu a && n.src == ss; Nothing => False

extractCmpBound : (UOpId -> Maybe UOpNode) -> UOpId -> Maybe CmpBound
extractCmpBound g u = case g u of
  Just nd => case (nd.op, nd.arg, nd.src) of
    (OpAlu, ArgAlu aop, [a, b]) =>
      let mI : Maybe (Signedness, Bool) = case aop of
            AluSLt => Just (Signed, True); AluSLe => Just (Signed, False)
            AluULt => Just (Unsigned, True); AluULe => Just (Unsigned, False); _ => Nothing
      in mI >>= \(cs, st) => case (getIntC g a, getIntC g b, g a, g b) of
           (Nothing, Just (w, vs, r), Just _, _) => Just (MkCmpBound a w vs cs BHi st (interpBits w cs r))
           (Just (w, vs, r), Nothing, _, Just _) => Just (MkCmpBound b w vs cs BLo st (interpBits w cs r))
           _ => Nothing
    _ => Nothing
  Nothing => Nothing

tryRangeCheck : CmpBound -> CmpBound -> Maybe PeepExpr
tryRangeCheck a b =
  if a.varId /= b.varId || a.width /= b.width || a.varSign /= b.varSign || a.cmpSign /= b.cmpSign then Nothing
  else case (a.dir, b.dir) of (BLo, BHi) => build a b; (BHi, BLo) => build b a; _ => Nothing
  where
    build : CmpBound -> CmpBound -> Maybe PeepExpr
    build loB hiB =
      let w = loB.width; vs = loB.varSign; cs = loB.cmpSign; ty = TInt w vs
          maxD = case cs of Signed => widthSignBit w - 1; Unsigned => widthMod w - 1
      in if loB.strict && loB.bound >= maxD then Just (PConst TBool (CBool False))
         else let lo = if loB.strict then loB.bound + 1 else loB.bound; hi = hiB.bound
                  sh = if maskBits w lo == 0 then PVar loB.varId else pBin AluSub ty (PVar loB.varId) (pBits w vs lo)
              in if hiB.strict then if lo >= hi then Just (PConst TBool (CBool False)) else Just (pBin AluULt TBool sh (pBits w vs (bitSub w hi lo)))
                 else if lo > hi then Just (PConst TBool (CBool False))
                 else if lo == hi then Just (pBin AluEq TBool (PVar loB.varId) (pBits w vs lo))
                 else let sp = bitSub w hi lo in Just (if sp == widthMod w - 1 then PConst TBool (CBool True) else pBin AluULe TBool sh (pBits w vs sp))

tryBitMaskSelect : (UOpId -> Maybe UOpNode) -> Ty -> UOpId -> UOpId -> Maybe PeepExpr
tryBitMaskSelect g ty l r = case (g l, g r) of
  (Just ln, Just rn) =>
    if ln.op == OpAlu && ln.arg == ArgAlu AluAnd && rn.op == OpAlu && rn.arg == ArgAlu AluAnd then
      case (ln.src, rn.src) of
        ([a1, a2], [b1, b2]) =>
          let pair : (UOpId, UOpId) -> (UOpId, UOpId) -> Maybe PeepExpr
              pair (x1, x2) (y1, y2) =
                let mk : UOpId -> UOpId -> UOpId -> PeepExpr
                    mk a b m = pBin AluXor ty (PVar b) (pBin AluAnd ty (pBin AluXor ty (PVar a) (PVar b)) (PVar m))
                in if isOpSrc g y2 AluBitNot [x2] then Just (mk x1 y1 x2) else if isOpSrc g y1 AluBitNot [x2] then Just (mk x1 y2 x2)
                   else if isOpSrc g y2 AluBitNot [x1] then Just (mk x2 y1 x1) else if isOpSrc g y1 AluBitNot [x1] then Just (mk x2 y2 x1)
                   else Nothing
          in case pair (a1, a2) (b1, b2) of Just e => Just e; Nothing => pair (b1, b2) (a1, a2)
        _ => Nothing
    else Nothing
  _ => Nothing

tryDivisible : (UOpId -> Maybe UOpNode) -> (UOpId -> UOpId) -> Bool -> UOpId -> UOpId -> Maybe PeepExpr
tryDivisible gO res eqZ remId zeroId =
  if not (isZeroId gO zeroId) then Nothing else case gO remId of
    Just rn => case (rn.op, rn.arg, rn.src) of
      (OpAlu, ArgAlu AluURem, [x, dId]) => case getIntC gO dId of
        Just (w, Unsigned, d) => map (peepDivisible w eqZ (PVar (res x))) (planDivisibleConst w d); _ => Nothing
      _ => Nothing
    Nothing => Nothing

||| Pure single-node peephole matcher covering constant div/mod, divisibility
||| tests, branchless range-checks, branchless `abs`, monus, and mask-select.
public export tryPeepNodeWith : (UOpId -> Maybe UOpNode) -> (UOpId -> UOpId) -> (UOpId -> Maybe UOpNode) -> UOpNode -> UOpNode -> Maybe PeepExpr
tryPeepNodeWith gO res g ndOrig nd = case (nd.op, nd.arg, nd.src) of
  (OpAlu, ArgAlu AluUDiv, [x, y]) => case getIntC g y of
    Just (w, Unsigned, d) => planUDivConst w d (widthMod w - 1) >>= peepUDiv w (PVar x); _ => Nothing
  (OpAlu, ArgAlu AluURem, [x, y]) => case getIntC g y of
    Just (w, Unsigned, d) => planURemConst w d (widthMod w - 1) >>= \rp => case rp of
      URemZero   => Just (pBits w Unsigned 0)
      URemMask m => Just (pBin AluAnd (TInt w Unsigned) (PVar x) (pBits w Unsigned m))
      _          => planUDivConst w d (widthMod w - 1) >>= peepUDiv w (PVar x) >>= \q =>
                      Just (pBin AluSub (TInt w Unsigned) (PVar x) (pBin AluMul (TInt w Unsigned) q (pBits w Unsigned d)))
    _ => Nothing
  (OpAlu, ArgAlu AluEuclidDiv, [a, y]) => case getIntC g y of
    Just (w, Signed, d) => planEuclidDivConst w d >>= peepEuclidDiv w (PVar a); _ => Nothing
  (OpAlu, ArgAlu AluEuclidMod, [a, y]) => case getIntC g y of
    Just (w, Signed, d) => planEuclidModConst w d >>= \ep => case ep of
      EModZero   => Just (pBits w Signed 0)
      EModMask m => Just (pBin AluAnd (TInt w Signed) (PVar a) (pBits w Signed m))
      _          => let absD = abs (toSigned w d) in planEuclidDivConst w absD >>= peepEuclidDiv w (PVar a) >>= \q =>
                      Just (pBin AluSub (TInt w Signed) (PVar a) (pBin AluMul (TInt w Signed) q (pBits w Signed absD)))
    _ => Nothing
  (OpAlu, ArgAlu cmp, [a, b]) =>
    if cmp == AluEq || cmp == AluNe then case ndOrig.src of
      [oa, ob] => let eqZ = cmp == AluEq in case tryDivisible gO res eqZ oa ob of Just e => Just e; Nothing => tryDivisible gO res eqZ ob oa
      _ => Nothing
    else if cmp == AluOr then tryBitMaskSelect g nd.ty a b else Nothing
  (OpWhere, ArgNone, [c, t, f]) =>
    let isF = case g f of Just fn => fn.op == OpConst && fn.arg == ArgConst (CBool False); Nothing => False
        tryR = if not isF then Nothing else case (extractCmpBound g c, extractCmpBound g t) of (Just b1, Just b2) => tryRangeCheck b1 b2; _ => Nothing
    in case tryR of
      Just e  => Just e
      Nothing => case (nd.ty, g c) of
        (TInt w Signed, Just cnd) => case (cnd.op, cnd.arg, cnd.src) of
          (OpAlu, ArgAlu aop, [x, y]) =>
            let ltZ = (aop == AluSLt || aop == AluSLe) && isZeroId g y && isOpSrc g t AluNeg [x] && f == x
                gtZ = (aop == AluSLe || aop == AluSLt) && isZeroId g x && t == y && isOpSrc g f AluNeg [y]
            in map (\xv => let ty = TInt w Signed; s = pBin AluShrS ty (PVar xv) (pBits w Signed (cast (minus (widthBits w) 1)))
                           in pBin AluSub ty (pBin AluXor ty (PVar xv) s) s) (if ltZ then Just x else if gtZ then Just y else Nothing)
          _ => Nothing
        (TInt w Unsigned, Just cnd) => case (cnd.op, cnd.arg, cnd.src) of
          (OpAlu, ArgAlu aop, [x, y]) =>
            if (aop == AluULt || aop == AluULe) && isZeroId g t && isOpSrc g f AluSub [x, y]
              then Just (pBin AluSub (TInt w Unsigned) (pBin AluMax (TInt w Unsigned) (PVar x) (PVar y)) (PVar y))
            else if (aop == AluULe || aop == AluULt) && isZeroId g f && isOpSrc g t AluSub [y, x]
              then Just (pBin AluSub (TInt w Unsigned) (pBin AluMax (TInt w Unsigned) (PVar y) (PVar x)) (PVar x))
            else Nothing
          _ => Nothing
        _ => Nothing
  _ => Nothing

public export tryPeepNode : (UOpId -> Maybe UOpNode) -> UOpNode -> Maybe PeepExpr
tryPeepNode g nd = tryPeepNodeWith g id g nd nd

-- Total O(N) Linear.ST FnGraph rewriter with local CSE dedup & topological preservation
record DivRwST (0 s : Type) where
  constructor MkDivRwST
  nextId  : STRef s UOpId; outNodes : STVec s UOpNode
  origM, accM : STNatMap s UOpNode; rgnM : STNatMap s (List UOpNode); subs : STNatMap s UOpId

needsPeep : UOpNode -> Bool
needsPeep nd = case (nd.op, nd.arg) of
  (OpAlu, ArgAlu AluUDiv) => True; (OpAlu, ArgAlu AluURem) => True
  (OpAlu, ArgAlu AluEuclidDiv) => True; (OpAlu, ArgAlu AluEuclidMod) => True
  (OpAlu, ArgAlu AluEq) => True; (OpAlu, ArgAlu AluNe) => True
  (OpAlu, ArgAlu AluOr) => True; (OpWhere, ArgNone) => True; _ => False

remapSrcST : STNatMap s UOpId -> List UOpId -> ST s (List UOpId)
remapSrcST _ [] = pure []
remapSrcST subs (u :: us) = do u' <- lookupNatMapOr subs u u; map (u' ::) (remapSrcST subs us)

fetch2LvlST : STNatMap s UOpNode -> List UOpId -> ST s (List (UOpId, UOpNode))
fetch2LvlST tbl ids = do
  acc <- newSTRef (the (List (UOpId, UOpNode)) [])
  forEachST ids (\u => do
    mu <- lookupNatMap tbl u
    whenJustST mu (\nd => do
      modifySTRef acc ((u, nd) ::)
      forEachST nd.src (\v => do mv <- lookupNatMap tbl v; whenJustST mv (\vnd => modifySTRef acc ((v, vnd) ::)))))
  readSTRef acc

emitPureNodeST : DivRwST s -> RegionId -> Ty -> List UOpId -> (ins : Instruction) ->
                 {auto 0 ok : opRole (instructionOp ins) = RolePure} -> ST s UOpId
emitPureNodeST rw r t ss ins {ok} = do
  rNodes <- lookupNatMapOr rw.rgnM r []
  case find (\n => n.instr == ins && n.ty == t && n.src == ss) rNodes of
    Just hit => pure hit.nodeId
    Nothing  => do
      nid <- readSTRef rw.nextId; writeSTRef rw.nextId (S nid)
      let nd = (mkPureNode nid 0 t r ss ins {ok}).node
      _ <- pushSTVec rw.outNodes nd; insertNatMap rw.accM nid nd; insertNatMap rw.rgnM r (nd :: rNodes); pure nid

mutual
  emitPeepST : DivRwST s -> RegionId -> PeepExpr -> ST s UOpId
  emitPeepST _  _ (PVar u)         = pure u
  emitPeepST rw r (PConst ty cv)   = emitPureNodeST rw r ty [] (InstConst cv)
  emitPeepST rw r (PCast cop ty e) = do u <- emitPeepST rw r e; emitPureNodeST rw r ty [u] (InstCast cop)
  emitPeepST rw r (PAlu aop ty es) = do us <- emitPeepListST rw r es; emitPureNodeST rw r ty us (InstAlu aop)

  emitPeepListST : DivRwST s -> RegionId -> List PeepExpr -> ST s (List UOpId)
  emitPeepListST _  _ [] = pure []
  emitPeepListST rw r (e :: es) = do u <- emitPeepST rw r e; map (u ::) (emitPeepListST rw r es)

||| Each substitution removes an input node and only allocates fresh IDs.
||| Return a replacement exactly when there is new work for simplification.
export
rewriteDivConstChanged : FnGraph -> Maybe FnGraph
rewriteDivConstChanged fg = runST (\s => do
  let nCap = foldl (\m, n => max m (S n.nodeId)) 0 fg.nodes
      rCap = foldl (\m, r => max m (S r.rgnId)) (S fg.root) fg.regions
  nxt <- newSTRef {s} nCap; out <- newSTVec {s} (length fg.nodes); chg <- newSTRef {s} False
  origM <- newSTNatMap {s} nCap; accM <- newSTNatMap {s} nCap
  rgnM <- newSTNatMap {s} rCap; subs <- newSTNatMap {s} nCap
  forEachST fg.nodes (\n => insertNatMap origM n.nodeId n)
  let rw = MkDivRwST nxt out origM accM rgnM subs
  forEachST fg.nodes (\nd => do
    src' <- remapSrcST subs nd.src
    let nd1 = { src := src' } nd
    mPeep <- ifST (not (needsPeep nd1)) (pure Nothing) (do
      let isEqCmp = nd1.op == OpAlu && (nd1.arg == ArgAlu AluEq || nd1.arg == ArgAlu AluNe)
      ifST isEqCmp
        (do origL <- fetch2LvlST origM nd.src
            subAcc <- newSTRef (the (List (UOpId, UOpId)) [])
            forEachST origL (\(_, on) => forEachST on.src (\v => do mv <- lookupNatMap subs v; whenJustST mv (\v' => modifySTRef subAcc ((v, v') ::))))
            subL <- readSTRef subAcc
            pure (tryPeepNodeWith (\u => lookup u origL) (\u => fromMaybe u (lookup u subL)) (\_ => Nothing) nd nd1))
        (do accL <- fetch2LvlST accM nd1.src
            pure (tryPeepNodeWith (\_ => Nothing) id (\u => lookup u accL) nd nd1)))
    case mPeep of
      Nothing => do _ <- pushSTVec out nd1; insertNatMap accM nd1.nodeId nd1; consNatMap rgnM nd1.home nd1
      Just pe => do resId <- emitPeepST rw nd1.home pe; insertNatMap subs nd1.nodeId resId; writeSTRef chg True)
  didChg <- readSTRef chg
  ifST (not didChg) (pure Nothing) (do
    ndsRaw <- toListSTVec out
    ndsOut <- newSTVec {s} (length ndsRaw)
    forEachST ndsRaw (\nd => do
      ss' <- remapSrcST subs nd.src
      _ <- pushSTVec ndsOut ({ src := ss' } nd); pure ())
    rgnsOut <- newSTVec {s} (length fg.regions)
    forEachST fg.regions (\rn => do
      ss' <- remapSrcST subs rn.stmts; tm' <- lookupNatMapOr subs rn.term rn.term
      _ <- pushSTVec rgnsOut ({ stmts := ss', term := tm' } rn); pure ())
    nds' <- toListSTVec ndsOut; rgs' <- toListSTVec rgnsOut
    pure (Just ({ nodes := nds', regions := rgs' } fg))))

public export rewriteDivConstFn : FnGraph -> FnGraph
rewriteDivConstFn fg = fromMaybe fg (rewriteDivConstChanged fg)

||| Apply `DivConst` + branchless peepholes across every function in a `UIRModule`.
public export rewriteDivConstModule : UIRModule -> UIRModule
rewriteDivConstModule m = { fns := map rewriteDivConstFn m.fns } m
