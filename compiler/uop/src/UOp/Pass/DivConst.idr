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
import UOp.Arena
import UOp.Bits
import UOp.Op
import UOp.Typed
import UOp.Types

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
public export
data PeepExpr : Type where
  PVar : UOpId -> PeepExpr
  PConst : ConstVal -> PeepExpr
  PUnary : (op : AluOp) -> Ty -> PeepExpr -> {auto 0 one : aluArity op = 1} -> PeepExpr
  PBin : (op : AluOp) -> {auto 0 two : aluArity op = 2} -> Ty -> PeepExpr -> PeepExpr -> PeepExpr
  PCast : (op : CastOp) -> (t : Ty) -> PeepExpr -> {auto 0 scalar : scalarCast op t = True} -> PeepExpr

widenW : Width -> Maybe Width; widenW W8 = Just W16; widenW W16 = Just W32; widenW W32 = Just W64; widenW W64 = Nothing

public export
pBits : Width -> Signedness -> Integer -> PeepExpr
pBits w s r = PConst (CBits w s (interpBits w s r))

peepMulHiU : Width -> PeepExpr -> Integer -> Maybe PeepExpr
peepMulHiU w x m = map (\w2 => let t2 = TInt w2 Unsigned in
  PCast CastTrunc (TInt w Unsigned) (PBin AluShrU t2 (PBin AluMul t2 (PCast CastZExt (TInt w2 Unsigned) x) (pBits w2 Unsigned m)) (pBits w2 Unsigned (cast (widthBits w))))) (widenW w)

peepUDiv : Width -> PeepExpr -> UDivPlan -> Maybe PeepExpr
peepUDiv _ x UDivId                  = Just x
peepUDiv w x (UDivShift k)           = Just (PBin AluShrU (TInt w Unsigned) x (pBits w Unsigned (cast k)))
peepUDiv w x (UDivFastMul m s)       = map (\h => PBin AluShrU (TInt w Unsigned) h (pBits w Unsigned (cast s))) (peepMulHiU w x m)
peepUDiv w x (UDivPreShiftMul k m s) = map (\h => PBin AluShrU (TInt w Unsigned) h (pBits w Unsigned (cast s))) (peepMulHiU w (PBin AluShrU (TInt w Unsigned) x (pBits w Unsigned (cast k))) m)
peepUDiv w x (UDivFullGM m s)        = map (\t => let u = TInt w Unsigned in
  PBin AluShrU u (PBin AluAdd u t (PBin AluShrU u (PBin AluSub u x t) (pBits w Unsigned 1))) (pBits w Unsigned (cast s))) (peepMulHiU w x m)

peepEuclidDiv : Width -> PeepExpr -> EuclidDivPlan -> Maybe PeepExpr
peepEuclidDiv _ a EDivId              = Just a
peepEuclidDiv w a EDivNeg             = Just (PUnary AluNeg (TInt w Signed) a)
peepEuclidDiv w a (EDivShrS k)        = Just (PBin AluShrS (TInt w Signed) a (pBits w Signed (cast k)))
peepEuclidDiv w a (EDivNegShrS k)     = Just (PUnary AluNeg (TInt w Signed) (PBin AluShrS (TInt w Signed) a (pBits w Signed (cast k))))
peepEuclidDiv w a EDivIntMin          =
  Just (PCast CastBitcast (TInt w Signed) (PBin AluShrU (TInt w Unsigned) (PCast CastBitcast (TInt w Unsigned) a) (pBits w Unsigned (cast (minus (widthBits w) 1)))))
peepEuclidDiv w a (EDivXorMul ng m sh) = let sT = TInt w Signed; uT = TInt w Unsigned; s = PBin AluShrS sT a (pBits w Signed (cast (minus (widthBits w) 1))) in
  map (\h => let q = PBin AluXor sT (PCast CastBitcast (TInt w Signed) (PBin AluShrU uT h (pBits w Unsigned (cast sh)))) s
             in if ng then PUnary AluNeg sT q else q) (peepMulHiU w (PCast CastBitcast (TInt w Unsigned) (PBin AluXor sT a s)) m)

peepDivisible : Width -> Bool -> PeepExpr -> DivisibilityPlan -> PeepExpr
peepDivisible _ eqZ _ DivAlways = PConst (CBool eqZ)
peepDivisible w eqZ x (DivMaskZero mask) =
  let bits = PBin AluAnd (TInt w Unsigned) x (pBits w Unsigned mask)
      zero = pBits w Unsigned 0
  in if eqZ then PBin AluEq TBool bits zero else PBin AluNe TBool bits zero
peepDivisible w eqZ x (DivModInvOdd dInv qMax) =
  let p = PBin AluMul (TInt w Unsigned) x (pBits w Unsigned dInv); q = pBits w Unsigned qMax
  in if eqZ then PBin AluULe TBool p q else PBin AluULt TBool q p
peepDivisible w eqZ x (DivModInvEven k dInv qMax) =
  let u = TInt w Unsigned; p = PBin AluMul u x (pBits w Unsigned dInv); q = pBits w Unsigned qMax
      r = PBin AluOr u (PBin AluShrU u p (pBits w Unsigned (cast k))) (PBin AluShlU u p (pBits w Unsigned (cast (minus (widthBits w) k))))
  in if eqZ then PBin AluULe TBool r q else PBin AluULt TBool q r

-- Branchless boundary parsers & peephole rules
data BoundDir = BLo | BHi
record CmpBound where { constructor MkCmpBound; varId : UOpId; width : Width; sign : Signedness; dir : BoundDir; strict : Bool; bound : Integer }

getIntC : (UOpId -> Maybe UOpNode) -> UOpId -> Maybe (Width, Signedness, Integer)
getIntC g u = do
  (t, [], InstConst (CBits w s raw)) <- map viewNode (g u) | _ => Nothing
  guard (t == TInt w s)
  pure (w, s, interpBits w s raw)

isOpSrc : (UOpId -> Maybe UOpNode) -> UOpId -> AluOp -> List UOpId -> Bool
isOpSrc g u a ss = case g u of Just n => n.instr == InstAlu a && n.src == ss; Nothing => False

extractCmpBound : (UOpId -> Maybe UOpNode) -> UOpId -> Maybe CmpBound
extractCmpBound g u = case g u of
  Just nd => case (nd.instr, nd.ty, nd.src) of
    (InstAlu aop, TBool, [a, b]) =>
      let mI : Maybe (Signedness, Bool) = case aop of
            AluSLt => Just (Signed, True); AluSLe => Just (Signed, False)
            AluULt => Just (Unsigned, True); AluULe => Just (Unsigned, False); _ => Nothing
      -- A checked integer comparison pins both operands to the comparison's signedness.
      -- Its variable can be a block argument with no instruction.
      in mI >>= \(cs, st) => case (getIntC g a, getIntC g b) of
           (Nothing, Just (w, vs, r)) => guard (vs == cs) $> MkCmpBound a w cs BHi st r
           (Just (w, vs, r), Nothing) => guard (vs == cs) $> MkCmpBound b w cs BLo st r
           _ => Nothing
    _ => Nothing
  Nothing => Nothing

tryRangeCheck : CmpBound -> CmpBound -> Maybe PeepExpr
tryRangeCheck a b =
  if a.varId /= b.varId || a.width /= b.width || a.sign /= b.sign then Nothing
  else case (a.dir, b.dir) of (BLo, BHi) => build a b; (BHi, BLo) => build b a; _ => Nothing
  where
    build : CmpBound -> CmpBound -> Maybe PeepExpr
    build loB hiB =
      let w = loB.width; s = loB.sign; ty = TInt w s
          maxD = case s of Signed => widthSignBit w - 1; Unsigned => widthMod w - 1
      in if loB.strict && loB.bound >= maxD then Just (PConst (CBool False))
         else let lo = if loB.strict then loB.bound + 1 else loB.bound; hi = hiB.bound
                  sh = if maskBits w lo == 0 then PVar loB.varId else PBin AluSub ty (PVar loB.varId) (pBits w s lo)
                  asU = case s of Signed => PCast CastBitcast (TInt w Unsigned) sh; Unsigned => sh
              in if hiB.strict then if lo >= hi then Just (PConst (CBool False)) else Just (PBin AluULt TBool asU (pBits w Unsigned (bitSub w hi lo)))
                 else if lo > hi then Just (PConst (CBool False))
                 else if lo == hi then Just (PBin AluEq TBool (PVar loB.varId) (pBits w s lo))
                 else let sp = bitSub w hi lo in Just (if sp == widthMod w - 1 then PConst (CBool True) else PBin AluULe TBool asU (pBits w Unsigned sp))

tryBitMaskSelect : (UOpId -> Maybe UOpNode) -> Ty -> UOpId -> UOpId -> Maybe PeepExpr
tryBitMaskSelect g ty l r = case (g l, g r) of
  (Just ln, Just rn) =>
    if ln.instr == InstAlu AluAnd && rn.instr == InstAlu AluAnd then
      case (ln.src, rn.src) of
        ([a1, a2], [b1, b2]) =>
          let pair : (UOpId, UOpId) -> (UOpId, UOpId) -> Maybe PeepExpr
              pair (x1, x2) (y1, y2) =
                let mk : UOpId -> UOpId -> UOpId -> PeepExpr
                    mk a b m = PBin AluXor ty (PVar b) (PBin AluAnd ty (PBin AluXor ty (PVar a) (PVar b)) (PVar m))
                in if isOpSrc g y2 AluBitNot [x2] then Just (mk x1 y1 x2) else if isOpSrc g y1 AluBitNot [x2] then Just (mk x1 y2 x2)
                   else if isOpSrc g y2 AluBitNot [x1] then Just (mk x2 y1 x1) else if isOpSrc g y1 AluBitNot [x1] then Just (mk x2 y2 x1)
                   else Nothing
          in case pair (a1, a2) (b1, b2) of Just e => Just e; Nothing => pair (b1, b2) (a1, a2)
        _ => Nothing
    else Nothing
  _ => Nothing

tryDivisible : (UOpId -> Maybe UOpNode) -> (UOpId -> UOpId) -> Bool -> UOpId -> UOpId -> Maybe PeepExpr
tryDivisible gO res eqZ remId zeroId = do
  (w, Unsigned, 0) <- getIntC gO zeroId | _ => Nothing
  (ty, [x, dId], InstAlu AluURem) <- map viewNode (gO remId) | _ => Nothing
  (dw, Unsigned, d) <- getIntC gO dId | _ => Nothing
  guard (ty == TInt w Unsigned && dw == w)
  plan <- planDivisibleConst w d
  pure (peepDivisible w eqZ (PVar (res x)) plan)

||| Pure single-node peephole matcher covering constant div/mod, divisibility
||| tests, branchless range-checks, branchless `abs`, monus, and mask-select.
public export tryPeepNodeWith : (UOpId -> Maybe UOpNode) -> (UOpId -> UOpId) -> (UOpId -> Maybe UOpNode) -> UOpNode -> UOpNode -> Maybe PeepExpr
tryPeepNodeWith gO res g ndOrig nd = case (nd.instr, nd.ty, nd.src) of
  (InstAlu op, TInt w s, [x, y]) => if op == AluOr then tryBitMaskSelect g nd.ty x y
    else do
      guard (aluRequiresNonZero op)
      (dw, ds, d) <- getIntC g y
      guard (dw == w && ds == s)
      let rem = \q, k => PBin AluSub nd.ty (PVar x) (PBin AluMul nd.ty q (pBits w s k))
          mask = \k => PBin AluAnd nd.ty (PVar x) (pBits w s (k - 1))
      case (op, s) of
        (AluUDiv, Unsigned) => planUDivConst w d (widthMod w - 1) >>= peepUDiv w (PVar x)
        (AluURem, Unsigned) => do
          plan <- planUDivConst w d (widthMod w - 1)
          case plan of
            UDivId => Just (pBits w s 0)
            UDivShift _ => Just (mask d)
            _ => map (\q => rem q d) (peepUDiv w (PVar x) plan)
        (AluEuclidDiv, Signed) => planEuclidDivConst w d >>= peepEuclidDiv w (PVar x)
        (AluEuclidMod, Signed) => do
          plan <- planEuclidDivConst w (abs d)
          case plan of
            EDivId => Just (pBits w s 0)
            EDivShrS _ => Just (mask (abs d))
            EDivIntMin => Just (mask (abs d))
            _ => map (\q => rem q (abs d)) (peepEuclidDiv w (PVar x) plan)
        _ => Nothing
  (InstAlu cmp, TBool, [a,b]) => do
    guard ((cmp == AluEq || cmp == AluNe) && ndOrig.instr == nd.instr && ndOrig.ty == TBool)
    [oa,ob] <- pure ndOrig.src | _ => Nothing
    let eqZ = cmp == AluEq
    e <- tryDivisible gO res eqZ oa ob <|> tryDivisible gO res eqZ ob oa
    let x = res oa; y = res ob
    guard ((x == a && y == b) || (x == b && y == a))
    pure e
  (InstWhere, TBool, [c, t, f]) => do
    (TBool, [], InstConst (CBool False)) <- map viewNode (g f) | _ => Nothing
    lo <- extractCmpBound g c
    hi <- extractCmpBound g t
    tryRangeCheck lo hi
  (InstWhere, TInt w s, [c, t, f]) => do
    (TBool, [x,y], InstAlu op) <- map viewNode (g c) | _ => Nothing
    let zero = \u => getIntC g u == Just (w, s, 0)
    case s of
      Signed => do
        guard (op == AluSLt || op == AluSLe)
        v <- (guard (zero y && f == x && isOpSrc g t AluNeg [x]) $> PVar x) <|>
             (guard (zero x && t == y && isOpSrc g f AluNeg [y]) $> PVar y)
        let sign = PBin AluShrS nd.ty v (pBits w s (cast (minus (widthBits w) 1)))
        pure (PBin AluSub nd.ty (PBin AluXor nd.ty v sign) sign)
      Unsigned => do
        guard (op == AluULt || op == AluULe)
        (a,b) <- (guard (zero t && isOpSrc g f AluSub [x,y]) $> (x,y)) <|>
                 (guard (zero f && isOpSrc g t AluSub [y,x]) $> (y,x))
        pure (PBin AluSub nd.ty (PBin AluMax nd.ty (PVar a) (PVar b)) (PVar b))
  _ => Nothing
