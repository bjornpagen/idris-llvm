-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Exact branchless constant division/modulo magic-number synthesizer and pure
||| `UOp` peephole transformer.
|||
||| Implements Granlund-Montgomery unsigned division (`UDivPlan`),
||| modular-inverse divisibility testing (`DivisibilityPlan`, `x % d == 0`),
||| exact signed Euclidean division (`UOp.Bits.bitEuclidDivMod`) via Warren
||| §10-6 XOR-symmetry, and Minotaur/Hydra branchless range-check / `abs` /
||| monus / mask-select. A remainder is the operand less its quotient's multiple.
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

-- 2. Exact modular-inverse divisibility test `n % d == 0` (Granlund-Montgomery Thm 9.1)
public export data DivisibilityPlan = DivAlways | DivMaskZero Integer | DivModInvOdd Integer Integer | DivModInvEven Nat Integer Integer
public export planDivisibleConst : (w : Width) -> (d : Integer) -> Maybe DivisibilityPlan
planDivisibleConst w dRaw =
  let d = maskBits w dRaw
  in if d == 0 then Nothing else if d == 1 then Just DivAlways
     else let tz = countTrailingZeros w d
          in if pow2I tz == d then Just (DivMaskZero (d - 1))
             else let dInv = modInvPow2 w (d `div` pow2I tz); qMax = (widthMod w - 1) `div` d
                  in Just (if tz == 0 then DivModInvOdd dInv qMax else DivModInvEven tz dInv qMax)

-- 3. Exact signed Euclidean division/modulo (Warren §10-6 XOR-symmetry)
public export data EuclidDivPlan = EDivId | EDivNeg | EDivShrS Nat | EDivNegShrS Nat | EDivIntMin | EDivXorMul Bool Integer Nat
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

-- 4. Pure UOp peephole transformer (DivConst + Minotaur/Hydra branchless idioms)
public export
data PeepExpr : Type where
  PVar : UOpId -> PeepExpr
  PConst : ConstVal -> PeepExpr
  PUnary : (op : AluOp) -> Ty -> PeepExpr -> {auto 0 one : aluArity op = 1} -> PeepExpr
  PBin : (op : AluOp) -> {auto 0 two : aluArity op = 2} -> Ty -> PeepExpr -> PeepExpr -> PeepExpr
  PCast : (op : CastOp) -> (t : Ty) -> PeepExpr -> {auto 0 scalar : scalarCast op t = True} -> PeepExpr

public export
peepVars : PeepExpr -> List UOpId
peepVars (PVar u) = [u]
peepVars (PConst _) = []
peepVars (PUnary _ _ x) = peepVars x
peepVars (PBin _ _ x y) = peepVars x ++ peepVars y
peepVars (PCast _ _ x) = peepVars x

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
-- Combine coefficients in the machine ring. A PVar always refers to an
-- already scheduled value, including a shared or effectful producer.
integerRecipe : (UOpId -> Maybe UOpNode) -> Width -> Signedness ->
                AluOp -> UOpId -> UOpId -> Maybe PeepExpr
integerRecipe g w s op x y = case op of
  AluAdd => cancel x y <|> cancel y x <|> combine
  AluMul => productOf x y <|> productOf y x
  AluAnd => absorb AluOr x y <|> absorb AluOr y x <|> do
    a <- complement x
    b <- complement y
    pure (PUnary AluBitNot ty (PBin AluOr ty (PVar a) (PVar b)))
  AluOr => absorb AluAnd x y <|> absorb AluAnd y x <|> do
    a <- complement x
    b <- complement y
    pure (PUnary AluBitNot ty (PBin AluAnd ty (PVar a) (PVar b)))
  _ => Nothing
  where
    ty : Ty
    ty = TInt w s
    literal : UOpId -> Maybe Integer
    literal u = do
      (v, sign, k) <- getIntC g u
      guard (w == v && sign == s)
      pure k
    operands : AluOp -> UOpId -> Maybe (List UOpId)
    operands a u = do
      n <- g u
      guard (n.ty == ty && n.instr == InstAlu a)
      pure n.src
    complement : UOpId -> Maybe UOpId
    complement u = do
      [v] <- operands AluBitNot u | _ => Nothing
      pure v
    absorb : AluOp -> UOpId -> UOpId -> Maybe PeepExpr
    absorb a u v = do
      xs <- operands a v
      guard (elem u xs)
      pure (PVar u)
    term : UOpId -> UOpId -> Maybe (UOpId, Integer)
    term a b = map (a,) (literal b) <|> map (b,) (literal a)
    cancel : UOpId -> UOpId -> Maybe PeepExpr
    cancel u v = do
      k <- literal v
      [a,b] <- operands AluAdd u | _ => Nothing
      (base, l) <- term a b
      guard (maskBits w (l + k) == 0)
      pure (PVar base)
    shift : UOpId -> Integer -> Maybe PeepExpr
    shift u k = do
      let bits = maskBits w k
      guard (bits > 1 && bitAnd w bits (bits - 1) == 0)
      let by = pBits w s (cast (countTrailingZeros w bits))
      pure $ case s of
        Signed => PBin AluShlS ty (PVar u) by
        Unsigned => PBin AluShlU ty (PVar u) by
    productOf : UOpId -> UOpId -> Maybe PeepExpr
    productOf u v = literal v >>= shift u
    coefficient : UOpId -> (UOpId, Integer)
    coefficient u = case operands AluMul u of
      Just [a,b] => fromMaybe (u,1) (term a b)
      _ => (u,1)
    combine : Maybe PeepExpr
    combine = do
      let (a, p) = coefficient x
          (b, q) = coefficient y
      guard (a == b && (a /= x || b /= y))
      let k = maskBits w (p + q)
      if k == 0 then pure (pBits w s 0) else if k == 1 then pure (PVar a) else
        shift a k <|> do
          hi <- shift a (k - 2)
          pure (PBin AluAdd ty hi (PBin AluAdd ty (PVar a) (PVar a)))

-- A test for nonzero is the value itself precisely for a one-bit range.
widenBit : (UOpId -> Maybe UOpNode) -> Width -> Signedness ->
           UOpId -> UOpId -> UOpId -> UOpId -> Maybe PeepExpr
widenBit g w s x y t f = do
  guard (getIntC g t == Just (w, s, 1) && getIntC g f == Just (w, s, 0))
  (v, z) <- (map (x,) (getIntC g y)) <|> (map (y,) (getIntC g x))
  (TInt b Unsigned, [_, k], InstAlu op) <- map viewNode (g v) | _ => Nothing
  guard (z == (b, Unsigned, 0) && widthBits b < widthBits w)
  let one = getIntC g k
  guard ((op == AluAnd && one == Just (b, Unsigned, 1)) ||
         (op == AluShrU && one == Just (b, Unsigned, cast (minus (widthBits b) 1))))
  pure (PCast CastZExt (TInt w s) (PVar v))

public export tryPeepNodeWith : (UOpId -> UOpId) -> (UOpId -> Maybe UOpNode) -> UOpNode -> UOpNode -> Maybe PeepExpr
tryPeepNodeWith res g ndOrig nd = case (nd.instr, nd.ty, nd.src) of
  (InstAlu op, TInt w s, [x, y]) => integerRecipe g w s op x y <|>
    if op == AluOr then tryBitMaskSelect g nd.ty x y else do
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
    e <- tryDivisible g res eqZ oa ob <|> tryDivisible g res eqZ ob oa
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
    if op == AluNe then widenBit g w s x y t f else case s of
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
