-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pure algebraic simplification, branchless constant div/mod/range/abs/monus/select
||| synthesis, exact constant folding, `SortedMap`-backed scoped CSE, and barrier
||| eviction proofs.
module UOp.Pass.Rewrite.Pure

import Data.Bits
import Data.List
import Data.Maybe
import Data.SortedMap
import Linear.ST
import UOp.Arena
import UOp.Bits
import public UOp.Effects
import UOp.ExtSym
import UOp.Op
import UOp.Pass.STTables
import UOp.Typed
import UOp.Types
import UOp.Value

%hide Linear.ST.(>>)
%hide Prelude.Interfaces.guard
%default total

guard : Bool -> Maybe ()
guard True = Just ()
guard False = Nothing

-- ---------------------------------------------------------------------------
-- Exact branchless constant division/modulo magic-number synthesizer
-- (Granlund-Montgomery PLDI 1994, Warren §10-6, Minotaur/Hydra idioms)
-- ---------------------------------------------------------------------------

pow2I : Nat -> Integer; pow2I Z = 1; pow2I (S k) = 2 * pow2I k
ceilLog2Go : Nat -> Integer -> Integer -> Nat -> Nat
ceilLog2Go k _ _ Z = k
ceilLog2Go k p d (S f) = if p >= d then k else ceilLog2Go (S k) (p * 2) d f
public export ceilLog2 : Width -> Integer -> Nat
ceilLog2 w d = ceilLog2Go 0 1 d (S (widthBits w))

ctzGo : Nat -> Integer -> Nat
ctzGo Z _ = 0
ctzGo (S f) d = if d > 0 && d `mod` 2 == 0 then S (ctzGo f (d `div` 2)) else 0
public export countTrailingZeros : Width -> Integer -> Nat
countTrailingZeros w d = ctzGo (widthBits w) d

public export modInvPow2 : Width -> Integer -> Integer
modInvPow2 w d = go 6 1 where
  go : Nat -> Integer -> Integer; go Z x = maskBits w x; go (S k) x = go k (maskBits w (x * (2 - d * x)))

public export
data UDivPlan = UDivId | UDivShift Nat | UDivFastMul Integer Nat | UDivPreShiftMul Nat Integer Nat | UDivFullGM Integer Nat

public export
Eq UDivPlan where
  UDivId == UDivId = True; UDivShift a == UDivShift b = a == b
  UDivFastMul m1 s1 == UDivFastMul m2 s2 = m1 == m2 && s1 == s2
  UDivPreShiftMul k1 m1 s1 == UDivPreShiftMul k2 m2 s2 = k1 == k2 && m1 == m2 && s1 == s2
  UDivFullGM m1 s1 == UDivFullGM m2 s2 = m1 == m2 && s1 == s2; _ == _ = False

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

public export data DivisibilityPlan = DivAlways | DivMaskZero Integer | DivModInvOdd Integer Integer | DivModInvEven Nat Integer Integer
public export planDivisibleConst : (w : Width) -> (d : Integer) -> Maybe DivisibilityPlan
planDivisibleConst w dRaw =
  let d = maskBits w dRaw
  in if d == 0 then Nothing else if d == 1 then Just DivAlways
     else let tz = countTrailingZeros w d
          in if pow2I tz == d then Just (DivMaskZero (d - 1))
             else let dInv = modInvPow2 w (d `div` pow2I tz); qMax = (widthMod w - 1) `div` d
                  in Just (if tz == 0 then DivModInvOdd dInv qMax else DivModInvEven tz dInv qMax)

public export data EuclidDivPlan = EDivId | EDivNeg | EDivShrS Nat | EDivNegShrS Nat | EDivIntMin | EDivXorMul Bool Integer Nat
public export planEuclidDivConst : (w : Width) -> (d : Integer) -> Maybe EuclidDivPlan
planEuclidDivConst w dRaw =
  let d = toSigned w dRaw; signB = widthSignBit w
  in if d == 0 then Nothing else if d == 1 then Just EDivId else if d == (-1) then Just EDivNeg
     else if d == negate signB then Just EDivIntMin
     else let absD = abs d; tz = countTrailingZeros w absD
          in if pow2I tz == absD then Just (if d > 0 then EDivShrS tz else EDivNegShrS tz)
             else let s = minus (ceilLog2 w absD) 1; m = (pow2I (widthBits w + s) `div` absD) + 1
                  in Just (EDivXorMul (d < 0) m s)

public export
data PeepExpr : Type where
  PVar   : UOpId -> PeepExpr
  PConst : ConstVal -> PeepExpr
  PUnary : (op : AluOp) -> Ty -> PeepExpr -> {auto 0 one : aluArity op = 1} -> PeepExpr
  PBin   : (op : AluOp) -> {auto 0 two : aluArity op = 2} -> Ty -> PeepExpr -> PeepExpr -> PeepExpr
  PCast  : (op : CastOp) -> (t : Ty) -> PeepExpr -> {auto 0 scalar : scalarCast op t = True} -> PeepExpr

public export peepVars : PeepExpr -> List UOpId
peepVars (PVar u) = [u]; peepVars (PConst _) = []; peepVars (PUnary _ _ x) = peepVars x
peepVars (PBin _ _ x y) = peepVars x ++ peepVars y; peepVars (PCast _ _ x) = peepVars x

widenW : Width -> Maybe Width; widenW W8 = Just W16; widenW W16 = Just W32; widenW W32 = Just W64; widenW W64 = Nothing
public export pBits : Width -> Signedness -> Integer -> PeepExpr
pBits w s r = PConst (CBits w s (interpBits w s r))

peepMulHiU : Width -> PeepExpr -> Integer -> Maybe PeepExpr
peepMulHiU w x m = map (\w2 =>
  PCast CastTrunc (TInt w Unsigned)
    (PBin AluShrU (TInt w2 Unsigned)
      (PBin AluMul (TInt w2 Unsigned) (PCast CastZExt (TInt w2 Unsigned) x) (pBits w2 Unsigned m))
      (pBits w2 Unsigned (cast (widthBits w))))) (widenW w)

peepUDiv : Width -> PeepExpr -> UDivPlan -> Maybe PeepExpr
peepUDiv _ x UDivId = Just x
peepUDiv w x (UDivShift k) = Just (PBin AluShrU (TInt w Unsigned) x (pBits w Unsigned (cast k)))
peepUDiv w x (UDivFastMul m s) = map (\h => PBin AluShrU (TInt w Unsigned) h (pBits w Unsigned (cast s))) (peepMulHiU w x m)
peepUDiv w x (UDivPreShiftMul k m s) = map (\h => PBin AluShrU (TInt w Unsigned) h (pBits w Unsigned (cast s))) (peepMulHiU w (PBin AluShrU (TInt w Unsigned) x (pBits w Unsigned (cast k))) m)
peepUDiv w x (UDivFullGM m s) = map (\t => let u = TInt w Unsigned in
  PBin AluShrU u (PBin AluAdd u t (PBin AluShrU u (PBin AluSub u x t) (pBits w Unsigned 1))) (pBits w Unsigned (cast s))) (peepMulHiU w x m)

peepEuclidDiv : Width -> PeepExpr -> EuclidDivPlan -> Maybe PeepExpr
peepEuclidDiv _ a EDivId = Just a
peepEuclidDiv w a EDivNeg = Just (PUnary AluNeg (TInt w Signed) a)
peepEuclidDiv w a (EDivShrS k) = Just (PBin AluShrS (TInt w Signed) a (pBits w Signed (cast k)))
peepEuclidDiv w a (EDivNegShrS k) = Just (PUnary AluNeg (TInt w Signed) (PBin AluShrS (TInt w Signed) a (pBits w Signed (cast k))))
peepEuclidDiv w a EDivIntMin =
  Just (PCast CastBitcast (TInt w Signed) (PBin AluShrU (TInt w Unsigned) (PCast CastBitcast (TInt w Unsigned) a) (pBits w Unsigned (cast (minus (widthBits w) 1)))))
peepEuclidDiv w a (EDivXorMul ng m sh) =
  let s = PBin AluShrS (TInt w Signed) a (pBits w Signed (cast (minus (widthBits w) 1)))
  in map (\h => let q = PBin AluXor (TInt w Signed) (PCast CastBitcast (TInt w Signed) (PBin AluShrU (TInt w Unsigned) h (pBits w Unsigned (cast sh)))) s
                in if ng then PUnary AluNeg (TInt w Signed) q else q) (peepMulHiU w (PCast CastBitcast (TInt w Unsigned) (PBin AluXor (TInt w Signed) a s)) m)

peepDivisible : Width -> Bool -> PeepExpr -> DivisibilityPlan -> PeepExpr
peepDivisible _ eqZ _ DivAlways = PConst (CBool eqZ)
peepDivisible w eqZ x (DivMaskZero mask) =
  let bits = PBin AluAnd (TInt w Unsigned) x (pBits w Unsigned mask); zero = pBits w Unsigned 0
  in if eqZ then PBin AluEq TBool bits zero else PBin AluNe TBool bits zero
peepDivisible w eqZ x (DivModInvOdd dInv qMax) =
  let p = PBin AluMul (TInt w Unsigned) x (pBits w Unsigned dInv); q = pBits w Unsigned qMax
  in if eqZ then PBin AluULe TBool p q else PBin AluULt TBool q p
peepDivisible w eqZ x (DivModInvEven k dInv qMax) =
  let u = TInt w Unsigned; p = PBin AluMul u x (pBits w Unsigned dInv); q = pBits w Unsigned qMax
      r = PBin AluOr u (PBin AluShrU u p (pBits w Unsigned (cast k))) (PBin AluShlU u p (pBits w Unsigned (cast (minus (widthBits w) k))))
  in if eqZ then PBin AluULe TBool r q else PBin AluULt TBool q r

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
  (Just ln, Just rn) => case (ln.instr, ln.src, rn.instr, rn.src) of
    (InstAlu AluAnd, [a1, a2], InstAlu AluAnd, [b1, b2]) =>
      let pair : (UOpId, UOpId) -> (UOpId, UOpId) -> Maybe PeepExpr
          pair (x1, x2) (y1, y2) =
            let mk : UOpId -> UOpId -> UOpId -> PeepExpr
                mk a b m = PBin AluXor ty (PVar b) (PBin AluAnd ty (PBin AluXor ty (PVar a) (PVar b)) (PVar m))
            in if isOpSrc g y2 AluBitNot [x2] then Just (mk x1 y1 x2) else if isOpSrc g y1 AluBitNot [x2] then Just (mk x1 y2 x2)
               else if isOpSrc g y2 AluBitNot [x1] then Just (mk x2 y1 x1) else if isOpSrc g y1 AluBitNot [x1] then Just (mk x2 y2 x1)
               else Nothing
      in pair (a1, a2) (b1, b2) <|> pair (b1, b2) (a1, a2)
    _ => Nothing
  _ => Nothing

tryDivisible : (UOpId -> Maybe UOpNode) -> (UOpId -> UOpId) -> Bool -> UOpId -> UOpId -> Maybe PeepExpr
tryDivisible gO res eqZ remId zeroId = do
  (w, Unsigned, 0) <- getIntC gO zeroId | _ => Nothing
  (ty, [x, dId], InstAlu AluURem) <- map viewNode (gO remId) | _ => Nothing
  (dw, Unsigned, d) <- getIntC gO dId | _ => Nothing
  guard (ty == TInt w Unsigned && dw == w)
  plan <- planDivisibleConst w d
  pure (peepDivisible w eqZ (PVar (res x)) plan)

integerRecipe : (UOpId -> Maybe UOpNode) -> Width -> Signedness -> AluOp -> UOpId -> UOpId -> Maybe PeepExpr
integerRecipe g w s op x y = case op of
  AluAdd => cancel x y <|> cancel y x <|> combine
  AluMul => (literal y >>= shift x) <|> (literal x >>= shift y)
  AluAnd => absorb AluOr x y <|> absorb AluOr y x <|> do a <- comp x; b <- comp y; pure (PUnary AluBitNot ty (PBin AluOr ty (PVar a) (PVar b)))
  AluOr => absorb AluAnd x y <|> absorb AluAnd y x <|> do a <- comp x; b <- comp y; pure (PUnary AluBitNot ty (PBin AluAnd ty (PVar a) (PVar b)))
  _ => Nothing
  where
    ty : Ty; ty = TInt w s
    literal : UOpId -> Maybe Integer; literal u = do (v, sign, k) <- getIntC g u; guard (w == v && sign == s); pure k
    ops : AluOp -> UOpId -> Maybe (List UOpId); ops a u = do n <- g u; guard (n.ty == ty && n.instr == InstAlu a); pure n.src
    comp : UOpId -> Maybe UOpId
    comp u = do
      [v] <- ops AluBitNot u | _ => Nothing
      pure v
    absorb : AluOp -> UOpId -> UOpId -> Maybe PeepExpr
    absorb a u v = do
      xs <- ops a v
      guard (elem u xs)
      pure (PVar u)
    term : UOpId -> UOpId -> Maybe (UOpId, Integer)
    term a b = map (a,) (literal b) <|> map (b,) (literal a)
    cancel : UOpId -> UOpId -> Maybe PeepExpr
    cancel u v = do
      k <- literal v
      [a, b] <- ops AluAdd u | _ => Nothing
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
    coeff : UOpId -> (UOpId, Integer)
    coeff u = case ops AluMul u of
      Just [a, b] => fromMaybe (u, 1) (term a b)
      _ => (u, 1)
    combine : Maybe PeepExpr
    combine = do
      let (a, p) = coeff x
      let (b, q) = coeff y
      guard (a == b && (a /= x || b /= y))
      let k = maskBits w (p + q)
      if k == 0 then pure (pBits w s 0) else if k == 1 then pure (PVar a)
        else shift a k <|> do
          hi <- shift a (k - 2)
          pure (PBin AluAdd ty hi (PBin AluAdd ty (PVar a) (PVar a)))

widenBit : (UOpId -> Maybe UOpNode) -> Width -> Signedness -> UOpId -> UOpId -> UOpId -> UOpId -> Maybe PeepExpr
widenBit g w s x y t f = do
  guard (getIntC g t == Just (w, s, 1) && getIntC g f == Just (w, s, 0))
  (v, z) <- map (x,) (getIntC g y) <|> map (y,) (getIntC g x)
  (TInt b Unsigned, [_, k], InstAlu op) <- map viewNode (g v) | _ => Nothing
  guard (z == (b, Unsigned, 0) && widthBits b < widthBits w)
  let one = getIntC g k
  guard ((op == AluAnd && one == Just (b, Unsigned, 1)) || (op == AluShrU && one == Just (b, Unsigned, cast (minus (widthBits b) 1))))
  pure (PCast CastZExt (TInt w s) (PVar v))

public export tryPeepNodeWith : (UOpId -> UOpId) -> (UOpId -> Maybe UOpNode) -> UOpNode -> UOpNode -> Maybe PeepExpr
tryPeepNodeWith res g ndOrig nd = case (nd.instr, nd.ty, nd.src) of
  (InstAlu op, TInt w s, [x, y]) => integerRecipe g w s op x y <|>
    if op == AluOr then tryBitMaskSelect g nd.ty x y else do
      guard (aluRequiresNonZero op)
      (dw, ds, d) <- getIntC g y; guard (dw == w && ds == s)
      let rem = \q, k => PBin AluSub nd.ty (PVar x) (PBin AluMul nd.ty q (pBits w s k))
          mask = \k => PBin AluAnd nd.ty (PVar x) (pBits w s (k - 1))
      case (op, s) of
        (AluUDiv, Unsigned) => planUDivConst w d (widthMod w - 1) >>= peepUDiv w (PVar x)
        (AluURem, Unsigned) => do
          plan <- planUDivConst w d (widthMod w - 1)
          case plan of UDivId => Just (pBits w s 0); UDivShift _ => Just (mask d); _ => map (\q => rem q d) (peepUDiv w (PVar x) plan)
        (AluEuclidDiv, Signed) => planEuclidDivConst w d >>= peepEuclidDiv w (PVar x)
        (AluEuclidMod, Signed) => do
          plan <- planEuclidDivConst w (abs d)
          case plan of EDivId => Just (pBits w s 0); EDivShrS _ => Just (mask (abs d)); EDivIntMin => Just (mask (abs d)); _ => map (\q => rem q (abs d)) (peepEuclidDiv w (PVar x) plan)
        _ => Nothing
  (InstAlu cmp, TBool, [a, b]) => do
    guard ((cmp == AluEq || cmp == AluNe) && ndOrig.instr == nd.instr && ndOrig.ty == TBool)
    [oa, ob] <- pure ndOrig.src | _ => Nothing
    e <- tryDivisible g res (cmp == AluEq) oa ob <|> tryDivisible g res (cmp == AluEq) ob oa
    let x = res oa
    let y = res ob
    guard ((x == a && y == b) || (x == b && y == a))
    pure e
  (InstWhere, TBool, [c, t, f]) => do
    (TBool, [], InstConst (CBool False)) <- map viewNode (g f) | _ => Nothing
    lo <- extractCmpBound g c; hi <- extractCmpBound g t; tryRangeCheck lo hi
  (InstWhere, TInt w s, [c, t, f]) => do
    (TBool, [x, y], InstAlu op) <- map viewNode (g c) | _ => Nothing
    let zero = \u => getIntC g u == Just (w, s, 0)
    if op == AluNe then widenBit g w s x y t f else case s of
      Signed => do
        guard (op == AluSLt || op == AluSLe)
        v <- (guard (zero y && f == x && isOpSrc g t AluNeg [x]) $> PVar x) <|> (guard (zero x && t == y && isOpSrc g f AluNeg [y]) $> PVar y)
        let sign = PBin AluShrS nd.ty v (pBits w s (cast (minus (widthBits w) 1)))
        pure (PBin AluSub nd.ty (PBin AluXor nd.ty v sign) sign)
      Unsigned => do
        guard (op == AluULt || op == AluULe)
        (a, b) <- (guard (zero t && isOpSrc g f AluSub [x, y]) $> (x, y)) <|> (guard (zero f && isOpSrc g t AluSub [y, x]) $> (y, x))
        pure (PBin AluSub nd.ty (PBin AluMax nd.ty (PVar a) (PVar b)) (PVar b))
  _ => Nothing

-- ---------------------------------------------------------------------------
-- Pure node predicates, scoped CSE, barrier eviction, and constant folding
-- ---------------------------------------------------------------------------

public export isHeapReadOp : Op -> Bool
isHeapReadOp OpField = True; isHeapReadOp OpTag = True; isHeapReadOp OpArrayIndex = True; isHeapReadOp _ = False

public export isPureExtNode : UOpNode -> Bool
isPureExtNode nd = case nd.instr of InstExtCall (BuiltinCall bs) => extCanHashCons (builtinExtSym bs); _ => False

export
readyValuesST : STMap UOpId s UOpNode -> STMap UOpId s BlockArg -> Bound Definitions ->
                (UOpId -> ST s (Maybe Bool)) -> List UOpId -> ST s Bool
readyValuesST _ _ _ _ [] = pure True
readyValuesST nodes args cap scheduled roots = do
  ok <- newSTRef True
  res <- visitOnceCheckedST cap roots (\u => do
    True <- readSTRef ok | False => pure []
    case !(scheduled u) of
      Just before => do writeSTRef ok before; pure []
      Nothing => do
        Just nd <- lookupNatMap nodes u | Nothing => containsNatMap args u >>= writeSTRef ok >> pure []
        ifST (floatingRecipe nd && scalar nd.ty nd.instr) (pure nd.src) (writeSTRef ok False >> pure []))
  either (const (pure False)) (const (readSTRef ok)) res
  where
    scalar : Ty -> Instruction -> Bool
    scalar _ (InstConst _) = True; scalar _ InstWhere = True
    scalar ty (InstAlu op) =
      (case ty of TInt _ _ => True; TBool => True; _ => False) && not (aluRequiresNonZero op) &&
      not (elem op [AluFAdd, AluFSub, AluFMul, AluFDiv, AluFNeg, AluFma, AluFloor, AluCeil, AluFEq, AluFNe, AluFLt, AluFLe,
                    AluRecip, AluFPow, AluSqrt, AluSin, AluCos, AluTan, AluASin, AluACos, AluATan, AluExp, AluLog, AluExp2, AluLog2, AluRsqrt])
    scalar _ _ = False

public export mkConstNode : UOpId -> RegionId -> ConstVal -> UOpNode
mkConstNode nid home cv = (mkPureNode nid (constTy cv) home [] (InstConst cv)).node
public export reparentRegion : Maybe RegionId -> RegionNode -> RegionNode
reparentRegion par r = { parent := par } r
public export withGraphNodes : List UOpNode -> FnGraph -> FnGraph
withGraphNodes ns g = { nodes := ns } g
public export withGraphBody : List UOpNode -> List RegionNode -> FnGraph -> FnGraph
withGraphBody ns rs g = { nodes := ns, regions := rs } g

public export
data OptMap : Type -> Type -> Type where
  EmptyMap : OptMap k v
  FilledMap : SortedMap k v -> OptMap k v
lookupOptMap : k -> OptMap k v -> Maybe v
lookupOptMap _ EmptyMap = Nothing; lookupOptMap k (FilledMap m) = lookup k m
public export insertOptMap : Ord k => k -> v -> OptMap k v -> OptMap k v
insertOptMap k v EmptyMap = FilledMap (singleton k v); insertOptMap k v (FilledMap m) = FilledMap (insert k v m)

public export
data CseKey = CKConstStr String | CKConstInt Nat Integer | CKConstAtom Nat Nat | CKOp Bits8 (List UOpId) | CKField UOpId Nat

public export
Eq CseKey where
  CKConstStr a == CKConstStr b = a == b; CKConstInt t1 v1 == CKConstInt t2 v2 = t1 == t2 && v1 == v2
  CKConstAtom s1 c1 == CKConstAtom s2 c2 = s1 == s2 && c1 == c2; CKOp o1 ss1 == CKOp o2 ss2 = o1 == o2 && ss1 == ss2
  CKField u i == CKField v j = u == v && i == j; _ == _ = False

cseKeyTag : CseKey -> Nat
cseKeyTag (CKConstStr _) = 0; cseKeyTag (CKConstInt _ _) = 1; cseKeyTag (CKConstAtom _ _) = 2; cseKeyTag (CKOp _ _) = 3; cseKeyTag (CKField _ _) = 4
thenCmp : Ordering -> Lazy Ordering -> Ordering; thenCmp EQ y = y; thenCmp r _ = r

public export
Ord CseKey where
  compare (CKConstStr a) (CKConstStr b) = compare a b
  compare (CKConstInt t1 v1) (CKConstInt t2 v2) = thenCmp (compare t1 t2) (compare v1 v2)
  compare (CKConstAtom s1 c1) (CKConstAtom s2 c2) = thenCmp (compare s1 s2) (compare c1 c2)
  compare (CKOp o1 ss1) (CKOp o2 ss2) = thenCmp (compare o1 o2) (compare ss1 ss2)
  compare (CKField u i) (CKField v j) = thenCmp (compare u v) (compare i j)
  compare a b = compare (cseKeyTag a) (cseKeyTag b)

cseKeyOf : Instruction -> List UOpId -> CseKey
cseKeyOf (InstConst cv) _ = case cv of
  CStr s => CKConstStr s; CUnit => CKConstInt 0 0; CBool b => CKConstInt 1 (if b then 1 else 0)
  CBits w s raw => CKConstInt (2 + cast (widthCode w) * 2 + cast (signedCode s)) (maskBits w raw)
  CF64 bits => CKConstInt 10 (cast bits); CChar c => CKConstInt 11 (cast (ord c))
  CBig n => CKConstInt 12 n; CAtom sid cid => CKConstAtom sid cid; CFin _ v => CKConstInt 13 (cast v)
cseKeyOf (InstField _ _ i) [u] = CKField u i
cseKeyOf instr ss = CKOp (opCode (instructionOp instr)) ss

public export data ConInfo = BuiltCell Nat | CheckedTag Integer | DefaultEdgeOf (List (Integer, RegionId)) RegionId

public export
record ScopeLayer where
  constructor MkScopeLayer
  rgnId : RegionId
  isolated : Bool
  pureCse : OptMap CseKey (List UOpNode)
  heapCse : OptMap CseKey (List UOpNode)
  cons : OptMap UOpId ConInfo

public export ScopeStack : Type
ScopeStack = List ScopeLayer
public export pushScopeLayer : RegionId -> Bool -> ScopeStack -> ScopeStack
pushScopeLayer rid iso sc = MkScopeLayer rid iso EmptyMap EmptyMap EmptyMap :: sc
public export isBarrierSensitiveCseOp : Op -> Bool
isBarrierSensitiveCseOp op = isHeapReadOp op || op == OpCall

public export insertCseLayer : UOpNode -> ScopeLayer -> ScopeLayer
insertCseLayer e l =
  let k = cseKeyOf e.instr e.src; put = \m => insertOptMap k (e :: fromMaybe [] (lookupOptMap k m)) m
  in if isBarrierSensitiveCseOp e.op then { heapCse := put l.heapCse } l else { pureCse := put l.pureCse } l

public export barrierHeapReads : ScopeStack -> ScopeStack
barrierHeapReads [] = []
barrierHeapReads (l :: ls) = MkScopeLayer l.rgnId l.isolated l.pureCse EmptyMap EmptyMap :: barrierHeapReads ls

public export inScope : (ScopeLayer -> Maybe a) -> ScopeStack -> Maybe a
inScope _ [] = Nothing
inScope ask (l :: ls) = case ask l of Just v => Just v; Nothing => if l.isolated then Nothing else inScope ask ls

findCse : Bool -> UOpNode -> ScopeStack -> Maybe UOpId
findCse heap nd = inScope (\l =>
  lookupOptMap (cseKeyOf nd.instr nd.src) (if heap then l.heapCse else l.pureCse) >>=
  map (.nodeId) . find (\e => e.ty == nd.ty && e.src == nd.src && e.instr == nd.instr))

public export lookupCse : ScopeStack -> UOpNode -> Maybe UOpId
lookupCse sc nd = findCse (isBarrierSensitiveCseOp nd.op) nd sc
public export lookupCon : ScopeStack -> UOpId -> Maybe ConInfo
lookupCon sc u = inScope (lookupOptMap u . (.cons)) sc

public export
barrierEvictsHeapCse : (sc : ScopeStack) -> (nd : UOpNode) -> isHeapReadOp nd.op = True -> lookupCse (barrierHeapReads sc) nd = Nothing
barrierEvictsHeapCse sc nd ho = rewrite ho in emptyReads sc where
  emptyReads : (s : ScopeStack) -> findCse True nd (barrierHeapReads s) = Nothing
  emptyReads [] = Refl; emptyReads (MkScopeLayer _ True _ _ _ :: _) = Refl; emptyReads (MkScopeLayer _ False _ _ _ :: rest) = emptyReads rest

public export utf8ScalarBytes : Char -> Nat
utf8ScalarBytes c = let cp = ord c in if cp <= 0x7F then 1 else if cp <= 0x7FF then 2 else if cp <= 0xFFFF then 3 else 4
public export utf8ByteLength : List Char -> Nat
utf8ByteLength = foldl (\acc, c => acc + utf8ScalarBytes c) 0
ordToI32 : Ordering -> ConstVal
ordToI32 LT = canonicalBits W32 Signed (-1); ordToI32 EQ = canonicalBits W32 Signed 0; ordToI32 GT = canonicalBits W32 Signed 1

public export
foldBuiltinExtCallWithTy : BuiltinSym -> Ty -> List ConstVal -> Maybe ConstVal
foldBuiltinExtCallWithTy bs ty args = if ty /= (builtinExtSym bs).ret then Nothing else case (bs, args) of
  (SymNatFromBig, [CBig n]) => Just (CBig (if n < 0 then 0 else n))
  (SymBigAdd, [CBig a, CBig b]) => Just (CBig (a + b))
  (SymBigSub, [CBig a, CBig b]) => Just (CBig (a - b))
  (SymBigMul, [CBig a, CBig b]) => Just (CBig (a * b))
  (SymBigNeg, [CBig a]) => Just (CBig (negate a))
  (SymBigPred, [CBig a]) => Just (CBig (if a > 0 then a - 1 else 0))
  (SymBigCmp, [CBig a, CBig b]) => Just (ordToI32 (compare a b))
  (SymBigFromIntS, [CBits W64 Signed a]) => Just (CBig (toSigned W64 a))
  (SymBigFromIntU, [CBits W64 Unsigned a]) => Just (CBig (maskBits W64 a))
  (SymBigToInt, [CBig a]) => Just (canonicalBits W64 Signed a)
  (SymStrLength, [CStr s]) => Just (canonicalBits W64 Signed (cast (length s)))
  (SymStrBytesLength, [CStr s]) => Just (canonicalBits W64 Signed (cast (utf8ByteLength (unpack s))))
  (SymStrScalarBytes, [CChar c]) => Just (canonicalBits W64 Signed (cast (utf8ScalarBytes c)))
  (SymStrCmp, [CStr a, CStr b]) => Just (ordToI32 (compare a b))
  _ => Nothing

public export
data SimplifyOutcome : Type where
  SimpNone  : SimplifyOutcome
  SimpAlias : UOpId -> SimplifyOutcome
  SimpConst : ConstVal -> SimplifyOutcome
  SimpRewriteNode : (ins : Instruction) -> (xs : List UOpId) ->
                    {auto 0 ok : opRole (instructionOp ins) = RolePure} ->
                    {auto 0 arity : Fits ins xs} -> {auto 0 contextual : intrinsicResult ins = Nothing} -> SimplifyOutcome
  SimpRecipe : PeepExpr -> SimplifyOutcome

public export packedField : Bits64 -> Nat -> Maybe Nat
packedField 0 i = Just i
packedField mask Z = if (mask .&. 1) == 0 then Just Z else Nothing
packedField mask (S i) = let r = packedField (shiftR mask 1) i in if (mask .&. 1) == 0 then map S r else r

public export
data FieldAccess : (0 slot : Maybe Nat) -> (0 inputs : List a) -> Type where
  NoInput : FieldAccess i []
  Unfilled : FieldAccess Nothing (x :: xs)
  FirstInput : (v : a) -> FieldAccess (Just Z) (v :: xs)
  LaterInput : (i : Nat) -> (vs : List a) -> FieldAccess (Just (S i)) (x :: vs)

public export fieldAccess : (i : Maybe Nat) -> (xs : List a) -> FieldAccess i xs
fieldAccess _ [] = NoInput; fieldAccess Nothing (_ :: _) = Unfilled
fieldAccess (Just Z) (x :: _) = FirstInput x; fieldAccess (Just (S i)) (_ :: xs) = LaterInput i xs

ordCmpSign : AluOp -> Maybe Signedness
ordCmpSign AluSLt = Just Signed; ordCmpSign AluSLe = Just Signed; ordCmpSign AluULt = Just Unsigned; ordCmpSign AluULe = Just Unsigned; ordCmpSign _ = Nothing

constBits : Width -> Signedness -> Maybe ConstVal -> Maybe Integer
constBits w s (Just (CBits cw cs raw)) = if cw == w && cs == s then Just (maskBits w raw) else Nothing
constBits _ _ _ = Nothing

integerRoundTrip : CastOp -> Ty -> UOpNode -> Maybe UOpId
integerRoundTrip CastTrunc (TInt wDst _) inner = case (inner.ty, inner.instr, inner.src) of
  (TInt wMid _, InstCast CastSExt, [x]) => if widthBits wDst < widthBits wMid then Just x else Nothing
  (TInt wMid _, InstCast CastZExt, [x]) => if widthBits wDst < widthBits wMid then Just x else Nothing
  _ => Nothing
integerRoundTrip CastBitcast _ inner = case (inner.instr, inner.src) of (InstCast CastBitcast, [x]) => Just x; _ => Nothing
integerRoundTrip CastNumNarrow (TInt _ _) inner = case (inner.ty, inner.instr, inner.src) of (TBig, InstCast CastNumWiden, [x]) => Just x; _ => Nothing
integerRoundTrip _ _ _ = Nothing

public export
roundTripOutcome : CastOp -> (srcTy, midTy, dstTy : Ty) -> UOpId -> SimplifyOutcome
roundTripOutcome cop srcTy midTy dstTy x = case castFinBoundRequired CastBitcast srcTy midTy of
  Just _ => SimpNone
  Nothing => if srcTy == dstTy then SimpAlias x else case (cop, srcTy, dstTy) of
    (CastNumNarrow, TInt w1 Unsigned, TInt w2 _) =>
      if widthBits w1 < widthBits w2 then SimpRewriteNode (InstCast CastZExt) [x]
      else if w1 == w2 then SimpRewriteNode (InstCast CastBitcast) [x] else SimpNone
    _ => SimpNone

public export
matchIntAddZeroOperand : Width -> Signedness -> (UOpId -> Maybe Ty) -> UOpId -> UOpId -> Maybe ConstVal -> Maybe ConstVal -> SimplifyOutcome
matchIntAddZeroOperand w s tyOf x y cx cy =
  if constBits w s cy == Just 0 && tyOf x == Just (TInt w s) then SimpAlias x
  else if constBits w s cx == Just 0 && tyOf y == Just (TInt w s) then SimpAlias y else SimpNone

public export
0 intAddZeroAluSteps : (w : Width) -> (s : Signedness) -> (raw : Integer) -> (0 z : maskBits w raw = 0) -> (x : BitsWord w) ->
  ( alu2 (ABTInt AluAdd) (VBits w s x) (VBits w s (bitsWord w raw)) = Exact (word w s (maskBits w (maskBits w (rawBits x) + 0)))
  , alu2 (ABTInt AluAdd) (VBits w s (bitsWord w raw)) (VBits w s x) = Exact (word w s (maskBits w (0 + maskBits w (rawBits x)))) )
intAddZeroAluSteps w s raw z x =
  let 0 zero : (maskBits w (rawBits (bitsWord w raw)) = 0)
      zero = trans (cong (maskBits w) (trans (rawBitsWord w raw) z)) (maskZero w)
      atWidth = Exact . word w s . maskBits w
  in (cong (\n => atWidth (maskBits w (rawBits x) + n)) zero, cong (\n => atWidth (n + maskBits w (rawBits x))) zero)

public export
0 intAddZeroAluSound : (w : Width) -> (s : Signedness) -> (raw : Integer) -> (0 z : maskBits w raw = 0) -> (x : BitsWord w) ->
  (0 addR : maskBits w (maskBits w (rawBits x) + 0) = rawBits x) -> (0 addL : maskBits w (0 + maskBits w (rawBits x)) = rawBits x) ->
  (0 normX : maskBits w (rawBits x) = rawBits x) ->
  ( alu2 (ABTInt AluAdd) (VBits w s x) (VBits w s (bitsWord w raw)) = Exact (VBits w s x)
  , alu2 (ABTInt AluAdd) (VBits w s (bitsWord w raw)) (VBits w s x) = Exact (VBits w s x) )
intAddZeroAluSound w s raw z x addR addL normX =
  let (eqR, eqL) = intAddZeroAluSteps w s raw z x
  in ( trans eqR (cong (Exact . VBits w s) (trans (cong (bitsWord w) addR) (bitsWordRawEq w x normX)))
     , trans eqL (cong (Exact . VBits w s) (trans (cong (bitsWord w) addL) (bitsWordRawEq w x normX))) )

export
discoverAddZeroRequests : {0 ph : Phase} -> {0 ds : Declarations} -> (cb : CheckedBody ph ds) -> List AddZeroRequest
discoverAddZeroRequests cb = go (bodyNodes cb) [] where
  isZero : RegionId -> Width -> Signedness -> UOpId -> Bool
  isZero addHome w s u = case bodyNode cb u of
    Just zNd => case (zNd.ty, zNd.instr) of
      (TInt zw zs, InstConst (CBits cw cs raw)) => zw == w && zs == s && cw == w && cs == s && maskBits w raw == 0 && isJust (bodyScopeVisible cb addHome zNd.home)
      _ => False
    Nothing => False
  isKeep : RegionId -> UOpId -> Width -> Signedness -> UOpId -> Bool
  isKeep addHome addId w s u = u /= addId && case bodyDef cb u of Just d => defTy d == TInt w s && isJust (bodyScopeVisible cb addHome (defHome d)); Nothing => False
  go : List UOpNode -> List AddZeroRequest -> List AddZeroRequest
  go [] acc = reverse acc
  go (nd :: ns) acc = if bodyHasPosition cb nd.nodeId then go ns acc else case (nd.instr, nd.ty, nd.src) of
    (InstAlu AluAdd, TInt w s, [x, y]) =>
      if isZero nd.home w s y && isKeep nd.home nd.nodeId w s x then go ns (MkAddZeroRequest nd.nodeId x :: acc)
      else if isZero nd.home w s x && isKeep nd.home nd.nodeId w s y then go ns (MkAddZeroRequest nd.nodeId y :: acc)
      else go ns acc
    _ => go ns acc

public export
trySimplifyPureWith : (UOpId -> Maybe Ty) -> (UOpId -> Maybe UOpNode) -> (UOpId -> UOpId) -> UOpNode -> SimplifyOutcome
trySimplifyPureWith getTy getNd resolve nd = case (nd.instr, nd.src) of
  (InstAlu aop, [s0]) => case getNd (resolve s0) of
    Nothing => SimpNone
    Just inner => case inner.instr of InstConst c0 => maybe SimpNone SimpConst (foldAlu aop nd.ty [c0]); _ => tryUnaryAlu aop inner
  (InstAlu aop, [x, y]) =>
    let cx = getC x; cy = getC y
    in case (cx, cy) of
      (Just vx, Just vy) => case maybe SimpNone SimpConst (foldAlu aop nd.ty [vx, vy]) of SimpNone => tryBinAlu aop x y cx cy; hit => hit
      _ => tryBinAlu aop x y cx cy
  (InstAlu aop, [a, b, c]) => case (getC a, getC b, getC c) of
    (Just va, Just vb, Just vc) => maybe SimpNone SimpConst (foldAlu aop nd.ty [va, vb, vc]); _ => SimpNone
  (InstCast cop, [s0]) =>
    if getTy s0 == Just nd.ty && elem cop [CastBitcast, CastSExt, CastZExt, CastTrunc] then SimpAlias s0
    else case getNd (resolve s0) of
      Nothing => SimpNone
      Just inner => case tryRoundTrip cop inner of
        SimpNone => case inner.instr of InstConst cv => maybe SimpNone SimpConst (foldCast cop nd.ty cv); _ => SimpNone
        hit => hit
  (InstWhere, [c, t, f]) => case getNd (resolve c) of
    Just cn => case cn.instr of InstConst (CBool True) => SimpAlias t; InstConst (CBool False) => SimpAlias f; _ => simplifyWhere (Just cn) c t f
    Nothing => simplifyWhere Nothing c t f
  _ => SimpNone
  where
    getC : UOpId -> Maybe ConstVal
    getC u = case getNd (resolve u) of
      Just cn => case cn.instr of { InstConst cv => Just cv; _ => Nothing }
      Nothing => Nothing
    isScrut : UOpId -> Bool; isScrut u = maybe False isScrutTyBool (getTy u)
    hasIntSign : Signedness -> UOpId -> Bool; hasIntSign s u = case getTy u of Just (TInt _ su) => su == s; _ => False
    tryRoundTrip : CastOp -> UOpNode -> SimplifyOutcome
    tryRoundTrip cop inner = maybe SimpNone (\xRaw => let x = resolve xRaw in maybe SimpNone (\ty => roundTripOutcome cop ty inner.ty nd.ty x) (getTy x)) (integerRoundTrip cop nd.ty inner)
    simplifyWhere : Maybe UOpNode -> UOpId -> UOpId -> UOpId -> SimplifyOutcome
    simplifyWhere mc c t f =
      if t == f && getTy t == Just nd.ty then SimpAlias t
      else case (nd.ty, getC t, getC f) of
        (TInt w s, Just (CBits _ _ a), Just (CBits _ _ b)) => if maskBits w a == maskBits w b && getTy t == Just nd.ty then SimpAlias t else SimpNone
        (TBool, Just (CBool True), Just (CBool False)) => if getTy c == Just TBool then SimpAlias c else SimpNone
        (TBool, Just (CBool False), Just (CBool True)) => if getTy c == Just TBool then SimpRewriteNode (InstAlu AluNot) [c] else SimpNone
        _ => case mc of
          Nothing => SimpNone
          Just cn => case (nd.ty, cn.instr, cn.src) of
            (TInt _ s, InstAlu cmp, [xR, yR]) =>
              let x = resolve xR; y = resolve yR
              in if ordCmpSign cmp == Just s then if x == t && y == f then SimpRewriteNode (InstAlu AluMin) [x, y] else if x == f && y == t then SimpRewriteNode (InstAlu AluMax) [x, y] else SimpNone else SimpNone
            (_, InstAlu AluNot, [inner]) => SimpRewriteNode InstWhere [resolve inner, f, t]
            _ => SimpNone
    tryIntBin : Width -> Signedness -> AluOp -> UOpId -> UOpId -> Maybe ConstVal -> Maybe ConstVal -> SimplifyOutcome
    tryIntBin w s aop x y cx cy =
      let bx = constBits w s cx; by = constBits w s cy; zero = SimpConst (CBits w s 0); ones = Just (widthMod w - 1)
          aliasX = if getTy x == Just (TInt w s) then SimpAlias x else SimpNone
          aliasY = if getTy y == Just (TInt w s) then SimpAlias y else SimpNone
      in case aop of
        AluAdd => matchIntAddZeroOperand w s getTy x y cx cy
        AluSub => if by == Just 0 then aliasX else if x == y then zero else SimpNone
        AluMul => if by == Just 1 then aliasX else if bx == Just 1 then aliasY else if by == Just 0 || bx == Just 0 then zero else SimpNone
        AluEuclidDiv => if s == Signed && by == Just 1 then aliasX else SimpNone
        AluUDiv => if s == Unsigned && by == Just 1 then aliasX else SimpNone
        AluEuclidMod => if s == Signed && by == Just 1 then zero else SimpNone
        AluURem => if s == Unsigned && by == Just 1 then zero else SimpNone
        AluAnd => if x == y || by == ones then aliasX else if bx == ones then aliasY else if by == Just 0 || bx == Just 0 then zero else SimpNone
        AluOr => if x == y || by == Just 0 || bx == ones then aliasX else if bx == Just 0 || by == ones then aliasY else SimpNone
        AluXor => if x == y then zero else if by == Just 0 then aliasX else if bx == Just 0 then aliasY else SimpNone
        AluShlS => if s == Signed && by == Just 0 then aliasX else SimpNone
        AluShlU => if s == Unsigned && by == Just 0 then aliasX else SimpNone
        AluShrS => if s == Signed && by == Just 0 then aliasX else SimpNone
        AluShrU => if s == Unsigned && by == Just 0 then aliasX else SimpNone
        AluMin => if x == y then aliasX else SimpNone
        AluMax => if x == y then aliasX else SimpNone
        _ => SimpNone
    tryUnaryAlu : AluOp -> UOpNode -> SimplifyOutcome
    tryUnaryAlu aop inner = case (aop, nd.ty, inner.instr, inner.src) of
      (AluNot, TBool, InstAlu AluNot, [x]) => let rx = resolve x in if getTy rx == Just TBool then SimpAlias rx else SimpNone
      (AluNeg, TInt _ _, InstAlu AluNeg, [x]) => if inner.ty == nd.ty then SimpAlias (resolve x) else SimpNone
      (AluBitNot, TInt _ _, InstAlu AluBitNot, [x]) => if inner.ty == nd.ty then SimpAlias (resolve x) else SimpNone
      (AluNot, TBool, InstAlu cmp, [a, b]) =>
        let ra = resolve a; rb = resolve b
        in if getTy ra /= getTy rb then SimpNone else case cmp of
             AluEq  => if isScrut ra             then SimpRewriteNode (InstAlu AluNe)  [ra, rb] else SimpNone
             AluNe  => if isScrut ra             then SimpRewriteNode (InstAlu AluEq)  [ra, rb] else SimpNone
             AluSLt => if hasIntSign Signed ra   then SimpRewriteNode (InstAlu AluSLe) [rb, ra] else SimpNone
             AluSLe => if hasIntSign Signed ra   then SimpRewriteNode (InstAlu AluSLt) [rb, ra] else SimpNone
             AluULt => if hasIntSign Unsigned ra then SimpRewriteNode (InstAlu AluULe) [rb, ra] else SimpNone
             AluULe => if hasIntSign Unsigned ra then SimpRewriteNode (InstAlu AluULt) [rb, ra] else SimpNone
             _ => SimpNone
      _ => SimpNone
    tryBinAlu : AluOp -> UOpId -> UOpId -> Maybe ConstVal -> Maybe ConstVal -> SimplifyOutcome
    tryBinAlu aop x y cx cy = case nd.ty of
      TInt w s => tryIntBin w s aop x y cx cy
      TBool => if x /= y then SimpNone else case aop of
        AluEq => if isScrut x then SimpConst (CBool True) else SimpNone
        AluNe => if isScrut x then SimpConst (CBool False) else SimpNone
        AluSLe => if hasIntSign Signed x then SimpConst (CBool True) else SimpNone
        AluSLt => if hasIntSign Signed x then SimpConst (CBool False) else SimpNone
        AluULe => if hasIntSign Unsigned x then SimpConst (CBool True) else SimpNone
        AluULt => if hasIntSign Unsigned x then SimpConst (CBool False) else SimpNone
        _ => SimpNone
      _ => SimpNone
