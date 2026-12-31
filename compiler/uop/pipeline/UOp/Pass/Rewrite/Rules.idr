-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Unified rewrite rules for the single canonical `graphRewrite` engine:
|||   1. `VBounds (lo, hi : Integer)` interval lattice & guard satisfaction.
|||   2. Data-driven `BigOp` / `BinSpec` table for `SmallNat` `TBig -> i64`.
|||   3. Fused Granlund-Montgomery constant div/mod/divisibility peepholes,
|||      `PeepExpr`, constant folding, algebraic/bitwise/cmp/cast/where rules.
|||   4. Shared pure-runtime predicates, ext-call folding, field access, and
|||      `readyValuesST`.
module UOp.Pass.Rewrite.Rules

import Data.Bits
import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.Bits
import public UOp.Effects
import UOp.ExtSym
import UOp.Literal
import UOp.Op
import UOp.Pass.STTables
import UOp.Types
import UOp.Value

%hide Linear.ST.(>>)
%hide Prelude.Interfaces.guard
%default total

guard : Bool -> Maybe ()
guard True  = Just ()
guard False = Nothing

-- ---------------------------------------------------------------------------
-- 1. `VBounds` interval lattice (closed `[lo, hi]` over `Integer`)
-- ---------------------------------------------------------------------------

public export
i64Ty : Ty
i64Ty = TInt W64 Signed

public export
i32Ty : Ty
i32Ty = TInt W32 Signed

public export
i64Min : Integer
i64Min = -9223372036854775808

public export
i64Max : Integer
i64Max = 9223372036854775807

public export
record VBounds where
  constructor MkVBounds
  lo : Integer
  hi : Integer

public export
mkBounds : Integer -> Integer -> Maybe VBounds
mkBounds lo hi = if lo <= hi then Just (MkVBounds lo hi) else Nothing

public export
singletonBound : Integer -> VBounds
singletonBound n = MkVBounds n n

public export
joinBounds : VBounds -> VBounds -> VBounds
joinBounds a b = MkVBounds (min a.lo b.lo) (max a.hi b.hi)

public export
meetBounds : VBounds -> VBounds -> Maybe VBounds
meetBounds a b = mkBounds (max a.lo b.lo) (min a.hi b.hi)

public export
fitsI64 : Integer -> Bool
fitsI64 n = n >= i64Min && n <= i64Max

public export
boundsNonZero : VBounds -> Bool
boundsNonZero b = b.lo > 0 || b.hi < 0

public export
widenBounds : Width -> Signedness -> Maybe VBounds
widenBounds w Signed   = let h = widthSignBit w in mkBounds (negate h) (h - 1)
widenBounds w Unsigned = mkBounds 0 (widthMod w - 1)

public export
finBounds : Bits64 -> Maybe VBounds
finBounds b = if isValidFinBound b then mkBounds 0 (cast b - 1) else Nothing

public export
guardSatisfied : GuardKind -> List VBounds -> Bool
guardSatisfied GuardNonZero  [x]           = boundsNonZero x
guardSatisfied GuardInBounds [i, len]      = i.lo >= 0 && i.hi < len.lo
guardSatisfied GuardInRange  [off, cnt, s] = off.lo >= 0 && cnt.lo >= 0 && off.hi + cnt.hi <= s.lo
guardSatisfied GuardFitsByte [x]           = x.lo >= 0 && x.hi <= 255
guardSatisfied GuardTag      [t, exp]      = t.lo == t.hi && t.lo == exp.lo && exp.lo == exp.hi
guardSatisfied _             _             = False

-- ---------------------------------------------------------------------------
-- 2. Data-driven `BigOp` & `BinSpec` table for `SmallNat`
-- ---------------------------------------------------------------------------

public export
data BigOp
  = BOAdd | BOSub | BOMul | BONeg | BOPred | BODiv | BOMod | BOAnd | BOOr | BOXor
  | BOCmp | BOFromIntS | BOFromIntU | BOSmallWord | BOToInt | BONatFromBig

bigOpNames : List (String, BigOp)
bigOpNames =
  [ ("idris_rt_big_add", BOAdd), ("idris_rt_big_sub", BOSub), ("idris_rt_big_mul", BOMul)
  , ("idris_rt_big_neg", BONeg), ("idris_rt_big_pred", BOPred), ("idris_rt_big_div", BODiv)
  , ("idris_rt_big_mod", BOMod), ("idris_rt_big_and", BOAnd), ("idris_rt_big_or", BOOr)
  , ("idris_rt_big_xor", BOXor), ("idris_rt_big_from_int_s", BOFromIntS)
  , ("idris_rt_big_from_int_u", BOFromIntU), ("idris_rt_small_word", BOSmallWord)
  , ("idris_rt_big_to_int", BOToInt), ("idris_rt_nat_from_big", BONatFromBig) ]

public export
matchBigOp : UOpNode -> Maybe BigOp
matchBigOp nd = case nd.instr of
  InstExtCall (BuiltinCall SymBigCmp) => Just BOCmp
  InstExtCall (RustCall sym)          => lookup sym bigOpNames
  _                                   => Nothing

public export
isRawI64Intro : BigOp -> Bool
isRawI64Intro BOFromIntS  = True
isRawI64Intro BOSmallWord = True
isRawI64Intro _           = False

public export
record BinSpec where
  constructor MkBinSpec
  xfer    : VBounds -> VBounds -> Maybe VBounds
  alu     : AluOp
  0 arity : aluArity alu = 2
  guarded : Bool

-- Of two naturals, `and` keeps bits of each; `or` and `xor` can set the bits
-- of both (1 | 2 = 3), and never exceed the sum.
nonNegBit : (top : Integer -> Integer -> Integer) -> VBounds -> VBounds -> Maybe VBounds
nonNegBit top a b = if a.lo >= 0 && b.lo >= 0 then mkBounds 0 (top a.hi b.hi) else Nothing

public export
binSpec : BigOp -> Maybe BinSpec
binSpec BOAdd = Just (MkBinSpec (\a, b => mkBounds (a.lo + b.lo) (a.hi + b.hi)) AluAdd Refl False)
binSpec BOSub = Just (MkBinSpec (\a, b => mkBounds (a.lo - b.hi) (a.hi - b.lo)) AluSub Refl False)
binSpec BOMul = Just (MkBinSpec (\a, b =>
  let p1 = a.lo * b.lo
      p2 = a.lo * b.hi
      p3 = a.hi * b.lo
      p4 = a.hi * b.hi
  in mkBounds (min (min p1 p2) (min p3 p4)) (max (max p1 p2) (max p3 p4))) AluMul Refl False)
binSpec BODiv = Just (MkBinSpec (\a, b => if a.lo >= 0 && b.lo >= 0 then mkBounds 0 a.hi else Nothing) AluEuclidDiv Refl True)
binSpec BOMod = Just (MkBinSpec (\a, b => if a.lo >= 0 && b.lo >= 0 then mkBounds 0 (min a.hi (max 0 (b.hi - 1))) else Nothing) AluEuclidMod Refl True)
binSpec BOAnd = Just (MkBinSpec (nonNegBit min) AluAnd Refl False)
binSpec BOOr  = Just (MkBinSpec (nonNegBit (+)) AluOr  Refl False)
binSpec BOXor = Just (MkBinSpec (nonNegBit (+)) AluXor Refl False)
binSpec _     = Nothing

-- ---------------------------------------------------------------------------
-- 3. Fused Granlund-Montgomery div/mod, `PeepExpr`, and rule matchers
-- ---------------------------------------------------------------------------

pow2I : Nat -> Integer
pow2I Z     = 1
pow2I (S k) = 2 * pow2I k

ceilLog2Go : Nat -> Integer -> Integer -> Nat -> Nat
ceilLog2Go k _ _ Z     = k
ceilLog2Go k p d (S f) = if p >= d then k else ceilLog2Go (S k) (p * 2) d f

ceilLog2 : Width -> Integer -> Nat
ceilLog2 w d = ceilLog2Go 0 1 d (S (widthBits w))

ctzGo : Nat -> Integer -> Nat
ctzGo Z     _ = 0
ctzGo (S f) d = if d > 0 && d `mod` 2 == 0 then S (ctzGo f (d `div` 2)) else 0

ctz : Width -> Integer -> Nat
ctz w d = ctzGo (widthBits w) d

modInvPow2 : Width -> Integer -> Integer
modInvPow2 w d = go 6 1
  where
    go : Nat -> Integer -> Integer
    go Z     x = maskBits w x
    go (S k) x = go k (maskBits w (x * (2 - d * x)))

public export
data PeepExpr : Type where
  PVar   : UOpId -> PeepExpr
  PConst : ConstVal -> PeepExpr
  PUnary : (op : AluOp) -> Ty -> PeepExpr -> {auto 0 one : aluArity op = 1} -> PeepExpr
  PBin   : (op : AluOp) -> {auto 0 two : aluArity op = 2} -> Ty -> PeepExpr -> PeepExpr -> PeepExpr
  PCast  : (op : CastOp) -> (t : Ty) -> PeepExpr -> {auto 0 scalar : scalarCast op t = True} -> PeepExpr

public export
peepVars : PeepExpr -> List UOpId
peepVars (PVar u)       = [u]
peepVars (PConst _)     = []
peepVars (PUnary _ _ x) = peepVars x
peepVars (PBin _ _ x y) = peepVars x ++ peepVars y
peepVars (PCast _ _ x)  = peepVars x

pBits : Width -> Signedness -> Integer -> PeepExpr
pBits w s r = PConst (CBits w s (interpBits w s r))

widenW : Width -> Maybe Width
widenW W8  = Just W16
widenW W16 = Just W32
widenW W32 = Just W64
widenW W64 = Nothing

peepMulHiU : Width -> PeepExpr -> Integer -> Maybe PeepExpr
peepMulHiU w x m =
  map (\w2 =>
    PCast CastTrunc (TInt w Unsigned)
      (PBin AluShrU (TInt w2 Unsigned)
        (PBin AluMul (TInt w2 Unsigned) (PCast CastZExt (TInt w2 Unsigned) x) (pBits w2 Unsigned m))
        (pBits w2 Unsigned (cast (widthBits w))))) (widenW w)

mulHiShift : Width -> PeepExpr -> Integer -> Nat -> Maybe PeepExpr
mulHiShift w x m s =
  map (\h => PBin AluShrU (TInt w Unsigned) h (pBits w Unsigned (cast s))) (peepMulHiU w x m)

-- Fused Granlund-Montgomery PLDI 1994 / Warren §10-6 unsigned & Euclidean division.
peepUDivConst : Width -> PeepExpr -> Integer -> Maybe PeepExpr
peepUDivConst w x dRaw =
  let bw = widthBits w
      wMod = widthMod w
      d = maskBits w dRaw
      maxN = wMod - 1
  in if d == 0 then Nothing
     else if d == 1 then Just x
     else let tz = ctz w d
          in if pow2I tz == d then Just (PBin AluShrU (TInt w Unsigned) x (pBits w Unsigned (cast tz)))
             else let l = ceilLog2 w d
                      s = minus l 1
                      p = pow2I (bw + s)
                      m = (p `div` d) + 1
                      e = d - (p `mod` d)
                      nc = if maxN < d - 1 then 0 else maxN - ((maxN + 1) `mod` d)
                  in if m < wMod && e * nc < p then mulHiShift w x m s
                     else if tz > 0 then
                       let dO = d `div` pow2I tz
                           s' = minus (ceilLog2 w dO) 1
                       in mulHiShift w (PBin AluShrU (TInt w Unsigned) x (pBits w Unsigned (cast tz)))
                                     ((pow2I (bw + s') `div` dO) + 1) s'
                     else map (\t =>
                            let u = TInt w Unsigned
                            in PBin AluShrU u
                                 (PBin AluAdd u t (PBin AluShrU u (PBin AluSub u x t) (pBits w Unsigned 1)))
                                 (pBits w Unsigned (cast s)))
                              (peepMulHiU w x (((wMod * (pow2I l - d)) `div` d) + 1))

peepDivisibleConst : Width -> Bool -> PeepExpr -> Integer -> Maybe PeepExpr
peepDivisibleConst w eqZ x dRaw =
  let d = maskBits w dRaw
  in if d == 0 then Nothing
     else if d == 1 then Just (PConst (CBool eqZ))
     else let tz = ctz w d
          in if pow2I tz == d then
               let b = PBin AluAnd (TInt w Unsigned) x (pBits w Unsigned (d - 1))
               in Just (if eqZ then PBin AluEq TBool b (pBits w Unsigned 0)
                               else PBin AluNe TBool b (pBits w Unsigned 0))
             else let p = PBin AluMul (TInt w Unsigned) x (pBits w Unsigned (modInvPow2 w (d `div` pow2I tz)))
                      qMax = (widthMod w - 1) `div` d
                      r = if tz == 0 then p
                          else PBin AluOr (TInt w Unsigned)
                                 (PBin AluShrU (TInt w Unsigned) p (pBits w Unsigned (cast tz)))
                                 (PBin AluShlU (TInt w Unsigned) p (pBits w Unsigned (cast (minus (widthBits w) tz))))
                  in Just (if eqZ then PBin AluULe TBool r (pBits w Unsigned qMax)
                                  else PBin AluULt TBool (pBits w Unsigned qMax) r)

peepEuclidDivConst : Width -> PeepExpr -> Integer -> Maybe PeepExpr
peepEuclidDivConst w a dRaw =
  let d = toSigned w dRaw
  in if d == 0 then Nothing
     else if d == 1 then Just a
     else if d == (-1) then Just (PUnary AluNeg (TInt w Signed) a)
     else if d == negate (widthSignBit w) then
       Just (PCast CastBitcast (TInt w Signed)
              (PBin AluShrU (TInt w Unsigned) (PCast CastBitcast (TInt w Unsigned) a)
                (pBits w Unsigned (cast (minus (widthBits w) 1)))))
     else let absD = abs d
              tz = ctz w absD
          in if pow2I tz == absD then
               let q = PBin AluShrS (TInt w Signed) a (pBits w Signed (cast tz))
               in Just (if d > 0 then q else PUnary AluNeg (TInt w Signed) q)
             else let sh = minus (ceilLog2 w absD) 1
                      m = (pow2I (widthBits w + sh) `div` absD) + 1
                      s = PBin AluShrS (TInt w Signed) a (pBits w Signed (cast (minus (widthBits w) 1)))
                  in map (\h =>
                       let q = PBin AluXor (TInt w Signed)
                                 (PCast CastBitcast (TInt w Signed)
                                   (PBin AluShrU (TInt w Unsigned) h (pBits w Unsigned (cast sh)))) s
                       in if d < 0 then PUnary AluNeg (TInt w Signed) q else q)
                     (peepMulHiU w (PCast CastBitcast (TInt w Unsigned) (PBin AluXor (TInt w Signed) a s)) m)

public export
data SimplifyOutcome : Type where
  SimpNone        : SimplifyOutcome
  SimpAlias       : UOpId -> SimplifyOutcome
  SimpConst       : ConstVal -> SimplifyOutcome
  SimpRewriteNode : (ins : Instruction) -> (xs : List UOpId) ->
                    {auto 0 ok : opRole (instructionOp ins) = RolePure} ->
                    {auto 0 arity : Fits ins xs} ->
                    {auto 0 contextual : intrinsicResult ins = Nothing} ->
                    SimplifyOutcome
  SimpRecipe      : PeepExpr -> SimplifyOutcome

getIntC : (UOpId -> Maybe UOpNode) -> UOpId -> Maybe (Width, Signedness, Integer)
getIntC g u = do
  (t, [], InstConst (CBits w s raw)) <- map viewNode (g u) | _ => Nothing
  guard (t == TInt w s)
  pure (w, s, interpBits w s raw)

isOpSrc : (UOpId -> Maybe UOpNode) -> UOpId -> AluOp -> List UOpId -> Bool
isOpSrc g u a ss = case g u of
  Just n  => n.instr == InstAlu a && n.src == ss
  Nothing => False

constBits : Width -> Signedness -> Maybe ConstVal -> Maybe Integer
constBits w s (Just (CBits cw cs raw)) =
  if cw == w && cs == s then Just (maskBits w raw) else Nothing
constBits _ _ _ = Nothing

-- Unified comparison metadata: `(ordSign, strict, negatedOp, reflTruth)`.
ordCmpInfo : AluOp -> Maybe (Signedness, Bool)
ordCmpInfo AluSLt = Just (Signed, True)
ordCmpInfo AluSLe = Just (Signed, False)
ordCmpInfo AluULt = Just (Unsigned, True)
ordCmpInfo AluULe = Just (Unsigned, False)
ordCmpInfo _      = Nothing

cmpReflTruth : AluOp -> Maybe (Maybe Signedness, Bool)
cmpReflTruth AluEq  = Just (Nothing, True)
cmpReflTruth AluNe  = Just (Nothing, False)
cmpReflTruth AluSLt = Just (Just Signed, False)
cmpReflTruth AluSLe = Just (Just Signed, True)
cmpReflTruth AluULt = Just (Just Unsigned, False)
cmpReflTruth AluULe = Just (Just Unsigned, True)
cmpReflTruth _      = Nothing

isPow2 : Width -> Integer -> Bool
isPow2 w k = let b = maskBits w k in b > 0 && (b .&. (b - 1)) == 0

public export
tryPeepNodeWith : (UOpId -> UOpId) -> (UOpId -> Maybe UOpNode) -> UOpNode -> UOpNode -> Maybe PeepExpr
tryPeepNodeWith res g ndOrig nd = case (nd.instr, nd.ty, nd.src) of
  (InstAlu op, TInt w s, [x, y]) =>
    intRecipe w s op x y <|> if op == AluOr then maskSel nd.ty x y else divModPeep w s op x y
  (InstAlu cmp, TBool, [a, b]) => do
    guard ((cmp == AluEq || cmp == AluNe) && ndOrig.instr == nd.instr && ndOrig.ty == TBool)
    [oa, ob] <- pure ndOrig.src | _ => Nothing
    e <- divisible (cmp == AluEq) oa ob <|> divisible (cmp == AluEq) ob oa
    let x = res oa
        y = res ob
    guard ((x == a && y == b) || (x == b && y == a)) $> e
  (InstWhere, TBool, [c, t, f]) => do
    (TBool, [], InstConst (CBool False)) <- map viewNode (g f) | _ => Nothing
    rangeCheck c t
  (InstWhere, TInt w s, [c, t, f]) => do
    (TBool, [x, y], InstAlu op) <- map viewNode (g c) | _ => Nothing
    let zero = \u => getIntC g u == Just (w, s, 0)
    if op == AluNe then widenBit w s x y t f
      else case s of
        Signed => do
          guard (op == AluSLt || op == AluSLe)
          v <- (guard (zero y && f == x && isOpSrc g t AluNeg [x]) $> PVar x)
               <|> (guard (zero x && t == y && isOpSrc g f AluNeg [y]) $> PVar y)
          let sg = PBin AluShrS nd.ty v (pBits w s (cast (minus (widthBits w) 1)))
          pure (PBin AluSub nd.ty (PBin AluXor nd.ty v sg) sg)
        Unsigned => do
          guard (op == AluULt || op == AluULe)
          (a, b) <- (guard (zero t && isOpSrc g f AluSub [x, y]) $> (x, y))
                    <|> (guard (zero f && isOpSrc g t AluSub [y, x]) $> (y, x))
          pure (PBin AluSub nd.ty (PBin AluMax nd.ty (PVar a) (PVar b)) (PVar b))
  _ => Nothing
  where
    divModPeep : Width -> Signedness -> AluOp -> UOpId -> UOpId -> Maybe PeepExpr
    divModPeep w s op x y = do
      guard (aluRequiresNonZero op)
      (dw, ds, d) <- getIntC g y
      guard (dw == w && ds == s)
      case (op, s) of
        (AluUDiv, Unsigned)    => peepUDivConst w (PVar x) d
        (AluURem, Unsigned)    => modPeep (maskBits w d) peepUDivConst
        (AluEuclidDiv, Signed) => peepEuclidDivConst w (PVar x) d
        (AluEuclidMod, Signed) => modPeep (abs (toSigned w d)) peepEuclidDivConst
        _                      => Nothing
      where
        modPeep : Integer -> (Width -> PeepExpr -> Integer -> Maybe PeepExpr) -> Maybe PeepExpr
        modPeep k divFn =
          let ty = TInt w s
          in if k == 0 then Nothing
             else if k == 1 then Just (pBits w s 0)
             else if isPow2 w k then Just (PBin AluAnd ty (PVar x) (pBits w s (k - 1)))
             else map (\q => PBin AluSub ty (PVar x) (PBin AluMul ty q (pBits w s k)))
                      (divFn w (PVar x) k)
    intRecipe : Width -> Signedness -> AluOp -> UOpId -> UOpId -> Maybe PeepExpr
    intRecipe w s op x y = case op of
      AluAdd => cancel x y <|> cancel y x <|> combine
      AluMul => (lit y >>= sh x) <|> (lit x >>= sh y)
      AluAnd => absb AluOr x y <|> absb AluOr y x <|> deMorgan AluOr
      AluOr  => absb AluAnd x y <|> absb AluAnd y x <|> deMorgan AluAnd
      _      => Nothing
      where
        ty : Ty
        ty = TInt w s
        lit : UOpId -> Maybe Integer
        lit u = do
          (v, sg, k) <- getIntC g u
          guard (w == v && sg == s)
          pure k
        ops : AluOp -> UOpId -> Maybe (List UOpId)
        ops a u = do
          n <- g u
          guard (n.ty == ty && n.instr == InstAlu a)
          pure n.src
        inv : UOpId -> Maybe UOpId
        inv u = do
          [v] <- ops AluBitNot u | _ => Nothing
          pure v
        deMorgan : (inner : AluOp) -> {auto 0 two : aluArity inner = 2} -> Maybe PeepExpr
        deMorgan inner = do
          a <- inv x
          b <- inv y
          pure (PUnary AluBitNot ty (PBin inner ty (PVar a) (PVar b)))
        absb : AluOp -> UOpId -> UOpId -> Maybe PeepExpr
        absb a u v = do
          xs <- ops a v
          guard (elem u xs)
          pure (PVar u)
        term : UOpId -> UOpId -> Maybe (UOpId, Integer)
        term a b = map (a,) (lit b) <|> map (b,) (lit a)
        cancel : UOpId -> UOpId -> Maybe PeepExpr
        cancel u v = do
          k <- lit v
          [a, b] <- ops AluAdd u | _ => Nothing
          (base, l) <- term a b
          pure (if maskBits w (l + k) == 0 then PVar base
                else PBin AluAdd ty (PVar base) (pBits w s (l + k)))
        sh : UOpId -> Integer -> Maybe PeepExpr
        sh u k = do
          guard (isPow2 w k)
          let amt = pBits w s (cast (ctz w (maskBits w k)))
          case s of
            Signed   => pure (PBin AluShlS ty (PVar u) amt)
            Unsigned => pure (PBin AluShlU ty (PVar u) amt)
        coeff : UOpId -> (UOpId, Integer)
        coeff u = case ops AluMul u of
          Just [a, b] => fromMaybe (u, 1) (term a b)
          _           => (u, 1)
        combine : Maybe PeepExpr
        combine = do
          let (a, p) = coeff x
              (b, q) = coeff y
          guard (a == b && (a /= x || b /= y))
          let k = maskBits w (p + q)
          if k == 0 then pure (pBits w s 0)
            else if k == 1 then pure (PVar a)
            else sh a k <|> do
              hi <- sh a (k - 2)
              pure (PBin AluAdd ty hi (PBin AluAdd ty (PVar a) (PVar a)))
    maskSel : Ty -> UOpId -> UOpId -> Maybe PeepExpr
    maskSel ty l r = case (g l, g r) of
      (Just ln, Just rn) => case (ln.instr, ln.src, rn.instr, rn.src) of
        (InstAlu AluAnd, [x1, x2], InstAlu AluAnd, [y1, y2]) =>
          pair (x1, x2) (y1, y2) <|> pair (y1, y2) (x1, x2)
        _ => Nothing
      _ => Nothing
      where
        tryM : UOpId -> UOpId -> UOpId -> UOpId -> Maybe PeepExpr
        tryM a m b n = if isOpSrc g n AluBitNot [m]
          then Just (PBin AluXor ty (PVar b) (PBin AluAnd ty (PBin AluXor ty (PVar a) (PVar b)) (PVar m)))
          else Nothing
        pair : (UOpId, UOpId) -> (UOpId, UOpId) -> Maybe PeepExpr
        pair (a1, a2) (b1, b2) =
          tryM a1 a2 b1 b2 <|> tryM a1 a2 b2 b1 <|> tryM a2 a1 b1 b2 <|> tryM a2 a1 b2 b1
    divisible : Bool -> UOpId -> UOpId -> Maybe PeepExpr
    divisible eqZ remId zeroId = do
      (w, Unsigned, 0) <- getIntC g zeroId | _ => Nothing
      (ty, [x, dId], InstAlu AluURem) <- map viewNode (g remId) | _ => Nothing
      (dw, Unsigned, d) <- getIntC g dId | _ => Nothing
      guard (ty == TInt w Unsigned && dw == w)
      peepDivisibleConst w eqZ (PVar (res x)) d
    rangeCheck : UOpId -> UOpId -> Maybe PeepExpr
    rangeCheck u v = do
      (w1, s1, (x, lD, lS, lV)) <- cmpB u
      (w2, s2, (y, hD, hS, hV)) <- cmpB v
      guard (w1 == w2 && s1 == s2 && x == y && lD /= hD)
      let (loS, loV, hiS, hiV) = if lD then (lS, lV, hS, hV) else (hS, hV, lS, lV)
          ty   = TInt w1 s1
          maxD = case s1 of Signed => widthSignBit w1 - 1; Unsigned => widthMod w1 - 1
      if loS && loV >= maxD then Just (PConst (CBool False))
        else let lo = if loS then loV + 1 else loV
                 sh = if maskBits w1 lo == 0 then PVar x else PBin AluSub ty (PVar x) (pBits w1 s1 lo)
                 au = case s1 of Signed => PCast CastBitcast (TInt w1 Unsigned) sh; Unsigned => sh
             in if hiS then
                  if lo >= hiV then Just (PConst (CBool False))
                  else Just (PBin AluULt TBool au (pBits w1 Unsigned (bitSub w1 hiV lo)))
                else if lo > hiV then Just (PConst (CBool False))
                else if lo == hiV then Just (PBin AluEq TBool (PVar x) (pBits w1 s1 lo))
                else let sp = bitSub w1 hiV lo
                     in Just (if sp == widthMod w1 - 1 then PConst (CBool True)
                              else PBin AluULe TBool au (pBits w1 Unsigned sp))
      where
        cmpB : UOpId -> Maybe (Width, Signedness, (UOpId, Bool, Bool, Integer))
        cmpB id = do
          (TBool, [a, b], InstAlu aop) <- map viewNode (g id) | _ => Nothing
          (cs, st) <- ordCmpInfo aop
          case (getIntC g a, getIntC g b) of
            (Nothing, Just (w, vs, r)) => guard (vs == cs) $> (w, vs, (a, False, st, r))
            (Just (w, vs, r), Nothing) => guard (vs == cs) $> (w, vs, (b, True,  st, r))
            _ => Nothing
    widenBit : Width -> Signedness -> UOpId -> UOpId -> UOpId -> UOpId -> Maybe PeepExpr
    widenBit w s x y t f = do
      guard (getIntC g t == Just (w, s, 1) && getIntC g f == Just (w, s, 0))
      (v, z) <- map (x,) (getIntC g y) <|> map (y,) (getIntC g x)
      (TInt b Unsigned, [_, k], InstAlu op) <- map viewNode (g v) | _ => Nothing
      guard (z == (b, Unsigned, 0) && widthBits b < widthBits w)
      let one = getIntC g k
      guard ((op == AluAnd && one == Just (b, Unsigned, 1))
             || (op == AluShrU && one == Just (b, Unsigned, cast (minus (widthBits b) 1))))
      pure (PCast CastZExt (TInt w s) (PVar v))

public export
trySimplifyWithBounds : (UOpId -> Maybe VBounds) -> (UOpId -> Maybe Ty) ->
                        (UOpId -> Maybe UOpNode) -> (UOpId -> UOpId) -> UOpNode -> SimplifyOutcome
trySimplifyWithBounds getB getTy getNd resolve nd = case (nd.instr, nd.src) of
  (InstGuard gk _ _, xs@(x :: _)) =>
    case traverse getB xs of
      Just bs => if guardSatisfied gk bs then SimpAlias x else SimpNone
      Nothing => SimpNone
  (InstAlu aop, [s0]) => case getNd (resolve s0) of
    Nothing => SimpNone
    Just inner => case inner.instr of
      InstConst c0 => foldC aop [c0]
      _ => case (aop, nd.ty, inner.instr, inner.src) of
        (AluNot,    TBool,    InstAlu AluNot,    [x]) =>
          let rx = resolve x in if getTy rx == Just TBool then SimpAlias rx else SimpNone
        (AluNeg,    TInt _ _, InstAlu AluNeg,    [x]) => if inner.ty == nd.ty then SimpAlias (resolve x) else SimpNone
        (AluBitNot, TInt _ _, InstAlu AluBitNot, [x]) => if inner.ty == nd.ty then SimpAlias (resolve x) else SimpNone
        (AluNot,    TBool,    InstAlu cmp,       [a, b]) =>
          let ra = resolve a
              rb = resolve b
          in if getTy ra /= getTy rb then SimpNone else case cmp of
               AluEq  => if isScrut ra          then SimpRewriteNode (InstAlu AluNe)  [ra, rb] else SimpNone
               AluNe  => if isScrut ra          then SimpRewriteNode (InstAlu AluEq)  [ra, rb] else SimpNone
               AluSLt => if hasSign Signed ra   then SimpRewriteNode (InstAlu AluSLe) [rb, ra] else SimpNone
               AluSLe => if hasSign Signed ra   then SimpRewriteNode (InstAlu AluSLt) [rb, ra] else SimpNone
               AluULt => if hasSign Unsigned ra then SimpRewriteNode (InstAlu AluULe) [rb, ra] else SimpNone
               AluULe => if hasSign Unsigned ra then SimpRewriteNode (InstAlu AluULt) [rb, ra] else SimpNone
               _      => SimpNone
        _ => SimpNone
  (InstAlu aop, [x, y]) =>
    let cx = getC x
        cy = getC y
    in case (cx, cy) of
      (Just vx, Just vy) => case foldC aop [vx, vy] of
        SimpNone => binId aop x y cx cy
        hit      => hit
      _ => binId aop x y cx cy
  (InstAlu aop, [a, b, c]) =>
    case (getC a, getC b, getC c) of
      (Just va, Just vb, Just vc) => foldC aop [va, vb, vc]
      _                           => SimpNone
  (InstCast cop, [s0]) =>
    if getTy s0 == Just nd.ty && elem cop [CastBitcast, CastSExt, CastZExt, CastTrunc] then SimpAlias s0
    else case getNd (resolve s0) of
      Nothing => SimpNone
      Just inner =>
        let rt = case (cop, nd.ty, inner.ty, inner.instr, inner.src) of
                   (CastTrunc, TInt wD _, TInt wM _, InstCast CastSExt, [x]) =>
                     if widthBits wD < widthBits wM then Just x else Nothing
                   (CastTrunc, TInt wD _, TInt wM _, InstCast CastZExt, [x]) =>
                     if widthBits wD < widthBits wM then Just x else Nothing
                   (CastBitcast, _, _, InstCast CastBitcast, [x]) => Just x
                   (CastNumNarrow, TInt _ _, TBig, InstCast CastNumWiden, [x]) => Just x
                   _ => Nothing
            foldIn = case inner.instr of
              InstConst cv => maybe SimpNone SimpConst (foldCast cop nd.ty cv)
              _            => SimpNone
            applyRT = \xR => let rx = resolve xR in map (\srcTy =>
              case castFinBoundRequired CastBitcast srcTy inner.ty of
                Just _  => SimpNone
                Nothing => if srcTy == nd.ty then SimpAlias rx else case (cop, srcTy, nd.ty) of
                  (CastNumNarrow, TInt w1 Unsigned, TInt w2 _) =>
                    if widthBits w1 < widthBits w2 then SimpRewriteNode (InstCast CastZExt) [rx]
                    else if w1 == w2 then SimpRewriteNode (InstCast CastBitcast) [rx]
                    else SimpNone
                  _ => SimpNone) (getTy rx)
        in case rt >>= applyRT of
             Just SimpNone => foldIn
             Just hit      => hit
             Nothing       => foldIn
  (InstWhere, [c, t, f]) => case getNd (resolve c) of
    Just cn => case cn.instr of
      InstConst (CBool True)  => SimpAlias t
      InstConst (CBool False) => SimpAlias f
      InstAlu AluNot => case cn.src of
        [inner] => SimpRewriteNode InstWhere [resolve inner, f, t]
        _       => SimpNone
      InstAlu cmp => case (nd.ty, cn.src) of
        (TInt _ s, [xR, yR]) =>
          let x = resolve xR
              y = resolve yR
          in if map fst (ordCmpInfo cmp) == Just s then
               if x == t && y == f then SimpRewriteNode (InstAlu AluMin) [x, y]
               else if x == f && y == t then SimpRewriteNode (InstAlu AluMax) [x, y]
               else SimpNone
             else SimpNone
        _ => simpW c t f
      _ => simpW c t f
    Nothing => simpW c t f
  _ => SimpNone
  where
    foldC : AluOp -> List ConstVal -> SimplifyOutcome
    foldC op cvs = maybe SimpNone SimpConst (foldAlu op nd.ty cvs)
    getC : UOpId -> Maybe ConstVal
    getC u = case getNd (resolve u) of
      Just cn => case cn.instr of
        InstConst cv => Just cv
        _            => Nothing
      Nothing => Nothing
    isScrut : UOpId -> Bool
    isScrut u = maybe False isScrutTyBool (getTy u)
    hasSign : Signedness -> UOpId -> Bool
    hasSign s u = case getTy u of
      Just (TInt _ su) => su == s
      _                => False
    binId : AluOp -> UOpId -> UOpId -> Maybe ConstVal -> Maybe ConstVal -> SimplifyOutcome
    binId aop x y cx cy = case nd.ty of
      TInt w s =>
        let bx   = constBits w s cx
            by   = constBits w s cy
            zero = SimpConst (CBits w s 0)
            ones = Just (widthMod w - 1)
            ax = if getTy x == Just (TInt w s) then SimpAlias x else SimpNone
            ay = if getTy y == Just (TInt w s) then SimpAlias y else SimpNone
        in case aop of
          AluAdd       => if by == Just 0 then ax else if bx == Just 0 then ay else SimpNone
          AluSub       => if by == Just 0 then ax else if x == y then zero else SimpNone
          AluMul       => if by == Just 1 then ax else if bx == Just 1 then ay else if by == Just 0 || bx == Just 0 then zero else SimpNone
          AluEuclidDiv => if s == Signed && by == Just 1 then ax else SimpNone
          AluUDiv      => if s == Unsigned && by == Just 1 then ax else SimpNone
          AluEuclidMod => if s == Signed && by == Just 1 then zero else SimpNone
          AluURem      => if s == Unsigned && by == Just 1 then zero else SimpNone
          AluAnd       => if x == y || by == ones then ax else if bx == ones then ay else if by == Just 0 || bx == Just 0 then zero else SimpNone
          AluOr        => if x == y || by == Just 0 || bx == ones then ax else if bx == Just 0 || by == ones then ay else SimpNone
          AluXor       => if x == y then zero else if by == Just 0 then ax else if bx == Just 0 then ay else SimpNone
          AluShlS      => if s == Signed && by == Just 0 then ax else SimpNone
          AluShlU      => if s == Unsigned && by == Just 0 then ax else SimpNone
          AluShrS      => if s == Signed && by == Just 0 then ax else SimpNone
          AluShrU      => if s == Unsigned && by == Just 0 then ax else SimpNone
          AluMin       => if x == y then ax else SimpNone
          AluMax       => if x == y then ax else SimpNone
          _            => SimpNone
      TBool => if x /= y then SimpNone else case cmpReflTruth aop of
        Just (Nothing, b) => if isScrut x then SimpConst (CBool b) else SimpNone
        Just (Just s, b)  => if hasSign s x then SimpConst (CBool b) else SimpNone
        Nothing           => SimpNone
      _ => SimpNone
    simpW : UOpId -> UOpId -> UOpId -> SimplifyOutcome
    simpW c t f =
      if t == f && getTy t == Just nd.ty then SimpAlias t
      else case (nd.ty, getC t, getC f) of
        (TInt w _, Just (CBits _ _ a), Just (CBits _ _ b)) =>
          if maskBits w a == maskBits w b && getTy t == Just nd.ty then SimpAlias t else SimpNone
        (TBool, Just (CBool True), Just (CBool False)) =>
          if getTy c == Just TBool then SimpAlias c else SimpNone
        (TBool, Just (CBool False), Just (CBool True)) =>
          if getTy c == Just TBool then SimpRewriteNode (InstAlu AluNot) [c] else SimpNone
        _ => SimpNone

-- ---------------------------------------------------------------------------
-- 4. Shared pure-runtime predicates, ext-call folding, field access & readyValuesST
-- ---------------------------------------------------------------------------

public export
isHeapReadOp : Op -> Bool
isHeapReadOp OpField      = True
isHeapReadOp OpTag        = True
isHeapReadOp OpArrayIndex = True
isHeapReadOp _            = False

public export
isPureReadRuntime : String -> Bool
isPureReadRuntime nm = elem nm
  [ "idris_rt_to_int", "idris_rt_big_to_int", "idris_rt_big_to_double", "idris_rt_small_word"
  , "idris_rt_str_cmp", "idris_rt_str_head", "idris_rt_str_index"
  , "idris_rt_str_to_int", "idris_rt_str_to_double"
  , "idris_rt_str_is_prefix", "idris_rt_str_is_suffix", "idris_rt_str_char_at" ]

public export
isPureSealedRuntime : String -> Bool
isPureSealedRuntime nm = isPureReadRuntime nm || elem nm
  [ "idris_rt_big_add", "idris_rt_big_sub", "idris_rt_big_mul", "idris_rt_big_neg"
  , "idris_rt_big_and", "idris_rt_big_or", "idris_rt_big_xor"
  , "idris_rt_big_shl", "idris_rt_big_shr", "idris_rt_big_pred"
  , "idris_rt_nat_from_big", "idris_rt_big_from_int_s", "idris_rt_big_from_int_u"
  , "idris_rt_big_from_double", "idris_rt_big_from_str"
  , "idris_rt_str_tail", "idris_rt_str_reverse", "idris_rt_str_substr", "idris_rt_str_drop_bytes" ]

public export
isPureExtNode : UOpNode -> Bool
isPureExtNode nd = case nd.instr of
  InstExtCall (BuiltinCall bs) => extCanHashCons (builtinExtSym bs)
  InstExtCall (RustCall nm)    => nm == "idris_rt_to_int" || nm == "idris_rt_small_word"
  _ => False

public export
mkConstNode : UOpId -> RegionId -> ConstVal -> UOpNode
mkConstNode nid home cv = (mkPureNode nid (constTy cv) home [] (InstConst cv)).node

public export
reparentRegion : Maybe RegionId -> RegionNode -> RegionNode
reparentRegion par r = { parent := par } r

public export
withGraphNodes : List UOpNode -> FnGraph -> FnGraph
withGraphNodes ns g = { nodes := ns } g

public export
withGraphBody : List UOpNode -> List RegionNode -> FnGraph -> FnGraph
withGraphBody ns rs g = { nodes := ns, regions := rs } g

public export
utf8ScalarBytes : Char -> Nat
utf8ScalarBytes c =
  let cp = ord c
  in if cp <= 0x7F then 1 else if cp <= 0x7FF then 2 else if cp <= 0xFFFF then 3 else 4

public export
utf8ByteLength : List Char -> Nat
utf8ByteLength = foldl (\acc, c => acc + utf8ScalarBytes c) 0

ordToI32 : Ordering -> ConstVal
ordToI32 LT = canonicalBits W32 Signed (-1)
ordToI32 EQ = canonicalBits W32 Signed 0
ordToI32 GT = canonicalBits W32 Signed 1

public export
foldBuiltinExtCallWithTy : BuiltinSym -> Ty -> List ConstVal -> Maybe ConstVal
foldBuiltinExtCallWithTy bs ty args =
  if ty /= (builtinExtSym bs).ret then Nothing else case (bs, args) of
    (SymBigCmp,         [CBig a, CBig b]) => Just (ordToI32 (compare a b))
    (SymStrLength,      [CStr s])         => Just (canonicalBits W64 Signed (cast (length s)))
    (SymStrBytesLength, [CStr s])         => Just (canonicalBits W64 Signed (cast (utf8ByteLength (unpack s))))
    (SymStrScalarBytes, [CChar c])        => Just (canonicalBits W64 Signed (cast (utf8ScalarBytes c)))
    _ => Nothing

public export
foldRuntimeExtCallWithTy : String -> Ty -> List ConstVal -> Maybe ConstVal
foldRuntimeExtCallWithTy nm ty args = case (nm, ty, args) of
  ("idris_rt_nat_from_big",   TBig,            [CBig n])               => Just (CBig (if n < 0 then 0 else n))
  ("idris_rt_big_add",        TBig,            [CBig a, CBig b])       => Just (CBig (a + b))
  ("idris_rt_big_sub",        TBig,            [CBig a, CBig b])       => Just (CBig (a - b))
  ("idris_rt_big_mul",        TBig,            [CBig a, CBig b])       => Just (CBig (a * b))
  ("idris_rt_big_neg",        TBig,            [CBig a])               => Just (CBig (negate a))
  ("idris_rt_big_pred",       TBig,            [CBig a])               => Just (CBig (if a > 0 then a - 1 else 0))
  ("idris_rt_big_from_int_s", TBig,            [CBits W64 Signed a])   => Just (CBig (toSigned W64 a))
  ("idris_rt_big_from_int_u", TBig,            [CBits W64 Unsigned a]) => Just (CBig (maskBits W64 a))
  ("idris_rt_small_word",     TBig,            [CBits W64 Signed a])   => Just (CBig (toSigned W64 a))
  ("idris_rt_big_to_int",     TInt W64 Signed, [CBig a])               => Just (canonicalBits W64 Signed a)
  ("idris_rt_str_cmp",        TInt W32 Signed, [CStr a, CStr b])       => Just (ordToI32 (compare a b))
  _ => Nothing

public export
packedField : Bits64 -> Nat -> Maybe Nat
packedField 0    i     = Just i
packedField mask Z     = if (mask .&. 1) == 0 then Just Z else Nothing
packedField mask (S i) =
  let r = packedField (shiftR mask 1) i
  in if (mask .&. 1) == 0 then map S r else r

public export
data FieldAccess : (0 slot : Maybe Nat) -> (0 inputs : List a) -> Type where
  NoInput    : FieldAccess i []
  Unfilled   : FieldAccess Nothing (x :: xs)
  FirstInput : (v : a) -> FieldAccess (Just Z) (v :: xs)
  LaterInput : (i : Nat) -> (vs : List a) -> FieldAccess (Just (S i)) (x :: vs)

public export
fieldAccess : (i : Maybe Nat) -> (xs : List a) -> FieldAccess i xs
fieldAccess _          []        = NoInput
fieldAccess Nothing    (_ :: _)  = Unfilled
fieldAccess (Just Z)   (x :: _)  = FirstInput x
fieldAccess (Just (S i)) (_ :: xs) = LaterInput i xs

export
readyValuesST : STMap UOpId s UOpNode -> STMap UOpId s BlockArg -> Bound Definitions ->
                (UOpId -> ST s (Maybe Bool)) -> List UOpId -> ST s Bool
readyValuesST _ _ _ _ [] = pure True
readyValuesST nodes args cap scheduled roots = do
  ok <- newSTRef True
  res <- visitOnceCheckedST cap roots (\u => do
    True <- readSTRef ok | False => pure []
    case !(scheduled u) of
      Just before => do
        writeSTRef ok before
        pure []
      Nothing => do
        Just nd <- lookupNatMap nodes u
          | Nothing => containsNatMap args u >>= writeSTRef ok >> pure []
        ifST (floatingRecipe nd && scalar nd.ty nd.instr) (pure nd.src) (writeSTRef ok False >> pure []))
  either (const (pure False)) (const (readSTRef ok)) res
  where
    scalar : Ty -> Instruction -> Bool
    scalar _ (InstConst _) = True
    scalar _ InstWhere     = True
    scalar ty (InstAlu op) =
      (case ty of TInt _ _ => True; TBool => True; _ => False)
      && not (aluRequiresNonZero op)
      && not (elem op
        [ AluFAdd, AluFSub, AluFMul, AluFDiv, AluFNeg, AluFma, AluFloor, AluCeil
        , AluFEq, AluFNe, AluFLt, AluFLe, AluRecip, AluFPow, AluSqrt
        , AluSin, AluCos, AluTan, AluASin, AluACos, AluATan
        , AluExp, AluLog, AluExp2, AluLog2, AluRsqrt ])
    scalar _ _ = False
