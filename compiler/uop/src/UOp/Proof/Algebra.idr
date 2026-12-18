-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Machine-checked branchless arithmetic (`Switch -> Where -> Min/Max`,
||| 3-way compare, RFC 3629 UTF-8 byte length) and Miné Difference-Bound Matrix
||| (DBM) zone soundness theorems licensing `GuardInBounds` / `GuardNonZero`
||| elimination in `UOp.Pass.Zone`.
module UOp.Proof.Algebra

import Data.Nat

%default total

-- 1. Canonical Mathematical Integers (`-0` is unrepresentable)

||| Exact canonical integers: `Pos n = +n`, `NegS k = -(k + 1)`.
public export
data ZInt = Pos Nat | NegS Nat

public export
Eq ZInt where
  Pos a  == Pos b  = a == b
  NegS a == NegS b = a == b
  _      == _      = False

public export
zSucc : ZInt -> ZInt
zSucc (Pos n)      = Pos (S n)
zSucc (NegS Z)     = Pos Z
zSucc (NegS (S k)) = NegS k

public export
zPred : ZInt -> ZInt
zPred (Pos Z)     = NegS Z
zPred (Pos (S k)) = Pos k
zPred (NegS k)    = NegS (S k)

public export
zNeg : ZInt -> ZInt
zNeg (Pos Z)     = Pos Z
zNeg (Pos (S k)) = NegS k
zNeg (NegS k)    = Pos (S k)

public export
zAdd : ZInt -> ZInt -> ZInt
zAdd (Pos Z)      y = y
zAdd (Pos (S k))  y = zSucc (zAdd (Pos k) y)
zAdd (NegS Z)     y = zPred y
zAdd (NegS (S k)) y = zPred (zAdd (NegS k) y)

public export
zSub : ZInt -> ZInt -> ZInt
zSub x y = zAdd x (zNeg y)

-- Minimal Abelian group laws on `ZInt`

0 zSuccPred : (x : ZInt) -> zSucc (zPred x) = x
zSuccPred (Pos Z)     = Refl
zSuccPred (Pos (S _)) = Refl
zSuccPred (NegS _)    = Refl

0 zPredSucc : (x : ZInt) -> zPred (zSucc x) = x
zPredSucc (Pos _)      = Refl
zPredSucc (NegS Z)     = Refl
zPredSucc (NegS (S _)) = Refl

0 zAddSuccL : (x, y : ZInt) -> zAdd (zSucc x) y = zSucc (zAdd x y)
zAddSuccL (Pos _)      _ = Refl
zAddSuccL (NegS Z)     y = sym (zSuccPred y)
zAddSuccL (NegS (S k)) y = sym (zSuccPred (zAdd (NegS k) y))

0 zAddPredL : (x, y : ZInt) -> zAdd (zPred x) y = zPred (zAdd x y)
zAddPredL (Pos Z)     _ = Refl
zAddPredL (Pos (S k)) y = sym (zPredSucc (zAdd (Pos k) y))
zAddPredL (NegS _)    _ = Refl

0 zAddSuccR : (x, y : ZInt) -> zAdd x (zSucc y) = zSucc (zAdd x y)
zAddSuccR (Pos Z)      _ = Refl
zAddSuccR (Pos (S k))  y = cong zSucc (zAddSuccR (Pos k) y)
zAddSuccR (NegS Z)     y = trans (zPredSucc y) (sym (zSuccPred y))
zAddSuccR (NegS (S k)) y =
  rewrite zAddSuccR (NegS k) y in
  trans (zPredSucc (zAdd (NegS k) y)) (sym (zSuccPred (zAdd (NegS k) y)))

0 zAddPredR : (x, y : ZInt) -> zAdd x (zPred y) = zPred (zAdd x y)
zAddPredR (Pos Z)      _ = Refl
zAddPredR (Pos (S k))  y =
  rewrite zAddPredR (Pos k) y in
  trans (zSuccPred (zAdd (Pos k) y)) (sym (zPredSucc (zAdd (Pos k) y)))
zAddPredR (NegS Z)     _ = Refl
zAddPredR (NegS (S k)) y = cong zPred (zAddPredR (NegS k) y)

0 zAddZeroR : (x : ZInt) -> zAdd x (Pos Z) = x
zAddZeroR (Pos Z)      = Refl
zAddZeroR (Pos (S k))  = rewrite zAddZeroR (Pos k) in Refl
zAddZeroR (NegS Z)     = Refl
zAddZeroR (NegS (S k)) = rewrite zAddZeroR (NegS k) in Refl

0 zAddAssoc : (x, y, z : ZInt) -> zAdd (zAdd x y) z = zAdd x (zAdd y z)
zAddAssoc (Pos Z)      _ _ = Refl
zAddAssoc (Pos (S k))  y z = rewrite zAddSuccL (zAdd (Pos k) y) z in cong zSucc (zAddAssoc (Pos k) y z)
zAddAssoc (NegS Z)     y z = zAddPredL y z
zAddAssoc (NegS (S k)) y z = rewrite zAddPredL (zAdd (NegS k) y) z in cong zPred (zAddAssoc (NegS k) y z)

0 zAddComm : (x, y : ZInt) -> zAdd x y = zAdd y x
zAddComm (Pos Z)      y = sym (zAddZeroR y)
zAddComm (Pos (S k))  y = rewrite zAddComm (Pos k) y in sym (zAddSuccR y (Pos k))
zAddComm (NegS Z)     y = trans (cong zPred (sym (zAddZeroR y))) (sym (zAddPredR y (Pos Z)))
zAddComm (NegS (S k)) y = rewrite zAddComm (NegS k) y in sym (zAddPredR y (NegS k))

0 zSuccNegS : (k : Nat) -> zSucc (NegS k) = zNeg (Pos k)
zSuccNegS Z     = Refl
zSuccNegS (S _) = Refl

0 zAddNegL : (x : ZInt) -> zAdd (zNeg x) x = Pos Z
zAddNegL (Pos Z)     = Refl
zAddNegL (Pos (S k)) =
  rewrite zAddSuccR (NegS k) (Pos k) in
  rewrite sym (zAddSuccL (NegS k) (Pos k)) in
  rewrite zSuccNegS k in
  zAddNegL (Pos k)
zAddNegL (NegS Z)     = Refl
zAddNegL (NegS (S k)) =
  rewrite zAddPredR (Pos (S k)) (NegS k) in
  rewrite sym (zAddPredL (Pos (S k)) (NegS k)) in
  zAddNegL (NegS k)

0 zAddPos : (a, b : Nat) -> zAdd (Pos a) (Pos b) = Pos (a + b)
zAddPos Z     _ = Refl
zAddPos (S a) b = rewrite zAddPos a b in Refl

-- 2. Branchless 3-Way Compare & `Where -> Min/Max` If-Conversion Soundness

public export
cmpNat : Nat -> Nat -> Ordering
cmpNat Z     Z     = EQ
cmpNat Z     (S _) = LT
cmpNat (S _) Z     = GT
cmpNat (S a) (S b) = cmpNat a b

public export
zCompare : ZInt -> ZInt -> Ordering
zCompare (Pos a)  (Pos b)  = cmpNat a b
zCompare (NegS _) (Pos _)  = LT
zCompare (Pos _)  (NegS _) = GT
zCompare (NegS a) (NegS b) = cmpNat b a

public export
flipOrd : Ordering -> Ordering
flipOrd LT = GT
flipOrd EQ = EQ
flipOrd GT = LT

0 cmpNatEq : (a, b : Nat) -> cmpNat a b = EQ -> a = b
cmpNatEq Z     Z     _    = Refl
cmpNatEq Z     (S _) Refl impossible
cmpNatEq (S _) Z     Refl impossible
cmpNatEq (S a) (S b) prf  = cong S (cmpNatEq a b prf)

0 cmpNatAntisym : (a, b : Nat) -> cmpNat b a = flipOrd (cmpNat a b)
cmpNatAntisym Z     Z     = Refl
cmpNatAntisym Z     (S _) = Refl
cmpNatAntisym (S _) Z     = Refl
cmpNatAntisym (S a) (S b) = cmpNatAntisym a b

0 zCompareEq : (a, b : ZInt) -> zCompare a b = EQ -> a = b
zCompareEq (Pos a)  (Pos b)  eq   = cong Pos (cmpNatEq a b eq)
zCompareEq (NegS a) (NegS b) eq   = cong NegS (sym (cmpNatEq b a eq))
zCompareEq (NegS _) (Pos _)  Refl impossible
zCompareEq (Pos _)  (NegS _) Refl impossible

0 zCompareAntisym : (a, b : ZInt) -> zCompare b a = flipOrd (zCompare a b)
zCompareAntisym (Pos a)  (Pos b)  = cmpNatAntisym a b
zCompareAntisym (NegS _) (Pos _)  = Refl
zCompareAntisym (Pos _)  (NegS _) = Refl
zCompareAntisym (NegS a) (NegS b) = cmpNatAntisym b a

public export
zLtBool : ZInt -> ZInt -> Bool
zLtBool a b = case zCompare a b of LT => True; _ => False

public export
zLeBool : ZInt -> ZInt -> Bool
zLeBool a b = case zCompare a b of GT => False; _ => True

public export
zGtBool : ZInt -> ZInt -> Bool
zGtBool a b = case zCompare a b of GT => True; _ => False

public export
cmp3 : ZInt -> ZInt -> ZInt
cmp3 a b = case zCompare a b of
  LT => NegS 0
  EQ => Pos 0
  GT => Pos 1

public export
whereOp : Bool -> a -> a -> a
whereOp True  t _ = t
whereOp False _ f = f

public export
zMin : ZInt -> ZInt -> ZInt
zMin a b = case zCompare a b of
  GT => b
  _  => a

public export
zMax : ZInt -> ZInt -> ZInt
zMax a b = case zCompare a b of
  LT => b
  _  => a

||| Branchless 3-way compare soundness: `(if a > b then 1 else 0) - (if a < b then 1 else 0)`
||| and the `AluSLt`-only form `(if b < a then 1 else 0) - (if a < b then 1 else 0)`
||| both equal standard 3-way compare `(-1 / 0 / 1)` for all integers `a, b`.
public export
0 branchlessCmpSound :
  (a, b : ZInt) ->
  (zSub (if zGtBool a b then Pos 1 else Pos 0) (if zLtBool a b then Pos 1 else Pos 0) = cmp3 a b,
   zSub (if zLtBool b a then Pos 1 else Pos 0) (if zLtBool a b then Pos 1 else Pos 0) = cmp3 a b)
branchlessCmpSound a b =
  let anti = zCompareAntisym a b
  in go a b anti
  where
    go : (x, y : ZInt) -> zCompare y x = flipOrd (zCompare x y) ->
         (zSub (if zGtBool x y then Pos 1 else Pos 0) (if zLtBool x y then Pos 1 else Pos 0) = cmp3 x y,
          zSub (if zLtBool y x then Pos 1 else Pos 0) (if zLtBool x y then Pos 1 else Pos 0) = cmp3 x y)
    go x y anti with (zCompare x y)
      _ | LT = (Refl, rewrite anti in Refl)
      _ | EQ = (Refl, rewrite anti in Refl)
      _ | GT = (Refl, rewrite anti in Refl)

||| If-conversion `Where -> Min/Max` soundness for both `<` and `<=` predicates.
public export
0 whereToMinMaxSound :
  (a, b : ZInt) ->
  (whereOp (zLtBool a b) a b = zMin a b,
   whereOp (zLtBool a b) b a = zMax a b,
   whereOp (zLeBool a b) a b = zMin a b,
   whereOp (zLeBool a b) b a = zMax a b)
whereToMinMaxSound a b with (zCompare a b) proof eq
  _ | LT = (Refl, Refl, Refl, Refl)
  _ | EQ = (sym (zCompareEq a b eq), Refl, Refl, sym (zCompareEq a b eq))
  _ | GT = (Refl, Refl, Refl, Refl)

-- 3. Branchless RFC 3629 UTF-8 Byte-Length Soundness

public export
b2n : Bool -> Nat
b2n False = 0
b2n True  = 1

public export
natLe : Nat -> Nat -> Bool
natLe Z     _     = True
natLe (S _) Z     = False
natLe (S a) (S b) = natLe a b

public export
natLt : Nat -> Nat -> Bool
natLt a b = natLe (S a) b

public export
natGe : Nat -> Nat -> Bool
natGe a b = natLe b a

0 natLeTrans : (a, b, c : Nat) -> natLe a b = True -> natLe b c = True -> natLe a c = True
natLeTrans Z     _     _     _  _  = Refl
natLeTrans (S _) Z     _     ab _  = absurd ab
natLeTrans (S _) (S _) Z     _  bc = absurd bc
natLeTrans (S a) (S b) (S c) ab bc = natLeTrans a b c ab bc

0 natLtNotGe : (a, b : Nat) -> natLt a b = not (natLe b a)
natLtNotGe Z     Z     = Refl
natLtNotGe Z     (S _) = Refl
natLtNotGe (S _) Z     = Refl
natLtNotGe (S a) (S b) = natLtNotGe a b

branchTree3 : (t1, t2, t3, c : Nat) -> Nat
branchTree3 t1 t2 t3 c =
  if natLt c t1 then 1
  else if natLt c t2 then 2
  else if natLt c t3 then 3
  else 4

branchless3 : (t1, t2, t3, c : Nat) -> Nat
branchless3 t1 t2 t3 c =
  1 + b2n (natGe c t1) + b2n (natGe c t2) + b2n (natGe c t3)

0 natLeFalseUp : (a, b, c : Nat) -> natLe a b = True -> natLe a c = False -> natLe b c = False
natLeFalseUp a b c hab hac with (natLe b c) proof hbc
  _ | False = Refl
  _ | True  = absurd (trans (sym hac) (natLeTrans a b c hab hbc))

0 branchless3Sound : (t1, t2, t3, c : Nat) ->
                     natLe t1 t2 = True -> natLe t2 t3 = True ->
                     branchless3 t1 t2 t3 c = branchTree3 t1 t2 t3 c
branchless3Sound t1 t2 t3 c h12 h23 =
  rewrite natLtNotGe c t1 in
  case decBool (natLe t1 c) of
    Left p1 =>
      let p2 : (natLe t2 c = False) = natLeFalseUp t1 t2 c h12 p1
          p3 : (natLe t3 c = False) = natLeFalseUp t2 t3 c h23 p2
      in rewrite p1 in rewrite p2 in rewrite p3 in Refl
    Right p1 =>
      rewrite p1 in
      rewrite natLtNotGe c t2 in
      case decBool (natLe t2 c) of
        Left p2 =>
          let p3 : (natLe t3 c = False) = natLeFalseUp t2 t3 c h23 p2
          in rewrite p2 in rewrite p3 in Refl
        Right p2 =>
          rewrite p2 in
          rewrite natLtNotGe c t3 in
          case decBool (natLe t3 c) of
            Left  p3 => rewrite p3 in Refl
            Right p3 => rewrite p3 in Refl
  where
    decBool : (b : Bool) -> Either (b = False) (b = True)
    decBool False = Left Refl
    decBool True  = Right Refl

public export
utf8BytesBranch : Nat -> Nat
utf8BytesBranch = branchTree3 0x80 0x800 0x10000

public export
utf8BytesBranchless : Nat -> Nat
utf8BytesBranchless = branchless3 0x80 0x800 0x10000

||| Branchless RFC 3629 UTF-8 byte-length formula equals the 4-way branch tree
||| for every code point `c` (including all Unicode scalar values `0..0x10FFFF`).
public export
0 branchlessUtf8BytesSound : (c : Nat) -> utf8BytesBranchless c = utf8BytesBranch c
branchlessUtf8BytesSound c = branchless3Sound 0x80 0x800 0x10000 c Refl Refl

-- 4. Miné DBM Zone Triangle Inequality & Guard-Elimination Soundness

||| Witnessed integer order `a <= b` (`exists d : Nat. a + d = b`).
public export
data ZLTE : ZInt -> ZInt -> Type where
  MkZLTE : (0 d : Nat) -> (0 ok : zAdd a (Pos d) = b) -> ZLTE a b

||| Strict integer order `a < b` (`a + 1 <= b`).
public export
ZLT : ZInt -> ZInt -> Type
ZLT a b = ZLTE (zSucc a) b

0 subCancelMid : (x, y, z : ZInt) -> zAdd (zSub x y) (zSub y z) = zSub x z
subCancelMid x y z =
  rewrite zAddAssoc x (zNeg y) (zAdd y (zNeg z)) in
  rewrite sym (zAddAssoc (zNeg y) y (zNeg z)) in
  rewrite zAddNegL y in Refl

0 addRearrange : (a, b, c, d : ZInt) -> zAdd (zAdd a b) (zAdd c d) = zAdd (zAdd a c) (zAdd b d)
addRearrange a b c d =
  rewrite zAddAssoc a b (zAdd c d) in
  rewrite sym (zAddAssoc b c d) in
  rewrite zAddComm b c in
  rewrite zAddAssoc c b d in
  sym (zAddAssoc a c (zAdd b d))

||| Miné DBM triangle inequality (justifying incremental Floyd-Warshall closure
||| in `UOp.Pass.Zone.addDiff`): if `x - y <= c1` and `y - z <= c2`, then
||| `x - z <= c1 + c2`.
public export
0 dbmTriangleSound :
  (x, y, z, c1, c2 : ZInt) ->
  ZLTE (zSub x y) c1 -> ZLTE (zSub y z) c2 ->
  ZLTE (zSub x z) (zAdd c1 c2)
dbmTriangleSound x y z c1 c2 (MkZLTE d1 e1) (MkZLTE d2 e2) =
  MkZLTE (d1 + d2)
    (rewrite sym (zAddPos d1 d2) in
     rewrite sym (subCancelMid x y z) in
     rewrite sym (addRearrange (zSub x y) (Pos d1) (zSub y z) (Pos d2)) in
     rewrite e1 in rewrite e2 in Refl)

||| DBM bounds-check elimination soundness (justifying `GuardInBounds` removal
||| in `UOp.Pass.Zone.impliesInBounds`): if `0 <= i` and `i - len <= -1`, then
||| `0 <= i` AND `i < len`.
public export
0 dbmInBoundsSound :
  (i, len : ZInt) ->
  ZLTE (Pos 0) i -> ZLTE (zSub i len) (NegS 0) ->
  (ZLTE (Pos 0) i, ZLT i len)
dbmInBoundsSound i len h0 (MkZLTE d eq) =
  ( h0
  , MkZLTE d
      (let step1 : (zAdd (zAdd (zSub i len) (Pos d)) len = zPred len)
           step1 = rewrite eq in Refl
           step2 : (zAdd (zAdd i (zNeg len)) (zAdd (Pos d) len) = zPred len)
           step2 = rewrite sym (zAddAssoc (zSub i len) (Pos d) len) in step1
           step3 : (zAdd (zAdd i (Pos d)) (zAdd (zNeg len) len) = zPred len)
           step3 = trans (sym (addRearrange i (zNeg len) (Pos d) len)) step2
           step4 : (zAdd i (Pos d) = zPred len)
           step4 = rewrite sym (zAddZeroR (zAdd i (Pos d))) in
                   rewrite sym (zAddNegL len) in step3
       in rewrite zAddSuccL i (Pos d) in
          rewrite step4 in zSuccPred len)
  )

||| DBM non-zero elimination soundness (justifying `GuardNonZero` removal
||| in `UOp.Pass.Zone.impliesNonZero`): either `x <= -1` or `0 - x <= -1`
||| implies `x /= 0`.
public export
0 dbmNonZeroSound :
  (x : ZInt) ->
  Either (ZLTE x (NegS 0)) (ZLTE (zSub (Pos 0) x) (NegS 0)) ->
  (x = Pos 0 -> Void)
dbmNonZeroSound (Pos Z) (Left  (MkZLTE _ Refl)) Refl impossible
dbmNonZeroSound (Pos Z) (Right (MkZLTE _ Refl)) Refl impossible
