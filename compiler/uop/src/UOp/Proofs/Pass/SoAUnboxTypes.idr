-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Erased downstream soundness proofs for `UOp.Pass.SoAUnboxTypes` (R6).
module UOp.Proofs.Pass.SoAUnboxTypes

import Data.List
import Data.Maybe
import Data.Nat
import UOp.Arena
import UOp.Pass.SoAUnboxTypes
import UOp.TargetProofs
import UOp.Types

%default total

0 fromIsJust : (m : Maybe a) -> isJust m = True -> a
fromIsJust (Just x) _  = x
fromIsJust Nothing  eq = absurd eq

||| Every SoA column scalar is unboxed (no heap header / pointer indirection).
public export
0 soaScalarIsUnboxed : (t : Ty) -> isSoAScalarTy t = True -> isUnboxedScalar t = True
soaScalarIsUnboxed t ok = case fromIsJust (decideSoAScalarTy t) ok of
  SoABool => Refl; SoAInt _ _ => Refl; SoAF64 => Refl; SoAF32 => Refl
  SoAF16 => Refl; SoABF16 => Refl; SoAF8E4M3 => Refl; SoAF8E5M2 => Refl; SoAPacked4 _ => Refl

||| Every SoA column scalar requires zero Perceus RC traffic per element.
public export
0 soaScalarIsNotManaged : (t : Ty) -> isSoAScalarTy t = True -> isManagedTy t = False
soaScalarIsNotManaged t ok = case fromIsJust (decideSoAScalarTy t) ok of
  SoABool => Refl; SoAInt _ _ => Refl; SoAF64 => Refl; SoAF32 => Refl
  SoAF16 => Refl; SoABF16 => Refl; SoAF8E4M3 => Refl; SoAF8E5M2 => Refl; SoAPacked4 _ => Refl

||| Every SoA column scalar is automatically GPU/SIMD kernel-admissible.
public export
0 soaScalarIsGpuScalar : (t : Ty) -> isSoAScalarTy t = True -> isGpuScalarTy t = True
soaScalarIsGpuScalar t ok = case fromIsJust (decideSoAScalarTy t) ok of
  SoABool => Refl; SoAInt _ _ => Refl; SoAF64 => Refl; SoAF32 => Refl
  SoAF16 => Refl; SoABF16 => Refl; SoAF8E4M3 => Refl; SoAF8E5M2 => Refl; SoAPacked4 _ => Refl

||| Every flattened `SoAColumn` yields a valid GPU/SIMD array element type.
public export
0 soaColumnIsGpuScalar : (c : SoAColumn) -> isGpuScalarTy c.scalarTy = True
soaColumnIsGpuScalar (MkSoAColumn _ _ ty ok) = soaScalarIsGpuScalar ty ok

data NthSplit : (k : Nat) -> (xs, ys : List a) -> (x : a) -> Type where
  InLeft  : (0 eq : listNth k xs = Just x) -> NthSplit k xs ys x
  InRight : (j : Nat) -> (0 kEq : k = length xs + j) -> (0 eq : listNth j ys = Just x) -> NthSplit k xs ys x

0 splitListNth : (k : Nat) -> (xs, ys : List a) -> (x : a) -> listNth k (xs ++ ys) = Just x -> NthSplit k xs ys x
splitListNth k     []        ys x prf = InRight k Refl prf
splitListNth Z     (_ :: _)  _  _ prf = InLeft prf
splitListNth (S k) (_ :: xs) ys x prf =
  case splitListNth k xs ys x prf of InLeft eq => InLeft eq; InRight j kEq eq => InRight j (cong S kEq) eq

0 listNthMapPrepend : (fidx, k : Nat) -> (xs : List SoAColumn) -> (y : SoAColumn) ->
                      listNth k (mapPrependField fidx xs) = Just y ->
                      (x : SoAColumn ** (listNth k xs = Just x, prependFieldIdx fidx x = y))
listNthMapPrepend _    _     []        _ prf = absurd prf
listNthMapPrepend fidx Z     (z :: _)  _ prf = (z ** (Refl, injective prf))
listNthMapPrepend fidx (S k) (_ :: xs) y prf = listNthMapPrepend fidx k xs y prf

mutual
  ||| Every flattened column at position `k` carries `colIdx = base + k`.
  public export
  0 soaColumnIndexMatchesPosition :
    (base : Nat) -> (ft : FlatTree) -> (k : Nat) -> (col : SoAColumn) ->
    listNth k (flattenTreeAt base ft) = Just col -> col.colIdx = base + k
  soaColumnIndexMatchesPosition base (FTLeaf ty ok) Z (MkSoAColumn ci path cty cok) prf =
    case injective prf of Refl => sym (plusZeroRightNeutral base)
  soaColumnIndexMatchesPosition _ (FTLeaf _ _) (S _) _ prf = absurd prf
  soaColumnIndexMatchesPosition base (FTSum _ fs) k col prf = soaListIndexMatchesPosition base 0 fs k col prf
  soaColumnIndexMatchesPosition base (FTProd fs) k col prf = soaListIndexMatchesPosition base 0 fs k col prf

  0 soaListIndexMatchesPosition :
    (base, fidx : Nat) -> (fs : List FlatTree) -> (k : Nat) -> (col : SoAColumn) ->
    listNth k (flattenListAt base fidx fs) = Just col -> col.colIdx = base + k
  soaListIndexMatchesPosition _ _ [] _ _ prf = absurd prf
  soaListIndexMatchesPosition base fidx (t :: ts) k col prf =
    case splitListNth k (mapPrependField fidx (flattenTreeAt base t))
                        (flattenListAt (base + leafCount t) (S fidx) ts) col prf of
      InLeft eqL =>
        let (c0 ** (eq0, mapEq)) = listNthMapPrepend fidx k (flattenTreeAt base t) col eqL
            ciEq : (colIdx c0 = base + k)
            ciEq = soaColumnIndexMatchesPosition base t k c0 eq0
        in rewrite sym mapEq in case c0 of MkSoAColumn _ _ _ _ => ciEq
      InRight j kEq eqR =>
        let ih : (colIdx col = (base + leafCount t) + j)
            ih = soaListIndexMatchesPosition (base + leafCount t) (S fidx) ts j col eqR
            lenL : (length (mapPrependField fidx (flattenTreeAt base t)) = leafCount t)
            lenL = trans (lenMapPrepend fidx (flattenTreeAt base t)) (flattenTreeLengthEq base t)
            kRew : (k = leafCount t + j)
            kRew = trans kEq (cong (+ j) lenL)
        in trans ih (trans (sym (plusAssociative base (leafCount t) j)) (cong (base +) (sym kRew)))

mutual
  ||| Mechanized field-projection soundness: walking `col.fieldPath` via
  ||| `projectFieldPath` lands on the exact leaf `(col.colIdx, col.scalarTy)`.
  public export
  0 soaFieldProjectionSound :
    (base : Nat) -> (ft : FlatTree) -> (k : Nat) -> (col : SoAColumn) ->
    listNth k (flattenTreeAt base ft) = Just col ->
    projectFieldPath base col.fieldPath ft = Just (ProjLeaf col.colIdx col.scalarTy col.scalarOk)
  soaFieldProjectionSound base (FTLeaf ty ok) Z (MkSoAColumn ci path cty cok) prf =
    case injective prf of Refl => Refl
  soaFieldProjectionSound _ (FTLeaf _ _) (S _) _ prf = absurd prf
  soaFieldProjectionSound base (FTSum _ fs) k col prf =
    let (r ** subPath ** subBase ** subTree ** (pathEq, stepEq, subProj)) = soaListProjectionSound base 0 fs k col prf
    in rewrite pathEq in rewrite stepEq in subProj
  soaFieldProjectionSound base (FTProd fs) k col prf =
    let (r ** subPath ** subBase ** subTree ** (pathEq, stepEq, subProj)) = soaListProjectionSound base 0 fs k col prf
    in rewrite pathEq in rewrite stepEq in subProj

  0 soaListProjectionSound :
    (base, fidx : Nat) -> (fs : List FlatTree) -> (k : Nat) -> (col : SoAColumn) ->
    listNth k (flattenListAt base fidx fs) = Just col ->
    (r : Nat ** subPath : List Nat ** subBase : Nat ** subTree : FlatTree **
      (col.fieldPath = (fidx + r) :: subPath,
       stepFieldList base r fs = Just (subBase, subTree),
       projectFieldPath subBase subPath subTree = Just (ProjLeaf col.colIdx col.scalarTy col.scalarOk)))
  soaListProjectionSound _ _ [] _ _ prf = absurd prf
  soaListProjectionSound base fidx (t :: ts) k col prf =
    case splitListNth k (mapPrependField fidx (flattenTreeAt base t))
                        (flattenListAt (base + leafCount t) (S fidx) ts) col prf of
      InLeft eqL =>
        let (c0 ** (eq0, mapEq)) = listNthMapPrepend fidx k (flattenTreeAt base t) col eqL
            ih = soaFieldProjectionSound base t k c0 eq0
        in case mapEq of
             Refl => case c0 of
               MkSoAColumn _ _ _ _ => (0 ** c0.fieldPath ** base ** t ** (cong (:: c0.fieldPath) (sym (plusZeroRightNeutral fidx)), Refl, ih))
      InRight j _ eqR =>
        let (r' ** sp ** sb ** st ** (pEq, sEq, proj)) = soaListProjectionSound (base + leafCount t) (S fidx) ts j col eqR
        in (S r' ** sp ** sb ** st ** (trans pEq (cong (:: sp) (plusSuccRightSucc fidx r')), sEq, proj))

failing "Mismatch between"
  0 negStrUnboxed : isUnboxedScalar TStr = True
  negStrUnboxed = soaScalarIsUnboxed TStr Refl
