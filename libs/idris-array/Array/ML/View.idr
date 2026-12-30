-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Typed 2D strided matrix views directly backed by `Array.Core.Vector`.
module Array.ML.View

import Array
import Array.Core
import Array.ML.Contract
import Data.Fin
import Data.Fin.Properties
import Data.Nat
import Data.Nat.Order.Properties
import Data.So

%default total

public export data Orientation = RowMajor | Transposed
public export
Eq Orientation where RowMajor == RowMajor = True; Transposed == Transposed = True; _ == _ = False
public export flipOrientation : Orientation -> Orientation; flipOrientation RowMajor = Transposed; flipOrientation Transposed = RowMajor
public export orientationTag : Orientation -> String; orientationTag RowMajor = "row_major"; orientationTag Transposed = "transposed"
public export
Show Orientation where show = orientationTag

public export
0 ViewFits : (m, n, offset, rowStride, colStride, backingLen : Nat) -> Type
ViewFits m n offset rowStride colStride backingLen =
  (i : Fin m) -> (j : Fin n) -> LT (offset + finToNat i * rowStride + finToNat j * colStride) backingLen

0 countMatrixEq : (m, n : Nat) -> count [<m, n] = count [<m * n]
countMatrixEq m n = trans (cong (* n) (multOneLeftNeutral m)) (sym (multOneLeftNeutral (m * n)))

0 rowMajorFits : (m, n : Nat) -> ViewFits m n 0 n 1 (m * n)
rowMajorFits m n i j =
  rewrite multOneRightNeutral (finToNat j) in
  let ij = plusLteMonotoneLeft (finToNat i * n) _ n (elemSmallerThanBound j)
      0 endOfRow : LTE (S (finToNat i * n + finToNat j)) (S (finToNat i) * n)
      endOfRow = rewrite plusSuccRightSucc (finToNat i * n) (finToNat j) in
                 rewrite plusCommutative n (finToNat i * n) in ij
  in transitive endOfRow (multLteMonotoneLeft _ m n (elemSmallerThanBound i))

0 stridedFitsFromMax :
  (m', n', offset, rowStride, colStride, blen : Nat) ->
  (0 maxLt : LT (offset + m' * rowStride + n' * colStride) blen) ->
  ViewFits (S m') (S n') offset rowStride colStride blen
stridedFitsFromMax m n off rs cs blen limit i j =
  let 0 rows = multLteMonotoneLeft _ m rs (fromLteSucc (elemSmallerThanBound i))
      0 cols = multLteMonotoneLeft _ n cs (fromLteSucc (elemSmallerThanBound j))
  in transitive (LTESucc (plusLteMonotone (plusLteMonotoneLeft off _ _ rows) cols)) limit

0 swapPlusRight : (o, a, b : Nat) -> (o + a) + b = (o + b) + a
swapPlusRight o a b = trans (sym (plusAssociative o a b)) (trans (cong (o +) (plusCommutative a b)) (plusAssociative o b a))

public export
record MatrixView (m : Nat) (n : Nat) (a : Type) where
  constructor MkMatrixView
  0 backingLen : Nat
  backing      : Vector backingLen a
  extents      : Extents [<m, n]
  backingId, offset, rowStride, colStride : Nat
  orientation  : Orientation
  dtype        : DType
  placement    : Placement
  packing      : PackingPolicy
  0 fits       : ViewFits m n offset rowStride colStride backingLen

public export rowsOf : MatrixView m n a -> Nat; rowsOf v = case v.extents of [<r, _] => r
public export colsOf : MatrixView m n a -> Nat; colsOf v = case v.extents of [<_, c] => c
public export backingLength : MatrixView m n a -> Nat; backingLength v = volume (shape v.backing)
public export logicalByteSize : MatrixView m n a -> Nat; logicalByteSize v = rowsOf v * colsOf v * dtypeBytes v.dtype
public export physicalByteSize : MatrixView m n a -> Nat; physicalByteSize v = backingLength v * dtypeBytes v.dtype
public export totalResidentBytes : MatrixView m n a -> Nat; totalResidentBytes v = physicalByteSize v + packingExtraBytes v.packing

export
rowMajorViewFromVector : Nat -> Extents [<m, n] -> DType -> Placement -> Vector (m * n) a -> MatrixView m n a
rowMajorViewFromVector bid dims@([<] :< r :< c) dt plc vec =
  MkMatrixView (r * c) vec dims bid 0 c 1 RowMajor dt plc KeepStrided (rowMajorFits r c)

export
rowMajorView : Nat -> DType -> Placement -> Matrix m n a -> MatrixView m n a
rowMajorView bid dt plc mat = case shape mat of
  dims@([<] :< r :< c) => rowMajorViewFromVector bid dims dt plc (reshape [<r * c] {same = countMatrixEq r c} mat)

export
stridedView : (backingId : Nat) -> (ext : Extents [<m, n]) -> (offset, rowStride, colStride : Nat)
           -> Orientation -> DType -> Placement -> PackingPolicy -> Vector len a
           -> Either Refusal (MatrixView m n a)
stridedView bid dims off rs cs orient dt plc pack vec = case shape vec of
  [<blen] =>
    let make : {0 x, y : Nat} -> Extents [<x, y] -> (0 fits : ViewFits x y off rs cs blen) -> MatrixView x y a
        make = \ext, fits => MkMatrixView blen vec ext bid off rs cs orient dt plc pack fits
        bad = MkRefusal "strided view exceeds backing" "Array.ML.View.stridedView"
                        InvalidBounds "Keep every element in bounds and empty origins at most one past the end."
    in case dims of
         ext@([<] :< Z :< _)   => if off <= blen then Right (make ext (\i, _ => absurd i)) else Left bad
         ext@([<] :< S _ :< Z) => if off <= blen then Right (make ext (\_, j => absurd j)) else Left bad
         ext@([<] :< S r :< S c) => case choose (off + r * rs + c * cs < blen) of
           Left below => Right (make ext (stridedFitsFromMax r c off rs cs blen (ltOpReflectsLT (off + r * rs + c * cs) blen below)))
           Right _    => Left bad

export
tabulateView : (backingId : Nat) -> Extents [<m, n] -> DType -> Placement -> (Fin m -> Fin n -> a) -> MatrixView m n a
tabulateView bid ext dt plc f = rowMajorView bid dt plc (tabulate ext (\[<i, j] => f i j))

export
fillView : (backingId : Nat) -> Extents [<m, n] -> DType -> Placement -> a -> MatrixView m n a
fillView bid ext dt plc v = rowMajorView bid dt plc (fill ext v)

export
transposeView : MatrixView m n a -> MatrixView n m a
transposeView (MkMatrixView blen back [<r, c] bid off rs cs o dt plc pack fits) =
  MkMatrixView blen back [<c, r] bid off cs rs (flipOrientation o) dt plc pack $ \j, i =>
    replace {p = \k => LT k blen} (swapPlusRight off (finToNat i * rs) (finToNat j * cs)) (fits i j)

export 0 transposePreservesBackingId : (v : MatrixView m n a) -> (transposeView v).backingId = v.backingId
transposePreservesBackingId (MkMatrixView _ _ [<_, _] _ _ _ _ _ _ _ _ _) = Refl

export withPlacement : Placement -> MatrixView m n a -> MatrixView m n a
withPlacement plc v = { placement := plc } v

export withPacking : PackingPolicy -> MatrixView m n a -> MatrixView m n a
withPacking pack v = { packing := pack } v

export
at2D : MatrixView m n a -> Fin m -> Fin n -> a
at2D (MkMatrixView _ back _ _ off rs cs _ _ _ _ fits) i j =
  index1 back (natToFinLT (off + finToNat i * rs + finToNat j * cs) {prf = fits i j})

export
toMatrix : MatrixView m n a -> Matrix m n a
toMatrix v = tabulate v.extents (\[<i, j] => at2D v i j)
