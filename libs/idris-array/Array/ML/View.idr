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
import Decidable.Equality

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

public export rowsOf : MatrixView m n a -> Nat; rowsOf v = fst (extDims2 v.extents)
public export colsOf : MatrixView m n a -> Nat; colsOf v = snd (extDims2 v.extents)
public export backingLength : MatrixView m n a -> Nat; backingLength v = volume (shape v.backing)
public export logicalByteSize : MatrixView m n a -> Nat; logicalByteSize v = rowsOf v * colsOf v * dtypeBytes v.dtype
public export physicalByteSize : MatrixView m n a -> Nat; physicalByteSize v = backingLength v * dtypeBytes v.dtype
public export totalResidentBytes : MatrixView m n a -> Nat; totalResidentBytes v = physicalByteSize v + packingExtraBytes v.packing

export
rowMajorViewFromVector : Nat -> Extents [<m, n] -> DType -> Placement -> Vector (m * n) a -> MatrixView m n a
rowMajorViewFromVector bid dims@(Ext2 r0 c0 e0 e1) dt plc vec =
  MkMatrixView (m * n) vec dims bid 0 (dimNat c0) 1 RowMajor dt plc KeepStrided
    (replace {p = \y => ViewFits m y 0 (dimNat c0) 1 (m * y)} e1
      (replace {p = \x => ViewFits x (dimNat c0) 0 (dimNat c0) 1 (x * dimNat c0)} e0
        (rowMajorFits (dimNat r0) (dimNat c0))))

export
rowMajorView : Nat -> DType -> Placement -> Matrix m n a -> MatrixView m n a
rowMajorView bid dt plc mat = case shape mat of
  Ext2 r0 c0 e0 e1 =>
    let mat' : Matrix (dimNat r0) (dimNat c0) a
        mat' = replace {p = \y => Matrix (dimNat r0) y a} (sym e1)
                 (replace {p = \x => Matrix x n a} (sym e0) mat)
    in replace {p = \y => MatrixView m y a} e1
         (replace {p = \x => MatrixView x (dimNat c0) a} e0
           (rowMajorViewFromVector bid (Ext2 r0 c0 Refl Refl) dt plc
             (reshape [<dimNat r0 * dimNat c0] {same = countMatrixEq (dimNat r0) (dimNat c0)} mat')))

export
stridedView : (backingId : Nat) -> (ext : Extents [<m, n]) -> (offset, rowStride, colStride : Nat)
           -> Orientation -> DType -> Placement -> PackingPolicy -> Vector len a
           -> Either Refusal (MatrixView m n a)
stridedView bid dims off rs cs orient dt plc pack vec = case shape vec of
  Ext1 b0 eb =>
    let vec' : Vector (dimNat b0) a
        vec' = replace {p = \k => Vector k a} (sym eb) vec
        make : {0 x, y : Nat} -> Extents [<x, y] -> (0 fits : ViewFits x y off rs cs (dimNat b0)) -> MatrixView x y a
        make = \ext, fits => MkMatrixView (dimNat b0) vec' ext bid off rs cs orient dt plc pack fits
        bad = MkRefusal "strided view exceeds backing" "Array.ML.View.stridedView"
                        InvalidBounds "Keep every element in bounds and empty origins at most one past the end."
    in case dims of
         Ext2 r0 c0 er ec =>
           case decEq (dimNat r0) Z of
             Yes zR =>
               if off <= dimNat b0
                 then Right (replace {p = \y => MatrixView m y a} ec
                              (replace {p = \x => MatrixView x (dimNat c0) a} er
                                (make (Ext2 r0 c0 Refl Refl) (\i, _ => absurd (replace {p = Fin} zR i)))))
                 else Left bad
             No _ => case decEq (dimNat c0) Z of
               Yes zC =>
                 if off <= dimNat b0
                   then Right (replace {p = \y => MatrixView m y a} ec
                                (replace {p = \x => MatrixView x (dimNat c0) a} er
                                  (make (Ext2 r0 c0 Refl Refl) (\_, j => absurd (replace {p = Fin} zC j)))))
                   else Left bad
               No _ => case (isItSucc (dimNat r0), isItSucc (dimNat c0)) of
                 (Yes _, Yes _) =>
                   let r = pred (dimNat r0)
                       c = pred (dimNat c0)
                   in case choose (off + r * rs + c * cs < dimNat b0) of
                        Left below =>
                          case (decEq (S r) (dimNat r0), decEq (S c) (dimNat c0)) of
                            (Yes srEq, Yes scEq) =>
                              let 0 fits = stridedFitsFromMax r c off rs cs (dimNat b0)
                                             (ltOpReflectsLT (off + r * rs + c * cs) (dimNat b0) below)
                                  0 fits' : ViewFits (dimNat r0) (dimNat c0) off rs cs (dimNat b0)
                                  fits' = replace {p = \y => ViewFits (dimNat r0) y off rs cs (dimNat b0)} scEq
                                            (replace {p = \x => ViewFits x (S c) off rs cs (dimNat b0)} srEq fits)
                              in Right (replace {p = \y => MatrixView m y a} ec
                                         (replace {p = \x => MatrixView x (dimNat c0) a} er
                                           (make (Ext2 r0 c0 Refl Refl) fits')))
                            _ => Left bad
                        Right _ => Left bad
                 _ => Left bad

export
tabulateView : (backingId : Nat) -> Extents [<m, n] -> DType -> Placement -> (Fin m -> Fin n -> a) -> MatrixView m n a
tabulateView bid ext dt plc f = rowMajorView bid dt plc (tabulate ext (\idx => let (i, j) = toFin2 idx in f i j))

export
fillView : (backingId : Nat) -> Extents [<m, n] -> DType -> Placement -> a -> MatrixView m n a
fillView bid ext dt plc v = rowMajorView bid dt plc (fill ext v)

export
transposeView : MatrixView m n a -> MatrixView n m a
transposeView (MkMatrixView blen back (Ext2 r0 c0 er ec) bid off rs cs o dt plc pack fits) =
  MkMatrixView blen back (Ext2 c0 r0 ec er) bid off cs rs (flipOrientation o) dt plc pack $ \j, i =>
    replace {p = \k => LT k blen} (swapPlusRight off (finToNat i * rs) (finToNat j * cs)) (fits i j)

export 0 transposePreservesBackingId : (v : MatrixView m n a) -> (transposeView v).backingId = v.backingId
transposePreservesBackingId (MkMatrixView _ _ (Ext2 _ _ _ _) _ _ _ _ _ _ _ _ _) = Refl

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
toMatrix v = tabulate v.extents (\idx => let (i, j) = toFin2 idx in at2D v i j)
