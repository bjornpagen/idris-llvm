-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Typed 2D strided matrix views directly backed by `Array.Core.Vector`.
|||
||| A `MatrixView m n a` never copies backing elements when transposed:
||| `transposeView` swaps `(m, n)` and `(rowStride, colStride)` in O(1) while
||| preserving the exact underlying `Array` and `backingId`. Bounds validity
||| is checked once at view construction and carried as an erased quantity-0
||| proof (`ViewFits`), so `at2D` is total with zero runtime bounds checks.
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

------------------------------------------------------------------------------
-- Orientation
------------------------------------------------------------------------------

||| Logical layout orientation relative to the view's backing buffer.
public export
data Orientation
  = RowMajor
  | Transposed

public export
Eq Orientation where
  RowMajor   == RowMajor   = True
  Transposed == Transposed = True
  _          == _          = False

public export
flipOrientation : Orientation -> Orientation
flipOrientation RowMajor   = Transposed
flipOrientation Transposed = RowMajor

public export
orientationTag : Orientation -> String
orientationTag RowMajor   = "row_major"
orientationTag Transposed = "transposed"

public export
Show Orientation where
  show = orientationTag

------------------------------------------------------------------------------
-- Erased bounds invariant for strided 2D indexing
------------------------------------------------------------------------------

||| Proof that every `(Fin m, Fin n)` coordinate addresses a slot strictly
||| below `backingLen` under `(offset, rowStride, colStride)`.
public export
0 ViewFits : (m, n, offset, rowStride, colStride, backingLen : Nat) -> Type
ViewFits m n offset rowStride colStride backingLen =
  (i : Fin m) -> (j : Fin n) ->
  LT (offset + finToNat i * rowStride + finToNat j * colStride) backingLen

0 countMatrixEq : (m, n : Nat) -> count [<m, n] = count [<m * n]
countMatrixEq m n =
  trans (cong (* n) (multOneLeftNeutral m))
        (sym (multOneLeftNeutral (m * n)))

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
      0 corner = plusLteMonotone (plusLteMonotoneLeft off _ _ rows) cols
  in transitive (LTESucc corner) limit

0 swapPlusRight : (o, a, b : Nat) -> (o + a) + b = (o + b) + a
swapPlusRight o a b =
  trans (sym (plusAssociative o a b))
    (trans (cong (o +) (plusCommutative a b))
           (plusAssociative o b a))

------------------------------------------------------------------------------
-- Typed 2D matrix view over Array.Core.Vector
------------------------------------------------------------------------------

||| A strided 2D view of shape `[m, n]` over an underlying `Array.Core.Vector`.
||| `backingLen` and `fits` are erased at quantity 0; runtime dimensions come
||| from `extents` and `shape backing` so no length is stored twice.
export
record MatrixView (m : Nat) (n : Nat) (a : Type) where
  constructor MkMatrixView
  0 capacity : Nat
  vector : Vector capacity a
  dims : Extents [<m, n]
  label, origin, rs, cs : Nat
  order : Orientation
  element : DType
  placed : Placement
  packed : PackingPolicy
  0 inBounds : ViewFits m n origin rs cs capacity

-- An id names a binding, not a proof of physical separation. No view
-- transform can relabel an input. Actual aliasing is checked at binding.
export 0 (.backingLen) : MatrixView m n a -> Nat
(.backingLen) = (.capacity)
export (.backing) : (v : MatrixView m n a) -> Vector v.backingLen a
(.backing) = (.vector)
export (.extents) : MatrixView m n a -> Extents [<m, n]
(.extents) = (.dims)
export (.backingId) : MatrixView m n a -> Nat
(.backingId) = (.label)
export (.offset) : MatrixView m n a -> Nat
(.offset) = (.origin)
export (.rowStride) : MatrixView m n a -> Nat
(.rowStride) = (.rs)
export (.colStride) : MatrixView m n a -> Nat
(.colStride) = (.cs)
export (.orientation) : MatrixView m n a -> Orientation
(.orientation) = (.order)
export (.dtype) : MatrixView m n a -> DType
(.dtype) = (.element)
export (.placement) : MatrixView m n a -> Placement
(.placement) = (.placed)
export (.packing) : MatrixView m n a -> PackingPolicy
(.packing) = (.packed)
export 0 (.fits) : (v : MatrixView m n a) -> ViewFits m n v.offset v.rowStride v.colStride v.backingLen
(.fits) = (.inBounds)

||| Runtime row count, equal to `m` by `extents`.
public export
rowsOf : MatrixView m n a -> Nat
rowsOf v = case v.extents of [<r, _] => r

||| Runtime column count, equal to `n` by `extents`.
public export
colsOf : MatrixView m n a -> Nat
colsOf v = case v.extents of [<_, c] => c

||| Runtime element count of the underlying backing vector.
public export
backingLength : MatrixView m n a -> Nat
backingLength v = volume (shape v.backing)

||| Logical element byte size (`m * n * dtypeBytes`).
public export
logicalByteSize : MatrixView m n a -> Nat
logicalByteSize v = rowsOf v * colsOf v * dtypeBytes v.dtype

||| Physical backing buffer byte size (excluding any explicit prepack buffer).
public export
physicalByteSize : MatrixView m n a -> Nat
physicalByteSize v = backingLength v * dtypeBytes v.dtype

||| Total resident byte footprint including any explicit prepack extra bytes.
public export
totalResidentBytes : MatrixView m n a -> Nat
totalResidentBytes v = physicalByteSize v + packingExtraBytes v.packing

------------------------------------------------------------------------------
-- Smart constructors & O(1) view transforms
------------------------------------------------------------------------------

export
rowMajorViewFromVector : Nat -> Extents [<m, n] -> DType -> Placement ->
                         Vector (m * n) a -> MatrixView m n a
rowMajorViewFromVector bid dims@([<] :< r :< c) dt plc vec =
  MkMatrixView (r*c) vec dims bid 0 c 1 RowMajor dt plc KeepStrided (rowMajorFits r c)

export
rowMajorView : Nat -> DType -> Placement -> Matrix m n a -> MatrixView m n a
rowMajorView bid dt plc mat = case shape mat of
  dims@([<] :< r :< c) =>
    rowMajorViewFromVector bid dims dt plc (reshape [<r * c] {same = countMatrixEq r c} mat)

||| Boundary-checked strided view over an arbitrary `Vector len a`.
||| Validates the maximum addressable slot once in O(1) and packages the erased
||| `ViewFits` proof so all subsequent reads are total without bounds checks.
export
stridedView : (backingId : Nat)
           -> (ext : Extents [<m, n])
           -> (offset, rowStride, colStride : Nat)
           -> Orientation
           -> DType
           -> Placement
           -> PackingPolicy
           -> Vector len a
           -> Either Refusal (MatrixView m n a)
stridedView bid dims off rs cs orient dt plc pack vec = case shape vec of
  [<blen] =>
    let make : {0 x,y : Nat} -> Extents [<x,y] -> (0 fits : ViewFits x y off rs cs blen) -> MatrixView x y a
        make = \ext, fits => MkMatrixView blen vec ext bid off rs cs orient dt plc pack fits
        bad = MkRefusal "strided view exceeds backing" "Array.ML.View.stridedView"
                        InvalidBounds "Keep every element in bounds and empty origins at most one past the end."
    in case dims of
         ext@([<] :< Z :< _) => if off <= blen then Right (make ext (\i,_ => absurd i)) else Left bad
         ext@([<] :< S _ :< Z) => if off <= blen then Right (make ext (\_,j => absurd j)) else Left bad
         ext@([<] :< S r :< S c) => case choose (off + r * rs + c * cs < blen) of
           Left below => Right (make ext (stridedFitsFromMax r c off rs cs blen
                                 (ltOpReflectsLT (off + r * rs + c * cs) blen below)))
           Right _ => Left bad

||| Build a contiguous row-major view by tabulating `f` in row-major order.
export
tabulateView : (backingId : Nat)
            -> Extents [<m, n]
            -> DType
            -> Placement
            -> (Fin m -> Fin n -> a)
            -> MatrixView m n a
tabulateView bid ext dt plc f =
  rowMajorView bid dt plc (tabulate ext (\[<i, j] => f i j))

||| Build a contiguous row-major view filled with a constant value `v`.
export
fillView : (backingId : Nat)
        -> Extents [<m, n]
        -> DType
        -> Placement
        -> a
        -> MatrixView m n a
fillView bid ext dt plc v =
  rowMajorView bid dt plc (fill ext v)

||| O(1) zero-copy transpose view.
||| Preserves the exact underlying `Array` and `backingId`, swapping `(m, n)`
||| and `(rowStride, colStride)` and toggling `orientation`.
export
transposeView : MatrixView m n a -> MatrixView n m a
transposeView (MkMatrixView blen back [<r,c] bid off rs cs o dt plc pack fits) =
  MkMatrixView blen back [<c,r] bid off cs rs (flipOrientation o) dt plc pack $ \j,i =>
    replace {p = \k => LT k blen} (swapPlusRight off (finToNat i * rs) (finToNat j * cs)) (fits i j)

||| Witness that `transposeView` preserves the physical allocation identity.
export
0 transposePreservesBackingId : (v : MatrixView m n a) -> (transposeView v).backingId = v.backingId
transposePreservesBackingId (MkMatrixView _ _ [<_, _] _ _ _ _ _ _ _ _ _) = Refl

||| Update view placement metadata in O(1) without copying backing storage.
export
withPlacement : Placement -> MatrixView m n a -> MatrixView m n a
withPlacement plc v = { placed := plc } v

||| Update view packing policy metadata in O(1) without copying backing storage.
export
withPacking : PackingPolicy -> MatrixView m n a -> MatrixView m n a
withPacking pack v = { packed := pack } v

------------------------------------------------------------------------------
-- Total element access and materialization
------------------------------------------------------------------------------

||| Total O(1) strided element lookup using the view's erased `ViewFits` proof.
export
at2D : MatrixView m n a -> Fin m -> Fin n -> a
at2D (MkMatrixView _ back _ _ off rs cs _ _ _ _ fits) i j =
  index1 back (natToFinLT (off + finToNat i * rs + finToNat j * cs) {prf = fits i j})

||| Materialize any strided or transposed view into a contiguous `Array.Core.Matrix`.
export
toMatrix : MatrixView m n a -> Matrix m n a
toMatrix v = tabulate v.extents (\[<i, j] => at2D v i j)
