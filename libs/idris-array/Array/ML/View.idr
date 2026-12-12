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
  let 0 jLt   : LT (finToNat j) n
      jLt     = elemSmallerThanBound j
      0 step1 : LTE (finToNat i * n + S (finToNat j)) (finToNat i * n + n)
      step1   = plusLteMonotoneLeft (finToNat i * n) (S (finToNat j)) n jLt
      0 lhsEq : S (finToNat i * n + finToNat j) = finToNat i * n + S (finToNat j)
      lhsEq   = plusSuccRightSucc (finToNat i * n) (finToNat j)
      0 rhsEq : finToNat i * n + n = S (finToNat i) * n
      rhsEq   = plusCommutative (finToNat i * n) n
      0 iLt   : LTE (S (finToNat i)) m
      iLt     = elemSmallerThanBound i
      0 step2 : LTE (S (finToNat i) * n) (m * n)
      step2   = multLteMonotoneLeft (S (finToNat i)) m n iLt
      0 s1    : LTE (S (finToNat i * n + finToNat j)) (S (finToNat i) * n)
      s1      = replace {p = \x => LTE x (S (finToNat i) * n)} (sym lhsEq)
                  (replace {p = LTE (finToNat i * n + S (finToNat j))} rhsEq step1)
      0 s2    : LT (finToNat i * n + finToNat j) (m * n)
      s2      = transitive s1 step2
      0 m1    : finToNat j * 1 = finToNat j
      m1      = multOneRightNeutral (finToNat j)
  in replace {p = \x => LT (finToNat i * n + x) (m * n)} (sym m1) s2

0 stridedFitsFromMax :
  (m', n', offset, rowStride, colStride, blen : Nat) ->
  (0 maxLt : LT (offset + m' * rowStride + n' * colStride) blen) ->
  ViewFits (S m') (S n') offset rowStride colStride blen
stridedFitsFromMax m' n' offset rowStride colStride blen maxLt i j =
  let 0 iLte : LTE (finToNat i) m'
      iLte   = fromLteSucc (elemSmallerThanBound i)
      0 jLte : LTE (finToNat j) n'
      jLte   = fromLteSucc (elemSmallerThanBound j)
      0 rLte : LTE (finToNat i * rowStride) (m' * rowStride)
      rLte   = multLteMonotoneLeft (finToNat i) m' rowStride iLte
      0 cLte : LTE (finToNat j * colStride) (n' * colStride)
      cLte   = multLteMonotoneLeft (finToNat j) n' colStride jLte
      0 p1   : LTE (offset + finToNat i * rowStride) (offset + m' * rowStride)
      p1     = plusLteMonotoneLeft offset (finToNat i * rowStride) (m' * rowStride) rLte
      0 p2   : LTE (offset + finToNat i * rowStride + finToNat j * colStride)
                   (offset + m' * rowStride + n' * colStride)
      p2     = plusLteMonotone p1 cLte
  in transitive (LTESucc p2) maxLt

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
public export
record MatrixView (m : Nat) (n : Nat) (a : Type) where
  constructor MkMatrixView
  0 backingLen : Nat
  backing      : Vector backingLen a
  extents      : Extents [<m, n]
  backingId    : Nat
  offset       : Nat
  rowStride    : Nat
  colStride    : Nat
  orientation  : Orientation
  dtype        : DType
  placement    : Placement
  packing      : PackingPolicy
  0 fits       : ViewFits m n offset rowStride colStride backingLen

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

||| Zero-copy contiguous row-major view (`offset=0, rowStride=n, colStride=1`)
||| over an existing `Array.Core.Matrix m n a`.
export
rowMajorView : (backingId : Nat)
            -> DType
            -> Placement
            -> Matrix m n a
            -> MatrixView m n a
rowMajorView bid dt plc mat =
  case shape mat of
    [<r, c] =>
      let flat : Vector (r * c) a
          flat = reshape [<r * c] {same = countMatrixEq r c} mat
      in MkMatrixView
           { backingLen  = r * c
           , backing     = flat
           , extents     = [<r, c]
           , backingId   = bid
           , offset      = 0
           , rowStride   = c
           , colStride   = 1
           , orientation = RowMajor
           , dtype       = dt
           , placement   = plc
           , packing     = KeepStrided
           , fits        = rowMajorFits r c
           }

||| Zero-copy contiguous row-major view over an exact-size flat `Vector (m * n) a`.
export
rowMajorViewFromVector : (backingId : Nat)
                      -> (ext : Extents [<m, n])
                      -> DType
                      -> Placement
                      -> Vector (m * n) a
                      -> MatrixView m n a
rowMajorViewFromVector bid [<r, c] dt plc vec =
  MkMatrixView
    { backingLen  = r * c
    , backing     = vec
    , extents     = [<r, c]
    , backingId   = bid
    , offset      = 0
    , rowStride   = c
    , colStride   = 1
    , orientation = RowMajor
    , dtype       = dt
    , placement   = plc
    , packing     = KeepStrided
    , fits        = rowMajorFits r c
    }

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
stridedView bid [<Z, c] off rs cs orient dt plc pack vec =
  Right (MkMatrixView
    { backingLen  = len
    , backing     = vec
    , extents     = [<Z, c]
    , backingId   = bid
    , offset      = off
    , rowStride   = rs
    , colStride   = cs
    , orientation = orient
    , dtype       = dt
    , placement   = plc
    , packing     = pack
    , fits        = \i, _ => absurd i
    })
stridedView bid [<S m', Z] off rs cs orient dt plc pack vec =
  Right (MkMatrixView
    { backingLen  = len
    , backing     = vec
    , extents     = [<S m', Z]
    , backingId   = bid
    , offset      = off
    , rowStride   = rs
    , colStride   = cs
    , orientation = orient
    , dtype       = dt
    , placement   = plc
    , packing     = pack
    , fits        = \_, j => absurd j
    })
stridedView bid [<S m', S n'] off rs cs orient dt plc pack vec =
  case shape vec of
    [<blen] =>
      case choose (off + m' * rs + n' * cs < blen) of
        Left below =>
          let 0 maxLt : LT (off + m' * rs + n' * cs) blen
              maxLt = ltOpReflectsLT (off + m' * rs + n' * cs) blen below
          in Right (MkMatrixView
               { backingLen  = blen
               , backing     = vec
               , extents     = [<S m', S n']
               , backingId   = bid
               , offset      = off
               , rowStride   = rs
               , colStride   = cs
               , orientation = orient
               , dtype       = dt
               , placement   = plc
               , packing     = pack
               , fits        = stridedFitsFromMax m' n' off rs cs blen maxLt
               })
        Right _ =>
          Left (MkRefusal
            ("strided view max slot " ++ show (off + m' * rs + n' * cs) ++
             " out of bounds for backing length " ++ show blen)
            "Array.ML.View.stridedView"
            InvalidBounds
            "Ensure offset + (m - 1) * rowStride + (n - 1) * colStride < backing length.")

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
public export
transposeView : MatrixView m n a -> MatrixView n m a
transposeView (MkMatrixView blen back [<r, c] bid off rs cs orient dt plc pack fits) =
  MkMatrixView
    { backingLen  = blen
    , backing     = back
    , extents     = [<c, r]
    , backingId   = bid
    , offset      = off
    , rowStride   = cs
    , colStride   = rs
    , orientation = flipOrientation orient
    , dtype       = dt
    , placement   = plc
    , packing     = pack
    , fits        = \j, i =>
        replace {p = \k => LT k blen}
          (swapPlusRight off (finToNat i * rs) (finToNat j * cs))
          (fits i j)
    }

||| Witness that `transposeView` preserves the physical allocation identity.
export
0 transposePreservesBackingId : (v : MatrixView m n a) -> (transposeView v).backingId = v.backingId
transposePreservesBackingId (MkMatrixView _ _ [<_, _] _ _ _ _ _ _ _ _ _) = Refl

||| Update view placement metadata in O(1) without copying backing storage.
export
withPlacement : Placement -> MatrixView m n a -> MatrixView m n a
withPlacement plc v = { placement := plc } v

||| Update view packing policy metadata in O(1) without copying backing storage.
export
withPacking : PackingPolicy -> MatrixView m n a -> MatrixView m n a
withPacking pack v = { packing := pack } v

||| Reassign allocation identity metadata in O(1) without copying backing storage.
export
withBackingId : Nat -> MatrixView m n a -> MatrixView m n a
withBackingId bid v = { backingId := bid } v

------------------------------------------------------------------------------
-- Total element access and materialization
------------------------------------------------------------------------------

||| Total O(1) strided element lookup using the view's erased `ViewFits` proof.
export
at2D : MatrixView m n a -> Fin m -> Fin n -> a
at2D v i j =
  index1 v.backing
    (natToFinLT (v.offset + finToNat i * v.rowStride + finToNat j * v.colStride)
      {prf = v.fits i j})

||| Materialize any strided or transposed view into a contiguous `Array.Core.Matrix`.
export
toMatrix : MatrixView m n a -> Matrix m n a
toMatrix v = tabulate v.extents (\[<i, j] => at2D v i j)
