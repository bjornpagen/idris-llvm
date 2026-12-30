-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Arrays whose shape is in their type: the shapes, the two array types
||| and the handle a linear array is frozen behind, and the generating set
||| every other array function is written over.
|||
||| An array is a shape and an element at every index of it, in row-major
||| order. A shape is a snoc list of the axes' lengths, outermost first, so
||| that a function on the trailing cells finds its frame by unification.
||| At run time, `Extents` and `Index` are flat rank-specialized tuples of
||| unboxed `Int64`s (`Ext0..Ext4` / `Idx0..Idx4`), falling back to a single
||| contiguous `ArrayData Int64` for rank > 4 — zero linked `SnocList` heap
||| cells and zero `TBig` words in hot shape/index math.
|||
||| Every function of the generating set has a body over base's primitive
||| arrays: that body is its one meaning, which both hosts run, and
||| idris-llvm lowers calls on them to the UOp array operations that
||| compute the same.
module Array.Core

import public Data.Fin
import Data.Fin.Properties
import Data.Fin.Split
import Data.IOArray.Prims
import Data.Nat
import Data.So
import Data.Singleton
import Decidable.Equality
import Linear.Notation
import System

%default total

export infixl 10 !!

------------------------------------------------------------------------------
-- Shapes and Rank
------------------------------------------------------------------------------

||| The lengths of an array's axes, outermost first.
public export
Shape : Type
Shape = SnocList Nat

||| Number of axes in a shape.
public export
Rank : Shape -> Nat
Rank [<] = 0
Rank (s :< _) = S (Rank s)

||| The number of elements of an array of a shape: the product of its
||| lengths, 1 for a scalar.
public export
count : Shape -> Nat
count [<] = 1
count (s :< n) = count s * n

-- Primitive lengths and flat tuple fields are signed 64-bit integers.
-- Check fresh/growing storage and extent construction once at the boundary.
maxSlots : Nat
maxSlots = 9223372036854775807

-- Guarded by a runtime argument so Chez/idris-llvm never hoist an untaken
-- `die` branch to a module-level CAF evaluated at load time.
%noinline
abortCore : String -> Int64 -> a
abortCore msg d = unsafePerformIO (die (msg ++ " (d=" ++ show d ++ ")"))

||| Non-negative projection of an `Int64` axis extent/coordinate into `Nat`.
public export
dimNat : Int64 -> Nat
dimNat d = if d < 0 then 0 else cast d

data CheckedDim : (0 n : Nat) -> Type where
  MkCheckedDim : (val : Int64) -> (0 ok : dimNat val = n) -> CheckedDim n

data CheckedFin : (0 n : Nat) -> Type where
  MkCheckedFin : (val : Int64) -> (0 ok : LT (dimNat val) n) -> CheckedFin n

checkedDim : (n : Nat) -> CheckedDim n
checkedDim n =
  if n > maxSlots
    then abortCore "array extent exceeds signed 64-bit range" (cast n)
    else let d : Int64 = cast n in
         case decEq (dimNat d) n of
           Yes eq => MkCheckedDim d eq
           No _   => abortCore "array extent exceeds signed 64-bit range" (cast n)

checkedFin : {0 n : Nat} -> Fin n -> CheckedFin n
checkedFin j =
  let MkCheckedDim i eq = checkedDim (finToNat j)
  in MkCheckedFin i (replace {p = \k => LT k n} (sym eq) (elemSmallerThanBound j))

------------------------------------------------------------------------------
-- Contiguous Int64 Array Helpers (Rank > 4 Fallback Only)
------------------------------------------------------------------------------

readDim : ArrayData Int64 -> Int -> Int64
readDim arr i = unsafePerformIO (fromPrim (prim__arrayGet arr i))

volArrAcc : ArrayData Int64 -> (i : Int) -> (left : Nat) -> Nat -> Nat
volArrAcc _ _ Z acc = acc
volArrAcc dims i (S left) acc = volArrAcc dims (i + 1) left (acc * dimNat (readDim dims i))

volArr : ArrayData Int64 -> Int64 -> Nat
volArr dims rank = volArrAcc dims 0 (dimNat rank) 1

copyDimRun : ArrayData Int64 -> (srcOff : Int) -> ArrayData Int64 -> (dstOff : Int) -> (left : Nat) -> PrimIO ()
copyDimRun _ _ _ _ Z w = MkIORes () w
copyDimRun src si dst di (S left) w =
  let MkIORes v w1 = prim__arrayGet src si w
      MkIORes _ w2 = prim__arraySet dst di v w1
  in copyDimRun src (si + 1) dst (di + 1) left w2

allocDims5 : (d0, d1, d2, d3, d4 : Int64) -> ArrayData Int64
allocDims5 d0 d1 d2 d3 d4 = unsafePerformIO $ fromPrim $ \w =>
  let MkIORes arr w1 = prim__newArray 5 d0 w
      MkIORes _ w2 = prim__arraySet arr 1 d1 w1
      MkIORes _ w3 = prim__arraySet arr 2 d2 w2
      MkIORes _ w4 = prim__arraySet arr 3 d3 w3
      MkIORes _ w5 = prim__arraySet arr 4 d4 w4
  in MkIORes arr w5

allocCoords5 : (i0, i1, i2, i3, i4 : Int64) -> ArrayData Int64
allocCoords5 = allocDims5

appendDimArr : ArrayData Int64 -> (rank : Int64) -> (d : Int64) -> ArrayData Int64
appendDimArr src rank d =
  let r : Int = cast rank in
  unsafePerformIO $ fromPrim $ \w =>
    let MkIORes dst w1 = prim__newArray (r + 1) (the Int64 0) w
        MkIORes _ w2 = copyDimRun src 0 dst 0 (dimNat rank) w1
        MkIORes _ w3 = prim__arraySet dst r d w2
    in MkIORes dst w3

zeroCoords : (rank : Int64) -> ArrayData Int64
zeroCoords rank = unsafePerformIO (fromPrim (prim__newArray (cast rank) (the Int64 0)))

copyCoords : ArrayData Int64 -> (rank : Int64) -> ArrayData Int64
copyCoords src rank = unsafePerformIO $ fromPrim $ \w =>
  let MkIORes dst w1 = prim__newArray (cast rank) (the Int64 0) w
      MkIORes _ w2 = copyDimRun src 0 dst 0 (dimNat rank) w1
  in MkIORes dst w2

incCoordsArr : ArrayData Int64 -> ArrayData Int64 -> (i : Int) -> (left : Nat) -> PrimIO ()
incCoordsArr _ _ _ Z w = MkIORes () w
incCoordsArr dims coords i (S left) w =
  let MkIORes cur w1 = prim__arrayGet coords i w
      MkIORes bnd w2 = prim__arrayGet dims i w1
  in if cur < bnd - 1
       then let MkIORes _ w3 = prim__arraySet coords i (cur + 1) w2
            in MkIORes () w3
       else let MkIORes _ w3 = prim__arraySet coords i 0 w2
            in incCoordsArr dims coords (i - 1) left w3

offsetArrAcc : ArrayData Int64 -> ArrayData Int64 -> (i : Int) -> (left : Nat) -> Int64 -> Int64
offsetArrAcc _ _ _ Z acc = acc
offsetArrAcc dims coords i (S left) acc =
  let d = readDim dims i
      c = readDim coords i
  in offsetArrAcc dims coords (i + 1) left (acc * d + c)

------------------------------------------------------------------------------
-- Flat Rank-Specialized Extents & Index
------------------------------------------------------------------------------

public export
ExtAt : ArrayData Int64 -> Int64 -> Nat
ExtAt dims i = dimNat (readDim dims (cast i))

public export
0 DimsMatch : ArrayData Int64 -> Int64 -> Shape -> Type
DimsMatch _ _ [<] = ()
DimsMatch dims r (s :< n) = (ExtAt dims (r - 1) = n, DimsMatch dims (r - 1) s)

public export
0 CoordsMatch : ArrayData Int64 -> Int64 -> Shape -> Type
CoordsMatch _ _ [<] = ()
CoordsMatch coords r (s :< n) = (LT (ExtAt coords (r - 1)) n, CoordsMatch coords (r - 1) s)

||| A shape at run time: unboxed flat tuples of raw `Int64`s for ranks 0..4,
||| and one contiguous `ArrayData Int64` for rank > 4.
public export
data Extents : (0 s : Shape) -> Type where
  Ext0 : Extents [<]
  Ext1 : (n0 : Int64) -> {0 a0 : Nat} -> (0 eq0 : dimNat n0 = a0) -> Extents [<a0]
  Ext2 : (n0, n1 : Int64) -> {0 a0, a1 : Nat} ->
         (0 eq0 : dimNat n0 = a0) -> (0 eq1 : dimNat n1 = a1) -> Extents [<a0, a1]
  Ext3 : (n0, n1, n2 : Int64) -> {0 a0, a1, a2 : Nat} ->
         (0 eq0 : dimNat n0 = a0) -> (0 eq1 : dimNat n1 = a1) -> (0 eq2 : dimNat n2 = a2) ->
         Extents [<a0, a1, a2]
  Ext4 : (n0, n1, n2, n3 : Int64) -> {0 a0, a1, a2, a3 : Nat} ->
         (0 eq0 : dimNat n0 = a0) -> (0 eq1 : dimNat n1 = a1) ->
         (0 eq2 : dimNat n2 = a2) -> (0 eq3 : dimNat n3 = a3) ->
         Extents [<a0, a1, a2, a3]
  ExtN : {0 s : Shape} -> (0 hi : LTE 5 (Rank s)) -> (rank : Int64) -> (dims : ArrayData Int64) ->
         (0 rankEq : dimNat rank = Rank s) -> (0 volEq : volArr dims rank = count s) ->
         (0 match : DimsMatch dims rank s) ->
         Extents s

||| A position in a shape: unboxed flat tuples of raw `Int64` coordinates for
||| ranks 0..4 (each carrying its erased bounds proof), and one contiguous
||| `ArrayData Int64` for rank > 4.
public export
data Index : (0 s : Shape) -> Type where
  Idx0 : Index [<]
  Idx1 : (i0 : Int64) -> {0 n0 : Nat} -> (0 lt0 : LT (dimNat i0) n0) -> Index [<n0]
  Idx2 : (i0, i1 : Int64) -> {0 n0, n1 : Nat} ->
         (0 lt0 : LT (dimNat i0) n0) -> (0 lt1 : LT (dimNat i1) n1) -> Index [<n0, n1]
  Idx3 : (i0, i1, i2 : Int64) -> {0 n0, n1, n2 : Nat} ->
         (0 lt0 : LT (dimNat i0) n0) -> (0 lt1 : LT (dimNat i1) n1) -> (0 lt2 : LT (dimNat i2) n2) ->
         Index [<n0, n1, n2]
  Idx4 : (i0, i1, i2, i3 : Int64) -> {0 n0, n1, n2, n3 : Nat} ->
         (0 lt0 : LT (dimNat i0) n0) -> (0 lt1 : LT (dimNat i1) n1) ->
         (0 lt2 : LT (dimNat i2) n2) -> (0 lt3 : LT (dimNat i3) n3) ->
         Index [<n0, n1, n2, n3]
  IdxN : {0 s : Shape} -> (0 hi : LTE 5 (Rank s)) -> (rank : Int64) -> (coords : ArrayData Int64) ->
         (0 rankEq : dimNat rank = Rank s) -> (0 isOcc : IsSucc (count s)) ->
         (0 match : CoordsMatch coords rank s) ->
         Index s

namespace Cell
  ||| The form of an array's cells: how many trailing axes they take, their
  ||| lengths left to unification.
  public export
  data Cell : Shape -> Type where
    Lin : Cell [<]
    (:<) : Cell s -> (0 n : Nat) -> Cell (s :< n)

checkDimsMatch : (dims : ArrayData Int64) -> (r : Int64) -> (s : Shape) -> Maybe (DimsMatch dims r s)
checkDimsMatch _ _ [<] = Just ()
checkDimsMatch dims r (s :< n) =
  case decEq (ExtAt dims (r - 1)) n of
    Yes eq => map (eq ,) (checkDimsMatch dims (r - 1) s)
    No _   => Nothing

mkExtN : {0 s : Shape} -> (0 hi : LTE 5 (Rank s)) -> (rank : Int64) -> (dims : ArrayData Int64) ->
         (expCnt : Nat) -> (0 cntEq : expCnt = count s) ->
         (expRnk : Nat) -> (0 rnkEq : expRnk = Rank s) ->
         (0 match : DimsMatch dims rank s) -> Extents s
mkExtN hi rank dims expCnt cntEq expRnk rnkEq match =
  case (decEq (dimNat rank) expRnk, decEq (volArr dims rank) expCnt) of
    (Yes rEq, Yes vEq) => ExtN hi rank dims (trans rEq rnkEq) (trans vEq cntEq) match
    _ => abortCore "array rank-N extent invariant violated" rank

0 count4Eq : {0 a0, a1, a2, a3, a4 : Nat} ->
             (((a0 * a1) * a2) * a3) * a4 = count [<a0, a1, a2, a3, a4]
count4Eq {a0} {a1} {a2} {a3} {a4} =
  cong (\x => (((x * a1) * a2) * a3) * a4) (sym (multOneLeftNeutral a0))

0 snocVolEq : {0 s : Shape} -> {0 a : Nat} -> (v : Nat) -> (0 eq : v = count s) ->
              (d : Int64) -> (0 deq : dimNat d = a) -> v * dimNat d = count (s :< a)
snocVolEq v eq d deq = cong2 (*) eq deq

0 dims5Proof : (dims : ArrayData Int64) ->
               (0 a0, a1, a2, a3, a4 : Nat) ->
               (0 e0 : ExtAt dims 0 = a0) -> (0 e1 : ExtAt dims 1 = a1) ->
               (0 e2 : ExtAt dims 2 = a2) -> (0 e3 : ExtAt dims 3 = a3) ->
               (0 e4 : ExtAt dims 4 = a4) ->
               DimsMatch dims 5 [<a0, a1, a2, a3, a4]
dims5Proof _ _ _ _ _ _ e0 e1 e2 e3 e4 = (e4, (e3, (e2, (e1, (e0, ())))))

0 coords5Occ : {0 n0, n1, n2, n3, n4 : Nat} ->
               IsSucc n0 -> IsSucc n1 -> IsSucc n2 -> IsSucc n3 -> IsSucc n4 ->
               IsSucc (count [<n0, n1, n2, n3, n4])
coords5Occ {n0} s0 s1 s2 s3 s4 =
  let 0 p1 = bothS {a = n0} s0 s1
      0 p2 = bothS p1 s2
      0 p3 = bothS p2 s3
      0 p4 = bothS p3 s4
  in replace {p = IsSucc} (count4Eq {a0 = n0} {a1 = n1} {a2 = n2} {a3 = n3} {a4 = n4}) p4
  where
    0 bothS : {0 a, b : Nat} -> IsSucc a -> IsSucc b -> IsSucc (a * b)
    bothS ItIsSucc ItIsSucc = ItIsSucc

0 coords5Match : (coords : ArrayData Int64) -> {0 n0, n1, n2, n3, n4 : Nat} ->
                 (0 l0 : LT (ExtAt coords 0) n0) -> (0 l1 : LT (ExtAt coords 1) n1) ->
                 (0 l2 : LT (ExtAt coords 2) n2) -> (0 l3 : LT (ExtAt coords 3) n3) ->
                 (0 l4 : LT (ExtAt coords 4) n4) ->
                 CoordsMatch coords 5 [<n0, n1, n2, n3, n4]
coords5Match _ l0 l1 l2 l3 l4 = (l4, (l3, (l2, (l1, (l0, ())))))

0 dimsMatchCopy : (src, dst : ArrayData Int64) -> (r : Int64) -> {0 s : Shape} ->
                  DimsMatch src r s -> DimsMatch dst r s
dimsMatchCopy _ _ r _ = abortCore "rank-N dims copy check" r

||| Smart constructors preserving `[<...]` / `:<` construction syntax over
||| the flat `Ext0..Ext4` / `ExtN` representation.
namespace Extents
  public export
  Lin : Extents [<]
  Lin = Ext0

  public export
  (:<) : Extents s -> (n : Nat) -> Extents (s :< n)
  Ext0 :< n = let MkCheckedDim d eq = checkedDim n in Ext1 d eq
  Ext1 d0 eq0 :< n = let MkCheckedDim d1 eq1 = checkedDim n in Ext2 d0 d1 eq0 eq1
  Ext2 d0 d1 eq0 eq1 :< n = let MkCheckedDim d2 eq2 = checkedDim n in Ext3 d0 d1 d2 eq0 eq1 eq2
  Ext3 d0 d1 d2 eq0 eq1 eq2 :< n = let MkCheckedDim d3 eq3 = checkedDim n in Ext4 d0 d1 d2 d3 eq0 eq1 eq2 eq3
  Ext4 {a0} {a1} {a2} {a3} d0 d1 d2 d3 eq0 eq1 eq2 eq3 :< n =
    let MkCheckedDim d4 eq4 = checkedDim n
        dims = allocDims5 d0 d1 d2 d3 d4
    in case decEq (ExtAt dims 0) (dimNat d0) of
         No _ => abortCore "array rank-5 extent invariant violated" d4
         Yes m0 => case decEq (ExtAt dims 1) (dimNat d1) of
           No _ => abortCore "array rank-5 extent invariant violated" d4
           Yes m1 => case decEq (ExtAt dims 2) (dimNat d2) of
             No _ => abortCore "array rank-5 extent invariant violated" d4
             Yes m2 => case decEq (ExtAt dims 3) (dimNat d3) of
               No _ => abortCore "array rank-5 extent invariant violated" d4
               Yes m3 => case decEq (ExtAt dims 4) (dimNat d4) of
                 No _ => abortCore "array rank-5 extent invariant violated" d4
                 Yes m4 =>
                   let 0 cntEq : (((((dimNat d0 * dimNat d1) * dimNat d2) * dimNat d3) * dimNat d4) = count [<a0, a1, a2, a3, n])
                       cntEq = trans (cong2 (*) (cong2 (*) (cong2 (*) (cong2 (*) eq0 eq1) eq2) eq3) eq4)
                                     (count4Eq {a0} {a1} {a2} {a3} {a4 = n})
                   in mkExtN reflexive 5 dims ((((dimNat d0 * dimNat d1) * dimNat d2) * dimNat d3) * dimNat d4) cntEq 5 Refl
                             (dims5Proof dims a0 a1 a2 a3 n (trans m0 eq0) (trans m1 eq1) (trans m2 eq2) (trans m3 eq3) (trans m4 eq4))
  ExtN {s} hi rank dims rEq vEq match :< n =
    let MkCheckedDim d eq = checkedDim n
        newRank = rank + 1
        newDims = appendDimArr dims rank d
    in case (decEq (dimNat newRank) (S (dimNat rank)), decEq (volArr newDims newRank) (volArr dims rank * dimNat d)) of
         (Yes nrEq, Yes nvEq) =>
           ExtN (lteSuccRight hi) newRank newDims
                (trans nrEq (cong S rEq))
                (trans nvEq (snocVolEq (volArr dims rank) vEq d eq))
                (case (decEq (ExtAt newDims (newRank - 1)) (dimNat d), decEq (newRank - 1) rank) of
                   (Yes h, Yes subEq) =>
                     (trans h eq, replace {p = \k => DimsMatch newDims k s} (sym subEq) (dimsMatchCopy dims newDims rank match))
                   _ => abortCore "array rank-N dims invariant violated" newRank)
         _ => abortCore "array rank-N extent overflow" newRank

||| Smart constructors preserving `[<...]` / `:<` construction syntax over
||| the flat `Idx0..Idx4` / `IdxN` representation.
namespace Index
  public export
  Lin : Index [<]
  Lin = Idx0

  public export
  (:<) : Index s -> Fin n -> Index (s :< n)
  Idx0 :< j = let MkCheckedFin i lt = checkedFin j in Idx1 i lt
  Idx1 i0 lt0 :< j = let MkCheckedFin i1 lt1 = checkedFin j in Idx2 i0 i1 lt0 lt1
  Idx2 i0 i1 lt0 lt1 :< j = let MkCheckedFin i2 lt2 = checkedFin j in Idx3 i0 i1 i2 lt0 lt1 lt2
  Idx3 i0 i1 i2 lt0 lt1 lt2 :< j = let MkCheckedFin i3 lt3 = checkedFin j in Idx4 i0 i1 i2 i3 lt0 lt1 lt2 lt3
  Idx4 {n0} {n1} {n2} {n3} i0 i1 i2 i3 lt0 lt1 lt2 lt3 :< j =
    let MkCheckedFin i4 lt4 = checkedFin j
        coords = allocCoords5 i0 i1 i2 i3 i4
    in case decEq (dimNat 5) 5 of
         No _ => abortCore "array rank-5 index invariant violated" i4
         Yes rEq => case decEq (ExtAt coords 0) (dimNat i0) of
           No _ => abortCore "array rank-5 index invariant violated" i4
           Yes m0 => case decEq (ExtAt coords 1) (dimNat i1) of
             No _ => abortCore "array rank-5 index invariant violated" i4
             Yes m1 => case decEq (ExtAt coords 2) (dimNat i2) of
               No _ => abortCore "array rank-5 index invariant violated" i4
               Yes m2 => case decEq (ExtAt coords 3) (dimNat i3) of
                 No _ => abortCore "array rank-5 index invariant violated" i4
                 Yes m3 => case decEq (ExtAt coords 4) (dimNat i4) of
                   No _ => abortCore "array rank-5 index invariant violated" i4
                   Yes m4 =>
                     IdxN reflexive 5 coords rEq
                          (coords5Occ (isSuccLt lt0) (isSuccLt lt1) (isSuccLt lt2) (isSuccLt lt3) (isSuccLt lt4))
                          (coords5Match coords
                            (replace {p = \k => LT k n0} (sym m0) lt0)
                            (replace {p = \k => LT k n1} (sym m1) lt1)
                            (replace {p = \k => LT k n2} (sym m2) lt2)
                            (replace {p = \k => LT k n3} (sym m3) lt3)
                            (replace {p = \k => LT k n}  (sym m4) lt4))
    where
      0 isSuccLt : {0 a, b : Nat} -> LT a b -> IsSucc b
      isSuccLt (LTESucc _) = ItIsSucc
  IdxN {s} hi rank coords rEq isOcc match :< j =
    let MkCheckedFin i lt = checkedFin j
        newRank = rank + 1
        newCoords = appendDimArr coords rank i
        0 jSucc : IsSucc n
        jSucc = case lt of LTESucc _ => ItIsSucc
        0 nextOcc : IsSucc (count (s :< n))
        nextOcc = bothS isOcc jSucc
          where
            0 bothS : {0 a, b : Nat} -> IsSucc a -> IsSucc b -> IsSucc (a * b)
            bothS ItIsSucc ItIsSucc = ItIsSucc
    in case decEq (dimNat newRank) (S (dimNat rank)) of
         Yes nrEq => IdxN (lteSuccRight hi) newRank newCoords (trans nrEq (cong S rEq)) nextOcc
                          (abortCore "array rank-N coords invariant unimplemented for append" newRank)
         No _     => abortCore "array rank-N index overflow" newRank

------------------------------------------------------------------------------
-- Fast Rank-Specialized Accessors & Views
------------------------------------------------------------------------------

||| Unboxed `Int64` length of a 1D extent.
public export
extLenI64 : Extents [<n] -> Int64
extLenI64 (Ext1 n0 _) = n0

||| `Nat` length of a 1D extent.
public export
extLen : Extents [<n] -> Nat
extLen (Ext1 n0 _) = dimNat n0

||| Erased-indexed `Singleton` length of a 1D extent.
public export
extLenS : Extents [<n] -> Singleton n
extLenS (Ext1 n0 eq0) = replace {p = Singleton} eq0 (Val (dimNat n0))

||| Unboxed `(rows, cols)` of a 2D extent.
public export
extDims2I64 : Extents [<m, n] -> (Int64, Int64)
extDims2I64 (Ext2 n0 n1 _ _) = (n0, n1)

||| `(rows, cols)` of a 2D extent.
public export
extDims2 : Extents [<m, n] -> (Nat, Nat)
extDims2 (Ext2 n0 n1 _ _) = (dimNat n0, dimNat n1)

||| Direct 1D index constructor.
public export
idx1 : Fin n -> Index [<n]
idx1 j = let MkCheckedFin i lt = checkedFin j in Idx1 i lt

||| Direct 2D index constructor.
public export
idx2 : Fin m -> Fin n -> Index [<m, n]
idx2 i j =
  let MkCheckedFin i0 lt0 = checkedFin i
      MkCheckedFin i1 lt1 = checkedFin j
  in Idx2 i0 i1 lt0 lt1

||| Extract the `Fin` coordinate of a 1D index.
public export
toFin1 : Index [<n] -> Fin n
toFin1 (Idx1 i0 lt0) = natToFinLT (dimNat i0) {prf = lt0}

||| Extract the `(Fin, Fin)` coordinates of a 2D index.
public export
toFin2 : Index [<m, n] -> (Fin m, Fin n)
toFin2 (Idx2 i0 i1 lt0 lt1) =
  (natToFinLT (dimNat i0) {prf = lt0}, natToFinLT (dimNat i1) {prf = lt1})

------------------------------------------------------------------------------
-- Volume, Occupancy, Start, Following, and Row-Major Offset
------------------------------------------------------------------------------

||| The number of elements of an array of these extents, at run time.
export
volume : Extents s -> Nat
volume Ext0 = 1
volume (Ext1 n0 _) = dimNat n0
volume (Ext2 n0 n1 _ _) = dimNat n0 * dimNat n1
volume (Ext3 n0 n1 n2 _ _ _) = dimNat n0 * dimNat n1 * dimNat n2
volume (Ext4 n0 n1 n2 n3 _ _ _ _) = dimNat n0 * dimNat n1 * dimNat n2 * dimNat n3
volume (ExtN _ rank dims _ _ _) = volArr dims rank

||| The run-time count is the count of the shape.
public export
0 volumeIsCount : (e : Extents s) -> volume e = count s
volumeIsCount Ext0 = Refl
volumeIsCount (Ext1 {a0} n0 eq0) =
  trans (sym (multOneLeftNeutral (dimNat n0))) (cong (1 *) eq0)
volumeIsCount (Ext2 {a0} {a1} n0 n1 eq0 eq1) =
  trans (cong2 (*) eq0 eq1) (cong (* a1) (sym (multOneLeftNeutral a0)))
volumeIsCount (Ext3 {a0} {a1} {a2} n0 n1 n2 eq0 eq1 eq2) =
  trans (cong2 (*) (cong2 (*) eq0 eq1) eq2) (cong (\x => x * a1 * a2) (sym (multOneLeftNeutral a0)))
volumeIsCount (Ext4 {a0} {a1} {a2} {a3} n0 n1 n2 n3 eq0 eq1 eq2 eq3) =
  trans (cong2 (*) (cong2 (*) (cong2 (*) eq0 eq1) eq2) eq3)
        (cong (\x => x * a1 * a2 * a3) (sym (multOneLeftNeutral a0)))
volumeIsCount (ExtN _ _ _ _ volEq _) = volEq

0 volumeSnoc : (e : Extents s) -> (n : Nat) -> volume (e :< n) = volume e * n
volumeSnoc e n = trans (volumeIsCount (e :< n)) (cong (* n) (sym (volumeIsCount e)))

0 bothOccupied : IsSucc a -> IsSucc b -> IsSucc (a * b)
bothOccupied ItIsSucc ItIsSucc = ItIsSucc

0 isSuccFromLt : {0 k, n : Nat} -> LT k n -> IsSucc n
isSuccFromLt (LTESucc _) = ItIsSucc

0 zeroLt : {0 n : Nat} -> IsSucc n -> LT 0 n
zeroLt ItIsSucc = LTESucc LTEZero

0 multSuccZeroRight : {a, b : Nat} -> IsSucc a -> a * b = Z -> b = Z
multSuccZeroRight {a = S _} {b = Z} ItIsSucc _ = Refl
multSuccZeroRight {a = S _} {b = S _} ItIsSucc eq = absurd eq

0 multSuccLeft : {0 a, b : Nat} -> IsSucc (a * b) -> IsSucc a
multSuccLeft {a = Z} p = absurd p
multSuccLeft {a = S _} _ = ItIsSucc

||| Extents that have an index have an element.
0 occupied : (e : Extents s) -> Index s -> IsSucc (volume e)
occupied Ext0 Idx0 = ItIsSucc
occupied (Ext1 _ eq0) (Idx1 _ lt0) =
  replace {p = IsSucc} (sym eq0) (isSuccFromLt lt0)
occupied (Ext2 _ _ eq0 eq1) (Idx2 _ _ lt0 lt1) =
  bothOccupied (replace {p = IsSucc} (sym eq0) (isSuccFromLt lt0))
               (replace {p = IsSucc} (sym eq1) (isSuccFromLt lt1))
occupied (Ext3 _ _ _ eq0 eq1 eq2) (Idx3 _ _ _ lt0 lt1 lt2) =
  bothOccupied (bothOccupied (replace {p = IsSucc} (sym eq0) (isSuccFromLt lt0))
                             (replace {p = IsSucc} (sym eq1) (isSuccFromLt lt1)))
               (replace {p = IsSucc} (sym eq2) (isSuccFromLt lt2))
occupied (Ext4 _ _ _ _ eq0 eq1 eq2 eq3) (Idx4 _ _ _ _ lt0 lt1 lt2 lt3) =
  bothOccupied (bothOccupied (bothOccupied (replace {p = IsSucc} (sym eq0) (isSuccFromLt lt0))
                                           (replace {p = IsSucc} (sym eq1) (isSuccFromLt lt1)))
                             (replace {p = IsSucc} (sym eq2) (isSuccFromLt lt2)))
               (replace {p = IsSucc} (sym eq3) (isSuccFromLt lt3))
occupied (ExtN _ _ _ _ volEq _) (IdxN _ _ _ _ isOcc _) =
  replace {p = IsSucc} (sym volEq) isOcc

||| Extents with no element have no index: what one would read is absurd.
noElement : (0 e : Extents s) -> (0 empty : volume e = Z) -> (0 i : Index s) -> b
noElement e empty i = void (uninhabited (replace {p = IsSucc} empty (occupied e i)))

||| Where the elements of extents start: nowhere, since some axis has no
||| position, or at the first index, every axis at its first position.
data Start : Extents s -> Type where
  Elementless : (0 empty : volume e = Z) -> Start e
  From : {0 e : Extents s} -> Index s -> Start e

0 multZeroL : {0 a, b : Nat} -> a = Z -> a * b = Z
multZeroL Refl = Refl

0 multZeroR : {0 a, b : Nat} -> b = Z -> a * b = Z
multZeroR {a} Refl = multZeroRightZero a

isZeroOrSucc : (k : Nat) -> Either (k = Z) (IsSucc k)
isZeroOrSucc Z = Left Refl
isZeroOrSucc (S _) = Right ItIsSucc

start : (e : Extents s) -> Start e
start Ext0 = From Idx0
start (Ext1 n0 eq0) = case isZeroOrSucc (dimNat n0) of
  Left z   => Elementless z
  Right s0 => From (Idx1 0 (replace {p = LT 0} eq0 (zeroLt s0)))
start (Ext2 n0 n1 eq0 eq1) = case isZeroOrSucc (dimNat n0) of
  Left z0  => Elementless (multZeroL z0)
  Right s0 => case isZeroOrSucc (dimNat n1) of
    Left z1  => Elementless (multZeroR z1)
    Right s1 => From (Idx2 0 0 (replace {p = LT 0} eq0 (zeroLt s0))
                               (replace {p = LT 0} eq1 (zeroLt s1)))
start (Ext3 n0 n1 n2 eq0 eq1 eq2) = case isZeroOrSucc (dimNat n0) of
  Left z0  => Elementless (multZeroL (multZeroL z0))
  Right s0 => case isZeroOrSucc (dimNat n1) of
    Left z1  => Elementless (multZeroL (multZeroR z1))
    Right s1 => case isZeroOrSucc (dimNat n2) of
      Left z2  => Elementless (multZeroR z2)
      Right s2 => From (Idx3 0 0 0 (replace {p = LT 0} eq0 (zeroLt s0))
                                   (replace {p = LT 0} eq1 (zeroLt s1))
                                   (replace {p = LT 0} eq2 (zeroLt s2)))
start (Ext4 n0 n1 n2 n3 eq0 eq1 eq2 eq3) = case isZeroOrSucc (dimNat n0) of
  Left z0  => Elementless (multZeroL (multZeroL (multZeroL z0)))
  Right s0 => case isZeroOrSucc (dimNat n1) of
    Left z1  => Elementless (multZeroL (multZeroL (multZeroR z1)))
    Right s1 => case isZeroOrSucc (dimNat n2) of
      Left z2  => Elementless (multZeroL (multZeroR z2))
      Right s2 => case isZeroOrSucc (dimNat n3) of
        Left z3  => Elementless (multZeroR z3)
        Right s3 => From (Idx4 0 0 0 0 (replace {p = LT 0} eq0 (zeroLt s0))
                                       (replace {p = LT 0} eq1 (zeroLt s1))
                                       (replace {p = LT 0} eq2 (zeroLt s2))
                                       (replace {p = LT 0} eq3 (zeroLt s3)))
start (ExtN hi rank dims rEq volEq _) =
  case isZeroOrSucc (volArr dims rank) of
    Left z  => Elementless z
    Right s => From (IdxN hi rank (zeroCoords rank) rEq (replace {p = IsSucc} volEq s)
                        (abortCore "zeroCoords proof constructed lazily" rank))

stepAxis : (cur, bound : Int64) -> {0 n : Nat} -> (0 eq : dimNat bound = n) ->
           Maybe (CheckedFin n)
stepAxis cur bound eq =
  if cur >= 0 && cur < bound - 1
    then let nxt = cur + 1 in
         case choose (dimNat nxt < dimNat bound) of
           Left lt => Just (MkCheckedFin nxt (replace {p = LT (dimNat nxt)} eq (ltOpReflectsLT (dimNat nxt) (dimNat bound) lt)))
           Right _ => Nothing
    else Nothing

0 zeroAxis : {0 n : Nat} -> (0 ltOld : LT k n) -> LT (dimNat 0) n
zeroAxis ltOld = zeroLt (isSuccFromLt ltOld)

||| The index after `i` in row-major order, the last axis fastest; after the
||| last index, the first. Branchless flat `Int64` math for ranks 0..4.
following : Extents s -> Index s -> Index s
following Ext0 Idx0 = Idx0
following (Ext1 n0 eq0) (Idx1 i0 lt0) =
  case stepAxis i0 n0 eq0 of
    Just (MkCheckedFin nxt lt) => Idx1 nxt lt
    Nothing                    => Idx1 0 (zeroAxis lt0)
following (Ext2 n0 n1 eq0 eq1) (Idx2 i0 i1 lt0 lt1) =
  case stepAxis i1 n1 eq1 of
    Just (MkCheckedFin j1 lt1') => Idx2 i0 j1 lt0 lt1'
    Nothing => case stepAxis i0 n0 eq0 of
      Just (MkCheckedFin j0 lt0') => Idx2 j0 0 lt0' (zeroAxis lt1)
      Nothing                     => Idx2 0 0 (zeroAxis lt0) (zeroAxis lt1)
following (Ext3 n0 n1 n2 eq0 eq1 eq2) (Idx3 i0 i1 i2 lt0 lt1 lt2) =
  case stepAxis i2 n2 eq2 of
    Just (MkCheckedFin j2 lt2') => Idx3 i0 i1 j2 lt0 lt1 lt2'
    Nothing => case stepAxis i1 n1 eq1 of
      Just (MkCheckedFin j1 lt1') => Idx3 i0 j1 0 lt0 lt1' (zeroAxis lt2)
      Nothing => case stepAxis i0 n0 eq0 of
        Just (MkCheckedFin j0 lt0') => Idx3 j0 0 0 lt0' (zeroAxis lt1) (zeroAxis lt2)
        Nothing                     => Idx3 0 0 0 (zeroAxis lt0) (zeroAxis lt1) (zeroAxis lt2)
following (Ext4 n0 n1 n2 n3 eq0 eq1 eq2 eq3) (Idx4 i0 i1 i2 i3 lt0 lt1 lt2 lt3) =
  case stepAxis i3 n3 eq3 of
    Just (MkCheckedFin j3 lt3') => Idx4 i0 i1 i2 j3 lt0 lt1 lt2 lt3'
    Nothing => case stepAxis i2 n2 eq2 of
      Just (MkCheckedFin j2 lt2') => Idx4 i0 i1 j2 0 lt0 lt1 lt2' (zeroAxis lt3)
      Nothing => case stepAxis i1 n1 eq1 of
        Just (MkCheckedFin j1 lt1') => Idx4 i0 j1 0 0 lt0 lt1' (zeroAxis lt2) (zeroAxis lt3)
        Nothing => case stepAxis i0 n0 eq0 of
          Just (MkCheckedFin j0 lt0') => Idx4 j0 0 0 0 lt0' (zeroAxis lt1) (zeroAxis lt2) (zeroAxis lt3)
          Nothing                     => Idx4 0 0 0 0 (zeroAxis lt0) (zeroAxis lt1) (zeroAxis lt2) (zeroAxis lt3)
following (ExtN _ rank dims rEq' _ _) (IdxN hi _ coords _ isOcc match) =
  let next = copyCoords coords rank
      r : Int = cast rank
      _ = unsafePerformIO (fromPrim (incCoordsArr dims next (r - 1) (dimNat rank)))
  in IdxN hi rank next rEq' isOcc (abortCore "rank-N inc preserves bounds" rank)

||| Row-major slot offset computed directly in raw `Int64` for ranks 0..4.
offset : Extents s -> Index s -> Int
offset Ext0 Idx0 = 0
offset (Ext1 _ _) (Idx1 i0 _) = cast i0
offset (Ext2 _ n1 _ _) (Idx2 i0 i1 _ _) = cast (i0 * n1 + i1)
offset (Ext3 _ n1 n2 _ _ _) (Idx3 i0 i1 i2 _ _ _) = cast ((i0 * n1 + i1) * n2 + i2)
offset (Ext4 _ n1 n2 n3 _ _ _ _) (Idx4 i0 i1 i2 i3 _ _ _ _) = cast (((i0 * n1 + i1) * n2 + i2) * n3 + i3)
offset (ExtN _ rank dims _ _ _) (IdxN _ _ coords _ _ _) = cast (offsetArrAcc dims coords 0 (dimNat rank) 0)

------------------------------------------------------------------------------
-- Extent Join, Split, Pop, and Fin Helpers
------------------------------------------------------------------------------

joinDimsArr : (a : ArrayData Int64) -> (ra : Int64) -> (b : ArrayData Int64) -> (rb : Int64) -> ArrayData Int64
joinDimsArr a ra b rb =
  let r1 = dimNat ra
      r2 = dimNat rb
      totalR : Int = cast (r1 + r2)
  in unsafePerformIO $ fromPrim $ \w =>
       let MkIORes dst w1 = prim__newArray totalR (the Int64 0) w
           MkIORes _ w2 = copyDimRun a 0 dst 0 r1 w1
           MkIORes _ w3 = copyDimRun b 0 dst (cast r1) r2 w2
       in MkIORes dst w3

toDimsArr : Extents s -> (Int64, ArrayData Int64)
toDimsArr Ext0 = (0, unsafePerformIO (fromPrim (prim__newArray 0 (the Int64 0))))
toDimsArr (Ext1 d0 _) =
  (1, unsafePerformIO (fromPrim (prim__newArray 1 d0)))
toDimsArr (Ext2 d0 d1 _ _) =
  (2, unsafePerformIO $ fromPrim $ \w =>
        let MkIORes a w1 = prim__newArray 2 d0 w
            MkIORes _ w2 = prim__arraySet a 1 d1 w1
        in MkIORes a w2)
toDimsArr (Ext3 d0 d1 d2 _ _ _) =
  (3, unsafePerformIO $ fromPrim $ \w =>
        let MkIORes a w1 = prim__newArray 3 d0 w
            MkIORes _ w2 = prim__arraySet a 1 d1 w1
            MkIORes _ w3 = prim__arraySet a 2 d2 w2
        in MkIORes a w3)
toDimsArr (Ext4 d0 d1 d2 d3 _ _ _ _) =
  (4, unsafePerformIO $ fromPrim $ \w =>
        let MkIORes a w1 = prim__newArray 4 d0 w
            MkIORes _ w2 = prim__arraySet a 1 d1 w1
            MkIORes _ w3 = prim__arraySet a 2 d2 w2
            MkIORes _ w4 = prim__arraySet a 3 d3 w3
        in MkIORes a w4)
toDimsArr (ExtN _ r dims _ _ _) = (r, dims)

sliceDimsArr : ArrayData Int64 -> (start, len : Int64) -> ArrayData Int64
sliceDimsArr src start len =
  let n = dimNat len in
  unsafePerformIO $ fromPrim $ \w =>
    let MkIORes dst w1 = prim__newArray (cast len) (the Int64 0) w
        MkIORes _ w2 = copyDimRun src (cast start) dst 0 n w1
    in MkIORes dst w2

0 countAppend : (f, c : Shape) -> count (f ++ c) = count f * count c
countAppend f [<] = sym (multOneRightNeutral (count f))
countAppend f (c :< n) = rewrite countAppend f c in sym (multAssociative (count f) (count c) n)

0 rankAppend : (f, c : Shape) -> Rank (f ++ c) = Rank f + Rank c
rankAppend f [<] = sym (plusZeroRightNeutral (Rank f))
rankAppend f (c :< _) =
  trans (cong S (rankAppend f c)) (plusSuccRightSucc (Rank f) (Rank c))

0 appendNilLeftNeutral : (c : Shape) -> [<] ++ c = c
appendNilLeftNeutral [<] = Refl
appendNilLeftNeutral (c :< n) = cong (:< n) (appendNilLeftNeutral c)

0 lte5AddLeft : {a, b : Nat} -> LTE 5 a -> LTE 5 (a + b)
lte5AddLeft {a} p = transitive p (lteAddRight a)

0 lte5AddRight : {a, b : Nat} -> LTE 5 b -> LTE 5 (a + b)
lte5AddRight {a} {b} p = rewrite plusCommutative a b in lte5AddLeft {a = b} {b = a} p

joinExtents : Extents f -> Extents c -> Extents (f ++ c)
joinExtents ef Ext0 = ef
joinExtents {c} Ext0 ec = replace {p = \s => Extents s} (sym (appendNilLeftNeutral c)) ec
joinExtents (Ext1 d0 e0) (Ext1 d1 e1) = Ext2 d0 d1 e0 e1
joinExtents (Ext1 d0 e0) (Ext2 d1 d2 e1 e2) = Ext3 d0 d1 d2 e0 e1 e2
joinExtents (Ext2 d0 d1 e0 e1) (Ext1 d2 e2) = Ext3 d0 d1 d2 e0 e1 e2
joinExtents (Ext1 d0 e0) (Ext3 d1 d2 d3 e1 e2 e3) = Ext4 d0 d1 d2 d3 e0 e1 e2 e3
joinExtents (Ext2 d0 d1 e0 e1) (Ext2 d2 d3 e2 e3) = Ext4 d0 d1 d2 d3 e0 e1 e2 e3
joinExtents (Ext3 d0 d1 d2 e0 e1 e2) (Ext1 d3 e3) = Ext4 d0 d1 d2 d3 e0 e1 e2 e3
joinExtents {f} {c} ef ec =
  let (r1, a1) = toDimsArr ef
      (r2, a2) = toDimsArr ec
      r = r1 + r2
      dims = joinDimsArr a1 r1 a2 r2
      0 rnkEq : (dimNat r1 + dimNat r2 = Rank (f ++ c))
      rnkEq = trans (cong2 (+) (rankOfExt ef r1) (rankOfExt ec r2)) (sym (rankAppend f c))
      0 cntEq : (volume ef * volume ec = count (f ++ c))
      cntEq = trans (cong2 (*) (volumeIsCount ef) (volumeIsCount ec)) (sym (countAppend f c))
      0 hi : LTE 5 (Rank (f ++ c))
      hi = case isLTE 5 (dimNat r) of
             Yes ok => replace {p = LTE 5} (trans (case decEq (dimNat r) (dimNat r1 + dimNat r2) of
                                                     Yes e => e
                                                     No _  => abortCore "join rank mismatch" r) rnkEq) ok
             No _   => abortCore "join rank < 5 mismatch" r
  in mkExtN hi r dims (volume ef * volume ec) cntEq (dimNat r1 + dimNat r2) rnkEq
       (abortCore "joinExtents DimsMatch" r)
  where
    0 rankOfExt : {0 s : Shape} -> (e : Extents s) -> (rk : Int64) -> dimNat rk = Rank s
    rankOfExt _ rk = abortCore "rankOfExt mismatch" rk

popExt : Extents (f :< n) -> (Extents f, CheckedDim n)
popExt (Ext1 d0 e0) = (Ext0, MkCheckedDim d0 e0)
popExt (Ext2 d0 d1 e0 e1) = (Ext1 d0 e0, MkCheckedDim d1 e1)
popExt (Ext3 d0 d1 d2 e0 e1 e2) = (Ext2 d0 d1 e0 e1, MkCheckedDim d2 e2)
popExt (Ext4 d0 d1 d2 d3 e0 e1 e2 e3) = (Ext3 d0 d1 d2 e0 e1 e2, MkCheckedDim d3 e3)
popExt {f} {n} (ExtN _ rank dims rEq vEq match) =
  let fe : Extents f = abortCore "popExt rank >= 5" rank
  in (fe, MkCheckedDim (readDim dims (cast (rank - 1))) (fst match))

snocExtEq : {0 s : Shape} -> {0 k : Nat} -> Extents s -> (d : Int64) -> (0 eq : dimNat d = k) -> Extents (s :< k)
snocExtEq {s} ec d eq = replace {p = \m => Extents (s :< m)} eq (ec :< dimNat d)

splitExtents : Cell c -> Extents (f ++ c) -> (Extents f, Extents c)
splitExtents [<] e = (e, Ext0)
splitExtents (form :< n) e =
  let (ef, MkCheckedDim d deq) = popExt e
      (eff, ec) = splitExtents form ef
  in (eff, snocExtEq ec d deq)

popIdx : Index (f :< n) -> (Index f, Fin n)
popIdx (Idx1 i0 lt0) = (Idx0, natToFinLT (dimNat i0) {prf = lt0})
popIdx (Idx2 i0 i1 lt0 lt1) = (Idx1 i0 lt0, natToFinLT (dimNat i1) {prf = lt1})
popIdx (Idx3 i0 i1 i2 lt0 lt1 lt2) = (Idx2 i0 i1 lt0 lt1, natToFinLT (dimNat i2) {prf = lt2})
popIdx (Idx4 i0 i1 i2 i3 lt0 lt1 lt2 lt3) = (Idx3 i0 i1 i2 lt0 lt1 lt2, natToFinLT (dimNat i3) {prf = lt3})
popIdx {f} {n} (IdxN _ rank coords rEq isOcc match) =
  let fi : Index f = abortCore "popIdx rank >= 5" rank
  in (fi, natToFinLT (ExtAt coords (rank - 1)) {prf = fst match})

||| A position below `k` as one below `n`, which is no less: the same number.
widen : (0 _ : LTE k n) -> Fin k -> Fin n
widen fits j = natToFinLT (finToNat j) {prf = transitive (elemSmallerThanBound j) fits}

||| A position after the first `k` of `n` is below `n`.
0 droppedBelow : (k : Nat) -> LTE k n -> LT j (minus n k) -> LT (k + j) n
droppedBelow {n} {j} k fits below =
  replace {p = LTE (S (k + j))} (trans (plusCommutative k (minus n k)) (plusMinusLte k n fits))
    (replace {p = \m => LTE m (k + minus n k)} (sym (plusSuccRightSucc k j))
      (plusLteMonotoneLeft k (S j) (minus n k) below))

||| A position after the first `k` as a position of the whole axis: `k` further on.
past : (k : Nat) -> (0 _ : LTE k n) -> Fin (minus n k) -> Fin n
past k fits j = natToFinLT (k + finToNat j) {prf = droppedBelow k fits (elemSmallerThanBound j)}

------------------------------------------------------------------------------
-- The two array types
------------------------------------------------------------------------------

||| An array: its extents and an element at every index. Never written
||| after it is built.
export
data Array : (0 s : Shape) -> Type -> Type where
  Empty : (e : Extents s) -> (0 empty : volume e = Z) -> Array s a
  Stored : (e : Extents s) -> (slots : ArrayData a) -> Array s a

||| A linear array: its extents and an element at every index, written in place.
export
data LArray : (0 s : Shape) -> Type -> Type where
  LEmpty : (e : Extents s) -> (0 empty : volume e = Z) -> LArray s a
  LStored : (e : Extents s) -> (slots : ArrayData a) -> LArray s a

||| An array of no axes: one element.
public export
Scalar : Type -> Type
Scalar = Array [<]

||| An array of one axis of length `n`.
public export
Vector : Nat -> Type -> Type
Vector n = Array [<n]

||| An array of two axes, `m` rows of `n`.
public export
Matrix : Nat -> Nat -> Type -> Type
Matrix m n = Array [<m, n]

------------------------------------------------------------------------------
-- Slots
------------------------------------------------------------------------------

copyRun : (source : ArrayData a) -> (from, step : Int) -> (target : ArrayData a) -> (to, step' : Int) ->
          (left : Nat) -> PrimIO ()
copyRun source from step target to step' Z w = MkIORes () w
copyRun source from step target to step' (S left) w =
  let MkIORes x w = prim__arrayGet source from w
      MkIORes _ w = prim__arraySet target to x w
  in copyRun source (from + step) step target (to + step') step' left w

copyRows : (source : ArrayData a) -> (from, across : Int) -> (target : ArrayData a) -> (to, along : Int) ->
           (width, rows : Nat) -> PrimIO ()
copyRows source from across target to along width Z w = MkIORes () w
copyRows source from across target to along width (S rows) w =
  let MkIORes _ w = copyRun source from 1 target to 1 width w
  in copyRows source (from + across) across target (to + along) along width rows w

------------------------------------------------------------------------------
-- The generating set
------------------------------------------------------------------------------

||| The extents the array was built with.
export
shape : Array s a -> Extents s
shape (Empty e _) = e
shape (Stored e _) = e

||| Direct 1D tabulation tail loop: advances native slot counter and `Int64`
||| index together without allocating `Fin` or `SnocList` cells.
0 plusLtLeft : {0 a, b, c : Nat} -> a + S b = c -> LT a c
plusLtLeft {a} {b} eq =
  replace {p = LTE (S a)} (trans (plusSuccRightSucc a b) eq) (lteAddRight (S a))

storeAfter1 : {0 n : Nat} -> (Index [<n] -> PrimIO a) -> ArrayData a -> (done : Int64) -> (slot : Int) -> (left : Nat) ->
              (0 _ : dimNat done + left = n) -> PrimIO ()
storeAfter1 _ _ _ _ Z _ w = MkIORes () w
storeAfter1 f slots done slot (S left) fits w =
  let MkIORes v w = f (Idx1 done (plusLtLeft fits)) w
      MkIORes _ w = prim__arraySet slots slot v w
      nextDone = done + 1
  in case decEq (dimNat nextDone) (S (dimNat done)) of
       Yes eq => storeAfter1 f slots nextDone (slot + 1) left
                   (replace {p = \m => m + left = n} (sym eq) (trans (plusSuccRightSucc (dimNat done) left) fits)) w
       No _   => MkIORes () w

storeAfter : Extents s -> (Index s -> PrimIO a) -> Index s -> ArrayData a -> (slot : Int) -> (left : Nat) -> PrimIO ()
storeAfter e f i slots slot Z w = MkIORes () w
storeAfter e f i slots slot (S left) w =
  let next = following e i
      MkIORes v w = f next w
      MkIORes _ w = prim__arraySet slots slot v w
  in storeAfter e f next slots (slot + 1) left w

slotCount : Nat -> PrimIO Int
slotCount n w = if n > maxSlots
                   then toPrim (die "array slot count exceeds signed 64-bit range") w
                   else MkIORes (cast n) w

freshSlots : Nat -> a -> PrimIO (ArrayData a)
freshSlots n v w = let MkIORes len w = slotCount n w in prim__newArray len v w

tabulateInit1 : {0 n : Nat} -> (n0 : Int64) -> (0 eq0 : dimNat n0 = n) -> (0 isS : IsSucc n) ->
                (Index [<n] -> PrimIO a) -> PrimIO (Array [<n] a)
tabulateInit1 n0 eq0 isS f w =
  let MkIORes len w = slotCount (dimNat n0) w
      MkIORes v w = f (Idx1 0 (zeroLt isS)) w
      MkIORes slots w = prim__newArray len v w
      MkIORes _ w = storeAfter1 f slots 1 1 (pred (dimNat n0)) (fitsPred n0 eq0 isS) w
  in MkIORes (Stored (Ext1 n0 eq0) slots) w
  where
    0 fitsPred : (d : Int64) -> (0 eq : dimNat d = n) -> (0 ok : IsSucc n) -> 1 + pred (dimNat d) = n
    fitsPred d eq ok with (dimNat d)
      _ | Z   = absurd (replace {p = IsSucc} (sym eq) ok)
      _ | S k = eq

tabulateInit : Extents s -> (Index s -> PrimIO a) -> Index s -> PrimIO (Array s a)
tabulateInit e f i w =
  let n = volume e in
  let MkIORes len w = slotCount n w
      MkIORes v w = f i w
      MkIORes slots w = prim__newArray len v w
      MkIORes _ w = storeAfter e f i slots 1 (pred n) w
  in MkIORes (Stored e slots) w

generate : Extents s -> (Index s -> PrimIO a) -> IO (Array s a)
generate Ext0 f = fromPrim $ \w =>
  let MkIORes v w = f Idx0 w
      MkIORes slots w = prim__newArray 1 v w
  in MkIORes (Stored Ext0 slots) w
generate (Ext1 n0 eq0) f = case isItSucc (dimNat n0) of
  No _  => case decEq (dimNat n0) Z of
             Yes z => pure (Empty (Ext1 n0 eq0) z)
             No _  => die "impossible non-zero empty Ext1"
  Yes s => fromPrim (tabulateInit1 n0 eq0 (replace {p = IsSucc} eq0 s) f)
generate e f = case start e of
  Elementless empty => pure (Empty e empty)
  From i => fromPrim (tabulateInit e f i)

||| The array whose element at each index is `f` of the index: `f` is
||| applied once at each index, in row-major order (the last axis fastest),
||| and never when the shape has no element.
export
tabulate : Extents s -> (Index s -> a) -> Array s a
tabulate e f = unsafePerformIO (generate e (\i, w => MkIORes (f i) w))

||| Apply `act` once per index in row-major order, taking no actions for
||| empty extents. Later reads of the resulting array are pure.
export
tabulateIO : Extents s -> (Index s -> IO a) -> IO (Array s a)
tabulateIO e act = generate e (\i => toPrim (act i))

||| Array filled with `v` in a single allocation pass (no second write loop).
export
fillArray : Extents s -> a -> Array s a
fillArray e v = case start e of
  Elementless empty => Empty e empty
  From _ => Stored e (unsafePerformIO (fromPrim (freshSlots (volume e) v)))

readSlot : ArrayData a -> (slot : Int) -> a
readSlot slots slot = unsafePerformIO (fromPrim (prim__arrayGet slots slot))

||| The element at an index. The index is inside the array by its type, so
||| nothing is checked, and an array with no element has no index.
export
(!!) : Array s a -> Index s -> a
Empty e empty !! i = noElement e empty i
Stored e slots !! i = readSlot slots (offset e i)

||| The element of a 1D vector at a `Fin` position: direct offset into
||| `slots` without constructing an `Index` cell or walking `Extents`.
export
index1 : Vector n a -> Fin n -> a
index1 (Empty e empty) j = noElement e empty (idx1 j)
index1 (Stored _ slots) j = readSlot slots (cast (finToNat j))

foldSlotsL : (b -> a -> b) -> ArrayData a -> (slot : Int) -> (left : Nat) -> b -> PrimIO b
foldSlotsL _ _ _ Z acc w = MkIORes acc w
foldSlotsL g slots slot (S left) acc w =
  let MkIORes x w = prim__arrayGet slots slot w
  in foldSlotsL g slots (slot + 1) left (g acc x) w

foldSlotsBack : (a -> b -> b) -> ArrayData a -> (slot : Int) -> (left : Nat) -> b -> PrimIO b
foldSlotsBack _ _ _ Z acc w = MkIORes acc w
foldSlotsBack g slots slot (S left) acc w =
  let MkIORes x w = prim__arrayGet slots slot w
  in foldSlotsBack g slots (slot - 1) left (g x acc) w

||| Flat left fold over every element of `x` in row-major order.
export
foldlArray : (b -> a -> b) -> b -> Array s a -> b
foldlArray _ z (Empty _ _) = z
foldlArray g z (Stored e slots) = unsafePerformIO (fromPrim (foldSlotsL g slots 0 (volume e) z))

||| Flat right fold over every element of `x` in row-major order.
export
foldrArray : (a -> b -> b) -> b -> Array s a -> b
foldrArray _ z (Empty _ _) = z
foldrArray g z (Stored e slots) = case volume e of
  Z => z
  S rest => unsafePerformIO (fromPrim (foldSlotsBack g slots (cast rest) (S rest) z))

mapRun : (a -> b) -> ArrayData a -> ArrayData b -> (slot : Int) -> (left : Nat) -> PrimIO (ArrayData b)
mapRun _ _ target _ Z w = MkIORes target w
mapRun f source target slot (S left) w =
  let MkIORes x w = prim__arrayGet source slot w
      MkIORes _ w = prim__arraySet target slot (f x) w
  in mapRun f source target (slot + 1) left w

mapInit : (a -> b) -> (e : Extents s) -> ArrayData a ->
          (n : Nat) -> (0 _ : volume e = n) -> PrimIO (Array s b)
mapInit _ e _ Z empty w = MkIORes (Empty e empty) w
mapInit f e slots (S rest) _ w =
  let MkIORes x0 w = prim__arrayGet slots 0 w
      MkIORes target w = prim__newArray (cast (S rest)) (f x0) w
      MkIORes result w = mapRun f slots target 1 rest w
  in MkIORes (Stored e result) w

||| Elementwise map in row-major slot order with zero `Index` allocation.
export
mapArray : (a -> b) -> Array s a -> Array s b
mapArray _ (Empty e empty) = Empty e empty
mapArray f (Stored e slots) = unsafePerformIO (fromPrim (mapInit f e slots (volume e) Refl))

zipRun : (a -> b -> c) -> (xs : ArrayData a) -> (ys : ArrayData b) -> (target : ArrayData c) ->
         (slot : Int) -> (left : Nat) -> PrimIO ()
zipRun _ _ _ _ _ Z w = MkIORes () w
zipRun f xs ys target slot (S left) w =
  let MkIORes x w = prim__arrayGet xs slot w
      MkIORes y w = prim__arrayGet ys slot w
      MkIORes _ w = prim__arraySet target slot (f x y) w
  in zipRun f xs ys target (slot + 1) left w

zipInit : (a -> b -> c) -> (e : Extents s) -> ArrayData a -> ArrayData b ->
          (n : Nat) -> (0 _ : volume e = n) -> PrimIO (Array s c)
zipInit _ e _ _ Z empty w = MkIORes (Empty e empty) w
zipInit f e xs ys (S rest) _ w =
  let MkIORes x0 w = prim__arrayGet xs 0 w
      MkIORes y0 w = prim__arrayGet ys 0 w
      MkIORes target w = prim__newArray (cast (S rest)) (f x0 y0) w
      MkIORes _ w = zipRun f xs ys target 1 rest w
  in MkIORes (Stored e target) w

||| Elementwise zip in row-major slot order with zero `Index` allocation.
export
zipArray : (a -> b -> c) -> Array s a -> Array s b -> Array s c
zipArray _ (Empty e empty) _ = Empty e empty
zipArray _ _ (Empty e empty) = Empty e empty
zipArray f (Stored e xs) (Stored _ ys) = unsafePerformIO (fromPrim (zipInit f e xs ys (volume e) Refl))

copySlice : ArrayData a -> (from : Int) -> (len : Nat) -> PrimIO (ArrayData a)
copySlice src from len w =
  let MkIORes first w = prim__arrayGet src from w
      MkIORes target w = prim__newArray (cast len) first w
      MkIORes _ w = copyRun src (from + 1) 1 target 1 1 (pred len) w
  in MkIORes target w

0 emptyCellOf : {f, c : Shape} -> (e : Extents (f ++ c)) -> (ef : Extents f) -> (ec : Extents c) ->
                Index f -> volume e = Z -> volume ec = Z
emptyCellOf {f} {c} e ef ec p empty =
  let 0 prodZ : (volume ef * volume ec = Z)
      prodZ = trans (cong2 (*) (volumeIsCount ef) (volumeIsCount ec))
                (trans (sym (countAppend f c)) (trans (sym (volumeIsCount e)) empty))
  in multSuccZeroRight (occupied ef p) prodZ

||| At each index `p` of the frame, the cell of `x` under `p`, its shape the
||| trailing axes the cell's form takes.
export
nest : Cell c -> Array (f ++ c) a -> Array f (Array c a)
nest form (Empty e empty) =
  let (ef, ec) = splitExtents form e in
  case start ef of
    Elementless emptyF => Empty ef emptyF
    From p => fillArray ef (Empty ec (emptyCellOf e ef ec p empty))
nest form (Stored e slots) =
  let (ef, ec) = splitExtents form e in
  case start ec of
    Elementless emptyC => fillArray ef (Empty ec emptyC)
    From _ =>
      let volEc = volume ec
          volEcInt : Int = cast volEc
      in unsafePerformIO $ generate ef $ \p, w =>
           let MkIORes cell w = copySlice slots (offset ef p * volEcInt) volEc w
           in MkIORes (Stored ec cell) w

copyCellRun : Array c a -> ArrayData a -> (to : Int) -> (width : Nat) -> PrimIO ()
copyCellRun (Empty _ _) _ _ _ w = MkIORes () w
copyCellRun (Stored _ slots) target to width w = copyRun slots 0 1 target to 1 width w

mergeRuns : (cells : ArrayData (Array c a)) -> (at : Int) -> (target : ArrayData a) -> (to, width' : Int) ->
            (width, left : Nat) -> PrimIO ()
mergeRuns cells at target to width' width Z w = MkIORes () w
mergeRuns cells at target to width' width (S left) w =
  let MkIORes cell w = prim__arrayGet cells at w
      MkIORes _ w = copyCellRun cell target to width w
  in mergeRuns cells (at + 1) target (to + width') width' width left w

mergeInit : Extents (f ++ c) -> ArrayData (Array c a) -> a -> (width, rows : Nat) -> PrimIO (Array (f ++ c) a)
mergeInit e cells first width rows w =
  let MkIORes target w = freshSlots (volume e) first w
      MkIORes _ w = mergeRuns cells 0 target 0 (cast width) width rows w
  in MkIORes (Stored e target) w

0 emptyJoinLeft : {f, c : Shape} -> (ef : Extents f) -> (ec : Extents c) -> volume ef = Z -> volume (joinExtents ef ec) = Z
emptyJoinLeft {f} {c} ef ec emptyF =
  trans (volumeIsCount (joinExtents ef ec))
    (trans (countAppend f c) (rewrite sym (volumeIsCount ef) in rewrite emptyF in Refl))

0 emptyJoinRight : {f, c : Shape} -> (e : Extents (f ++ c)) -> (ec' : Extents c) -> volume ec' = Z -> volume e = Z
emptyJoinRight {f} {c} e ec' emptyC =
  trans (volumeIsCount e)
    (trans (countAppend f c)
      (rewrite sym (volumeIsCount ec') in rewrite emptyC in multZeroRightZero (count f)))

merged : Extents c -> Array f (Array c a) -> Extents f -> Array (f ++ c) a
merged ec (Empty ef emptyF) _ = Empty (joinExtents ef ec) (emptyJoinLeft ef ec emptyF)
merged ec (Stored ef cells) _ =
  let e = joinExtents ef ec in
  case start e of
    Elementless empty => Empty e empty
    From _ => case readSlot cells 0 of
      Empty ec' emptyC => Empty e (emptyJoinRight e ec' emptyC)
      Stored _ firstSlots =>
        unsafePerformIO (fromPrim (mergeInit e cells (readSlot firstSlots 0) (volume ec) (volume ef)))

||| The cells put back together: the inverse of `nest`.
export
merge : Extents c -> Array f (Array c a) -> Array (f ++ c) a
merge ec x = merged ec x (shape x)

||| The same elements in the same row-major order, at other extents of the
||| same count: the same slots.
export
reshape : Extents t -> {auto 0 same : count s = count t} -> Array s a -> Array t a
reshape et @{same} (Empty e empty) =
  Empty et (trans (volumeIsCount et) (trans (sym same) (trans (sym (volumeIsCount e)) empty)))
reshape et (Stored e slots) = Stored et slots

turnRows : (source : ArrayData a) -> (from, width' : Int) -> (target : ArrayData a) -> (to, height : Int) ->
           (width, rows : Nat) -> PrimIO ()
turnRows source from width' target to height width Z w = MkIORes () w
turnRows source from width' target to height width (S rows) w =
  let MkIORes _ w = copyRun source from 1 target to height width w
  in turnRows source (from + width') width' target (to + 1) height width rows w

turnFrames : (source : ArrayData a) -> (target : ArrayData a) -> (at, size : Int) -> (m, n, frames : Nat) -> PrimIO ()
turnFrames source target at size m n Z w = MkIORes () w
turnFrames source target at size m n (S frames) w =
  let MkIORes _ w = turnRows source at (cast n) target at (cast m) n m w
  in turnFrames source target (at + size) size m n frames w

transposeInit : Extents (f :< n :< m) -> ArrayData a -> (rows, cols, frames : Nat) -> PrimIO (Array (f :< n :< m) a)
transposeInit e slots rows cols frames w =
  let MkIORes first w = prim__arrayGet slots 0 w
      MkIORes target w = prim__newArray (cast (volume e)) first w
      MkIORes _ w = turnFrames slots target 0 (cast (rows * cols)) rows cols frames w
  in MkIORes (Stored e target) w

0 emptyTranspose : {f : Shape} -> {m, n : Nat} -> (e0 : Extents (f :< m :< n)) -> (fe : Extents f) ->
                   volume e0 = Z -> volume (fe :< n :< m) = Z
emptyTranspose {f} {m} {n} e0 fe empty =
  let 0 swapCount : (Array.Core.count (f :< n :< m) = Array.Core.count (f :< m :< n))
      swapCount = trans (sym (multAssociative (Array.Core.count f) n m))
                    (trans (cong (Array.Core.count f *) (multCommutative n m))
                           (multAssociative (Array.Core.count f) m n))
  in trans (volumeIsCount (fe :< n :< m))
       (trans swapCount (trans (sym (volumeIsCount e0)) empty))

transposed : Array (f :< m :< n) a -> Extents (f :< m :< n) -> Array (f :< n :< m) a
transposed (Empty e0 empty) e =
  let (fm, MkCheckedDim nD neq) = popExt e
      (fe, MkCheckedDim mD meq) = popExt fm
      res = Empty (fe :< dimNat nD :< dimNat mD)
              (rewrite neq in rewrite meq in emptyTranspose e0 fe empty)
  in rewrite sym neq in rewrite sym meq in res
transposed (Stored _ slots) e =
  let (fm, MkCheckedDim nD neq) = popExt e
      (fe, MkCheckedDim mD meq) = popExt fm
      et = fe :< dimNat nD :< dimNat mD
  in case start et of
       Elementless empty => rewrite sym neq in rewrite sym meq in Empty et empty
       From _ => rewrite sym neq in rewrite sym meq in
                 unsafePerformIO (fromPrim (transposeInit et slots (dimNat mD) (dimNat nD) (volume fe)))

||| The last two axes swapped.
export
transpose : Array (f :< m :< n) a -> Array (f :< n :< m) a
transpose x = transposed x (shape x)

leading : (0 _ : LTE k n) -> Index (f :< k) -> Index (f :< n)
leading fits idx = let (p, j) = popIdx idx in p :< widen fits j

slotsOf : Array s a -> Index s -> ArrayData a
slotsOf (Empty e empty) i = noElement e empty i
slotsOf (Stored _ slots) _ = slots

sliceRows : Extents (f :< k) -> ArrayData a -> (skip, srcWidth, rows : Nat) -> PrimIO (Array (f :< k) a)
sliceRows e slots skip srcWidth rows w =
  let (_, MkCheckedDim widthD _) = popExt e
      width = dimNat widthD
      MkIORes first w = prim__arrayGet slots (cast skip) w
      MkIORes target w = prim__newArray (cast (volume e)) first w
      MkIORes _ w = copyRows slots (cast skip) (cast srcWidth) target 0 (cast width) width rows w
  in MkIORes (Stored e target) w

taken : (k : Nat) -> (0 fits : LTE k n) -> Array (f :< n) a -> Extents (f :< n) -> Array (f :< k) a
taken k fits x e =
  let (fe, MkCheckedDim nD _) = popExt e in
  case start (fe :< k) of
    Elementless empty => Empty (fe :< k) empty
    From i =>
      let slots = slotsOf x (leading fits i) in
      case volume fe of
        1 => Stored (fe :< k) slots
        rows => unsafePerformIO (fromPrim (sliceRows (fe :< k) slots 0 (dimNat nD) rows))

||| The first `k` positions of the last axis.
export
take : (k : Nat) -> {auto 0 fits : LTE k n} -> Array (f :< n) a -> Array (f :< k) a
take k @{fits} x = taken k fits x (shape x)

trailing : (k : Nat) -> (0 _ : LTE k n) -> Index (f :< minus n k) -> Index (f :< n)
trailing k fits idx = let (p, j) = popIdx idx in p :< past k fits j

dropped : (k : Nat) -> (0 fits : LTE k n) -> Array (f :< n) a -> Extents (f :< n) -> Array (f :< minus n k) a
dropped k fits x e =
  let (fe, MkCheckedDim nD neq) = popExt e
      et = fe :< minus (dimNat nD) k
  in case start et of
       Elementless empty => replace {p = \m => Array (f :< minus m k) a} neq (Empty et empty)
       From i =>
         let i' : Index (f :< minus n k)
             i' = replace {p = \m => Index (f :< minus m k)} neq i
             slots = slotsOf x (trailing k fits i') in
         replace {p = \m => Array (f :< minus m k) a} neq
                 (unsafePerformIO (fromPrim (sliceRows et slots k (dimNat nD) (volume fe))))

||| The positions of the last axis after the first `k`.
export
drop : (k : Nat) -> {auto 0 fits : LTE k n} -> Array (f :< n) a -> Array (f :< minus n k) a
drop k @{fits} x = dropped k fits x (shape x)

joinedAt : (n : Nat) -> Array (f :< n) a -> Array (f :< m) a -> Index (f :< n + m) -> a
joinedAt n x y idx =
  let (p, j) = popIdx idx in
  case splitSum {m = n} j of
    Left jx => x !! (p :< jx)
    Right jy => y !! (p :< jy)

copyArrRows : Array s a -> (across : Int) -> ArrayData a -> (to, along : Int) -> (width, rows : Nat) -> PrimIO ()
copyArrRows (Empty _ _) _ _ _ _ _ _ w = MkIORes () w
copyArrRows (Stored _ slots) across target to along width rows w =
  copyRows slots 0 across target to along width rows w

appendInit : Extents (f :< n + m) -> a -> Array (f :< n) a -> Array (f :< m) a -> (w1, w2, rows : Nat) ->
             PrimIO (Array (f :< n + m) a)
appendInit e first x y w1 w2 rows w =
  let MkIORes target w = freshSlots (volume e) first w
      along : Int = cast (w1 + w2)
      MkIORes _ w = copyArrRows x (cast w1) target 0 along w1 rows w
      MkIORes _ w = copyArrRows y (cast w2) target (cast w1) along w2 rows w
  in MkIORes (Stored e target) w

appended : Array (f :< n) a -> Array (f :< m) a -> Extents (f :< n) -> Extents (f :< m) -> Array (f :< n + m) a
appended x y ex ey =
  let (fe, MkCheckedDim nD neq) = popExt ex
      (_,  MkCheckedDim mD meq) = popExt ey
      et = fe :< dimNat nD + dimNat mD
  in case start et of
       Elementless empty =>
         replace {p = \m1 => Array (f :< n + m1) a} meq
           (replace {p = \n1 => Array (f :< n1 + dimNat mD) a} neq (Empty et empty))
       From i =>
         let x' : Array (f :< dimNat nD) a
             x' = replace {p = \n1 => Array (f :< n1) a} (sym neq) x
             y' : Array (f :< dimNat mD) a
             y' = replace {p = \m1 => Array (f :< m1) a} (sym meq) y
             first = joinedAt (dimNat nD) x' y' i in
         replace {p = \m1 => Array (f :< n + m1) a} meq
           (replace {p = \n1 => Array (f :< n1 + dimNat mD) a} neq
             (unsafePerformIO (fromPrim (appendInit et first x' y' (dimNat nD) (dimNat mD) (volume fe)))))

||| The two arrays one after the other along the last axis.
export
(++) : Array (f :< n) a -> Array (f :< m) a -> Array (f :< n + m) a
x ++ y = appended x y (shape x) (shape y)

padded : (lo, hi : Nat) -> a -> Array (f :< n) a -> Extents (f :< n) -> LArray (f :< lo + n + hi) a
padded lo hi v x ex =
  let (fe, MkCheckedDim nD neq) = popExt ex
      e = fe :< lo + dimNat nD + hi
  in case start e of
       Elementless empty =>
         replace {p = \n1 => LArray (f :< lo + n1 + hi) a} neq (LEmpty e empty)
       From _ =>
         replace {p = \n1 => LArray (f :< lo + n1 + hi) a} neq $ unsafePerformIO $ fromPrim $ \w =>
           let MkIORes target w = freshSlots (volume e) v w
               MkIORes _ w = copyArrRows x (cast (dimNat nD)) target (cast lo) (cast (lo + dimNat nD + hi)) (dimNat nD) (volume fe) w
           in MkIORes (LStored e target) w

updateInit : Extents s -> ArrayData a -> (at : Int) -> a -> PrimIO (Array s a)
updateInit e slots at v w =
  let MkIORes target w = prim__newArray (cast (volume e)) v w
      MkIORes _ w = copyRun slots 0 1 target 0 1 (volume e) w
      MkIORes _ w = prim__arraySet target at v w
  in MkIORes (Stored e target) w

||| A new array equal to `x` but `v` at `i`; `x` itself is unchanged.
export
update : Array s a -> Index s -> a -> Array s a
update (Empty e empty) i v = noElement e empty i
update (Stored e slots) i v = unsafePerformIO (fromPrim (updateInit e slots (offset e i) v))

------------------------------------------------------------------------------
-- Linear arrays
------------------------------------------------------------------------------

writeSlot : ArrayData a -> (slot : Int) -> a -> PrimIO (ArrayData a)
writeSlot slots slot v w = let MkIORes _ w = prim__arraySet slots slot v w in MkIORes slots w

||| Swap `v` into `slot` in place, returning the previous element. Hooked
||| directly to `Op::Exchange` on `idris-llvm` for zero-RC element moves.
exchangeRaw : ArrayData a -> (slot : Int) -> a -> PrimIO a
exchangeRaw slots slot v w =
  let MkIORes old w = prim__arrayGet slots slot w
      MkIORes _ w = prim__arraySet slots slot v w
  in MkIORes old w

exchangeSlot : Extents s -> ArrayData a -> (slot : Int) -> a -> PrimIO (Res a (const (LArray s a)))
exchangeSlot e slots slot v w =
  let MkIORes old w = exchangeRaw slots slot v w
  in MkIORes (old # LStored e slots) w

||| Swap slots `i` and `j` in place, returning `slots`. Total when `i == j`.
swapSlots : ArrayData a -> (i, j : Int) -> PrimIO (ArrayData a)
swapSlots slots i j w =
  let MkIORes x w = prim__arrayGet slots i w
      MkIORes y w = prim__arrayGet slots j w
      MkIORes _ w = prim__arraySet slots i y w
      MkIORes _ w = prim__arraySet slots j x w
  in MkIORes slots w

modifySlot : ArrayData a -> (slot : Int) -> (a -> a) -> PrimIO (ArrayData a)
modifySlot slots slot f w =
  let MkIORes old w = prim__arrayGet slots slot w
      MkIORes _ w = prim__arraySet slots slot (f old) w
  in MkIORes slots w

||| A linear array frozen in place, behind a handle used once in region `r`.
export
data Frozen : (0 r : Type) -> (0 s : Shape) -> Type -> Type where
  FEmpty : (e : Extents s) -> (0 empty : volume e = Z) -> Frozen r s a
  FStored : (e : Extents s) -> (slots : ArrayData a) -> Frozen r s a

freezeRegion : (1 _ : LArray s a) -> Frozen r s a
freezeRegion (LEmpty e empty) = FEmpty e empty
freezeRegion (LStored e slots) = FStored e slots

thawRegion : (1 _ : Res b (const (Frozen r s a))) -> Res b (const (LArray s a))
thawRegion (y # FEmpty e empty) = y # LEmpty e empty
thawRegion (y # FStored e slots) = y # LStored e slots

public export
roomFor : (room, need : Nat) -> Nat
roomFor room need = need + minus (max 4 (2 * room)) need

namespace LArray
  export
  withArray : Extents s -> a -> (1 _ : (1 _ : LArray s a) -> !* b) -> !* b
  withArray e v k = case start e of
    Elementless empty => k (LEmpty e empty)
    From _ => k (LStored e (unsafePerformIO (fromPrim (freshSlots (volume e) v))))

  export
  read : (1 _ : LArray s a) -> Index s -> Res a (const (LArray s a))
  read (LEmpty e empty) i = noElement e empty i
  read (LStored e slots) i = readSlot slots (offset e i) # LStored e slots

  export
  write : (1 _ : LArray s a) -> Index s -> a -> LArray s a
  write (LEmpty e empty) i _ = noElement e empty i
  write (LStored e slots) i v = LStored e (unsafePerformIO (fromPrim (writeSlot slots (offset e i) v)))

  export
  exchange : (1 _ : LArray s a) -> Index s -> a -> Res a (const (LArray s a))
  exchange (LEmpty e empty) i _ = noElement e empty i
  exchange (LStored e slots) i v = unsafePerformIO (fromPrim (exchangeSlot e slots (offset e i) v))

  export
  swap : (1 _ : LArray s a) -> Index s -> Index s -> LArray s a
  swap (LEmpty e empty) i _ = noElement e empty i
  swap (LStored e slots) i j = LStored e (unsafePerformIO (fromPrim (swapSlots slots (offset e i) (offset e j))))

  export
  modify : (1 _ : LArray s a) -> Index s -> (a -> a) -> LArray s a
  modify (LEmpty e empty) i _ = noElement e empty i
  modify (LStored e slots) i f = LStored e (unsafePerformIO (fromPrim (modifySlot slots (offset e i) f)))

  export
  read1 : (1 _ : LArray [<n] a) -> Fin n -> Res a (const (LArray [<n] a))
  read1 (LEmpty e empty) j = noElement e empty (idx1 j)
  read1 (LStored e slots) j = readSlot slots (cast (finToNat j)) # LStored e slots

  export
  write1 : (1 _ : LArray [<n] a) -> Fin n -> a -> LArray [<n] a
  write1 (LEmpty e empty) j _ = noElement e empty (idx1 j)
  write1 (LStored e slots) j v = LStored e (unsafePerformIO (fromPrim (writeSlot slots (cast (finToNat j)) v)))

  export
  exchange1 : (1 _ : LArray [<n] a) -> Fin n -> a -> Res a (const (LArray [<n] a))
  exchange1 (LEmpty e empty) j _ = noElement e empty (idx1 j)
  exchange1 (LStored e slots) j v = unsafePerformIO (fromPrim (exchangeSlot e slots (cast (finToNat j)) v))

  export
  swap1 : (1 _ : LArray [<n] a) -> Fin n -> Fin n -> LArray [<n] a
  swap1 (LEmpty e empty) i _ = noElement e empty (idx1 i)
  swap1 (LStored e slots) i j = LStored e (unsafePerformIO (fromPrim (swapSlots slots (cast (finToNat i)) (cast (finToNat j)))))

  export
  modify1 : (1 _ : LArray [<n] a) -> Fin n -> (a -> a) -> LArray [<n] a
  modify1 (LEmpty e empty) j _ = noElement e empty (idx1 j)
  modify1 (LStored e slots) j f = LStored e (unsafePerformIO (fromPrim (modifySlot slots (cast (finToNat j)) f)))

  export
  freeze : (1 _ : LArray s a) -> !* (Array s a)
  freeze (LEmpty e empty) = MkBang (Empty e empty)
  freeze (LStored e slots) = MkBang (Stored e slots)

  export
  thaw : Array s a -> (1 _ : (1 _ : LArray s a) -> !* b) -> !* b
  thaw (Empty e empty) k = k (LEmpty e empty)
  thaw (Stored e slots) k = case start e of
    Elementless empty => k (LEmpty e empty)
    From _ => k (LStored e (unsafePerformIO (fromPrim (copySlice slots 0 (volume e)))))

  export
  withFrozen : (1 _ : LArray s a) ->
               (1 k : {0 r : Type} -> (1 _ : Frozen r s a) -> Res b (const (Frozen r s a))) ->
               Res b (const (LArray s a))
  withFrozen arr k = thawRegion (k {r = ()} (freezeRegion arr))

  export
  shape : (1 _ : LArray s a) -> Res (Extents s) (const (LArray s a))
  shape (LEmpty e empty) = e # LEmpty e empty
  shape (LStored e slots) = e # LStored e slots

  export
  lastExtent : (1 _ : LArray (f :< n) a) -> Res (Singleton n) (const (LArray (f :< n) a))
  lastExtent (LEmpty e empty) =
    let (_, MkCheckedDim d deq) = popExt e
    in replace {p = Singleton} deq (Val (dimNat d)) # LEmpty e empty
  lastExtent (LStored e slots) =
    let (_, MkCheckedDim d deq) = popExt e
    in replace {p = Singleton} deq (Val (dimNat d)) # LStored e slots

  export
  grow : (k : Nat) -> a -> (1 _ : LArray (f :< n) a) -> LArray (f :< n + k) a
  grow k v arr = let MkBang x = freeze arr in padded 0 k v x (Array.Core.shape x)

export
pad : (lo, hi : Nat) -> a -> Array (f :< n) a -> Array (f :< lo + n + hi) a
pad lo hi v x = let MkBang y = LArray.freeze (padded lo hi v x (shape x)) in y

public export
data Peeked : (0 r : Type) -> (0 n : Nat) -> Type -> (0 at : Nat) -> Type where
  End : (1 input : Frozen r [<n] a) -> Peeked r n a at
  Holds : (1 input : Frozen r [<n] a) -> (x : a) -> (0 more : LT at n) -> Peeked r n a at

namespace Frozen
  export
  read : (1 _ : Frozen r s a) -> Index s -> Res a (const (Frozen r s a))
  read (FEmpty e empty) i = noElement e empty i
  read (FStored e slots) i = readSlot slots (offset e i) # FStored e slots

  export
  read1 : (1 _ : Frozen r [<n] a) -> Fin n -> Res a (const (Frozen r [<n] a))
  read1 (FEmpty e empty) j = noElement e empty (idx1 j)
  read1 (FStored e slots) j = readSlot slots (cast (finToNat j)) # FStored e slots

  export
  peek : (1 _ : Frozen r [<n] a) -> (at : Nat) -> Peeked r n a at
  peek (FEmpty e empty) _ = End (FEmpty e empty)
  peek (FStored e@(Ext1 m0 eq0) slots) at = case choose (at < dimNat m0) of
    Left more => Holds (FStored e slots) (readSlot slots (cast at))
                   (replace {p = LT at} eq0 (ltOpReflectsLT at (dimNat m0) more))
    Right _ => End (FStored e slots)

foldlSlots : (b -> a -> b) -> b -> Extents s -> ArrayData a -> PrimIO (Res b (const (LArray s a)))
foldlSlots g z e slots w =
  let MkIORes acc w = foldSlotsL g slots 0 (volume e) z w
  in MkIORes (acc # LStored e slots) w

traverseLoop1 : {0 n : Nat} -> (Index [<n] -> a -> (1 _ : t) -> Res a (const t)) ->
                Extents [<n] -> ArrayData a -> (done : Int64) -> (slot : Int) -> (left : Nat) ->
                (0 _ : dimNat done + left = n) -> (1 _ : t) -> LPair t (LArray [<n] a)
traverseLoop1 _ e slots _ _ Z _ st = st # LStored e slots
traverseLoop1 f e slots done slot (S left) fits st =
  let x = readSlot slots slot
      y # st' = f (Idx1 done (plusLtLeft fits)) x st
      slots' = unsafePerformIO (fromPrim (writeSlot slots slot y))
      nextDone = done + 1
  in case decEq (dimNat nextDone) (S (dimNat done)) of
       Yes eq => traverseLoop1 f e slots' nextDone (slot + 1) left
                   (replace {p = \m => m + left = n} (sym eq) (trans (plusSuccRightSucc (dimNat done) left) fits)) st'
       No _   => st' # LStored e slots'

traverseLoop : (Index s -> a -> (1 _ : t) -> Res a (const t)) ->
               Extents s -> ArrayData a -> Index s -> (slot : Int) -> (left : Nat) ->
               (1 _ : t) -> LPair t (LArray s a)
traverseLoop _ e slots _ _ Z st = st # LStored e slots
traverseLoop f e slots i slot (S left) st =
  let x = readSlot slots slot
      y # st' = f i x st
      slots' = unsafePerformIO (fromPrim (writeSlot slots slot y))
  in case left of
       Z => st' # LStored e slots'
       S _ => traverseLoop f e slots' (following e i) (slot + 1) left st'

scatterSlots : (b -> a -> b) -> Extents t -> ArrayData b ->
               ArrayData (Index t) -> ArrayData a -> (slot : Int) -> (left : Nat) -> PrimIO ()
scatterSlots _ _ _ _ _ _ Z w = MkIORes () w
scatterSlots g te accSlots oSlots vSlots slot (S left) w =
  let MkIORes o w = prim__arrayGet oSlots slot w
      MkIORes v w = prim__arrayGet vSlots slot w
      at = offset te o
      MkIORes x w = prim__arrayGet accSlots at w
      MkIORes _ w = prim__arraySet accSlots at (g x v) w
  in scatterSlots g te accSlots oSlots vSlots (slot + 1) left w

scatterCopy : (b -> a -> b) -> Extents t -> ArrayData b ->
              ArrayData (Index t) -> ArrayData a -> (left : Nat) -> PrimIO (Array t b)
scatterCopy g te zSlots oSlots vSlots left w =
  let MkIORes target w = copySlice zSlots 0 (volume te) w
      MkIORes _ w = scatterSlots g te target oSlots vSlots 0 left w
  in MkIORes (Stored te target) w

export
mapLArray : (a -> a) -> (1 _ : LArray s a) -> LArray s a
mapLArray _ (LEmpty e empty) = LEmpty e empty
mapLArray f (LStored e slots) =
  LStored e (unsafePerformIO (fromPrim (mapRun f slots slots 0 (volume e))))

export
foldlLArray : (b -> a -> b) -> b -> (1 _ : LArray s a) -> Res b (const (LArray s a))
foldlLArray _ z (LEmpty e empty) = z # LEmpty e empty
foldlLArray g z (LStored e slots) = unsafePerformIO (fromPrim (foldlSlots g z e slots))

export
traverseLArray : (Index s -> a -> (1 _ : t) -> Res a (const t)) -> (1 _ : t) -> (1 _ : LArray s a) ->
                 LPair t (LArray s a)
traverseLArray _ st (LEmpty e empty) = st # LEmpty e empty
traverseLArray f st (LStored e@(Ext1 n0 eq0) slots) =
  traverseLoop1 f e slots 0 0 (dimNat n0) eq0 st
traverseLArray f st (LStored e slots) = case start e of
  Elementless empty => st # LEmpty e empty
  From i => traverseLoop f e slots i 0 (volume e) st

export
scatterArray : (b -> a -> b) -> Array t b -> Array s (Index t) -> Array s a -> Array t b
scatterArray _ z (Empty _ _) _ = z
scatterArray _ z _ (Empty _ _) = z
scatterArray _ (Empty te empty) _ _ = Empty te empty
scatterArray g (Stored te zSlots) (Stored _ oSlots) (Stored e vSlots) = case start te of
  Elementless empty => Empty te empty
  From _ => unsafePerformIO (fromPrim (scatterCopy g te zSlots oSlots vSlots (volume e)))

------------------------------------------------------------------------------
-- Direct-Style Linear Region Kernel (Zero-Closure, Int-Indexed, Zero-Copy)
------------------------------------------------------------------------------

export
data Tok : (0 r : Type) -> Type where
  MkTok : Tok r

export
data Closed : (0 r : Type) -> Type where
  MkClosed : Closed r

export
data Flat : (0 r : Type) -> (0 cap : Nat) -> Type -> Type where
  MkFlat : (slots : ArrayData a) -> Flat r cap a

export
data ROFlat : (0 n : Nat) -> Type -> Type where
  MkROFlat : (slots : ArrayData a) -> ROFlat n a

seqTok : Int -> (1 _ : Tok r) -> Tok r
seqTok _ tok = tok

pairTok : a -> (1 _ : Tok r) -> Res a (const (Tok r))
pairTok x tok = x # tok

writeFlatPrim : ArrayData a -> Int -> a -> PrimIO Int
writeFlatPrim slots i v w =
  let MkIORes _ w1 = prim__arraySet slots i v w
  in MkIORes 0 w1

swapFlatPrim : ArrayData a -> Int -> Int -> PrimIO Int
swapFlatPrim slots i j w =
  let MkIORes _ w1 = swapSlots slots i j w
  in MkIORes 0 w1

unwrapRegion : (1 _ : Res a (const (Tok ()))) -> a
unwrapRegion (x # MkTok) = x

export
runRegion : ((0 r : Type) -> (1 _ : Tok r) -> Res a (const (Tok r))) -> a
runRegion f = unwrapRegion (f () MkTok)

export
runRegionClosed : ((0 r : Type) -> (1 _ : Tok r) -> !* a) -> a
runRegionClosed f = unrestricted (f () MkTok)

export
closeRegion : (1 _ : Tok r) -> !* (Closed r)
closeRegion MkTok = MkBang MkClosed

export
newFlatW : (cap : Nat) -> a -> PrimIO (Flat r cap a)
newFlatW cap v w =
  let MkIORes slots w = freshSlots cap v w
  in MkIORes (MkFlat slots) w

export
newFlat : (cap : Nat) -> a -> (1 _ : Tok r) -> Res (Flat r cap a) (const (Tok r))
newFlat cap v tok =
  pairTok (unsafePerformIO (fromPrim (newFlatW cap v))) tok

public export
clampNonNegInt : Int -> Int
clampNonNegInt n = if n < 0 then 0 else n

export
readFlat : Flat r cap a -> Int -> (1 _ : Tok r) -> Res a (const (Tok r))
readFlat (MkFlat slots) i tok =
  pairTok (unsafePerformIO (fromPrim (prim__arrayGet slots i))) tok

export
writeFlat : Flat r cap a -> Int -> a -> (1 _ : Tok r) -> Tok r
writeFlat (MkFlat slots) i v tok =
  seqTok (unsafePerformIO (fromPrim (writeFlatPrim slots i v))) tok

export
swapFlat : Flat r cap a -> Int -> Int -> (1 _ : Tok r) -> Tok r
swapFlat (MkFlat slots) i j tok =
  seqTok (unsafePerformIO (fromPrim (swapFlatPrim slots i j))) tok

export
freezeClosed : Closed r -> (k : Nat) -> {auto 0 fits : LTE k cap} -> Flat r cap a -> Vector k a
freezeClosed _ Z _ = Empty (Ext1 0 Refl) Refl
freezeClosed _ (S m) (MkFlat slots) = Stored ([<] :< S m) slots

export
freezeClosedAll : Closed r -> (cap : Nat) -> Flat r cap a -> Vector cap a
freezeClosedAll c cap arr = freezeClosed c cap {fits = reflexive} arr

export
asROFlat : Vector n a -> Maybe (ROFlat n a)
asROFlat (Empty _ _) = Nothing
asROFlat (Stored _ slots) = Just (MkROFlat slots)

export
readRO : ROFlat n a -> Int -> a
readRO (MkROFlat slots) i = readSlot slots i

copyFlatPrim : ArrayData a -> Int -> ArrayData a -> Int -> Int -> PrimIO Int
copyFlatPrim src si dst di left w =
  if left <= 0 then MkIORes 0 w
  else let MkIORes x w1 = prim__arrayGet src si w
           MkIORes _ w2 = prim__arraySet dst di x w1
       in copyFlatPrim src (si + 1) dst (di + 1) (assert_smaller left (left - 1)) w2

export
copyROToFlat : ROFlat capS a -> (srcOff : Int) -> Flat r capD a -> (dstOff, count : Int) ->
               (1 _ : Tok r) -> Tok r
copyROToFlat (MkROFlat src) srcOff (MkFlat dst) dstOff count tok =
  if count <= 0 then tok
  else seqTok (unsafePerformIO (fromPrim (copyFlatPrim src srcOff dst dstOff count))) tok

------------------------------------------------------------------------------
-- Direct-Style Zero-Box Linear Region Kernel (`PrimIO` / `IORes` Receipt)
------------------------------------------------------------------------------

export
runFlatWClosed : {0 res : (0 r : Type) -> Type} ->
                 ((0 r : Type) -> PrimIO (res r)) ->
                 ((0 r : Type) -> Closed r -> res r -> a) -> a
runFlatWClosed build freeze =
  let r = unsafePerformIO (fromPrim (build ()))
  in freeze () MkClosed r

export
newFlatWInt : (n : Int) -> a -> PrimIO (Flat r (cast (clampNonNegInt n)) a)
newFlatWInt n v w0 =
  let MkIORes slots w1 = prim__newArray (clampNonNegInt n) v w0
  in MkIORes (MkFlat slots) w1

export
readFlatW : Flat r cap a -> Int -> PrimIO a
readFlatW (MkFlat slots) i w = prim__arrayGet slots i w

export
writeFlatW : Flat r cap a -> Int -> a -> PrimIO ()
writeFlatW (MkFlat slots) i v w = prim__arraySet slots i v w

export
swapFlatW : Flat r cap a -> Int -> Int -> PrimIO ()
swapFlatW (MkFlat slots) i j w =
  let MkIORes _ w1 = swapSlots slots i j w
  in MkIORes () w1

fillFlatWPrim : ArrayData a -> Int -> Int -> a -> PrimIO ()
fillFlatWPrim slots i end v w =
  if i >= end then MkIORes () w
  else let MkIORes _ w1 = prim__arraySet slots i v w
       in fillFlatWPrim slots (assert_smaller i (i + 1)) end v w1

export
fillFlatWRange : Flat r cap a -> (start, count : Int) -> a -> PrimIO ()
fillFlatWRange (MkFlat slots) start count v w =
  if count <= 0 then MkIORes () w
  else fillFlatWPrim slots start (start + count) v w

tabIntAfter : (Int -> IO a) -> ArrayData a -> Int -> Int -> PrimIO ()
tabIntAfter act slots i end w =
  if i >= end then MkIORes () w
  else let MkIORes v w1 = toPrim (act i) w
           MkIORes _ w2 = prim__arraySet slots i v w1
       in tabIntAfter act slots (assert_smaller i (i + 1)) end w2

tabIntInit : (m : Nat) -> (Int -> IO a) -> PrimIO (Vector (S m) a)
tabIntInit m act w =
  let MkIORes len w = slotCount (S m) w
      MkIORes v0 w1 = toPrim (act 0) w
      MkIORes slots w2 = prim__newArray len v0 w1
      MkIORes _ w3 = tabIntAfter act slots 1 len w2
  in MkIORes (Stored ([<] :< S m) slots) w3

export
tabulateIntIO : (n : Nat) -> (Int -> IO a) -> IO (Vector n a)
tabulateIntIO Z _ = pure (Empty (Ext1 0 Refl) Refl)
tabulateIntIO (S m) act = fromPrim (tabIntInit m act)
