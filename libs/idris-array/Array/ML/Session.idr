-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Bind immutable source allocations to a target-specific plan. Only a
||| consumer with a compiled program and live buffers can report reuse.
module Array.ML.Session

import Array
import Array.ML.Contract
import Array.ML.Ops
import Array.ML.View
import Data.Fin
import Data.List
import Data.Nat
import Linear.Notation

%default total

||| Half inputs already hold their exact storage bits. Widen them before
||| multiplication, without passing through a second storage conversion.
public export
data HalfFormat = HalfBits | BrainBits

precision16 : HalfFormat -> PrecisionSpec
precision16 HalfBits = f16DecodeF32Precision
precision16 BrainBits = bf16DecodeF32Precision

||| The ABI separates read-only backing storage from a fresh result.
||| A tied product owns one input, so both reads necessarily agree.
public export
data ArrayCall : Type where
  Multiply : ArithPolicy -> Double -> MatrixView m k Double -> MatrixView k n Double -> ArrayCall
  Multiply16 : HalfFormat -> ArithPolicy -> Double -> MatrixView m k Bits16 -> MatrixView k n Bits16 -> ArrayCall
  Gram : MatrixView m k Double -> ArrayCall
  RowSum : ArithPolicy -> Double -> RowResult Double -> MatrixView m k Double -> ArrayCall
  WeightedRows : Double -> Vector n Double -> List (List (Fin n, Double)) -> ArrayCall
  ScaleBy : Double -> MatrixView m n Double -> ArrayCall

||| A backing can hide its length, but the physical slot type is always known.
public export
data Payload : Nat -> Type where
  Singles : Vector n Double -> Payload n
  Packed16 : HalfFormat -> Vector n Bits16 -> Payload n
  Index64 : Vector n Nat -> Payload n

export
layout : Payload n -> (DType, Extents [<n])
layout (Singles xs) = (F32, shape xs)
layout (Packed16 fmt xs) = ((precision16 fmt).storageDType, shape xs)
layout (Index64 xs) = (I64, shape xs)

public export
data Input : Type where
  Backing : Nat -> Payload n -> Input

export
identity : Input -> Nat
identity (Backing i _) = i

input : MatrixView m n Double -> Input
input v = Backing v.backingId (Singles v.backing)

-- Each row starts at the current size of both entry streams. Prepend
-- and reverse once so no row copies the prefix built by earlier rows.
columns : List (List (Fin n, Double)) -> (Nat, Nat, List Nat, List Nat, List Double)
columns groups = rows groups 0 0 [] [] []
  where
    row : List (Fin n, Double) -> Nat -> List Nat -> List Double -> (Nat, List Nat, List Double)
    row [] size ids ws = (size, ids, ws)
    row ((i, w) :: xs) size ids ws = row xs (S size) (finToNat i :: ids) (w :: ws)

    rows : List (List (Fin n, Double)) -> Nat -> Nat -> List Nat -> List Nat -> List Double ->
           (Nat, Nat, List Nat, List Nat, List Double)
    rows [] m size starts ids ws = (m, size, reverse (size :: starts), reverse ids, reverse ws)
    rows (xs :: rest) m size starts ids ws =
      let (end, ids', ws') = row xs size ids ws
      in rows rest (S m) end (size :: starts) ids' ws'

column : String -> BindingRole -> Nat -> Payload n -> (TensorBindingDesc, Input)
column name role bid src =
  let (dt, [<rows]) = layout src
      b = MkTensorBindingDesc name role bid rows 1 0 1 1 RowMajor dt CallerInput KeepStrided rows
  in (b, Backing bid src)

export
describe : DeviceTarget -> ArrayCall -> (ExecutionPlanDesc, List Input)
describe target (Multiply arith seed x w) =
  (planProjection "projection" target arith f32Precision seed x w, [input x, input w])
describe target (Multiply16 fmt arith seed x w) =
  (planProjection "projection" target arith (precision16 fmt) seed x w,
   [Backing x.backingId (Packed16 fmt x.backing), Backing w.backingId (Packed16 fmt w.backing)])
describe target (Gram x) =
  (planProjectionTransposed "gram" target StrictOrder f32Precision 0.0 x x, [input x])
describe target (RowSum policy seed outputs x) =
  (planRowReduce "row_sum" target policy f32Precision ReduceSum seed outputs x, [input x])
describe target (WeightedRows seed xs groups) =
  let [<n] = shape xs
      (m, entries, starts, ids, ws) = columns groups
      (bindings, inputs) = unzip [column "offsets" RoleOffsets 1 (Index64 (Array.fromList starts)),
                                  column "indices" RoleIndices 2 (Index64 (Array.fromList ids)),
                                  column "weights" RoleRhsWeight 3 (Singles (Array.fromList ws)),
                                  column "samples" RoleReduceInput 4 (Singles xs)]
      bs = bindings ++ [describeOutputBinding "out" 0 m 1 F32]
      op = OpWeightedRows m entries n seed
  in (MkExecutionPlanDesc "weighted_rows" op target StrictOrder f32Precision bs, inputs)
describe target (ScaleBy factor x) =
  (planScale "scale" target factor x, [input x])

||| Scatter in source order. A bucket is accumulated backwards and
||| reversed once, so repeated destinations preserve rounding order.
||| Each resulting row has one writer and one application of the seed.
export
weightedScatter : (m : Nat) -> Double -> Vector n Double ->
                  Vector entries (Fin m, Fin n, Double) -> ArrayCall
weightedScatter m seed xs updates =
  let [<len] = shape updates
      buckets : Vector m (List (Fin n, Double))
      buckets = unrestricted (LArray.withArray [<m] [] (\a => LArray.freeze (gather 0 len Refl a)))
  in WeightedRows seed xs (foldrArray (\row, rest => reverse row :: rest) [] buckets)
  where
    gather : (i, left : Nat) -> (0 fits : i + left = entries) ->
             (1 _ : LArray [<m] (List (Fin n, Double))) -> LArray [<m] (List (Fin n, Double))
    gather _ Z _ a = a
    gather i (S left) fits a =
      let 0 next = trans (plusSuccRightSucc i left) fits
          pos = natToFinLT i {prf = replace {p = LTE (S i)} next (lteAddRight (S i))}
          (dst, v) = index1 updates pos
      in gather (S i) left next (LArray.modify1 a dst (v ::))
