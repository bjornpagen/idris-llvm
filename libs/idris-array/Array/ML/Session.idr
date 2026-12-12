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

%default total

||| Half inputs already hold their exact storage bits. Widen them before
||| multiplication, without passing through a second storage conversion.
public export
data Storage : Type -> Type where
  Singles : Storage Double
  HalfBits : Storage Bits16
  BrainBits : Storage Bits16

precision : Storage a -> PrecisionSpec
precision Singles = f32Precision
precision HalfBits = f16DecodeF32Precision
precision BrainBits = bf16DecodeF32Precision

||| The ABI separates read-only backing storage from a fresh result.
||| A tied product owns one input, so both reads necessarily agree.
public export
data ArrayCall : Type where
  Multiply : Storage a -> ArithPolicy -> Double -> MatrixView m k a -> MatrixView k n a -> ArrayCall
  Gram : MatrixView m k Double -> ArrayCall
  RowSum : ArithPolicy -> Double -> RowResult Double -> MatrixView m k Double -> ArrayCall
  WeightedRows : Double -> Vector n Double -> List (List (Fin n, Double)) -> ArrayCall
  ScaleBy : Double -> MatrixView m n Double -> ArrayCall

public export
data Encoding : Type -> Type where
  Elements : Storage a -> Encoding a
  Index64 : Encoding Nat

export
elementType : Encoding a -> DType
elementType (Elements fmt) = (precision fmt).storageDType
elementType Index64 = I64

public export
data Input : Type where
  Backing : Nat -> Encoding a -> Vector n a -> Input

export
identity : Input -> Nat
identity (Backing i _ _) = i

input : Storage a -> MatrixView m n a -> Input
input fmt v = Backing v.backingId (Elements fmt) v.backing

-- Adjacent differences are row lengths. The last offset is the size
-- of both entry arrays, and Fin bounds every read of the sample vector.
offsets : Nat -> List (List a) -> List Nat
offsets start [] = [start]
offsets start (xs :: rest) = start :: offsets (start + length xs) rest

column : String -> BindingRole -> Nat -> Encoding a -> Vector n a -> (TensorBindingDesc, Input)
column name role bid enc xs =
  let [<rows] = shape xs
      dt = elementType enc
      b = MkTensorBindingDesc name role bid rows 1 0 1 1 RowMajor dt CallerInput KeepStrided
            rows (rows * dtypeBytes dt) 0
  in (b, Backing bid enc xs)

export
describe : DeviceTarget -> ArrayCall -> (ExecutionPlanDesc, List Input)
describe target (Multiply fmt arith seed x w) =
  (planProjection "projection" target arith (precision fmt) seed x w, [input fmt x, input fmt w])
describe target (Gram x) =
  (planProjectionTransposed "gram" target StrictOrder f32Precision 0.0 x x, [input Singles x])
describe target (RowSum policy seed outputs x) =
  (planRowReduce "row_sum" target policy f32Precision ReduceSum seed outputs x, [input Singles x])
describe target (WeightedRows seed xs groups) =
  let [<n] = shape xs
      m = length groups
      entries = concat groups
      inputs = [column "offsets" RoleOffsets 1 Index64 (Array.fromList (offsets 0 groups)),
                column "indices" RoleIndices 2 Index64 (Array.fromList (map (finToNat . fst) entries)),
                column "weights" RoleRhsWeight 3 (Elements Singles) (Array.fromList (map snd entries)),
                column "samples" RoleReduceInput 4 (Elements Singles) xs]
      bs = map fst inputs ++ [describeOutputBinding "out" 0 m 1 F32]
      op = OpWeightedRows m (length entries) n seed
  in (MkExecutionPlanDesc "weighted_rows" op target StrictOrder f32Precision bs (computeAliasGroups bs),
      map snd inputs)
describe target (ScaleBy factor x) =
  (planScale "scale" target factor x, [input Singles x])

||| Scatter in source order. A bucket is accumulated backwards and
||| reversed once, so repeated destinations preserve rounding order.
||| Each resulting row has one writer and one application of the seed.
export
weightedScatter : (m : Nat) -> Double -> Vector n Double ->
                  Vector entries (Fin m, Fin n, Double) -> ArrayCall
weightedScatter m seed xs updates =
  let owners : Vector entries (Index [<m])
      owners = mapArray (\(dst, _, _) => [<dst]) updates
      values : Vector entries (Fin n, Double)
      values = mapArray snd updates
      buckets : Vector m (List (Fin n, Double))
      buckets = accumulate (\acc, v => v :: acc) (fill [<m] []) owners values
  in WeightedRows seed xs (map reverse (toList buckets))
