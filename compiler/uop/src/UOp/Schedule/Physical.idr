-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Checked schedules for the raw-buffer CPU entry point. A caller supplies
||| borrowed input views and a fresh output spanning all addressed elements.
module UOp.Schedule.Physical

import Data.List
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.Schedule.Contraction
import UOp.Schedule.Legality
import UOp.Schedule.Search
import UOp.Schedule.Spec
import UOp.TargetProofs
import UOp.Types

%default total

||| Row i owns [i * pitch, i * pitch + cols) of this unique output.
||| A runtime can partition rows without splitting a reduction.
public export
record RowPartition where
  constructor PartitionRows
  output : Nat
  rows, cols, pitch : AffineBound

||| Operand and result conversions bracket a strict F32 product and sum.
||| Narrowing a BF16 value through half has observable overflow and rounding.
public export
data ShortFloat = Binary16 | BFloat16

public export
data CpuInput = ReadF32 | Widen ShortFloat | RoundBF16ViaF16

public export
data CpuResult = WriteF32 | Narrow ShortFloat

public export
record CpuDot (0 hw : HwProfile) where
  constructor MkCpuDot
  desc : ContractionDesc
  decision : ValidContractionSchedule hw desc
  input : CpuInput
  result : CpuResult
  seedBits : Bits32
  partition : RowPartition
  inner, lhsPitch, rhsPitch : AffineBound

public export
data CpuKernel : (0 hw : HwProfile) -> Type where
  OrderedDot : CpuDot hw -> CpuKernel hw
  OrderedArray : ArrayKernel -> CpuKernel hw

-- The caller's unique buffer is the physical disjointness guarantee.
-- No non-aliasing promise is needed between the borrowed arguments.
checkViews : FnGraph -> ContractionDesc -> Either String ()
checkViews fg d = do
  let Just (TLArray 1 _, Unique) = nthList d.outBufSlot fg.params
        | _ => Left "CPU output requires a unique buffer disjoint from borrowed inputs"
  let mode = \op => map snd (nthList op.bufSlot fg.params)
  case (mode d.lhs, mode d.rhs) of
    (Just Borrow, Just Borrow) => Right ()
    _ => Left "CPU input views require borrowed storage"

-- A symbolic pitch must be the same value as the row width. Two unrelated
-- parameters carry no ordering evidence even if their cost hints agree.
rowPartition : Nat -> AffineBound -> AffineBound -> AffineBound -> Either String RowPartition
rowPartition out m n stride =
  let separate = case (n, stride) of
                   (BoundNat width, BoundNat pitch) => width <= pitch
                   (BoundArg width, BoundArg pitch) => width == pitch
                   _ => False
  in if separate then Right (PartitionRows out m n stride)
     else Left "CPU output pitch must provably span a complete row"

resolve : FnGraph -> UOpId -> Either String AffineBound
resolve fg id = case affineBound fg id of
  Left err => Left (show err)
  Right bound => Right bound

-- The graph parser proves identical input types and conversions on both
-- operands, including the type of the product fed to the reduction.
conversions : VerifiedContraction -> Either String (CpuInput, CpuResult)
conversions vc = do
  let TF32 = vc.desc.accTy
        | _ => Left "CPU register tiles require an F32 product and F32 accumulation"
  src <- case (reprElemTy vc.desc.lhs.repr, vc.inputRounding) of
    (TF32, InputExact) => Right ReadF32
    (TF16, InputExact) => Right (Widen Binary16)
    (TBF16, InputExact) => Right (Widen BFloat16)
    (TBF16, InputViaF16) => Right RoundBF16ViaF16
    _ => Left "CPU register tiles require F32 operands or explicit widening from F16 or BF16"
  dst <- case vc.desc.outTy of
    TF32 => Right WriteF32
    TF16 => Right (Narrow Binary16)
    TBF16 => Right (Narrow BFloat16)
    _ => Left "CPU register tiles require an F32 result or a final narrowing to F16 or BF16"
  Right (src, dst)

planDot : (hw : HwProfile) -> FnGraph -> VerifiedContraction -> Bits32 -> Either String (CpuKernel hw)
planDot hw fg vc seed = do
  let d = vc.desc
  let FormDenseSingle = vc.form
        | _ => Left "CPU register tiles require a single ordered product with no epilogue"
  let RhsStrided _ stride = vc.rhsStorage
        | _ => Left "CPU register tiles require a strided or transposed RHS"
  let Nothing = d.rowOffSlot
        | _ => Left "CPU row partitions take subviews with a common origin"
  (src, dst) <- conversions vc
  checkViews fg d
  m <- resolve fg vc.mExtent
  n <- resolve fg vc.nExtent
  k <- resolve fg vc.kExtent
  a <- resolve fg vc.lhsStride
  b <- resolve fg stride
  c <- resolve fg vc.outStride
  part <- rowPartition d.outBufSlot m n c
  let Right win = selectVerifiedContractionSchedule hw d
        | Left err => Left (show err)
  Right (OrderedDot (MkCpuDot d win src dst seed part k a b))

||| An affine read and a dense contraction have different region trees.
||| Each parser checks the entire tree, including the exact statement spines.
public export
planCpuKernel : (hw : HwProfile) -> VerifiedKernel -> Either String (CpuKernel hw)
planCpuKernel hw kernel = do
  let fg = kernel.graph
  if hw.target.backend /= BackendLLVM
    then Left "CPU kernel generation requires an LLVM CPU profile"
    else Right ()
  case fg.regions of
    [_, _, _] => do
      let Right op = parseArrayKernel kernel | Left err => Left (show err)
      Right (OrderedArray op)
    _ => do
      let Right (vc, seed) = parseSeededContraction fg | Left err => Left (show err)
      planDot hw fg vc seed
