-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Checked schedules for the raw-buffer CPU entry point. A caller supplies
||| borrowed input views and a fresh output spanning all addressed elements.
module UOp.Schedule.Physical

import Data.List
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Schedule.Contraction
import UOp.Schedule.Legality
import UOp.Schedule.Search
import UOp.Schedule.Spec
import UOp.TargetProofs
import UOp.Types

%default total

||| Argument slots are shared across the whole scope. Only the row slices
||| of output buffers are exclusive to an invocation.
public export
data CpuBinding = SharedInput | SharedExtent | ExclusiveRows

bindings : Nat -> List (Ty, OwnershipMode) -> Either String (List CpuBinding)
bindings _ [] = Right []
bindings i (p :: ps) = do
  role <- case p of
    (TLArray 1 _, Borrow) => Right SharedInput
    (TArray 1 _, Borrow) => Right SharedInput
    (TLArray 1 _, Unique) => Right ExclusiveRows
    (TInt W64 Signed, Borrow) => Right SharedExtent
    _ => Left ("CPU kernel expects a flat view or signed i64 bound at %arg" ++ show i)
  pure (role :: !(bindings (S i) ps))

-- Two unrelated symbolic bounds carry no ordering evidence.
public export
separateRows : AffineBound -> AffineBound -> Bool
separateRows (BoundNat width) (BoundNat pitch) = width <= pitch
separateRows (BoundArg width) (BoundArg pitch) = width == pitch
separateRows _ _ = False

||| Row i owns [i * pitch, i * pitch + cols) in every exclusive output.
||| This also covers the two independent destinations of a shared fold.
public export
record RowPartition where
  constructor PartitionRows
  rows, cols, pitch : AffineBound
  0 disjoint : separateRows cols pitch = True

export
rowPartition : AffineBound -> AffineBound -> AffineBound -> Either String RowPartition
rowPartition m n pitch = case decideBool (separateRows n pitch) of
  IsTrue prf => Right (PartitionRows m n pitch prf)
  IsFalse _ => Left "output pitch must provably span a complete row"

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
  inner, lhsPitch, rhsPitch : AffineBound

public export
data RowWork : (0 hw : HwProfile) -> Type where
  OrderedDot : CpuDot hw -> RowWork hw
  OrderedArray : ArrayAction -> RowWork hw

||| Bindings name caller-owned storage. The caller must keep borrowed inputs
||| and extents immutable until join, prove all actual byte spans, and supply
||| mutually disjoint outputs separate from every input and the argument table.
||| Only the outer row range is split. Each worker owns complete reductions.
public export
record CpuKernel (0 hw : HwProfile) where
  constructor ScopedRows
  slots : List CpuBinding
  partition : RowPartition
  work : RowWork hw

-- The caller's unique buffer is the physical disjointness guarantee.
-- No non-aliasing promise is needed between the borrowed arguments.
checkViews : List CpuBinding -> ContractionDesc -> Either String ()
checkViews slots d = do
  let Just ExclusiveRows = nthList d.outBufSlot slots
        | _ => Left "CPU output requires a unique buffer disjoint from borrowed inputs"
  let mode = \op => nthList op.bufSlot slots
  case (mode d.lhs, mode d.rhs) of
    (Just SharedInput, Just SharedInput) => Right ()
    _ => Left "CPU input views require borrowed storage"

arrayPartition : ArrayKernel -> Either String RowPartition
arrayPartition op =
  let width = case op.action of
        ScaleMap v _ _ => v.cols
        SumRows {} => BoundNat 1
  in rowPartition op.rows width width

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

||| The verified graph already determines its operation and static spans.
||| CPU planning checks buffer ownership and exclusive row partitions.
public export
planCpuKernel : (kernel : VerifiedKernel) -> Either String (CpuKernel (hwProfileForTarget (kernelTarget kernel)))
planCpuKernel kernel = do
  let fg = kernel.graph
  if (kernelTarget kernel).backend /= BackendLLVM || isTpuKernel kernel
    then Left "CPU kernel generation requires an LLVM CPU profile"
    else Right ()
  slots <- bindings 0 fg.params
  case kernelForm kernel of
    ArrayForm op => do
      part <- arrayPartition op
      Right (ScopedRows slots part (OrderedArray op.action))
    ProductForm vc seed (Right shape) => do
      let d = vc.desc
      (src, dst) <- conversions vc
      checkViews slots d
      part <- rowPartition shape.rows shape.cols shape.outPitch
      let Right win = selectVerifiedContractionSchedule (hwProfileForTarget (kernelTarget kernel)) d
            | Left err => Left (show err)
      let op = MkCpuDot d win src dst seed shape.inner shape.lhsPitch shape.rhsPitch
      Right (ScopedRows slots part (OrderedDot op))
    ProductForm _ _ (Left err) => Left (show err)
    OtherForm err => Left (show err)
