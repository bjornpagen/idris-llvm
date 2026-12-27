-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Typed construction adapters over `UOp.Schedule.Apply.KernelConstruction`.
module Array.Device.Graph

import Array.ML.Ops
import UOp.Arena
import UOp.Op
import public UOp.Schedule.Apply

%default total

||| Both consumers read the original backing. A transpose exchanges
||| coefficients, and a broadcast has a zero coefficient.
public export
data RowAction = Scale Bits64 | Sum FpContract Bits64 (RowResult Bits64)

public export
toRowResultSpec : RowResult Bits64 -> RowResultSpec
toRowResultSpec RawRows = RawRowOut
toRowResultSpec (ScaledRows f) = ScaledRowOut f
toRowResultSpec (BothRows f) = BothRowOut f

export
rowConstruction : String -> RowExtent -> TensorBindingDesc -> RowAction -> KernelConstruction
rowConstruction nm rows x (Scale f) =
  ConstructRowScale nm rows x.cols x.rowStride x.colStride x.offset f
rowConstruction nm rows x (Sum contract seed res) =
  ConstructRowSum nm rows x.cols x.rowStride x.colStride x.offset contract seed (toRowResultSpec res)

export
weightedConstruction : String -> RowExtent -> Bits64 -> KernelConstruction
weightedConstruction = ConstructWeightedRows

export
rowGraph : String -> RowExtent -> TensorBindingDesc -> RowAction -> FnGraph
rowGraph nm rows x action = sourceGraph (constructKernel (rowConstruction nm rows x action))

||| Each row owns one result. Equal adjacent offsets return the seed.
export
weightedGraph : String -> RowExtent -> Bits64 -> FnGraph
weightedGraph nm rows bits = sourceGraph (constructKernel (weightedConstruction nm rows bits))
