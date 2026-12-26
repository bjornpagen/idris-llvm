-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Lower array operations into ordered range and reduction regions.
module Array.Device.Graph

import Array.ML.Ops
import Data.Vect
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import public UOp.Schedule.Apply
import UOp.Types

%default total

||| Both consumers read the original backing. A transpose exchanges
||| coefficients, and a broadcast has a zero coefficient.
public export
data RowAction = Scale Bits64 | Sum FpContract Bits64 (RowResult Bits64)

scaleInto : RegionId -> UOpId -> Bits64 -> UOpId -> UOpId -> BuildM UOpId
scaleInto r dst bits index val = do
  factor <- emitFloatBits TF32 bits r
  scaled <- emitAlu AluFMul TF32 r [val, factor]
  emitStore r dst index scaled

-- The writer closes over the result parameters of this signature.
-- Every store consumes the same completed reduction directly.
data RowBody = MapBody UOpId Bits64
             | FoldBody FpContract Bits64 (RegionId -> UOpId -> Operand TF32 -> BuildM (List UOpId))

export
rowGraph : String -> RowExtent -> TensorBindingDesc -> RowAction -> FnGraph
rowGraph nm rows x action =
  let src = (TLArray 1 TF32, Borrow)
      out = (TLArray 1 TF32, Unique)
  in case action of
       Scale f => arrayKernel nm rows [src, out] $ \[buf, dst] => build buf (MapBody dst f)
       Sum contract seed RawRows => arrayKernel nm rows [src, out] $ \[buf, dst] =>
         build buf (FoldBody contract seed (\r, i, red => pure <$> emitStore r dst i red.ref))
       Sum contract seed (ScaledRows f) => arrayKernel nm rows [src, out] $ \[buf, dst] =>
         build buf (FoldBody contract seed (\r, i, red => pure <$> scaleInto r dst f i red.ref))
       Sum contract seed (BothRows f) => arrayKernel nm rows [src, out, out] $ \[buf, raw, dst] =>
         build buf (FoldBody contract seed (\r, i, red => do
           st <- emitStore r raw i red.ref
           scaled <- scaleInto r dst f i red.ref
           pure [st, scaled]))
  where
    build : UOpId -> RowBody -> UOpId -> BuildM (UOpId, List RegionNode)
    build src body m = do
       n <- extent x.cols rootId
       let samePitch = x.rowStride == x.cols
           directColumn = x.offset == 0 && x.colStride == 1
       rs <- if samePitch then pure n.ref else rootNat x.rowStride
       (row ** idx) <- gridAxis
       let i = idx.counter
       (col ** j) <- gridAxis
       ix <- if directColumn
         then rowIndex col i rs j.counter
         else do
           [cs, off] <- rootDims [x.colStride, x.offset]
           cj <- emitAlu AluMul i64T col [j.counter, cs]
           base <- rowIndex col i rs cj
           emitAlu AluAdd i64T col [base, off]
       val <- loadValue TF32 col src ix
       (stmts, inner) <- case body of
         MapBody dst bits => do
           -- The fresh output uses i * n + j, irrespective of the source view.
           out <- if samePitch && directColumn then pure ix else rowIndex col i n.ref j.counter
           store <- scaleInto col dst bits out val.ref
           (loop, children) <- globalRange row col n.ref j [val.ref, store] []
           pure (the (List UOpId) [loop], children)
         FoldBody contract bits write => do
           seed <- floatValue TF32 bits row
           (red, fold) <- emitReduce contract AcAdd row n seed col j [val.ref] val
           stores <- write row i red
           pure (red.ref :: stores, [fold])
       globalRange rootId row m idx stmts inner

||| Each row owns one result. Equal adjacent offsets return the seed.
export
weightedGraph : String -> RowExtent -> Bits64 -> FnGraph
weightedGraph nm rows bits =
  let ix = (TLArray 1 i64T, Borrow)
      src = (TLArray 1 TF32, Borrow)
  in arrayKernel nm rows [ix, ix, src, src, (TLArray 1 TF32, Unique)] $
       \[offsets, indices, weights, samples, dst], m => do
         one <- rootNat 1
         (row ** rowArg) <- gridAxis
         let i = rowArg.counter
         next <- emitAlu AluAdd i64T row [i, one]
         lo <- emitLoad i64T row offsets i
         hi <- emitLoad i64T row offsets next
         count <- aluValue AluSub i64T row [hi, lo]
         (col ** j) <- gridAxis
         p <- emitAlu AluAdd i64T col [lo, j.counter]
         idx <- emitLoad i64T col indices p
         w <- emitLoad TF32 col weights p
         x <- emitLoad TF32 col samples idx
         term <- aluValue AluFMul TF32 col [x, w]
         seed <- floatValue TF32 bits row
         (red, fold) <- emitReduce fpContractStrict AcAdd row count seed col j [idx, w, x] term
         st <- emitStore row dst i red.ref
         globalRange rootId row m rowArg [lo, hi, red.ref, st] [fold]
