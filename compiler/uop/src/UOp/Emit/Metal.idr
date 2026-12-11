-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Public facade for the pure-Idris Apple Metal GPU backend (`metal-m2` MSL 3.2,
||| bleeding-edge `metal-m6` `bfloat` / `64x128` 4x4 WMMA / `MTLResidencySet`,
||| Metal 4 cooperative tensor `mpp::tensor_ops::matmul2d`, and 1-pass SDPA /
||| Softmax / LayerNorm / SIMDgroup warp reductions).
module UOp.Emit.Metal

import public UOp.Emit.GpuCommon
import public UOp.Emit.Metal.Types
import public UOp.Emit.Metal.Expr
import public UOp.Emit.Metal.Mma
import public UOp.Emit.Metal.Reduce
import public UOp.Emit.Metal.Kernel

%default total
