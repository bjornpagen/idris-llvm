-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Apple Metal 4 renderer for a batch of checked kernels on one profile.
module UOp.Emit.Metal

import public UOp.Emit.GpuCommon
import public UOp.Emit.Metal.Types
import public UOp.Emit.Metal.Expr
import public UOp.Emit.Metal.Mma
import public UOp.Emit.Metal.Reduce
import public UOp.Emit.Metal.Kernel

%default total
