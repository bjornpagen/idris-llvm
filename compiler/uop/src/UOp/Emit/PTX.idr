-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| The selected PTX tier indexes both the kernel and its launch plan.
||| Assembly and device admission still require their own resource facts.
module UOp.Emit.PTX

import public UOp.Emit.GpuCommon
import public UOp.Emit.PTX.Types
import public UOp.Emit.PTX.Alu
import public UOp.Emit.PTX.Mma
import public UOp.Emit.PTX.Reduce
import public UOp.Emit.PTX.Kernel
