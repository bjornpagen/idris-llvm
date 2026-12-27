-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| PTX source and binding plans for one batch of authorized launches.
||| Assembly and device admission still require their own resource facts.
module UOp.Emit.PTX

import public UOp.Emit.GpuCommon
import public UOp.Emit.PTX.Types
import public UOp.Emit.PTX.Kernel
