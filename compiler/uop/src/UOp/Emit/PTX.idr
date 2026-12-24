-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Public facade for the unified pure-Idris NVIDIA PTX backend covering all
||| three admitted profiles: Ampere `sm_86` (key 21, PTX 8.0), Datacenter
||| Blackwell `sm_100a` (key 22, PTX 8.7), and Client/Workstation Blackwell
||| `sm_120a` (key 23, PTX 8.7). Single target authority, checked launch &
||| binding plans, zero `.local` spills, zero tier-implied interconnect.
module UOp.Emit.PTX

import public UOp.Emit.GpuCommon
import public UOp.Emit.PTX.Types
import public UOp.Emit.PTX.Alu
import public UOp.Emit.PTX.Mma
import public UOp.Emit.PTX.Reduce
import public UOp.Emit.PTX.Kernel
