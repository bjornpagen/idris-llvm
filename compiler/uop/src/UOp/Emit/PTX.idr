-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Public facade for the pure-Idris NVIDIA Ampere `sm_86` (RTX 3090) PTX ISA 8.0
||| backend (`cp.async.cg.shared.global`, `ldmatrix.sync.aligned`,
||| `mma.sync.aligned.m16n8k16`, 48B bank-free shared memory, `shfl.sync.bfly.b32`,
||| `ex2.approx.ftz.f32`, fused epilogues, 1-pass Softmax/LayerNorm, zero `.local` spills).
module UOp.Emit.PTX

import public UOp.Emit.GpuCommon
import public UOp.Emit.PTX.Types
import public UOp.Emit.PTX.Alu
import public UOp.Emit.PTX.Mma
import public UOp.Emit.PTX.Reduce
import public UOp.Emit.PTX.Kernel

%default total
