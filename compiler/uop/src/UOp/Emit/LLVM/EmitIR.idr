-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Public facade re-exporting the flat `Linear.ST` pure-Idris LLVM 24 IR emitter
||| (`Types`, `Constants`, `Module`) with zero duplicated state or stub callbacks.
module UOp.Emit.LLVM.EmitIR

import public UOp.Emit.LLVM.Types
import public UOp.Emit.LLVM.Constants
import public UOp.Emit.LLVM.Module

%default total
