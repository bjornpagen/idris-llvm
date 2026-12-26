-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Recover semantic ranges before ownership and late tail lowering.
||| Physical axis bindings belong to a checked implementation decision.
module UOp.Pass.Rangeify

import Data.List
import UOp.Arena
import UOp.Op
import UOp.TargetProofs
import UOp.Types
import public UOp.Pass.ArraysFuse

%default total

-- GPU admissibility check (zero-GC, closed-op predicate over `UOp.TargetProofs`)

public export
isFnGpuAdmissible : FnGraph -> Bool
isFnGpuAdmissible fg =
  if isNil fg.nodes || isNil fg.regions || not (isGpuParamTy fg.retTy) then False
  else all (\r => all (isGpuParamTy . argTy) r.args) fg.regions
       && all nodeGpuOk fg.nodes
  where
    nodeGpuOk : UOpNode -> Bool
    nodeGpuOk n =
      gpuOpAllowed n.op
      && isGpuParamTy n.ty
      && (n.op /= OpConst || isGpuScalarTy n.ty)
      && (case n.instr of
            InstAlloc a => isGpuAllocKind a
            _ => True)

||| Machine-checked invariant: every GPU scalar type is automatically a valid GPU parameter type.
public export
0 gpuScalarIsParamTy : (t : Ty) -> isGpuScalarTy t = True -> isGpuParamTy t = True
gpuScalarIsParamTy = UOp.TargetProofs.gpuScalarIsParamTy
