-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Recover semantic ranges before ownership and late tail lowering.
||| Physical axis bindings belong to a checked implementation decision.
module UOp.Pass.Rangeify

import Data.List
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.TargetProofs
import UOp.Typed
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

addArraysStats : ArraysStats -> ArraysStats -> ArraysStats
addArraysStats a b = MkArraysStats
  (a.arrayBuildsLowered  + b.arrayBuildsLowered)
  (a.larrayMovesVerified + b.larrayMovesVerified)

||| Only explicit counted domains and array builds have known bounds here.
||| Recursive calls survive to memory planning. Late tail lowering can then
||| preserve ownership, drops and frame obligations. Counting a kernel or a
||| tile requires a consumer that actually implements it.
public export
runArraysPassWithStats : HwTarget -> UIRModule -> (UIRModule, ArraysStats)
runArraysPassWithStats _ mod =
  let (fns', st) = go mod.fns
  in ({ fns := fns' } mod, st)
  where
    go : List FnGraph -> (List FnGraph, ArraysStats)
    go [] = ([], zeroArraysStats)
    go (fg :: rest) =
      let (fg1, s1) = runArraysOnFn fg
          (rs1, s2) = go rest
      in (fg1 :: rs1, addArraysStats s1 s2)
