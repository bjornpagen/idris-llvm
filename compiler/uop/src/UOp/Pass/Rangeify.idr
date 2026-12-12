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
import UOp.Wire
import public UOp.Pass.ArraysFuse

%default total

-- Flags set by explicit graph builders and schedule application.

public export
nfGpuKernel : Bits16
nfGpuKernel = 4

public export
nfAsyncCopy : Bits16
nfAsyncCopy = 64

public export
nfTensorMma : Bits16
nfTensorMma = 128

-- Region ancestry for schedule application

public export
isDescendantOfRgn : FnGraph -> RegionId -> RegionId -> Bool
isDescendantOfRgn fg child anc = go (S (length fg.regions)) child
  where
    go : Nat -> RegionId -> Bool
    go Z _ = False
    go (S fuel) cur =
      if cur == anc then True
      else case lookupRegion cur fg.regions of
        Nothing => False
        Just rn => case rn.parent of
          Nothing => False
          Just p  => go fuel p

public export
rangeNestingDepth : FnGraph -> RegionId -> Nat
rangeNestingDepth fg startR = go (S (length fg.regions)) startR 0
  where
    go : Nat -> RegionId -> Nat -> Nat
    go Z _ acc = acc
    go (S fuel) cur acc =
      case lookupRegion cur fg.regions of
        Nothing => acc
        Just rn =>
          let acc1 = if rn.kind == RgnRangeBody then S acc else acc
          in case rn.parent of
            Nothing => acc1
            Just p  => go fuel p acc1

-- GPU admissibility check (zero-GC, closed-op predicate over `UOp.TargetProofs`)

public export
isFnGpuAdmissible : FnGraph -> Bool
isFnGpuAdmissible fg =
  if isNil fg.nodes || isNil fg.regions || not (isGpuParamTy fg.retTy) then False
  else all (\(t, _) => isGpuParamTy t) fg.params
       && all nodeGpuOk fg.nodes
  where
    nodeGpuOk : UOpNode -> Bool
    nodeGpuOk n =
      gpuOpAllowed n.op
      && isGpuParamTy n.ty
      && (n.op /= OpConst || isGpuScalarTy n.ty)
      && (case (n.op, n.arg) of
            (OpAlloc, ArgAlloc AllocLocal)  => True
            (OpAlloc, ArgAlloc AllocShared) => True
            (OpAlloc, _)                    => False
            _                              => True)

||| Machine-checked invariant: every GPU scalar type is automatically a valid GPU parameter type.
public export
gpuScalarIsParamTy : (t : Ty) -> isGpuScalarTy t = True -> isGpuParamTy t = True
gpuScalarIsParamTy TUnit        _ = Refl
gpuScalarIsParamTy TBool        _ = Refl
gpuScalarIsParamTy (TInt _ _)   _ = Refl
gpuScalarIsParamTy TF64         _ = Refl
gpuScalarIsParamTy TF32         _ = Refl
gpuScalarIsParamTy TF16         _  = Refl
gpuScalarIsParamTy TBF16        _  = Refl
gpuScalarIsParamTy TF8E4M3      _  = Refl
gpuScalarIsParamTy TF8E5M2      _  = Refl
gpuScalarIsParamTy (TPacked4 _) _  = Refl
gpuScalarIsParamTy (TVec _ _)   ok = ok
gpuScalarIsParamTy TChar        h = absurd h
gpuScalarIsParamTy TBig         h = absurd h
gpuScalarIsParamTy TStr         h = absurd h
gpuScalarIsParamTy TBuilder     h = absurd h
gpuScalarIsParamTy THandle      h = absurd h
gpuScalarIsParamTy (TSum _)     h = absurd h
gpuScalarIsParamTy (TProd _)    h = absurd h
gpuScalarIsParamTy (TArray _ _) h = absurd h
gpuScalarIsParamTy (TLArray _ _) h = absurd h
gpuScalarIsParamTy TBuffer      h = absurd h
gpuScalarIsParamTy (TIORef _)   h = absurd h
gpuScalarIsParamTy (TIOArray _) h = absurd h
gpuScalarIsParamTy (TClosure _) h = absurd h
gpuScalarIsParamTy (TMemo _)    h = absurd h
gpuScalarIsParamTy (THolePtr _) h = absurd h
gpuScalarIsParamTy TReuseTok    h = absurd h
gpuScalarIsParamTy (TForeign _) h = absurd h

-- Each successful fusion or materialization consumes exactly one build.
-- No other node creates work. Exhaust fusion before choosing storage.
lowerBuilds : List UOpNode -> FnGraph -> Nat -> (FnGraph, Nat)
lowerBuilds [] fg cnt = (fg, cnt)
lowerBuilds (_ :: rest) fg cnt =
  case lowerOneArrayBuild fg of
    Nothing => (fg, cnt)
    Just next => lowerBuilds rest next (S cnt)

fuseBuilds : List UOpNode -> FnGraph -> Nat -> (FnGraph, Nat)
fuseBuilds [] fg cnt = (fg, cnt)
fuseBuilds pending@(_ :: rest) fg cnt =
  case fuseOnePullArray fg of
    Nothing => lowerBuilds pending fg cnt
    Just next => fuseBuilds rest next (S cnt)

runArraysOnFn : FnGraph -> (FnGraph, ArraysStats)
runArraysOnFn fg =
  let (lowered, count) = fuseBuilds (filter (\n => n.op == OpArrayBuild) fg.nodes) fg 0
  in (lowered, MkArraysStats count 0 (verifyLinearMoves lowered) 0)

addArraysStats : ArraysStats -> ArraysStats -> ArraysStats
addArraysStats a b = MkArraysStats
  (a.arrayBuildsLowered  + b.arrayBuildsLowered)
  (a.rangeLoopsTiled     + b.rangeLoopsTiled)
  (a.larrayMovesVerified + b.larrayMovesVerified)
  (a.gpuKernelsExtracted + b.gpuKernelsExtracted)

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
