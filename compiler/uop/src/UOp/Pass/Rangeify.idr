-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Rangeify axis scheduling (CPU `AxisUpcast` vectorization & Metal/PTX GPU
||| axis/MMA/async-copy promotion), GPU admissibility checking, kernel spec
||| extraction, and top-level `runArraysPassWithStats` orchestration.
module UOp.Pass.Rangeify

import Data.Bits
import Data.List
import Data.Maybe
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Wire
import UOp.Pass.TailLoop
import public UOp.Pass.ArraysFuse

%default total

-- Canonical GPU / Rangeify node flags matching `core/UOp/Types.h`

public export
nfGpuKernel : Bits16
nfGpuKernel = 4

public export
nfAsyncCopy : Bits16
nfAsyncCopy = 64

public export
nfTensorMma : Bits16
nfTensorMma = 128

-- Region ancestry & Rangeify predicates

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

constInt64Val : FnGraph -> UOpId -> Maybe Integer
constInt64Val fg u =
  case lookupNode u fg.nodes of
    Just n =>
      case (n.op, n.arg) of
        (OpConst, ArgConst (CBits w s raw)) => Just (interpBits w s raw)
        _ => Nothing
    Nothing => Nothing

hasInnerRange : FnGraph -> RegionId -> Bool
hasInnerRange fg rgnId = any (\n => n.op == OpRange && n.home == rgnId) fg.nodes

hasUnitStrideAccess : FnGraph -> UOpNode -> Bool
hasUnitStrideAccess fg rangeNd =
  case rangeNd.arg of
    ArgRange _ bodyR =>
      case lookupRegion bodyR fg.regions of
        Nothing => False
        Just body =>
          case body.params of
            [] => False
            (idx :: _) => any (isUnitAccessIn bodyR idx) fg.nodes
    _ => False
  where
    isUnitExpr : UOpId -> UOpId -> Bool
    isUnitExpr idx e =
      if e == idx then True
      else case lookupNode e fg.nodes of
        Just en =>
          case (en.op, en.arg, en.src) of
            (OpAlu, ArgAlu AluAdd, [a, b]) => a == idx || b == idx
            _                              => False
        Nothing => False

    lastSrc : List UOpId -> Maybe UOpId
    lastSrc [] = Nothing
    lastSrc [x] = Just x
    lastSrc (_ :: xs) = lastSrc xs

    isUnitAccessIn : RegionId -> UOpId -> UOpNode -> Bool
    isUnitAccessIn bodyR idx n =
      if not (isDescendantOfRgn fg n.home bodyR) then False
      else case (n.op, n.src) of
        (OpLoad,       _ :: i :: _) => isUnitExpr idx i
        (OpStore,      _ :: i :: _) => isUnitExpr idx i
        (OpArrayIndex, _ :: rest)   => maybe False (isUnitExpr idx) (lastSrc rest)
        _                           => False

isGemmReducePattern : FnGraph -> UOpNode -> Bool
isGemmReducePattern fg redNd =
  case (redNd.op, redNd.arg) of
    (OpReduce, ArgReduce AcAdd bodyR) =>
      if hasFlag redNd.flags nfTensorMma then True
      else if rangeNestingDepth fg redNd.home < 2 then False
      else
        let inBody = filter (\n => isDescendantOfRgn fg n.home bodyR) fg.nodes
            hasMul = any (\n => case (n.op, n.arg) of
                                  (OpAlu, ArgAlu AluFMul) => True
                                  (OpAlu, ArgAlu AluFma)  => True
                                  (OpAlu, ArgAlu AluMul)  => True
                                  _                       => False) inBody
            loads  = length (filter (\n => n.op == OpLoad || n.op == OpArrayIndex) inBody)
        in hasMul && loads >= 2
    _ => False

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

-- Rangeify axis scheduling (CPU SIMD upcast vs Metal/PTX GPU scheduling)

public export
scheduleRangeifyAxes : HwTarget -> FnGraph -> (FnGraph, Nat)
scheduleRangeifyAxes target fg =
  if (target.backend == BackendMetal || target.backend == BackendPTX) && isFnGpuAdmissible fg
    then scheduleGpu fg
    else scheduleCpu fg
  where
    scheduleCpu : FnGraph -> (FnGraph, Nat)
    scheduleCpu f =
      let (ns', cnt) = goCpu f.nodes
      in ({ nodes := ns' } f, cnt)
      where
        stepCpu : UOpNode -> (UOpNode, Nat)
        stepCpu n =
          case (n.op, n.arg) of
            (OpRange, ArgRange AxisLoop bodyR) =>
              if not (hasInnerRange f bodyR) && hasUnitStrideAccess f n
                then ({ arg := ArgRange AxisUpcast bodyR } n, 1)
                else (n, 0)
            (OpRange, ArgRange AxisUpcast _) => (n, 1)
            (OpRange, ArgRange AxisUnroll _) => (n, 1)
            (OpReduce, _)                    => (n, 1)
            _                                => (n, 0)

        goCpu : List UOpNode -> (List UOpNode, Nat)
        goCpu [] = ([], 0)
        goCpu (n :: ns) =
          let (n1, c1) = stepCpu n
              (rs, c2) = goCpu ns
          in (n1 :: rs, c1 + c2)

    scheduleGpu : FnGraph -> (FnGraph, Nat)
    scheduleGpu f =
      let hasLocal  = any (\n => n.op == OpAlloc && n.arg == ArgAlloc AllocLocal) f.nodes
          gemmHomes = mapMaybe (\n => if isGemmReducePattern f n then Just n.home else Nothing) f.nodes
          hasGemm   = not (isNil gemmHomes) ||
                      any (\n => hasFlag n.flags nfTensorMma
                              || (case (n.op, n.arg) of
                                    (OpRange, ArgRange AxisTensor _) => True
                                    _ => False)) f.nodes
          canMma    = hasGemm && target.mmaM > 0 && target.mmaN > 0 && target.mmaK > 0
          (ns', cnt) = goGpu hasLocal gemmHomes canMma f.nodes
      in ({ nodes := ns' } f, cnt)
      where
        stepGpu : Bool -> List RegionId -> Bool -> UOpNode -> (UOpNode, Nat)
        stepGpu hasLocal gemmHomes canMma n =
          case (n.op, n.arg) of
            (OpReduce, _) =>
              let f1 = n.flags .|. nfGpuKernel
                  f2 = if canMma && isGemmReducePattern f n
                         then f1 .|. nfTensorMma .|. (if target.hasAsyncCopy then nfAsyncCopy else 0)
                         else f1
              in ({ flags := f2 } n, 1)
            (OpRange, ArgRange ax bodyR) =>
              let d = rangeNestingDepth f n.home
                  f1 = n.flags .|. nfGpuKernel
                  inGemm = canMma && any (\r => isDescendantOfRgn f r bodyR) gemmHomes
              in if inGemm
                   then let ax1 = if ax == AxisLoop
                                    then (if d == 0 then AxisGlobal else AxisTensor)
                                    else ax
                        in ({ flags := f1 .|. nfTensorMma, arg := ArgRange ax1 bodyR } n, 1)
                   else if ax == AxisLoop
                     then let mExt = case n.src of (e :: _) => constInt64Val f e; [] => Nothing
                              wf   = d > 0 && case mExt of
                                       Just ev => ev > 0 && cast ev <= target.warpWidth && not (hasInnerRange f bodyR)
                                       Nothing => False
                              ax1  = if d == 0 then AxisGlobal else if wf then AxisWarp else AxisLocal
                          in ({ flags := f1, arg := ArgRange ax1 bodyR } n, 1)
                     else ({ flags := f1 } n, 1)
            _ =>
              let asyncOk = target.hasAsyncCopy && (hasLocal || canMma) &&
                            (n.op == OpLoad || n.op == OpArrayIndex ||
                             (n.op == OpAlloc && n.arg == ArgAlloc AllocLocal))
              in if asyncOk then ({ flags := n.flags .|. nfAsyncCopy } n, 0) else (n, 0)

        goGpu : Bool -> List RegionId -> Bool -> List UOpNode -> (List UOpNode, Nat)
        goGpu _ _ _ [] = ([], 0)
        goGpu hasLocal gemmHomes canMma (n :: ns) =
          let (n1, c1) = stepGpu hasLocal gemmHomes canMma n
              (rs, c2) = goGpu hasLocal gemmHomes canMma ns
          in (n1 :: rs, c1 + c2)

-- Top-level Arrays + Rangeify orchestration

fuseAllBuilds : Nat -> FnGraph -> Nat -> (FnGraph, Nat)
fuseAllBuilds Z fg cnt = (fg, cnt)
fuseAllBuilds (S fuel) fg cnt =
  case fuseOnePullArray fg of
    Nothing  => (fg, cnt)
    Just fg1 => fuseAllBuilds fuel fg1 (S cnt)

lowerAllBuilds : Nat -> FnGraph -> Nat -> (FnGraph, Nat)
lowerAllBuilds Z fg cnt = (fg, cnt)
lowerAllBuilds (S fuel) fg cnt =
  case lowerOneArrayBuild fg of
    Nothing  => (fg, cnt)
    Just fg1 => lowerAllBuilds fuel fg1 (S cnt)

runArraysOnFn : HwTarget -> FnGraph -> (FnGraph, ArraysStats)
runArraysOnFn target fg0 =
  let bound = S (length fg0.nodes)
      (fg1, fusedCnt)   = fuseAllBuilds bound fg0 0
      (fg2, loweredCnt) = lowerAllBuilds bound fg1 0
      movesOk           = verifyLinearMoves fg2
      (fg3, tiledCnt)   = scheduleRangeifyAxes target fg2
      hasKernel         = (target.backend == BackendMetal || target.backend == BackendPTX)
                          && isFnGpuAdmissible fg3
                          && any (\n => hasFlag n.flags nfGpuKernel || n.op == OpRange || n.op == OpReduce) fg3.nodes
      kCnt : Nat        = if hasKernel then 1 else 0
  in (fg3, MkArraysStats (fusedCnt + loweredCnt) tiledCnt movesOk kCnt)

addArraysStats : ArraysStats -> ArraysStats -> ArraysStats
addArraysStats a b = MkArraysStats
  (a.arrayBuildsLowered  + b.arrayBuildsLowered)
  (a.rangeLoopsTiled     + b.rangeLoopsTiled)
  (a.larrayMovesVerified + b.larrayMovesVerified)
  (a.gpuKernelsExtracted + b.gpuKernelsExtracted)

||| Run pull-array fusion, `OpArrayBuild` lowering, linear move verification,
||| and Rangeify axis scheduling across every function in `mod`.
public export
runArraysPassWithStats : HwTarget -> UIRModule -> (UIRModule, ArraysStats)
runArraysPassWithStats target mod =
  let (fns', st) = go mod.fns
  in ({ fns := fns' } mod, st)
  where
    go : List FnGraph -> (List FnGraph, ArraysStats)
    go [] = ([], zeroArraysStats)
    go (fg :: rest) =
      let (fg1, s1) = runArraysOnFn target fg
          (rs1, s2) = go rest
      in (fg1 :: rs1, addArraysStats s1 s2)

public export
runArraysPass : HwTarget -> UIRModule -> UIRModule
runArraysPass target mod = Builtin.fst (runArraysPassWithStats target mod)
