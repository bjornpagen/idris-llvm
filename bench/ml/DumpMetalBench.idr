-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Standalone pure-Idris Metal shader dumper for live Apple Silicon GPU
||| benchmarking (`bench/ml/`). Constructs verified UOp `FnGraph`s and emits
||| real `.metal` source files strictly through `UOp.Emit.Metal` with zero
||| hand-edited shader overrides.
module DumpMetalBench

import Data.Bits
import Data.List
import Data.Maybe
import System
import System.File
import UOp.Arena
import UOp.Bits
import UOp.Emit.GpuCommon
import UOp.Emit.Metal
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Wire

%default total

i64T : Ty
i64T = TInt W64 Signed

appendFreshNode : Op -> Bits16 -> Ty -> RegionId -> List UOpId -> ArgPayload -> FnGraph -> (UOpId, FnGraph)
appendFreshNode op fl ty home src arg fg =
  let nid = foldl (\m, n => max m (S n.nodeId)) 0 fg.nodes
      nd  = MkUOpNode nid op fl ty home src arg
  in (nid, { nodes := fg.nodes ++ [nd] } fg)

mkZero : Ty -> RegionId -> FnGraph -> (UOpId, FnGraph)
mkZero TF64 r fg = appendFreshNode OpConst 0 TF64 r [] (ArgConst (CF64 f64PosZeroBits)) fg
mkZero (TInt w s) r fg = appendFreshNode OpConst 0 (TInt w s) r [] (ArgConst (CBits w s 0)) fg
mkZero t r fg =
  let (z64, f1) = appendFreshNode OpConst 0 TF64 r [] (ArgConst (CF64 f64PosZeroBits)) fg
  in appendFreshNode OpCast 0 t r [z64] (ArgCast CastNumNarrow) f1

mkUnitRet : RegionId -> FnGraph -> (UOpId, FnGraph)
mkUnitRet r fg =
  let (u, f1) = appendFreshNode OpConst 0 TUnit r [] (ArgConst CUnit) fg
  in appendFreshNode OpReturn 0 TUnit r [u] ArgNone f1

||| SAXPY kernel: `for i in 0..N: y[i] = fma(alpha, x[i], y[i])`.
mkSaxpyFn : FnGraph
mkSaxpyFn =
  let fArr = TLArray 1 TF32
      fg0  = MkFnGraph "saxpy_f32" [(fArr, Borrow), (fArr, Borrow), (TF32, Borrow), (i64T, Borrow)] TUnit 0 [] []
      (pX,  f1) = appendFreshNode OpParam 0 fArr 0 [] (ArgParamSlot 0 Borrow) fg0
      (pY,  f2) = appendFreshNode OpParam 0 fArr 0 [] (ArgParamSlot 1 Borrow) f1
      (pA,  f3) = appendFreshNode OpParam 0 TF32 0 [] (ArgParamSlot 2 Borrow) f2
      (pN,  f4) = appendFreshNode OpParam 0 i64T 0 [] (ArgParamSlot 3 Borrow) f3
      (pI,  f5) = appendFreshNode OpParam 0 i64T 1 [] (ArgParamSlot 0 Borrow) f4
      (ldX, f6) = appendFreshNode OpLoad  0 TF32 1 [pX, pI] (ArgLoad LoadBorrow) f5
      (ldY, f7) = appendFreshNode OpLoad  0 TF32 1 [pY, pI] (ArgLoad LoadBorrow) f6
      (fm,  f8) = appendFreshNode OpAlu   0 TF32 1 [pA, ldX, ldY] (ArgAlu AluFma) f7
      (stY, f9) = appendFreshNode OpStore 0 TUnit 1 [pY, pI, fm] (ArgStore StoreRaw) f8
      (r1t,f10) = mkUnitRet 1 f9
      (rng,f11) = appendFreshNode OpRange nfGpuKernelFlag TUnit 0 [pN] (ArgRange AxisGlobal 1) f10
      (r0t,f12) = mkUnitRet 0 f11
      rgns = [ MkRegionNode 0 Nothing  RgnFnBody    [pX, pY, pA, pN] [rng]          r0t
             , MkRegionNode 1 (Just 0) RgnRangeBody [pI]             [ldX, ldY, stY] r1t ]
  in { regions := rgns } f12

||| GEMM kernel: `C[i,j] = sum_k A[i,k] * B[k,j]` with explicit `(A, B, C, M, N, K)`.
mkGemmParamFn : String -> Ty -> Ty -> FnGraph
mkGemmParamFn nm inTy outTy =
  let aT  = TLArray 1 inTy
      cT  = TLArray 1 outTy
      fg0 = MkFnGraph nm [(aT, Borrow), (aT, Borrow), (cT, Borrow), (i64T, Borrow), (i64T, Borrow), (i64T, Borrow)] TUnit 0 [] []
      (pA,  f1) = appendFreshNode OpParam 0 aT   0 [] (ArgParamSlot 0 Borrow) fg0
      (pB,  f2) = appendFreshNode OpParam 0 aT   0 [] (ArgParamSlot 1 Borrow) f1
      (pC,  f3) = appendFreshNode OpParam 0 cT   0 [] (ArgParamSlot 2 Borrow) f2
      (pM,  f4) = appendFreshNode OpParam 0 i64T 0 [] (ArgParamSlot 3 Borrow) f3
      (pN,  f5) = appendFreshNode OpParam 0 i64T 0 [] (ArgParamSlot 4 Borrow) f4
      (pK,  f6) = appendFreshNode OpParam 0 i64T 0 [] (ArgParamSlot 5 Borrow) f5
      (pI,  f7) = appendFreshNode OpParam 0 i64T 1 [] (ArgParamSlot 0 Borrow) f6
      (pJ,  f8) = appendFreshNode OpParam 0 i64T 2 [] (ArgParamSlot 0 Borrow) f7
      (z0,  f9) = mkZero outTy 2 f8
      (pKi,f10) = appendFreshNode OpParam 0 i64T 3 [] (ArgParamSlot 0 Borrow) f9
      (iK, f11) = appendFreshNode OpAlu   0 i64T 3 [pI, pK] (ArgAlu AluMul) f10
      (aIx,f12) = appendFreshNode OpAlu   0 i64T 3 [iK, pKi] (ArgAlu AluAdd) f11
      (aV, f13) = appendFreshNode OpLoad  0 inTy 3 [pA, aIx] (ArgLoad LoadBorrow) f12
      (kN, f14) = appendFreshNode OpAlu   0 i64T 3 [pKi, pN] (ArgAlu AluMul) f13
      (bIx,f15) = appendFreshNode OpAlu   0 i64T 3 [kN, pJ] (ArgAlu AluAdd) f14
      (bV, f16) = appendFreshNode OpLoad  0 inTy 3 [pB, bIx] (ArgLoad LoadBorrow) f15
      (aW, f17) = if inTy == outTy then (aV, f16) else appendFreshNode OpCast 0 outTy 3 [aV] (ArgCast CastNumWiden) f16
      (bW, f18) = if inTy == outTy then (bV, f17) else appendFreshNode OpCast 0 outTy 3 [bV] (ArgCast CastNumWiden) f17
      (pr, f19) = appendFreshNode OpAlu   0 outTy 3 [aW, bW] (ArgAlu AluFMul) f18
      (r3t,f20) = appendFreshNode OpReturn 0 TUnit 3 [pr] ArgNone f19
      (red,f21) = appendFreshNode OpReduce (nfGpuKernelFlag .|. nfTensorMmaFlag) outTy 2 [pK, z0] (ArgReduce AcAdd 3) f20
      (iN, f22) = appendFreshNode OpAlu   0 i64T 2 [pI, pN] (ArgAlu AluMul) f21
      (cIx,f23) = appendFreshNode OpAlu   0 i64T 2 [iN, pJ] (ArgAlu AluAdd) f22
      (stC,f24) = appendFreshNode OpStore 0 TUnit 2 [pC, cIx, red] (ArgStore StoreRaw) f23
      (r2t,f25) = mkUnitRet 2 f24
      (rnN,f26) = appendFreshNode OpRange (nfGpuKernelFlag .|. nfTensorMmaFlag) TUnit 1 [pN] (ArgRange AxisTensor 2) f25
      (r1t,f27) = mkUnitRet 1 f26
      (rnM,f28) = appendFreshNode OpRange (nfGpuKernelFlag .|. nfTensorMmaFlag) TUnit 0 [pM] (ArgRange AxisGlobal 1) f27
      (r0t,f29) = mkUnitRet 0 f28
      rgns = [ MkRegionNode 0 Nothing  RgnFnBody     [pA, pB, pC, pM, pN, pK] [rnM]      r0t
             , MkRegionNode 1 (Just 0) RgnRangeBody  [pI]                     [rnN]      r1t
             , MkRegionNode 2 (Just 1) RgnRangeBody  [pJ]                     [red, stC] r2t
             , MkRegionNode 3 (Just 2) RgnReduceBody [pKi]                    [aV, bV]   r3t ]
  in { regions := rgns } f29

||| Fused GEMM + Bias + ReLU epilogue kernel (`C[i,j] = max(0, (A*B)[i,j] + bias[j])`).
mkGemmBiasReluFusedFn : String -> Ty -> FnGraph
mkGemmBiasReluFusedFn nm elemTy =
  let arrT = TLArray 1 elemTy
      fg0  = MkFnGraph nm [(arrT, Borrow), (arrT, Borrow), (arrT, Borrow), (arrT, Borrow),
                           (i64T, Borrow), (i64T, Borrow), (i64T, Borrow)] TUnit 0 [] []
      (pA,  f1) = appendFreshNode OpParam 0 arrT 0 [] (ArgParamSlot 0 Borrow) fg0
      (pB,  f2) = appendFreshNode OpParam 0 arrT 0 [] (ArgParamSlot 1 Borrow) f1
      (pC,  f3) = appendFreshNode OpParam 0 arrT 0 [] (ArgParamSlot 2 Borrow) f2
      (pBi, f4) = appendFreshNode OpParam 0 arrT 0 [] (ArgParamSlot 3 Borrow) f3
      (pM,  f5) = appendFreshNode OpParam 0 i64T 0 [] (ArgParamSlot 4 Borrow) f4
      (pN,  f6) = appendFreshNode OpParam 0 i64T 0 [] (ArgParamSlot 5 Borrow) f5
      (pK,  f7) = appendFreshNode OpParam 0 i64T 0 [] (ArgParamSlot 6 Borrow) f6
      (pI,  f8) = appendFreshNode OpParam 0 i64T 1 [] (ArgParamSlot 0 Borrow) f7
      (pJ,  f9) = appendFreshNode OpParam 0 i64T 2 [] (ArgParamSlot 0 Borrow) f8
      (z0, f10) = mkZero elemTy 2 f9
      (pKi,f11) = appendFreshNode OpParam 0 i64T 3 [] (ArgParamSlot 0 Borrow) f10
      (iK, f12) = appendFreshNode OpAlu   0 i64T 3 [pI, pK] (ArgAlu AluMul) f11
      (aIx,f13) = appendFreshNode OpAlu   0 i64T 3 [iK, pKi] (ArgAlu AluAdd) f12
      (aV, f14) = appendFreshNode OpLoad  0 elemTy 3 [pA, aIx] (ArgLoad LoadBorrow) f13
      (kN, f15) = appendFreshNode OpAlu   0 i64T 3 [pKi, pN] (ArgAlu AluMul) f14
      (bIx,f16) = appendFreshNode OpAlu   0 i64T 3 [kN, pJ] (ArgAlu AluAdd) f15
      (bV, f17) = appendFreshNode OpLoad  0 elemTy 3 [pB, bIx] (ArgLoad LoadBorrow) f16
      (pr, f18) = appendFreshNode OpAlu   0 elemTy 3 [aV, bV] (ArgAlu AluFMul) f17
      (r3t,f19) = appendFreshNode OpReturn 0 TUnit 3 [pr] ArgNone f18
      (red,f20) = appendFreshNode OpReduce (nfGpuKernelFlag .|. nfTensorMmaFlag) elemTy 2 [pK, z0] (ArgReduce AcAdd 3) f19
      (ldB,f21) = appendFreshNode OpLoad  0 elemTy 2 [pBi, pJ] (ArgLoad LoadBorrow) f20
      (adB,f22) = appendFreshNode OpAlu   0 elemTy 2 [red, ldB] (ArgAlu AluFAdd) f21
      (zR, f23) = mkZero elemTy 2 f22
      (rel,f24) = appendFreshNode OpAlu   0 elemTy 2 [adB, zR] (ArgAlu AluMax) f23
      (iN, f25) = appendFreshNode OpAlu   0 i64T 2 [pI, pN] (ArgAlu AluMul) f24
      (cIx,f26) = appendFreshNode OpAlu   0 i64T 2 [iN, pJ] (ArgAlu AluAdd) f25
      (stC,f27) = appendFreshNode OpStore 0 TUnit 2 [pC, cIx, rel] (ArgStore StoreRaw) f26
      (r2t,f28) = mkUnitRet 2 f27
      (rnN,f29) = appendFreshNode OpRange (nfGpuKernelFlag .|. nfTensorMmaFlag) TUnit 1 [pN] (ArgRange AxisTensor 2) f28
      (r1t,f30) = mkUnitRet 1 f29
      (rnM,f31) = appendFreshNode OpRange (nfGpuKernelFlag .|. nfTensorMmaFlag) TUnit 0 [pM] (ArgRange AxisGlobal 1) f30
      (r0t,f32) = mkUnitRet 0 f31
      rgns = [ MkRegionNode 0 Nothing  RgnFnBody     [pA, pB, pC, pBi, pM, pN, pK] [rnM]           r0t
             , MkRegionNode 1 (Just 0) RgnRangeBody  [pI]                          [rnN]           r1t
             , MkRegionNode 2 (Just 1) RgnRangeBody  [pJ]                          [red, ldB, stC] r2t
             , MkRegionNode 3 (Just 2) RgnReduceBody [pKi]                         [aV, bV]        r3t ]
  in { regions := rgns } f32

||| Batch=1 GEMV kernel: `y[row] = sum_k W[row, k] * x[k]` (accumulated in FP32).
mkGemvFn : String -> Ty -> Ty -> FnGraph
mkGemvFn nm inTy outTy =
  let wT  = TLArray 1 inTy
      yT  = TLArray 1 outTy
      fg0 = MkFnGraph nm [(wT, Borrow), (wT, Borrow), (yT, Borrow), (i64T, Borrow), (i64T, Borrow)] TUnit 0 [] []
      (pW,   f1) = appendFreshNode OpParam 0 wT   0 [] (ArgParamSlot 0 Borrow) fg0
      (pX,   f2) = appendFreshNode OpParam 0 wT   0 [] (ArgParamSlot 1 Borrow) f1
      (pY,   f3) = appendFreshNode OpParam 0 yT   0 [] (ArgParamSlot 2 Borrow) f2
      (pM,   f4) = appendFreshNode OpParam 0 i64T 0 [] (ArgParamSlot 3 Borrow) f3
      (pK,   f5) = appendFreshNode OpParam 0 i64T 0 [] (ArgParamSlot 4 Borrow) f4
      (pRow, f6) = appendFreshNode OpParam 0 i64T 1 [] (ArgParamSlot 0 Borrow) f5
      (z0,   f7) = mkZero TF32 1 f6
      (pKi,  f8) = appendFreshNode OpParam 0 i64T 2 [] (ArgParamSlot 0 Borrow) f7
      (rK,   f9) = appendFreshNode OpAlu   0 i64T 2 [pRow, pK] (ArgAlu AluMul) f8
      (wIx, f10) = appendFreshNode OpAlu   0 i64T 2 [rK, pKi]  (ArgAlu AluAdd) f9
      (ldW, f11) = appendFreshNode OpLoad  0 inTy 2 [pW, wIx]  (ArgLoad LoadBorrow) f10
      (ldX, f12) = appendFreshNode OpLoad  0 inTy 2 [pX, pKi]  (ArgLoad LoadBorrow) f11
      (wF,  f13) = if inTy == TF32 then (ldW, f12) else appendFreshNode OpCast 0 TF32 2 [ldW] (ArgCast CastNumWiden) f12
      (xF,  f14) = if inTy == TF32 then (ldX, f13) else appendFreshNode OpCast 0 TF32 2 [ldX] (ArgCast CastNumWiden) f13
      (pr,  f15) = appendFreshNode OpAlu   0 TF32 2 [wF, xF]   (ArgAlu AluFMul) f14
      (r2t, f16) = appendFreshNode OpReturn 0 TUnit 2 [pr] ArgNone f15
      (red, f17) = appendFreshNode OpReduce nfGpuKernelFlag TF32 1 [pK, z0] (ArgReduce AcAdd 2) f16
      (res, f18) = if outTy == TF32 then (red, f17) else appendFreshNode OpCast 0 outTy 1 [red] (ArgCast CastNumNarrow) f17
      (stY, f19) = appendFreshNode OpStore 0 TUnit 1 [pY, pRow, res] (ArgStore StoreRaw) f18
      (r1t, f20) = mkUnitRet 1 f19
      (rnM, f21) = appendFreshNode OpRange nfGpuKernelFlag TUnit 0 [pM] (ArgRange AxisGlobal 1) f20
      (r0t, f22) = mkUnitRet 0 f21
      rgns = [ MkRegionNode 0 Nothing  RgnFnBody     [pW, pX, pY, pM, pK] [rnM]      r0t
             , MkRegionNode 1 (Just 0) RgnRangeBody  [pRow]               [red, stY] r1t
             , MkRegionNode 2 (Just 1) RgnReduceBody [pKi]                [ldW, ldX] r2t ]
  in { regions := rgns } f22

||| Row-wise Softmax graph lowered by `UOp.Emit.Metal.Reduce` to 1-pass vec4 online softmax.
mkSoftmaxFn : String -> Ty -> FnGraph
mkSoftmaxFn nm elemTy =
  let arrT = TLArray 1 elemTy
      fg0  = MkFnGraph nm [(arrT, Borrow), (arrT, Borrow), (i64T, Borrow), (i64T, Borrow)] TUnit 0 [] []
      (pX,   f1) = appendFreshNode OpParam 0 arrT 0 [] (ArgParamSlot 0 Borrow) fg0
      (pO,   f2) = appendFreshNode OpParam 0 arrT 0 [] (ArgParamSlot 1 Borrow) f1
      (pR,   f3) = appendFreshNode OpParam 0 i64T 0 [] (ArgParamSlot 2 Borrow) f2
      (pC,   f4) = appendFreshNode OpParam 0 i64T 0 [] (ArgParamSlot 3 Borrow) f3
      (pRow, f5) = appendFreshNode OpParam 0 i64T 1 [] (ArgParamSlot 0 Borrow) f4
      (rOff, f6) = appendFreshNode OpAlu   0 i64T 1 [pRow, pC] (ArgAlu AluMul) f5
      (z0,   f7) = mkZero elemTy 1 f6
      (z1,   f8) = mkZero elemTy 1 f7
      (c1,   f9) = appendFreshNode OpParam 0 i64T 2 [] (ArgParamSlot 0 Borrow) f8
      (ix1, f10) = appendFreshNode OpAlu   0 i64T 2 [rOff, c1] (ArgAlu AluAdd) f9
      (ld1, f11) = appendFreshNode OpLoad  0 elemTy 2 [pX, ix1] (ArgLoad LoadBorrow) f10
      (r2t, f12) = appendFreshNode OpReturn 0 TUnit 2 [ld1] ArgNone f11
      (rMax,f13) = appendFreshNode OpReduce nfGpuKernelFlag elemTy 1 [pC, z0] (ArgReduce AcMax 2) f12
      (c2,  f14) = appendFreshNode OpParam 0 i64T 3 [] (ArgParamSlot 0 Borrow) f13
      (ix2, f15) = appendFreshNode OpAlu   0 i64T 3 [rOff, c2] (ArgAlu AluAdd) f14
      (ld2, f16) = appendFreshNode OpLoad  0 elemTy 3 [pX, ix2] (ArgLoad LoadBorrow) f15
      (df2, f17) = appendFreshNode OpAlu   0 elemTy 3 [ld2, rMax] (ArgAlu AluFSub) f16
      (ex2, f18) = appendFreshNode OpAlu   0 elemTy 3 [df2] (ArgAlu AluExp) f17
      (r3t, f19) = appendFreshNode OpReturn 0 TUnit 3 [ex2] ArgNone f18
      (rSum,f20) = appendFreshNode OpReduce nfGpuKernelFlag elemTy 1 [pC, z1] (ArgReduce AcAdd 3) f19
      (c3,  f21) = appendFreshNode OpParam 0 i64T 4 [] (ArgParamSlot 0 Borrow) f20
      (ix3, f22) = appendFreshNode OpAlu   0 i64T 4 [rOff, c3] (ArgAlu AluAdd) f21
      (ld3, f23) = appendFreshNode OpLoad  0 elemTy 4 [pX, ix3] (ArgLoad LoadBorrow) f22
      (df3, f24) = appendFreshNode OpAlu   0 elemTy 4 [ld3, rMax] (ArgAlu AluFSub) f23
      (ex3, f25) = appendFreshNode OpAlu   0 elemTy 4 [df3] (ArgAlu AluExp) f24
      (dv3, f26) = appendFreshNode OpAlu   0 elemTy 4 [ex3, rSum] (ArgAlu AluFDiv) f25
      (st3, f27) = appendFreshNode OpStore 0 TUnit 4 [pO, ix3, dv3] (ArgStore StoreRaw) f26
      (r4t, f28) = mkUnitRet 4 f27
      (rnW, f29) = appendFreshNode OpRange nfGpuKernelFlag TUnit 1 [pC] (ArgRange AxisLocal 4) f28
      (r1t, f30) = mkUnitRet 1 f29
      (rnR, f31) = appendFreshNode OpRange nfGpuKernelFlag TUnit 0 [pR] (ArgRange AxisGlobal 1) f30
      (r0t, f32) = mkUnitRet 0 f31
      rgns = [ MkRegionNode 0 Nothing  RgnFnBody     [pX, pO, pR, pC] [rnR]              r0t
             , MkRegionNode 1 (Just 0) RgnRangeBody  [pRow]           [rMax, rSum, rnW]  r1t
             , MkRegionNode 2 (Just 1) RgnReduceBody [c1]             [ld1]              r2t
             , MkRegionNode 3 (Just 1) RgnReduceBody [c2]             [ld2]              r3t
             , MkRegionNode 4 (Just 1) RgnRangeBody  [c3]             [ld3, st3]         r4t ]
  in { regions := rgns } f32

||| Row-wise LayerNorm graph without affine (`(x - mean) / sqrt(var + eps)`).
mkLayerNormFn : String -> FnGraph
mkLayerNormFn nm =
  let fArr = TLArray 1 TF32
      fg0  = MkFnGraph nm [(fArr, Borrow), (fArr, Borrow), (TF32, Borrow), (i64T, Borrow), (i64T, Borrow)] TUnit 0 [] []
      (pX,   f1) = appendFreshNode OpParam 0 fArr 0 [] (ArgParamSlot 0 Borrow) fg0
      (pO,   f2) = appendFreshNode OpParam 0 fArr 0 [] (ArgParamSlot 1 Borrow) f1
      (pEps, f3) = appendFreshNode OpParam 0 TF32 0 [] (ArgParamSlot 2 Borrow) f2
      (pR,   f4) = appendFreshNode OpParam 0 i64T 0 [] (ArgParamSlot 3 Borrow) f3
      (pC,   f5) = appendFreshNode OpParam 0 i64T 0 [] (ArgParamSlot 4 Borrow) f4
      (pRow, f6) = appendFreshNode OpParam 0 i64T 1 [] (ArgParamSlot 0 Borrow) f5
      (rOff, f7) = appendFreshNode OpAlu   0 i64T 1 [pRow, pC] (ArgAlu AluMul) f6
      (z0,   f8) = mkZero TF32 1 f7
      (z1,   f9) = mkZero TF32 1 f8
      (c1,  f10) = appendFreshNode OpParam 0 i64T 2 [] (ArgParamSlot 0 Borrow) f9
      (ix1, f11) = appendFreshNode OpAlu   0 i64T 2 [rOff, c1] (ArgAlu AluAdd) f10
      (ld1, f12) = appendFreshNode OpLoad  0 TF32 2 [pX, ix1] (ArgLoad LoadBorrow) f11
      (r2t, f13) = appendFreshNode OpReturn 0 TUnit 2 [ld1] ArgNone f12
      (rS1, f14) = appendFreshNode OpReduce nfGpuKernelFlag TF32 1 [pC, z0] (ArgReduce AcAdd 2) f13
      (cF,  f15) = appendFreshNode OpCast  0 TF32 1 [pC] (ArgCast CastSIToFP) f14
      (mu,  f16) = appendFreshNode OpAlu   0 TF32 1 [rS1, cF] (ArgAlu AluFDiv) f15
      (c2,  f17) = appendFreshNode OpParam 0 i64T 3 [] (ArgParamSlot 0 Borrow) f16
      (ix2, f18) = appendFreshNode OpAlu   0 i64T 3 [rOff, c2] (ArgAlu AluAdd) f17
      (ld2, f19) = appendFreshNode OpLoad  0 TF32 3 [pX, ix2] (ArgLoad LoadBorrow) f18
      (df2, f20) = appendFreshNode OpAlu   0 TF32 3 [ld2, mu] (ArgAlu AluFSub) f19
      (sq2, f21) = appendFreshNode OpAlu   0 TF32 3 [df2, df2] (ArgAlu AluFMul) f20
      (r3t, f22) = appendFreshNode OpReturn 0 TUnit 3 [sq2] ArgNone f21
      (rS2, f23) = appendFreshNode OpReduce nfGpuKernelFlag TF32 1 [pC, z1] (ArgReduce AcAdd 3) f22
      (vr,  f24) = appendFreshNode OpAlu   0 TF32 1 [rS2, cF] (ArgAlu AluFDiv) f23
      (ve,  f25) = appendFreshNode OpAlu   0 TF32 1 [vr, pEps] (ArgAlu AluFAdd) f24
      (sd,  f26) = appendFreshNode OpAlu   0 TF32 1 [ve] (ArgAlu AluSqrt) f25
      (c3,  f27) = appendFreshNode OpParam 0 i64T 4 [] (ArgParamSlot 0 Borrow) f26
      (ix3, f28) = appendFreshNode OpAlu   0 i64T 4 [rOff, c3] (ArgAlu AluAdd) f27
      (ld3, f29) = appendFreshNode OpLoad  0 TF32 4 [pX, ix3] (ArgLoad LoadBorrow) f28
      (df3, f30) = appendFreshNode OpAlu   0 TF32 4 [ld3, mu] (ArgAlu AluFSub) f29
      (nm3, f31) = appendFreshNode OpAlu   0 TF32 4 [df3, sd] (ArgAlu AluFDiv) f30
      (st3, f32) = appendFreshNode OpStore 0 TUnit 4 [pO, ix3, nm3] (ArgStore StoreRaw) f31
      (r4t, f33) = mkUnitRet 4 f32
      (rnW, f34) = appendFreshNode OpRange nfGpuKernelFlag TUnit 1 [pC] (ArgRange AxisLocal 4) f33
      (r1t, f35) = mkUnitRet 1 f34
      (rnR, f36) = appendFreshNode OpRange nfGpuKernelFlag TUnit 0 [pR] (ArgRange AxisGlobal 1) f35
      (r0t, f37) = mkUnitRet 0 f36
      rgns = [ MkRegionNode 0 Nothing  RgnFnBody     [pX, pO, pEps, pR, pC] [rnR]           r0t
             , MkRegionNode 1 (Just 0) RgnRangeBody  [pRow]                 [rS1, rS2, rnW] r1t
             , MkRegionNode 2 (Just 1) RgnReduceBody [c1]                   [ld1]           r2t
             , MkRegionNode 3 (Just 1) RgnReduceBody [c2]                   [ld2]           r3t
             , MkRegionNode 4 (Just 1) RgnRangeBody  [c3]                   [ld3, st3]      r4t ]
  in { regions := rgns } f37

||| Row-wise LayerNorm + fused affine (`gamma`, `beta`) graph.
mkLayerNormAffineFn : String -> FnGraph
mkLayerNormAffineFn nm =
  let fArr = TLArray 1 TF32
      fg0  = MkFnGraph nm [(fArr, Borrow), (fArr, Borrow), (fArr, Borrow), (fArr, Borrow),
                           (TF32, Borrow), (i64T, Borrow), (i64T, Borrow)] TUnit 0 [] []
      (pX,   f1) = appendFreshNode OpParam 0 fArr 0 [] (ArgParamSlot 0 Borrow) fg0
      (pG,   f2) = appendFreshNode OpParam 0 fArr 0 [] (ArgParamSlot 1 Borrow) f1
      (pB,   f3) = appendFreshNode OpParam 0 fArr 0 [] (ArgParamSlot 2 Borrow) f2
      (pO,   f4) = appendFreshNode OpParam 0 fArr 0 [] (ArgParamSlot 3 Borrow) f3
      (pEps, f5) = appendFreshNode OpParam 0 TF32 0 [] (ArgParamSlot 4 Borrow) f4
      (pR,   f6) = appendFreshNode OpParam 0 i64T 0 [] (ArgParamSlot 5 Borrow) f5
      (pC,   f7) = appendFreshNode OpParam 0 i64T 0 [] (ArgParamSlot 6 Borrow) f6
      (pRow, f8) = appendFreshNode OpParam 0 i64T 1 [] (ArgParamSlot 0 Borrow) f7
      (rOff, f9) = appendFreshNode OpAlu   0 i64T 1 [pRow, pC] (ArgAlu AluMul) f8
      (z0,  f10) = mkZero TF32 1 f9
      (z1,  f11) = mkZero TF32 1 f10
      (c1,  f12) = appendFreshNode OpParam 0 i64T 2 [] (ArgParamSlot 0 Borrow) f11
      (ix1, f13) = appendFreshNode OpAlu   0 i64T 2 [rOff, c1] (ArgAlu AluAdd) f12
      (ld1, f14) = appendFreshNode OpLoad  0 TF32 2 [pX, ix1] (ArgLoad LoadBorrow) f13
      (r2t, f15) = appendFreshNode OpReturn 0 TUnit 2 [ld1] ArgNone f14
      (rS1, f16) = appendFreshNode OpReduce nfGpuKernelFlag TF32 1 [pC, z0] (ArgReduce AcAdd 2) f15
      (cF,  f17) = appendFreshNode OpCast  0 TF32 1 [pC] (ArgCast CastSIToFP) f16
      (mu,  f18) = appendFreshNode OpAlu   0 TF32 1 [rS1, cF] (ArgAlu AluFDiv) f17
      (c2,  f19) = appendFreshNode OpParam 0 i64T 3 [] (ArgParamSlot 0 Borrow) f18
      (ix2, f20) = appendFreshNode OpAlu   0 i64T 3 [rOff, c2] (ArgAlu AluAdd) f19
      (ld2, f21) = appendFreshNode OpLoad  0 TF32 3 [pX, ix2] (ArgLoad LoadBorrow) f20
      (df2, f22) = appendFreshNode OpAlu   0 TF32 3 [ld2, mu] (ArgAlu AluFSub) f21
      (sq2, f23) = appendFreshNode OpAlu   0 TF32 3 [df2, df2] (ArgAlu AluFMul) f22
      (r3t, f24) = appendFreshNode OpReturn 0 TUnit 3 [sq2] ArgNone f23
      (rS2, f25) = appendFreshNode OpReduce nfGpuKernelFlag TF32 1 [pC, z1] (ArgReduce AcAdd 3) f24
      (vr,  f26) = appendFreshNode OpAlu   0 TF32 1 [rS2, cF] (ArgAlu AluFDiv) f25
      (ve,  f27) = appendFreshNode OpAlu   0 TF32 1 [vr, pEps] (ArgAlu AluFAdd) f26
      (sd,  f28) = appendFreshNode OpAlu   0 TF32 1 [ve] (ArgAlu AluSqrt) f27
      (c3,  f29) = appendFreshNode OpParam 0 i64T 4 [] (ArgParamSlot 0 Borrow) f28
      (ix3, f30) = appendFreshNode OpAlu   0 i64T 4 [rOff, c3] (ArgAlu AluAdd) f29
      (ld3, f31) = appendFreshNode OpLoad  0 TF32 4 [pX, ix3] (ArgLoad LoadBorrow) f30
      (lg3, f32) = appendFreshNode OpLoad  0 TF32 4 [pG, c3]  (ArgLoad LoadBorrow) f31
      (lb3, f33) = appendFreshNode OpLoad  0 TF32 4 [pB, c3]  (ArgLoad LoadBorrow) f32
      (df3, f34) = appendFreshNode OpAlu   0 TF32 4 [ld3, mu] (ArgAlu AluFSub) f33
      (nm3, f35) = appendFreshNode OpAlu   0 TF32 4 [df3, sd] (ArgAlu AluFDiv) f34
      (af3, f36) = appendFreshNode OpAlu   0 TF32 4 [nm3, lg3, lb3] (ArgAlu AluFma) f35
      (st3, f37) = appendFreshNode OpStore 0 TUnit 4 [pO, ix3, af3] (ArgStore StoreRaw) f36
      (r4t, f38) = mkUnitRet 4 f37
      (rnW, f39) = appendFreshNode OpRange nfGpuKernelFlag TUnit 1 [pC] (ArgRange AxisLocal 4) f38
      (r1t, f40) = mkUnitRet 1 f39
      (rnR, f41) = appendFreshNode OpRange nfGpuKernelFlag TUnit 0 [pR] (ArgRange AxisGlobal 1) f40
      (r0t, f42) = mkUnitRet 0 f41
      rgns = [ MkRegionNode 0 Nothing  RgnFnBody     [pX, pG, pB, pO, pEps, pR, pC] [rnR]                r0t
             , MkRegionNode 1 (Just 0) RgnRangeBody  [pRow]                         [rS1, rS2, rnW]      r1t
             , MkRegionNode 2 (Just 1) RgnReduceBody [c1]                           [ld1]                r2t
             , MkRegionNode 3 (Just 1) RgnReduceBody [c2]                           [ld2]                r3t
             , MkRegionNode 4 (Just 1) RgnRangeBody  [c3]                           [ld3, lg3, lb3, st3] r4t ]
  in { regions := rgns } f42

||| 1-pass FlashAttention / SDPA graph (`Q, K, V -> O`, `S`, `scale`).
mkSdpaFn : String -> Ty -> FnGraph
mkSdpaFn nm elemTy =
  let arrT = TLArray 1 elemTy
      fg0  = MkFnGraph nm [(arrT, Borrow), (arrT, Borrow), (arrT, Borrow), (arrT, Borrow),
                           (i64T, Borrow), (TF32, Borrow)] TUnit 0 [] []
      (pQ,   f1) = appendFreshNode OpParam 0 arrT 0 [] (ArgParamSlot 0 Borrow) fg0
      (pK,   f2) = appendFreshNode OpParam 0 arrT 0 [] (ArgParamSlot 1 Borrow) f1
      (pV,   f3) = appendFreshNode OpParam 0 arrT 0 [] (ArgParamSlot 2 Borrow) f2
      (pO,   f4) = appendFreshNode OpParam 0 arrT 0 [] (ArgParamSlot 3 Borrow) f3
      (pS,   f5) = appendFreshNode OpParam 0 i64T 0 [] (ArgParamSlot 4 Borrow) f4
      (pSc,  f6) = appendFreshNode OpParam 0 TF32 0 [] (ArgParamSlot 5 Borrow) f5
      (pI,   f7) = appendFreshNode OpParam 0 i64T 1 [] (ArgParamSlot 0 Borrow) f6
      (z0,   f8) = mkZero elemTy 1 f7
      (pJ,   f9) = appendFreshNode OpParam 0 i64T 2 [] (ArgParamSlot 0 Borrow) f8
      (ldQ, f10) = appendFreshNode OpLoad  0 elemTy 2 [pQ, pI] (ArgLoad LoadBorrow) f9
      (ldK, f11) = appendFreshNode OpLoad  0 elemTy 2 [pK, pJ] (ArgLoad LoadBorrow) f10
      (ldV, f12) = appendFreshNode OpLoad  0 elemTy 2 [pV, pJ] (ArgLoad LoadBorrow) f11
      (qk,  f13) = appendFreshNode OpAlu   0 elemTy 2 [ldQ, ldK] (ArgAlu AluFMul) f12
      (ex,  f14) = appendFreshNode OpAlu   0 elemTy 2 [qk] (ArgAlu AluExp) f13
      (pv,  f15) = appendFreshNode OpAlu   0 elemTy 2 [ex, ldV] (ArgAlu AluFMul) f14
      (r2t, f16) = appendFreshNode OpReturn 0 TUnit 2 [pv] ArgNone f15
      (red, f17) = appendFreshNode OpReduce nfGpuKernelFlag elemTy 1 [pS, z0] (ArgReduce AcAdd 2) f16
      (stO, f18) = appendFreshNode OpStore 0 TUnit 1 [pO, pI, red] (ArgStore StoreRaw) f17
      (r1t, f19) = mkUnitRet 1 f18
      (rnQ, f20) = appendFreshNode OpRange nfGpuKernelFlag TUnit 0 [pS] (ArgRange AxisGlobal 1) f19
      (r0t, f21) = mkUnitRet 0 f20
      rgns = [ MkRegionNode 0 Nothing  RgnFnBody     [pQ, pK, pV, pO, pS, pSc] [rnQ]           r0t
             , MkRegionNode 1 (Just 0) RgnRangeBody  [pI]                      [red, stO]      r1t
             , MkRegionNode 2 (Just 1) RgnReduceBody [pJ]                      [ldQ, ldK, ldV] r2t ]
  in { regions := rgns } f21

record ShaderJob where
  constructor MkShaderJob
  fileName : String
  cfg      : MetalEmitConfig
  graph    : FnGraph

allBenchJobs : List ShaderJob
allBenchJobs =
  [ MkShaderJob "gemm_f16_m6.metal"          defaultMetalM6Config   (mkGemmParamFn "gemm_f16_m6" TF16 TF16)
  , MkShaderJob "gemm_f16_f32_m6.metal"      defaultMetalM6Config   (mkGemmParamFn "gemm_f16_f32_m6" TF16 TF32)
  , MkShaderJob "gemm_f32_m6.metal"          defaultMetalM6Config   (mkGemmParamFn "gemm_f32_m6" TF32 TF32)
  , MkShaderJob "gemm_f32_m2.metal"          defaultMetalM2Config   (mkGemmParamFn "gemm_f32_m2" TF32 TF32)
  , MkShaderJob "gemm_f16_m2.metal"          defaultMetalM2Config   (mkGemmParamFn "gemm_f16_m2" TF16 TF16)
  , MkShaderJob "gemm_f16_m4.metal"          metal4CoopTensorConfig (mkGemmParamFn "gemm_f16_m4" TF16 TF16)
  , MkShaderJob "gemm_f16_f32_m4.metal"      metal4CoopTensorConfig (mkGemmParamFn "gemm_f16_f32_m4" TF16 TF32)
  , MkShaderJob "gemm_f32_m4.metal"          metal4CoopTensorConfig (mkGemmParamFn "gemm_f32_m4" TF32 TF32)
  , MkShaderJob "gemm_bias_relu_f32_m6.metal" defaultMetalM6Config  (mkGemmBiasReluFusedFn "gemm_bias_relu_f32_m6" TF32)
  , MkShaderJob "gemm_bias_relu_f32_m4.metal" metal4CoopTensorConfig (mkGemmBiasReluFusedFn "gemm_bias_relu_f32_m4" TF32)
  , MkShaderJob "gemv_f16.metal"             defaultMetalM6Config   (mkGemvFn "gemv_f16" TF16 TF16)
  , MkShaderJob "gemv_f32.metal"             defaultMetalM6Config   (mkGemvFn "gemv_f32" TF32 TF32)
  , MkShaderJob "softmax_f32.metal"          defaultMetalM6Config   (mkSoftmaxFn "softmax_f32" TF32)
  , MkShaderJob "layernorm_f32.metal"        defaultMetalM6Config   (mkLayerNormFn "layernorm_f32")
  , MkShaderJob "layernorm_affine_f32.metal" defaultMetalM6Config   (mkLayerNormAffineFn "layernorm_affine_f32")
  , MkShaderJob "sdpa_f16_m2.metal"          defaultMetalM2Config   (mkSdpaFn "sdpa_f16_m2" TF16)
  , MkShaderJob "sdpa_f16_m6.metal"          defaultMetalM6Config   (mkSdpaFn "sdpa_f16_m6" TF16)
  , MkShaderJob "sdpa_f32_m2.metal"          defaultMetalM2Config   (mkSdpaFn "sdpa_f32_m2" TF32)
  , MkShaderJob "saxpy_f32.metal"            defaultMetalM2Config   mkSaxpyFn
  ]

emitJob : ShaderJob -> Either String (String, String)
emitJob job = do
  case verifyFn PhPostArrays emptyTypeEnv [] job.graph of
    Left err => Left ("verifyFn failed for " ++ job.graph.fnName ++ ": " ++ show err)
    Right _  =>
      case extractGpuKernelFromFn targetMetalM6 Nothing job.graph of
        Nothing => Left ("extractGpuKernelFromFn returned Nothing for " ++ job.graph.fnName)
        Just sp => do
          res <- emitMetalWithConfig job.cfg (MkUIRModule job.graph.fnName [] [job.graph]) [sp] targetMetalM6
          Right (job.fileName, res.mslSource)

emitAllJobs : List ShaderJob -> Either String (List (String, String))
emitAllJobs [] = Right []
emitAllJobs (j :: js) = do
  one  <- emitJob j
  rest <- emitAllJobs js
  Right (one :: rest)

writeAll : String -> List (String, String) -> IO Bool
writeAll _ [] = pure True
writeAll dir ((nm, src) :: rest) = do
  res <- writeFile (dir ++ "/" ++ nm) src
  case res of
    Left err => do
      putStrLn ("ERROR writing " ++ nm ++ ": " ++ show err)
      pure False
    Right () => writeAll dir rest

parseOutDir : List String -> String
parseOutDir (_ :: "--out-dir" :: d :: _) = d
parseOutDir (_ :: d :: _)                = d
parseOutDir _                            = "/tmp/uop_mlbench/shaders"

export
main : IO ()
main = do
  args <- getArgs
  let outDir = parseOutDir args
  case emitAllJobs allBenchJobs of
    Left err => do
      putStrLn ("DumpMetalBench FAILED: " ++ err)
      exitWith (ExitFailure 1)
    Right files => do
      ok <- writeAll outDir files
      if ok
        then putStrLn ("DumpMetalBench: emitted " ++ show (length files)
                       ++ " verified pure-Idris Metal shaders to " ++ outDir)
        else exitWith (ExitFailure 1)
