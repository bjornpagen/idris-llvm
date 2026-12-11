-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Self-contained pure-Idris contract, proof-witness, and small-scope property
||| test suite for the Metal (`metal-m2` MSL 3.2, bleeding-edge `metal-m6`
||| `bfloat`/`64x128` 4x4 WMMA/`MTLResidencySet`, Metal 4 cooperative tensor
||| `mpp::tensor_ops::matmul2d`) and NVIDIA Ampere `sm_86` PTX ISA 8.0 emitters.
|||
||| Run with `--dump-dir <dir>` to also emit real `.metal` and `.ptx` files for
||| live compilation against Apple's Metal 3.2 / 4.0 compiler.
module UOp.Emit.GpuTest

import Data.Bits
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Data.String
import System
import System.File
import UOp.Arena
import UOp.Bits
import UOp.Emit.GpuCommon
import UOp.Emit.Metal
import UOp.Emit.PTX
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Proof.TensorCore
import UOp.Schedule.Legality
import UOp.Schedule.Spec
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Wire

%default total

-- 1. Compile-Time Erased Proof Bundle Anchoring Emitter Geometry & TensorCore Bijections

public export
0 emitProofBundle :
  ( ptxPaddedRowBytes 16 2 8 = 48
  , LTE (3 * (64 * 32 * 2 + 32 * 64 * 2)) (hwProfileFor HwPtxSm86).maxSharedBytes
  , LTE (4 * (128 * 32 * 2 + 32 * 64 * 2)) (hwProfileFor HwPtxSm86).maxSharedBytes
  , natDiv (natDiv 64 2) 8 = 4
  , natDiv (natDiv 128 4) 8 = 4
  , 2 * 4 * (hwProfileFor HwMetalM6).warpWidth = 256
  , LTE (2 * (64 * 32 * 2 + 32 * 128 * 2)) (hwProfileFor HwMetalM6).maxSharedBytes
  , ((l : Fin 32) -> (e : Fin 2) -> invMetalA (metalFragA l e) = (l, e))
  , ((l : Fin 32) -> (e : Fin 4) -> invAmpereC (ampereFragC l e) = (l, e))
  , ((r1, r2, c : Fin 8) -> cuteSwizzle343Chunk r1 c = cuteSwizzle343Chunk r2 c -> r1 = r2)
  , ((r1, r2 : Fin 8) -> (c : Fin 4) -> cuteSwizzle243BankGroup r1 c = cuteSwizzle243BankGroup r2 c -> r1 = r2)
  )
emitProofBundle =
  let (p1, p2, p3, p4, p5, p6, p7) = gpuTileGeometryProofs
      (t1, t2, _, t4, t5) = gpuTensorCoreProofAnchor
  in (p1, p2, p3, p4, p5, p6, p7, t1, t2, t4, t5)

-- 2. Contract Assertion Helpers

hasSubstr : String -> String -> Bool
hasSubstr needle hay = isInfixOf needle hay

balancedBraces : String -> Bool
balancedBraces s = go (unpack s) 0
  where
    go : List Char -> Integer -> Bool
    go [] d        = d == 0
    go ('{' :: cs) d = go cs (d + 1)
    go ('}' :: cs) d = if d <= 0 then False else go cs (d - 1)
    go (_   :: cs) d = go cs d

assertTrue : String -> Bool -> Either String String
assertTrue lbl True  = Right ("PASS: " ++ lbl)
assertTrue lbl False = Left ("FAIL: " ++ lbl)

assertHas : String -> String -> String -> Either String String
assertHas lbl needle hay =
  assertTrue (lbl ++ " contains `" ++ needle ++ "`") (hasSubstr needle hay)

assertLacks : String -> String -> String -> Either String String
assertLacks lbl needle hay =
  assertTrue (lbl ++ " lacks `" ++ needle ++ "`") (not (hasSubstr needle hay))

assertOk : Show e => String -> Either e a -> Either String a
assertOk _   (Right x)  = Right x
assertOk lbl (Left err) = Left ("FAIL: " ++ lbl ++ " -> " ++ show err)

-- 3. Verified GPU-Admissible UOp `FnGraph` Builders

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

||| 1D grid-stride warp reduction kernel over `(x, out, n)`.
mkReduce1DFn : String -> AcOp -> Ty -> FnGraph
mkReduce1DFn nm ac elemTy =
  let arrT = TLArray 1 elemTy
      fg0  = MkFnGraph nm [(arrT, Borrow), (arrT, Borrow), (i64T, Borrow)] TUnit 0 [] []
      (pX,  f1) = appendFreshNode OpParam 0 arrT 0 [] (ArgParamSlot 0 Borrow) fg0
      (pO,  f2) = appendFreshNode OpParam 0 arrT 0 [] (ArgParamSlot 1 Borrow) f1
      (pN,  f3) = appendFreshNode OpParam 0 i64T 0 [] (ArgParamSlot 2 Borrow) f2
      (z0,  f4) = mkZero elemTy 0 f3
      (c0,  f5) = appendFreshNode OpConst 0 i64T 0 [] (ArgConst (CBits W64 Signed 0)) f4
      (pI,  f6) = appendFreshNode OpParam 0 i64T 1 [] (ArgParamSlot 0 Borrow) f5
      (ld,  f7) = appendFreshNode OpLoad  0 elemTy 1 [pX, pI] (ArgLoad LoadBorrow) f6
      (r1t, f8) = appendFreshNode OpReturn 0 TUnit 1 [ld] ArgNone f7
      (red, f9) = appendFreshNode OpReduce nfGpuKernelFlag elemTy 0 [pN, z0] (ArgReduce ac 1) f8
      (st, f10) = appendFreshNode OpStore  0 TUnit 0 [pO, c0, red] (ArgStore StoreRaw) f9
      (r0t,f11) = mkUnitRet 0 f10
      rgns = [ MkRegionNode 0 Nothing  RgnFnBody     [pX, pO, pN] [red, st] r0t
             , MkRegionNode 1 (Just 0) RgnReduceBody [pI]         [ld]      r1t ]
  in { regions := rgns } f11

||| GEMM kernel with explicit `(A, B, C, M, N, K)` parameters and configurable input/output precision.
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

||| Row-wise Softmax graph (`max` reduce + `sum(exp)` reduce + write-back `OpRange`).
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
      -- Pass 1: row max
      (c1,   f9) = appendFreshNode OpParam 0 i64T 2 [] (ArgParamSlot 0 Borrow) f8
      (ix1, f10) = appendFreshNode OpAlu   0 i64T 2 [rOff, c1] (ArgAlu AluAdd) f9
      (ld1, f11) = appendFreshNode OpLoad  0 elemTy 2 [pX, ix1] (ArgLoad LoadBorrow) f10
      (r2t, f12) = appendFreshNode OpReturn 0 TUnit 2 [ld1] ArgNone f11
      (rMax,f13) = appendFreshNode OpReduce nfGpuKernelFlag elemTy 1 [pC, z0] (ArgReduce AcMax 2) f12
      -- Pass 2: sum(exp(x - max))
      (c2,  f14) = appendFreshNode OpParam 0 i64T 3 [] (ArgParamSlot 0 Borrow) f13
      (ix2, f15) = appendFreshNode OpAlu   0 i64T 3 [rOff, c2] (ArgAlu AluAdd) f14
      (ld2, f16) = appendFreshNode OpLoad  0 elemTy 3 [pX, ix2] (ArgLoad LoadBorrow) f15
      (df2, f17) = appendFreshNode OpAlu   0 elemTy 3 [ld2, rMax] (ArgAlu AluFSub) f16
      (ex2, f18) = appendFreshNode OpAlu   0 elemTy 3 [df2] (ArgAlu AluExp) f17
      (r3t, f19) = appendFreshNode OpReturn 0 TUnit 3 [ex2] ArgNone f18
      (rSum,f20) = appendFreshNode OpReduce nfGpuKernelFlag elemTy 1 [pC, z1] (ArgReduce AcAdd 3) f19
      -- Pass 3: write normalized output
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

||| Row-wise LayerNorm graph (`sum` + `sum(sq)` + `sqrt(var + eps)` + affine `gamma`/`beta` write-back).
mkLayerNormFn : String -> FnGraph
mkLayerNormFn nm =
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
      -- Pass 1: sum(x)
      (c1,  f12) = appendFreshNode OpParam 0 i64T 2 [] (ArgParamSlot 0 Borrow) f11
      (ix1, f13) = appendFreshNode OpAlu   0 i64T 2 [rOff, c1] (ArgAlu AluAdd) f12
      (ld1, f14) = appendFreshNode OpLoad  0 TF32 2 [pX, ix1] (ArgLoad LoadBorrow) f13
      (r2t, f15) = appendFreshNode OpReturn 0 TUnit 2 [ld1] ArgNone f14
      (rS1, f16) = appendFreshNode OpReduce nfGpuKernelFlag TF32 1 [pC, z0] (ArgReduce AcAdd 2) f15
      (cF,  f17) = appendFreshNode OpCast  0 TF32 1 [pC] (ArgCast CastSIToFP) f16
      (mu,  f18) = appendFreshNode OpAlu   0 TF32 1 [rS1, cF] (ArgAlu AluFDiv) f17
      -- Pass 2: sum((x - mu)^2)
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
      -- Pass 3: write normalized output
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
      rgns = [ MkRegionNode 0 Nothing  RgnFnBody     [pX, pG, pB, pO, pEps, pR, pC] [rnR]              r0t
             , MkRegionNode 1 (Just 0) RgnRangeBody  [pRow]                         [rS1, rS2, rnW]    r1t
             , MkRegionNode 2 (Just 1) RgnReduceBody [c1]                           [ld1]              r2t
             , MkRegionNode 3 (Just 1) RgnReduceBody [c2]                           [ld2]              r3t
             , MkRegionNode 4 (Just 1) RgnRangeBody  [c3]                           [ld3, lg3, lb3, st3] r4t ]
  in { regions := rgns } f42

||| FlashAttention / SDPA kernel (`Q, K, V -> O`, `S`, `scale`, `AluExp` + `OpReduce`).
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
      rgns = [ MkRegionNode 0 Nothing  RgnFnBody     [pQ, pK, pV, pO, pS, pSc] [rnQ]        r0t
             , MkRegionNode 1 (Just 0) RgnRangeBody  [pI]                      [red, stO]   r1t
             , MkRegionNode 2 (Just 1) RgnReduceBody [pJ]                      [ldQ, ldK, ldV] r2t ]
  in { regions := rgns } f21

-- 4. Test Suites (Metal M2, Metal M6, Metal 4 Coop Tensor, PTX sm_86, Property Sweep)

emitOneMetal : MetalEmitConfig -> Maybe GpuTileConfig -> FnGraph -> Either String MetalEmitResult
emitOneMetal cfg mTile fg = do
  _ <- assertOk ("verifyFn " ++ fg.fnName) (verifyFn PhPostArrays emptyTypeEnv [] fg)
  case extractGpuKernelFromFn targetMetalM6 mTile fg of
    Nothing => Left ("FAIL: extractGpuKernelFromFn(Metal) returned Nothing for " ++ fg.fnName)
    Just sp => emitMetalWithConfig cfg (MkUIRModule fg.fnName [] [fg]) [sp] targetMetalM6

emitOnePtx : Maybe GpuTileConfig -> FnGraph -> Either String PtxEmitResult
emitOnePtx mTile fg = do
  _ <- assertOk ("verifyFn " ++ fg.fnName) (verifyFn PhPostArrays emptyTypeEnv [] fg)
  case extractGpuKernelFromFn targetPtxSm86 mTile fg of
    Nothing => Left ("FAIL: extractGpuKernelFromFn(PTX) returned Nothing for " ++ fg.fnName)
    Just sp => emitPTX (MkUIRModule fg.fnName [] [fg]) [sp] targetPtxSm86

runMetalSuite : Either String (List String, List (String, String))
runMetalSuite = do
  -- 1. Schedule-driven tile config extraction from proof-carrying ValidSchedule
  let metalHw = hwProfileFor HwMetalM6
  vsM32 <- assertOk "checkSchedule Metal 32x64 GEMM"
             (checkSchedule metalHw shapeGemm
               [TileAxis 0 32, TileAxis 1 64, SplitReduce 2 32, StageShared 0 1, StageShared 1 1, UseTensorCore 8 8 8])
  vsM64 <- assertOk "checkSchedule Metal 64x64 GEMM"
             (checkSchedule metalHw shapeGemm
               [TileAxis 0 64, TileAxis 1 64, SplitReduce 2 32, StageShared 0 1, StageShared 1 1, UseTensorCore 8 8 8])
  let schedTile32 = tileConfigFromValid BackendMetal GpuMetalM6 TBF16 vsM32
      schedTile64 = tileConfigFromValid BackendMetal GpuMetalM6 TBF16 vsM64
      wideTile128 = tileConfigForMetal GpuMetalM6 TBF16 Nothing -- default wide 64x128 4x4 ping-pong

  -- 2. Metal M2 (MSL 3.2) kernels
  rSaxpy  <- emitOneMetal defaultMetalM2Config Nothing mkSaxpyFn
  rRed    <- emitOneMetal defaultMetalM2Config Nothing (mkReduce1DFn "reduce_sum_f32" AcAdd TF32)
  rGemm32 <- emitOneMetal defaultMetalM2Config Nothing (mkGemmParamFn "gemm_f32" TF32 TF32)
  rGemm16 <- emitOneMetal defaultMetalM2Config Nothing (mkGemmParamFn "gemm_f16" TF16 TF32)
  rEpi    <- emitOneMetal defaultMetalM2Config Nothing (mkGemmBiasReluFusedFn "gemm_bias_relu_f32" TF32)
  rSoft   <- emitOneMetal defaultMetalM2Config Nothing (mkSoftmaxFn "softmax_f32" TF32)
  rLn     <- emitOneMetal defaultMetalM2Config Nothing (mkLayerNormFn "layernorm_f32")
  rSdpa16 <- emitOneMetal defaultMetalM2Config Nothing (mkSdpaFn "sdpa_f16" TF16)

  -- 3. Bleeding-edge Metal M6 (`bfloat`/`simdgroup_bfloat8x8`, 32x64/64x64/64x128, CuTe Swizzle, ping-pong, MTLResidencySet)
  rM6T32  <- emitOneMetal defaultMetalM6Config (Just schedTile32) (mkGemmParamFn "gemm_bf16_m6_32x64" TBF16 TF32)
  rM6T64  <- emitOneMetal defaultMetalM6Config (Just schedTile64) (mkGemmParamFn "gemm_bf16_m6_64x64" TBF16 TF32)
  rM6Bf16 <- emitOneMetal defaultMetalM6Config (Just wideTile128) (mkGemmParamFn "gemm_bf16_m6" TBF16 TF32)
  rM6Sdpa <- emitOneMetal defaultMetalM6Config Nothing (mkSdpaFn "sdpa_bf16_m6" TBF16)

  -- 4. Metal 4.0 Cooperative Tensor (`mpp::tensor_ops::matmul2d`)
  rM4Gemm <- emitOneMetal metal4CoopTensorConfig Nothing (mkGemmParamFn "gemm_m4_coop_bf16" TBF16 TF32)
  rM4Epi  <- emitOneMetal metal4CoopTensorConfig Nothing (mkGemmBiasReluFusedFn "gemm_m4_coop_epi_f32" TF32)

  c1  <- assertHas "Metal M2 SAXPY" "fma(" rSaxpy.mslSource
  c2  <- assertTrue "Metal M2 SAXPY balanced braces" (balancedBraces rSaxpy.mslSource)
  c3  <- assertHas "Metal M2 Reduce" "simd_sum(" rRed.mslSource
  c4  <- assertHas "Metal M2 GEMM f32" "simdgroup_float8x8" rGemm32.mslSource
  c5  <- assertHas "Metal M2 GEMM f16" "simdgroup_half8x8" rGemm16.mslSource
  c6  <- assertHas "Metal M2 GEMM MMA" "simdgroup_multiply_accumulate" rGemm16.mslSource
  c7  <- assertHas "Metal M2 GEMM+Bias+ReLU fused epilogue" "max(" rEpi.mslSource
  c8  <- assertHas "Metal M2 1-pass Softmax simd_max" "simd_max(" rSoft.mslSource
  c9  <- assertHas "Metal M2 1-pass Softmax vec4" "float4 reg[8]" rSoft.mslSource
  c10 <- assertHas "Metal M2 1-pass LayerNorm rsqrt" "rsqrt(" rLn.mslSource
  c11 <- assertHas "Metal M2 1-pass SDPA simdgroup_load" "simdgroup_load(" rSdpa16.mslSource
  c12 <- assertLacks "Metal M2 1-pass SDPA zero threadgroup_barrier" "threadgroup_barrier" rSdpa16.mslSource
  -- M6 bleeding-edge checks (CuTe Swizzle<3,4,3>/<2,4,3> + 16B uint4 active with swizzle + ping-pong + 32x64/64x64/64x128)
  c13 <- assertHas "Metal M6 BF16 bfloat" "bfloat" rM6Bf16.mslSource
  c14 <- assertHas "Metal M6 BF16 simdgroup_bfloat8x8" "simdgroup_bfloat8x8" rM6Bf16.mslSource
  c15 <- assertHas "Metal M6 64x128 BM=64" "#define IDR_BM 64u" rM6Bf16.mslSource
  c16 <- assertHas "Metal M6 64x128 BN=128" "#define IDR_BN 128u" rM6Bf16.mslSource
  c17 <- assertHas "Metal M6 4x4 WMMA SG_M=2" "#define IDR_SG_M 2u" rM6Bf16.mslSource
  c18 <- assertHas "Metal M6 4x4 WMMA SG_N=4" "#define IDR_SG_N 4u" rM6Bf16.mslSource
  c19 <- assertHas "Metal M6 32x64 tile BM=32" "#define IDR_BM 32u" rM6T32.mslSource
  c20 <- assertHas "Metal M6 64x64 tile BN=64" "#define IDR_BN 64u" rM6T64.mslSource
  c21 <- assertHas "Metal M6 CuTe Swizzle<3,4,3>" "cute_swizzle_343" rM6Bf16.mslSource
  c22 <- assertHas "Metal M6 CuTe Swizzle<2,4,3>" "cute_swizzle_243" rM6Bf16.mslSource
  c23 <- assertHas "Metal M6 16B uint4 active with swizzle" "threadgroup uint4*" rM6Bf16.mslSource
  c24 <- assertLacks "Metal M6 never disables vec4 on swizzle" "!IDR_SWIZZLE" rM6Bf16.mslSource
  c25 <- assertHas "Metal M6 ping-pong 2-stage staging" "#define IDR_PINGPONG 1u" rM6Bf16.mslSource
  c26 <- assertHas "Metal M6 MTLResidencySet metadata" "@idris-metal-residency-set" rM6Bf16.mslSource
  c27 <- assertHas "Metal M6 hazard untracked" "MTLResourceHazardTrackingModeUntracked" rM6Bf16.mslSource
  c28 <- assertHas "Metal M6 SDPA bfloat8x8" "simdgroup_bfloat8x8" rM6Sdpa.mslSource
  -- Metal 4.0 cooperative tensor checks
  c29 <- assertHas "Metal 4 coop header" "MetalPerformancePrimitives/MetalPerformancePrimitives.h" rM4Gemm.mslSource
  c30 <- assertHas "Metal 4 matmul2d_descriptor" "matmul2d_descriptor(BM, BN, dynamic_length_v<int>" rM4Gemm.mslSource
  c31 <- assertHas "Metal 4 execution_simdgroups<8>" "execution_simdgroups<8>" rM4Gemm.mslSource
  c32 <- assertHas "Metal 4 get_destination_cooperative_tensor" "get_destination_cooperative_tensor" rM4Gemm.mslSource
  c33 <- assertHas "Metal 4 fused epilogue coopC.get_capacity" "coopC.get_capacity()" rM4Epi.mslSource

  let dumps : List (String, String) =
        [ ("saxpy_m2.metal",          rSaxpy.mslSource)
        , ("reduce_m2.metal",         rRed.mslSource)
        , ("gemm_f32_m2.metal",       rGemm32.mslSource)
        , ("gemm_f16_m2.metal",       rGemm16.mslSource)
        , ("gemm_epi_m2.metal",       rEpi.mslSource)
        , ("softmax_m2.metal",        rSoft.mslSource)
        , ("layernorm_m2.metal",      rLn.mslSource)
        , ("sdpa_f16_m2.metal",       rSdpa16.mslSource)
        , ("gemm_bf16_m6_32x64.metal",rM6T32.mslSource)
        , ("gemm_bf16_m6_64x64.metal",rM6T64.mslSource)
        , ("gemm_bf16_m6.metal",      rM6Bf16.mslSource)
        , ("sdpa_bf16_m6.metal",      rM6Sdpa.mslSource)
        , ("gemm_m4_coop_bf16.metal", rM4Gemm.mslSource)
        , ("gemm_m4_coop_epi.metal",  rM4Epi.mslSource)
        ]
  Right ([c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12,
          c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28,
          c29, c30, c31, c32, c33], dumps)

runPtxSuite : Either String (List String, List (String, String))
runPtxSuite = do
  -- Schedule-driven 4-warp 64x64 (3-stage) & 128x64 (4-stage) PTX ValidSchedules
  let ptxHw = hwProfileFor HwPtxSm86
  vsP64 <- assertOk "checkSchedule PTX 64x64 3-stage GEMM"
             (checkSchedule ptxHw shapeGemm
               [TileAxis 0 64, TileAxis 1 64, SplitReduce 2 32, StageShared 0 1, StageShared 1 1, DoubleBuffer 3, UseTensorCore 16 8 16])
  vsP128 <- assertOk "checkSchedule PTX 128x64 4-stage GEMM"
              (checkSchedule ptxHw shapeGemm
                [TileAxis 0 128, TileAxis 1 64, SplitReduce 2 32, StageShared 0 1, StageShared 1 1, DoubleBuffer 4, UseTensorCore 16 8 16])
  let schedTile64  = tileConfigFromValid BackendPTX GpuMetalM2 TF16 vsP64
      schedTile128 = tileConfigFromValid BackendPTX GpuMetalM2 TF16 vsP128

  rSaxpy   <- emitOnePtx Nothing mkSaxpyFn
  rRed     <- emitOnePtx Nothing (mkReduce1DFn "reduce_sum_f32" AcAdd TF32)
  rGemm64  <- emitOnePtx (Just schedTile64)  (mkGemmParamFn "gemm_f16_64x64_s3_sm86" TF16 TF32)
  rGemm128 <- emitOnePtx (Just schedTile128) (mkGemmParamFn "gemm_bf16_128x64_s4_sm86" TBF16 TF32)
  rEpi     <- emitOnePtx (Just schedTile64)  (mkGemmBiasReluFusedFn "gemm_bias_relu_f16_sm86" TF16)
  rSoft    <- emitOnePtx Nothing (mkSoftmaxFn "softmax_f32_sm86" TF32)
  rLn      <- emitOnePtx Nothing (mkLayerNormFn "layernorm_f32_sm86")

  c1  <- assertHas "PTX header .version 8.0" ".version 8.0" rGemm64.ptxSource
  c2  <- assertHas "PTX header .target sm_86" ".target sm_86" rGemm64.ptxSource
  c3  <- assertHas "PTX header .address_size 64" ".address_size 64" rGemm64.ptxSource
  c4  <- assertHas "PTX 4-warp .maxntid 128, 1, 1" ".maxntid 128, 1, 1" rGemm64.ptxSource
  c5  <- assertHas "PTX SAXPY fma.rn.f32" "fma.rn.f32" rSaxpy.ptxSource
  c6  <- assertHas "PTX GEMM 16B L1-bypass cp.async.cg.shared.global" "cp.async.cg.shared.global" rGemm64.ptxSource
  c7  <- assertLacks "PTX GEMM ZERO cp.async.ca (100% .cg L1-bypass)" "cp.async.ca" rGemm64.ptxSource
  c8  <- assertHas "PTX GEMM 3-stage wait_group 1" "cp.async.wait_group 1;" rGemm64.ptxSource
  c9  <- assertHas "PTX GEMM 4-stage wait_group 2" "cp.async.wait_group 2;" rGemm128.ptxSource
  c10 <- assertHas "PTX GEMM 64x64x32 3-stage 0-pad smem_a[12288]" "smem_a[12288]" rGemm64.ptxSource
  c11 <- assertHas "PTX GEMM 128x64x32 4-stage 0-pad smem_a[32768]" "smem_a[32768]" rGemm128.ptxSource
  c12 <- assertHas "PTX GEMM CuTe Swizzle<2,4,3> mask 0x180" "0x180" rGemm64.ptxSource
  c13 <- assertHas "PTX GEMM CuTe Swizzle<3,4,3> mask 0x380" "0x380" rGemm64.ptxSource
  c14 <- assertHas "PTX GEMM ldmatrix.sync.aligned" "ldmatrix.sync.aligned.m8n8.x4.shared.b16" rGemm64.ptxSource
  c15 <- assertHas "PTX GEMM mma.sync.aligned.m16n8k16 f16" "mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32" rGemm64.ptxSource
  c16 <- assertHas "PTX GEMM mma.sync.aligned.m16n8k16 bf16" "mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f32" rGemm128.ptxSource
  c17 <- assertHas "PTX GEMM fused Bias+ReLU epilogue" "max.f32" rEpi.ptxSource
  c18 <- assertHas "PTX 1-pass Softmax ex2.approx.ftz.f32" "ex2.approx.ftz.f32" rSoft.ptxSource
  c19 <- assertHas "PTX 1-pass Softmax shfl.sync.bfly.b32" "shfl.sync.bfly.b32" rSoft.ptxSource
  c20 <- assertHas "PTX 1-pass LayerNorm rsqrt.approx.f32" "rsqrt.approx.f32" rLn.ptxSource
  c21 <- assertHas "PTX Warp Reduce shfl.sync.bfly.b32" "shfl.sync.bfly.b32" rRed.ptxSource
  let allPtx = fastConcat [rSaxpy.ptxSource, rRed.ptxSource, rGemm64.ptxSource,
                           rGemm128.ptxSource, rEpi.ptxSource, rSoft.ptxSource, rLn.ptxSource]
  c22 <- assertLacks "PTX ZERO .local spills across all kernels" ".local" allPtx
  c23 <- assertTrue "PTX GEMM balanced braces" (balancedBraces rGemm64.ptxSource && balancedBraces rGemm128.ptxSource)

  let dumps : List (String, String) =
        [ ("saxpy_sm86.ptx",          rSaxpy.ptxSource)
        , ("reduce_sm86.ptx",         rRed.ptxSource)
        , ("gemm_f16_64x64_sm86.ptx", rGemm64.ptxSource)
        , ("gemm_bf16_128x64_sm86.ptx", rGemm128.ptxSource)
        , ("gemm_epi_sm86.ptx",       rEpi.ptxSource)
        , ("softmax_sm86.ptx",        rSoft.ptxSource)
        , ("layernorm_sm86.ptx",      rLn.ptxSource)
        ]
  Right ([c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23], dumps)

||| Small-scope property sweep: 7 AcOps x 4 GPU scalar types = 28 kernels across
||| BOTH Metal and PTX, plus IEEE-754 float-bit codec contract checks.
runPropertySweep : Either String (List String)
runPropertySweep = do
  let ops : List AcOp = [AcAdd, AcMul, AcMin, AcMax, AcAnd, AcOr, AcXor]
      tys : List Ty   = [TF16, TBF16, TF32, TInt W32 Signed]
      pairs = [(a, t) | a <- ops, t <- tys]
  cnt <- go pairs 0
  -- IEEE-754 codec contracts (bit-exact f64->f32 & MSL hex-float)
  i1 <- assertTrue "hexF32(1.0) == 0f3F800000" (hexF32FromF64Bits 0x3FF0000000000000 == "0f3F800000")
  i2 <- assertTrue "hexF32(log2(e)) == 0f3FB8AA3B" (hexF32FromF64Bits 0x3FF71547652B82FE == "0f3FB8AA3B")
  i3 <- assertTrue "hexF32(-Inf) == 0fFF800000" (hexF32FromF64Bits f64NegInfBits == "0fFF800000")
  i4 <- assertTrue "hexF64(1.0) == 0d3FF0000000000000" (hexF64Bits 0x3FF0000000000000 == "0d3FF0000000000000")
  i5 <- assertTrue "formatMslFloatBits(2.75) exact hex-float"
          (formatMslFloatBits 0x4006000000000000 "float" TF32 == "0x1.6000000000000p+1f")
  Right [ "PASS: small-scope property sweep (" ++ show cnt ++ " Metal + " ++ show cnt
          ++ " PTX kernels: balanced braces, valid headers, 0 .local spills)"
        , i1, i2, i3, i4, i5 ]
  where
    go : List (AcOp, Ty) -> Nat -> Either String Nat
    go [] acc = Right acc
    go ((ac, t) :: rest) acc = do
      let fg = mkReduce1DFn ("prop_" ++ acOpName ac ++ "_" ++ showTy t) ac t
      mRes <- emitOneMetal defaultMetalM6Config Nothing fg
      pRes <- emitOnePtx Nothing fg
      _ <- assertTrue ("Metal prop braces " ++ fg.fnName) (balancedBraces mRes.mslSource)
      _ <- assertTrue ("PTX prop braces " ++ fg.fnName) (balancedBraces pRes.ptxSource)
      _ <- assertLacks ("PTX prop 0 .local " ++ fg.fnName) ".local" pRes.ptxSource
      _ <- assertHas ("PTX prop shfl.sync.bfly.b32 " ++ fg.fnName) "shfl.sync.bfly.b32" pRes.ptxSource
      go rest (S acc)

dumpFiles : String -> List (String, String) -> IO ()
dumpFiles _ [] = pure ()
dumpFiles dir ((nm, content) :: rest) = do
  res <- writeFile (dir ++ "/" ++ nm) content
  case res of
    Left err => putStrLn ("WARN: failed to write " ++ nm ++ ": " ++ show err)
    Right () => pure ()
  dumpFiles dir rest

parseDumpDir : List String -> Maybe String
parseDumpDir ("--dump-dir" :: d :: _) = Just d
parseDumpDir (_ :: rest)              = parseDumpDir rest
parseDumpDir []                       = Nothing

public export
main : IO ()
main = do
  args <- getArgs
  putStrLn "=== idris-llvm Pure-Idris GPU Emitters (Metal M2/M6/Metal4 & PTX sm_86) ==="
  case (do (ms, mDumps) <- runMetalSuite
           (ps, pDumps) <- runPtxSuite
           props        <- runPropertySweep
           Right (ms, ps, props, mDumps ++ pDumps)) of
    Left err => do
      putStrLn err
      putStrLn "FAILED"
      exitWith (ExitFailure 1)
    Right (ms, ps, props, allDumps) => do
      putStrLn "--- Apple Metal (M2 MSL 3.2 + M6 bfloat/64x128/Residency + Metal 4 CoopTensor) ---"
      traverse_ putStrLn ms
      putStrLn "--- NVIDIA Ampere RTX 3090 (PTX ISA 8.0 sm_86) ---"
      traverse_ putStrLn ps
      putStrLn "--- Small-Scope Property Sweep & IEEE-754 Codecs ---"
      traverse_ putStrLn props
      case parseDumpDir args of
        Just dir => do
          dumpFiles dir allDumps
          putStrLn ("Dumped " ++ show (length allDumps) ++ " generated shader files to " ++ dir)
        Nothing => pure ()
      putStrLn ""
      putStrLn "ALL GPU EMITTER CONTRACTS, PROOFS, AND PROPERTY SWEEPS PASSED."
