#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
"""GPU static zero-spill, compiler-warning, and live Metal occupancy gate
(modeled on hadal/cmake/ptx_gate.cmake).

Emits real PTX and Metal MSL kernels directly from pure-Idris `idris-llvm-uop`
(`UOp.Emit.PTX`, `UOp.Emit.PTX.Blackwell`, `UOp.Emit.Megakernel`, `UOp.Decide`,
`UOp.Emit.Metal`, and `bench/ml/DumpMetalBench.idr`) and enforces:

  1. PTX Gate (sm_86, sm_120a, sm_100a):
     - Zero `.local` stack spills (`\.local`, `ld.local`, `st.local`)
     - Valid `.version`, `.target`, `.address_size 64`, declared `.entry`, balanced `{}`
     - Valid `.maxntid` launch bounds when declared (warp-aligned, <= 1024 threads)
     - Architecture capability isolation (no `tcgen05` on sm_86/sm_120a; no TMA on sm_86)
     - `ptxas -v --warn-on-spills --Werror` when CUDA `ptxas` is installed

  2. Metal MSL Gate (live Apple Silicon GPU):
     - `xcrun -sdk macosx metal -Werror` (+ `metallib`) when Xcode MetalToolchain is installed
     - Live `Metal.framework` compilation (`MTLLanguageVersion3_2` & `4_0`) with ZERO warnings
     - Live `MTLComputePipelineState` inspection enforcing:
       * `threadExecutionWidth == 32`
       * `staticThreadgroupMemoryLength <= 32768` B (32 KiB Apple Silicon SRAM ceiling)
       * `maxTotalThreadsPerThreadgroup >= min_threads` (high-occupancy / zero-spill gate)

  3. Megakernel Budget Gate:
     - Verifies `UOp.Emit.Megakernel` static register/SMEM/VMEM/TG-SRAM plans.

Usage:
  python3 tools/gpu_gate.py [--min-threads 256] [--keep-tmp] [--ptx-only] [--metal-only]
"""

from __future__ import annotations

import argparse
import json
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path


IDRIS_DUMPER_SRC = r"""-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module DumpGpuGate

import Data.Bits
import Data.List
import Data.Maybe
import Data.String
import System
import System.File
import UOp.Arena
import UOp.Bits
import UOp.Decide
import UOp.Emit.GpuCommon
import UOp.Emit.Megakernel
import UOp.Emit.Metal
import UOp.Emit.PTX
import UOp.Emit.PTX.Blackwell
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

addNd : Op -> Bits16 -> Ty -> RegionId -> List UOpId -> ArgPayload -> FnGraph -> (UOpId, FnGraph)
addNd op fl ty home src arg fg =
  let nid = foldl (\m, n => max m (S n.nodeId)) 0 fg.nodes
  in (nid, { nodes := fg.nodes ++ [MkUOpNode nid op fl ty home src arg] } fg)

mkZero : Ty -> RegionId -> FnGraph -> (UOpId, FnGraph)
mkZero TF64 r fg = addNd OpConst 0 TF64 r [] (ArgConst (CF64 f64PosZeroBits)) fg
mkZero (TInt w s) r fg = addNd OpConst 0 (TInt w s) r [] (ArgConst (CBits w s 0)) fg
mkZero t r fg =
  let (z64, f1) = addNd OpConst 0 TF64 r [] (ArgConst (CF64 f64PosZeroBits)) fg
  in addNd OpCast 0 t r [z64] (ArgCast CastNumNarrow) f1

mkUnitRet : RegionId -> FnGraph -> (UOpId, FnGraph)
mkUnitRet r fg =
  let (u, f1) = addNd OpConst 0 TUnit r [] (ArgConst CUnit) fg
  in addNd OpReturn 0 TUnit r [u] ArgNone f1

mkSaxpyFn : String -> FnGraph
mkSaxpyFn nm =
  let fArr = TLArray 1 TF32
      fg0  = MkFnGraph nm [(fArr, Borrow), (fArr, Borrow), (TF32, Borrow), (i64T, Borrow)] TUnit 0 [] []
      (pX, f1) = addNd OpParam 0 fArr 0 [] (ArgParamSlot 0 Borrow) fg0
      (pY, f2) = addNd OpParam 0 fArr 0 [] (ArgParamSlot 1 Borrow) f1
      (pA, f3) = addNd OpParam 0 TF32 0 [] (ArgParamSlot 2 Borrow) f2
      (pN, f4) = addNd OpParam 0 i64T 0 [] (ArgParamSlot 3 Borrow) f3
      (pI, f5) = addNd OpParam 0 i64T 1 [] (ArgParamSlot 0 Borrow) f4
      (lx, f6) = addNd OpLoad  0 TF32 1 [pX, pI] (ArgLoad LoadBorrow) f5
      (ly, f7) = addNd OpLoad  0 TF32 1 [pY, pI] (ArgLoad LoadBorrow) f6
      (fm, f8) = addNd OpAlu   0 TF32 1 [pA, lx, ly] (ArgAlu AluFma) f7
      (sy, f9) = addNd OpStore 0 TUnit 1 [pY, pI, fm] (ArgStore StoreRaw) f8
      (r1, f10) = mkUnitRet 1 f9
      (rn, f11) = addNd OpRange nfGpuKernelFlag TUnit 0 [pN] (ArgRange AxisGlobal 1) f10
      (r0, f12) = mkUnitRet 0 f11
      rgns = [ MkRegionNode 0 Nothing  RgnFnBody    [pX, pY, pA, pN] [rn]         r0
             , MkRegionNode 1 (Just 0) RgnRangeBody [pI]             [lx, ly, sy] r1 ]
  in { regions := rgns } f12

mkFusedElemFn : String -> FnGraph
mkFusedElemFn nm =
  let fArr = TLArray 1 TF32
      fg0  = MkFnGraph nm [(fArr, Borrow), (fArr, Borrow), (TF32, Borrow), (TF32, Borrow), (i64T, Borrow)] TUnit 0 [] []
      (pX, f1)  = addNd OpParam 0 fArr 0 [] (ArgParamSlot 0 Borrow) fg0
      (pO, f2)  = addNd OpParam 0 fArr 0 [] (ArgParamSlot 1 Borrow) f1
      (pA, f3)  = addNd OpParam 0 TF32 0 [] (ArgParamSlot 2 Borrow) f2
      (pB, f4)  = addNd OpParam 0 TF32 0 [] (ArgParamSlot 3 Borrow) f3
      (pN, f5)  = addNd OpParam 0 i64T 0 [] (ArgParamSlot 4 Borrow) f4
      (pI, f6)  = addNd OpParam 0 i64T 1 [] (ArgParamSlot 0 Borrow) f5
      (lx, f7)  = addNd OpLoad  0 TF32 1 [pX, pI] (ArgLoad LoadBorrow) f6
      (af, f8)  = addNd OpAlu   0 TF32 1 [pA, lx, pB] (ArgAlu AluFma) f7
      (e2, f9)  = addNd OpAlu   0 TF32 1 [af] (ArgAlu AluExp2) f8
      (one,f10) = addNd OpConst 0 TF64 1 [] (ArgConst (CF64 0x3FF0000000000000)) f9
      (o32,f11) = addNd OpCast  0 TF32 1 [one] (ArgCast CastNumNarrow) f10
      (ad, f12) = addNd OpAlu   0 TF32 1 [e2, o32] (ArgAlu AluFAdd) f11
      (rs, f13) = addNd OpAlu   0 TF32 1 [ad] (ArgAlu AluRsqrt) f12
      (lg, f14) = addNd OpAlu   0 TF32 1 [ad] (ArgAlu AluLog2) f13
      (pr, f15) = addNd OpAlu   0 TF32 1 [rs, lg] (ArgAlu AluFMul) f14
      (so, f16) = addNd OpStore 0 TUnit 1 [pO, pI, pr] (ArgStore StoreRaw) f15
      (r1, f17) = mkUnitRet 1 f16
      (rn, f18) = addNd OpRange nfGpuKernelFlag TUnit 0 [pN] (ArgRange AxisGlobal 1) f17
      (r0, f19) = mkUnitRet 0 f18
      rgns = [ MkRegionNode 0 Nothing  RgnFnBody    [pX, pO, pA, pB, pN] [rn]     r0
             , MkRegionNode 1 (Just 0) RgnRangeBody [pI]                 [lx, so] r1 ]
  in { regions := rgns } f19

mkGemmFn : String -> Ty -> Ty -> FnGraph
mkGemmFn nm inTy outTy =
  let aT  = TLArray 1 inTy
      cT  = TLArray 1 outTy
      fg0 = MkFnGraph nm [(aT, Borrow), (aT, Borrow), (cT, Borrow), (i64T, Borrow), (i64T, Borrow), (i64T, Borrow)] TUnit 0 [] []
      (pA, f1) = addNd OpParam 0 aT   0 [] (ArgParamSlot 0 Borrow) fg0
      (pB, f2) = addNd OpParam 0 aT   0 [] (ArgParamSlot 1 Borrow) f1
      (pC, f3) = addNd OpParam 0 cT   0 [] (ArgParamSlot 2 Borrow) f2
      (pM, f4) = addNd OpParam 0 i64T 0 [] (ArgParamSlot 3 Borrow) f3
      (pN, f5) = addNd OpParam 0 i64T 0 [] (ArgParamSlot 4 Borrow) f4
      (pK, f6) = addNd OpParam 0 i64T 0 [] (ArgParamSlot 5 Borrow) f5
      (pI, f7) = addNd OpParam 0 i64T 1 [] (ArgParamSlot 0 Borrow) f6
      (pJ, f8) = addNd OpParam 0 i64T 2 [] (ArgParamSlot 0 Borrow) f7
      (z0, f9) = mkZero outTy 2 f8
      (pKi,f10) = addNd OpParam 0 i64T 3 [] (ArgParamSlot 0 Borrow) f9
      (iK, f11) = addNd OpAlu   0 i64T 3 [pI, pK] (ArgAlu AluMul) f10
      (aIx,f12) = addNd OpAlu   0 i64T 3 [iK, pKi] (ArgAlu AluAdd) f11
      (aV, f13) = addNd OpLoad  0 inTy 3 [pA, aIx] (ArgLoad LoadBorrow) f12
      (kN, f14) = addNd OpAlu   0 i64T 3 [pKi, pN] (ArgAlu AluMul) f13
      (bIx,f15) = addNd OpAlu   0 i64T 3 [kN, pJ] (ArgAlu AluAdd) f14
      (bV, f16) = addNd OpLoad  0 inTy 3 [pB, bIx] (ArgLoad LoadBorrow) f15
      (aW, f17) = if inTy == outTy then (aV, f16) else addNd OpCast 0 outTy 3 [aV] (ArgCast CastNumWiden) f16
      (bW, f18) = if inTy == outTy then (bV, f17) else addNd OpCast 0 outTy 3 [bV] (ArgCast CastNumWiden) f17
      (pr, f19) = addNd OpAlu   0 outTy 3 [aW, bW] (ArgAlu AluFMul) f18
      (r3, f20) = addNd OpReturn 0 TUnit 3 [pr] ArgNone f19
      (red,f21) = addNd OpReduce (nfGpuKernelFlag .|. nfTensorMmaFlag) outTy 2 [pK, z0] (ArgReduce AcAdd 3) f20
      (iN, f22) = addNd OpAlu   0 i64T 2 [pI, pN] (ArgAlu AluMul) f21
      (cIx,f23) = addNd OpAlu   0 i64T 2 [iN, pJ] (ArgAlu AluAdd) f22
      (stC,f24) = addNd OpStore 0 TUnit 2 [pC, cIx, red] (ArgStore StoreRaw) f23
      (r2, f25) = mkUnitRet 2 f24
      (rnN,f26) = addNd OpRange (nfGpuKernelFlag .|. nfTensorMmaFlag) TUnit 1 [pN] (ArgRange AxisTensor 2) f25
      (r1, f27) = mkUnitRet 1 f26
      (rnM,f28) = addNd OpRange (nfGpuKernelFlag .|. nfTensorMmaFlag) TUnit 0 [pM] (ArgRange AxisGlobal 1) f27
      (r0, f29) = mkUnitRet 0 f28
      rgns = [ MkRegionNode 0 Nothing  RgnFnBody     [pA, pB, pC, pM, pN, pK] [rnM]      r0
             , MkRegionNode 1 (Just 0) RgnRangeBody  [pI]                     [rnN]      r1
             , MkRegionNode 2 (Just 1) RgnRangeBody  [pJ]                     [red, stC] r2
             , MkRegionNode 3 (Just 2) RgnReduceBody [pKi]                    [aV, bV]   r3 ]
  in { regions := rgns } f29

mkGemvFn : String -> FnGraph
mkGemvFn nm =
  let fArr = TLArray 1 TF32
      fg0  = MkFnGraph nm [(fArr, Borrow), (fArr, Borrow), (fArr, Borrow), (i64T, Borrow), (i64T, Borrow)] TUnit 0 [] []
      (pW,  f1) = addNd OpParam 0 fArr 0 [] (ArgParamSlot 0 Borrow) fg0
      (pX,  f2) = addNd OpParam 0 fArr 0 [] (ArgParamSlot 1 Borrow) f1
      (pY,  f3) = addNd OpParam 0 fArr 0 [] (ArgParamSlot 2 Borrow) f2
      (pM,  f4) = addNd OpParam 0 i64T 0 [] (ArgParamSlot 3 Borrow) f3
      (pK,  f5) = addNd OpParam 0 i64T 0 [] (ArgParamSlot 4 Borrow) f4
      (pR,  f6) = addNd OpParam 0 i64T 1 [] (ArgParamSlot 0 Borrow) f5
      (z0,  f7) = mkZero TF32 1 f6
      (pKi, f8) = addNd OpParam 0 i64T 2 [] (ArgParamSlot 0 Borrow) f7
      (rK,  f9) = addNd OpAlu   0 i64T 2 [pR, pK] (ArgAlu AluMul) f8
      (wIx,f10) = addNd OpAlu   0 i64T 2 [rK, pKi] (ArgAlu AluAdd) f9
      (ldW,f11) = addNd OpLoad  0 TF32 2 [pW, wIx] (ArgLoad LoadBorrow) f10
      (ldX,f12) = addNd OpLoad  0 TF32 2 [pX, pKi] (ArgLoad LoadBorrow) f11
      (pr, f13) = addNd OpAlu   0 TF32 2 [ldW, ldX] (ArgAlu AluFMul) f12
      (r2, f14) = addNd OpReturn 0 TUnit 2 [pr] ArgNone f13
      (red,f15) = addNd OpReduce nfGpuKernelFlag TF32 1 [pK, z0] (ArgReduce AcAdd 2) f14
      (stY,f16) = addNd OpStore 0 TUnit 1 [pY, pR, red] (ArgStore StoreRaw) f15
      (r1, f17) = mkUnitRet 1 f16
      (rnM,f18) = addNd OpRange nfGpuKernelFlag TUnit 0 [pM] (ArgRange AxisGlobal 1) f17
      (r0, f19) = mkUnitRet 0 f18
      rgns = [ MkRegionNode 0 Nothing  RgnFnBody     [pW, pX, pY, pM, pK] [rnM]      r0
             , MkRegionNode 1 (Just 0) RgnRangeBody  [pR]                 [red, stY] r1
             , MkRegionNode 2 (Just 1) RgnReduceBody [pKi]                [ldW, ldX] r2 ]
  in { regions := rgns } f19

mkSoftmaxFn : String -> FnGraph
mkSoftmaxFn nm =
  let fArr = TLArray 1 TF32
      fg0  = MkFnGraph nm [(fArr, Borrow), (fArr, Borrow), (i64T, Borrow), (i64T, Borrow)] TUnit 0 [] []
      (pX,  f1) = addNd OpParam 0 fArr 0 [] (ArgParamSlot 0 Borrow) fg0
      (pO,  f2) = addNd OpParam 0 fArr 0 [] (ArgParamSlot 1 Borrow) f1
      (pR,  f3) = addNd OpParam 0 i64T 0 [] (ArgParamSlot 2 Borrow) f2
      (pC,  f4) = addNd OpParam 0 i64T 0 [] (ArgParamSlot 3 Borrow) f3
      (pRow,f5) = addNd OpParam 0 i64T 1 [] (ArgParamSlot 0 Borrow) f4
      (rOff,f6) = addNd OpAlu   0 i64T 1 [pRow, pC] (ArgAlu AluMul) f5
      (z0,  f7) = mkZero TF32 1 f6
      (z1,  f8) = mkZero TF32 1 f7
      (c1,  f9) = addNd OpParam 0 i64T 2 [] (ArgParamSlot 0 Borrow) f8
      (ix1,f10) = addNd OpAlu   0 i64T 2 [rOff, c1] (ArgAlu AluAdd) f9
      (ld1,f11) = addNd OpLoad  0 TF32 2 [pX, ix1] (ArgLoad LoadBorrow) f10
      (r2, f12) = addNd OpReturn 0 TUnit 2 [ld1] ArgNone f11
      (rMx,f13) = addNd OpReduce nfGpuKernelFlag TF32 1 [pC, z0] (ArgReduce AcMax 2) f12
      (c2, f14) = addNd OpParam 0 i64T 3 [] (ArgParamSlot 0 Borrow) f13
      (ix2,f15) = addNd OpAlu   0 i64T 3 [rOff, c2] (ArgAlu AluAdd) f14
      (ld2,f16) = addNd OpLoad  0 TF32 3 [pX, ix2] (ArgLoad LoadBorrow) f15
      (df2,f17) = addNd OpAlu   0 TF32 3 [ld2, rMx] (ArgAlu AluFSub) f16
      (ex2,f18) = addNd OpAlu   0 TF32 3 [df2] (ArgAlu AluExp) f17
      (r3, f19) = addNd OpReturn 0 TUnit 3 [ex2] ArgNone f18
      (rSm,f20) = addNd OpReduce nfGpuKernelFlag TF32 1 [pC, z1] (ArgReduce AcAdd 3) f19
      (c3, f21) = addNd OpParam 0 i64T 4 [] (ArgParamSlot 0 Borrow) f20
      (ix3,f22) = addNd OpAlu   0 i64T 4 [rOff, c3] (ArgAlu AluAdd) f21
      (ld3,f23) = addNd OpLoad  0 TF32 4 [pX, ix3] (ArgLoad LoadBorrow) f22
      (df3,f24) = addNd OpAlu   0 TF32 4 [ld3, rMx] (ArgAlu AluFSub) f23
      (ex3,f25) = addNd OpAlu   0 TF32 4 [df3] (ArgAlu AluExp) f24
      (dv3,f26) = addNd OpAlu   0 TF32 4 [ex3, rSm] (ArgAlu AluFDiv) f25
      (st3,f27) = addNd OpStore 0 TUnit 4 [pO, ix3, dv3] (ArgStore StoreRaw) f26
      (r4, f28) = mkUnitRet 4 f27
      (rnW,f29) = addNd OpRange nfGpuKernelFlag TUnit 1 [pC] (ArgRange AxisLocal 4) f28
      (r1, f30) = mkUnitRet 1 f29
      (rnR,f31) = addNd OpRange nfGpuKernelFlag TUnit 0 [pR] (ArgRange AxisGlobal 1) f30
      (r0, f32) = mkUnitRet 0 f31
      rgns = [ MkRegionNode 0 Nothing  RgnFnBody     [pX, pO, pR, pC] [rnR]            r0
             , MkRegionNode 1 (Just 0) RgnRangeBody  [pRow]           [rMx, rSm, rnW]  r1
             , MkRegionNode 2 (Just 1) RgnReduceBody [c1]             [ld1]            r2
             , MkRegionNode 3 (Just 1) RgnReduceBody [c2]             [ld2]            r3
             , MkRegionNode 4 (Just 1) RgnRangeBody  [c3]             [ld3, st3]       r4 ]
  in { regions := rgns } f32

emitOnePtx : String -> FnGraph -> Either String (String, String)
emitOnePtx fname fg =
  case extractGpuKernelFromFn targetPtxSm86 Nothing fg of
    Nothing => Left ("PTX extract failed: " ++ fg.fnName)
    Just sp => do
      res <- emitPTX (MkUIRModule fg.fnName [] [fg]) [sp] targetPtxSm86
      Right (fname, res.ptxSource)

emitOneMetal : String -> MetalEmitConfig -> FnGraph -> Either String (String, String)
emitOneMetal fname cfg fg =
  case extractGpuKernelFromFn targetMetalM6 Nothing fg of
    Nothing => Left ("Metal extract failed: " ++ fg.fnName)
    Just sp => do
      res <- emitMetalWithConfig cfg (MkUIRModule fg.fnName [] [fg]) [sp] targetMetalM6
      Right (fname, res.mslSource)

swizzleStageCfg : MetalEmitConfig
swizzleStageCfg =
  MkMetalEmitConfig GpuMetalM6 (PlanSimdgroup StageThreadgroup (RasterSerpentineM 31)) True Nothing

writeList : String -> List (String, String) -> IO Bool
writeList _ [] = pure True
writeList dir ((nm, src) :: rest) = do
  Right () <- writeFile (dir ++ "/" ++ nm) src
    | Left err => do putStrLn ("WRITE ERR " ++ nm ++ ": " ++ show err); pure False
  writeList dir rest

collectEither : List (Either String a) -> Either String (List a)
collectEither [] = Right []
collectEither (Left e :: _) = Left e
collectEither (Right x :: xs) = map (x ::) (collectEither xs)

verifyMegaPlans : Either String (List String)
verifyMegaPlans =
  let ptxP = MkMegakernelPlan "gate-ptx-sm86-paged" 64
        (ExecPtxSm86 82 256 (MkWarpRoleSplit 1 2 4 1) 255 (SmemPagedRing 6 16384) 6 2)
        [ MkScratchReq 0 PhaseRmsNorm 0 1 2048 128
        , MkScratchReq 1 PhaseAttention 1 3 2048 128 ]
        [ StageRingEdge 0 6 ScopeGroup
        , PeerEpochEdge 1 0 ScopeSystem OrdRelease OrdAcquire ]
        [ ActIssue 0 0 1, ActWait 0 0 1, ActDrain 0 0 2 ]
      tpuP = MkMegakernelPlan "gate-tpu-v7-ironwood" 64
        (ExecTpuV7 2 4 2 256 256 8 128 6)
        [ MkScratchReq 0 PhaseQkvProj 0 1 33554432 2048
        , MkScratchReq 1 PhaseAttention 1 3 25165824 2048 ]
        [ StageRingEdge 0 2 ScopeDevice
        , SparseCoreStreamEdge 0 2 SparsePush ScopeDevice ]
        [ ActIssue 0 0 1, ActWait 0 0 1, ActDrain 0 0 2
        , ActIssue 1 0 1, ActWaitWrite 1 0 1, ActDrain 1 0 2 ]
      mtlP = MkMegakernelPlan "gate-metal-m6-icb" 64
        (ExecMetalM6 8 256 64 128 True)
        [ MkScratchReq 0 PhaseQkvProj 0 1 24576 64
        , MkScratchReq 1 PhaseAttention 1 3 16384 64
        , MkScratchReq 2 PhaseAttention 1 3 12288 64 ]
        [ StageRingEdge 0 2 ScopeGroup ]
        [ ActIssue 0 0 1, ActWait 0 0 1, ActDrain 0 0 2 ]
  in do
    v1 <- mapFst show (planMegakernel ptxP)
    v2 <- mapFst show (planMegakernel tpuP)
    v3 <- mapFst show (planMegakernel mtlP)
    Right [renderPlanSummary v1, renderPlanSummary v2, renderPlanSummary v3]

export
main : IO ()
main = do
  args <- getArgs
  let outDir = case drop 1 args of (d :: _) => d; [] => "/tmp/gpu_gate_out"
  let ptxFromUOp = collectEither
        [ emitOnePtx "uop_saxpy_f32.ptx"     (mkSaxpyFn "uop_saxpy_f32")
        , emitOnePtx "uop_fused_elem_f32.ptx" (mkFusedElemFn "uop_fused_elem_f32")
        , emitOnePtx "uop_gemm_f16_sm86.ptx" (mkGemmFn "uop_gemm_f16_sm86" TF16 TF32)
        , emitOnePtx "uop_gemm_f32_sm86.ptx" (mkGemmFn "uop_gemm_f32_sm86" TF32 TF32)
        , emitOnePtx "uop_gemv_f32_sm86.ptx" (mkGemvFn "uop_gemv_f32_sm86")
        , emitOnePtx "uop_softmax_f32_sm86.ptx" (mkSoftmaxFn "uop_softmax_f32_sm86")
        ]
  let ptxBlackwell : List (String, String) =
        [ ("bw_mxf4_sm86_shift.ptx", emitTierMxf4GemmKernel NvSm86   "gemm_mxf4_sm86_shift" Mxf4ShiftFusedScale)
        , ("bw_mxf4_sm86_lut.ptx",   emitTierMxf4GemmKernel NvSm86   "gemm_mxf4_sm86_lut"   Mxf4PrmtLutFtzSafe)
        , ("bw_mxf4_sm120a.ptx",     emitTierMxf4GemmKernel NvSm120a "gemm_mxf4_sm120a"     Mxf4ShiftFusedScale)
        , ("bw_mxf4_sm100a.ptx",     emitTierMxf4GemmKernel NvSm100a "gemm_mxf4_sm100a"     Mxf4ShiftFusedScale)
        , ("bw_dequant_sm86.ptx",    emitSm86DequantKernel "dequant_all_sm86")
        , ("bw_router_sm86.ptx",     emitTop8RouterKernel NvSm86   "moe_top8_sm86")
        , ("bw_router_sm120a.ptx",   emitTop8RouterKernel NvSm120a "moe_top8_sm120a")
        , ("bw_router_sm100a.ptx",   emitTop8RouterKernel NvSm100a "moe_top8_sm100a")
        ]
  let ptxDecide : List (String, String) =
        concatMap (\th =>
          [ ("decide_" ++ th.name ++ ".sm86.ptx",   emitDecidePtx "sm_86" th)
          , ("decide_" ++ th.name ++ ".sm120a.ptx", emitDecidePtx "sm_120a" th)
          ]) allDecideTheorems
  let metalExtra = collectEither
        [ emitOneMetal "uop_gemm_f16_tg_swizzle.metal" swizzleStageCfg (mkGemmFn "uop_gemm_f16_tg_swizzle" TF16 TF16)
        , emitOneMetal "uop_gemm_f32_tg_swizzle.metal" swizzleStageCfg (mkGemmFn "uop_gemm_f32_tg_swizzle" TF32 TF32)
        , emitOneMetal "uop_fused_elem_f32.metal"      defaultMetalM6Config (mkFusedElemFn "uop_fused_elem_f32")
        ]
  let metalDecide : List (String, String) =
        map (\th => ("decide_" ++ th.name ++ ".metal", emitDecideMetal th)) allDecideTheorems
  case (ptxFromUOp, metalExtra) of
    (Left e, _) => do putStrLn ("PTX EMIT ERROR: " ++ e); exitFailure
    (_, Left e) => do putStrLn ("METAL EMIT ERROR: " ++ e); exitFailure
    (Right pU, Right mE) => do
      ok1 <- writeList (outDir ++ "/ptx") (pU ++ ptxBlackwell ++ ptxDecide)
      ok2 <- writeList (outDir ++ "/metal") (mE ++ metalDecide)
      if not (ok1 && ok2)
        then exitFailure
        else do
          putStrLn ("DUMP_OK ptx=" ++ show (length pU + length ptxBlackwell + length ptxDecide)
                    ++ " metal=" ++ show (length mE + length metalDecide))
          case verifyMegaPlans of
            Left err => do putStrLn ("MEGAKERNEL FAIL: " ++ err); exitFailure
            Right sums => do
              traverse_ (\s => putStrLn ("MEGA_PLAN " ++ s)) sums
              putStrLn "MEGAKERNEL_PASS"
"""

METAL_PSO_GATE_MM = r"""// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Live Apple Silicon Metal compiler (-Werror zero warnings) & MTLComputePipelineState
// occupancy/SRAM/zero-spill inspector for tools/gpu_gate.py.

#import <Foundation/Foundation.h>
#import <Metal/Metal.h>

#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <regex>
#include <sstream>
#include <string>
#include <vector>

static std::string jsonEsc(const std::string &s) {
  std::string out;
  out.reserve(s.size() + 8);
  for (char c : s) {
    switch (c) {
      case '"':  out += "\\\""; break;
      case '\\': out += "\\\\"; break;
      case '\n': out += "\\n";  break;
      case '\r': out += "\\r";  break;
      case '\t': out += "\\t";  break;
      default:   out.push_back(c); break;
    }
  }
  return out;
}

int main(int argc, char **argv) {
  if (argc < 2) {
    std::cerr << "usage: metal_pso_gate <file1.metal> [file2.metal ...]\n";
    return 2;
  }
  @autoreleasepool {
    id<MTLDevice> dev = MTLCreateSystemDefaultDevice();
    if (!dev) {
      std::cerr << "FATAL: no Metal GPU device available\n";
      return 1;
    }
    const std::string devName = [[dev name] UTF8String];
    std::cout << "{\"device\":\"" << jsonEsc(devName)
              << "\",\"max_tg_mem\":" << [dev maxThreadgroupMemoryLength]
              << ",\"kernels\":[\n";

    std::regex kernelRe(R"(\bkernel\s+void\s+([A-Za-z_][A-Za-z0-9_]*)\s*\()");
    bool first = true;
    for (int i = 1; i < argc; ++i) {
      std::filesystem::path p = argv[i];
      std::ifstream ifs(p);
      std::ostringstream ss;
      ss << ifs.rdbuf();
      std::string src = ss.str();

      bool isMetal4 = (src.find("<metal_tensor>") != std::string::npos)
                   || (src.find("mpp::tensor_ops") != std::string::npos);

      MTLCompileOptions *opts = [[MTLCompileOptions alloc] init];
      if (isMetal4) {
#if defined(__MAC_26_0)
        if (@available(macOS 26.0, *)) {
          opts.languageVersion = MTLLanguageVersion4_0;
        } else {
          if (!first) std::cout << ",\n";
          first = false;
          std::cout << "  {\"file\":\"" << jsonEsc(p.filename().string())
                    << "\",\"kernel\":\"*\",\"ok\":false,\"error\":\"macOS 26+ required for MSL 4.0\"}";
          continue;
        }
#else
        if (!first) std::cout << ",\n";
        first = false;
        std::cout << "  {\"file\":\"" << jsonEsc(p.filename().string())
                  << "\",\"kernel\":\"*\",\"ok\":false,\"error\":\"SDK lacks MSL 4.0\"}";
        continue;
#endif
      } else {
        if (@available(macOS 15.0, *)) opts.languageVersion = MTLLanguageVersion3_2;
        else opts.languageVersion = MTLLanguageVersion3_1;
      }

      NSString *nsSrc = [[NSString alloc] initWithBytes:src.data()
                                                 length:src.size()
                                               encoding:NSUTF8StringEncoding];
      NSError *err = nil;
      id<MTLLibrary> lib = [dev newLibraryWithSource:nsSrc options:opts error:&err];
      std::string diag = err ? [[err localizedDescription] UTF8String] : "";

      if (!lib) {
        if (!first) std::cout << ",\n";
        first = false;
        std::cout << "  {\"file\":\"" << jsonEsc(p.filename().string())
                  << "\",\"kernel\":\"*\",\"msl\":\"" << (isMetal4 ? "4.0" : "3.2")
                  << "\",\"ok\":false,\"warnings\":\"\",\"error\":\"" << jsonEsc(diag) << "\"}";
        continue;
      }

      std::vector<std::string> kNames;
      for (std::sregex_iterator it(src.begin(), src.end(), kernelRe), end; it != end; ++it) {
        kNames.push_back((*it)[1].str());
      }
      if (kNames.empty()) {
        if (!first) std::cout << ",\n";
        first = false;
        std::cout << "  {\"file\":\"" << jsonEsc(p.filename().string())
                  << "\",\"kernel\":\"(none)\",\"msl\":\"" << (isMetal4 ? "4.0" : "3.2")
                  << "\",\"ok\":false,\"warnings\":\"" << jsonEsc(diag)
                  << "\",\"error\":\"no kernel void entry found\"}";
        continue;
      }

      for (const std::string &kn : kNames) {
        if (!first) std::cout << ",\n";
        first = false;
        id<MTLFunction> fn = [lib newFunctionWithName:[NSString stringWithUTF8String:kn.c_str()]];
        if (!fn) {
          std::cout << "  {\"file\":\"" << jsonEsc(p.filename().string())
                    << "\",\"kernel\":\"" << jsonEsc(kn)
                    << "\",\"msl\":\"" << (isMetal4 ? "4.0" : "3.2")
                    << "\",\"ok\":false,\"warnings\":\"" << jsonEsc(diag)
                    << "\",\"error\":\"MTLFunction not found\"}";
          continue;
        }
        NSError *psoErr = nil;
        id<MTLComputePipelineState> pso = [dev newComputePipelineStateWithFunction:fn error:&psoErr];
        if (!pso) {
          std::string pe = psoErr ? [[psoErr localizedDescription] UTF8String] : "PSO creation failed";
          std::cout << "  {\"file\":\"" << jsonEsc(p.filename().string())
                    << "\",\"kernel\":\"" << jsonEsc(kn)
                    << "\",\"msl\":\"" << (isMetal4 ? "4.0" : "3.2")
                    << "\",\"ok\":false,\"warnings\":\"" << jsonEsc(diag)
                    << "\",\"error\":\"" << jsonEsc(pe) << "\"}";
          continue;
        }
        std::cout << "  {\"file\":\"" << jsonEsc(p.filename().string())
                  << "\",\"kernel\":\"" << jsonEsc(kn)
                  << "\",\"msl\":\"" << (isMetal4 ? "4.0" : "3.2")
                  << "\",\"ok\":true,\"warnings\":\"" << jsonEsc(diag)
                  << "\",\"max_threads\":" << [pso maxTotalThreadsPerThreadgroup]
                  << ",\"simd_width\":" << [pso threadExecutionWidth]
                  << ",\"tg_mem\":" << [pso staticThreadgroupMemoryLength]
                  << ",\"error\":\"\"}";
      }
    }
    std::cout << "\n]}\n";
  }
  return 0;
}
"""


@dataclass(frozen=True)
class PtxFinding:
    file: str
    target: str
    version: str
    entries: tuple[str, ...]
    maxntid: int | None
    local_hits: int
    braces_ok: bool
    ptxas_status: str
    errors: tuple[str, ...]


def host_idris_env(repo_root: Path) -> dict[str, str]:
    env = os.environ.copy()
    chez_bin = repo_root / ".toolchain" / "chez" / "bin" / "scheme"
    env["CHEZ"] = str(chez_bin)
    env["PATH"] = f"{chez_bin.parent}:{env.get('PATH', '')}"
    env["IDRIS2_PREFIX"] = str(repo_root / "build" / "idris2-host")
    env["IDRIS2_DATA"] = str(repo_root / ".toolchain" / "idris2" / "idris2-0.8.0" / "support")
    env["IDRIS2_LIBS"] = str(repo_root / ".toolchain" / "idris2" / "idris2-0.8.0" / "lib")
    env["IDRIS2_PACKAGE_PATH"] = (
        f"{repo_root / 'build' / 'idris2-host' / 'idris2-0.8.0'}:"
        f"{repo_root / '.toolchain' / 'idris2' / 'idris2-0.8.0'}"
    )
    return env


def strip_ptx_comments(text: str) -> list[str]:
    return [line.split("//", 1)[0] for line in text.splitlines()]


def balanced_braces(lines: list[str]) -> bool:
    depth = 0
    for line in lines:
        for ch in line:
            if ch == "{":
                depth += 1
            elif ch == "}":
                depth -= 1
                if depth < 0:
                    return False
    return depth == 0


def check_ptx_file(path: Path, ptxas_bin: str | None, tmp_dir: Path) -> PtxFinding:
    raw = path.read_text(encoding="utf-8")
    code_lines = strip_ptx_comments(raw)
    code_text = "\n".join(code_lines)

    errors: list[str] = []
    ver_m = re.search(r"(?m)^\s*\.version\s+([0-9]+\.[0-9]+)", code_text)
    tgt_m = re.search(r"(?m)^\s*\.target\s+(sm_[0-9]+[a-z]?)", code_text)
    addr_m = re.search(r"(?m)^\s*\.address_size\s+64\b", code_text)
    entries = tuple(re.findall(r"\.entry\s+([A-Za-z_$][A-Za-z0-9_$]*)", code_text))

    version = ver_m.group(1) if ver_m else "MISSING"
    target = tgt_m.group(1) if tgt_m else "MISSING"

    if not ver_m:
        errors.append("missing .version directive")
    if not tgt_m:
        errors.append("missing .target directive")
    if not addr_m:
        errors.append("missing .address_size 64 directive")
    if not entries:
        errors.append("no .entry kernel declared")

    # Zero `.local` stack spill enforcement (hadal ptx_gate rule).
    local_hits = len(re.findall(r"(?:\.local\b|\bld\.local\b|\bst\.local\b)", code_text))
    if local_hits > 0:
        errors.append(f"forbidden .local stack spill ({local_hits} occurrence(s))")

    braces_ok = balanced_braces(code_lines)
    if not braces_ok:
        errors.append("unbalanced braces in PTX")

    # Launch-bounds sanity when `.maxntid` is declared.
    maxntid: int | None = None
    ntid_m = re.search(r"(?m)^\s*\.maxntid\s+([0-9]+)(?:\s*,\s*([0-9]+))?(?:\s*,\s*([0-9]+))?", code_text)
    if ntid_m:
        bx = int(ntid_m.group(1))
        by = int(ntid_m.group(2)) if ntid_m.group(2) else 1
        bz = int(ntid_m.group(3)) if ntid_m.group(3) else 1
        maxntid = bx * by * bz
        if maxntid <= 0 or maxntid > 1024:
            errors.append(f".maxntid {maxntid} outside [1, 1024]")
        elif maxntid % 32 != 0:
            errors.append(f".maxntid {maxntid} not a multiple of warp width 32")

    # Target capability isolation checks.
    if target == "sm_86":
        if "tcgen05" in code_text:
            errors.append("sm_86 kernel must not emit Blackwell tcgen05 instructions")
        if "cp.async.bulk.tensor" in code_text:
            errors.append("sm_86 kernel must not emit Hopper/Blackwell TMA instructions")
    elif target == "sm_120a":
        if "tcgen05" in code_text:
            errors.append("sm_120a kernel must not emit datacenter sm_100a tcgen05 instructions")

    if "dequant" in path.name and ".ftz" in code_text:
        errors.append("dequant kernel must not use .ftz (breaks subnormal E2M1/FP8 exactness)")

    # Optional `ptxas --warn-on-spills --Werror` check when CUDA toolkit is present.
    ptxas_status = "skipped (no ptxas)"
    if ptxas_bin and tgt_m:
        cubin = tmp_dir / f"{path.stem}.cubin"
        proc = subprocess.run(
            [ptxas_bin, f"-arch={target}", "-v", "--warn-on-spills", "--Werror", "-o", str(cubin), str(path)],
            capture_output=True,
            text=True,
            timeout=30,
        )
        if proc.returncode != 0:
            ptxas_status = f"FAIL ({proc.returncode})"
            errors.append(f"ptxas failed: {(proc.stderr or proc.stdout).strip()}")
        else:
            reg_m = re.search(r"Used\s+([0-9]+)\s+registers", proc.stderr + proc.stdout)
            ptxas_status = f"OK ({reg_m.group(1)} regs)" if reg_m else "OK"

    return PtxFinding(
        file=path.name,
        target=target,
        version=version,
        entries=entries,
        maxntid=maxntid,
        local_hits=local_hits,
        braces_ok=braces_ok,
        ptxas_status=ptxas_status,
        errors=tuple(errors),
    )


def probe_xcrun_metal() -> tuple[bool, str]:
    """Check if offline Xcode `xcrun -sdk macosx metal` toolchain is installed."""
    if platform.system() != "Darwin":
        return False, "non-macOS host"
    proc = subprocess.run(
        ["xcrun", "-sdk", "macosx", "metal", "--version"],
        capture_output=True,
        text=True,
        timeout=15,
    )
    if proc.returncode == 0:
        first_line = (proc.stdout or proc.stderr).strip().splitlines()[0]
        return True, first_line
    msg = (proc.stderr or proc.stdout).strip().splitlines()[0] if (proc.stderr or proc.stdout) else "unavailable"
    return False, msg


def check_xcrun_metal_file(path: Path, tmp_dir: Path) -> str | None:
    """Compile one `.metal` file with `xcrun -sdk macosx metal -Werror` -> `.metallib`."""
    src = path.read_text(encoding="utf-8")
    is_m4 = "<metal_tensor>" in src or "mpp::tensor_ops" in src
    std_flag = "-std=metal4.0" if is_m4 else "-std=metal3.2"
    air = tmp_dir / f"{path.stem}.air"
    lib = tmp_dir / f"{path.stem}.metallib"
    cproc = subprocess.run(
        ["xcrun", "-sdk", "macosx", "metal", std_flag, "-Werror", "-c", str(path), "-o", str(air)],
        capture_output=True,
        text=True,
        timeout=30,
    )
    if cproc.returncode != 0:
        return f"xcrun metal -Werror failed: {(cproc.stderr or cproc.stdout).strip()}"
    lproc = subprocess.run(
        ["xcrun", "-sdk", "macosx", "metallib", str(air), "-o", str(lib)],
        capture_output=True,
        text=True,
        timeout=30,
    )
    if lproc.returncode != 0:
        # Newer Xcode links metallib directly with `metal -o out.metallib`.
        lproc2 = subprocess.run(
            ["xcrun", "-sdk", "macosx", "metal", str(air), "-o", str(lib)],
            capture_output=True,
            text=True,
            timeout=30,
        )
        if lproc2.returncode != 0:
            return f"metallib link failed: {(lproc2.stderr or lproc2.stdout).strip()}"
    return None


def dump_all_kernels(repo_root: Path, tmp_dir: Path) -> tuple[Path, Path, str]:
    ptx_dir = tmp_dir / "ptx"
    metal_dir = tmp_dir / "metal"
    build_dir = tmp_dir / "idris_build"
    out_dir = tmp_dir / "idris_out"
    for d in (ptx_dir, metal_dir, build_dir, out_dir):
        d.mkdir(parents=True, exist_ok=True)

    idris2_bin = repo_root / ".toolchain" / "idris2" / "bin" / "idris2"
    env = host_idris_env(repo_root)

    # 1. Build & run our UOp PTX / Blackwell / Megakernel / Decide / Metal dumper.
    dumper_idr = tmp_dir / "DumpGpuGate.idr"
    dumper_idr.write_text(IDRIS_DUMPER_SRC, encoding="utf-8")
    c1 = subprocess.run(
        [
            str(idris2_bin),
            "-p", "contrib",
            "-p", "idris-linear",
            "-p", "idris-array",
            "-p", "idris-llvm-uop",
            "--source-dir", str(tmp_dir),
            "--build-dir", str(build_dir),
            "--output-dir", str(out_dir),
            "-o", "dump_gpu_gate",
            str(dumper_idr),
        ],
        env=env,
        check=True,
        capture_output=True,
        text=True,
        timeout=120,
    )
    if not (out_dir / "dump_gpu_gate").exists():
        raise subprocess.CalledProcessError(1, c1.args, output=c1.stdout, stderr=c1.stderr)
    run_gate = subprocess.run(
        [str(out_dir / "dump_gpu_gate"), str(tmp_dir)],
        env=env,
        check=True,
        capture_output=True,
        text=True,
        timeout=60,
    )

    # 2. Also dump all 19 benchmark Metal shaders from `bench/ml/DumpMetalBench.idr`.
    bench_dir = repo_root / "bench" / "ml"
    bench_idr = bench_dir / "DumpMetalBench.idr"
    c2 = subprocess.run(
        [
            str(idris2_bin),
            "-p", "contrib",
            "-p", "idris-linear",
            "-p", "idris-array",
            "-p", "idris-llvm-uop",
            "--source-dir", str(bench_dir),
            "--build-dir", str(build_dir / "bench"),
            "--output-dir", str(out_dir),
            "-o", "dump_metal_bench",
            str(bench_idr),
        ],
        env=env,
        check=True,
        capture_output=True,
        text=True,
        timeout=120,
    )
    if not (out_dir / "dump_metal_bench").exists():
        raise subprocess.CalledProcessError(1, c2.args, output=c2.stdout, stderr=c2.stderr)
    subprocess.run(
        [str(out_dir / "dump_metal_bench"), "--out-dir", str(metal_dir)],
        env=env,
        check=True,
        capture_output=True,
        text=True,
        timeout=30,
    )
    return ptx_dir, metal_dir, run_gate.stdout


def run_live_metal_pso_gate(metal_files: list[Path], tmp_dir: Path) -> dict:
    mm_path = tmp_dir / "metal_pso_gate.mm"
    bin_path = tmp_dir / "metal_pso_gate"
    mm_path.write_text(METAL_PSO_GATE_MM, encoding="utf-8")
    subprocess.run(
        [
            "clang++",
            "-std=c++20",
            "-O2",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-fobjc-arc",
            "-framework", "Metal",
            "-framework", "Foundation",
            str(mm_path),
            "-o", str(bin_path),
        ],
        check=True,
        capture_output=True,
        text=True,
        timeout=60,
    )
    proc = subprocess.run(
        [str(bin_path), *[str(p) for p in metal_files]],
        check=True,
        capture_output=True,
        text=True,
        timeout=120,
    )
    return json.loads(proc.stdout)


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(
        description="idris-llvm GPU zero-spill, warning-free, and live Metal occupancy gate."
    )
    parser.add_argument(
        "--root",
        type=Path,
        default=Path(__file__).resolve().parent.parent,
        help="Repository root directory.",
    )
    parser.add_argument(
        "--min-threads",
        type=int,
        default=256,
        help="Minimum MTLComputePipelineState.maxTotalThreadsPerThreadgroup (default: 256).",
    )
    parser.add_argument("--ptx-only", action="store_true", help="Run PTX gate only.")
    parser.add_argument("--metal-only", action="store_true", help="Run Metal gate only.")
    args = parser.parse_args(argv)

    repo_root = args.root.resolve()
    failures: list[str] = []

    with tempfile.TemporaryDirectory(prefix="idris_gpu_gate_") as td:
        tmp_dir = Path(td)
        try:
            ptx_dir, metal_dir, dump_log = dump_all_kernels(repo_root, tmp_dir)
        except subprocess.CalledProcessError as exc:
            print("gpu_gate: failed emitting pure-Idris GPU kernels:", file=sys.stderr)
            if exc.stdout:
                print(exc.stdout, file=sys.stderr)
            if exc.stderr:
                print(exc.stderr, file=sys.stderr)
            return 1

        mega_ok = "MEGAKERNEL_PASS" in dump_log
        mega_lines = [ln[len("MEGA_PLAN "):] for ln in dump_log.splitlines() if ln.startswith("MEGA_PLAN ")]
        print("gpu_gate: Megakernel static budget & sync protocol gate:")
        for ml in mega_lines:
            print(f"  {ml}")
        print(f"  UOp.Emit.Megakernel (PTX sm_86 / TPU v7 / Metal M6): {'PASS' if mega_ok else 'FAIL'}")
        if not mega_ok:
            failures.append("UOp.Emit.Megakernel verifier did not report PASS")

        # --- 1. PTX Static + Optional ptxas Gate ---
        if not args.metal_only:
            ptx_files = sorted(ptx_dir.glob("*.ptx"))
            ptxas_bin = shutil.which("ptxas")
            ptxas_note = ptxas_bin if ptxas_bin else "not installed on macOS (static zero-spill gate active)"
            print(f"\nPTX Zero-Spill & Structural Gate ({len(ptx_files)} kernels, ptxas: {ptxas_note}):")
            print(f"  {'file':<42} {'target':<8} {'ver':<5} {'maxntid':>7} {'local':>5}  status")
            print(f"  {'-' * 42} {'-' * 8} {'-' * 5} {'-' * 7} {'-' * 5}  {'-' * 16}")
            for pf in ptx_files:
                res = check_ptx_file(pf, ptxas_bin, tmp_dir)
                ntid_s = str(res.maxntid) if res.maxntid is not None else "-"
                st = "PASS" if not res.errors else "FAIL"
                print(
                    f"  {res.file:<42} {res.target:<8} {res.version:<5} "
                    f"{ntid_s:>7} {res.local_hits:>5}  {st}"
                )
                for err in res.errors:
                    print(f"    -> {err}")
                    failures.append(f"PTX {res.file}: {err}")

        # --- 2. Metal Live Compile + Occupancy / Zero-Spill Gate ---
        if not args.ptx_only:
            metal_files = sorted(metal_dir.glob("*.metal"))
            has_xcrun, xcrun_note = probe_xcrun_metal()
            print(f"\nMetal MSL Live Zero-Warning & Occupancy Gate ({len(metal_files)} shaders):")
            print(f"  xcrun metal toolchain : {'available (' + xcrun_note + ')' if has_xcrun else 'unavailable (' + xcrun_note + '); using live Metal.framework compiler'}")

            if has_xcrun:
                for mf in metal_files:
                    xerr = check_xcrun_metal_file(mf, tmp_dir)
                    if xerr:
                        failures.append(f"xcrun metal {mf.name}: {xerr}")

            if platform.system() != "Darwin":
                print("  live Metal.framework PSO inspection skipped on non-macOS host")
            else:
                report = run_live_metal_pso_gate(metal_files, tmp_dir)
                max_tg_mem = min(32768, int(report.get("max_tg_mem", 32768)))
                print(f"  live GPU device       : {report['device']} (TG SRAM cap={max_tg_mem} B, min_threads={args.min_threads})")
                print(f"  {'shader':<38} {'msl':<4} {'maxTh':>6} {'simdW':>5} {'tgMem':>7}  status")
                print(f"  {'-' * 38} {'-' * 4} {'-' * 6} {'-' * 5} {'-' * 7}  {'-' * 16}")

                for k in report["kernels"]:
                    k_errs: list[str] = []
                    if not k["ok"]:
                        k_errs.append(k.get("error", "compile/PSO failure"))
                    if k.get("warnings"):
                        k_errs.append(f"compiler warnings (-Werror): {k['warnings']}")
                    max_th = int(k.get("max_threads", 0))
                    simd_w = int(k.get("simd_width", 0))
                    tg_mem = int(k.get("tg_mem", 0))
                    if k["ok"]:
                        if simd_w != 32:
                            k_errs.append(f"threadExecutionWidth={simd_w} != 32")
                        if tg_mem > max_tg_mem:
                            k_errs.append(f"staticThreadgroupMemoryLength={tg_mem} > {max_tg_mem}")
                        if max_th < args.min_threads:
                            k_errs.append(f"low occupancy / register spill: maxTotalThreads={max_th} < {args.min_threads}")

                    st = "PASS" if not k_errs else "FAIL"
                    print(
                        f"  {k['file']:<38} {k.get('msl', '?'):<4} "
                        f"{max_th:>6} {simd_w:>5} {tg_mem:>7}  {st}"
                    )
                    for err in k_errs:
                        print(f"    -> {err}")
                        failures.append(f"Metal {k['file']} ({k['kernel']}): {err}")

    if failures:
        print(f"\ngpu_gate: FAIL ({len(failures)} finding(s))", file=sys.stderr)
        for f in failures:
            print(f"  - {f}", file=sys.stderr)
        return 1

    print("\ngpu_gate: PASS (all PTX, Metal, and Megakernel gates green; 0 spills, 0 warnings)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
