-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pure `%default total` LLVM 24 `.ll` microkernel emitter for our locked CPU floor:
||| - `apple-m6` / `apple-m4` ARMv9.2+ SME2 `32x32` (`2x2` ZA tiles, `za0.s..za3.s`):
|||   direct `@llvm.aarch64.sme.{zero,mopa,mopa.wide,smopa.wide,luti4,write.horiz,read.horiz}`
|||   with `"aarch64_pstate_sm_enabled"`, `"aarch64_new_za"`, `"vscale_range"="4,4"`,
|||   and ZT0 1-instruction E2M1 MXFP4 LUT unpacking.
||| - `zen3` (`znver3`) spill-free `6x16` FP32 AVX2+FMA microkernel (`12` accumulator +
|||   `2` B-vector + `2` A-broadcast = exact `16` YMMs, strict `-avx512f`, `dso_local`),
|||   plus `vpshufb` + F16C `@llvm.x86.vcvtph2ps.256` MXFP4 register unpack.
module UOp.Emit.CpuMicrokernel

import Data.List
import Data.Nat
import Data.String
import UOp.TargetProofs

%default total

-- 1. Single-Source Hardware Geometry Constants & Erased Proofs

public export sme2SvlBytes, sme2TileElems32, sme2GridRows, sme2GridCols, sme2ZaTiles, sme2TileM, sme2TileN, sme2Zt0Bytes : Nat
sme2SvlBytes = 64; sme2TileElems32 = 16; sme2GridRows = 2; sme2GridCols = 2
sme2ZaTiles  = 4;  sme2TileM       = 32; sme2TileN    = 32; sme2Zt0Bytes = 64

public export zen3YmmTotal, zen3Mr, zen3NrVecs, zen3Nr, zen3AccYmms, zen3BVecYmms, zen3ABcastYmms : Nat
zen3YmmTotal = 16; zen3Mr = 6; zen3NrVecs = 2; zen3Nr = 16
zen3AccYmms  = 12; zen3BVecYmms = 2; zen3ABcastYmms = 2

||| Erased geometry proof for the `32x32` (`2x2` ZA tiles, `SVL=512b`) SME2 microkernel
||| and 64-byte `ZT0` codebook alignment.
public export
0 sme2GeometrySound :
  ( UOp.Emit.CpuMicrokernel.sme2GridRows * UOp.Emit.CpuMicrokernel.sme2TileElems32 = UOp.Emit.CpuMicrokernel.sme2TileM
  , UOp.Emit.CpuMicrokernel.sme2GridCols * UOp.Emit.CpuMicrokernel.sme2TileElems32 = UOp.Emit.CpuMicrokernel.sme2TileN
  , UOp.Emit.CpuMicrokernel.sme2GridRows * UOp.Emit.CpuMicrokernel.sme2GridCols = UOp.Emit.CpuMicrokernel.sme2ZaTiles
  , 4 * UOp.Emit.CpuMicrokernel.sme2TileElems32 = UOp.Emit.CpuMicrokernel.sme2SvlBytes
  , 16 * 4 = UOp.Emit.CpuMicrokernel.sme2Zt0Bytes
  , UOp.TargetProofs.targetAppleM6.vectorBits = 8 * UOp.Emit.CpuMicrokernel.sme2SvlBytes
  )
sme2GeometrySound = (Refl, Refl, Refl, Refl, Refl, Refl)

||| Erased register-budget proof certifying Zen 3 `6x16` uses exactly all 16 YMMs
||| (`12` accumulators + `2` B-vectors + `2` A-broadcasts = `16`, zero spills).
public export
0 zen3RegBudgetSound :
  ( UOp.Emit.CpuMicrokernel.zen3Mr * UOp.Emit.CpuMicrokernel.zen3NrVecs = UOp.Emit.CpuMicrokernel.zen3AccYmms
  , UOp.Emit.CpuMicrokernel.zen3NrVecs * 8 = UOp.Emit.CpuMicrokernel.zen3Nr
  , UOp.Emit.CpuMicrokernel.zen3AccYmms + UOp.Emit.CpuMicrokernel.zen3BVecYmms + UOp.Emit.CpuMicrokernel.zen3ABcastYmms
      = UOp.Emit.CpuMicrokernel.zen3YmmTotal
  , UOp.TargetProofs.targetZen3.vectorBits = 256
  )
zen3RegBudgetSound = (Refl, Refl, Refl, Refl)

-- 2. Closed Target & Kernel Kind ADTs (Illegal Combinations Unrepresentable)

public export data AppleSme2Cpu = AppleM4 | AppleM6

public export
appleSme2CpuName : AppleSme2Cpu -> String
appleSme2CpuName AppleM4 = "apple-m4"
appleSme2CpuName AppleM6 = "apple-m6"

public export appleSme2Features, zen3Features : String
appleSme2Features = "+fp-armv8,+neon,+fullfp16,+dotprod,+i8mm,+bf16,+lse,+lse2,+cssc,+faminmax,+sha3,+sme,+sme2"
zen3Features      = "+avx2,+fma,+bmi,+bmi2,+lzcnt,+popcnt,+movbe,+f16c,+cx16,+crc32,+adx,-avx512f"

||| Closed `32x32` SME2 microkernel variants. Pairing LUT mode with operand precision
||| in one sum makes mismatched ZT0-LUT / MOPA combinations unrepresentable.
public export
data Sme2KernelKind
  = Sme2Fp32 | Sme2Fp16Wide | Sme2Bf16Wide | Sme2Int8Wide | Sme2Mxfp4Int8Lut | Sme2Mxfp4Fp16Lut

public export data Sme2AccumInit = ZaZero | ZaLoadC

public export
record Sme2KernelSpec where
  constructor MkSme2KernelSpec
  fnName    : String
  cpu       : AppleSme2Cpu
  kind      : Sme2KernelKind
  accumInit : Sme2AccumInit

public export
record Sme2OpMeta where
  constructor MkSme2OpMeta
  inVecTy, predTy, predSuffix, mopaIntr, accScalar, accVecTy, accSuffix : String
  kStep, aBytesStep : Nat
  usesZt0 : Bool

public export
sme2OpMeta : Sme2KernelKind -> Sme2OpMeta
sme2OpMeta Sme2Fp32         = MkSme2OpMeta "<vscale x 4 x float>"  "<vscale x 4 x i1>"  "nxv4i1"  "@llvm.aarch64.sme.mopa.nxv4f32"       "float" "<vscale x 4 x float>" "nxv4f32" 1 128 False
sme2OpMeta Sme2Fp16Wide     = MkSme2OpMeta "<vscale x 8 x half>"   "<vscale x 8 x i1>"  "nxv8i1"  "@llvm.aarch64.sme.mopa.wide.nxv8f16"  "float" "<vscale x 4 x float>" "nxv4f32" 2 128 False
sme2OpMeta Sme2Bf16Wide     = MkSme2OpMeta "<vscale x 8 x bfloat>" "<vscale x 8 x i1>"  "nxv8i1"  "@llvm.aarch64.sme.mopa.wide.nxv8bf16" "float" "<vscale x 4 x float>" "nxv4f32" 2 128 False
sme2OpMeta Sme2Int8Wide     = MkSme2OpMeta "<vscale x 16 x i8>"    "<vscale x 16 x i1>" "nxv16i1" "@llvm.aarch64.sme.smopa.wide.nxv16i8" "i32"   "<vscale x 4 x i32>"   "nxv4i32" 4 128 False
sme2OpMeta Sme2Mxfp4Int8Lut = MkSme2OpMeta "<vscale x 16 x i8>"    "<vscale x 16 x i1>" "nxv16i1" "@llvm.aarch64.sme.smopa.wide.nxv16i8" "i32"   "<vscale x 4 x i32>"   "nxv4i32" 4 128 True
sme2OpMeta Sme2Mxfp4Fp16Lut = MkSme2OpMeta "<vscale x 8 x half>"   "<vscale x 8 x i1>"  "nxv8i1"  "@llvm.aarch64.sme.mopa.wide.nxv8f16"  "float" "<vscale x 4 x float>" "nxv4f32" 4 256 True

joinSep : String -> List String -> String
joinSep _   []        = ""
joinSep _   [x]       = x
joinSep sep (x :: xs) = x ++ sep ++ joinSep sep xs

joinLines : List String -> String
joinLines = joinSep "\n"

-- 3. Apple M4/M6 SME2 32x32 (2x2 ZA Tile) LLVM 24 Emitter

sme2AttrLine : Nat -> AppleSme2Cpu -> Bool -> String
sme2AttrLine idx cpu useZt0 =
  "attributes #" ++ show idx ++ " = { nounwind \"target-cpu\"=\"" ++ appleSme2CpuName cpu
  ++ "\" \"target-features\"=\"" ++ appleSme2Features
  ++ "\" \"aarch64_pstate_sm_enabled\" \"aarch64_new_za\""
  ++ (if useZt0 then " \"aarch64_new_zt0\"" else "") ++ " \"vscale_range\"=\"4,4\" }"

emitMopa2x2 : Sme2OpMeta -> String -> String -> String -> String -> String -> List String
emitMopa2x2 m pg a0 a1 b0 b1 =
  let one : Nat -> String -> String -> String
      one t a b = "  call void " ++ m.mopaIntr ++ "(i32 " ++ show t ++ ", " ++ m.predTy ++ " " ++ pg
               ++ ", " ++ m.predTy ++ " " ++ pg ++ ", " ++ m.inVecTy ++ " " ++ a ++ ", " ++ m.inVecTy ++ " " ++ b ++ ")"
  in [ one 0 a0 b0, one 1 a0 b1, one 2 a1 b0, one 3 a1 b1 ]

emitSme2KBody : Sme2KernelKind -> Sme2OpMeta -> String -> List String
emitSme2KBody Sme2Mxfp4Int8Lut m pg =
  [ "  %ap1 = getelementptr inbounds i8, ptr %ap, i64 64"
  , "  %a0 = load " ++ m.inVecTy ++ ", ptr %ap, align 64"
  , "  %a1 = load " ++ m.inVecTy ++ ", ptr %ap1, align 64"
  , "  %b_raw = load <vscale x 16 x i8>, ptr %bp, align 64"
  , "  %b0 = call <vscale x 16 x i8> @llvm.aarch64.sme.luti4.lane.zt.nxv16i8(i32 0, <vscale x 16 x i8> %b_raw, i32 0)"
  , "  %b1 = call <vscale x 16 x i8> @llvm.aarch64.sme.luti4.lane.zt.nxv16i8(i32 0, <vscale x 16 x i8> %b_raw, i32 1)"
  ] ++ emitMopa2x2 m pg "%a0" "%a1" "%b0" "%b1" ++ [ "  %bp_next = getelementptr inbounds i8, ptr %bp, i64 64" ]
emitSme2KBody Sme2Mxfp4Fp16Lut m pg =
  -- Unroll two K+=2 steps per 64B packed MXFP4 B load (lanes 0 & 1) to avoid over-read.
  [ "  %ap1 = getelementptr inbounds i8, ptr %ap, i64 64"
  , "  %ap2 = getelementptr inbounds i8, ptr %ap, i64 128"
  , "  %ap3 = getelementptr inbounds i8, ptr %ap, i64 192"
  , "  %a0 = load " ++ m.inVecTy ++ ", ptr %ap, align 64"
  , "  %a1 = load " ++ m.inVecTy ++ ", ptr %ap1, align 64"
  , "  %a2 = load " ++ m.inVecTy ++ ", ptr %ap2, align 64"
  , "  %a3 = load " ++ m.inVecTy ++ ", ptr %ap3, align 64"
  , "  %b_raw = load <vscale x 16 x i8>, ptr %bp, align 64"
  , "  %bp0 = call { <vscale x 8 x half>, <vscale x 8 x half> } @llvm.aarch64.sme.luti4.lane.zt.x2.nxv8f16(i32 0, <vscale x 16 x i8> %b_raw, i32 0)"
  , "  %b0 = extractvalue { <vscale x 8 x half>, <vscale x 8 x half> } %bp0, 0"
  , "  %b1 = extractvalue { <vscale x 8 x half>, <vscale x 8 x half> } %bp0, 1"
  ] ++ emitMopa2x2 m pg "%a0" "%a1" "%b0" "%b1" ++
  [ "  %bp1 = call { <vscale x 8 x half>, <vscale x 8 x half> } @llvm.aarch64.sme.luti4.lane.zt.x2.nxv8f16(i32 0, <vscale x 16 x i8> %b_raw, i32 1)"
  , "  %b2 = extractvalue { <vscale x 8 x half>, <vscale x 8 x half> } %bp1, 0"
  , "  %b3 = extractvalue { <vscale x 8 x half>, <vscale x 8 x half> } %bp1, 1"
  ] ++ emitMopa2x2 m pg "%a2" "%a3" "%b2" "%b3" ++ [ "  %bp_next = getelementptr inbounds i8, ptr %bp, i64 64" ]
emitSme2KBody _ m pg =
  [ "  %ap1 = getelementptr inbounds i8, ptr %ap, i64 64"
  , "  %bp1 = getelementptr inbounds i8, ptr %bp, i64 64"
  , "  %a0 = load " ++ m.inVecTy ++ ", ptr %ap, align 64"
  , "  %a1 = load " ++ m.inVecTy ++ ", ptr %ap1, align 64"
  , "  %b0 = load " ++ m.inVecTy ++ ", ptr %bp, align 64"
  , "  %b1 = load " ++ m.inVecTy ++ ", ptr %bp1, align 64"
  ] ++ emitMopa2x2 m pg "%a0" "%a1" "%b0" "%b1" ++ [ "  %bp_next = getelementptr inbounds i8, ptr %bp, i64 128" ]

||| Shared horizontal `2x2` ZA-tile transfer loop: `isLoad = True` preloads `C` via
||| `write.horiz`; `isLoad = False` drains `za0..za3` back to `C` via `read.horiz`.
emitZaHorizLoop : Bool -> Sme2OpMeta -> String -> List String -> String -> List String
emitZaHorizLoop isLoad m lbl preds nextLbl =
  let p    = if isLoad then "l" else "s"
      phiIn = joinSep ", " (map (\b => "[ 0, " ++ b ++ " ]") preds ++ [ "[ %" ++ p ++ "r_n, %" ++ lbl ++ " ]" ])
      wIntr = "@llvm.aarch64.sme.write.horiz." ++ m.accSuffix
      rIntr = "@llvm.aarch64.sme.read.horiz." ++ m.accSuffix
      ptrs  = [ "%" ++ p ++ "t0", "%" ++ p ++ "t1", "%" ++ p ++ "b0", "%" ++ p ++ "b1" ]
      xfer  = if isLoad
                then zipWith (\i, pt => "  %" ++ p ++ "v" ++ show i ++ " = load " ++ m.accVecTy ++ ", ptr " ++ pt ++ ", align 4") [0..3] ptrs
                  ++ map (\i => "  call void " ++ wIntr ++ "(i32 " ++ show i ++ ", i32 %" ++ p ++ "r, <vscale x 4 x i1> %pg4, " ++ m.accVecTy ++ " %" ++ p ++ "v" ++ show i ++ ")") [0..3]
                else map (\i => "  %" ++ p ++ "v" ++ show i ++ " = call " ++ m.accVecTy ++ " " ++ rIntr ++ "(" ++ m.accVecTy ++ " zeroinitializer, <vscale x 4 x i1> %pg4, i32 " ++ show i ++ ", i32 %" ++ p ++ "r)") [0..3]
                  ++ zipWith (\i, pt => "  store " ++ m.accVecTy ++ " %" ++ p ++ "v" ++ show i ++ ", ptr " ++ pt ++ ", align 4") [0..3] ptrs
  in [ lbl ++ ":"
     , "  %" ++ p ++ "r = phi i32 " ++ phiIn
     , "  %" ++ p ++ "r64 = zext i32 %" ++ p ++ "r to i64"
     , "  %" ++ p ++ "ot = mul nsw i64 %" ++ p ++ "r64, %ldc"
     , "  %" ++ p ++ "rb = add nuw nsw i64 %" ++ p ++ "r64, 16"
     , "  %" ++ p ++ "ob = mul nsw i64 %" ++ p ++ "rb, %ldc"
     , "  %" ++ p ++ "t0 = getelementptr inbounds " ++ m.accScalar ++ ", ptr %C, i64 %" ++ p ++ "ot"
     , "  %" ++ p ++ "t1 = getelementptr inbounds " ++ m.accScalar ++ ", ptr %" ++ p ++ "t0, i64 16"
     , "  %" ++ p ++ "b0 = getelementptr inbounds " ++ m.accScalar ++ ", ptr %C, i64 %" ++ p ++ "ob"
     , "  %" ++ p ++ "b1 = getelementptr inbounds " ++ m.accScalar ++ ", ptr %" ++ p ++ "b0, i64 16"
     ] ++ xfer ++
     [ "  %" ++ p ++ "r_n = add nuw nsw i32 %" ++ p ++ "r, 1"
     , "  %" ++ p ++ "ok = icmp ult i32 %" ++ p ++ "r_n, 16"
     , "  br i1 %" ++ p ++ "ok, label %" ++ lbl ++ ", label %" ++ nextLbl
     ]

||| Emit one `32x32` SME2 microkernel definition referencing attribute group `attrIdx`.
public export
emitSme2KernelFn : Nat -> Sme2KernelSpec -> String
emitSme2KernelFn attrIdx sp =
  let m      = sme2OpMeta sp.kind
      needPg = m.predSuffix /= "nxv4i1"
      pgName = if needPg then "%pg_op" else "%pg4"
      preBlk = case sp.accumInit of ZaZero => "%entry"; ZaLoadC => "%k_guard"
      params = "ptr noalias readonly %A, ptr noalias readonly %B, ptr noalias %C, "
            ++ (if m.usesZt0 then "ptr noalias readonly %lut, " else "") ++ "i64 %K, i64 %ldc"
      initLs = case sp.accumInit of
                 ZaZero  => [ "  call void @llvm.aarch64.sme.zero(i32 255)" ]
                 ZaLoadC => [ "  br label %load_c" ] ++ emitZaHorizLoop True m "load_c" ["%entry"] "k_guard" ++ [ "k_guard:" ]
      zt0Ls  = if m.usesZt0 then [ "  call void @llvm.aarch64.sme.ldr.zt(i32 0, ptr %lut)" ] else []
      pgOpLs = if needPg then [ "  %pg_op = call " ++ m.predTy ++ " @llvm.aarch64.sve.ptrue." ++ m.predSuffix ++ "(i32 31)" ] else []
  in joinLines $
       [ "define void @" ++ sp.fnName ++ "(" ++ params ++ ") #" ++ show attrIdx ++ " {"
       , "entry:"
       , "  %pg4 = call <vscale x 4 x i1> @llvm.aarch64.sve.ptrue.nxv4i1(i32 31)"
       ] ++ pgOpLs ++ zt0Ls ++ initLs ++
       [ "  %has_k = icmp sgt i64 %K, 0"
       , "  br i1 %has_k, label %k_loop, label %store_c"
       , "k_loop:"
       , "  %k = phi i64 [ 0, " ++ preBlk ++ " ], [ %k_next, %k_loop ]"
       , "  %ap = phi ptr [ %A, " ++ preBlk ++ " ], [ %ap_next, %k_loop ]"
       , "  %bp = phi ptr [ %B, " ++ preBlk ++ " ], [ %bp_next, %k_loop ]"
       ] ++ emitSme2KBody sp.kind m pgName ++
       [ "  %ap_next = getelementptr inbounds i8, ptr %ap, i64 " ++ show m.aBytesStep
       , "  %k_next = add nuw nsw i64 %k, " ++ show m.kStep
       , "  %cont = icmp slt i64 %k_next, %K"
       , "  br i1 %cont, label %k_loop, label %store_c"
       ] ++ emitZaHorizLoop False m "store_c" [preBlk, "%k_loop"] "done" ++
       [ "done:", "  ret void", "}" ]

||| Emit a complete `opt -passes=verify`-clean LLVM 24 module containing all `32x32`
||| SME2 microkernels (FP32, FP16, BF16, INT8, MXFP4-INT8 LUTI4, MXFP4-FP16 LUTI4).
public export
emitAppleSme2Module : AppleSme2Cpu -> String
emitAppleSme2Module cpu =
  let zeros48 = joinSep ", " (replicate 48 "i8 0")
      hdr =
        [ "; SPDX-License-Identifier: 0BSD"
        , "target datalayout = \"e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32\""
        , "target triple = \"arm64-apple-macosx14.0\""
        , "@k_e2m1_int8_zt0 = private unnamed_addr constant [64 x i8] ["
            ++ "i8 0, i8 1, i8 2, i8 3, i8 4, i8 6, i8 8, i8 12, i8 0, i8 -1, i8 -2, i8 -3, i8 -4, i8 -6, i8 -8, i8 -12, "
            ++ zeros48 ++ "], align 64"
        , "declare <vscale x 4 x i1> @llvm.aarch64.sve.ptrue.nxv4i1(i32)"
        , "declare <vscale x 8 x i1> @llvm.aarch64.sve.ptrue.nxv8i1(i32)"
        , "declare <vscale x 16 x i1> @llvm.aarch64.sve.ptrue.nxv16i1(i32)"
        , "declare void @llvm.aarch64.sme.zero(i32)"
        , "declare void @llvm.aarch64.sme.mopa.nxv4f32(i32, <vscale x 4 x i1>, <vscale x 4 x i1>, <vscale x 4 x float>, <vscale x 4 x float>)"
        , "declare void @llvm.aarch64.sme.mopa.wide.nxv8f16(i32, <vscale x 8 x i1>, <vscale x 8 x i1>, <vscale x 8 x half>, <vscale x 8 x half>)"
        , "declare void @llvm.aarch64.sme.mopa.wide.nxv8bf16(i32, <vscale x 8 x i1>, <vscale x 8 x i1>, <vscale x 8 x bfloat>, <vscale x 8 x bfloat>)"
        , "declare void @llvm.aarch64.sme.smopa.wide.nxv16i8(i32, <vscale x 16 x i1>, <vscale x 16 x i1>, <vscale x 16 x i8>, <vscale x 16 x i8>)"
        , "declare void @llvm.aarch64.sme.write.horiz.nxv4f32(i32, i32, <vscale x 4 x i1>, <vscale x 4 x float>)"
        , "declare <vscale x 4 x float> @llvm.aarch64.sme.read.horiz.nxv4f32(<vscale x 4 x float>, <vscale x 4 x i1>, i32, i32)"
        , "declare void @llvm.aarch64.sme.write.horiz.nxv4i32(i32, i32, <vscale x 4 x i1>, <vscale x 4 x i32>)"
        , "declare <vscale x 4 x i32> @llvm.aarch64.sme.read.horiz.nxv4i32(<vscale x 4 x i32>, <vscale x 4 x i1>, i32, i32)"
        , "declare void @llvm.aarch64.sme.ldr.zt(i32, ptr)"
        , "declare <vscale x 16 x i8> @llvm.aarch64.sme.luti4.lane.zt.nxv16i8(i32, <vscale x 16 x i8>, i32)"
        , "declare { <vscale x 8 x half>, <vscale x 8 x half> } @llvm.aarch64.sme.luti4.lane.zt.x2.nxv8f16(i32, <vscale x 16 x i8>, i32)"
        ]
      fns =
        [ emitSme2KernelFn 0 (MkSme2KernelSpec "gemm_sme2_32x32_f32"       cpu Sme2Fp32         ZaLoadC)
        , emitSme2KernelFn 0 (MkSme2KernelSpec "gemm_sme2_32x32_f16"       cpu Sme2Fp16Wide     ZaZero)
        , emitSme2KernelFn 0 (MkSme2KernelSpec "gemm_sme2_32x32_bf16"      cpu Sme2Bf16Wide     ZaZero)
        , emitSme2KernelFn 0 (MkSme2KernelSpec "gemm_sme2_32x32_i8"        cpu Sme2Int8Wide     ZaZero)
        , emitSme2KernelFn 1 (MkSme2KernelSpec "gemm_sme2_32x32_mxfp4_i8"  cpu Sme2Mxfp4Int8Lut ZaZero)
        , emitSme2KernelFn 1 (MkSme2KernelSpec "gemm_sme2_32x32_mxfp4_f16" cpu Sme2Mxfp4Fp16Lut ZaZero)
        ]
  in joinLines (hdr ++ fns ++ [sme2AttrLine 0 cpu False, sme2AttrLine 1 cpu True]) ++ "\n"

-- 4. AMD Zen 3 (znver3) Spill-Free 6x16 AVX2+FMA + MXFP4 (vpshufb + F16C) Emitter

zen3Rows : List Nat
zen3Rows = [0, 1, 2, 3, 4, 5]

emitZen3RowFma : Nat -> List String
emitZen3RowFma r =
  let rs  = show r
      ptr = if r == 0 then "%ap" else "%ap_r" ++ rs
      gep = if r == 0 then [] else [ "  " ++ ptr ++ " = getelementptr inbounds float, ptr %ap, i64 " ++ rs ]
  in gep ++
     [ "  %as" ++ rs ++ " = load float, ptr " ++ ptr ++ ", align 4"
     , "  %ai" ++ rs ++ " = insertelement <8 x float> poison, float %as" ++ rs ++ ", i32 0"
     , "  %av" ++ rs ++ " = shufflevector <8 x float> %ai" ++ rs ++ ", <8 x float> poison, <8 x i32> zeroinitializer"
     , "  %n" ++ rs ++ "0 = call <8 x float> @llvm.fma.v8f32(<8 x float> %av" ++ rs ++ ", <8 x float> %bv0, <8 x float> %acc" ++ rs ++ "0)"
     , "  %n" ++ rs ++ "1 = call <8 x float> @llvm.fma.v8f32(<8 x float> %av" ++ rs ++ ", <8 x float> %bv1, <8 x float> %acc" ++ rs ++ "1)"
     ]

||| Emit the spill-free `6x16` FP32 Zen 3 microkernel (12 accum + 2 B + 2 A = 16 YMMs).
public export
emitZen3Gemm6x16Fn : String -> String
emitZen3Gemm6x16Fn fnName =
  let pair : (Nat -> String -> List String) -> List String
      pair f = concatMap (\r => f r (show r)) zen3Rows
      cPtrs : Nat -> String -> List String
      cPtrs r rs =
        let off = case r of 0 => "0"; 1 => "%ldc"; 2 => "%ldc2"; 3 => "%ldc3"; 4 => "%ldc4"; _ => "%ldc5"
        in [ "  %c" ++ rs ++ "0 = getelementptr inbounds float, ptr %C, i64 " ++ off
           , "  %c" ++ rs ++ "1 = getelementptr inbounds float, ptr %c" ++ rs ++ "0, i64 8" ]
      cLoads  = pair (\_, rs => [ "  %i" ++ rs ++ "0 = load <8 x float>, ptr %c" ++ rs ++ "0, align 4"
                                , "  %i" ++ rs ++ "1 = load <8 x float>, ptr %c" ++ rs ++ "1, align 4" ])
      kPhis   = pair (\_, rs => [ "  %acc" ++ rs ++ "0 = phi <8 x float> [ %i" ++ rs ++ "0, %entry ], [ %n" ++ rs ++ "0, %k_loop ]"
                                , "  %acc" ++ rs ++ "1 = phi <8 x float> [ %i" ++ rs ++ "1, %entry ], [ %n" ++ rs ++ "1, %k_loop ]" ])
      outPhis = pair (\_, rs => [ "  %o" ++ rs ++ "0 = phi <8 x float> [ %i" ++ rs ++ "0, %entry ], [ %n" ++ rs ++ "0, %k_loop ]"
                                , "  %o" ++ rs ++ "1 = phi <8 x float> [ %i" ++ rs ++ "1, %entry ], [ %n" ++ rs ++ "1, %k_loop ]" ])
      cStores = pair (\_, rs => [ "  store <8 x float> %o" ++ rs ++ "0, ptr %c" ++ rs ++ "0, align 4"
                                , "  store <8 x float> %o" ++ rs ++ "1, ptr %c" ++ rs ++ "1, align 4" ])
  in joinLines $
       [ "define dso_local void @" ++ fnName
           ++ "(ptr noalias readonly %A, ptr noalias readonly %B, ptr noalias %C, i64 %K, i64 %ldc) #0 {"
       , "entry:"
       , "  %ldc2 = shl nuw nsw i64 %ldc, 1", "  %ldc3 = add nuw nsw i64 %ldc2, %ldc"
       , "  %ldc4 = shl nuw nsw i64 %ldc, 2", "  %ldc5 = add nuw nsw i64 %ldc4, %ldc"
       ] ++ pair cPtrs ++ cLoads ++
       [ "  %has_k = icmp sgt i64 %K, 0", "  br i1 %has_k, label %k_loop, label %store_exit"
       , "k_loop:"
       , "  %k = phi i64 [ 0, %entry ], [ %k_next, %k_loop ]"
       , "  %ap = phi ptr [ %A, %entry ], [ %ap_next, %k_loop ]"
       , "  %bp = phi ptr [ %B, %entry ], [ %bp_next, %k_loop ]"
       ] ++ kPhis ++
       [ "  %bp1 = getelementptr inbounds float, ptr %bp, i64 8"
       , "  %bv0 = load <8 x float>, ptr %bp, align 4", "  %bv1 = load <8 x float>, ptr %bp1, align 4"
       ] ++ concatMap emitZen3RowFma zen3Rows ++
       [ "  %ap_next = getelementptr inbounds float, ptr %ap, i64 6"
       , "  %bp_next = getelementptr inbounds float, ptr %bp, i64 16"
       , "  %k_next = add nuw nsw i64 %k, 1", "  %cont = icmp slt i64 %k_next, %K"
       , "  br i1 %cont, label %k_loop, label %store_exit"
       , "store_exit:"
       ] ++ outPhis ++ cStores ++ [ "  ret void", "}" ]

||| Emit Zen 3 `vpshufb` + F16C `@llvm.x86.vcvtph2ps.256` OCP MXFP4 (32x E2M1 -> 32x FP32)
||| register unpack using the low-byte-zero FP16 high-byte LUT identity.
public export
emitZen3Mxfp4UnpackFn : String -> String
emitZen3Mxfp4UnpackFn fnName =
  let lut16 = "<i8 0, i8 56, i8 60, i8 62, i8 64, i8 66, i8 68, i8 70, i8 -128, i8 -72, i8 -68, i8 -66, i8 -64, i8 -62, i8 -60, i8 -58>"
      splat : String -> String
      splat v = "<" ++ joinSep ", " (replicate 16 ("i8 " ++ v)) ++ ">"
      zipLo = "<i32 0, i32 16, i32 1, i32 17, i32 2, i32 18, i32 3, i32 19, i32 4, i32 20, i32 5, i32 21, i32 6, i32 22, i32 7, i32 23>"
      zipHi = "<i32 8, i32 24, i32 9, i32 25, i32 10, i32 26, i32 11, i32 27, i32 12, i32 28, i32 13, i32 29, i32 14, i32 30, i32 15, i32 31>"
      chunk : (Nat, String, String) -> List String
      chunk (i, src, mask) =
        let is  = show i
            ptr = if i == 0 then "%dst" else "%d" ++ is
            gep = if i == 0 then [] else [ "  " ++ ptr ++ " = getelementptr inbounds float, ptr %dst, i64 " ++ show (i * 8) ]
        in [ "  %b" ++ is ++ " = shufflevector <16 x i8> zeroinitializer, <16 x i8> " ++ src ++ ", <16 x i32> " ++ mask
           , "  %h" ++ is ++ " = bitcast <16 x i8> %b" ++ is ++ " to <8 x i16>"
           , "  %f" ++ is ++ " = call <8 x float> @llvm.x86.vcvtph2ps.256(<8 x i16> %h" ++ is ++ ")"
           , "  %s" ++ is ++ " = fmul <8 x float> %f" ++ is ++ ", %sv"
           ] ++ gep ++ [ "  store <8 x float> %s" ++ is ++ ", ptr " ++ ptr ++ ", align 32" ]
  in joinLines $
       [ "define dso_local void @" ++ fnName ++ "(ptr noalias readonly %src, float %scale, ptr noalias %dst) #0 {"
       , "entry:"
       , "  %raw = load <16 x i8>, ptr %src, align 16"
       , "  %lo_nib = and <16 x i8> %raw, " ++ splat "15"
       , "  %hi_nib = lshr <16 x i8> %raw, " ++ splat "4"
       , "  %e_hi = call <16 x i8> @llvm.x86.ssse3.pshuf.b.128(<16 x i8> " ++ lut16 ++ ", <16 x i8> %lo_nib)"
       , "  %o_hi = call <16 x i8> @llvm.x86.ssse3.pshuf.b.128(<16 x i8> " ++ lut16 ++ ", <16 x i8> %hi_nib)"
       , "  %hi_0 = shufflevector <16 x i8> %e_hi, <16 x i8> %o_hi, <16 x i32> " ++ zipLo
       , "  %hi_1 = shufflevector <16 x i8> %e_hi, <16 x i8> %o_hi, <16 x i32> " ++ zipHi
       , "  %si = insertelement <8 x float> poison, float %scale, i32 0"
       , "  %sv = shufflevector <8 x float> %si, <8 x float> poison, <8 x i32> zeroinitializer"
       ] ++ concatMap chunk [(0, "%hi_0", zipLo), (1, "%hi_0", zipHi), (2, "%hi_1", zipLo), (3, "%hi_1", zipHi)] ++
       [ "  ret void", "}" ]

||| Emit a complete `opt -passes=verify`-clean LLVM 24 module for `zen3` (`-avx512f`)
||| containing both the spill-free `6x16` AVX2+FMA GEMM microkernel and MXFP4 unpack.
public export
emitZen3Module : String
emitZen3Module =
  joinLines
    [ "; SPDX-License-Identifier: 0BSD"
    , "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\""
    , "target triple = \"x86_64-unknown-linux-gnu\""
    , "declare <8 x float> @llvm.fma.v8f32(<8 x float>, <8 x float>, <8 x float>)"
    , "declare <16 x i8> @llvm.x86.ssse3.pshuf.b.128(<16 x i8>, <16 x i8>)"
    , "declare <8 x float> @llvm.x86.vcvtph2ps.256(<8 x i16>)"
    , emitZen3Gemm6x16Fn "gemm_zen3_6x16_f32"
    , emitZen3Mxfp4UnpackFn "unpack_zen3_mxfp4_f32"
    , "attributes #0 = { nounwind \"target-cpu\"=\"znver3\" \"target-features\"=\"" ++ zen3Features ++ "\" }"
    ] ++ "\n"
