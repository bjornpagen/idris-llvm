-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| NVIDIA PTX ISA 8.0 (`sm_86`, RTX 3090) register bank (zero `.local` spills),
||| scalar type descriptors, shared/global memory load/store, parameter setup,
||| and 32-lane warp butterfly (`shfl.sync.bfly.b32`) reduction helpers.
module UOp.Emit.PTX.Types

import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Data.SortedSet as SS
import Data.String
import UOp.Arena
import UOp.Bits
import UOp.Emit.GpuCommon
import UOp.ExtSym
import UOp.Op
import UOp.Types

%default total

-- 1. PTX Register Classes, Type Descriptors, and Reduction Identities

public export
data PtxRegClass = RC_Pred | RC_S32 | RC_S64 | RC_F32 | RC_F64 | RC_B32 | RC_B16

public export
Eq PtxRegClass where
  RC_Pred == RC_Pred = True
  RC_S32  == RC_S32  = True
  RC_S64  == RC_S64  = True
  RC_F32  == RC_F32  = True
  RC_F64  == RC_F64  = True
  RC_B32  == RC_B32  = True
  RC_B16  == RC_B16  = True
  _       == _       = False

public export
record PtxTyInfo where
  constructor MkPtxTyInfo
  memTy     : String
  arithTy   : String
  rc        : PtxRegClass
  elemBytes : Nat
  isFloat   : Bool
  isSigned  : Bool
  is64      : Bool

public export
ptxTyInfo : Ty -> PtxTyInfo
ptxTyInfo TBool               = MkPtxTyInfo ".u8"  ".pred" RC_Pred 1 False False False
ptxTyInfo TF8E4M3             = MkPtxTyInfo ".u8"  ".u32"  RC_S32  1 False False False
ptxTyInfo TF8E5M2             = MkPtxTyInfo ".u8"  ".u32"  RC_S32  1 False False False
ptxTyInfo (TPacked4 _)        = MkPtxTyInfo ".u8"  ".u32"  RC_S32  1 False False False
ptxTyInfo (TVec n el)         =
  let ei = ptxTyInfo el
  in MkPtxTyInfo ei.memTy ei.arithTy ei.rc (n * ei.elemBytes) ei.isFloat ei.isSigned (n * ei.elemBytes >= 8)
ptxTyInfo TF16                = MkPtxTyInfo ".b16" ".f32"  RC_F32  2 True  True  False
ptxTyInfo TBF16               = MkPtxTyInfo ".b16" ".f32"  RC_F32  2 True  True  False
ptxTyInfo TF32                = MkPtxTyInfo ".f32" ".f32"  RC_F32  4 True  True  False
ptxTyInfo TF64                = MkPtxTyInfo ".f64" ".f64"  RC_F64  8 True  True  True
ptxTyInfo (TInt W8  Unsigned) = MkPtxTyInfo ".u8"  ".u32"  RC_S32  1 False False False
ptxTyInfo (TInt W8  Signed)   = MkPtxTyInfo ".s8"  ".s32"  RC_S32  1 False True  False
ptxTyInfo (TInt W16 Unsigned) = MkPtxTyInfo ".u16" ".u32"  RC_S32  2 False False False
ptxTyInfo (TInt W16 Signed)   = MkPtxTyInfo ".s16" ".s32"  RC_S32  2 False True  False
ptxTyInfo (TInt W32 Unsigned) = MkPtxTyInfo ".u32" ".u32"  RC_S32  4 False False False
ptxTyInfo (TInt W32 Signed)   = MkPtxTyInfo ".s32" ".s32"  RC_S32  4 False True  False
ptxTyInfo (TInt W64 Unsigned) = MkPtxTyInfo ".u64" ".u64"  RC_S64  8 False False True
ptxTyInfo (TInt W64 Signed)   = MkPtxTyInfo ".s64" ".s64"  RC_S64  8 False True  True
ptxTyInfo (TArray _ _)        = MkPtxTyInfo ".u64" ".u64"  RC_S64  8 False False True
ptxTyInfo (TLArray _ _)       = MkPtxTyInfo ".u64" ".u64"  RC_S64  8 False False True
ptxTyInfo _                   = MkPtxTyInfo ".u32" ".u32"  RC_S32  4 False False False

public export
ptxElemInfo : Ty -> PtxTyInfo
ptxElemInfo t = ptxTyInfo (arrayElemTy t)

public export
ptxIdentityLit : AcOp -> Ty -> String
ptxIdentityLit ac t =
  let i = ptxTyInfo t
  in if i.isFloat then
       let bits : Bits64 = case ac of
                             AcMul => 0x3FF0000000000000 -- 1.0
                             AcMin => f64PosInfBits
                             AcMax => f64NegInfBits
                             _     => f64PosZeroBits
       in if i.is64 then hexF64Bits bits else hexF32FromF64Bits bits
     else case ac of
       AcMul => "1"
       AcAnd => "-1"
       AcMin => if i.is64 then (if i.isSigned then "9223372036854775807" else "18446744073709551615")
                else (if i.isSigned then "2147483647" else "4294967295")
       AcMax => if i.isSigned then (if i.is64 then "-9223372036854775808" else "-2147483648") else "0"
       _     => "0"

-- 2. Pure Virtual Register Bank (Zero `.local` Declarations)

public export
record PtxRegBank where
  constructor MkPtxRegBank
  nPred : Nat
  nS32  : Nat
  nS64  : Nat
  nF32  : Nat
  nF64  : Nat
  nB32  : Nat
  nB16  : Nat

public export
emptyRegBank : PtxRegBank
emptyRegBank = MkPtxRegBank 0 0 0 0 0 0 0

public export
allocReg : PtxRegClass -> PtxRegBank -> (String, PtxRegBank)
allocReg RC_Pred b = ("%p"  ++ show b.nPred, { nPred := S b.nPred } b)
allocReg RC_S32  b = ("%r"  ++ show b.nS32,  { nS32  := S b.nS32  } b)
allocReg RC_S64  b = ("%rd" ++ show b.nS64,  { nS64  := S b.nS64  } b)
allocReg RC_F32  b = ("%f"  ++ show b.nF32,  { nF32  := S b.nF32  } b)
allocReg RC_F64  b = ("%fd" ++ show b.nF64,  { nF64  := S b.nF64  } b)
allocReg RC_B32  b = ("%b"  ++ show b.nB32,  { nB32  := S b.nB32  } b)
allocReg RC_B16  b = ("%h"  ++ show b.nB16,  { nB16  := S b.nB16  } b)

public export
regBankDecls : PtxRegBank -> String
regBankDecls b =
  fastConcat $ mapMaybe fmt
    [ (b.nPred, "  .reg .pred %p<")
    , (b.nS32,  "  .reg .s32  %r<")
    , (b.nS64,  "  .reg .s64  %rd<")
    , (b.nF32,  "  .reg .f32  %f<")
    , (b.nF64,  "  .reg .f64  %fd<")
    , (b.nB32,  "  .reg .b32  %b<")
    , (b.nB16,  "  .reg .b16  %h<")
    ]
  where
    fmt : (Nat, String) -> Maybe String
    fmt (Z, _)   = Nothing
    fmt (n, pfx) = Just (pfx ++ show n ++ ">;\n")

-- 3. Pure PTX Kernel Emitter State & Instruction Combinators

public export
record PtxState where
  constructor MkPtxState
  regs           : PtxRegBank
  lblIdx         : Nat
  sharedDeclsRev : List String
  bodyRev        : List String
  outBufReg      : String
  varMap         : SM.SortedMap UOpId String
  emitted        : SS.SortedSet UOpId
  views          : SM.SortedMap UOpId ArrayViewInfo
  sharedBufs     : SS.SortedSet UOpId
  pendingJoins   : List RegionId
  globalAxisIdx  : Nat
  localAxisIdx   : Nat

public export
initPtxState : PtxState
initPtxState = MkPtxState emptyRegBank 0 [] [] "" SM.empty SS.empty SM.empty SS.empty [] 0 0

public export
insn : String -> PtxState -> PtxState
insn t st = { bodyRev := ("  " ++ t ++ "\n") :: st.bodyRev } st

public export
label : String -> PtxState -> PtxState
label nm st = { bodyRev := (nm ++ ":\n") :: st.bodyRev } st

public export
addSharedDecl : String -> PtxState -> PtxState
addSharedDecl d st = { sharedDeclsRev := (d ++ "\n") :: st.sharedDeclsRev } st

public export
freshLbl : String -> PtxState -> (String, PtxState)
freshLbl pfx st = ("L_" ++ pfx ++ "_" ++ show st.lblIdx, { lblIdx := S st.lblIdx } st)

public export
allocS : PtxRegClass -> PtxState -> (String, PtxState)
allocS c st = let (r, b1) = allocReg c st.regs in (r, { regs := b1 } st)

public export
rP : PtxState -> (String, PtxState)
rP = allocS RC_Pred

public export
r32 : PtxState -> (String, PtxState)
r32 = allocS RC_S32

public export
r64 : PtxState -> (String, PtxState)
r64 = allocS RC_S64

public export
rF32 : PtxState -> (String, PtxState)
rF32 = allocS RC_F32

public export
rB32 : PtxState -> (String, PtxState)
rB32 = allocS RC_B32

public export
bindP : UOpId -> String -> PtxState -> PtxState
bindP u r st = { varMap := SM.insert u r st.varMap, emitted := SS.insert u st.emitted } st

public export
unmarkEmittedP : List UOpId -> PtxState -> PtxState
unmarkEmittedP us st = { emitted := foldl (\s, u => SS.delete u s) st.emitted us } st

public export
regOf : PtxState -> UOpId -> String
regOf st u = fromMaybe "%r0" (SM.lookup u st.varMap)

public export
isEmittedP : PtxState -> UOpId -> Bool
isEmittedP st u = SS.contains u st.emitted

public export
op2 : String -> String -> String -> PtxState -> PtxState
op2 opc a b = insn (opc ++ " " ++ a ++ ", " ++ b ++ ";")

public export
op3 : String -> String -> String -> String -> PtxState -> PtxState
op3 opc a b c = insn (opc ++ " " ++ a ++ ", " ++ b ++ ", " ++ c ++ ";")

public export
mov : String -> String -> String -> PtxState -> PtxState
mov ty dst src = op2 ("mov" ++ ty) dst src

public export
cvt64 : String -> PtxState -> (String, PtxState)
cvt64 s32 st =
  let (r, st1) = r64 st
  in (r, op2 "cvt.s64.s32" r s32 st1)

public export
brUnless : String -> String -> String -> String -> PtxState -> PtxState
brUnless cmp a b lbl st =
  let (p, st1) = rP st
  in insn ("@!" ++ p ++ " bra " ++ lbl ++ ";") (op3 ("setp." ++ cmp) p a b st1)

public export
emitOffAddr32 : String -> String -> Nat -> PtxState -> (String, PtxState)
emitOffAddr32 base idx32 sh st0 =
  let (off, st1)  = cvt64 idx32 st0
      (addr, st2) = r64 st1
      st3         = op3 "add.u64" addr base off (op3 "shl.b64" off off (show sh) st2)
  in (addr, st3)

-- 4. Memory Load/Store, Params, Hoisted Shared, Combine, and Warp Butterfly

public export
emitLoadVal : Ty -> String -> String -> PtxState -> (String, PtxState)
emitLoadVal ty addr space st0 =
  let elem = ptxTyInfo ty
      (dst, st1) = allocS elem.rc st0
      mem = "[" ++ addr ++ "]"
  in case ty of
       TBool =>
         let (t, st2) = r32 st1
         in (dst, op3 "setp.ne.u32" dst t "0" (op2 ("ld" ++ space ++ ".u8") t mem st2))
       TF16 =>
         let (t, st2) = allocS RC_B16 st1
         in (dst, op2 "cvt.f32.f16" dst t (op2 ("ld" ++ space ++ ".b16") t mem st2))
       TBF16 =>
         let (t, st2) = allocS RC_B16 st1
         in (dst, op2 "cvt.f32.bf16" dst t (op2 ("ld" ++ space ++ ".b16") t mem st2))
       _ => (dst, op2 ("ld" ++ space ++ elem.memTy) dst mem st1)

public export
emitStoreVal : Ty -> String -> String -> Bool -> PtxState -> PtxState
emitStoreVal ty addr val shared st0 =
  let sp  = if shared then ".shared" else ".global"
      mem = "[" ++ addr ++ "]"
  in case ty of
       TBool =>
         let (t, st1) = r32 st0
         in op2 ("st" ++ sp ++ ".u8") mem t (insn ("selp.u32 " ++ t ++ ", 1, 0, " ++ val ++ ";") st1)
       TF16 =>
         let (t, st1) = allocS RC_B16 st0
         in op2 ("st" ++ sp ++ ".b16") mem t (op2 "cvt.rn.f16.f32" t val st1)
       TBF16 =>
         let (t, st1) = allocS RC_B16 st0
         in op2 ("st" ++ sp ++ ".b16") mem t (op2 "cvt.rn.bf16.f32" t val st1)
       _ => op2 ("st" ++ sp ++ (ptxTyInfo ty).memTy) mem val st0

public export
loadRootParamsP : GpuKernelSpec -> IndexedGraph -> PtxState -> PtxState
loadRootParamsP spec ig st0 =
  let st1 = case findRgnM ig spec.body.root of
              Nothing => st0
              Just rr => foldl step st0 rr.params
  in if ig.hasImplicitOut then
       let (ob, st2) = r64 st1
       in { outBufReg := ob } (op2 "ld.param.u64" ob "[out_result]" st2)
     else st1
  where
    step : PtxState -> UOpId -> PtxState
    step st pid =
      case findNodeM ig pid of
        Just pn => case pn.instr of
          InstParam sl _ =>
            case listNth sl spec.params of
              Just p => let (r, st1) = emitLoadVal p.ty p.name ".param" st in bindP pid r st1
              Nothing => st
          _ => st
        Nothing => st

public export
declareHoistedLocalAllocsP : FnGraph -> IndexedGraph -> PtxState -> PtxState
declareHoistedLocalAllocsP fg ig st0 = foldl step st0 fg.nodes
  where
    step : PtxState -> UOpNode -> PtxState
    step st nd =
      if nd.op == OpAlloc && (nd.arg == ArgAlloc AllocLocal || nd.arg == ArgAlloc AllocShared) then
        let cnt : Nat = case nd.src of
              (e :: _) => case constInt64M ig e of
                            Just v => if v > 0 then cast v else 256
                            Nothing => 256
              [] => 256
            sym = "smem_n" ++ show nd.nodeId
            (ptr, st1) = r64 st
            bytes = cnt * (ptxElemInfo nd.ty).elemBytes
            st2 = addSharedDecl ("  .shared .align 16 .b8 " ++ sym ++ "[" ++ show bytes ++ "];") st1
            st3 = mov ".u64" ptr sym st2
        in bindP nd.nodeId ptr ({ sharedBufs := SS.insert nd.nodeId st3.sharedBufs } st3)
      else st

public export
emitCombineP : AcOp -> Ty -> String -> String -> String -> PtxState -> PtxState
emitCombineP ac t dst a b =
  let i = ptxTyInfo t
      (fltOp, intOp, isBw) = case ac of
        AcAdd => ("add.rn", "add",    False)
        AcMul => ("mul.rn", "mul.lo", False)
        AcMin => ("min",    "min",    False)
        AcMax => ("max",    "max",    False)
        AcAnd => ("and",    "and",    True)
        AcOr  => ("or",     "or",     True)
        AcXor => ("xor",    "xor",    True)
      sfx = if isBw then (if i.is64 then ".b64" else ".b32") else i.arithTy
  in op3 ((if i.isFloat then fltOp else intOp) ++ sfx) dst a b

public export
emitWarpButterflyP : AcOp -> Ty -> String -> PtxState -> PtxState
emitWarpButterflyP ac t acc st0 = foldl step st0 [16, 8, 4, 2, 1]
  where
    shfl : String -> String -> String -> PtxState -> PtxState
    shfl d s os = insn ("shfl.sync.bfly.b32 " ++ d ++ ", " ++ s ++ ", " ++ os ++ ", 0x1f, 0xffffffff;")

    step : PtxState -> Nat -> PtxState
    step st off =
      let i  = ptxTyInfo t
          os = show off
          (peer, st1) = allocS i.rc st
      in if i.is64 then
           let (l0, s2) = rB32 st1; (h0, s3) = rB32 s2; (l1, s4) = rB32 s3; (h1, s5) = rB32 s4
               s6 = op2 "mov.b64" ("{" ++ l0 ++ ", " ++ h0 ++ "}") acc s5
               s7 = shfl h1 h0 os (shfl l1 l0 os s6)
               s8 = op2 "mov.b64" peer ("{" ++ l1 ++ ", " ++ h1 ++ "}") s7
           in emitCombineP ac t acc acc peer s8
         else
           let (bs, s2) = rB32 st1; (bp, s3) = rB32 s2
               s4 = mov ".b32" peer bp (shfl bp bs os (mov ".b32" bs acc s3))
           in emitCombineP ac t acc acc peer s4

public export
emitElemAddrP : UOpId -> String -> Nat -> PtxState -> (String, Bool, PtxState)
emitElemAddrP bufId idxReg eb st0 =
  let base   = maybe bufId (.base) (SM.lookup bufId st0.views)
      isSh   = SS.contains base st0.sharedBufs
      (addr, st1) = r64 st0
  in if eb == 1 then
       (addr, isSh, op3 "add.u64" addr (regOf st1 base) idxReg st1)
     else
       let (off, st2) = r64 st1
           sh : Nat = if eb == 2 then 1 else if eb == 4 then 2 else if eb == 8 then 3 else 0
           st3 = if sh > 0
                   then op3 "shl.b64" off idxReg (show sh) st2
                   else op3 "mul.lo.s64" off idxReg (show eb) st2
       in (addr, isSh, op3 "add.u64" addr (regOf st3 base) off st3)

public export
wrapPtxKernel : GpuKernelSpec -> IndexedGraph -> PtxState -> String
wrapPtxKernel spec ig st =
  let ps0 = map (\p => "  .param " ++ (ptxTyInfo p.ty).memTy ++ " " ++ p.name) spec.params
      ps  = if ig.hasImplicitOut then ps0 ++ ["  .param .u64 out_result"] else ps0
      pStr = fmtParams ps
      -- Tensor fragments and full-mask warp reductions need the scheduled
      -- block dimensions, including at the final partial output tile.
      launch = if spec.usesTensorMma || spec.usesWarpReduce then ".reqntid " else ".maxntid "
  in ".visible .entry " ++ spec.name ++ "(\n" ++ pStr ++ ")\n"
     ++ launch ++ show spec.blockX ++ ", " ++ show spec.blockY ++ ", " ++ show spec.blockZ ++ "\n"
     ++ "{\n"
     ++ regBankDecls st.regs
     ++ fastConcat (reverse st.sharedDeclsRev)
     ++ fastConcat (reverse st.bodyRev)
     ++ "}\n"
  where
    fmtParams : List String -> String
    fmtParams []        = ""
    fmtParams [p]       = p ++ "\n"
    fmtParams (p :: ps) = p ++ ",\n" ++ fmtParams ps
