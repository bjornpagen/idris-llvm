-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| NVIDIA PTX ISA 8.0 (`sm_86`) pure scalar ALU (`fma.rn`, `ex2.approx.ftz.f32`,
||| `lg2.approx.f32`, Euclidean div/mod), cast, select, and array-index lowering.
module UOp.Emit.PTX.Alu

import Data.List
import Data.Maybe
import Data.SortedMap as SM
import UOp.Arena
import UOp.Bits
import UOp.Emit.GpuCommon
import UOp.Emit.PTX.Types
import UOp.Op
import UOp.Typed
import UOp.Types

%default total

data PtxAluKind
  = KUnAt | KUnAt2 | KUnBit | KUnPrd
  | KBinAt | KBinBit | KBinS | KBinU
  | KCmpS0 | KCmpS | KCmpU

isUnaryKind : PtxAluKind -> Bool
isUnaryKind KUnAt  = True
isUnaryKind KUnAt2 = True
isUnaryKind KUnBit = True
isUnaryKind KUnPrd = True
isUnaryKind _      = False

ptxAluTable : AluOp -> Maybe (PtxAluKind, String)
ptxAluTable AluNeg    = Just (KUnAt,   "neg")
ptxAluTable AluFNeg   = Just (KUnAt,   "neg")
ptxAluTable AluSqrt   = Just (KUnAt,   "sqrt.rn")
ptxAluTable AluRecip  = Just (KUnAt,   "rcp.rn")
ptxAluTable AluASin   = Just (KUnAt,   "mov")
ptxAluTable AluACos   = Just (KUnAt,   "mov")
ptxAluTable AluATan   = Just (KUnAt,   "mov")
ptxAluTable AluFloor  = Just (KUnAt2,  "cvt.rmi")
ptxAluTable AluCeil   = Just (KUnAt2,  "cvt.rpi")
ptxAluTable AluBitNot = Just (KUnBit,  "not")
ptxAluTable AluPopcnt = Just (KUnBit,  "popc")
ptxAluTable AluClz    = Just (KUnBit,  "clz")
ptxAluTable AluNot    = Just (KUnPrd,  "not.pred")
ptxAluTable AluAdd    = Just (KBinAt,  "add")
ptxAluTable AluSub    = Just (KBinAt,  "sub")
ptxAluTable AluMul    = Just (KBinAt,  "mul.lo")
ptxAluTable AluUDiv   = Just (KBinAt,  "div")
ptxAluTable AluURem   = Just (KBinAt,  "rem")
ptxAluTable AluFAdd   = Just (KBinAt,  "add.rn")
ptxAluTable AluFSub   = Just (KBinAt,  "sub.rn")
ptxAluTable AluFMul   = Just (KBinAt,  "mul.rn")
ptxAluTable AluFDiv   = Just (KBinAt,  "div.rn")
ptxAluTable AluMin    = Just (KBinAt,  "min")
ptxAluTable AluMax    = Just (KBinAt,  "max")
ptxAluTable AluAnd    = Just (KBinBit, "and")
ptxAluTable AluOr     = Just (KBinBit, "or")
ptxAluTable AluXor    = Just (KBinBit, "xor")
ptxAluTable AluShlS   = Just (KBinBit, "shl")
ptxAluTable AluShlU   = Just (KBinBit, "shl")
ptxAluTable AluShrS   = Just (KBinS,   "shr")
ptxAluTable AluShrU   = Just (KBinU,   "shr")
ptxAluTable AluEq     = Just (KCmpS0,  "setp.eq")
ptxAluTable AluFEq    = Just (KCmpS0,  "setp.eq")
ptxAluTable AluNe     = Just (KCmpS0,  "setp.ne")
ptxAluTable AluFNe    = Just (KCmpS0,  "setp.ne")
ptxAluTable AluFLt    = Just (KCmpS0,  "setp.lt")
ptxAluTable AluFLe    = Just (KCmpS0,  "setp.le")
ptxAluTable AluSLt    = Just (KCmpS,   "setp.lt")
ptxAluTable AluSLe    = Just (KCmpS,   "setp.le")
ptxAluTable AluULt    = Just (KCmpU,   "setp.lo")
ptxAluTable AluULe    = Just (KCmpU,   "setp.ls")
ptxAluTable _         = Nothing

srAt : PtxState -> List UOpId -> Nat -> String
srAt st srcs i = maybe "%r0" (regOf st) (listNth i srcs)

-- IEEE-754 binary64 constants for log2(e) and ln(2)
log2eBits : Bits64
log2eBits = 0x3FF71547652B82FE -- 1.4426950408889634

ln2Bits : Bits64
ln2Bits = 0x3FE62E42FEFA39EF   -- 0.6931471805599453

public export
emitExpF32 : String -> PtxState -> (String, PtxState)
emitExpF32 x st0 =
  let (sc, s1) = rF32 st0
      (r,  s2) = rF32 s1
      s3 = op3 "mul.rn.f32" sc x (hexF32FromF64Bits log2eBits) s2
      s4 = op2 "ex2.approx.ftz.f32" r sc s3
  in (r, s4)

public export
emitAluP : IndexedGraph -> UOpNode -> PtxState -> Either String PtxState
emitAluP ig nd st0 =
  case nd.arg of
    ArgAlu aop =>
      let ri  = ptxTyInfo nd.ty
          (dst, st1) = allocS ri.rc st0
          aty = ri.arithTy
          bty = if ri.is64 then ".b64" else ".b32"
          s0i = maybe ri (\u => maybe ri (\sn => ptxTyInfo sn.ty) (findNodeM ig u)) (listNth 0 nd.src)
          a0  = srAt st1 nd.src 0
          a1  = srAt st1 nd.src 1
          a2  = srAt st1 nd.src 2
      in case ptxAluTable aop of
           Just (kind, mn) =>
             let sfx = case kind of
                         KUnAt   => aty
                         KBinAt  => aty
                         KUnAt2  => aty ++ aty
                         KUnBit  => bty
                         KBinBit => bty
                         KUnPrd  => ""
                         KBinS   => if ri.is64 then ".s64" else ".s32"
                         KBinU   => if ri.is64 then ".u64" else ".u32"
                         KCmpS0  => s0i.arithTy
                         KCmpS   => if s0i.is64 then ".s64" else ".s32"
                         KCmpU   => if s0i.is64 then ".u64" else ".u32"
                 st2 = if isUnaryKind kind
                         then op2 (mn ++ sfx) dst a0 st1
                         else op3 (mn ++ sfx) dst a0 a1 st1
             in Right (bindP nd.nodeId dst st2)
           Nothing =>
             case aop of
               AluFma =>
                 Right (bindP nd.nodeId dst
                          (insn ("fma.rn" ++ aty ++ " " ++ dst ++ ", " ++ a0 ++ ", " ++ a1 ++ ", " ++ a2 ++ ";") st1))
               AluLop3 imm =>
                 Right (bindP nd.nodeId dst
                          (insn ("lop3.b32 " ++ dst ++ ", " ++ a0 ++ ", " ++ a1 ++ ", " ++ a2 ++ ", " ++ show (cast {to = Nat} imm) ++ ";") st1))
               AluPrmt =>
                 Right (bindP nd.nodeId dst
                          (insn ("prmt.b32 " ++ dst ++ ", " ++ a0 ++ ", " ++ a1 ++ ", " ++ a2 ++ ";") st1))
               AluCtz =>
                 let (rev, s2) = allocS ri.rc st1
                     s3 = op2 ("clz" ++ bty) dst rev (op2 ("brev" ++ bty) rev a0 s2)
                 in Right (bindP nd.nodeId dst s3)
               AluBswap =>
                 Right (bindP nd.nodeId dst (insn ("prmt.b32 " ++ dst ++ ", " ++ a0 ++ ", 0, 0x0123;") st1))
               AluRotl =>
                 Right (bindP nd.nodeId dst (insn ("shf.l.wrap.b32 " ++ dst ++ ", " ++ a0 ++ ", " ++ a0 ++ ", " ++ a1 ++ ";") st1))
               AluMulHi =>
                 Right (bindP nd.nodeId dst (op3 ("mul.hi" ++ aty) dst a0 a1 st1))
               AluExp2 =>
                 Right (emitSfu ri dst a0 a1 st1 (\f0, fOut, s => op2 "ex2.approx.ftz.f32" fOut f0 s))
               AluLog2 =>
                 Right (emitSfu ri dst a0 a1 st1 (\f0, fOut, s => op2 "lg2.approx.f32" fOut f0 s))
               AluRsqrt =>
                 Right (emitSfu ri dst a0 a1 st1 (\f0, fOut, s => op2 "rsqrt.approx.f32" fOut f0 s))
               AluSin => Right (emitSfu ri dst a0 a1 st1 (\f0, fOut, s => op2 "sin.approx.f32" fOut f0 s))
               AluCos => Right (emitSfu ri dst a0 a1 st1 (\f0, fOut, s => op2 "cos.approx.f32" fOut f0 s))
               AluTan => Right (emitSfu ri dst a0 a1 st1 (\f0, fOut, s =>
                                  let (sn, s1) = rF32 s; (cs, s2) = rF32 s1
                                  in op3 "div.rn.f32" fOut sn cs (op2 "cos.approx.f32" cs f0 (op2 "sin.approx.f32" sn f0 s2))))
               AluExp => Right (emitSfu ri dst a0 a1 st1 (\f0, fOut, s =>
                                  let (sc, s1) = rF32 s
                                  in op2 "ex2.approx.ftz.f32" fOut sc (op3 "mul.rn.f32" sc f0 (hexF32FromF64Bits log2eBits) s1)))
               AluLog => Right (emitSfu ri dst a0 a1 st1 (\f0, fOut, s =>
                                  let (lg, s1) = rF32 s
                                  in op3 "mul.rn.f32" fOut lg (hexF32FromF64Bits ln2Bits) (op2 "lg2.approx.f32" lg f0 s1)))
               AluFPow =>
                 let (f0, s2)   = if ri.is64 then rF32 st1 else (a0, st1)
                     (f1, s3)   = if ri.is64 then rF32 s2  else (a1, s2)
                     (fOut, s4) = if ri.is64 then rF32 s3  else (dst, s3)
                     s5 = if ri.is64 then op2 "cvt.rn.f32.f64" f1 a1 (op2 "cvt.rn.f32.f64" f0 a0 s4) else s4
                     (lg, s6) = rF32 s5; (pr, s7) = rF32 s6
                     s8 = op2 "ex2.approx.ftz.f32" fOut pr (op3 "mul.rn.f32" pr f1 lg (op2 "lg2.approx.f32" lg f0 s7))
                     s9 = if ri.is64 then op2 "cvt.f64.f32" dst fOut s8 else s8
                 in Right (bindP nd.nodeId dst s9)
               AluEuclidDiv =>
                 let (r, s2) = allocS ri.rc st1; (nr, s3) = rP s2; (adj, s4) = allocS ri.rc s3
                     (q, s5) = allocS ri.rc s4;  (pb, s6) = rP s5; (step, s7) = allocS ri.rc s6
                     s8 = op3 ("setp.lt" ++ aty) nr r "0" (op3 ("rem" ++ aty) r a0 a1 s7)
                     s9 = op3 ("setp.gt" ++ aty) pb a1 "0" (op3 ("div" ++ aty) q a0 a1 s8)
                     s10 = op3 ("add" ++ aty) adj q step (insn ("selp" ++ aty ++ " " ++ step ++ ", -1, 1, " ++ pb ++ ";") s9)
                     s11 = insn ("selp" ++ aty ++ " " ++ dst ++ ", " ++ adj ++ ", " ++ q ++ ", " ++ nr ++ ";") s10
                 in Right (bindP nd.nodeId dst s11)
               AluEuclidMod =>
                 let (r, s2) = allocS ri.rc st1; (nr, s3) = rP s2; (adj, s4) = allocS ri.rc s3; (ab, s5) = allocS ri.rc s4
                     s6 = op3 ("setp.lt" ++ aty) nr r "0" (op3 ("rem" ++ aty) r a0 a1 s5)
                     s7 = op3 ("add" ++ aty) adj r ab (op2 ("abs" ++ aty) ab a1 s6)
                     s8 = insn ("selp" ++ aty ++ " " ++ dst ++ ", " ++ adj ++ ", " ++ r ++ ", " ++ nr ++ ";") s7
                 in Right (bindP nd.nodeId dst s8)
               _ => Left ("unsupported ALU op in PTX kernel: " ++ aluOpName aop)
    _ => Left "malformed Alu payload in PTX"
  where
    emitSfu : PtxTyInfo -> String -> String -> String -> PtxState ->
              (String -> String -> PtxState -> PtxState) -> PtxState
    emitSfu ri dst a0 _ s1 body =
      let (f0, s2)   = if ri.is64 then rF32 s1 else (a0, s1)
          (fOut, s3) = if ri.is64 then rF32 s2 else (dst, s2)
          s4 = if ri.is64 then op2 "cvt.rn.f32.f64" f0 a0 s3 else s3
          s5 = body f0 fOut s4
          s6 = if ri.is64 then op2 "cvt.f64.f32" dst fOut s5 else s5
      in bindP nd.nodeId dst s6

public export
recordArrayViewP : UOpNode -> PtxState -> Either String PtxState
recordArrayViewP nd st =
  case nd.arg of
    ArgArrayView rk =>
      if length nd.src < 2 + rk * 2 then Left "array_view operand mismatch"
      else case nd.src of
        (base :: off :: rest) =>
          let strides = take rk (drop rk rest)
              st1 = { views := SM.insert nd.nodeId (MkArrayViewInfo base off strides) st.views } st
          in Right (bindP nd.nodeId (regOf st base) st1)
        _ => Left "array_view missing base/offset"
    _ => Left "malformed array_view payload"

public export
emitPureNodeP : IndexedGraph -> UOpNode -> PtxState -> Either String PtxState
emitPureNodeP ig nd st0 =
  if isEmittedP st0 nd.nodeId then Right st0
  else case nd.op of
    OpConst =>
      let i = ptxTyInfo nd.ty
          (dst, st1) = allocS i.rc st0
          st2 = case nd.arg of
                  ArgConst (CBool b) => insn ("setp.ne.u32 " ++ dst ++ ", " ++ (if b then "1" else "0") ++ ", 0;") st1
                  ArgConst (CF64 bits) =>
                    mov i.arithTy dst (if i.is64 then hexF64Bits bits else hexF32FromF64Bits bits) st1
                  ArgConst (CBits w _ raw) =>
                    let v = interpBits w (if i.isSigned then Signed else Unsigned) raw
                    in mov i.arithTy dst (show v) st1
                  _ => mov ".u32" dst "0" st1
      in Right (bindP nd.nodeId dst st2)
    OpAlu => emitAluP ig nd st0
    OpCast =>
      case (nd.src, nd.arg) of
        (s0 :: _, ArgCast cop) =>
          let si = maybe (ptxTyInfo (TInt W64 Signed)) (\sn => ptxTyInfo sn.ty) (findNodeM ig s0)
              di = ptxTyInfo nd.ty
              (dst, st1) = allocS di.rc st0
              s  = regOf st1 s0
              dt = di.arithTy
              st = si.arithTy
              st2 = case cop of
                      CastBitcast => mov (if di.is64 then ".b64" else ".b32") dst s st1
                      CastZExt    => op2 "cvt.u64.u32" dst s st1
                      CastSExt    => op2 "cvt.s64.s32" dst s st1
                      CastSIToFP  => op2 ("cvt.rn" ++ dt ++ st) dst s st1
                      CastUIToFP  => op2 ("cvt.rn" ++ dt ++ st) dst s st1
                      CastFPToSI  => op2 ("cvt.rzi" ++ dt ++ st) dst s st1
                      CastFPToUI  => op2 ("cvt.rzi" ++ dt ++ st) dst s st1
                      _ => if si.arithTy == di.arithTy
                             then mov dt dst s st1
                             else let rnd = if cop == CastNumNarrow && di.isFloat then ".rn" else ""
                                  in op2 ("cvt" ++ rnd ++ dt ++ st) dst s st1
          in Right (bindP nd.nodeId dst st2)
        _ => Left "cast missing operand in PTX"
    OpWhere =>
      case nd.src of
        [c, t, f] =>
          let i = ptxTyInfo nd.ty
              (dst, st1) = allocS i.rc st0
              st2 = if i.rc == RC_Pred then
                      let (t1, s2) = rP st1; (t2, s3) = rP s2; (nc, s4) = rP s3
                          s5 = op3 "and.pred" t1 (regOf s4 c) (regOf s4 t) s4
                          s6 = op2 "not.pred" nc (regOf s5 c) s5
                          s7 = op3 "and.pred" t2 nc (regOf s6 f) s6
                      in op3 "or.pred" dst t1 t2 s7
                    else
                      let stTy = if i.isFloat then i.arithTy else if i.is64 then ".b64" else ".b32"
                      in insn ("selp" ++ stTy ++ " " ++ dst ++ ", " ++ regOf st1 t ++ ", " ++ regOf st1 f ++ ", " ++ regOf st1 c ++ ";") st1
          in Right (bindP nd.nodeId dst st2)
        _ => Left "where expects 3 operands in PTX"
    OpArrayView => recordArrayViewP nd st0
    OpArrayIndex =>
      case nd.src of
        (arrId :: ix0 :: restIx) =>
          let (idxR, st1) = case SM.lookup arrId st0.views of
                Nothing => (regOf st0 ix0, st0)
                Just vi =>
                  let (accR, s1) = r64 st0
                      s2 = mov ".s64" accR (regOf s1 vi.offset) s1
                      s3 = foldl (\s, (ix, str) =>
                                   let (pr, sa) = r64 s
                                   in op3 "add.s64" accR accR pr (op3 "mul.lo.s64" pr (regOf sa ix) (regOf sa str) sa))
                                 s2 (zip (ix0 :: restIx) vi.strides)
                  in (accR, s3)
              (addr, isSh, st2) = emitElemAddrP arrId idxR (ptxTyInfo nd.ty).elemBytes st1
              (val, st3) = emitLoadVal nd.ty addr (if isSh then ".shared" else ".global") st2
          in Right (bindP nd.nodeId val st3)
        _ => Left "array_index missing operands in PTX"
    _ => Left ("unsupported pure op in PTX kernel: " ++ opName nd.op)

public export
flushPureP : FnGraph -> IndexedGraph -> RegionId -> PtxState -> Either String PtxState
flushPureP fg ig rid = flushReadyPure fg.nodes rid ig (emitPureNodeP ig) (.emitted)
