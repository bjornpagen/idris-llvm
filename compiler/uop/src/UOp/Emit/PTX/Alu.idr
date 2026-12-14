-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| NVIDIA PTX ISA 8.0 (`sm_86`) pure scalar ALU, cast, select, constant,
||| array-view, and array-index lowering.
|||
||| Floating-point arithmetic defaults strictly to IEEE-754 `.rn` rounding
||| (`add.rn`, `sub.rn`, `mul.rn`, `div.rn`, `fma.rn`, `sqrt.rn`, `rcp.rn`).
||| Scalar arithmetic has no approximation permission. A reduction's
||| arithmetic contract applies only to its own combining operations.
module UOp.Emit.PTX.Alu

import Data.List
import Data.Maybe
import Data.SortedMap as SM
import UOp.Arena
import UOp.Bits
import UOp.Emit.GpuCommon
import UOp.Emit.PTX.Types
import UOp.Op
import UOp.Schedule.Search
import UOp.Typed
import UOp.Types

%default total

emitShiftConstP : Width -> Signedness -> Bool -> String -> String -> Integer -> PtxState -> PtxState
emitShiftConstP w s isLeft dst a0 c st0 =
  let (goLeft, places) : (Bool, Integer) =
        case s of
          Unsigned => (isLeft, maskBits w c)
          Signed   =>
            let sc = interpBits w Signed c
            in if sc < 0 then (not isLeft, maskBits w (negate sc)) else (isLeft, maskBits w sc)
      bw : Integer = cast (widthBits w)
  in if places >= bw then
       if goLeft || s == Unsigned
         then mov (ptxBitSuffix w) dst "0" st0
         else op3 ("shr" ++ ptxIntSuffix w Signed) dst a0 (show (minus (widthBits w) 1)) st0
     else if goLeft then
       canonIntP w s dst (op3 ("shl" ++ ptxBitSuffix w) dst a0 (show places) st0)
     else
       op3 ("shr" ++ ptxIntSuffix w s) dst a0 (show places) st0

-- A PTX shift takes a u32 count even for a 64-bit value. Clamp the
-- magnitude before conversion so a large or reversed count cannot wrap.
shiftAmount : Width -> String -> PtxState -> (String, PtxState)
shiftAmount W64 mag st =
  let (clamp, s1) = r64 st
      (n, s2) = r32 s1
  in (n, op2 "cvt.u32.u64" n clamp (op3 "min.u64" clamp mag "64" s2))
shiftAmount _ mag st = (mag, st)

emitShiftDynP : Width -> Signedness -> Bool -> String -> String -> String -> PtxState -> PtxState
emitShiftDynP w Unsigned isLeft dst a b st =
  let (n, s) = shiftAmount w b st
  in if isLeft then canonIntP w Unsigned dst (op3 ("shl" ++ ptxBitSuffix w) dst a n s)
     else op3 ("shr" ++ ptxIntSuffix w Unsigned) dst a n s
emitShiftDynP w Signed isLeft dst a b st =
  let reg = allocS (ptxScalarRegClass (PSInt w Signed))
      signed = ptxIntSuffix w Signed
      bits = ptxBitSuffix w
      (negative, s1) = rP st
      (neg, s2) = reg s1
      (mag, s3) = reg s2
      s4 = insn ("selp" ++ bits ++ " " ++ mag ++ ", " ++ neg ++ ", " ++ b ++ ", " ++ negative ++ ";")
         $ op2 ("neg" ++ signed) neg b
         $ op3 ("setp.lt" ++ signed) negative b "0" s3
      (n, s5) = shiftAmount w mag s4
      (clipped, s6) = r32 s5
      (l, s7) = reg s6
      (r, s8) = reg s7
      s9 = op3 ("shr" ++ signed) r a clipped
         $ canonIntP w Signed l
         $ op3 ("shl" ++ bits) l a n
         $ op3 "min.u32" clipped n (show (minus (widthBits w) 1)) s8
      (rev, fwd) = if isLeft then (r, l) else (l, r)
  in insn ("selp" ++ bits ++ " " ++ dst ++ ", " ++ rev ++ ", " ++ fwd ++ ", " ++ negative ++ ";") s9

emitEuclidP : Width -> Bool -> String -> String -> String -> PtxState -> PtxState
emitEuclidP w isMod dst a0 a1 st0 =
  let rc     = if w == W64 then RC_S64 else RC_S32
      sSfx   = ptxIntSuffix w Signed
      minVal = negate (widthSignBit w)
      minLit = ptxIntLit w Signed minVal
      minEq  = ptxIntEqOpc w Signed minVal
      (pMin,  s1) = rP st0
      (pNeg1, s2) = rP s1
      (pOvf,  s3) = rP s2
      (safeB, s4) = allocS rc s3
      (r,     s5) = allocS rc s4
      (pNegR, s6) = rP s5
      (pPosB, s7) = rP s6
      s8 = op3 ("setp.gt" ++ sSfx) pPosB safeB "0"
         $ op3 ("setp.lt" ++ sSfx) pNegR r "0"
         $ op3 ("rem" ++ sSfx) r a0 safeB
         $ insn ("selp" ++ sSfx ++ " " ++ safeB ++ ", 1, " ++ a1 ++ ", " ++ pOvf ++ ";")
         $ op3 "and.pred" pOvf pMin pNeg1
         $ op3 ("setp.eq" ++ sSfx) pNeg1 a1 "-1"
         $ op3 minEq pMin a0 minLit s7
  in if isMod then
       let (rAdd, s9) = allocS rc s8
           (rSub, s10) = allocS rc s9
           (adj,  s11) = allocS rc s10
           s12 = insn ("selp" ++ sSfx ++ " " ++ dst ++ ", " ++ adj ++ ", " ++ r ++ ", " ++ pNegR ++ ";")
               $ insn ("selp" ++ sSfx ++ " " ++ adj ++ ", " ++ rAdd ++ ", " ++ rSub ++ ", " ++ pPosB ++ ";")
               $ op3 ("sub" ++ sSfx) rSub r safeB
               $ op3 ("add" ++ sSfx) rAdd r safeB s11
       in canonIntP w Signed dst s12
     else
       let (q,    s9) = allocS rc s8
           (step, s10) = allocS rc s9
           (adj,  s11) = allocS rc s10
           s12 = insn ("selp" ++ sSfx ++ " " ++ dst ++ ", " ++ adj ++ ", " ++ q ++ ", " ++ pNegR ++ ";")
               $ op3 ("add" ++ sSfx) adj q step
               $ insn ("selp" ++ sSfx ++ " " ++ step ++ ", -1, 1, " ++ pPosB ++ ";")
               $ op3 ("div" ++ sSfx) q a0 safeB s11
       in canonIntP w Signed dst s12

emitAluScalarP : IndexedGraph -> AluOp -> UOpNode -> PtxScalarTy -> List Ty -> List String ->
                 PtxState -> Either String PtxState
emitAluScalarP ig aop nd resSc srcTys srcRegs st0 =
  let (dst, st1) = allocS (ptxScalarRegClass resSc) st0
      finish : PtxState -> Either String PtxState
      finish s = Right (bindP nd.nodeId dst s)
  in case (aop, resSc, srcTys, srcRegs) of
    -- Unary integer ops
    (AluNeg, PSInt w s, [_], [a0]) =>
      finish (canonIntP w s dst (op2 ("neg" ++ ptxIntSuffix w Signed) dst a0 st1))
    (AluBitNot, PSInt w s, [_], [a0]) =>
      finish (canonIntP w s dst (op2 ("not" ++ ptxBitSuffix w) dst a0 st1))
    (AluPopcnt, PSInt W64 _, [_], [a0]) =>
      let (t, s2) = r32 st1
      in finish (op2 "cvt.u64.u32" dst t (op2 "popc.b64" t a0 s2))
    (AluPopcnt, PSInt w s, [_], [a0]) =>
      let (m0, s2) = maskSubWordP w s a0 st1
      in finish (op2 "popc.b32" dst m0 s2)
    (AluClz, PSInt W64 _, [_], [a0]) =>
      let (t, s2) = r32 st1
      in finish (op2 "cvt.u64.u32" dst t (op2 "clz.b64" t a0 s2))
    (AluClz, PSInt W32 _, [_], [a0]) =>
      finish (op2 "clz.b32" dst a0 st1)
    (AluClz, PSInt W16 s, [_], [a0]) =>
      let (m0, s2) = maskSubWordP W16 s a0 st1
          (t,  s3) = r32 s2
      in finish (op3 "sub.u32" dst t "16" (op2 "clz.b32" t m0 s3))
    (AluClz, PSInt W8 s, [_], [a0]) =>
      let (m0, s2) = maskSubWordP W8 s a0 st1
          (t,  s3) = r32 s2
      in finish (op3 "sub.u32" dst t "24" (op2 "clz.b32" t m0 s3))
    (AluCtz, PSInt W64 _, [_], [a0]) =>
      let (rev, s2) = r64 st1
          (t,   s3) = r32 s2
      in finish (op2 "cvt.u64.u32" dst t (op2 "clz.b64" t rev (op2 "brev.b64" rev a0 s3)))
    (AluCtz, PSInt W32 _, [_], [a0]) =>
      let (rev, s2) = r32 st1
      in finish (op2 "clz.b32" dst rev (op2 "brev.b32" rev a0 s2))
    (AluCtz, PSInt W16 _, [_], [a0]) =>
      let (tmp, s2) = r32 st1
          (rev, s3) = r32 s2
      in finish (op2 "clz.b32" dst rev (op2 "brev.b32" rev tmp (op3 "or.b32" tmp a0 "0x10000" s3)))
    (AluCtz, PSInt W8 _, [_], [a0]) =>
      let (tmp, s2) = r32 st1
          (rev, s3) = r32 s2
      in finish (op2 "clz.b32" dst rev (op2 "brev.b32" rev tmp (op3 "or.b32" tmp a0 "0x100" s3)))
    (AluBswap, PSInt W8 _, [_], [a0]) =>
      finish (mov ".b32" dst a0 st1)
    (AluBswap, PSInt W16 s, [_], [a0]) =>
      finish (canonIntP W16 s dst (insn ("prmt.b32 " ++ dst ++ ", " ++ a0 ++ ", 0, 0x4401;") st1))
    (AluBswap, PSInt W32 _, [_], [a0]) =>
      finish (insn ("prmt.b32 " ++ dst ++ ", " ++ a0 ++ ", 0, 0x0123;") st1)
    (AluBswap, PSInt W64 _, [_], [a0]) =>
      let (lo, s2) = rB32 st1; (hi, s3) = rB32 s2
          (nlo, s4) = rB32 s3; (nhi, s5) = rB32 s4
          s6 = op2 "mov.b64" dst ("{" ++ nlo ++ ", " ++ nhi ++ "}")
             $ insn ("prmt.b32 " ++ nhi ++ ", " ++ lo ++ ", 0, 0x0123;")
             $ insn ("prmt.b32 " ++ nlo ++ ", " ++ hi ++ ", 0, 0x0123;")
             $ op2 "mov.b64" ("{" ++ lo ++ ", " ++ hi ++ "}") a0 s5
      in finish s6
    -- Unary boolean op
    (AluNot, PSBool, [_], [a0]) =>
      finish (op2 "not.pred" dst a0 st1)
    -- Unary float ops
    (AluFNeg, PSFloat ft, [_], [a0]) =>
      finish (op2 ("neg" ++ (if ft == PF64 then ".f64" else ".f32")) dst a0 st1)
    (AluSqrt, PSFloat ft, [_], [a0]) =>
      finish (canonFloatP ft dst (op2 ("sqrt.rn" ++ (if ft == PF64 then ".f64" else ".f32")) dst a0 st1))
    (AluRecip, PSFloat ft, [_], [a0]) =>
      finish (canonFloatP ft dst (op2 ("rcp.rn" ++ (if ft == PF64 then ".f64" else ".f32")) dst a0 st1))
    (AluFloor, PSFloat ft, [_], [a0]) =>
      let fs = if ft == PF64 then ".f64" else ".f32"
      in finish (op2 ("cvt.rmi" ++ fs ++ fs) dst a0 st1)
    (AluCeil, PSFloat ft, [_], [a0]) =>
      let fs = if ft == PF64 then ".f64" else ".f32"
      in finish (op2 ("cvt.rpi" ++ fs ++ fs) dst a0 st1)
    (AluRsqrt, PSFloat ft, [_], [a0]) =>
      let fs = if ft == PF64 then ".f64" else ".f32"
          (sq, s2) = allocS (ptxScalarRegClass (PSFloat ft)) st1
      in finish (canonFloatP ft dst (op2 ("rcp.rn" ++ fs) dst sq (op2 ("sqrt.rn" ++ fs) sq a0 s2)))
    (AluASin, _, _, _) => Left "unsupported inverse trig ALU op in PTX: asin"
    (AluACos, _, _, _) => Left "unsupported inverse trig ALU op in PTX: acos"
    (AluATan, _, _, _) => Left "unsupported inverse trig ALU op in PTX: atan"
    -- Binary integer arithmetic, bitwise, div/rem, shifts, rotl, mulhi
    (AluSub, PSInt w s, [_, _], [a0, a1]) =>
      finish (canonIntP w s dst (op3 ("sub" ++ ptxIntSuffix w s) dst a0 a1 st1))
    (AluUDiv, PSInt w Unsigned, [_, _], [a0, a1]) =>
      finish (op3 ("div" ++ ptxIntSuffix w Unsigned) dst a0 a1 st1)
    (AluURem, PSInt w Unsigned, [_, _], [a0, a1]) =>
      finish (op3 ("rem" ++ ptxIntSuffix w Unsigned) dst a0 a1 st1)
    (AluEuclidDiv, PSInt w Signed, [_, _], [a0, a1]) =>
      finish (emitEuclidP w False dst a0 a1 st1)
    (AluEuclidMod, PSInt w Signed, [_, _], [a0, a1]) =>
      finish (emitEuclidP w True dst a0 a1 st1)
    (AluRotl, PSInt W32 _, [_, _], [a0, a1]) =>
      finish (insn ("shf.l.wrap.b32 " ++ dst ++ ", " ++ a0 ++ ", " ++ a0 ++ ", " ++ a1 ++ ";") st1)
    (AluRotl, PSInt w s, [_, _], [a0, a1]) =>
      let bits = ptxBitSuffix w
          reg = allocS (ptxScalarRegClass (PSInt w s))
          (x, s2) = maskSubWordP w s a0 st1
          (n, s3) = if w == W64 then let (k, t) = r32 s2 in (k, op2 "cvt.u32.u64" k a1 t)
                                 else (a1, s2)
          (k, s4) = r32 s3; (inv, s5) = r32 s4; (lo, s6) = reg s5; (hi, s7) = reg s6
          s8 = canonIntP w s dst
             $ op3 ("or" ++ bits) dst lo hi
             $ op3 ("shr" ++ ptxIntSuffix w Unsigned) hi x inv
             $ op3 ("shl" ++ bits) lo x k
             $ op3 "sub.u32" inv (show (widthBits w)) k
             $ op3 "and.b32" k n (show (minus (widthBits w) 1)) s7
      in finish s8
    (AluMulHi, PSInt w s, [_, _], [a0, a1]) =>
      let sfx = ptxIntSuffix w s
      in if w == W64 || w == W32 then finish (op3 ("mul.hi" ++ sfx) dst a0 a1 st1)
         else let (pr, s2) = r32 st1
              in finish (canonIntP w s dst (op3 ("shr" ++ sfx) dst pr (show (widthBits w))
                            (op3 ("mul.lo" ++ sfx) pr a0 a1 s2)))

    -- Binary float ops
    (AluFSub, PSFloat ft, [_, _], [a0, a1]) =>
      finish (canonFloatP ft dst (op3 ("sub.rn" ++ (if ft == PF64 then ".f64" else ".f32")) dst a0 a1 st1))
    (AluFDiv, PSFloat ft, [_, _], [a0, a1]) =>
      finish (canonFloatP ft dst (op3 ("div.rn" ++ (if ft == PF64 then ".f64" else ".f32")) dst a0 a1 st1))
    -- Comparisons (result is PSBool)
    (AluEq, PSBool, [s0, _], [a0, a1]) => do
      sc <- parsePtxScalarTy s0
      case sc of
        PSBool =>
          let (t, s2) = rP st1
          in finish (op2 "not.pred" dst t (op3 "xor.pred" t a0 a1 s2))
        PSInt w _ =>
          finish (op3 ("setp.eq" ++ ptxBitSuffix w) dst a0 a1 st1)
        _ => Left ("invalid operand type for AluEq in PTX: " ++ show s0)
    (AluNe, PSBool, [s0, _], [a0, a1]) => do
      sc <- parsePtxScalarTy s0
      case sc of
        PSBool => finish (op3 "xor.pred" dst a0 a1 st1)
        PSInt w _ => finish (op3 ("setp.ne" ++ ptxBitSuffix w) dst a0 a1 st1)
        _ => Left ("invalid operand type for AluNe in PTX: " ++ show s0)
    (AluSLt, PSBool, [s0, _], [a0, a1]) => do
      sc <- parsePtxScalarTy s0
      case sc of
        PSInt w s =>
          let (x0, s2) = signExtSubWordP w s a0 st1
              (x1, s3) = signExtSubWordP w s a1 s2
          in finish (op3 ("setp.lt" ++ ptxIntSuffix w Signed) dst x0 x1 s3)
        _ => Left ("invalid operand type for AluSLt in PTX: " ++ show s0)
    (AluSLe, PSBool, [s0, _], [a0, a1]) => do
      sc <- parsePtxScalarTy s0
      case sc of
        PSInt w s =>
          let (x0, s2) = signExtSubWordP w s a0 st1
              (x1, s3) = signExtSubWordP w s a1 s2
          in finish (op3 ("setp.le" ++ ptxIntSuffix w Signed) dst x0 x1 s3)
        _ => Left ("invalid operand type for AluSLe in PTX: " ++ show s0)
    (AluULt, PSBool, [s0, _], [a0, a1]) => do
      sc <- parsePtxScalarTy s0
      case sc of
        PSInt w s =>
          let (x0, s2) = maskSubWordP w s a0 st1
              (x1, s3) = maskSubWordP w s a1 s2
          in finish (op3 ("setp.lo" ++ ptxIntSuffix w Unsigned) dst x0 x1 s3)
        _ => Left ("invalid operand type for AluULt in PTX: " ++ show s0)
    (AluULe, PSBool, [s0, _], [a0, a1]) => do
      sc <- parsePtxScalarTy s0
      case sc of
        PSInt w s =>
          let (x0, s2) = maskSubWordP w s a0 st1
              (x1, s3) = maskSubWordP w s a1 s2
          in finish (op3 ("setp.ls" ++ ptxIntSuffix w Unsigned) dst x0 x1 s3)
        _ => Left ("invalid operand type for AluULe in PTX: " ++ show s0)
    (AluFEq, PSBool, [s0, _], [a0, a1]) => do
      sc <- parsePtxScalarTy s0
      case sc of
        PSFloat ft => finish (op3 ("setp.eq" ++ (if ft == PF64 then ".f64" else ".f32")) dst a0 a1 st1)
        _ => Left ("invalid operand type for AluFEq in PTX: " ++ show s0)
    (AluFNe, PSBool, [s0, _], [a0, a1]) => do
      sc <- parsePtxScalarTy s0
      case sc of
        -- IEEE `!=` is unordered (True on NaN), matching `UOp.Eval` (`not (f64EqBits a b)`).
        PSFloat ft => finish (op3 ("setp.neu" ++ (if ft == PF64 then ".f64" else ".f32")) dst a0 a1 st1)
        _ => Left ("invalid operand type for AluFNe in PTX: " ++ show s0)
    (AluFLt, PSBool, [s0, _], [a0, a1]) => do
      sc <- parsePtxScalarTy s0
      case sc of
        PSFloat ft => finish (op3 ("setp.lt" ++ (if ft == PF64 then ".f64" else ".f32")) dst a0 a1 st1)
        _ => Left ("invalid operand type for AluFLt in PTX: " ++ show s0)
    (AluFLe, PSBool, [s0, _], [a0, a1]) => do
      sc <- parsePtxScalarTy s0
      case sc of
        PSFloat ft => finish (op3 ("setp.le" ++ (if ft == PF64 then ".f64" else ".f32")) dst a0 a1 st1)
        _ => Left ("invalid operand type for AluFLe in PTX: " ++ show s0)
    -- Ternary ops
    (AluFma, PSFloat ft, [_, _, _], [a0, a1, a2]) =>
      let fs = if ft == PF64 then ".f64" else ".f32"
      in finish (canonFloatP ft dst
                   (insn ("fma.rn" ++ fs ++ " " ++ dst ++ ", " ++ a0 ++ ", " ++ a1 ++ ", " ++ a2 ++ ";") st1))
    (AluLop3 imm, PSInt W64 _, [_, _, _], [a0, a1, a2]) =>
      let immS = show (cast {to = Nat} imm)
          (l0, s2) = rB32 st1; (h0, s3) = rB32 s2
          (l1, s4) = rB32 s3;  (h1, s5) = rB32 s4
          (l2, s6) = rB32 s5;  (h2, s7) = rB32 s6
          (dl, s8) = rB32 s7;  (dh, s9) = rB32 s8
          s10 = op2 "mov.b64" dst ("{" ++ dl ++ ", " ++ dh ++ "}")
              $ insn ("lop3.b32 " ++ dh ++ ", " ++ h0 ++ ", " ++ h1 ++ ", " ++ h2 ++ ", " ++ immS ++ ";")
              $ insn ("lop3.b32 " ++ dl ++ ", " ++ l0 ++ ", " ++ l1 ++ ", " ++ l2 ++ ", " ++ immS ++ ";")
              $ op2 "mov.b64" ("{" ++ l2 ++ ", " ++ h2 ++ "}") a2
              $ op2 "mov.b64" ("{" ++ l1 ++ ", " ++ h1 ++ "}") a1
              $ op2 "mov.b64" ("{" ++ l0 ++ ", " ++ h0 ++ "}") a0 s9
      in finish s10
    (AluLop3 imm, PSInt w s, [_, _, _], [a0, a1, a2]) =>
      finish (canonIntP w s dst
                (insn ("lop3.b32 " ++ dst ++ ", " ++ a0 ++ ", " ++ a1 ++ ", " ++ a2 ++ ", " ++ show (cast {to = Nat} imm) ++ ";") st1))
    (AluPrmt, PSInt W32 _, [_, _, _], [a0, a1, a2]) =>
      finish (insn ("prmt.b32 " ++ dst ++ ", " ++ a0 ++ ", " ++ a1 ++ ", " ++ a2 ++ ";") st1)
    (_, _, [_, _], [a, b]) => case binaryArithmetic aop nd.ty of
      Just (Combine step) => emitCombineScalarP step.operation resSc dst a b st1 >>= finish
      Just (ShiftBits w s left) => finish $ case listNth 1 nd.src >>= constI64InMap ig.nodeMap of
        Just c  => emitShiftConstP w s left dst a c st1
        Nothing => emitShiftDynP w s left dst a b st1
      Nothing => unsupported
    _ => unsupported
  where
    unsupported : Either String PtxState
    unsupported = Left ("no strict PTX lowering for " ++ aluOpName aop ++ " at v" ++ show nd.nodeId)

emitAluP : IndexedGraph -> UOpNode -> AluOp -> PtxState -> Either String PtxState
emitAluP ig nd aop st0 = do
      srcTys <- traverse (valueTyM ig) nd.src
      if not (aluTypesOk aop srcTys nd.ty)
        then Left ("malformed/ill-typed ALU op '" ++ aluOpName aop ++ "' at v" ++ show nd.nodeId)
        else do
          resSc   <- parsePtxScalarTy nd.ty
          srcRegs <- traverse (lookupRegP st0) nd.src
          emitAluScalarP ig aop nd resSc srcTys srcRegs st0

-- A nearest-even conversion to f32 can invent a tie at a BF16 midpoint.
-- Truncate toward zero and set the low bit on an inexact round trip.
-- The final BF16 conversion then sees the original side of every midpoint.
wideToBF16 : PtxScalarTy -> String -> String -> PtxState -> PtxState
wideToBF16 src dst value st =
  let ty = ptxScalarArithTy src
      back = case src of PSInt _ _ => "cvt.rzi"; _ => "cvt"
      (wide, s1) = allocS (ptxScalarRegClass src) st
      (inexact, s2) = rP s1
      (sticky, s3) = r32 s2
  in canonFloatP PBF16 dst
   $ op3 "or.b32" dst dst sticky
   $ insn ("selp.u32 " ++ sticky ++ ", 1, 0, " ++ inexact ++ ";")
   $ op3 ("setp.ne" ++ ty) inexact wide value
   $ op2 (back ++ ty ++ ".f32") wide dst
   $ op2 ("cvt.rz.f32" ++ ty) dst value s3

integerToFloat : Width -> Signedness -> PtxFloatTy -> String -> String -> PtxState -> PtxState
integerToFloat w sign ft dst value st =
  if ft == PBF16 && widthBits w > 24
    then wideToBF16 (PSInt w sign) dst value st
    else let suffix = if ft == PF64 then ".f64" else ".f32" in
         canonFloatP ft dst (op2 ("cvt.rn" ++ suffix ++ ptxIntSuffix w sign) dst value st)

emitCastScalarP : CastOp -> PtxScalarTy -> PtxScalarTy -> String -> String -> PtxState -> Either String PtxState
emitCastScalarP CastZExt (PSInt w1 _) (PSInt w2 _) dst s st1 =
  if not (widthBits w1 < widthBits w2) then Left "invalid CastZExt widths in PTX"
  else case (w1, w2) of
         (W8,  W16) => Right (op2 "cvt.u32.u8"  dst s st1)
         (W8,  W32) => Right (op2 "cvt.u32.u8"  dst s st1)
         (W16, W32) => Right (op2 "cvt.u32.u16" dst s st1)
         (W8,  W64) => Right (op2 "cvt.u64.u8"  dst s st1)
         (W16, W64) => Right (op2 "cvt.u64.u16" dst s st1)
         (W32, W64) => Right (op2 "cvt.u64.u32" dst s st1)
         _          => Left "invalid CastZExt widths in PTX"
emitCastScalarP CastSExt (PSInt w1 _) (PSInt w2 s2) dst s st1 =
  if not (widthBits w1 < widthBits w2) then Left "invalid CastSExt widths in PTX"
  else case (w1, w2) of
         (W8,  W16) => Right (canonIntP W16 s2 dst (op2 "cvt.s32.s8" dst s st1))
         (W8,  W32) => Right (op2 "cvt.s32.s8"  dst s st1)
         (W16, W32) => Right (op2 "cvt.s32.s16" dst s st1)
         (W8,  W64) => Right (op2 "cvt.s64.s8"  dst s st1)
         (W16, W64) => Right (op2 "cvt.s64.s16" dst s st1)
         (W32, W64) => Right (op2 "cvt.s64.s32" dst s st1)
         _          => Left "invalid CastSExt widths in PTX"
emitCastScalarP CastTrunc (PSInt w1 _) (PSInt w2 s2) dst s st1 =
  if not (widthBits w2 < widthBits w1) then Left "invalid CastTrunc widths in PTX"
  else case (w1, w2) of
         (W64, W32) => Right (op2 "cvt.u32.u64" dst s st1)
         (W64, _)   => Right (canonIntP w2 s2 dst (op2 "cvt.u32.u64" dst s st1))
         (_,   W16) => Right (op2 (if s2 == Signed then "cvt.s32.s16" else "cvt.u32.u16") dst s st1)
         (_,   W8)  => Right (op2 (if s2 == Signed then "cvt.s32.s8"  else "cvt.u32.u8")  dst s st1)
         _          => Left "invalid CastTrunc widths in PTX"
emitCastScalarP CastSIToFP (PSInt w Signed) (PSFloat ft) dst s st1 =
  Right (integerToFloat w Signed ft dst s st1)
emitCastScalarP CastUIToFP (PSInt w Unsigned) (PSFloat ft) dst s st1 =
  Right (integerToFloat w Unsigned ft dst s st1)
emitCastScalarP CastNumWiden (PSFloat sf) (PSFloat df) dst s st1 =
  if not (ptxFloatRank sf < ptxFloatRank df) then Left "invalid CastNumWiden float ranks in PTX"
  else case (sf, df) of
         (PF16,  PF32) => Right (mov ".f32" dst s st1)
         (PBF16, PF32) => Right (mov ".f32" dst s st1)
         (PF16,  PF64) => Right (op2 "cvt.f64.f32" dst s st1)
         (PBF16, PF64) => Right (op2 "cvt.f64.f32" dst s st1)
         (PF32,  PF64) => Right (op2 "cvt.f64.f32" dst s st1)
         _             => Left "invalid CastNumWiden float ranks in PTX"
emitCastScalarP CastNumNarrow (PSFloat sf) (PSFloat df) dst s st1 =
  if not (ptxFloatRank df < ptxFloatRank sf) then Left "invalid CastNumNarrow float ranks in PTX"
  else case (sf, df) of
         (PF64, PF32) => Right (op2 "cvt.rn.f32.f64" dst s st1)
         (PF64, PF16) =>
           let (h, s2) = allocS RC_B16 st1
           in Right (op2 "cvt.f32.f16" dst h (op2 "cvt.rn.f16.f64" h s s2))
         (PF64, PBF16) => Right (wideToBF16 (PSFloat PF64) dst s st1)
         (PF32, PF16) =>
           let (h, s2) = allocS RC_B16 st1
           in Right (op2 "cvt.f32.f16" dst h (op2 "cvt.rn.f16.f32" h s s2))
         (PF32, PBF16) =>
           let (h, s2) = allocS RC_B16 st1
           in Right (op2 "cvt.f32.bf16" dst h (op2 "cvt.rn.bf16.f32" h s s2))
         _ => Left "invalid CastNumNarrow float ranks in PTX"
emitCastScalarP CastBitcast (PSInt w1 _) (PSInt w2 s2) dst s st1 =
  if w1 /= w2 then Left "CastBitcast integer width mismatch in PTX"
  else case w2 of
         W64 => Right (mov ".b64" dst s st1)
         W32 => Right (mov ".b32" dst s st1)
         _   => Right (canonIntP w2 s2 dst (mov ".b32" dst s st1))
emitCastScalarP CastBitcast (PSInt W64 _) (PSFloat PF64) dst s st1 = Right (mov ".b64" dst s st1)
emitCastScalarP CastBitcast (PSFloat PF64) (PSInt W64 _) dst s st1 = Right (mov ".b64" dst s st1)
emitCastScalarP CastBitcast (PSInt W32 _) (PSFloat PF32) dst s st1 = Right (mov ".b32" dst s st1)
emitCastScalarP CastBitcast (PSFloat PF32) (PSInt W32 _) dst s st1 = Right (mov ".b32" dst s st1)
emitCastScalarP CastBitcast (PSInt W16 _) (PSFloat PF16) dst s st1 =
  let (h, s2) = allocS RC_B16 st1
  in Right (op2 "cvt.f32.f16" dst h (op2 "cvt.u16.u32" h s s2))
emitCastScalarP CastBitcast (PSFloat PF16) (PSInt W16 s2) dst s st1 =
  let (h, st2) = allocS RC_B16 st1
      ext = if s2 == Signed then "cvt.s32.s16" else "cvt.u32.u16"
  in Right (op2 ext dst h (op2 "cvt.rn.f16.f32" h s st2))
emitCastScalarP CastBitcast (PSInt W16 _) (PSFloat PBF16) dst s st1 =
  let (h, s2) = allocS RC_B16 st1
  in Right (op2 "cvt.f32.bf16" dst h (op2 "cvt.u16.u32" h s s2))
emitCastScalarP CastBitcast (PSFloat PBF16) (PSInt W16 s2) dst s st1 =
  let (h, st2) = allocS RC_B16 st1
      ext = if s2 == Signed then "cvt.s32.s16" else "cvt.u32.u16"
  in Right (op2 ext dst h (op2 "cvt.rn.bf16.f32" h s st2))
emitCastScalarP cop _ _ _ _ _ = Left ("unsupported cast '" ++ castOpName cop ++ "' in PTX")

bindInteger : UOpId -> Width -> Signedness -> Integer -> PtxState -> PtxState
bindInteger u w s raw st =
  let (dst, st1) = allocS (ptxScalarRegClass (PSInt w s)) st
  in bindP u dst (op2 (ptxIntMoveOpc w s raw) dst (ptxIntLit w s raw) st1)

public export
emitExpressionP : IndexedGraph -> UOpNode -> PtxState -> Either String PtxState
emitExpressionP ig nd st0 =
  if isEmittedP st0 nd.nodeId then Right st0
  else case nd.instr of
    InstConst cv =>
      case (cv, nd.ty) of
        (CUnit, TUnit) => Right (markUnitEmittedP nd.nodeId st0)
        (CBool b, TBool) =>
          let (dst, st1) = rP st0
              st2 = insn ("setp.ne.u32 " ++ dst ++ ", " ++ (if b then "1" else "0") ++ ", 0;") st1
          in Right (bindP nd.nodeId dst st2)
        (CBits w _ raw, TInt w' s) =>
          if w /= w' then Left ("OpConst width mismatch at v" ++ show nd.nodeId)
          else Right (bindInteger nd.nodeId w s raw st0)
        (CF64 bits, ty) => do
          sc <- parsePtxScalarTy ty
          case sc of
            PSFloat ft =>
              let (dst, st1) = allocS (ptxScalarRegClass (PSFloat ft)) st0
                  st2 = case ft of
                          PF64 => mov ".f64" dst (hexF64Bits bits) st1
                          PF32 => mov ".f32" dst (hexF32FromF64Bits bits) st1
                          PF16 =>
                            let (fd, s2) = allocS RC_F64 st1
                                (h,  s3) = allocS RC_B16 s2
                            in op2 "cvt.f32.f16" dst h (op2 "cvt.rn.f16.f64" h fd (mov ".f64" fd (hexF64Bits bits) s3))
                          PBF16 =>
                            let (fd, s2) = allocS RC_F64 st1 in
                            wideToBF16 (PSFloat PF64) dst fd (mov ".f64" fd (hexF64Bits bits) s2)
              in Right (bindP nd.nodeId dst st2)
            _ => Left ("OpConst CF64 has non-float type " ++ show ty ++ " at v" ++ show nd.nodeId)
        _ => Left ("unsupported OpConst in PTX kernel at v" ++ show nd.nodeId ++ " (" ++ show nd.ty ++ ")")
    InstAlu op => emitAluP ig nd op st0
    InstCast cop =>
      case nd.src of
        [s0] => do
          srcTy <- valueTyM ig s0
          if not (castTypesOk cop srcTy nd.ty)
            then Left ("ill-typed cast '" ++ castOpName cop ++ "' from " ++ show srcTy ++ " to " ++ show nd.ty)
            -- PTX cvt.rzi saturates. The GPU subset excludes guards,
            -- so the only admissible finite operand is a binary64 literal.
            else if castNeedsFinite cop then do
              let (TInt w s, Just (InstConst (CF64 bits))) = (nd.ty, map (.instr) (findNodeM ig s0))
                | _ => Left "PTX integer conversion requires a finite binary64 literal"
              let Just raw = finiteF64ToBits w bits
                | Nothing => Left "nonfinite integer conversion in PTX"
              Right (bindInteger nd.nodeId w s raw st0)
            else do
              srcSc <- parsePtxScalarTy srcTy
              dstSc <- parsePtxScalarTy nd.ty
              sReg  <- lookupRegP st0 s0
              let (dst, st1) = allocS (ptxScalarRegClass dstSc) st0
              st2 <- emitCastScalarP cop srcSc dstSc dst sReg st1
              Right (bindP nd.nodeId dst st2)
        _ => Left "cast expects 1 operand in PTX"
    InstWhere =>
      case nd.src of
        [c, t, f] => do
          cTy <- valueTyM ig c
          tTy <- valueTyM ig t
          fTy <- valueTyM ig f
          if cTy /= TBool || tTy /= nd.ty || fTy /= nd.ty
            then Left ("ill-typed where at v" ++ show nd.nodeId)
            else do
              sc <- parsePtxScalarTy nd.ty
              cR <- lookupRegP st0 c
              tR <- lookupRegP st0 t
              fR <- lookupRegP st0 f
              let (dst, st1) = allocS (ptxScalarRegClass sc) st0
                  st2 = case sc of
                          PSBool =>
                            let (t1, s2) = rP st1; (t2, s3) = rP s2; (nc, s4) = rP s3
                                s5 = op3 "and.pred" t1 cR tR s4
                                s6 = op2 "not.pred" nc cR s5
                                s7 = op3 "and.pred" t2 nc fR s6
                            in op3 "or.pred" dst t1 t2 s7
                          PSFloat PF64 => insn ("selp.f64 " ++ dst ++ ", " ++ tR ++ ", " ++ fR ++ ", " ++ cR ++ ";") st1
                          PSFloat _    => insn ("selp.f32 " ++ dst ++ ", " ++ tR ++ ", " ++ fR ++ ", " ++ cR ++ ";") st1
                          PSInt W64 _  => insn ("selp.b64 " ++ dst ++ ", " ++ tR ++ ", " ++ fR ++ ", " ++ cR ++ ";") st1
                          PSInt _ _    => insn ("selp.b32 " ++ dst ++ ", " ++ tR ++ ", " ++ fR ++ ", " ++ cR ++ ";") st1
              Right (bindP nd.nodeId dst st2)
        _ => Left "where expects 3 operands in PTX"
    InstArrayView _ => do
      view <- gpuView ig nd.nodeId
      reg <- lookupRegP st0 view.base
      pure (bindP nd.nodeId reg st0)
    InstArrayIndex =>
      case nd.src of
        (arrId :: indices) => do
          arrTy <- valueTyM ig arrId
          if not (isArrayTy arrTy) || arrayElemTy arrTy /= nd.ty
            then Left ("array_index type mismatch at v" ++ show nd.nodeId)
            else do
              elSc <- parsePtxScalarTy nd.ty
              (addr, isSh, st1) <- emitIndexedAddrP ig arrId indices elSc st0
              let (val, st2) = emitLoadScalarP elSc addr (if isSh then ".shared" else ".global") st1
              Right (bindP nd.nodeId val st2)
        _ => Left "array_index missing operands in PTX"
    _ => Left ("unsupported PTX expression: " ++ opName nd.op)

public export
demandP : FnGraph -> IndexedGraph -> List UOpId -> PtxState -> Either String PtxState
demandP fg ig = demandGpu fg ig isEmittedP (emitExpressionP ig)
