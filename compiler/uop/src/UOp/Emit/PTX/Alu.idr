-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| NVIDIA PTX ISA 8.0 (`sm_86`) pure scalar ALU, cast, select, constant,
||| array-view, and array-index lowering.
|||
||| Floating-point arithmetic defaults strictly to IEEE-754 `.rn` rounding
||| (`add.rn`, `sub.rn`, `mul.rn`, `div.rn`, `fma.rn`, `sqrt.rn`, `rcp.rn`).
||| Hardware SFU `.approx` instructions (`ex2.approx.ftz.f32`, `lg2.approx.f32`,
||| `rsqrt.approx.f32`, `sin.approx.f32`, `cos.approx.f32`) are NEVER emitted
||| silently — they require the explicit `nfApproxMath` flag on the `OpAlu` node
||| (neither `nfFpContract` nor `nfReduceReassoc` authorizes SFU approximations).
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

-- IEEE-754 binary64 constants for log2(e) and ln(2)
log2eBits : Bits64
log2eBits = 0x3FF71547652B82FE -- 1.4426950408889634

ln2Bits : Bits64
ln2Bits = 0x3FE62E42FEFA39EF   -- 0.6931471805599453

lookupSrcNodesP : IndexedGraph -> List UOpId -> Either String (List UOpNode)
lookupSrcNodesP _ [] = Right []
lookupSrcNodesP ig (u :: us) = do
  nd <- maybe (Left ("PTX missing source node v" ++ show u)) Right (findNodeM ig u)
  rest <- lookupSrcNodesP ig us
  Right (nd :: rest)

lookupSrcRegsP : PtxState -> List UOpId -> Either String (List String)
lookupSrcRegsP _ [] = Right []
lookupSrcRegsP st (u :: us) = do
  r <- lookupRegP st u
  rest <- lookupSrcRegsP st us
  Right (r :: rest)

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

emitShiftDynP : Width -> Signedness -> Bool -> String -> String -> String -> PtxState -> PtxState
emitShiftDynP W64 Unsigned isLeft dst a0 a1 st0 =
  let (clmp, s1) = r64 st0
      (amt,  s2) = r32 s1
      s3 = op2 "cvt.u32.u64" amt clmp (op3 "min.u64" clmp a1 "64" s2)
  in if isLeft then op3 "shl.b64" dst a0 amt s3 else op3 "shr.u64" dst a0 amt s3
emitShiftDynP w Unsigned isLeft dst a0 a1 st0 =
  if isLeft
    then canonIntP w Unsigned dst (op3 "shl.b32" dst a0 a1 st0)
    else op3 "shr.u32" dst a0 a1 st0
emitShiftDynP W64 Signed isLeft dst a0 a1 st0 =
  let (pNeg, s1) = rP st0
      (negB, s2) = r64 s1
      (mag,  s3) = r64 s2
      (clmp, s4) = r64 s3
      (amtL, s5) = r32 s4
      (amtR, s6) = r32 s5
      (shL,  s7) = r64 s6
      (shR,  s8) = r64 s7
      s9 = op3 "shr.s64" shR a0 amtR
         $ op3 "shl.b64" shL a0 amtL
         $ op3 "min.u32" amtR amtL "63"
         $ op2 "cvt.u32.u64" amtL clmp
         $ op3 "min.u64" clmp mag "64"
         $ insn ("selp.b64 " ++ mag ++ ", " ++ negB ++ ", " ++ a1 ++ ", " ++ pNeg ++ ";")
         $ op2 "neg.s64" negB a1
         $ op3 "setp.lt.s64" pNeg a1 "0" s8
      (whenNeg, whenPos) = if isLeft then (shR, shL) else (shL, shR)
  in insn ("selp.b64 " ++ dst ++ ", " ++ whenNeg ++ ", " ++ whenPos ++ ", " ++ pNeg ++ ";") s9
emitShiftDynP w Signed isLeft dst a0 a1 st0 =
  let (pNeg, s1) = rP st0
      (negB, s2) = r32 s1
      (mag,  s3) = r32 s2
      (amtR, s4) = r32 s3
      (shL,  s5) = r32 s4
      (shR,  s6) = r32 s5
      s7 = op3 "shr.s32" shR a0 amtR
         $ canonIntP w Signed shL
         $ op3 "shl.b32" shL a0 mag
         $ op3 "min.u32" amtR mag (show (minus (widthBits w) 1))
         $ insn ("selp.b32 " ++ mag ++ ", " ++ negB ++ ", " ++ a1 ++ ", " ++ pNeg ++ ";")
         $ op2 "neg.s32" negB a1
         $ op3 "setp.lt.s32" pNeg a1 "0" s6
      (whenNeg, whenPos) = if isLeft then (shR, shL) else (shL, shR)
  in insn ("selp.b32 " ++ dst ++ ", " ++ whenNeg ++ ", " ++ whenPos ++ ", " ++ pNeg ++ ";") s7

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

emitSfuF32P : UOpNode -> AluOp -> PtxFloatTy -> String -> (String -> PtxState -> PtxState) -> PtxState -> Either String PtxState
emitSfuF32P nd aop ft dst body st0 =
  if not (aluAllowsApprox nd) then
    Left ("PTX strict IEEE arithmetic forbids approximate SFU '" ++ aluOpName aop
          ++ "' at v" ++ show nd.nodeId
          ++ " (requires explicit nfApproxMath flag; nfFpContract and nfReduceReassoc do not authorize SFU approximations)")
  else case ft of
    PF64 => Left ("PTX SFU transcendental '" ++ aluOpName aop ++ "' does not support f64")
    _    => Right (canonFloatP ft dst (body dst ({ sfuUse := ExplicitApproxSfu } st0)))

emitAluScalarP : IndexedGraph -> AluOp -> UOpNode -> PtxScalarTy -> List UOpNode -> List String ->
                 PtxState -> Either String PtxState
emitAluScalarP ig aop nd resSc srcNodes srcRegs st0 =
  let (dst, st1) = allocS (ptxScalarRegClass resSc) st0
      finish : PtxState -> Either String PtxState
      finish s = Right (bindP nd.nodeId dst s)
  in case (aop, resSc, srcNodes, srcRegs) of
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
    (AluExp2, PSFloat ft, [_], [a0]) =>
      map (bindP nd.nodeId dst) (emitSfuF32P nd aop ft dst (\d, s => op2 "ex2.approx.ftz.f32" d a0 s) st1)
    (AluLog2, PSFloat ft, [_], [a0]) =>
      map (bindP nd.nodeId dst) (emitSfuF32P nd aop ft dst (\d, s => op2 "lg2.approx.f32" d a0 s) st1)
    (AluRsqrt, PSFloat ft, [_], [a0]) =>
      if aluAllowsApprox nd && ft /= PF64 then
        map (bindP nd.nodeId dst) (emitSfuF32P nd aop ft dst (\d, s => op2 "rsqrt.approx.f32" d a0 s) st1)
      else
        -- Strict IEEE (or f64): compute `rcp.rn(sqrt.rn(x))` with zero `.approx`.
        let fs = if ft == PF64 then ".f64" else ".f32"
            (sq, s2) = allocS (ptxScalarRegClass (PSFloat ft)) st1
        in finish (canonFloatP ft dst (op2 ("rcp.rn" ++ fs) dst sq (op2 ("sqrt.rn" ++ fs) sq a0 s2)))
    (AluSin, PSFloat ft, [_], [a0]) =>
      map (bindP nd.nodeId dst) (emitSfuF32P nd aop ft dst (\d, s => op2 "sin.approx.f32" d a0 s) st1)
    (AluCos, PSFloat ft, [_], [a0]) =>
      map (bindP nd.nodeId dst) (emitSfuF32P nd aop ft dst (\d, s => op2 "cos.approx.f32" d a0 s) st1)
    (AluTan, PSFloat ft, [_], [a0]) =>
      map (bindP nd.nodeId dst) $ emitSfuF32P nd aop ft dst (\d, s =>
        let (sn, s2) = rF32 s; (cs, s3) = rF32 s2
        in op3 "div.rn.f32" d sn cs (op2 "cos.approx.f32" cs a0 (op2 "sin.approx.f32" sn a0 s3))) st1
    (AluExp, PSFloat ft, [_], [a0]) =>
      map (bindP nd.nodeId dst) $ emitSfuF32P nd aop ft dst (\d, s =>
        let (sc, s2) = rF32 s
        in op2 "ex2.approx.ftz.f32" d sc (op3 "mul.rn.f32" sc a0 (hexF32FromF64Bits log2eBits) s2)) st1
    (AluLog, PSFloat ft, [_], [a0]) =>
      map (bindP nd.nodeId dst) $ emitSfuF32P nd aop ft dst (\d, s =>
        let (lg, s2) = rF32 s
        in op3 "mul.rn.f32" d lg (hexF32FromF64Bits ln2Bits) (op2 "lg2.approx.f32" lg a0 s2)) st1
    (AluASin, _, _, _) => Left "unsupported inverse trig ALU op in PTX: asin"
    (AluACos, _, _, _) => Left "unsupported inverse trig ALU op in PTX: acos"
    (AluATan, _, _, _) => Left "unsupported inverse trig ALU op in PTX: atan"
    -- Binary integer arithmetic, bitwise, div/rem, shifts, rotl, mulhi
    (AluAdd, PSInt w s, [_, _], [a0, a1]) =>
      finish (canonIntP w s dst (op3 ("add" ++ ptxIntSuffix w s) dst a0 a1 st1))
    (AluSub, PSInt w s, [_, _], [a0, a1]) =>
      finish (canonIntP w s dst (op3 ("sub" ++ ptxIntSuffix w s) dst a0 a1 st1))
    (AluMul, PSInt w s, [_, _], [a0, a1]) =>
      finish (canonIntP w s dst (op3 ("mul.lo" ++ ptxIntSuffix w s) dst a0 a1 st1))
    (AluUDiv, PSInt w Unsigned, [_, _], [a0, a1]) =>
      finish (op3 ("div" ++ ptxIntSuffix w Unsigned) dst a0 a1 st1)
    (AluURem, PSInt w Unsigned, [_, _], [a0, a1]) =>
      finish (op3 ("rem" ++ ptxIntSuffix w Unsigned) dst a0 a1 st1)
    (AluEuclidDiv, PSInt w Signed, [_, _], [a0, a1]) =>
      finish (emitEuclidP w False dst a0 a1 st1)
    (AluEuclidMod, PSInt w Signed, [_, _], [a0, a1]) =>
      finish (emitEuclidP w True dst a0 a1 st1)
    (AluAnd, PSInt w _, [_, _], [a0, a1]) =>
      finish (op3 ("and" ++ ptxBitSuffix w) dst a0 a1 st1)
    (AluOr, PSInt w _, [_, _], [a0, a1]) =>
      finish (op3 ("or" ++ ptxBitSuffix w) dst a0 a1 st1)
    (AluXor, PSInt w _, [_, _], [a0, a1]) =>
      finish (op3 ("xor" ++ ptxBitSuffix w) dst a0 a1 st1)
    (AluMin, PSInt w s, [_, _], [a0, a1]) =>
      finish (op3 ("min" ++ ptxIntSuffix w s) dst a0 a1 st1)
    (AluMax, PSInt w s, [_, _], [a0, a1]) =>
      finish (op3 ("max" ++ ptxIntSuffix w s) dst a0 a1 st1)
    (AluMin, PSFloat ft, [_, _], [a0, a1]) =>
      finish (op3 ("min" ++ (if ft == PF64 then ".f64" else ".f32")) dst a0 a1 st1)
    (AluMax, PSFloat ft, [_, _], [a0, a1]) =>
      finish (op3 ("max" ++ (if ft == PF64 then ".f64" else ".f32")) dst a0 a1 st1)
    (AluShlU, PSInt w Unsigned, [_, bNd], [a0, a1]) =>
      finish (case constInt64M ig bNd.nodeId of
                Just c  => emitShiftConstP w Unsigned True dst a0 c st1
                Nothing => emitShiftDynP w Unsigned True dst a0 a1 st1)
    (AluShrU, PSInt w Unsigned, [_, bNd], [a0, a1]) =>
      finish (case constInt64M ig bNd.nodeId of
                Just c  => emitShiftConstP w Unsigned False dst a0 c st1
                Nothing => emitShiftDynP w Unsigned False dst a0 a1 st1)
    (AluShlS, PSInt w Signed, [_, bNd], [a0, a1]) =>
      finish (case constInt64M ig bNd.nodeId of
                Just c  => emitShiftConstP w Signed True dst a0 c st1
                Nothing => emitShiftDynP w Signed True dst a0 a1 st1)
    (AluShrS, PSInt w Signed, [_, bNd], [a0, a1]) =>
      finish (case constInt64M ig bNd.nodeId of
                Just c  => emitShiftConstP w Signed False dst a0 c st1
                Nothing => emitShiftDynP w Signed False dst a0 a1 st1)
    (AluRotl, PSInt W8 s, [_, _], [a0, a1]) =>
      let (m0, s2) = maskSubWordP W8 s a0 st1
          (k,  s3) = r32 s2; (inv, s4) = r32 s3; (lo, s5) = r32 s4; (hi, s6) = r32 s5
          s7 = canonIntP W8 s dst
             $ op3 "or.b32" dst lo hi
             $ op3 "shr.u32" hi m0 inv
             $ op3 "shl.b32" lo m0 k
             $ op3 "sub.u32" inv "8" k
             $ op3 "and.b32" k a1 "7" s6
      in finish s7
    (AluRotl, PSInt W16 s, [_, _], [a0, a1]) =>
      let (m0, s2) = maskSubWordP W16 s a0 st1
          (k,  s3) = r32 s2; (inv, s4) = r32 s3; (lo, s5) = r32 s4; (hi, s6) = r32 s5
          s7 = canonIntP W16 s dst
             $ op3 "or.b32" dst lo hi
             $ op3 "shr.u32" hi m0 inv
             $ op3 "shl.b32" lo m0 k
             $ op3 "sub.u32" inv "16" k
             $ op3 "and.b32" k a1 "15" s6
      in finish s7
    (AluRotl, PSInt W32 _, [_, _], [a0, a1]) =>
      finish (insn ("shf.l.wrap.b32 " ++ dst ++ ", " ++ a0 ++ ", " ++ a0 ++ ", " ++ a1 ++ ";") st1)
    (AluRotl, PSInt W64 _, [_, _], [a0, a1]) =>
      let (k32, s2) = r32 st1; (k, s3) = r32 s2; (inv, s4) = r32 s3
          (lo,  s5) = r64 s4;  (hi, s6) = r64 s5
          s7 = op3 "or.b64" dst lo hi
             $ op3 "shr.b64" hi a0 inv
             $ op3 "shl.b64" lo a0 k
             $ op3 "sub.u32" inv "64" k
             $ op3 "and.b32" k k32 "63"
             $ op2 "cvt.u32.u64" k32 a1 s6
      in finish s7
    (AluMulHi, PSInt W64 s, [_, _], [a0, a1]) =>
      finish (op3 ("mul.hi" ++ ptxIntSuffix W64 s) dst a0 a1 st1)
    (AluMulHi, PSInt W32 s, [_, _], [a0, a1]) =>
      finish (op3 ("mul.hi" ++ ptxIntSuffix W32 s) dst a0 a1 st1)
    (AluMulHi, PSInt W16 s, [_, _], [a0, a1]) =>
      let (pr, s2) = r32 st1
          sfx = ptxIntSuffix W16 s
      in finish (canonIntP W16 s dst (op3 ("shr" ++ sfx) dst pr "16" (op3 ("mul.lo" ++ sfx) pr a0 a1 s2)))
    (AluMulHi, PSInt W8 s, [_, _], [a0, a1]) =>
      let (pr, s2) = r32 st1
          sfx = ptxIntSuffix W8 s
      in finish (canonIntP W8 s dst (op3 ("shr" ++ sfx) dst pr "8" (op3 ("mul.lo" ++ sfx) pr a0 a1 s2)))
    -- Binary float ops
    (AluFAdd, PSFloat ft, [_, _], [a0, a1]) =>
      finish (canonFloatP ft dst (op3 ("add.rn" ++ (if ft == PF64 then ".f64" else ".f32")) dst a0 a1 st1))
    (AluFSub, PSFloat ft, [_, _], [a0, a1]) =>
      finish (canonFloatP ft dst (op3 ("sub.rn" ++ (if ft == PF64 then ".f64" else ".f32")) dst a0 a1 st1))
    (AluFMul, PSFloat ft, [_, _], [a0, a1]) =>
      finish (canonFloatP ft dst (op3 ("mul.rn" ++ (if ft == PF64 then ".f64" else ".f32")) dst a0 a1 st1))
    (AluFDiv, PSFloat ft, [_, _], [a0, a1]) =>
      finish (canonFloatP ft dst (op3 ("div.rn" ++ (if ft == PF64 then ".f64" else ".f32")) dst a0 a1 st1))
    (AluFPow, PSFloat ft, [_, _], [a0, a1]) =>
      map (bindP nd.nodeId dst) $ emitSfuF32P nd aop ft dst (\d, s =>
        let (lg, s2) = rF32 s; (pr, s3) = rF32 s2
        in op2 "ex2.approx.ftz.f32" d pr (op3 "mul.rn.f32" pr a1 lg (op2 "lg2.approx.f32" lg a0 s3))) st1
    -- Comparisons (result is PSBool)
    (AluEq, PSBool, [s0, _], [a0, a1]) => do
      sc <- parsePtxScalarTy s0.ty
      case sc of
        PSBool =>
          let (t, s2) = rP st1
          in finish (op2 "not.pred" dst t (op3 "xor.pred" t a0 a1 s2))
        PSInt w _ =>
          finish (op3 ("setp.eq" ++ ptxBitSuffix w) dst a0 a1 st1)
        _ => Left ("invalid operand type for AluEq in PTX: " ++ show s0.ty)
    (AluNe, PSBool, [s0, _], [a0, a1]) => do
      sc <- parsePtxScalarTy s0.ty
      case sc of
        PSBool => finish (op3 "xor.pred" dst a0 a1 st1)
        PSInt w _ => finish (op3 ("setp.ne" ++ ptxBitSuffix w) dst a0 a1 st1)
        _ => Left ("invalid operand type for AluNe in PTX: " ++ show s0.ty)
    (AluSLt, PSBool, [s0, _], [a0, a1]) => do
      sc <- parsePtxScalarTy s0.ty
      case sc of
        PSInt w s =>
          let (x0, s2) = signExtSubWordP w s a0 st1
              (x1, s3) = signExtSubWordP w s a1 s2
          in finish (op3 ("setp.lt" ++ ptxIntSuffix w Signed) dst x0 x1 s3)
        _ => Left ("invalid operand type for AluSLt in PTX: " ++ show s0.ty)
    (AluSLe, PSBool, [s0, _], [a0, a1]) => do
      sc <- parsePtxScalarTy s0.ty
      case sc of
        PSInt w s =>
          let (x0, s2) = signExtSubWordP w s a0 st1
              (x1, s3) = signExtSubWordP w s a1 s2
          in finish (op3 ("setp.le" ++ ptxIntSuffix w Signed) dst x0 x1 s3)
        _ => Left ("invalid operand type for AluSLe in PTX: " ++ show s0.ty)
    (AluULt, PSBool, [s0, _], [a0, a1]) => do
      sc <- parsePtxScalarTy s0.ty
      case sc of
        PSInt w s =>
          let (x0, s2) = maskSubWordP w s a0 st1
              (x1, s3) = maskSubWordP w s a1 s2
          in finish (op3 ("setp.lo" ++ ptxIntSuffix w Unsigned) dst x0 x1 s3)
        _ => Left ("invalid operand type for AluULt in PTX: " ++ show s0.ty)
    (AluULe, PSBool, [s0, _], [a0, a1]) => do
      sc <- parsePtxScalarTy s0.ty
      case sc of
        PSInt w s =>
          let (x0, s2) = maskSubWordP w s a0 st1
              (x1, s3) = maskSubWordP w s a1 s2
          in finish (op3 ("setp.ls" ++ ptxIntSuffix w Unsigned) dst x0 x1 s3)
        _ => Left ("invalid operand type for AluULe in PTX: " ++ show s0.ty)
    (AluFEq, PSBool, [s0, _], [a0, a1]) => do
      sc <- parsePtxScalarTy s0.ty
      case sc of
        PSFloat ft => finish (op3 ("setp.eq" ++ (if ft == PF64 then ".f64" else ".f32")) dst a0 a1 st1)
        _ => Left ("invalid operand type for AluFEq in PTX: " ++ show s0.ty)
    (AluFNe, PSBool, [s0, _], [a0, a1]) => do
      sc <- parsePtxScalarTy s0.ty
      case sc of
        -- IEEE `!=` is unordered (True on NaN), matching `UOp.Eval` (`not (f64EqBits a b)`).
        PSFloat ft => finish (op3 ("setp.neu" ++ (if ft == PF64 then ".f64" else ".f32")) dst a0 a1 st1)
        _ => Left ("invalid operand type for AluFNe in PTX: " ++ show s0.ty)
    (AluFLt, PSBool, [s0, _], [a0, a1]) => do
      sc <- parsePtxScalarTy s0.ty
      case sc of
        PSFloat ft => finish (op3 ("setp.lt" ++ (if ft == PF64 then ".f64" else ".f32")) dst a0 a1 st1)
        _ => Left ("invalid operand type for AluFLt in PTX: " ++ show s0.ty)
    (AluFLe, PSBool, [s0, _], [a0, a1]) => do
      sc <- parsePtxScalarTy s0.ty
      case sc of
        PSFloat ft => finish (op3 ("setp.le" ++ (if ft == PF64 then ".f64" else ".f32")) dst a0 a1 st1)
        _ => Left ("invalid operand type for AluFLe in PTX: " ++ show s0.ty)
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
    _ => Left ("unsupported ALU op in PTX kernel: " ++ aluOpName aop)

public export
emitAluP : IndexedGraph -> UOpNode -> PtxState -> Either String PtxState
emitAluP ig nd st0 =
  case nd.arg of
    ArgAlu aop => do
      srcNodes <- lookupSrcNodesP ig nd.src
      let srcTys = map (.ty) srcNodes
      if length srcNodes /= aluArity aop || not (aluTypesOk aop srcTys nd.ty)
        then Left ("malformed/ill-typed ALU op '" ++ aluOpName aop ++ "' at v" ++ show nd.nodeId)
        else do
          resSc   <- parsePtxScalarTy nd.ty
          srcRegs <- lookupSrcRegsP st0 nd.src
          emitAluScalarP ig aop nd resSc srcNodes srcRegs st0
    _ => Left "malformed Alu payload in PTX"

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
emitCastScalarP CastFPToSI (PSFloat ft) (PSInt w Signed) dst s st1 =
  let sSfx = if ft == PF64 then ".f64" else ".f32"
      dSfx = ptxIntSuffix w Signed
  in Right (canonIntP w Signed dst (op2 ("cvt.rzi" ++ dSfx ++ sSfx) dst s st1))
emitCastScalarP CastFPToUI (PSFloat ft) (PSInt w Unsigned) dst s st1 =
  let sSfx = if ft == PF64 then ".f64" else ".f32"
      dSfx = ptxIntSuffix w Unsigned
  in Right (canonIntP w Unsigned dst (op2 ("cvt.rzi" ++ dSfx ++ sSfx) dst s st1))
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

recordArrayViewP : IndexedGraph -> UOpNode -> PtxState -> Either String PtxState
recordArrayViewP ig nd st =
  case nd.arg of
    ArgArrayView rk =>
      if length nd.src /= 2 + rk * 2 then Left "array_view operand count mismatch in PTX"
      else case nd.src of
        (base :: off :: rest) => do
          if isJust (SM.lookup base st.views)
            then Left ("nested OpArrayView is unsupported in PTX at v" ++ show nd.nodeId)
            else Right ()
          baseNd <- maybe (Left ("array_view missing base node v" ++ show base)) Right (findNodeM ig base)
          if not (isArrayTy baseNd.ty)
            then Left ("array_view base v" ++ show base ++ " is not an array")
            else Right ()
          _ <- parsePtxScalarTy (arrayElemTy baseNd.ty)
          baseReg <- lookupRegP st base
          let strides = take rk (drop rk rest)
          _ <- checkIntOperands ig st (off :: strides)
          let st1 = { views := SM.insert nd.nodeId (MkArrayViewInfo base off strides) st.views } st
          Right (bindP nd.nodeId baseReg st1)
        _ => Left "array_view missing base/offset in PTX"
    _ => Left "malformed array_view payload in PTX"
  where
    checkIntOperands : IndexedGraph -> PtxState -> List UOpId -> Either String ()
    checkIntOperands _ _ [] = Right ()
    checkIntOperands ig' s (u :: us) = do
      un <- maybe (Left ("array_view missing index/stride node v" ++ show u)) Right (findNodeM ig' u)
      sc <- parsePtxScalarTy un.ty
      case sc of
        PSInt _ _ => do
          _ <- lookupRegP s u
          checkIntOperands ig' s us
        _ => Left ("array_view offset/stride v" ++ show u ++ " must be an integer")

public export
emitPureNodeP : IndexedGraph -> UOpNode -> PtxState -> Either String PtxState
emitPureNodeP ig nd st0 =
  if isEmittedP st0 nd.nodeId then Right st0
  else case nd.op of
    OpConst =>
      case (nd.arg, nd.ty) of
        (ArgConst CUnit, TUnit) => Right (markUnitEmittedP nd.nodeId st0)
        (ArgConst (CBool b), TBool) =>
          let (dst, st1) = rP st0
              st2 = insn ("setp.ne.u32 " ++ dst ++ ", " ++ (if b then "1" else "0") ++ ", 0;") st1
          in Right (bindP nd.nodeId dst st2)
        (ArgConst (CBits w _ raw), TInt w' s) =>
          if w /= w' then Left ("OpConst width mismatch at v" ++ show nd.nodeId)
          else
            let (dst, st1) = allocS (ptxScalarRegClass (PSInt w s)) st0
                st2 = op2 (ptxIntMoveOpc w s raw) dst (ptxIntLit w s raw) st1
            in Right (bindP nd.nodeId dst st2)
        (ArgConst (CF64 bits), ty) => do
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
    OpAlu => emitAluP ig nd st0
    OpCast =>
      case (nd.src, nd.arg) of
        ([s0], ArgCast cop) => do
          srcNd <- maybe (Left ("cast missing source node v" ++ show s0)) Right (findNodeM ig s0)
          if not (castTypesOk cop srcNd.ty nd.ty)
            then Left ("ill-typed cast '" ++ castOpName cop ++ "' from " ++ show srcNd.ty ++ " to " ++ show nd.ty)
            else do
              srcSc <- parsePtxScalarTy srcNd.ty
              dstSc <- parsePtxScalarTy nd.ty
              sReg  <- lookupRegP st0 s0
              let (dst, st1) = allocS (ptxScalarRegClass dstSc) st0
              st2 <- emitCastScalarP cop srcSc dstSc dst sReg st1
              Right (bindP nd.nodeId dst st2)
        _ => Left "cast expects 1 operand and ArgCast in PTX"
    OpWhere =>
      case nd.src of
        [c, t, f] => do
          cNd <- maybe (Left ("where missing cond node v" ++ show c)) Right (findNodeM ig c)
          tNd <- maybe (Left ("where missing true node v" ++ show t)) Right (findNodeM ig t)
          fNd <- maybe (Left ("where missing false node v" ++ show f)) Right (findNodeM ig f)
          if cNd.ty /= TBool || tNd.ty /= nd.ty || fNd.ty /= nd.ty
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
    OpArrayView => recordArrayViewP ig nd st0
    OpArrayIndex =>
      case nd.src of
        (arrId :: ix0 :: restIx) => do
          arrNd <- maybe (Left ("array_index missing array node v" ++ show arrId)) Right (findNodeM ig arrId)
          if not (isArrayTy arrNd.ty) || arrayElemTy arrNd.ty /= nd.ty
            then Left ("array_index type mismatch at v" ++ show nd.nodeId)
            else do
              elSc <- parsePtxScalarTy nd.ty
              (addr, isSh, st1) <- emitIndexedAddrP ig arrId (ix0 :: restIx) elSc st0
              let (val, st2) = emitLoadScalarP elSc addr (if isSh then ".shared" else ".global") st1
              Right (bindP nd.nodeId val st2)
        _ => Left "array_index missing operands in PTX"
    _ => Left ("unsupported pure op in PTX kernel: " ++ opName nd.op)

public export
flushPureP : FnGraph -> IndexedGraph -> RegionId -> PtxState -> Either String PtxState
flushPureP fg ig rid = flushReadyPure fg.nodes rid ig (emitPureNodeP ig) (.emitted)
