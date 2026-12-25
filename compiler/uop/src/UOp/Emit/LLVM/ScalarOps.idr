-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Scalar expressions and ordered projections for the LLVM backend.
module UOp.Emit.LLVM.ScalarOps

import Data.Bits
import Data.List
import Data.Maybe
import Data.Nat
import Data.String
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.Op
import UOp.Typed
import UOp.Types
import UOp.Pass.Layout
import UOp.Pass.STTables
import UOp.Emit.LLVM.Types
import UOp.Emit.LLVM.Constants

%hide Prelude.(>>)
%default total

-- 1. Exact IEEE-754 Float Constant Formatting & Narrowing (RNE)

hexBits : Nat -> Bits64 -> String
hexBits nDigs x = pack (go nDigs [])
  where
    go : Nat -> List Char -> List Char
    go Z acc = acc
    go (S k) acc =
      let sh : Bits64 = cast (k * 4)
          nib : Bits8 = cast (prim__and_Bits64 (prim__shr_Bits64 x sh) 15)
      in go k (acc ++ [hexNibble nib])

-- Exact IEEE-754 binary64 -> (expBits, mantBits) round-to-nearest-even conversion
-- covering f32 (8, 23), f16 (5, 10), and bf16 (8, 7).
f64ToSmallFloat : (eb : Nat) -> (mb : Nat) -> Bits64 -> Bits64
f64ToSmallFloat eb mb bits =
  let shl : Bits64 -> Nat -> Bits64
      shl v s = prim__shl_Bits64 v (cast s)
      shr : Bits64 -> Nat -> Bits64
      shr v s = prim__shr_Bits64 v (cast s)
      sign   = shr bits 63
      e64    = prim__and_Bits64 (shr bits 52) 0x7FF
      m64    = prim__and_Bits64 bits 0xFFFFFFFFFFFFF
      tot    = eb + mb
      bias   = the Integer (cast (shl 1 (minus eb 1))) - 1
      maxExp = the Integer (cast (shl 1 eb)) - 1
      drop   = minus 52 mb
      sBit   = shl sign tot
      infVal = prim__or_Bits64 sBit (shl (cast maxExp) mb)
  in if e64 == 0x7FF then
       if m64 == 0 then infVal
       else prim__or_Bits64 infVal (prim__or_Bits64 (shl 1 (minus mb 1)) (shr m64 drop))
     else if e64 == 0 then sBit
     else
       let newExp = (the Integer (cast e64) - 1023) + bias
       in if newExp >= maxExp then infVal
          else if newExp > 0 then
            let mant = shr m64 drop
                rem  = prim__and_Bits64 m64 (shl 1 drop - 1)
                half = shl 1 (minus drop 1)
                up   = rem > half || (rem == half && prim__and_Bits64 mant 1 == 1)
                m1   = mant + (if up then 1 else 0)
            in if m1 >= shl 1 mb then
                 let e1 = newExp + 1
                 in if e1 >= maxExp then infVal else prim__or_Bits64 sBit (shl (cast e1) mb)
               else prim__or_Bits64 sBit (prim__or_Bits64 (shl (cast newExp) mb) m1)
          else
            let shift = the Nat (cast (1 - newExp))
            in if shift > S mb then sBit
               else
                 let sig  = prim__or_Bits64 (shl 1 52) m64
                     tsh  = drop + shift
                     mant = shr sig tsh
                     rem  = prim__and_Bits64 sig (shl 1 tsh - 1)
                     half = shl 1 (minus tsh 1)
                     up   = rem > half || (rem == half && prim__and_Bits64 mant 1 == 1)
                     m1   = mant + (if up then 1 else 0)
                 in prim__or_Bits64 sBit m1

public export emitFloatConst : Ty -> Bits64 -> LlvmVal
emitFloatConst TF64 bits = mkConst lF64 ("0x" ++ hexBits 16 bits)
emitFloatConst TF32 bits =
  let b32 = if prim__shr_Bits64 bits 32 /= 0 then f64ToSmallFloat 8 23 bits else prim__and_Bits64 bits 0xFFFFFFFF
  in mkConst lF32 ("bitcast (i32 " ++ show (cast {to = Integer} b32) ++ " to float)")
emitFloatConst TF16 bits =
  let b16 = if prim__shr_Bits64 bits 16 /= 0 then f64ToSmallFloat 5 10 bits else prim__and_Bits64 bits 0xFFFF
  in mkConst lF16 ("0xH" ++ hexBits 4 b16)
emitFloatConst TBF16 bits =
  let b16 = if prim__shr_Bits64 bits 16 /= 0 then f64ToSmallFloat 8 7 bits else prim__and_Bits64 bits 0xFFFF
  in mkConst lBF16 ("0xR" ++ hexBits 4 b16)
emitFloatConst _ bits = mkConst lF64 ("0x" ++ hexBits 16 bits)

-- 2. Min/Max, Total Shifts, and Euclidean Division

public export emitMinMax : EmitCtx s -> Bool -> Ty -> LlvmVal -> LlvmVal -> ST s LlvmVal
emitMinMax ctx isMin ty lhs rhs =
  let base = if isFloatTy ty then (if isMin then "minnum" else "maxnum")
             else case ty of
               TInt _ Signed => if isMin then "smin" else "smax"
               _             => if isMin then "umin" else "umax"
  in emitIntrinsic ctx ("llvm." ++ base ++ "." ++ llvmIntrSuffix lhs.ty) lhs.ty [lhs, rhs]

emitTotalShift : EmitCtx s -> LlvmVal -> LlvmVal -> Bool -> Bool -> ST s LlvmVal
emitTotalShift ctx a places left isSigned = do
  let bw = fromMaybe 64 (llvmIntBits a.ty)
      bwM1 = minus bw 1
  huge <- emitICmp ctx "uge" places (mkConstInt bw (cast bw))
  masked <- emitBinOp ctx "and" places (mkConstInt bw (cast bwM1))
  bigVal <- ifST (not left && isSigned)
              (emitBinOp ctx "ashr" a (mkConstInt bw (cast bwM1)))
              (pure (mkConstInt bw 0))
  sh <- emitBinOp ctx (if left then "shl" else if isSigned then "ashr" else "lshr") a masked
  emitSelect ctx huge bigVal sh

emitEuclid : EmitCtx s -> LlvmVal -> LlvmVal -> Bool -> ST s LlvmVal
emitEuclid ctx a bVal isMod = do
  let bw = fromMaybe 64 (llvmIntBits a.ty)
      zero = mkConstInt bw 0
      one  = mkConstInt bw 1
      intMin = mkConstInt bw (negate (pow2Nat (minus bw 1)))
  eqMin <- emitICmp ctx "eq" a intMin
  eqNeg1 <- emitICmp ctx "eq" bVal (mkConstInt bw (-1))
  ovf <- emitBinOp ctx "and" eqMin eqNeg1
  safeDiv <- emitSelect ctx ovf one bVal
  q <- emitBinOp ctx "sdiv" a safeDiv
  r <- emitBinOp ctx "srem" a safeDiv
  negRem <- emitICmp ctx "slt" r zero
  posDiv <- emitICmp ctx "sgt" safeDiv zero
  let base = if isMod then r else q
      step = if isMod then safeDiv else one
  added <- emitBinOp ctx "add" base step
  subbed <- emitBinOp ctx "sub" base step
  adj <- emitSelect ctx posDiv (if isMod then added else subbed) (if isMod then subbed else added)
  emitSelect ctx negRem adj base

-- 3. Const, Alu, Cast, Field, Tag, ArrayIndex, ArrayView

emitConst : EmitCtx s -> UOpNode -> ConstVal -> ST s LlvmVal
emitConst ctx nd cv = case cv of
  CUnit         => pure unitVal
  CBool b       => pure (boolVal b)
  CBits _ _ n   => case llvmTy ctx.mod.layouts nd.ty of
    LInt bw => pure (makeMaskedIntConst bw n)
    _       => pure unitVal
  CF64 bits     => pure (emitFloatConst nd.ty bits)
  CChar c       => pure (ci32 (cast (ord c)))
  CFin b v      => pure (mkConstInt (widthBits (finBoundWidth b)) (cast v))
  CBig n        => emitBigIntConst ctx.mod n
  CStr s        => internStrConstant ctx.mod s
  CAtom sid cid => emitAtomConstant ctx nd.nodeId sid cid

lookupSrcTy : FnCtx s -> List UOpId -> ST s (Maybe Ty)
lookupSrcTy fc (s0 :: _) = lookupValueTy fc s0
lookupSrcTy _  []        = pure Nothing

public export
emitBigEq : EmitCtx s -> LlvmVal -> LlvmVal -> ST s LlvmVal
emitBigEq ctx va vb = do
  eqBB <- getInsertBlock ctx
  chkBB <- mkBB ctx "bigeq.chk"
  slowBB <- mkBB ctx "bigeq.slow"
  doneBB <- mkBB ctx "bigeq.done"
  same <- emitICmp ctx "eq" va vb
  emitCondBr ctx same doneBB chkBB
  setInsertPoint ctx chkBB
  orV <- emitBinOp ctx "or" va vb
  low <- emitBinOp ctx "and" orV (ci64 1)
  hasSmall <- emitICmp ctx "ne" low (ci64 0)
  emitCondBr ctx hasSmall doneBB slowBB
  setInsertPoint ctx slowBB
  cmpFn <- declRt ctx.mod "idris_rt_big_cmp" lI32 [lI64, lI64] EffReadOnly False False False
  c32 <- emitCall ctx CCC lI32 cmpFn [va, vb]
  slowRes <- emitICmp ctx "eq" c32 (ci32 0)
  slowEndBB <- getInsertBlock ctx
  emitBr ctx doneBB
  setInsertPoint ctx doneBB
  (resPhi, resVal) <- createPhi ctx lI1 "bigeq.r"
  addPhiIncoming resPhi (boolVal True) eqBB
  addPhiIncoming resPhi (boolVal False) chkBB
  addPhiIncoming resPhi slowRes slowEndBB
  pure resVal

-- Every op names the operands it takes, so only their number can be wrong.
data Lowering : Type -> Type where
  Unary   : (LlvmVal -> ST s LlvmVal) -> Lowering s
  Binary  : (LlvmVal -> LlvmVal -> ST s LlvmVal) -> Lowering s
  Ternary : (LlvmVal -> LlvmVal -> LlvmVal -> ST s LlvmVal) -> Lowering s

emitAlu : FnCtx s -> UOpNode -> AluOp -> List LlvmVal -> ST s LlvmVal
emitAlu fc nd aluOp srcs = case (lowering aluOp, srcs) of
  (Unary f, [a]) => f a
  (Binary f, [a, b]) => f a b
  (Ternary f, [a, b, c]) => f a b c
  _ => failEmitVal ctx (malformed nd)
  where
    ctx : EmitCtx s
    ctx = fc.emit
    bits : LlvmVal -> Nat
    bits v = fromMaybe 64 (llvmIntBits v.ty)
    intrinsic : String -> LlvmVal -> List LlvmVal -> ST s LlvmVal
    intrinsic name v = emitIntrinsic ctx ("llvm." ++ name ++ "." ++ llvmIntrSuffix v.ty) v.ty
    math : String -> Lowering s
    math name = Unary (\a => intrinsic name a [a])
    binary : String -> Lowering s
    binary = Binary . emitBinOp ctx
    -- A comparison of a big-integer comparison with zero was already emitted as equality.
    equality : Bool -> LlvmVal -> LlvmVal -> ST s LlvmVal
    equality same a b = do
      known <- case (nd.src, a.kind, b.kind) of
        ([u, _], _, VKConstInt 0) => lookupNatMap fc.bigCmpEqRes u
        ([_, u], VKConstInt 0, _) => lookupNatMap fc.bigCmpEqRes u
        _ => pure Nothing
      case known of
        Just eq => if same then pure eq else emitBinOp ctx "xor" eq (boolVal True)
        Nothing => emitICmp ctx (if same then "eq" else "ne") a b
    emitSignedShift : EmitCtx s -> Bool -> LlvmVal -> LlvmVal -> ST s LlvmVal
    emitSignedShift ctx isLeft s0 s1 = do
      let bw = fromMaybe 64 (llvmIntBits s1.ty); zero = mkConstInt bw 0
      turned <- emitICmp ctx "slt" s1 zero; neg1 <- emitBinOp ctx "sub" zero s1; places <- emitSelect ctx turned neg1 s1
      l <- emitTotalShift ctx s0 places True True; r <- emitTotalShift ctx s0 places False True
      emitSelect ctx turned (if isLeft then r else l) (if isLeft then l else r)
    emitLop3 : EmitCtx s -> Bits8 -> LlvmVal -> LlvmVal -> LlvmVal -> ST s LlvmVal
    emitLop3 ctx imm a b c = do
      let bw = fromMaybe 32 (llvmIntBits a.ty)
      ifST (imm == 0) (pure (mkConstInt bw 0)) $
        ifST (imm == 0xFF) (pure (mkConstInt bw (-1))) $ do
          let ones = mkConstInt bw (-1)
          na <- emitBinOp ctx "xor" a ones
          nb <- emitBinOp ctx "xor" b ones
          nc <- emitBinOp ctx "xor" c ones
          let addTerm : Bits8 -> LlvmVal -> LlvmVal -> LlvmVal -> Maybe LlvmVal -> ST s (Maybe LlvmVal)
              addTerm bit x y z acc =
                ifST ((imm .&. bit) == 0) (pure acc) $ do
                  xy <- emitBinOp ctx "and" x y
                  t  <- emitBinOp ctx "and" xy z
                  case acc of
                    Nothing => pure (Just t)
                    Just pr => map Just (emitBinOp ctx "or" pr t)
          m0 <- addTerm 0x01 na nb nc Nothing
          m1 <- addTerm 0x02 na nb c  m0
          m2 <- addTerm 0x04 na b  nc m1
          m3 <- addTerm 0x08 na b  c  m2
          m4 <- addTerm 0x10 a  nb nc m3
          m5 <- addTerm 0x20 a  nb c  m4
          m6 <- addTerm 0x40 a  b  nc m5
          m7 <- addTerm 0x80 a  b  c  m6
          pure (fromMaybe (mkConstInt bw 0) m7)
    emitMulHi : EmitCtx s -> Ty -> LlvmVal -> LlvmVal -> ST s LlvmVal
    emitMulHi ctx resTy s0 s1 = do
      let bw = fromMaybe 64 (llvmIntBits s0.ty)
          wTy = LInt (bw + bw)
          extOp = case resTy of TInt _ Signed => "sext"; _ => "zext"
      w0 <- emitCastInst ctx extOp s0 wTy
      w1 <- emitCastInst ctx extOp s1 wTy
      pr <- emitBinOp ctx "mul" w0 w1
      hi <- emitBinOp ctx "lshr" pr (mkConstInt (bw + bw) (cast bw))
      emitCastInst ctx "trunc" hi s0.ty
    emitPrmt : EmitCtx s -> LlvmVal -> LlvmVal -> LlvmVal -> ST s LlvmVal
    emitPrmt ctx a b sel = do
      za <- emitCastInst ctx "zext" a lI64
      zb <- emitCastInst ctx "zext" b lI64
      zbS <- emitBinOp ctx "shl" zb (ci64 32)
      src64 <- emitBinOp ctx "or" za zbS
      let pickByte : Nat -> ST s LlvmVal
          pickByte sh = do
            sSh  <- ifST (sh == 0) (pure sel) (emitBinOp ctx "lshr" sel (ci32 sh))
            idx  <- emitBinOp ctx "and" sSh (ci32 7)
            idx6 <- emitCastInst ctx "zext" idx lI64
            bSh  <- emitBinOp ctx "shl" idx6 (ci64 3)
            raw6 <- emitBinOp ctx "lshr" src64 bSh
            raw8 <- emitCastInst ctx "trunc" raw6 lI8
            sgnB <- emitBinOp ctx "and" sSh (ci32 8)
            isS  <- emitICmp ctx "ne" sgnB (ci32 0)
            sExt <- emitBinOp ctx "ashr" raw8 (mkConstInt 8 7)
            bOut <- emitSelect ctx isS sExt raw8
            emitCastInst ctx "zext" bOut lI32
      p0 <- pickByte 0
      p1 <- pickByte 4; p1s <- emitBinOp ctx "shl" p1 (ci32 8)
      p2 <- pickByte 8; p2s <- emitBinOp ctx "shl" p2 (ci32 16)
      p3 <- pickByte 12; p3s <- emitBinOp ctx "shl" p3 (ci32 24)
      o01 <- emitBinOp ctx "or" p0 p1s
      o23 <- emitBinOp ctx "or" p2s p3s
      emitBinOp ctx "or" o01 o23
    fmtZipMask : Nat -> Nat -> Nat -> String
    fmtZipMask n startOff k =
      let pairs = go startOff k
      in "<" ++ show n ++ " x i32> <" ++ joinBy ", " (map (\i => "i32 " ++ show i) (take n pairs)) ++ ">"
      where
        go : Nat -> Nat -> List Nat
        go _ Z     = []
        go i (S m) = i :: (i + n) :: go (S i) m
    lut4 : LlvmVal -> LlvmVal -> ST s LlvmVal
    lut4 ix table = do
      let bw = bits table
      nib <- emitCastInst ctx "zext" ix (LInt bw)
      msk <- emitBinOp ctx "and" nib (mkConstInt bw 15)
      sh  <- emitBinOp ctx "shl" msk (mkConstInt bw 2)
      shifted <- emitBinOp ctx "lshr" table sh
      emitCastInst ctx "trunc" shifted (llvmTy ctx.mod.layouts nd.ty)
    splat : LlvmVal -> ST s LlvmVal
    splat a = do
      let vTy@(LVec n _) = llvmTy ctx.mod.layouts nd.ty | _ => failEmitVal ctx (malformed nd)
      r0 <- freshReg ctx "splat.ins"
      emitLine ctx (r0 ++ " = insertelement " ++ showLlvmTy vTy ++ " poison, " ++ showTypedVal a ++ ", i32 0")
      r1 <- freshReg ctx "splat"
      emitLine ctx (r1 ++ " = shufflevector " ++ showLlvmTy vTy ++ " " ++ r0 ++ ", " ++ showLlvmTy vTy ++ " poison, <" ++ show n ++ " x i32> zeroinitializer")
      pure (mkReg vTy r1)
    zip : String -> (Nat -> Nat) -> LlvmVal -> LlvmVal -> ST s LlvmVal
    zip tag start a b = do
      let LVec n _ = a.ty | _ => failEmitVal ctx (malformed nd)
      r <- freshReg ctx tag
      emitLine ctx (r ++ " = shufflevector " ++ showTypedVal a ++ ", " ++ showTypedVal b ++ ", " ++ fmtZipMask n (start n) n)
      pure (mkReg a.ty r)
    lowering : AluOp -> Lowering s
    lowering AluSqrt = math "sqrt"
    lowering AluSin = math "sin"
    lowering AluCos = math "cos"
    lowering AluTan = math "tan"
    lowering AluASin = math "asin"
    lowering AluACos = math "acos"
    lowering AluATan = math "atan"
    lowering AluExp = math "exp"
    lowering AluLog = math "log"
    lowering AluFloor = math "floor"
    lowering AluCeil = math "ceil"
    lowering AluPopcnt = math "ctpop"
    lowering AluExp2 = math "exp2"
    lowering AluLog2 = math "log2"
    lowering AluNeg = Unary (\a => emitBinOp ctx "sub" (mkConstInt (bits a) 0) a)
    lowering AluBitNot = Unary (\a => emitBinOp ctx "xor" a (mkConstInt (bits a) (-1)))
    lowering AluNot = Unary (\a => emitBinOp ctx "xor" a (boolVal True))
    lowering AluFNeg = Unary (\a => do
      r <- freshReg ctx "fneg"
      emitLine ctx (r ++ " = fneg " ++ showLlvmTy a.ty ++ " " ++ a.repr)
      pure (mkReg a.ty r))
    lowering AluRecip = Unary (\a => emitBinOp ctx "fdiv" (mkConst a.ty "1.0") a)
    lowering AluRsqrt = Unary (\a => intrinsic "sqrt" a [a] >>= emitBinOp ctx "fdiv" (mkConst a.ty "1.0"))
    lowering AluClz = Unary (\a => intrinsic "ctlz" a [a, boolVal False])
    lowering AluCtz = Unary (\a => intrinsic "cttz" a [a, boolVal False])
    lowering AluBswap = Unary (\a => ifST (a.ty == lI8) (pure a) (intrinsic "bswap" a [a]))
    lowering AluSplat = Unary splat
    lowering AluAdd = binary "add"
    lowering AluSub = binary "sub"
    lowering AluMul = binary "mul"
    lowering AluUDiv = binary "udiv"
    lowering AluURem = binary "urem"
    lowering AluFAdd = binary "fadd"
    lowering AluFSub = binary "fsub"
    lowering AluFMul = binary "fmul"
    lowering AluFDiv = binary "fdiv"
    lowering AluAnd = binary "and"
    lowering AluOr = binary "or"
    lowering AluXor = binary "xor"
    lowering AluEq = Binary (equality True)
    lowering AluNe = Binary (equality False)
    lowering AluSLt = Binary (emitICmp ctx "slt")
    lowering AluSLe = Binary (emitICmp ctx "sle")
    lowering AluULt = Binary (emitICmp ctx "ult")
    lowering AluULe = Binary (emitICmp ctx "ule")
    lowering AluFEq = Binary (emitFCmp ctx "oeq")
    lowering AluFNe = Binary (emitFCmp ctx "une")
    lowering AluFLt = Binary (emitFCmp ctx "olt")
    lowering AluFLe = Binary (emitFCmp ctx "ole")
    lowering AluEuclidDiv = Binary (\a, b => emitEuclid ctx a b False)
    lowering AluEuclidMod = Binary (\a, b => emitEuclid ctx a b True)
    lowering AluFPow = Binary (\a, b => intrinsic "pow" a [a, b])
    lowering AluShlU = Binary (\a, b => emitTotalShift ctx a b True False)
    lowering AluShrU = Binary (\a, b => emitTotalShift ctx a b False False)
    lowering AluShlS = Binary (emitSignedShift ctx True)
    lowering AluShrS = Binary (emitSignedShift ctx False)
    lowering AluMin = Binary (emitMinMax ctx True nd.ty)
    lowering AluMax = Binary (emitMinMax ctx False nd.ty)
    lowering AluRotl = Binary (\a, b => intrinsic "fshl" a [a, a, b])
    lowering AluMulHi = Binary (emitMulHi ctx nd.ty)
    lowering AluLut4 = Binary lut4
    lowering AluExtract = Binary (\a, b => do
      r <- freshReg ctx "vext"
      emitLine ctx (r ++ " = extractelement " ++ showTypedVal a ++ ", " ++ showTypedVal b)
      pure (mkReg (llvmTy ctx.mod.layouts nd.ty) r))
    lowering AluZipLo = Binary (zip "ziplo" (const 0))
    lowering AluZipHi = Binary (zip "ziphi" (\n => divNatNZ n 2 ItIsSucc))
    lowering AluFma = Ternary (\a, b, c => intrinsic "fma" a [a, b, c])
    lowering (AluLop3 imm) = Ternary (emitLop3 ctx imm)
    lowering AluPrmt = Ternary (emitPrmt ctx)
    lowering AluInsert = Ternary (\a, b, c => do
      r <- freshReg ctx "vins"
      emitLine ctx (r ++ " = insertelement " ++ showTypedVal a ++ ", " ++ showTypedVal b ++ ", " ++ showTypedVal c)
      pure (mkReg a.ty r))

emitCast : FnCtx s -> UOpNode -> CastOp -> LlvmVal -> ST s LlvmVal
emitCast fc nd castOp srcVal = do
  let ctx = fc.emit
      dst = llvmTy ctx.mod.layouts nd.ty
  Just srcTy <- lookupSrcTy fc nd.src | Nothing => failEmitVal ctx (malformed nd)
  case castOp of
    CastZExt    => emitCastInst ctx "zext" srcVal dst
    CastSExt    => emitCastInst ctx "sext" srcVal dst
    CastTrunc   => emitCastInst ctx "trunc" srcVal dst
    CastSIToFP  => emitCastInst ctx "sitofp" srcVal dst
    CastUIToFP  => emitCastInst ctx "uitofp" srcVal dst
    CastBitcast => emitCastInst ctx "bitcast" srcVal dst
    CastFPToSI  => emitFPToInt ctx srcVal dst
    CastFPToUI  => emitFPToInt ctx srcVal dst
    CastNumWiden =>
      ifST (nd.ty == TBig)
        (do let s = case srcTy of TInt _ Signed => True; _ => False
            w64 <- emitCastInst ctx (if s then "sext" else "zext") srcVal lI64
            fn <- declRt ctx.mod (if s then "idris_rt_big_from_int_s" else "idris_rt_big_from_int_u") lI64 [lI64] EffDefault False False False
            emitCall ctx CCC lI64 fn [w64])
        (emitCastInst ctx "fpext" srcVal dst)
    CastNumNarrow => case (srcTy, nd.ty) of
      (TInt _ sign, TChar) => do
        -- Check before truncating. A negative integer sign-extends above
        -- the unsigned limit, as does any nonzero discarded high word.
        x <- emitCastInst ctx (if sign == Signed then "sext" else "zext") srcVal lI64
        inRange <- emitICmp ctx "ult" x (mkConstInt 64 unicodeLimit)
        delta <- emitBinOp ctx "sub" x (mkConstInt 64 surrogateStart)
        scalar <- emitICmp ctx "uge" delta (mkConstInt 64 (surrogateEnd - surrogateStart))
        ok <- emitBinOp ctx "and" inRange scalar
        raw <- emitCastInst ctx "trunc" x dst
        emitSelect ctx ok raw (ci32 0)
      (TBig, _) => do
        fn <- declRt ctx.mod "idris_rt_big_to_int" lI64 [lI64] EffReadOnly False False False
        v64 <- emitCall ctx CCC lI64 fn [srcVal]
        emitCastInst ctx "trunc" v64 dst
      _ => emitCastInst ctx "fptrunc" srcVal dst
  where
    -- Conversion truncates, then wraps. LLVM's fptosi and fptoui are
    -- undefined outside the range of the destination, even for finite inputs.
    emitFPToInt : EmitCtx s -> LlvmVal -> LlvmTy -> ST s LlvmVal
    emitFPToInt ctx sv d = do
      fn <- declRt ctx.mod "idris_rt_to_int" lI64 [lF64] EffNone False False False
      v64 <- emitCall ctx CCC lI64 fn [sv]
      emitCastInst ctx "trunc" v64 d

findInlineSlotPos : Nat -> Nat -> List (Nat, Ty) -> Maybe Nat
findInlineSlotPos _ _ [] = Nothing
findInlineSlotPos target pos ((li, _) :: rest) =
  if li == target then Just pos else findInlineSlotPos target (S pos) rest

findBitSlot : Nat -> List (Nat, Ty, Nat, Nat) -> Maybe (Nat, Nat)
findBitSlot _ [] = Nothing
findBitSlot target ((li, _, off, fbw) :: rest) =
  if li == target then Just (off, fbw) else findBitSlot target rest

public export emitField : EmitCtx s -> UOpNode -> (sid, cid, fidx : Nat) -> LlvmVal -> ST s LlvmVal
emitField ctx nd sid cid fidx cell =
    case findSum sid ctx.mod.layouts of
      Nothing => failEmitVal ctx (ErrOpenType (TSum sid))
      Just si => case si.repr of
        SLNullPtrOption _ payCid pIdx _ =>
          if cid == payCid && fidx == pIdx then pure cell else pure unitVal
        SLScalarNiche _ payCid pIdx _ _ _ =>
          if cid == payCid && fidx == pIdx
            then emitCastInst ctx "trunc" cell (llvmTy ctx.mod.layouts nd.ty)
            else pure unitVal
        SLScalarEither _ idx0 hi0 _ idx1 pw _ =>
          if cid == 0 && fidx == idx0 then
            emitCastInst ctx "trunc" cell (llvmTy ctx.mod.layouts nd.ty)
          else if cid == 1 && fidx == idx1 then do
            unshifted <- emitBinOpFlags ctx "sub" "nuw" cell (mkConstInt (widthBits pw) hi0)
            emitCastInst ctx "trunc" unshifted (llvmTy ctx.mod.layouts nd.ty)
          else pure unitVal
        SLBitPacked slots pw _ =>
          case findBitSlot fidx slots of
            Just (off, fbw) => do
              let bw    = widthBits pw
                  dstTy = llvmTy ctx.mod.layouts nd.ty
              shifted <- if off == 0 then pure cell
                         else emitBinOp ctx "lshr" cell (mkConstInt bw (cast off))
              let needMask = off + fbw < bw && not (fbw == 1 && dstTy == lI1)
              masked  <- if needMask
                           then emitBinOp ctx "and" shifted (mkConstInt bw (pow2Nat fbw - 1))
                           else pure shifted
              emitCastInst ctx "trunc" masked dstTy
            Nothing => pure unitVal
        SLInlineProd slots _ =>
          case findInlineSlotPos fidx 0 slots of
            Just pos => emitExtractValue ctx cell pos (llvmTy ctx.mod.layouts nd.ty)
            Nothing  => pure unitVal
        SLInlineOption _ payCid slots _ =>
          if cid == payCid then
            case findInlineSlotPos fidx 0 slots of
              Just pos => emitExtractValue ctx cell (S pos) (llvmTy ctx.mod.layouts nd.ty)
              Nothing  => pure unitVal
          else pure unitVal
        SLInlineEither _ idx0 _ idx1 _ =>
          let want = if cid == 0 then idx0 else idx1 in
          if fidx == want
            then emitExtractValue ctx cell 1 (llvmTy ctx.mod.layouts nd.ty)
            else pure unitVal
        _ => case findCtor cid si >>= findLogicalField fidx of
          Nothing => failEmitVal ctx (malformed nd)
          Just slot =>
            ifST (slot.byteSize == 0)
              (pure unitVal)
              (loadDecorated ctx (llvmTy ctx.mod.layouts nd.ty) nd.ty cell slot.byteOffset (max (alignBytes slot.align) 1) True True)

public export emitTag : FnCtx s -> UOpNode -> LlvmVal -> ST s LlvmVal
emitTag fc nd cell = do
  let ctx = fc.emit
  mst <- lookupSrcTy fc nd.src
  case mst of
    Just (TSum sid) => do
      case findSum sid ctx.mod.layouts of
        Nothing => failEmitVal ctx (ErrOpenType (TSum sid))
        Just si => case si.repr of
          SLZeroWord => pure (ci32 0)
          SLSingle => pure (ci32 0)
          SLInlineProd _ _ => pure (ci32 0)
          SLBitPacked _ _ _ => pure (ci32 0)
          SLPureEnum _ => emitCastInst ctx "zext" cell lI32
          SLNullPtrOption atomCid payCid _ pty => do
            isNil <- emitICmp ctx "eq" cell (nullOptionVal pty)
            emitSelect ctx isNil (ci32 atomCid) (ci32 payCid)
          SLScalarNiche atomCid payCid _ _ nw hi => do
            isAtom <- emitICmp ctx "eq" cell (mkConstInt (widthBits nw) hi)
            emitSelect ctx isAtom (ci32 atomCid) (ci32 payCid)
          SLScalarEither _ _ hi0 _ _ pw _ => do
            isRight <- emitICmp ctx "uge" cell (mkConstInt (widthBits pw) hi0)
            emitCastInst ctx "zext" isRight lI32
          SLInlineOption atomCid payCid _ _ => do
            tag8 <- emitExtractValue ctx cell 0 lI8
            ifST (atomCid == 0 && payCid == 1)
              (emitCastInst ctx "zext" tag8 lI32)
              (do isAtom <- emitICmp ctx "eq" tag8 (mkConstInt 8 0)
                  emitSelect ctx isAtom (ci32 atomCid) (ci32 payCid))
          SLInlineEither _ _ _ _ _ => do
            tag8 <- emitExtractValue ctx cell 0 lI8
            emitCastInst ctx "zext" tag8 lI32
          SLPtrNiche payload atoms => do
            let limit = atomLimit payload atoms
            ifST (limit == 1)
              (do isNil <- emitICmp ctx "eq" cell nullPtr
                  emitSelect ctx isNil (ci32 0) (ci32 payload))
              (do word <- emitCastInst ctx "ptrtoint" cell lI64
                  low <- emitICmp ctx "ult" word (ci64 limit)
                  tag <- emitCastInst ctx "trunc" word lI32
                  emitSelect ctx low tag (ci32 payload))
          SLTagged => loadCtorTag ctx cell si
    other => failEmitVal ctx (ErrTypeMismatch nd.nodeId (TCRInvalidTag (toList other)))

-- Descriptors stay in the lexical graph. No interior pointer can be
-- mistaken for the owner of the backing storage by a call or release.
public export
emitArrayView : FnCtx s -> UOpNode -> ST s ()
emitArrayView fc nd = do
  let views = fc.emit.mod.scratch.views
  Just view <- pure (viewLayout nd) | Nothing => recordError fc.emit.mod (malformed nd)
  parent <- lookupNatMap views view.base
  insertNatMap views nd.nodeId (attachParent view parent)

insideAxis : EmitCtx s -> LlvmVal -> LlvmVal -> ST s LlvmVal
insideAxis ctx ix extent = do
  lo <- emitICmp ctx "sge" ix (ci64 0)
  hi <- emitICmp ctx "slt" ix extent
  emitBinOp ctx "and" lo hi

-- Each product has magnitude at most 2^126. Even a full machine word
-- of products plus signed origins fits i192. Narrow only after checking
-- the final address, since opposing strides can cancel.
viewIndex : EmitCtx s -> UOpNode -> (UOpId -> ST s LlvmVal) -> (LlvmVal -> ST s ()) ->
            LlvmVal -> StridedView -> List UOpId -> ST s LlvmVal
viewIndex ctx nd get require count view indices = do
  Right (_, origins, axes) <- pure (viewIndexAxes view indices)
    | Left _ => failEmitVal ctx (malformed nd)
  origin <- addOrigins (mkConstInt 192 0) origins
  (ix, ok) <- project origin (mkConstInt 1 1) axes
  cap <- emitCastInst ctx "zext" count (LInt 192)
  fits <- emitICmp ctx "ult" ix cap
  valid <- emitBinOp ctx "and" ok fits
  require valid
  emitCastInst ctx "trunc" ix lI64
  where
    wide : UOpId -> ST s LlvmVal
    wide id = do v <- get id; emitCastInst ctx "sext" v (LInt 192)
    addOrigins : LlvmVal -> List UOpId -> ST s LlvmVal
    addOrigins a [] = pure a
    addOrigins a (x :: xs) = do
      v <- wide x
      next <- emitBinOp ctx "add" a v
      addOrigins next xs
    project : LlvmVal -> LlvmVal -> List (UOpId, UOpId, UOpId) -> ST s (LlvmVal, LlvmVal)
    project a ok [] = pure (a, ok)
    project a ok ((i, e, stride) :: rest) = do
      x <- get i
      limit <- get e
      inside <- insideAxis ctx x limit
      valid <- emitBinOp ctx "and" ok inside
      k <- emitCastInst ctx "sext" x (LInt 192)
      st <- wide stride
      step <- emitBinOp ctx "mul" k st
      next <- emitBinOp ctx "add" a step
      project next valid rest

-- Row-major flattening is exact on the successful path because the
-- complete product was checked at construction. Arithmetic before the
-- branch uses wrapping operations, so an invalid index cannot poison it.
denseIndex : EmitCtx s -> (UOpId -> ST s LlvmVal) -> (LlvmVal -> ST s ()) ->
             LlvmVal -> LlvmVal -> List UOpId -> ST s LlvmVal
denseIndex ctx get require cell count [] = pure (ci64 0)
denseIndex ctx get require cell count [i] = do
  x <- get i
  ok <- emitICmp ctx "ult" x count
  require ok
  pure x
denseIndex ctx get require cell count xs = do
  nonempty <- emitICmp ctx "ne" count (ci64 0)
  flatten 0 (ci64 0) nonempty xs
  where
    flatten : Nat -> LlvmVal -> LlvmVal -> List UOpId -> ST s LlvmVal
    flatten _ n ok [] = do require ok; pure n
    flatten d n ok (i :: is) = do
      x <- get i
      e <- loadInv ctx lI64 cell (extentOffset d) 8
      inside <- insideAxis ctx x e
      valid <- emitBinOp ctx "and" ok inside
      scaled <- emitBinOp ctx "mul" n e
      next <- emitBinOp ctx "add" scaled x
      flatten (S d) next valid is

public export
emitArrayIndex : FnCtx s -> UOpNode -> (UOpId -> ST s LlvmVal) -> (LlvmVal -> ST s ()) -> ST s LlvmVal
emitArrayIndex fc nd get require = do
  let ctx = fc.emit
      lays = ctx.mod.layouts
  buf :: indices <- pure nd.src | [] => failEmitVal ctx (malformed nd)
  view <- lookupNatMap ctx.mod.scratch.views buf
  let raw = maybe buf (.base) view
  Just arrTy <- lookupValueTy fc raw | Nothing => failEmitVal ctx (ErrMissingNode raw)
  cell <- get raw
  count <- loadInv ctx lI64 cell cellHeaderBytes wordBytes
  i <- case view of
    Nothing => denseIndex ctx get require cell count indices
    Just v => viewIndex ctx nd get require count v indices
  let slot = slotLayout lays nd.ty
  ep <- emitElemPtr ctx cell i slot (arrayHeaderBytes arrTy)
  loadDecorated ctx (llvmTy lays nd.ty) nd.ty ep 0 (slotAlign slot) False False

public export
emitScalar : FnCtx s -> UOpNode -> List LlvmVal -> ST s LlvmVal
emitScalar fc nd srcs = let ctx = fc.emit in case (nd.instr, srcs) of
  (InstConst cv, _) => emitConst ctx nd cv
  (InstAlu aluOp, _) => emitAlu fc nd aluOp srcs
  (InstCast castOp, [a]) => emitCast fc nd castOp a
  (InstWhere, [c, t, f]) => emitSelect ctx c t f
  _ => failEmitVal ctx (malformed nd)
