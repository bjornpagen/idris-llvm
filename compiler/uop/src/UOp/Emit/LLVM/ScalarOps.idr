-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pure op LLVM 24 lowering in flat `Linear.ST`: Const, Alu, Cast, Where,
||| Field, Tag, ArrayIndex, ArrayView, and exact IEEE-754 float formatting.
module UOp.Emit.LLVM.ScalarOps

import Data.Bits
import Data.List
import Data.Maybe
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

pow2Nat : Nat -> Integer
pow2Nat Z = 1
pow2Nat (S k) = 2 * pow2Nat k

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

public export emitConst : EmitCtx s -> UOpNode -> ST s LlvmVal
emitConst ctx nd = case nd.arg of
  ArgConst cv => case cv of
    CUnit         => pure unitVal
    CBool b       => pure (boolVal b)
    CBits _ _ n   => case llvmTy ctx.mod.layouts nd.ty of
      LInt bw => pure (makeMaskedIntConst bw n)
      _       => pure unitVal
    CF64 bits     => pure (emitFloatConst nd.ty bits)
    CChar c       => pure (ci32 (cast (ord c)))
    CBig n        => emitBigIntConst ctx.mod n
    CStr s        => internStrConstant ctx.mod s
    CAtom sid cid => emitAtomConstant ctx.mod sid cid
    CEmptyBuilder => pure (mkConst lBuilderTy "zeroinitializer")
    CNullToken    => pure nullPtr
  _ => failEmitVal ctx ("Op::Const missing ArgConst at v" ++ show nd.nodeId)

unaryIntrName : AluOp -> Maybe String
unaryIntrName AluSqrt  = Just "sqrt"
unaryIntrName AluSin   = Just "sin"
unaryIntrName AluCos   = Just "cos"
unaryIntrName AluTan   = Just "tan"
unaryIntrName AluASin  = Just "asin"
unaryIntrName AluACos  = Just "acos"
unaryIntrName AluATan  = Just "atan"
unaryIntrName AluExp   = Just "exp"
unaryIntrName AluLog   = Just "log"
unaryIntrName AluFloor = Just "floor"
unaryIntrName AluCeil  = Just "ceil"
unaryIntrName _        = Nothing

binOpName : AluOp -> Maybe String
binOpName AluAdd  = Just "add"
binOpName AluSub  = Just "sub"
binOpName AluMul  = Just "mul"
binOpName AluUDiv = Just "udiv"
binOpName AluURem = Just "urem"
binOpName AluFAdd = Just "fadd"
binOpName AluFSub = Just "fsub"
binOpName AluFMul = Just "fmul"
binOpName AluFDiv = Just "fdiv"
binOpName AluAnd  = Just "and"
binOpName AluOr   = Just "or"
binOpName AluXor  = Just "xor"
binOpName _       = Nothing

icmpPredName : AluOp -> Maybe String
icmpPredName AluEq  = Just "eq"
icmpPredName AluNe  = Just "ne"
icmpPredName AluSLt = Just "slt"
icmpPredName AluSLe = Just "sle"
icmpPredName AluULt = Just "ult"
icmpPredName AluULe = Just "ule"
icmpPredName _      = Nothing

fcmpPredName : AluOp -> Maybe String
fcmpPredName AluFEq = Just "oeq"
fcmpPredName AluFNe = Just "une"
fcmpPredName AluFLt = Just "olt"
fcmpPredName AluFLe = Just "ole"
fcmpPredName _      = Nothing

lookupSrcTy : FnCtx s -> List UOpId -> ST s (Maybe Ty)
lookupSrcTy fc (s0 :: _) = do mn <- lookupNatMap fc.nodeMap s0; pure (map (.ty) mn)
lookupSrcTy _  []        = pure Nothing

public export emitAlu : FnCtx s -> UOpNode -> List LlvmVal -> ST s LlvmVal
emitAlu fc nd srcs = let ctx = fc.emit in case nd.arg of
  ArgAlu op => case unaryIntrName op of
    Just iname => case srcs of
      (s0 :: _) => emitIntrinsic ctx ("llvm." ++ iname ++ "." ++ llvmIntrSuffix s0.ty) s0.ty [s0]
      _ => failEmitVal ctx "unary intrinsic missing operand"
    Nothing => case binOpName op of
      Just bname => case srcs of
        (s0 :: s1 :: _) => emitBinOp ctx bname s0 s1
        _ => failEmitVal ctx "binary alu missing operands"
      Nothing => case icmpPredName op of
        Just ip => case srcs of
          (s0 :: s1 :: _) => emitICmp ctx ip s0 s1
          _ => failEmitVal ctx "icmp missing operands"
        Nothing => case fcmpPredName op of
          Just fp => case srcs of
            (s0 :: s1 :: _) => emitFCmp ctx fp s0 s1
            _ => failEmitVal ctx "fcmp missing operands"
          Nothing => emitSpecialAlu ctx op
  _ => failEmitVal ctx ("Op::Alu missing ArgAlu at v" ++ show nd.nodeId)
  where
    emitToChar : EmitCtx s -> String -> LlvmVal -> ST s LlvmVal
    emitToChar ctx ext s0 = do
      w <- emitCastInst ctx ext s0 lI64
      c1 <- emitICmp ctx "ule" w (ci64 0xD7FF); c2 <- emitICmp ctx "uge" w (ci64 0xE000); c3 <- emitICmp ctx "ule" w (ci64 0x10FFFF)
      hi <- emitBinOp ctx "and" c2 c3; ok <- emitBinOp ctx "or" c1 hi; w32 <- emitCastInst ctx "trunc" w lI32; emitSelect ctx ok w32 (ci32 0)
    emitSignedShift : EmitCtx s -> Bool -> LlvmVal -> LlvmVal -> ST s LlvmVal
    emitSignedShift ctx isLeft s0 s1 = do
      let bw = fromMaybe 64 (llvmIntBits s1.ty); zero = mkConstInt bw 0
      turned <- emitICmp ctx "slt" s1 zero; neg1 <- emitBinOp ctx "sub" zero s1; places <- emitSelect ctx turned neg1 s1
      l <- emitTotalShift ctx s0 places True True; r <- emitTotalShift ctx s0 places False True
      emitSelect ctx turned (if isLeft then r else l) (if isLeft then l else r)
    emitSpecialAlu : EmitCtx s -> AluOp -> ST s LlvmVal
    emitSpecialAlu ctx AluNeg = case srcs of
      (s0 :: _) => let bw = fromMaybe 64 (llvmIntBits s0.ty) in emitBinOp ctx "sub" (mkConstInt bw 0) s0
      _ => failEmitVal ctx "AluNeg missing operand"
    emitSpecialAlu ctx AluBitNot = case srcs of
      (s0 :: _) => let bw = fromMaybe 64 (llvmIntBits s0.ty) in emitBinOp ctx "xor" s0 (mkConstInt bw (-1))
      _ => failEmitVal ctx "AluBitNot missing operand"
    emitSpecialAlu ctx AluNot = case srcs of
      (s0 :: _) => emitBinOp ctx "xor" s0 (boolVal True)
      _ => failEmitVal ctx "AluNot missing operand"
    emitSpecialAlu ctx AluFNeg = case srcs of
      (s0 :: _) => do r <- freshReg ctx "fneg"; emitLine ctx (r ++ " = fneg " ++ showLlvmTy s0.ty ++ " " ++ s0.repr); pure (mkReg s0.ty r)
      _ => failEmitVal ctx "AluFNeg missing operand"
    emitSpecialAlu ctx AluRecip = case srcs of
      (s0 :: _) => emitBinOp ctx "fdiv" (mkConst s0.ty "1.0") s0
      _ => failEmitVal ctx "AluRecip missing operand"
    emitSpecialAlu ctx AluToCharS = case srcs of (s0 :: _) => emitToChar ctx "sext" s0; _ => failEmitVal ctx "AluToCharS missing operand"
    emitSpecialAlu ctx AluToCharU = case srcs of (s0 :: _) => emitToChar ctx "zext" s0; _ => failEmitVal ctx "AluToCharU missing operand"
    emitSpecialAlu ctx AluMinusLeadsS = case srcs of
      (s0 :: _) => do
        mst <- lookupSrcTy fc nd.src
        case mst of
          Just (TInt _ Unsigned) => pure (boolVal False)
          _ => let bw = fromMaybe 64 (llvmIntBits s0.ty) in emitICmp ctx "slt" s0 (mkConstInt bw 0)
      _ => failEmitVal ctx "AluMinusLeadsS missing operand"
    emitSpecialAlu ctx AluMinusLeadsF = case srcs of
      (s0 :: _) => do
        let bw = fromMaybe 64 (llvmFloatBits s0.ty)
        asI <- emitCastInst ctx "bitcast" s0 (LInt bw); neg <- emitICmp ctx "slt" asI (mkConstInt bw 0); ord <- emitFCmp ctx "ord" s0 s0
        emitBinOp ctx "and" neg ord
      _ => failEmitVal ctx "AluMinusLeadsF missing operand"
    emitSpecialAlu ctx AluEuclidDiv = case srcs of (s0 :: s1 :: _) => emitEuclid ctx s0 s1 False; _ => failEmitVal ctx "AluEuclidDiv missing operands"
    emitSpecialAlu ctx AluEuclidMod = case srcs of (s0 :: s1 :: _) => emitEuclid ctx s0 s1 True; _ => failEmitVal ctx "AluEuclidMod missing operands"
    emitSpecialAlu ctx AluFPow = case srcs of (s0 :: s1 :: _) => emitIntrinsic ctx ("llvm.pow." ++ llvmIntrSuffix s0.ty) s0.ty [s0, s1]; _ => failEmitVal ctx "AluFPow missing operands"
    emitSpecialAlu ctx AluShlU = case srcs of (s0 :: s1 :: _) => emitTotalShift ctx s0 s1 True False; _ => failEmitVal ctx "AluShlU missing operands"
    emitSpecialAlu ctx AluShrU = case srcs of (s0 :: s1 :: _) => emitTotalShift ctx s0 s1 False False; _ => failEmitVal ctx "AluShrU missing operands"
    emitSpecialAlu ctx AluShlS = case srcs of (s0 :: s1 :: _) => emitSignedShift ctx True s0 s1; _ => failEmitVal ctx "AluShlS missing operands"
    emitSpecialAlu ctx AluShrS = case srcs of (s0 :: s1 :: _) => emitSignedShift ctx False s0 s1; _ => failEmitVal ctx "AluShrS missing operands"
    emitSpecialAlu ctx AluMin = case srcs of (s0 :: s1 :: _) => emitMinMax ctx True nd.ty s0 s1; _ => failEmitVal ctx "AluMin missing operands"
    emitSpecialAlu ctx AluMax = case srcs of (s0 :: s1 :: _) => emitMinMax ctx False nd.ty s0 s1; _ => failEmitVal ctx "AluMax missing operands"
    emitSpecialAlu ctx AluFma = case srcs of (s0 :: s1 :: s2 :: _) => emitIntrinsic ctx ("llvm.fma." ++ llvmIntrSuffix s0.ty) s0.ty [s0, s1, s2]; _ => failEmitVal ctx "AluFma missing operands"
    emitSpecialAlu ctx op = failEmitVal ctx ("unhandled AluOp " ++ show op)

public export emitCast : FnCtx s -> UOpNode -> LlvmVal -> ST s LlvmVal
emitCast fc nd srcVal = do
  let ctx = fc.emit
      dst = llvmTy ctx.mod.layouts nd.ty
  mst <- lookupSrcTy fc nd.src
  let srcTy = fromMaybe TUnit mst
  case nd.arg of
    ArgCast CastZExt    => emitCastInst ctx "zext" srcVal dst
    ArgCast CastSExt    => emitCastInst ctx "sext" srcVal dst
    ArgCast CastTrunc   => emitCastInst ctx "trunc" srcVal dst
    ArgCast CastSIToFP  => emitCastInst ctx "sitofp" srcVal dst
    ArgCast CastUIToFP  => emitCastInst ctx "uitofp" srcVal dst
    ArgCast CastBitcast => emitCastInst ctx "bitcast" srcVal dst
    ArgCast CastFPToSI  => emitFPToInt ctx "fptosi" srcTy srcVal dst
    ArgCast CastFPToUI  => emitFPToInt ctx "fptoui" srcTy srcVal dst
    ArgCast CastNumWiden =>
      ifST (nd.ty == TBig)
        (do let s = case srcTy of TInt _ Signed => True; _ => False
            w64 <- emitCastInst ctx (if s then "sext" else "zext") srcVal lI64
            fn <- declRt ctx.mod (if s then "idris_rt_big_from_int_s" else "idris_rt_big_from_int_u") lI64 [lI64] EffDefault False False False
            emitCall ctx CCC lI64 fn [w64])
        (emitCastInst ctx "fpext" srcVal dst)
    ArgCast CastNumNarrow =>
      ifST (srcTy == TBig)
        (do fn <- declRt ctx.mod "idris_rt_big_to_int" lI64 [lI64] EffReadOnly False False False
            v64 <- emitCall ctx CCC lI64 fn [srcVal]; emitCastInst ctx "trunc" v64 dst)
        (emitCastInst ctx "fptrunc" srcVal dst)
    _ => failEmitVal ctx ("Op::Cast missing ArgCast at v" ++ show nd.nodeId)
  where
    emitFPToInt : EmitCtx s -> String -> Ty -> LlvmVal -> LlvmTy -> ST s LlvmVal
    emitFPToInt ctx op st0 sv d =
      ifST (st0 == TF64)
        (do fn <- declRt ctx.mod "idris_rt_to_int" lI64 [lF64] EffNone False False False
            v64 <- emitCall ctx CCC lI64 fn [sv]; emitCastInst ctx "trunc" v64 d)
        (emitCastInst ctx op sv d)

public export emitField : EmitCtx s -> UOpNode -> LlvmVal -> ST s LlvmVal
emitField ctx nd cell = case nd.arg of
  ArgField sid cid fidx => do
    msi <- lookupSum ctx.mod sid
    case msi >>= findCtor cid >>= findLogicalField fidx of
      Nothing => failEmitVal ctx ("Op::Field unknown layout for sum " ++ show sid)
      Just slot =>
        ifST (slot.byteSize == 0)
          (pure unitVal)
          (loadDecorated ctx (llvmTy ctx.mod.layouts nd.ty) nd.ty cell slot.byteOffset (max (alignBytes slot.align) 1) True True)
  _ => failEmitVal ctx ("Op::Field missing ArgField at v" ++ show nd.nodeId)

public export emitTag : FnCtx s -> UOpNode -> LlvmVal -> ST s LlvmVal
emitTag fc nd cell = do
  let ctx = fc.emit
  mst <- lookupSrcTy fc nd.src
  case mst of
    Just (TSum sid) => do
      msi <- lookupSum ctx.mod sid
      case msi of
        Nothing => failEmitVal ctx ("Op::Tag unknown sumId " ++ show sid)
        Just si => case si.repr of
          SLZeroWord => pure (ci32 0)
          SLSingle => pure (ci32 (case si.ctors of (c :: _) => c.ctorId; [] => 0))
          SLPureEnum _ => emitCastInst ctx "zext" cell lI32
          SLPtrNiche untagged fn nc =>
            ifST (fn == 0 && nc == 1)
              (let atomId = case filter ctorIsAtom si.ctors of (a :: _) => a.ctorId; [] => 0
               in do isN <- emitICmp ctx "eq" cell nullPtr; emitSelect ctx isN (ci32 atomId) (ci32 untagged))
              (do asInt <- emitCastInst ctx "ptrtoint" cell lI64
                  foldAtoms ctx asInt fn 0 (filter ctorIsAtom si.ctors) (ci32 untagged))
          SLTagged _ =>
            ifST (isNil si.ctors)
              (loadInv ctx lI32 cell 4 4)
              (loadWithRange ctx lI32 cell 4 4 True 32 0 (cast (length si.ctors)))
    _ => failEmitVal ctx ("Op::Tag non-sum operand at v" ++ show nd.nodeId)
  where
    foldAtoms : EmitCtx s -> LlvmVal -> Nat -> Nat -> List CtorLayout -> LlvmVal -> ST s LlvmVal
    foldAtoms _ _ _ _ [] acc = pure acc
    foldAtoms ctx asInt fn rk (cl :: rest) acc = do
      eq <- emitICmp ctx "eq" asInt (ci64 (fn + rk))
      acc1 <- emitSelect ctx eq (ci32 cl.ctorId) acc
      foldAtoms ctx asInt fn (S rk) rest acc1

public export emitArrayIndex : FnCtx s -> UOpNode -> List LlvmVal -> ST s LlvmVal
emitArrayIndex fc nd srcs = let ctx = fc.emit in case srcs of
  (s0 :: rest) => do
    mst <- lookupSrcTy fc nd.src
    let arrTy = fromMaybe TUnit mst
        idxVal = case reverse rest of (lv :: _) => lv; [] => ci64 0
        lays = ctx.mod.layouts
    ep <- emitElemPtr ctx s0 idxVal (tyLayoutSize lays nd.ty) (arrayHeaderBytes arrTy)
    loadDecorated ctx (llvmTy lays nd.ty) nd.ty ep 0 (max (alignBytes (tyLayoutAlign lays nd.ty)) 1) (hasNodeFlag nd.flags nfInvariantLoad) False
  [] => failEmitVal ctx "Op::ArrayIndex missing array operand"

public export emitArrayView : EmitCtx s -> UOpNode -> List LlvmVal -> ST s LlvmVal
emitArrayView ctx nd srcs = case srcs of
  (s0 :: rest) => do
    let lays = ctx.mod.layouts
        eb = case nd.ty of
               TArray _ el  => max (tyLayoutSize lays el) 1
               TLArray _ el => max (tyLayoutSize lays el) 1
               _ => 1
        offVal = case rest of (s1 :: _) => s1; [] => ci64 0
        stepTy = if eb == 1 then lI8 else LArray eb lI8
    r <- freshReg ctx "view"
    emitLine ctx (r ++ " = getelementptr inbounds " ++ showLlvmTy stepTy ++ ", ptr " ++ s0.repr ++ ", i64 " ++ offVal.repr)
    pure (mkReg lPtr r)
  [] => failEmitVal ctx "Op::ArrayView missing source"

public export emitPureNodeWith : (EmitCtx s -> UOpNode -> List LlvmVal -> ST s LlvmVal) ->
                               FnCtx s -> UOpNode -> List LlvmVal -> ST s LlvmVal
emitPureNodeWith onExtCall fc nd srcs = let ctx = fc.emit in case nd.op of
  OpConst      => emitConst ctx nd
  OpAlu        => emitAlu fc nd srcs
  OpCast       => case srcs of (s0 :: _) => emitCast fc nd s0; [] => failEmitVal ctx "Op::Cast missing operand"
  OpWhere      => case srcs of (c :: t :: f :: _) => emitSelect ctx c t f; _ => failEmitVal ctx "Op::Where missing operands"
  OpField      => case srcs of (s0 :: _) => emitField ctx nd s0; [] => failEmitVal ctx "Op::Field missing operand"
  OpTag        => case srcs of (s0 :: _) => emitTag fc nd s0; [] => failEmitVal ctx "Op::Tag missing operand"
  OpArrayIndex => emitArrayIndex fc nd srcs
  OpArrayView  => emitArrayView ctx nd srcs
  OpExtCall    => onExtCall ctx nd srcs
  _            => failEmitVal ctx ("non-pure op " ++ opName nd.op ++ " at v" ++ show nd.nodeId)
