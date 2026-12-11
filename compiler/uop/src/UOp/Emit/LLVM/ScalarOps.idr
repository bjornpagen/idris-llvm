-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pure op LLVM 24 lowering: Const, Alu, Cast, Where, Field, Tag,
||| ArrayIndex, ArrayView, and exact IEEE-754 float constant formatting.
module UOp.Emit.LLVM.ScalarOps

import Data.Bits
import Data.List
import Data.Maybe
import UOp.Arena
import UOp.Bits
import UOp.Op
import UOp.Typed
import UOp.Types
import UOp.Pass.Layout
import UOp.Emit.LLVM.Types
import UOp.Emit.LLVM.Constants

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

public export emitMinMax : Bool -> Ty -> LlvmVal -> LlvmVal -> EmitM LlvmVal
emitMinMax isMin ty lhs rhs =
  let base = if isFloatTy ty then (if isMin then "minnum" else "maxnum")
             else case ty of
               TInt _ Signed => if isMin then "smin" else "smax"
               _             => if isMin then "umin" else "umax"
  in emitIntrinsic ("llvm." ++ base ++ "." ++ llvmIntrSuffix lhs.ty) lhs.ty [lhs, rhs]

emitTotalShift : LlvmVal -> LlvmVal -> Bool -> Bool -> EmitM LlvmVal
emitTotalShift a places left isSigned = do
  let bw = fromMaybe 64 (llvmIntBits a.ty)
      bwM1 = minus bw 1
  huge <- emitICmp "uge" places (mkConstInt bw (cast bw))
  masked <- emitBinOp "and" places (mkConstInt bw (cast bwM1))
  bigVal <- if not left && isSigned then emitBinOp "ashr" a (mkConstInt bw (cast bwM1)) else pure (mkConstInt bw 0)
  sh <- emitBinOp (if left then "shl" else if isSigned then "ashr" else "lshr") a masked
  emitSelect huge bigVal sh

pow2Nat : Nat -> Integer
pow2Nat Z = 1
pow2Nat (S k) = 2 * pow2Nat k

emitEuclid : LlvmVal -> LlvmVal -> Bool -> EmitM LlvmVal
emitEuclid a bVal isMod = do
  let bw = fromMaybe 64 (llvmIntBits a.ty)
      zero = mkConstInt bw 0
      one  = mkConstInt bw 1
      intMin = mkConstInt bw (negate (pow2Nat (minus bw 1)))
  eqMin <- emitICmp "eq" a intMin
  eqNeg1 <- emitICmp "eq" bVal (mkConstInt bw (-1))
  ovf <- emitBinOp "and" eqMin eqNeg1
  safeDiv <- emitSelect ovf one bVal
  q <- emitBinOp "sdiv" a safeDiv
  r <- emitBinOp "srem" a safeDiv
  negRem <- emitICmp "slt" r zero
  posDiv <- emitICmp "sgt" safeDiv zero
  let base = if isMod then r else q
      step = if isMod then safeDiv else one
  added <- emitBinOp "add" base step
  subbed <- emitBinOp "sub" base step
  adj <- emitSelect posDiv (if isMod then added else subbed) (if isMod then subbed else added)
  emitSelect negRem adj base

-- 3. Const, Alu, Cast, Field, Tag, ArrayIndex, ArrayView

public export emitConst : UOpNode -> EmitM LlvmVal
emitConst nd = do
  st <- getState
  case nd.arg of
    ArgConst cv => case cv of
      CUnit         => pure unitVal
      CBool b       => pure (boolVal b)
      CBits _ _ n   => case llvmTy st.layouts nd.ty of
        LInt bw => pure (makeMaskedIntConst bw n)
        _       => pure unitVal
      CF64 bits     => pure (emitFloatConst nd.ty bits)
      CChar c       => pure (ci32 (cast (ord c)))
      CBig n        => emitBigIntConst n
      CStr s        => internStrConstant s
      CAtom sid cid => emitAtomConstant sid cid
      CEmptyBuilder => pure (mkConst lBuilderTy "zeroinitializer")
      CNullToken    => pure nullPtr
    _ => failEmit ("Op::Const missing ArgConst at v" ++ show nd.nodeId)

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

lookupSrcTy : FnState -> List UOpId -> Maybe Ty
lookupSrcTy fs (s0 :: _) = map (.ty) (nmLookup s0 fs.nodeMap)
lookupSrcTy _  []        = Nothing

public export emitAlu : FnState -> UOpNode -> List LlvmVal -> EmitM LlvmVal
emitAlu fs nd srcs = case nd.arg of
  ArgAlu op => case unaryIntrName op of
    Just iname => case srcs of
      (s0 :: _) => emitIntrinsic ("llvm." ++ iname ++ "." ++ llvmIntrSuffix s0.ty) s0.ty [s0]
      _ => failEmit "unary intrinsic missing operand"
    Nothing => case binOpName op of
      Just bname => case srcs of
        (s0 :: s1 :: _) => emitBinOp bname s0 s1
        _ => failEmit "binary alu missing operands"
      Nothing => case icmpPredName op of
        Just ip => case srcs of
          (s0 :: s1 :: _) => emitICmp ip s0 s1
          _ => failEmit "icmp missing operands"
        Nothing => case fcmpPredName op of
          Just fp => case srcs of
            (s0 :: s1 :: _) => emitFCmp fp s0 s1
            _ => failEmit "fcmp missing operands"
          Nothing => emitSpecialAlu op
  _ => failEmit ("Op::Alu missing ArgAlu at v" ++ show nd.nodeId)
  where
    emitToChar : String -> LlvmVal -> EmitM LlvmVal
    emitToChar ext s0 = do
      w <- emitCastInst ext s0 lI64
      c1 <- emitICmp "ule" w (ci64 0xD7FF); c2 <- emitICmp "uge" w (ci64 0xE000); c3 <- emitICmp "ule" w (ci64 0x10FFFF)
      hi <- emitBinOp "and" c2 c3; ok <- emitBinOp "or" c1 hi; w32 <- emitCastInst "trunc" w lI32; emitSelect ok w32 (ci32 0)
    emitSignedShift : Bool -> LlvmVal -> LlvmVal -> EmitM LlvmVal
    emitSignedShift isLeft s0 s1 = do
      let bw = fromMaybe 64 (llvmIntBits s1.ty); zero = mkConstInt bw 0
      turned <- emitICmp "slt" s1 zero; neg1 <- emitBinOp "sub" zero s1; places <- emitSelect turned neg1 s1
      l <- emitTotalShift s0 places True True; r <- emitTotalShift s0 places False True; emitSelect turned (if isLeft then r else l) (if isLeft then l else r)
    emitSpecialAlu : AluOp -> EmitM LlvmVal
    emitSpecialAlu AluNeg = case srcs of
      (s0 :: _) => let bw = fromMaybe 64 (llvmIntBits s0.ty) in emitBinOp "sub" (mkConstInt bw 0) s0
      _ => failEmit "AluNeg missing operand"
    emitSpecialAlu AluBitNot = case srcs of
      (s0 :: _) => let bw = fromMaybe 64 (llvmIntBits s0.ty) in emitBinOp "xor" s0 (mkConstInt bw (-1))
      _ => failEmit "AluBitNot missing operand"
    emitSpecialAlu AluNot = case srcs of
      (s0 :: _) => emitBinOp "xor" s0 (boolVal True)
      _ => failEmit "AluNot missing operand"
    emitSpecialAlu AluFNeg = case srcs of
      (s0 :: _) => do r <- freshReg "fneg"; emitLine (r ++ " = fneg " ++ showLlvmTy s0.ty ++ " " ++ s0.repr); pure (mkReg s0.ty r)
      _ => failEmit "AluFNeg missing operand"
    emitSpecialAlu AluRecip = case srcs of
      (s0 :: _) => emitBinOp "fdiv" (mkConst s0.ty "1.0") s0
      _ => failEmit "AluRecip missing operand"
    emitSpecialAlu AluToCharS = case srcs of (s0 :: _) => emitToChar "sext" s0; _ => failEmit "AluToCharS missing operand"
    emitSpecialAlu AluToCharU = case srcs of (s0 :: _) => emitToChar "zext" s0; _ => failEmit "AluToCharU missing operand"
    emitSpecialAlu AluMinusLeadsS = case srcs of
      (s0 :: _) => case lookupSrcTy fs nd.src of
        Just (TInt _ Unsigned) => pure (boolVal False)
        _ => let bw = fromMaybe 64 (llvmIntBits s0.ty) in emitICmp "slt" s0 (mkConstInt bw 0)
      _ => failEmit "AluMinusLeadsS missing operand"
    emitSpecialAlu AluMinusLeadsF = case srcs of
      (s0 :: _) => do
        let bw = fromMaybe 64 (llvmFloatBits s0.ty)
        asI <- emitCastInst "bitcast" s0 (LInt bw); neg <- emitICmp "slt" asI (mkConstInt bw 0); ord <- emitFCmp "ord" s0 s0
        emitBinOp "and" neg ord
      _ => failEmit "AluMinusLeadsF missing operand"
    emitSpecialAlu AluEuclidDiv = case srcs of (s0 :: s1 :: _) => emitEuclid s0 s1 False; _ => failEmit "AluEuclidDiv missing operands"
    emitSpecialAlu AluEuclidMod = case srcs of (s0 :: s1 :: _) => emitEuclid s0 s1 True; _ => failEmit "AluEuclidMod missing operands"
    emitSpecialAlu AluFPow = case srcs of (s0 :: s1 :: _) => emitIntrinsic ("llvm.pow." ++ llvmIntrSuffix s0.ty) s0.ty [s0, s1]; _ => failEmit "AluFPow missing operands"
    emitSpecialAlu AluShlU = case srcs of (s0 :: s1 :: _) => emitTotalShift s0 s1 True False; _ => failEmit "AluShlU missing operands"
    emitSpecialAlu AluShrU = case srcs of (s0 :: s1 :: _) => emitTotalShift s0 s1 False False; _ => failEmit "AluShrU missing operands"
    emitSpecialAlu AluShlS = case srcs of (s0 :: s1 :: _) => emitSignedShift True s0 s1; _ => failEmit "AluShlS missing operands"
    emitSpecialAlu AluShrS = case srcs of (s0 :: s1 :: _) => emitSignedShift False s0 s1; _ => failEmit "AluShrS missing operands"
    emitSpecialAlu AluMin = case srcs of (s0 :: s1 :: _) => emitMinMax True nd.ty s0 s1; _ => failEmit "AluMin missing operands"
    emitSpecialAlu AluMax = case srcs of (s0 :: s1 :: _) => emitMinMax False nd.ty s0 s1; _ => failEmit "AluMax missing operands"
    emitSpecialAlu AluFma = case srcs of (s0 :: s1 :: s2 :: _) => emitIntrinsic ("llvm.fma." ++ llvmIntrSuffix s0.ty) s0.ty [s0, s1, s2]; _ => failEmit "AluFma missing operands"
    emitSpecialAlu op = failEmit ("unhandled AluOp " ++ show op)

public export emitCast : FnState -> UOpNode -> LlvmVal -> EmitM LlvmVal
emitCast fs nd srcVal = do
  st <- getState
  let dst = llvmTy st.layouts nd.ty
      srcTy = fromMaybe TUnit (lookupSrcTy fs nd.src)
  case nd.arg of
    ArgCast CastZExt    => emitCastInst "zext" srcVal dst
    ArgCast CastSExt    => emitCastInst "sext" srcVal dst
    ArgCast CastTrunc   => emitCastInst "trunc" srcVal dst
    ArgCast CastSIToFP  => emitCastInst "sitofp" srcVal dst
    ArgCast CastUIToFP  => emitCastInst "uitofp" srcVal dst
    ArgCast CastBitcast => emitCastInst "bitcast" srcVal dst
    ArgCast CastFPToSI  => emitFPToInt "fptosi" srcTy srcVal dst
    ArgCast CastFPToUI  => emitFPToInt "fptoui" srcTy srcVal dst
    ArgCast CastNumWiden =>
      if nd.ty == TBig then do
        let s = case srcTy of TInt _ Signed => True; _ => False
        w64 <- emitCastInst (if s then "sext" else "zext") srcVal lI64
        fn <- declRt (if s then "idris_rt_big_from_int_s" else "idris_rt_big_from_int_u") lI64 [lI64] EffDefault False False False
        emitCall CCC lI64 fn [w64]
      else emitCastInst "fpext" srcVal dst
    ArgCast CastNumNarrow =>
      if srcTy == TBig then do
        fn <- declRt "idris_rt_big_to_int" lI64 [lI64] EffReadOnly False False False
        v64 <- emitCall CCC lI64 fn [srcVal]; emitCastInst "trunc" v64 dst
      else emitCastInst "fptrunc" srcVal dst
    _ => failEmit ("Op::Cast missing ArgCast at v" ++ show nd.nodeId)
  where
    emitFPToInt : String -> Ty -> LlvmVal -> LlvmTy -> EmitM LlvmVal
    emitFPToInt op st0 sv d =
      if st0 == TF64 then do fn <- declRt "idris_rt_to_int" lI64 [lF64] EffNone False False False; v64 <- emitCall CCC lI64 fn [sv]; emitCastInst "trunc" v64 d
      else emitCastInst op sv d

public export emitField : UOpNode -> LlvmVal -> EmitM LlvmVal
emitField nd cell = do
  st <- getState
  case nd.arg of
    ArgField sid cid fidx => case findSum sid st.layouts >>= findCtor cid >>= findLogicalField fidx of
      Nothing => failEmit ("Op::Field unknown layout for sum " ++ show sid)
      Just slot =>
        if slot.byteSize == 0 then pure unitVal
        else loadDecorated (llvmTy st.layouts nd.ty) nd.ty cell slot.byteOffset (max (alignBytes slot.align) 1) True True
    _ => failEmit ("Op::Field missing ArgField at v" ++ show nd.nodeId)

public export emitTag : FnState -> UOpNode -> LlvmVal -> EmitM LlvmVal
emitTag fs nd cell = do
  st <- getState
  case lookupSrcTy fs nd.src of
    Just (TSum sid) => case findSum sid st.layouts of
      Nothing => failEmit ("Op::Tag unknown sumId " ++ show sid)
      Just si => case si.repr of
        SLZeroWord => pure (ci32 0)
        SLSingle => pure (ci32 (case si.ctors of (c :: _) => c.ctorId; [] => 0))
        SLPureEnum _ => emitCastInst "zext" cell lI32
        SLPtrNiche untagged fn nc =>
          if fn == 0 && nc == 1 then
            let atomId = case filter ctorIsAtom si.ctors of (a :: _) => a.ctorId; [] => 0
            in do isN <- emitICmp "eq" cell nullPtr; emitSelect isN (ci32 atomId) (ci32 untagged)
          else do
            asInt <- emitCastInst "ptrtoint" cell lI64
            foldAtoms asInt fn 0 (filter ctorIsAtom si.ctors) (ci32 untagged)
        SLTagged _ =>
          if isNil si.ctors then loadInv lI32 cell 4 4
          else loadWithRange lI32 cell 4 4 True 32 0 (cast (length si.ctors))
    _ => failEmit ("Op::Tag non-sum operand at v" ++ show nd.nodeId)
  where
    foldAtoms : LlvmVal -> Nat -> Nat -> List CtorLayout -> LlvmVal -> EmitM LlvmVal
    foldAtoms _ _ _ [] acc = pure acc
    foldAtoms asInt fn rk (cl :: rest) acc = do
      eq <- emitICmp "eq" asInt (ci64 (fn + rk))
      acc1 <- emitSelect eq (ci32 cl.ctorId) acc
      foldAtoms asInt fn (S rk) rest acc1

public export emitArrayIndex : FnState -> UOpNode -> List LlvmVal -> EmitM LlvmVal
emitArrayIndex fs nd srcs = do
  st <- getState
  case srcs of
    (s0 :: rest) => do
      let arrTy = fromMaybe TUnit (lookupSrcTy fs nd.src)
          idxVal = case reverse rest of (lv :: _) => lv; [] => ci64 0
      ep <- emitElemPtr s0 idxVal (tyLayoutSize st.layouts nd.ty) (arrayHeaderBytes arrTy)
      loadDecorated (llvmTy st.layouts nd.ty) nd.ty ep 0 (max (alignBytes (tyLayoutAlign st.layouts nd.ty)) 1) (hasNodeFlag nd.flags nfInvariantLoad) False
    [] => failEmit "Op::ArrayIndex missing array operand"

public export emitArrayView : UOpNode -> List LlvmVal -> EmitM LlvmVal
emitArrayView nd srcs = do
  st <- getState
  case srcs of
    (s0 :: rest) => do
      let eb = case nd.ty of
                 TArray _ el => max (tyLayoutSize st.layouts el) 1
                 TLArray _ el => max (tyLayoutSize st.layouts el) 1
                 _ => 1
          offVal = case rest of (s1 :: _) => s1; [] => ci64 0
          stepTy = if eb == 1 then lI8 else LArray eb lI8
      r <- freshReg "view"
      emitLine (r ++ " = getelementptr inbounds " ++ showLlvmTy stepTy ++ ", ptr " ++ s0.repr ++ ", i64 " ++ offVal.repr)
      pure (mkReg lPtr r)
    [] => failEmit "Op::ArrayView missing source"

public export emitPureNodeWith : (UOpNode -> List LlvmVal -> EmitM LlvmVal) -> FnState -> UOpNode -> List LlvmVal -> EmitM LlvmVal
emitPureNodeWith onExtCall fs nd srcs = case nd.op of
  OpConst      => emitConst nd
  OpAlu        => emitAlu fs nd srcs
  OpCast       => case srcs of (s0 :: _) => emitCast fs nd s0; [] => failEmit "Op::Cast missing operand"
  OpWhere      => case srcs of (c :: t :: f :: _) => emitSelect c t f; _ => failEmit "Op::Where missing operands"
  OpField      => case srcs of (s0 :: _) => emitField nd s0; [] => failEmit "Op::Field missing operand"
  OpTag        => case srcs of (s0 :: _) => emitTag fs nd s0; [] => failEmit "Op::Tag missing operand"
  OpArrayIndex => emitArrayIndex fs nd srcs
  OpArrayView  => emitArrayView nd srcs
  OpExtCall    => onExtCall nd srcs
  _            => failEmit ("non-pure op " ++ opName nd.op ++ " at v" ++ show nd.nodeId)
