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
import UOp.Literal
import UOp.Types
import UOp.Pass.Layout
import UOp.Pass.STTables
import UOp.Emit.LLVM.Types
import UOp.Emit.LLVM.Constants

%hide Prelude.(>>)
%default total

-- 1. Binary64 constants

hexBits : Bits64 -> String
hexBits x = pack (go 0 16 [])
  where
    go : Nat -> Nat -> List Char -> List Char
    go _ Z acc = acc
    go i (S k) acc =
      let sh : Bits64 = cast (i * 4)
          nib : Bits8 = cast (prim__and_Bits64 (prim__shr_Bits64 x sh) 15)
      in go (S i) k (hexNibble nib :: acc)

-- 2. Min/Max, Total Shifts, and Euclidean Division

public export emitMinMax : EmitCtx s -> Bool -> Ty -> LlvmVal -> LlvmVal -> ST s LlvmVal
emitMinMax ctx isMin ty lhs rhs =
  let base = if isFloatTy ty then (if isMin then "minnum" else "maxnum")
             else case ty of
               TInt _ Signed => if isMin then "smin" else "smax"
               _             => if isMin then "umin" else "umax"
  in emitIntrinsicCall ctx (IntrMath base 2 lhs.ty) [lhs, rhs]

emitTotalShift : EmitCtx s -> (left, isSigned : Bool) -> Nat -> LlvmVal -> LlvmVal -> ST s LlvmVal
emitTotalShift ctx left isSigned bw a places = do
  let bwM1 = minus bw 1
  huge <- emitICmp ctx "uge" places (mkConstInt bw (cast bw))
  masked <- emitBinOp ctx "and" places (mkConstInt bw (cast bwM1))
  bigVal <- ifST (not left && isSigned)
              (emitBinOp ctx "ashr" a (mkConstInt bw (cast bwM1)))
              (pure (mkConstInt bw 0))
  sh <- emitBinOp ctx (if left then "shl" else if isSigned then "ashr" else "lshr") a masked
  emitSelect ctx huge bigVal sh

emitEuclid : EmitCtx s -> (isMod : Bool) -> Nat -> LlvmVal -> LlvmVal -> ST s LlvmVal
emitEuclid ctx isMod bw a bVal = do
  let zero = mkConstInt bw 0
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
  CBits _ _ n   => withLlvmTyVal ctx nd.ty $ \lt => case lt of
    LInt bw => pure (makeMaskedIntConst bw n)
    _       => failEmitVal ctx (malformed nd)
  CF64 bits     => pure (mkConst lF64 ("0x" ++ hexBits bits))
  CChar c       => pure (ci32 (cast (ord c)))
  CFin b v      => pure (mkConstInt (widthBits (finBoundWidth b)) (cast v))
  CBig n        => emitBigIntConst ctx.mod n
  CStr s        => internStrConstant ctx.mod s
  CAtom sid cid => emitAtomConstant ctx nd.nodeId sid cid

lookupSrcTy : FnCtx s -> List UOpId -> ST s (Maybe Ty)
lookupSrcTy fc (s0 :: _) = lookupValueTy fc s0
lookupSrcTy _  []        = pure Nothing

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
    -- An operation on integers starts from the width of its last operand.
    sized : (Nat -> LlvmVal -> ST s LlvmVal) -> LlvmVal -> ST s LlvmVal
    sized f v = maybe (failEmitVal ctx (malformed nd)) (\bw => f bw v) (llvmIntBits v.ty)
    integers : (Nat -> LlvmVal -> LlvmVal -> ST s LlvmVal) -> Lowering s
    integers f = Binary (\a => sized (\bw => f bw a))
    math : String -> Lowering s
    math name = Unary (\a => emitIntrinsicCall ctx (IntrMath name 1 a.ty) [a])
    binary : String -> Lowering s
    binary = Binary . emitBinOp ctx
    emitSignedShift : EmitCtx s -> Bool -> Nat -> LlvmVal -> LlvmVal -> ST s LlvmVal
    emitSignedShift ctx isLeft bw s0 s1 = do
      let zero = mkConstInt bw 0
      turned <- emitICmp ctx "slt" s1 zero; neg1 <- emitBinOp ctx "sub" zero s1; places <- emitSelect ctx turned neg1 s1
      l <- emitTotalShift ctx True True bw s0 places; r <- emitTotalShift ctx False True bw s0 places
      emitSelect ctx turned (if isLeft then r else l) (if isLeft then l else r)
    emitLop3 : EmitCtx s -> Bits8 -> LlvmVal -> LlvmVal -> Nat -> LlvmVal -> ST s LlvmVal
    emitLop3 ctx imm a b bw c =
      ifST (imm == 0) (pure (mkConstInt bw 0)) $
        ifST (imm == 0xFF) (pure (mkConstInt bw (-1))) $ do
          let ones = mkConstInt bw (-1)
          na <- emitBinOp ctx "xor" a ones; nb <- emitBinOp ctx "xor" b ones; nc <- emitBinOp ctx "xor" c ones
          let terms = [(0x01, na, nb, nc), (0x02, na, nb, c), (0x04, na, b, nc), (0x08, na, b, c)
                      ,(0x10, a, nb, nc),  (0x20, a, nb, c),  (0x40, a, b, nc),  (0x80, a, b, c)]
          m <- foldListST (\acc, (bit, x, y, z) =>
                 ifST ((imm .&. bit) == 0) (pure acc) $ do
                   xy <- emitBinOp ctx "and" x y; t <- emitBinOp ctx "and" xy z
                   maybe (pure (Just t)) (\pr => Just <$> emitBinOp ctx "or" pr t) acc) Nothing terms
          pure (fromMaybe (mkConstInt bw 0) m)
    emitMulHi : EmitCtx s -> Ty -> Nat -> LlvmVal -> LlvmVal -> ST s LlvmVal
    emitMulHi ctx resTy bw s0 s1 = do
      let wTy = LInt (bw + bw)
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
      foldListST (\acc, sh => do
        p <- pickByte sh
        ps <- ifST (sh == 0) (pure p) (emitBinOp ctx "shl" p (ci32 (sh * 2)))
        emitBinOp ctx "or" acc ps) (ci32 0) [0, 4, 8, 12]
    fmtZipMask : Nat -> Nat -> Nat -> String
    fmtZipMask n startOff k =
      let pairs = go startOff k
      in "<" ++ show n ++ " x i32> <" ++ fastJoinBy ", " (map (\i => "i32 " ++ show i) (take n pairs)) ++ ">"
      where
        go : Nat -> Nat -> List Nat
        go _ Z     = []
        go i (S m) = i :: (i + n) :: go (S i) m
    lut4 : Nat -> LlvmVal -> LlvmVal -> ST s LlvmVal
    lut4 bw ix table = do
      nib <- emitCastInst ctx "zext" ix (LInt bw)
      msk <- emitBinOp ctx "and" nib (mkConstInt bw 15)
      sh  <- emitBinOp ctx "shl" msk (mkConstInt bw 2)
      shifted <- emitBinOp ctx "lshr" table sh
      withLlvmTyVal ctx nd.ty (emitCastInst ctx "trunc" shifted)
    splat : LlvmVal -> ST s LlvmVal
    splat a = withLlvmTyVal ctx nd.ty $ \vTy => do
      let LVec n _ = vTy | _ => failEmitVal ctx (malformed nd)
      r0 <- freshReg ctx "splat.ins"
      emitLine ctx (r0 ++ " = insertelement " ++ showLlvmTy vTy ++ " zeroinitializer, " ++ showTypedVal a ++ ", i32 0")
      r1 <- freshReg ctx "splat"
      emitLine ctx (r1 ++ " = shufflevector " ++ showLlvmTy vTy ++ " " ++ r0 ++ ", " ++ showLlvmTy vTy ++ " zeroinitializer, <" ++ show n ++ " x i32> zeroinitializer")
      pure (mkReg vTy r1)
    zip : String -> (Nat -> Nat) -> LlvmVal -> LlvmVal -> ST s LlvmVal
    zip tag start a b = do
      let LVec n _ = a.ty | _ => failEmitVal ctx (malformed nd)
      r <- freshReg ctx tag
      emitLine ctx (r ++ " = shufflevector " ++ showTypedVal a ++ ", " ++ showTypedVal b ++ ", " ++ fmtZipMask n (start n) n)
      pure (mkReg a.ty r)
    lowering : AluOp -> Lowering s
    lowering AluSqrt = math "sqrt"; lowering AluSin = math "sin"; lowering AluCos = math "cos"
    lowering AluTan = math "tan"; lowering AluASin = math "asin"; lowering AluACos = math "acos"
    lowering AluATan = math "atan"; lowering AluExp = math "exp"; lowering AluLog = math "log"
    lowering AluFloor = math "floor"; lowering AluCeil = math "ceil"; lowering AluPopcnt = math "ctpop"
    lowering AluExp2 = math "exp2"; lowering AluLog2 = math "log2"
    lowering AluNeg = Unary (sized (\bw => emitBinOp ctx "sub" (mkConstInt bw 0)))
    lowering AluBitNot = Unary (sized (\bw, a => emitBinOp ctx "xor" a (mkConstInt bw (-1))))
    lowering AluNot = Unary (\a => emitBinOp ctx "xor" a (boolVal True))
    lowering AluFNeg = Unary (\a => do r <- freshReg ctx "fneg"; emitLine ctx (r ++ " = fneg " ++ showLlvmTy a.ty ++ " " ++ a.repr); pure (mkReg a.ty r))
    lowering AluRecip = Unary (\a => emitBinOp ctx "fdiv" (mkConst a.ty "1.0") a)
    lowering AluRsqrt = Unary (\a => emitIntrinsicCall ctx (IntrMath "sqrt" 1 a.ty) [a] >>= emitBinOp ctx "fdiv" (mkConst a.ty "1.0"))
    lowering AluClz = Unary (\a => emitIntrinsicCall ctx (IntrBitCount True a.ty) [a, boolVal False])
    lowering AluCtz = Unary (\a => emitIntrinsicCall ctx (IntrBitCount False a.ty) [a, boolVal False])
    lowering AluBswap = Unary (\a => ifST (a.ty == lI8) (pure a) (emitIntrinsicCall ctx (IntrBswap a.ty) [a]))
    lowering AluSplat = Unary splat
    lowering AluAdd = binary "add"; lowering AluSub = binary "sub"; lowering AluMul = binary "mul"
    lowering AluUDiv = binary "udiv"; lowering AluURem = binary "urem"
    lowering AluFAdd = binary "fadd"; lowering AluFSub = binary "fsub"; lowering AluFMul = binary "fmul"; lowering AluFDiv = binary "fdiv"
    lowering AluAnd = binary "and"; lowering AluOr = binary "or"; lowering AluXor = binary "xor"
    lowering AluEq = Binary (emitICmp ctx "eq"); lowering AluNe = Binary (emitICmp ctx "ne")
    lowering AluSLt = Binary (emitICmp ctx "slt"); lowering AluSLe = Binary (emitICmp ctx "sle")
    lowering AluULt = Binary (emitICmp ctx "ult"); lowering AluULe = Binary (emitICmp ctx "ule")
    lowering AluFEq = Binary (emitFCmp ctx "oeq"); lowering AluFNe = Binary (emitFCmp ctx "une")
    lowering AluFLt = Binary (emitFCmp ctx "olt"); lowering AluFLe = Binary (emitFCmp ctx "ole")
    lowering AluEuclidDiv = integers (emitEuclid ctx False); lowering AluEuclidMod = integers (emitEuclid ctx True)
    lowering AluFPow = Binary (\a, b => emitIntrinsicCall ctx (IntrMath "pow" 2 a.ty) [a, b])
    lowering AluShlU = integers (emitTotalShift ctx True False); lowering AluShrU = integers (emitTotalShift ctx False False)
    lowering AluShlS = integers (emitSignedShift ctx True); lowering AluShrS = integers (emitSignedShift ctx False)
    lowering AluMin = Binary (emitMinMax ctx True nd.ty); lowering AluMax = Binary (emitMinMax ctx False nd.ty)
    lowering AluRotl = Binary (\a, b => emitIntrinsicCall ctx (IntrFshl a.ty) [a, a, b])
    lowering AluMulHi = integers (emitMulHi ctx nd.ty); lowering AluLut4 = integers lut4
    lowering AluExtract = Binary (\a, b => withLlvmTyVal ctx nd.ty (\lt => do r <- freshReg ctx "vext"; emitLine ctx (r ++ " = extractelement " ++ showTypedVal a ++ ", " ++ showTypedVal b); pure (mkReg lt r)))
    lowering AluZipLo = Binary (zip "ziplo" (const 0)); lowering AluZipHi = Binary (zip "ziphi" (\n => divNatNZ n 2 ItIsSucc))
    lowering AluFma = Ternary (\a, b, c => emitIntrinsicCall ctx (IntrMath "fma" 3 a.ty) [a, b, c])
    lowering (AluLop3 imm) = Ternary (\a, b => sized (emitLop3 ctx imm a b)); lowering AluPrmt = Ternary (emitPrmt ctx)
    lowering AluInsert = Ternary (\a, b, c => do r <- freshReg ctx "vins"; emitLine ctx (r ++ " = insertelement " ++ showTypedVal a ++ ", " ++ showTypedVal b ++ ", " ++ showTypedVal c); pure (mkReg a.ty r))

emitCast : FnCtx s -> UOpNode -> CastOp -> LlvmVal -> ST s LlvmVal
emitCast fc nd castOp srcVal = withLlvmTyVal fc.emit nd.ty $ \dst => do
  let ctx = fc.emit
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
        (case srcTy of
           TInt W64 Signed => do
             sh <- emitBinOp ctx "shl" srcVal (ci64 1)
             rt <- emitBinOp ctx "ashr" sh (ci64 1)
             fits <- emitICmp ctx "eq" rt srcVal
             emitIfElseValue ctx fits "big.ws" (pure sh)
               (declRtSym ctx.mod (RtBigFromInt True) >>= \fn => emitRuntime ctx fn [srcVal])
           TInt W64 Unsigned => do
             fits <- emitICmp ctx "ult" srcVal (ci64 4611686018427387904)
             emitIfElseValue ctx fits "big.wu" (emitBinOp ctx "shl" srcVal (ci64 1))
               (declRtSym ctx.mod (RtBigFromInt False) >>= \fn => emitRuntime ctx fn [srcVal])
           _ => do
             let s = case srcTy of TInt _ Signed => True; _ => False
             w64 <- emitCastInst ctx (if s then "sext" else "zext") srcVal lI64
             emitBinOp ctx "shl" w64 (ci64 1))
        (emitCastInst ctx "fpext" srcVal dst)
    CastNumNarrow => case (srcTy, nd.ty) of
      (TInt _ sign, TChar) => do
        -- Check before truncating. A negative integer sign-extends above
        -- the unsigned limit, as does any nonzero discarded high word.
        x <- emitCastInst ctx (if sign == Signed then "sext" else "zext") srcVal lI64
        inRange <- emitICmp ctx "ult" x (mkConstInt 64 unicodeLimit)
        offsetΔ <- emitBinOp ctx "sub" x (mkConstInt 64 surrogateStart)
        scalar <- emitICmp ctx "uge" offsetΔ (mkConstInt 64 (surrogateEnd - surrogateStart))
        ok <- emitBinOp ctx "and" inRange scalar
        raw <- emitCastInst ctx "trunc" x dst
        emitSelect ctx ok raw (ci32 0)
      (TBig, _) => do
        low <- emitBinOp ctx "and" srcVal (ci64 1)
        isSmall <- emitICmp ctx "eq" low (ci64 0)
        v64 <- emitIfElseValue ctx isSmall "big.ni"
                 (emitBinOpFlags ctx "ashr" "exact" srcVal (ci64 1))
                 (declRtSym ctx.mod RtBigToInt >>= \fn => emitRuntime ctx fn [srcVal])
        emitCastInst ctx "trunc" v64 dst
      _ => emitCastInst ctx "fptrunc" srcVal dst
  where
    -- Conversion truncates, then wraps. LLVM's fptosi and fptoui are
    -- undefined outside the range of the destination, even for finite inputs.
    emitFPToInt : EmitCtx s -> LlvmVal -> LlvmTy -> ST s LlvmVal
    emitFPToInt ctx sv d = do
      fn <- declRtSym ctx.mod RtToInt
      v64 <- emitRuntime ctx fn [sv]
      emitCastInst ctx "trunc" v64 d

findPos : (a -> Bool) -> List a -> Maybe Nat
findPos p = go 0
  where
    go : Nat -> List a -> Maybe Nat
    go _ []        = Nothing
    go i (x :: xs) = if p x then Just i else go (S i) xs

findInlineSlotPos : Nat -> List (Nat, Ty) -> Maybe Nat
findInlineSlotPos target = findPos (\(li, _) => li == target)

withSum : EmitCtx s -> Nat -> (SumLayoutInfo -> ST s LlvmVal) -> ST s LlvmVal
withSum ctx sid k = maybe (failEmitVal ctx (ErrOpenType (TSum sid))) k (findSum sid ctx.mod.layouts)

public export emitField : EmitCtx s -> UOpNode -> (sid, cid, fidx : Nat) -> LlvmVal -> ST s LlvmVal
emitField ctx nd sid cid fidx cell = withSum ctx sid $ \si => withLlvmTyVal ctx nd.ty $ \dstTy =>
  let zeroOrFail : ST s LlvmVal
      zeroOrFail = if dstTy == lI8 then pure unitVal else failEmitVal ctx (malformed nd)
  in case si.repr of
        NullablePtr _ _ (PPDirect payCid pIdx _) =>
          if cid == payCid && fidx == pIdx
            then if cell.ty == dstTy then pure cell else failEmitVal ctx (malformed nd)
            else zeroOrFail
        ScalarBits _ (SDNiche _ payCid pIdx _ _) =>
          if cid == payCid && fidx == pIdx
            then emitCastInst ctx "trunc" cell dstTy
            else zeroOrFail
        ScalarBits pw (SDEither _ idx0 hi0 _ idx1 _) =>
          if cid == 0 && fidx == idx0 then
            emitCastInst ctx "trunc" cell dstTy
          else if cid == 1 && fidx == idx1 then do
            unshifted <- emitBinOpFlags ctx "sub" "nuw" cell (mkConstInt (widthBits pw) hi0)
            emitCastInst ctx "trunc" unshifted dstTy
          else zeroOrFail
        ScalarBits pw (SDBitPacked slots _) =>
          case find (\(li, _, _, _) => li == fidx) slots of
            Just (_, _, off, fbw) => do
              let bw = widthBits pw
              shifted <- if off == 0 then pure cell
                         else emitBinOp ctx "lshr" cell (mkConstInt bw (cast off))
              let needMask = off + fbw < bw && not (fbw == 1 && dstTy == lI1)
              masked  <- if needMask
                           then emitBinOp ctx "and" shifted (mkConstInt bw (pow2Nat fbw - 1))
                           else pure shifted
              emitCastInst ctx "trunc" masked dstTy
            Nothing => zeroOrFail
        InlineUnion UTNone [(onlyIdx, _)] _ =>
          if fidx == onlyIdx
            then if cell.ty == dstTy then pure cell else failEmitVal ctx (malformed nd)
            else zeroOrFail
        InlineUnion UTNone slots _ =>
          maybe zeroOrFail (\pos => emitExtractValue ctx cell pos dstTy) (findInlineSlotPos fidx slots)
        InlineUnion (UTOption _ payCid) slots _ =>
          if cid == payCid
            then maybe zeroOrFail (\pos => emitExtractValue ctx cell (S pos) dstTy) (findInlineSlotPos fidx slots)
            else zeroOrFail
        InlineUnion (UTEither shared) [(idx0, _), (idx1, _)] _ =>
          let want = if cid == 0 then idx0 else idx1
              slot : Nat
              slot = if shared || cid == 0 then 1 else 2
          in if fidx == want
               then emitExtractValue ctx cell slot dstTy
               else zeroOrFail
        _ => case findCtor cid si >>= findLogicalField fidx of
          Nothing => failEmitVal ctx (malformed nd)
          Just slot =>
            ifST (slot.byteSize == 0)
              (pure unitVal)
              (loadDecorated ctx nd.ty cell slot.byteOffset (max (alignBytes slot.align) 1) True True)

public export emitTag : FnCtx s -> UOpNode -> LlvmVal -> ST s LlvmVal
emitTag fc nd cell = do
  let ctx = fc.emit
  mst <- lookupSrcTy fc nd.src
  case mst of
    Just (TSum sid) => withSum ctx sid $ \si => case si.repr of
      Zero => pure (ci32 0)
      HeapCell False _ => pure (ci32 0)
      InlineUnion UTNone _ _ => pure (ci32 0)
      ScalarBits _ (SDBitPacked _ _) => pure (ci32 0)
      ScalarBits _ (SDEnum _) => emitCastInst ctx "zext" cell lI32
      NullablePtr atomCid _ (PPDirect payCid _ pty) => do
        isNil <- emitICmp ctx "eq" cell (nullOptionVal pty)
        emitSelect ctx isNil (ci32 atomCid) (ci32 payCid)
      ScalarBits nw (SDNiche atomCid payCid _ _ hi) => do
        isAtom <- emitICmp ctx "eq" cell (mkConstInt (widthBits nw) hi)
        emitSelect ctx isAtom (ci32 atomCid) (ci32 payCid)
      ScalarBits pw (SDEither _ _ hi0 _ _ _) => do
        isRight <- emitICmp ctx "uge" cell (mkConstInt (widthBits pw) hi0)
        emitCastInst ctx "zext" isRight lI32
      InlineUnion (UTOption atomCid payCid) _ _ => do
        tag8 <- emitExtractValue ctx cell 0 lI8
        ifST (atomCid == 0 && payCid == 1)
          (emitCastInst ctx "zext" tag8 lI32)
          (do isAtom <- emitICmp ctx "eq" tag8 (mkConstInt 8 0)
              emitSelect ctx isAtom (ci32 atomCid) (ci32 payCid))
      InlineUnion (UTEither _) _ _ => emitExtractValue ctx cell 0 lI8 >>= \t => emitCastInst ctx "zext" t lI32
      NullablePtr atomCid lim (PPBoxed payload) =>
        ifST (lim == 1)
          (emitICmp ctx "eq" cell nullPtr >>= \isNil => emitSelect ctx isNil (ci32 atomCid) (ci32 payload))
          (do word <- emitCastInst ctx "ptrtoint" cell lI64
              low <- emitICmp ctx "ult" word (ci64 lim)
              tag <- emitCastInst ctx "trunc" word lI32
              emitSelect ctx low tag (ci32 payload))
      HeapCell True _ => loadCtorTag ctx cell si
    other => failEmitVal ctx (ErrTypeMismatch nd.nodeId (TCRInvalidTag (toList other)))

-- Descriptors stay in the lexical graph. No interior pointer can be
-- mistaken for the owner of the backing storage by a call or release.
public export
emitArrayView : FnCtx s -> UOpNode -> ST s ()
emitArrayView fc nd = do
  let views = fc.emit.mod.scratch.views
  Just view <- pure (viewLayout nd) | Nothing => recordError fc.emit.mod (malformed nd)
  parent <- lookupST views view.base
  insertST views nd.nodeId (attachParent view parent)

export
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
  view <- lookupST ctx.mod.scratch.views buf
  let raw = maybe buf (.base) view
  Just arrTy <- lookupValueTy fc raw | Nothing => failEmitVal ctx (ErrMissingNode raw)
  cell <- get raw
  count <- loadInv ctx lI64 cell cellHeaderBytes wordBytes
  i <- case view of
    Nothing => denseIndex ctx get require cell count indices
    Just v => viewIndex ctx nd get require count v indices
  let slot = slotLayout lays nd.ty
  ep <- emitElemPtr ctx cell i slot (arrayHeaderBytes arrTy)
  loadDecorated ctx nd.ty ep 0 (slotAlign slot) False False

public export
emitScalar : FnCtx s -> UOpNode -> List LlvmVal -> ST s LlvmVal
emitScalar fc nd srcs = let ctx = fc.emit in case (nd.instr, srcs) of
  (InstConst cv, _) => emitConst ctx nd cv
  (InstAlu aluOp, _) => emitAlu fc nd aluOp srcs
  (InstCast castOp, [a]) => emitCast fc nd castOp a
  (InstWhere, [c, t, f]) => emitSelect ctx c t f
  _ => failEmitVal ctx (malformed nd)
