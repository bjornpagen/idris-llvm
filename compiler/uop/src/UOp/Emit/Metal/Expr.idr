-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Apple Metal expressions and ordered array reads.
module UOp.Emit.Metal.Expr

import Data.Bits
import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Data.String
import UOp.Arena
import UOp.Bits
import UOp.Emit.GpuCommon
import UOp.Emit.Metal.Types
import UOp.Op
import UOp.Typed
import UOp.Types

%default total

-- Negative counts reverse direction. Negate in the unsigned word, so
-- even the most negative count has a representable magnitude.
shiftExpr : Width -> Signedness -> Bool -> String -> String -> String
shiftExpr w sign left x y = mslWrap (TInt w sign) $ \word =>
  let size = show (widthBits w)
      clipped = word (show (minus (widthBits w) 1))
      logical = \op, n => "(" ++ n ++ " >= " ++ size ++ "u ? 0u : " ++ word x ++ op ++ n ++ ")"
      shl = logical " << "
      shr = if sign == Unsigned then logical " >> "
            else \n => word (x ++ " >> min(" ++ n ++ ", " ++ clipped ++ ")")
      (pos, neg) = if left then (shl, shr) else (shr, shl)
      n = word y
  in if sign == Unsigned then pos n
     else "(" ++ y ++ " < 0 ? " ++ neg ("(-" ++ n ++ ")") ++ " : " ++ pos n ++ ")"

byteSwap : Ty -> String -> String
byteSwap (TInt W8 _) a = a
byteSwap t a =
  let bits = "as_type<uint2>(" ++ a ++ ")"
      rev = \lane => "as_type<uint>(as_type<uchar4>(" ++ bits ++ lane ++ ").wzyx)"
      bytes = case t of
        TInt W16 _ => "as_type<uchar2>(" ++ a ++ ").yx"
        TInt W32 _ => "as_type<uchar4>(" ++ a ++ ").wzyx"
        _ => "uint2(" ++ rev ".y" ++ ", " ++ rev ".x" ++ ")"
  in "as_type<" ++ mslType t ++ ">(" ++ bytes ++ ")"

reinterpret : (0 src : Ty) -> (dst : Ty) -> (0 valid : CanBitcast src dst) -> String -> String
reinterpret _ dst _ x = "as_type<" ++ mslType dst ++ ">(" ++ x ++ ")"

-- Extensions select the interpretation of the source bits independently
-- of their storage type. Reinterpret at the original width before Metal
-- can promote a narrow operand.
wordView : Signedness -> UOpId -> Ty -> String -> Either MetalFault String
wordView sign _ (TInt w stored) x =
  Right (if sign == stored then x else reinterpret (TInt w stored) (TInt w sign) BitcastIntSign x)
wordView _ u t _ = Left (MetalIntegerOperand u t)

emitAluExpr : MetalState -> UOpNode -> AluOp -> Either MetalFault String
emitAluExpr st nd op =
  let ty = nd.ty
      one : String -> String -> Either MetalFault String
      one = \f, a => Right (f ++ "(" ++ a ++ ")")
      two : String -> String -> String -> Either MetalFault String
      two = \s, a, b => Right ("(" ++ a ++ " " ++ s ++ " " ++ b ++ ")")
      call = \f, a, b => one f (a ++ ", " ++ b)
      cmp = \s, a, b => two s ("::idris_cmp(" ++ a ++ ", " ++ b ++ ")") "0"
      -- Arithmetic sign operations can flush subnormal inputs with either sign.
      neg = \x => if ty == TF32 then "as_type<float>(as_type<uint>(" ++ x ++ ") ^ 0x80000000u)"
                  else "as_type<" ++ mslType ty ++ ">(ushort(as_type<ushort>(" ++ x ++ ") ^ 0x8000u))"
      divide = if ty == TF16 then two "/" else call "::idris_div"
      unit = mslType ty ++ "(1.0f)"
      integral = \f, x => one (mslType ty) (f ++ "(::idris_integral(float(" ++ x ++ ")))")
  in do
  srcs <- traverse (lookupVarM st) nd.src
  case (op, srcs) of
    (AluNeg, [a])    => Right (mslArithmetic ty "-" "0" a)
    (AluFNeg, [a])   => Right (neg a)
    (AluBitNot, [a]) => one "~" a
    (AluNot, [a])    => one "!" a
    (AluSqrt, [a])   => one "::idris_sqrt" a
    (AluExp, [a])    => one (if ty == TBF16 then "::idris_exp" else "exp") a
    (AluFloor, [a])  => integral "floor" a
    (AluCeil, [a])   => integral "ceil" a
    (AluPopcnt, [a]) => one "popcount" a
    (AluRsqrt, [a])  => two "/" unit ("::idris_sqrt(" ++ a ++ ")")
    (AluBswap, [a])  => Right (byteSwap ty a)
    (AluSplat, [a])  => one (mslType ty) a
    (AluRecip, [a])  => divide unit a
    (_, [a]) => if elem op [AluSin, AluCos, AluTan, AluASin, AluACos, AluATan, AluLog, AluClz, AluCtz, AluExp2, AluLog2]
                   then one (aluOpName op) a else Left (MetalDevice (UnsupportedAlu nd.nodeId op ty 1))
    (AluSub, [a,b])  => Right (mslArithmetic ty "-" a b)
    (AluFSub, [a,b]) => if ty == TF32 then call "::idris_add" a (neg b) else two "-" a b
    (AluUDiv, [a,b]) => two "/" a b
    (AluFDiv, [a,b]) => divide a b
    (AluURem, [a,b]) => two "%" a b
    (AluExtract, [a,b]) => Right ("(" ++ a ++ "[" ++ b ++ "])")
    (AluFPow, [a,b]) => call "pow" a b
    (AluRotl, [a,b]) => call "rotate" a b
    (AluMulHi, [a,b]) => call "mulhi" a b
    (AluFEq, [a,b]) => cmp "==" a b
    (AluFNe, [a,b]) => cmp "!=" a b
    (AluFLt, [a,b]) => cmp "<" a b
    (AluFLe, [a,b]) => cmp "<=" a b
    (AluEq, [a,b]) => two "==" a b
    (AluNe, [a,b]) => two "!=" a b
    (AluSLt, [a,b]) => two "<" a b
    (AluULt, [a,b]) => two "<" a b
    (AluSLe, [a,b]) => two "<=" a b
    (AluULe, [a,b]) => two "<=" a b
    (_, [a,b]) => case binaryArithmetic op ty of
      Just (Combine step) => Right (mslCombine step a b)
      Just (ShiftBits w sign left) => Right (shiftExpr w sign left a b)
      Nothing => Left (MetalDevice (UnsupportedAlu nd.nodeId op ty 2))
    (AluFma, [a,b,c]) => if ty == TBF16
      then Left (MetalBf16Fma nd.nodeId)
      else one "fma" (a ++ ", " ++ b ++ ", " ++ c)
    (AluLop3 imm, [a,b,c]) =>
      let bit = \i, m, x => if (i .&. m) /= 0 then x else "(~" ++ x ++ ")"
          term = \i => "(" ++ bit i 4 a ++ " & " ++ bit i 2 b ++ " & " ++ bit i 1 c ++ ")"
          terms = mapMaybe (\(i,m) => if (imm .&. m) == 0 then Nothing else Just (term i))
                           (zip (the (List Integer) [0..7]) [1,2,4,8,16,32,64,128])
      in Right (if isNil terms then "0u" else "(" ++ joinBy " | " terms ++ ")")
    _ => Left (MetalDevice (UnsupportedAlu nd.nodeId op ty (length nd.src)))

-- MIN / -1 wraps to MIN with remainder zero. Correct a negative
-- remainder by subtraction for a negative divisor, never by negating MIN.
euclid : Nat -> UOpNode -> Bool -> MetalState -> Either MetalFault MetalState
euclid indent n modulo st = do
  let [x,y] = n.src | _ => Left (metalArity n)
  a <- lookupVarM st x
  b <- lookupVarM st y
  let v = "v" ++ show n.nodeId
      d = "d" ++ v
      r = "r" ++ v
      decl = "const " ++ mslType n.ty ++ " "
      divisor = "(" ++ a ++ " == " ++ mslIdentity DomainMin n.ty ++ " && " ++ b ++ " == -1) ? 1 : " ++ b
      correction = if modulo then "(" ++ d ++ " > 0 ? " ++ r ++ " + " ++ d ++ " : " ++ r ++ " - " ++ d ++ ")"
                   else "(" ++ a ++ " / " ++ d ++ ") - (" ++ d ++ " > 0 ? 1 : -1)"
      base = if modulo then r else a ++ " / " ++ d
  pure (bindVar n.nodeId v (emitLines indent
    [ decl ++ d ++ " = " ++ divisor ++ ";"
    , decl ++ r ++ " = " ++ a ++ " % " ++ d ++ ";"
    , decl ++ v ++ " = " ++ r ++ " < 0 ? " ++ correction ++ " : " ++ base ++ ";" ] st))

indexExpr : MetalState -> IndexAddress -> Either MetalFault String
indexExpr st (Address base [] []) = (++ "[0]") <$> lookupVarM st base
indexExpr st (Address base origins terms) = do
  b <- lookupVarM st base
  os <- traverse (\u => (\s => "ulong(" ++ s ++ ")") <$> lookupVarM st u) origins
  ts <- traverse (\(i, stride) => [| (\a, s => "ulong(" ++ a ++ ") * ulong(" ++ s ++ ")") (lookupVarM st i) (lookupVarM st stride) |]) terms
  Right (b ++ "[" ++ joinBy " + " (os ++ ts) ++ "]")

bindExpressionM : IndexedGraph -> Nat -> UOpNode -> MetalState -> Either MetalFault MetalState
bindExpressionM ig indent nd st =
    let nm = mslType nd.ty
        vn   = "v" ++ show nd.nodeId
        bindDecl : String -> MetalState
        bindDecl rhs = bindVar nd.nodeId vn (emitLine indent ("const " ++ nm ++ " " ++ vn ++ " = " ++ rhs ++ ";") st)
    in case nd.instr of
         InstConst cv =>
           if nd.ty == TUnit then Right (bindVar nd.nodeId "0u" st)
           else let lit = formatConstLit cv
                in Right (if nd.ty == TF64 then bindVar nd.nodeId lit st else bindDecl lit)
         InstAlu AluEuclidDiv => euclid indent nd False st
         InstAlu AluEuclidMod => euclid indent nd True st
         InstAlu op => bindDecl <$> emitAluExpr st nd op
         InstCast cop => do
           -- Match PTX: unguarded runtime FP->Int conversion is UB on NaN/Inf/OOB.
           when (castNeedsFinite cop) (Left (MetalDevice (UnsupportedOp nd.nodeId nd.op)))
           let [s0] = nd.src | _ => Left (metalArity nd)
           srcTy <- mapFst MetalDevice (valueTyM ig s0)
           x <- lookupVarM st s0
           let convert = \v => bindDecl ("static_cast<" ++ nm ++ ">(" ++ v ++ ")")
               extend = \sign => convert <$> wordView sign s0 srcTy x
           case cop of
             CastBitcast => case decideBitcast srcTy nd.ty of
               Just ok => Right (bindDecl (reinterpret srcTy nd.ty ok x))
               Nothing => Left (MetalDevice (BadBitcast nd.nodeId srcTy nd.ty))
             CastZExt => extend Unsigned
             CastSExt => extend Signed
             _ => Right (convert x)
         InstWhere => do
           let [c, t, f] = nd.src | _ => Left (metalArity nd)
           sc <- lookupVarM st c
           st_ <- lookupVarM st t
           sf <- lookupVarM st f
           Right (bindDecl ("select(" ++ sf ++ ", " ++ st_ ++ ", " ++ sc ++ ")"))
         InstArrayView _ => do
           view <- mapFst MetalDevice (gpuView ig nd.nodeId)
           vb <- lookupVarM st view.base
           pure (bindVar nd.nodeId vb st)
         InstArrayIndex => do
           let arr :: ix = nd.src | [] => Left (metalArity nd)
           addr <- mapFst (MetalDevice . DeviceAddress) (indexAddress (SM.lookup arr ig.views) arr ix)
           expr <- indexExpr st addr
           pure (bindDecl expr)
         _ => Left (MetalDevice (UnsupportedOp nd.nodeId nd.op))

-- Anchored statements may already have a binding. Recipe demand has
-- checked this before descending into the operands of each missing node.
export
emitExpressionM : GpuArtifact p -> Nat -> UOpNode -> MetalState -> Either MetalFault MetalState
emitExpressionM a indent nd st =
  if isEmitted st nd.nodeId then Right st else bindExpressionM (indexKernel (artifactSpec a)) indent nd st

export
demandM : GpuArtifact p -> Nat -> List UOpId -> MetalState -> Either MetalFault MetalState
demandM a indent = demandGpu MetalDevice a isEmitted (bindExpressionM (indexKernel (artifactSpec a)) indent)

export
emitStmtsSpanM : GpuArtifact p -> List UOpId -> Nat ->
                 (UOpNode -> Nat -> MetalState -> Either MetalFault MetalState) ->
                 MetalState -> Either MetalFault MetalState
emitStmtsSpanM a stmts indent emitStmtFn st0 =
  foldlM (\st, sid => do
    Just n <- pure (findNodeM (indexKernel (artifactSpec a)) sid) | Nothing => Left (MetalDevice (MissingStatement sid))
    emitStmtFn n indent st) st0 stmts
