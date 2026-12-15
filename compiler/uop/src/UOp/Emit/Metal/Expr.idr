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
  in "as_type<" ++ (mslTyInfo t).name ++ ">(" ++ bytes ++ ")"

reinterpret : (0 src : Ty) -> (dst : Ty) -> (0 valid : CanBitcast src dst) -> String -> String
reinterpret _ dst _ x = "as_type<" ++ (mslTyInfo dst).name ++ ">(" ++ x ++ ")"

-- Comparisons and extensions select the interpretation of the source
-- bits independently of their storage type. Reinterpret at the original
-- width before Metal can promote a narrow operand.
wordView : Signedness -> Ty -> Either String (String -> String)
wordView sign (TInt w stored) =
  if sign == stored then Right id
  else Right (reinterpret (TInt w stored) (TInt w sign) BitcastIntSign)
wordView _ t = Left ("expected an integer operand, got " ++ show t)

emitAluExpr : IndexedGraph -> MetalState -> UOpNode -> AluOp -> Either String String
emitAluExpr ig st nd op =
  let ty = nd.ty
      one : String -> String -> Either String String
      one = \f, a => Right (f ++ "(" ++ a ++ ")")
      two : String -> String -> String -> Either String String
      two = \s, a, b => Right ("(" ++ a ++ " " ++ s ++ " " ++ b ++ ")")
      order : Signedness -> String -> String -> String -> Either String String
      order = \sign, cmp, a, b => do
        x :: _ <- pure nd.src | [] => Left "comparison missing operands"
        view <- valueTyM ig x >>= wordView sign
        two cmp (view a) (view b)
      call = \f, a, b => one f (a ++ ", " ++ b)
  in case (op, map (nameOf st) nd.src) of
    (AluNeg, [a])    => Right (mslArithmetic ty "-" "0" a)
    (AluFNeg, [a])   => one "-" a
    (AluBitNot, [a]) => one "~" a
    (AluNot, [a])    => one "!" a
    (AluSqrt, [a])   => one "sqrt" a
    (AluSin, [a])    => one "sin" a
    (AluCos, [a])    => one "cos" a
    (AluTan, [a])    => one "tan" a
    (AluASin, [a])   => one "asin" a
    (AluACos, [a])   => one "acos" a
    (AluATan, [a])   => one "atan" a
    (AluExp, [a])    => one "exp" a
    (AluLog, [a])    => one "log" a
    (AluFloor, [a])  => one "floor" a
    (AluCeil, [a])   => one "ceil" a
    (AluPopcnt, [a]) => one "popcount" a
    (AluClz, [a])    => one "clz" a
    (AluCtz, [a])    => one "ctz" a
    (AluExp2, [a])   => one "exp2" a
    (AluLog2, [a])   => one "log2" a
    (AluRsqrt, [a])  => one "rsqrt" a
    (AluBswap, [a])  => Right (byteSwap ty a)
    (AluSplat, [a])  => one (mslTyInfo ty).name a
    (AluRecip, [a])  => two "/" ((mslTyInfo ty).name ++ "(1.0f)") a
    (AluSub, [a,b])  => Right (mslArithmetic ty "-" a b)
    (AluFSub, [a,b]) => two "-" a b
    (AluUDiv, [a,b]) => two "/" a b
    (AluFDiv, [a,b]) => two "/" a b
    (AluURem, [a,b]) => two "%" a b
    (AluEq, [a,b])   => two "==" a b
    (AluFEq, [a,b])  => two "==" a b
    (AluNe, [a,b])   => two "!=" a b
    (AluFNe, [a,b])  => two "!=" a b
    (AluSLt, [a,b])  => order Signed "<" a b
    (AluULt, [a,b])  => order Unsigned "<" a b
    (AluFLt, [a,b])  => two "<" a b
    (AluSLe, [a,b])  => order Signed "<=" a b
    (AluULe, [a,b])  => order Unsigned "<=" a b
    (AluFLe, [a,b])  => two "<=" a b
    (AluFPow, [a,b]) => call "pow" a b
    (AluRotl, [a,b]) => call "rotate" a b
    (AluMulHi, [a,b]) => call "mulhi" a b
    (AluExtract, [a,b]) => Right ("(" ++ a ++ "[" ++ b ++ "])")
    (_, [a,b]) => case binaryArithmetic op ty of
      Just (Combine step) => Right (mslCombine step a b)
      Just (ShiftBits w sign left) => Right (shiftExpr w sign left a b)
      Nothing => Left ("unsupported binary Metal operation " ++ aluOpName op)
    (AluFma, [a,b,c]) => if ty == TBF16
      then Right ("bfloat(fma(float(" ++ a ++ "), float(" ++ b ++ "), float(" ++ c ++ ")))")
      else one "fma" (a ++ ", " ++ b ++ ", " ++ c)
    (AluLop3 imm, [a,b,c]) =>
      let bit = \i, m, x => if (i .&. m) /= 0 then x else "(~" ++ x ++ ")"
          term = \i => "(" ++ bit i 4 a ++ " & " ++ bit i 2 b ++ " & " ++ bit i 1 c ++ ")"
          terms = mapMaybe (\(i,m) => if (imm .&. m) == 0 then Nothing else Just (term i))
                           (zip (the (List Integer) [0..7]) [1,2,4,8,16,32,64,128])
      in Right (if isNil terms then "0u" else "(" ++ joinBy " | " terms ++ ")")
    _ => Left ("unsupported Metal operation or arity: " ++ aluOpName op)

-- MIN / -1 wraps to MIN with remainder zero. Correct a negative
-- remainder by subtraction for a negative divisor, never by negating MIN.
euclid : Nat -> UOpNode -> Bool -> MetalState -> Either String MetalState
euclid indent n modulo st = do
  let [x,y] = n.src | _ => Left "signed division requires two operands"
  let a = nameOf st x
      b = nameOf st y
      v = "v" ++ show n.nodeId
      d = "d" ++ v
      r = "r" ++ v
      decl = "const " ++ (mslTyInfo n.ty).name ++ " "
      divisor = "(" ++ a ++ " == " ++ mslIdentity DomainMin n.ty ++ " && " ++ b ++ " == -1) ? 1 : " ++ b
      correction = if modulo then "(" ++ d ++ " > 0 ? " ++ r ++ " + " ++ d ++ " : " ++ r ++ " - " ++ d ++ ")"
                   else "(" ++ a ++ " / " ++ d ++ ") - (" ++ d ++ " > 0 ? 1 : -1)"
      base = if modulo then r else a ++ " / " ++ d
  pure (bindVar n.nodeId v (emitLines indent
    [ decl ++ d ++ " = " ++ divisor ++ ";"
    , decl ++ r ++ " = " ++ a ++ " % " ++ d ++ ";"
    , decl ++ v ++ " = " ++ r ++ " < 0 ? " ++ correction ++ " : " ++ base ++ ";" ] st))

indexExpr : MetalState -> IndexAddress -> String
indexExpr st (Address base [] []) = nameOf st base ++ "[0]"
indexExpr st (Address base origins terms) =
  let word = \u => "ulong(" ++ nameOf st u ++ ")"
      term = \(i, stride) => word i ++ " * " ++ word stride
      linear = joinBy " + " (map word origins ++ map term terms)
  in nameOf st base ++ "[" ++ linear ++ "]"

public export
emitExpressionM : IndexedGraph -> Nat -> UOpNode -> MetalState -> Either String MetalState
emitExpressionM ig indent nd st =
  if isEmitted st nd.nodeId then Right st
  else
    let info = mslTyInfo nd.ty
        vn   = "v" ++ show nd.nodeId
        bindDecl : String -> MetalState
        bindDecl rhs = bindVar nd.nodeId vn (emitLine indent ("const " ++ info.name ++ " " ++ vn ++ " = " ++ rhs ++ ";") st)
    in case nd.instr of
         InstConst cv =>
           if nd.ty == TUnit then Right (bindVar nd.nodeId "0u" st)
           else let lit = formatConstLit cv nd.ty
                in Right (if nd.ty == TF64 then bindVar nd.nodeId lit st else bindDecl lit)
         InstAlu AluEuclidDiv => euclid indent nd False st
         InstAlu AluEuclidMod => euclid indent nd True st
         InstAlu op => bindDecl <$> emitAluExpr ig st nd op
         InstCast cop =>
           case nd.src of
             [s0] => do
               srcTy <- valueTyM ig s0
               let x = nameOf st s0
                   convert = \v => bindDecl ("static_cast<" ++ info.name ++ ">(" ++ v ++ ")")
               case cop of
                 CastBitcast => case decideBitcast srcTy nd.ty of
                   Just ok => Right (bindDecl (reinterpret srcTy nd.ty ok x))
                   Nothing => Left "invalid Metal bitcast"
                 CastZExt => (\view => convert (view x)) <$> wordView Unsigned srcTy
                 CastSExt => (\view => convert (view x)) <$> wordView Signed srcTy
                 _ => Right (convert x)
             _ => Left "cast missing operand"
         InstWhere =>
           case nd.src of
             [c, t, f] => Right (bindDecl ("select(" ++ nameOf st f ++ ", " ++ nameOf st t ++ ", " ++ nameOf st c ++ ")"))
             _         => Left "where expects 3 operands"
         InstArrayView _ => do
           view <- gpuView ig nd.nodeId
           pure (bindVar nd.nodeId (nameOf st view.base) st)
         InstArrayIndex => do
           let arr :: ix = nd.src | [] => Left "array_index missing buffer"
           bindDecl . indexExpr st <$> indexAddress (SM.lookup arr ig.views) arr ix
         _ => Left ("unsupported Metal expression: " ++ opName nd.op)

export
demandM : FnGraph -> IndexedGraph -> Nat -> List UOpId -> MetalState -> Either String MetalState
demandM fg ig indent = demandGpu fg ig isEmitted (emitExpressionM ig indent)

public export
emitStmtsSpanM : IndexedGraph -> List UOpId -> Nat ->
                 (UOpNode -> Nat -> MetalState -> Either String MetalState) ->
                 MetalState -> Either String MetalState
emitStmtsSpanM ig stmts indent emitStmtFn st0 = foldlM step st0 stmts
  where
    step : MetalState -> UOpId -> Either String MetalState
    step st sid = do
      Just n <- pure (findNodeM ig sid) | Nothing => Left ("missing Metal statement v" ++ show sid)
      emitStmtFn n indent st
