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
import UOp.Emit.GpuCommon
import UOp.Emit.Metal.Types
import UOp.Op
import UOp.Typed
import UOp.Types

%default total

data MslAluForm = MUnPfx String | MUnFn String | MBinOp String | MBinFn String

mslAluTable : AluOp -> Maybe MslAluForm
mslAluTable AluNeg    = Just (MUnPfx "-")
mslAluTable AluFNeg   = Just (MUnPfx "-")
mslAluTable AluBitNot = Just (MUnPfx "~")
mslAluTable AluNot    = Just (MUnPfx "!")
mslAluTable AluSqrt   = Just (MUnFn "sqrt")
mslAluTable AluSin    = Just (MUnFn "sin")
mslAluTable AluCos    = Just (MUnFn "cos")
mslAluTable AluTan    = Just (MUnFn "tan")
mslAluTable AluASin   = Just (MUnFn "asin")
mslAluTable AluACos   = Just (MUnFn "acos")
mslAluTable AluATan   = Just (MUnFn "atan")
mslAluTable AluExp    = Just (MUnFn "exp")
mslAluTable AluLog    = Just (MUnFn "log")
mslAluTable AluFloor  = Just (MUnFn "floor")
mslAluTable AluCeil   = Just (MUnFn "ceil")
mslAluTable AluPopcnt = Just (MUnFn "popcount")
mslAluTable AluClz    = Just (MUnFn "clz")
mslAluTable AluCtz    = Just (MUnFn "ctz")
mslAluTable AluExp2   = Just (MUnFn "exp2")
mslAluTable AluLog2   = Just (MUnFn "log2")
mslAluTable AluRsqrt  = Just (MUnFn "rsqrt")
mslAluTable AluAdd    = Just (MBinOp "+")
mslAluTable AluFAdd   = Just (MBinOp "+")
mslAluTable AluSub    = Just (MBinOp "-")
mslAluTable AluFSub   = Just (MBinOp "-")
mslAluTable AluMul    = Just (MBinOp "*")
mslAluTable AluFMul   = Just (MBinOp "*")
mslAluTable AluUDiv   = Just (MBinOp "/")
mslAluTable AluFDiv   = Just (MBinOp "/")
mslAluTable AluURem   = Just (MBinOp "%")
mslAluTable AluAnd    = Just (MBinOp "&")
mslAluTable AluOr     = Just (MBinOp "|")
mslAluTable AluXor    = Just (MBinOp "^")
mslAluTable AluShlS   = Just (MBinOp "<<")
mslAluTable AluShlU   = Just (MBinOp "<<")
mslAluTable AluShrS   = Just (MBinOp ">>")
mslAluTable AluShrU   = Just (MBinOp ">>")
mslAluTable AluEq     = Just (MBinOp "==")
mslAluTable AluFEq    = Just (MBinOp "==")
mslAluTable AluNe     = Just (MBinOp "!=")
mslAluTable AluFNe    = Just (MBinOp "!=")
mslAluTable AluSLt    = Just (MBinOp "<")
mslAluTable AluULt    = Just (MBinOp "<")
mslAluTable AluFLt    = Just (MBinOp "<")
mslAluTable AluSLe    = Just (MBinOp "<=")
mslAluTable AluULe    = Just (MBinOp "<=")
mslAluTable AluFLe    = Just (MBinOp "<=")
mslAluTable AluFPow   = Just (MBinFn "pow")
mslAluTable AluMin    = Just (MBinFn "min")
mslAluTable AluMax    = Just (MBinFn "max")
mslAluTable AluRotl   = Just (MBinFn "rotate")
mslAluTable AluMulHi  = Just (MBinFn "mulhi")
mslAluTable _         = Nothing

argAt : MetalState -> List UOpId -> Nat -> String
argAt st srcs i = maybe "0" (nameOf st) (listNth i srcs)

emitAluExpr : MetalState -> UOpNode -> AluOp -> Either String String
emitAluExpr st nd aop =
      let a = argAt st nd.src 0
          b = argAt st nd.src 1
          c = argAt st nd.src 2
      in case mslAluTable aop of
           Just (MUnPfx s) => Right ("(" ++ s ++ a ++ ")")
           Just (MUnFn s)  => Right (s ++ "(" ++ a ++ ")")
           Just (MBinOp s) => Right ("(" ++ a ++ " " ++ s ++ " " ++ b ++ ")")
           Just (MBinFn s) => Right (s ++ "(" ++ a ++ ", " ++ b ++ ")")
           Nothing => case aop of
             AluRecip =>
               Right ("(" ++ (mslTyInfo nd.ty).name ++ "(1.0f) / " ++ a ++ ")")
             AluBswap =>
               Right ("(((" ++ a ++ " & 0xFFu) << 24) | ((" ++ a ++ " & 0xFF00u) << 8) | (("
                      ++ a ++ " >> 8) & 0xFF00u) | ((" ++ a ++ " >> 24) & 0xFFu))")
             AluLop3 imm =>
               let na = "(~" ++ a ++ ")"; nb = "(~" ++ b ++ ")"; nc = "(~" ++ c ++ ")"
                   terms : List String
                   terms = catMaybes
                     [ if (imm .&. 0x01) /= 0 then Just ("(" ++ na ++ " & " ++ nb ++ " & " ++ nc ++ ")") else Nothing
                     , if (imm .&. 0x02) /= 0 then Just ("(" ++ na ++ " & " ++ nb ++ " & " ++ c  ++ ")") else Nothing
                     , if (imm .&. 0x04) /= 0 then Just ("(" ++ na ++ " & " ++ b  ++ " & " ++ nc ++ ")") else Nothing
                     , if (imm .&. 0x08) /= 0 then Just ("(" ++ na ++ " & " ++ b  ++ " & " ++ c  ++ ")") else Nothing
                     , if (imm .&. 0x10) /= 0 then Just ("(" ++ a  ++ " & " ++ nb ++ " & " ++ nc ++ ")") else Nothing
                     , if (imm .&. 0x20) /= 0 then Just ("(" ++ a  ++ " & " ++ nb ++ " & " ++ c  ++ ")") else Nothing
                     , if (imm .&. 0x40) /= 0 then Just ("(" ++ a  ++ " & " ++ b  ++ " & " ++ nc ++ ")") else Nothing
                     , if (imm .&. 0x80) /= 0 then Just ("(" ++ a  ++ " & " ++ b  ++ " & " ++ c  ++ ")") else Nothing
                     ]
               in case terms of
                    [] => Right "0u"
                    ts => Right ("(" ++ joinBy " | " ts ++ ")")
             AluSplat =>
               Right ((mslTyInfo nd.ty).name ++ "(" ++ a ++ ")")
             AluExtract =>
               Right ("(" ++ a ++ "[" ++ b ++ "])")
             AluFma =>
               if nd.ty == TBF16
                 then Right ("bfloat(fma(float(" ++ a ++ "), float(" ++ b ++ "), float(" ++ c ++ ")))")
                 else Right ("fma(" ++ a ++ ", " ++ b ++ ", " ++ c ++ ")")
             _ => Left ("unsupported ALU op in Metal emitter: " ++ aluOpName aop)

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
indexExpr st (Address base offset origins terms) =
  let word = \u => "ulong(" ++ nameOf st u ++ ")"
      term = \(i, stride) => word i ++ " * " ++ word stride
      linear = joinBy " + " (map word (offset :: origins) ++ map term terms)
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
         InstAlu op => bindDecl <$> emitAluExpr st nd op
         InstCast cop =>
           case nd.src of
             [s0] => do
               srcTy <- valueTyM ig s0
               let sBitW = (mslTyInfo srcTy).bitWidth
                   isBit = cop == CastBitcast && sBitW == info.bitWidth
                   opStr = if isBit then "as_type<" else "static_cast<"
               Right (bindDecl (opStr ++ info.name ++ ">(" ++ nameOf st s0 ++ ")"))
             _ => Left "cast missing operand"
         InstWhere =>
           case nd.src of
             [c, t, f] => Right (bindDecl ("select(" ++ nameOf st f ++ ", " ++ nameOf st t ++ ", " ++ nameOf st c ++ ")"))
             _         => Left "where expects 3 operands"
         InstArrayView rank => do
           view <- gpuView st.views rank nd.src
           pure (bindVar nd.nodeId (nameOf st view.base) ({ views $= SM.insert nd.nodeId view } st))
         InstArrayIndex => do
           let arr :: ix = nd.src | [] => Left "array_index missing buffer"
           bindDecl . indexExpr st <$> indexAddress (SM.lookup arr st.views) arr ix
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
