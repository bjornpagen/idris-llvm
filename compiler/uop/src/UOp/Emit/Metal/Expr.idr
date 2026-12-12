-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Apple Metal (MSL) pure expression lowering: data-driven ALU ops, casts,
||| selects, array views/indexing, and bounded pure-DAG scheduling.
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

public export
emitAluExpr : MetalState -> UOpNode -> Either String String
emitAluExpr st nd =
  case nd.arg of
    ArgAlu aop =>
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
             AluEuclidDiv =>
               Right ("((" ++ a ++ " % " ++ b ++ " < 0) ? ((" ++ a ++ " / " ++ b ++ ") - (("
                      ++ b ++ " > 0) ? 1 : -1)) : (" ++ a ++ " / " ++ b ++ "))")
             AluEuclidMod =>
               Right ("(((" ++ a ++ " % " ++ b ++ ") < 0) ? ((" ++ a ++ " % " ++ b ++ ") + (("
                      ++ b ++ " > 0) ? " ++ b ++ " : -" ++ b ++ ")) : (" ++ a ++ " % " ++ b ++ "))")
             _ => Left ("unsupported ALU op in Metal emitter: " ++ aluOpName aop)
    _ => Left "malformed Alu node payload"

public export
indexExpr : MetalState -> UOpId -> List UOpId -> String
indexExpr st arrId idxs =
  case SM.lookup arrId st.views of
    Just vi =>
      let off = foldl (\acc, (ix, str) => acc ++ " + (" ++ nameOf st ix ++ " * " ++ nameOf st str ++ ")")
                      (nameOf st vi.offset) (zip idxs vi.strides)
      in nameOf st vi.base ++ "[" ++ off ++ "]"
    Nothing =>
      case idxs of
        []        => nameOf st arrId ++ "[0]"
        (i0 :: is) =>
          let flat = foldl (\acc, ix => "((" ++ acc ++ ") + " ++ nameOf st ix ++ ")") (nameOf st i0) is
          in nameOf st arrId ++ "[" ++ flat ++ "]"

public export
recordArrayViewM : UOpNode -> MetalState -> Either String MetalState
recordArrayViewM nd st =
  case nd.arg of
    ArgArrayView rk =>
      if length nd.src < 2 + rk * 2 then Left "array_view operand mismatch"
      else case nd.src of
        (base :: off :: rest) =>
          let strides = take rk (drop rk rest)
              vi = MkArrayViewInfo base off strides
              st1 = { views := SM.insert nd.nodeId vi st.views } st
          in Right (bindVar nd.nodeId (nameOf st base) st1)
        _ => Left "array_view missing base/offset"
    _ => Left "malformed array_view payload"

public export
emitPureNode : IndexedGraph -> Nat -> UOpNode -> MetalState -> Either String MetalState
emitPureNode ig indent nd st =
  if isEmitted st nd.nodeId then Right st
  else
    let info = mslTyInfo nd.ty
        vn   = "v" ++ show nd.nodeId
        bindDecl : String -> MetalState
        bindDecl rhs = bindVar nd.nodeId vn (emitLine indent ("const " ++ info.name ++ " " ++ vn ++ " = " ++ rhs ++ ";") st)
    in case nd.op of
         OpConst =>
           if nd.ty == TUnit then Right (bindVar nd.nodeId "0u" st)
           else case nd.arg of
             ArgConst cv =>
               let lit = formatConstLit cv nd.ty
               in Right (if nd.ty == TF64 then bindVar nd.nodeId lit st else bindDecl lit)
             _           => Left "const missing ArgConst payload"
         OpAlu => do
           expr <- emitAluExpr st nd
           Right (bindDecl expr)
         OpCast =>
           case (nd.src, nd.arg) of
             (s0 :: _, ArgCast cop) =>
               let sBitW = maybe 0 (\sn => (mslTyInfo sn.ty).bitWidth) (findNodeM ig s0)
                   isBit = cop == CastBitcast && sBitW == info.bitWidth
                   opStr = if isBit then "as_type<" else "static_cast<"
               in Right (bindDecl (opStr ++ info.name ++ ">(" ++ nameOf st s0 ++ ")"))
             _ => Left "cast missing operand"
         OpWhere =>
           case nd.src of
             [c, t, f] => Right (bindDecl ("select(" ++ nameOf st f ++ ", " ++ nameOf st t ++ ", " ++ nameOf st c ++ ")"))
             _         => Left "where expects 3 operands"
         OpArrayView => recordArrayViewM nd st
         OpArrayIndex =>
           case nd.src of
             (arr :: ix :: ixs) => Right (bindDecl (indexExpr st arr (ix :: ixs)))
             _                  => Left "array_index missing operands"
         _ => Left ("unsupported pure op in Metal kernel: " ++ opName nd.op)

public export
emitStmtsSpanM : FnGraph -> IndexedGraph -> RegionId -> List UOpId -> Nat ->
                 (UOpNode -> Nat -> MetalState -> Either String MetalState) ->
                 MetalState -> Either String MetalState
emitStmtsSpanM fg ig rgnId stmts indent emitStmtFn st0 = do
  st1 <- flush st0
  go stmts st1
  where
    flush : MetalState -> Either String MetalState
    flush = flushReadyPure fg.nodes rgnId ig (emitPureNode ig indent) (.emitted)

    go : List UOpId -> MetalState -> Either String MetalState
    go [] st = Right st
    go (sid :: rest) st =
      case findNodeM ig sid of
        Nothing => go rest st
        Just sn => do
          st1 <- emitStmtFn sn indent st
          st2 <- flush st1
          go rest st2
