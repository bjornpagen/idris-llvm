-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Runtime string builders, built-ins and Rust calls in flat Linear.ST.
module UOp.Emit.LLVM.MemoStr

import Data.DPair
import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.Effects
import UOp.Emit.Analysis
import UOp.TargetProofs
import UOp.Emit.LLVM.Types
import UOp.Emit.LLVM.Constants
import UOp.Emit.LLVM.RcFast
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Layout
import UOp.Pass.STTables
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

-- 1. String Concatenation & Mutable Builder Writes

public export
emitStrConcat : EmitCtx s -> List LlvmVal -> ST s LlvmVal
emitStrConcat ctx [] = internStrConstant ctx.mod ""
emitStrConcat ctx parts = do
  lb <- rtStrBytesLen ctx.mod
  ls <- rtStrLen ctx.mod
  (totB, totS) <- foldListST (\(b, n), p => do
    pb <- emitRuntime ctx lb [p]
    pn <- emitRuntime ctx ls [p]
    b1 <- emitBinOp ctx "add" b pb
    n1 <- emitBinOp ctx "add" n pn
    pure (b1, n1)) (ci64 0, ci64 0) parts
  alloc <- declRt ctx.mod "idris_rt_str_alloc" lPtr [lI64, lI64] EffDefault False False True
  out <- emitRuntime ctx alloc [totB, totS]
  put <- declRt ctx.mod "idris_rt_str_put_str" lI64 [lPtr, lI64, lPtr] EffDefault False False False
  _ <- foldListST (\off, p => emitRuntime ctx put [out, off, p]) (ci64 0) parts
  pure out

appendBuilderPart : EmitCtx s -> LlvmVal -> LlvmVal -> LlvmVal -> LlvmVal -> Ty -> LlvmVal ->
                    ST s (LlvmVal, LlvmVal, LlvmVal, LlvmVal)
appendBuilderPart ctx cell bytes scalars room pTy rawArg = do
  mPrepared <- preparePart pTy rawArg
  case mPrepared of
    Nothing => pure (cell, bytes, scalars, room)
    Just (addB, addS, putName, putArg) => do
      need   <- emitBinOp ctx "add" bytes addB
      preBB  <- getInsertBlock ctx
      growBB <- mkBB ctx "strb.grow"
      putBB  <- mkBB ctx "strb.put"
      tooBig <- emitICmp ctx "sgt" need room
      emitCondBr ctx tooBig growBB putBB
      setInsertPoint ctx growBB
      growSym <- declRt ctx.mod "idris_rt_str_grow" lPtr [lPtr, lI64] EffDefault False True False
      newCell <- emitRuntime ctx growSym [cell, need]
      newRoom <- loadAt ctx lI64 newCell 8 0
      growEnd <- getInsertBlock ctx
      emitBr ctx putBB
      setInsertPoint ctx putBB
      (cIn, cPhi) <- createPhi ctx lPtr "strb.c"
      (rIn, rPhi) <- createPhi ctx lI64 "strb.r"
      addPhiIncoming cIn cell preBB
      addPhiIncoming cIn newCell growEnd
      addPhiIncoming rIn room preBB
      addPhiIncoming rIn newRoom growEnd
      putSym   <- declRt ctx.mod putName lI64 [lPtr, lI64, putArg.ty] EffDefault False False False
      bytes'   <- emitRuntime ctx putSym [cPhi, bytes, putArg]
      scalars' <- emitBinOp ctx "add" scalars addS
      pure (cPhi, bytes', scalars', rPhi)
  where
    preparePart : Ty -> LlvmVal -> ST s (Maybe (LlvmVal, LlvmVal, String, LlvmVal))
    preparePart TStr arg = do
      lb <- rtStrBytesLen ctx.mod
      ls <- rtStrLen ctx.mod
      ab <- emitRuntime ctx lb [arg]
      as <- emitRuntime ctx ls [arg]
      pure (Just (ab, as, "idris_rt_str_put_str", arg))
    preparePart TChar arg = do
      sb <- declRt ctx.mod "idris_rt_str_scalar_bytes" lI64 [lI32] EffNone False False False
      ab <- emitRuntime ctx sb [arg]
      pure (Just (ab, ci64 1, "idris_rt_str_put_char", arg))
    preparePart (TInt _ sign) arg = do
      let isSigned = sign == Signed
      wide <- ifST (arg.ty == lI64) (pure arg)
                (emitCastInst ctx (if isSigned then "sext" else "zext") arg lI64)
      let bFn = if isSigned then "idris_rt_text_bytes_s" else "idris_rt_text_bytes_u"
          pFn = if isSigned then "idris_rt_str_put_s" else "idris_rt_str_put_u"
      bs <- declRt ctx.mod bFn lI64 [lI64] EffNone False False False
      ab <- emitRuntime ctx bs [wide]
      pure (Just (ab, ab, pFn, wide))
    preparePart TF64 arg = do
      bs <- declRt ctx.mod "idris_rt_text_bytes_f64" lI64 [lF64] EffNone False False False
      ab <- emitRuntime ctx bs [arg]
      pure (Just (ab, ab, "idris_rt_str_put_f64", arg))
    preparePart TBig arg = do
      -- The freestanding formatter uses the operation's arena for scratch limbs.
      let eff = if hwBackend ctx.mod.opts.target.hw == BackendWasm64 then EffDefault else EffReadOnly
      bs <- declRt ctx.mod "idris_rt_text_bytes_big" lI64 [lI64] eff False False False
      ab <- emitRuntime ctx bs [arg]
      pure (Just (ab, ab, "idris_rt_str_put_big", arg))
    preparePart _ _ = pure Nothing

public export
emitStrPut : EmitCtx s -> Ty -> LlvmVal -> LlvmVal -> ST s LlvmVal
emitStrPut ctx partTy bVal partVal = do
  cell0    <- emitExtractValue ctx bVal 0 lPtr
  bytes0   <- emitExtractValue ctx bVal 1 lI64
  scalars0 <- emitExtractValue ctx bVal 2 lI64
  room0    <- emitExtractValue ctx bVal 3 lI64
  (c1, b1, s1, r1) <- appendBuilderPart ctx cell0 bytes0 scalars0 room0 partTy partVal
  v0 <- emitInsertValue ctx (poisonVal lBuilderTy) c1 0
  v1 <- emitInsertValue ctx v0 b1 1
  v2 <- emitInsertValue ctx v1 s1 2
  emitInsertValue ctx v2 r1 3

-- 2. External Call Lowering (`OpExtCall`)

-- Allocation is a possible cost of a call, not a proof that all
-- results are disjoint. The return carries only its layout facts.
paramSpec : LayoutTable -> Bool -> (Ty, OwnershipMode) -> (LlvmTy, String)
paramSpec lays ro (ty, _) =
  let t = llvmTy lays ty
      base = valueAttrs lays ty
  in (t, fmtAttrs [(base /= "", base), (ro && t == lPtr, "readonly captures(none)")])

toLlvmMemEff : MemEffect -> LlvmMemEff
toLlvmMemEff MemNone       = EffNone
toLlvmMemEff MemRead       = EffReadOnly
toLlvmMemEff MemArgMemRead = EffArgMemRead
toLlvmMemEff MemWrite      = EffDefault

-- An observation of the outside world can leave the Idris heap unchanged.
-- LLVM's read-only declaration also permits eliding the call.
0 Licensed : ExtSym -> LlvmMemEff -> Type
Licensed s m = Either (m = EffDefault)
                      (s.effects = pureEff, m = toLlvmMemEff s.mem)

builtinMemory : (s : ExtSym) -> Subset LlvmMemEff (Licensed s)
builtinMemory s with (canEliminate s.effects) proof ok
  _ | False = Element EffDefault (Left Refl)
  _ | True  = Element (toLlvmMemEff s.mem) (Right (canEliminateOnlyPure s.effects ok, Refl))

lookupArgTys : FnCtx s -> List UOpId -> ST s (Maybe (List Ty))
lookupArgTys _  []        = pure (Just [])
lookupArgTys fc (u :: us) = do
  Just t  <- lookupValueTy fc u | Nothing => pure Nothing
  Just ts <- lookupArgTys fc us | Nothing => pure Nothing
  pure (Just (t :: ts))

-- Check every physical argument before projecting any slice payload.
rustArgList : EmitCtx s -> List Ty -> List LlvmVal -> ST s (Maybe (List LlvmVal))
rustArgList _ [] [] = pure (Just [])
rustArgList ctx (t :: ts) (v :: vs) = do
  let True = llvmTy ctx.mod.layouts t == v.ty | False => pure Nothing
  Just args <- rustArgList ctx ts vs | Nothing => pure Nothing
  arg <- ifST (t == TBuffer) (gep8 ctx v (arrayHeaderBytes TBuffer)) (pure v)
  pure (Just (arg :: args))
rustArgList _ _ _ = pure Nothing

export
emitRust : FnCtx s -> UOpNode -> String -> List LlvmVal -> ST s LlvmVal
emitRust fc nd key srcs = do
  Just argTys <- lookupArgTys fc nd.src
    | Nothing => failEmitVal fc.emit (malformed nd)
  resolve argTys
  where
    resolve : (argTys : List Ty) -> ST s LlvmVal
    resolve argTys with (parseRustCall fc.emit.mod.opts.rustImports key argTys nd.ty) proof checked
      _ | Left err = failEmitVal fc.emit (ErrTypeMismatch nd.nodeId (TCRExternal err))
      _ | Right leaf = do
        Just args <- rustArgList fc.emit argTys srcs | Nothing => failEmitVal fc.emit (malformed nd)
        emitProvider fc.emit key argTys nd.ty leaf checked args

public export
emitExtCall : EmitCtx s -> UOpNode -> BuiltinSym -> List LlvmVal -> ST s LlvmVal
emitExtCall ctx nd bs srcs =
  let sym = builtinExtSym bs
  in case (bs, srcs) of
    (SymStrLength, [s]) => rtStrLen ctx.mod >>= \fn => emitRuntime ctx fn [s]
    (SymStrBytesLength, [s]) => rtStrBytesLen ctx.mod >>= \fn => emitRuntime ctx fn [s]
    (SymStrFreeze, [b]) => do
      c <- emitExtractValue ctx b 0 lPtr
      n <- emitExtractValue ctx b 1 lI64
      s <- emitExtractValue ctx b 2 lI64
      fnSym <- declRt ctx.mod "idris_rt_str_freeze" lPtr [lPtr, lI64, lI64] EffDefault False False False
      emitRuntime ctx fnSym [c, n, s]
    (SymStrConcat, parts) => emitStrConcat ctx parts
    (SymStrPutS, [b, v])  => emitStrPut ctx TStr b v
    (SymStrPutC, [b, v])  => emitStrPut ctx TChar b v
    (SymStrPutI, [b, v])  => emitStrPut ctx (TInt W64 Signed) b v
    (SymStrPutU, [b, v])  => emitStrPut ctx (TInt W64 Unsigned) b v
    (SymStrPutD, [b, v])  => emitStrPut ctx TF64 b v
    (SymStrPutB, [b, v])  => emitStrPut ctx TBig b v
    _ => do
      let lays        = ctx.mod.layouts
          returnsUnit = sym.ret == TUnit
          cRetTy      = if returnsUnit then lVoid else llvmTy lays sym.ret
          roPtr       = sym.mem == MemRead || sym.mem == MemArgMemRead
          retAttrs    = if returnsUnit then "" else valueAttrs lays sym.ret
          pSpecs      = map (paramSpec lays roPtr) (extCallParamSpecs bs (length srcs))
      let Element mem _ = builtinMemory sym
      fnSym <- declRtFull ctx.mod sym.name cRetTy retAttrs pSpecs mem (bs == SymExit) False ""
      emitRuntime ctx fnSym srcs
