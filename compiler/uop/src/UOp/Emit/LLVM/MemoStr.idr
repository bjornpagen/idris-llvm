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
emitStrConcat ctx []  = internStrConstant ctx.mod ""
emitStrConcat ctx [s] = pure s
emitStrConcat ctx parts = do
  lb <- declRtSym ctx.mod RtStrBytesLen
  ls <- declRtSym ctx.mod RtStrLen
  (totB, totS) <- foldListST (\(b, n), p => do
    pb <- emitRuntime ctx lb [p]
    pn <- emitRuntime ctx ls [p]
    b1 <- emitBinOp ctx "add" b pb
    n1 <- emitBinOp ctx "add" n pn
    pure (b1, n1)) (ci64 0, ci64 0) parts
  alloc <- declRtSym ctx.mod RtStrAlloc
  out <- emitRuntime ctx alloc [totB, totS]
  put <- declRtSym ctx.mod RtStrPutStr
  _ <- foldListST (\off, p => emitRuntime ctx put [out, off, p]) (ci64 0) parts
  pure out

appendBuilderPart : EmitCtx s -> LlvmVal -> LlvmVal -> LlvmVal -> LlvmVal -> Ty -> LlvmVal ->
                    ST s (LlvmVal, LlvmVal, LlvmVal, LlvmVal)
appendBuilderPart ctx cell bytes scalars room pTy rawArg = do
  mPrepared <- preparePart pTy rawArg
  case mPrepared of
    Nothing => pure (cell, bytes, scalars, room)
    Just (addB, addS, putSymId, putArg) => do
      need   <- emitBinOp ctx "add" bytes addB
      preBB  <- getInsertBlock ctx
      growBB <- mkBB ctx "strb.grow"
      putBB  <- mkBB ctx "strb.put"
      tooBig <- emitICmp ctx "sgt" need room
      emitCondBr ctx tooBig growBB putBB
      setInsertPoint ctx growBB
      growSym <- declRtSym ctx.mod RtStrGrow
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
      putSym   <- declRtSym ctx.mod putSymId
      bytes'   <- emitRuntime ctx putSym [cPhi, bytes, putArg]
      scalars' <- emitBinOp ctx "add" scalars addS
      pure (cPhi, bytes', scalars', rPhi)
  where
    preparePart : Ty -> LlvmVal -> ST s (Maybe (LlvmVal, LlvmVal, RtSym, LlvmVal))
    preparePart TStr arg = do
      lb <- declRtSym ctx.mod RtStrBytesLen
      ls <- declRtSym ctx.mod RtStrLen
      ab <- emitRuntime ctx lb [arg]
      as <- emitRuntime ctx ls [arg]
      pure (Just (ab, as, RtStrPutStr, arg))
    preparePart TChar arg = do
      sb <- declRtSym ctx.mod RtStrScalarBytes
      ab <- emitRuntime ctx sb [arg]
      pure (Just (ab, ci64 1, RtStrPutChar, arg))
    preparePart (TInt _ sign) arg = do
      let isSigned = sign == Signed
      wide <- ifST (arg.ty == lI64) (pure arg)
                (emitCastInst ctx (if isSigned then "sext" else "zext") arg lI64)
      bs <- declRtSym ctx.mod (if isSigned then RtTextBytesS else RtTextBytesU)
      ab <- emitRuntime ctx bs [wide]
      pure (Just (ab, ab, if isSigned then RtStrPutS else RtStrPutU, wide))
    preparePart TF64 arg = do
      bs <- declRtSym ctx.mod RtTextBytesF64
      ab <- emitRuntime ctx bs [arg]
      pure (Just (ab, ab, RtStrPutF64, arg))
    preparePart TBig arg = do
      bs <- declRtSym ctx.mod RtTextBytesBig
      ab <- emitRuntime ctx bs [arg]
      pure (Just (ab, ab, RtStrPutBig, arg))
    preparePart _ _ = pure Nothing

public export
emitStrPut : EmitCtx s -> Ty -> LlvmVal -> LlvmVal -> ST s LlvmVal
emitStrPut ctx partTy bVal partVal = do
  cell0    <- emitExtractValue ctx bVal 0 lPtr
  bytes0   <- emitExtractValue ctx bVal 1 lI64
  scalars0 <- emitExtractValue ctx bVal 2 lI64
  room0    <- emitExtractValue ctx bVal 3 lI64
  (c1, b1, s1, r1) <- appendBuilderPart ctx cell0 bytes0 scalars0 room0 partTy partVal
  v0 <- emitInsertValue ctx (zeroVal lBuilderTy) c1 0
  v1 <- emitInsertValue ctx v0 b1 1
  v2 <- emitInsertValue ctx v1 s1 2
  emitInsertValue ctx v2 r1 3

-- 2. External Call Lowering (`OpExtCall`)

paramSpec : ModCtx s -> Bool -> (Ty, OwnershipMode) -> Either VerifyError (LlvmTy, String)
paramSpec mod ro (ty, _) = do
  (t, _, base) <- resolvePhysSlot mod.physSums ty
  Right (t, fmtAttrs [(base /= "", base), (ro && t == lPtr, "readonly captures(none)")])

-- An observation of the outside world can leave the Idris heap unchanged.
-- LLVM's read-only declaration also permits eliding the call.
0 Licensed : ExtSym -> MemEffect -> Type
Licensed s m = Either (m = MemWrite) (s.effects = pureEff, m = s.mem)

builtinMemory : (s : ExtSym) -> Subset MemEffect (Licensed s)
builtinMemory s with (canEliminate s.effects) proof ok
  _ | False = Element MemWrite (Left Refl)
  _ | True  = Element s.mem (Right (canEliminateOnlyPure s.effects ok, Refl))

-- Check every physical argument before projecting any slice payload.
rustArgList : EmitCtx s -> List Ty -> List LlvmVal -> ST s (Maybe (List LlvmVal))
rustArgList _ [] [] = pure (Just [])
rustArgList ctx (t :: ts) (v :: vs) = do
  Right expectTy <- pure (llvmTyChecked ctx.mod t)
    | Left err => recordError ctx.mod err >> pure Nothing
  let True = expectTy == v.ty | False => pure Nothing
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
    (SymStrLength, [s]) => declRtSym ctx.mod RtStrLen >>= \fn => emitRuntime ctx fn [s]
    (SymStrBytesLength, [s]) => declRtSym ctx.mod RtStrBytesLen >>= \fn => emitRuntime ctx fn [s]
    (SymStrFreeze, [b]) => do
      c <- emitExtractValue ctx b 0 lPtr
      n <- emitExtractValue ctx b 1 lI64
      s <- emitExtractValue ctx b 2 lI64
      fnSym <- declRtSym ctx.mod RtStrFreeze
      emitRuntime ctx fnSym [c, n, s]
    (SymStrScalarBytes, [cp]) => declRtSym ctx.mod RtStrScalarBytes >>= \fn => emitRuntime ctx fn [cp]
    (SymStrConcat, parts) => emitStrConcat ctx parts
    (SymStrPutS, [b, v])  => emitStrPut ctx TStr b v
    (SymStrPutC, [b, v])  => emitStrPut ctx TChar b v
    (SymStrPutI, [b, v])  => emitStrPut ctx (TInt W64 Signed) b v
    (SymStrPutU, [b, v])  => emitStrPut ctx (TInt W64 Unsigned) b v
    (SymStrPutD, [b, v])  => emitStrPut ctx TF64 b v
    (SymStrPutB, [b, v])  => emitStrPut ctx TBig b v
    _ => do
      let returnsUnit = sym.ret == TUnit
          roPtr       = sym.mem == MemRead || sym.mem == MemArgMemRead
      Right (cRetTy, retAttrs, pSpecs) <- pure $ do
        (rt, ra) <- if returnsUnit then Right (lVoid, "")
                    else do (t, _, a) <- resolvePhysSlot ctx.mod.physSums sym.ret
                            Right (t, a)
        ps <- traverse (paramSpec ctx.mod roPtr) (extCallParamSpecs bs (length srcs))
        Right (rt, ra, ps)
        | Left err => failEmitVal ctx err
      let Element mem _ = builtinMemory sym
      fnSym <- declRtFull ctx.mod sym.name cRetTy retAttrs pSpecs mem (bs == SymExit) False ""
      emitRuntime ctx fnSym srcs
