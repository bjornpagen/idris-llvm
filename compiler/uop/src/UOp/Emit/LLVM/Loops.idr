-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Structured counted-loop and array-construction lowering to LLVM 24 IR:
||| `OpRange`, `OpReduce`, `OpArrayUpdate`, and `OpArrayBuild`, with canonical
||| `!llvm.loop.mustprogress` / `!llvm.loop.vectorize.enable` /
||| `!llvm.loop.interleave.count` / `!llvm.loop.unroll.enable` metadata.
module UOp.Emit.LLVM.Loops

import Data.List
import Data.Maybe
import Data.String
import UOp.Arena
import UOp.Bits
import UOp.Effects
import UOp.Emit.Analysis
import UOp.Emit.LLVM.EmitIR
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Layout
import UOp.Types

%default total

inSubRegion : List RegionNode -> NatMap RegionNode -> RegionId -> RegionId -> Bool
inSubRegion bound rmap target start = go bound start
  where
    go : List RegionNode -> RegionId -> Bool
    go [] cur = cur == target
    go (_ :: rest) cur =
      if cur == target then True
      else case nmLookup cur rmap of
        Nothing => False
        Just rn => case rn.parent of
          Nothing => False
          Just p  => go rest p

||| True iff every node inside `bodyRgn` and its descendant regions is statically
||| guaranteed to terminate (licenses `!{!"llvm.loop.mustprogress"}`).
public export
loopBodyTerminates : FnEmitCtx -> RegionId -> Bool
loopBodyTerminates fs bodyRgn = all nodeOk fs.fg.nodes
  where
    nodeOk : UOpNode -> Bool
    nodeOk n =
      if not (inSubRegion fs.fg.regions fs.rgnById bodyRgn n.home) then True
      else case n.op of
        OpLoop      => False
        OpCall      => False
        OpTailCall  => False
        OpMemoForce => False
        OpWait      => False
        OpApply     => False
        OpExtCall   =>
          case n.arg of
            ArgExtSym sid nm =>
              case resolveBuiltinSym sid nm of
                Nothing => False
                Just bs =>
                  let eff = (builtinExtSym bs).effects
                  in not (eff.diverge || eff.wait)
            _ => False
        _ => True

buildLoopMetadata : Bool -> AxisKind -> EmitM (Maybe Nat)
buildLoopMetadata terminates axis = do
  mpMd <- if terminates then map Just (allocMeta "!{!\"llvm.loop.mustprogress\"}") else pure Nothing
  axMds <- case axis of
    AxisUpcast => do
      vMd <- allocMeta "!{!\"llvm.loop.vectorize.enable\"}"
      iMd <- allocMeta "!{!\"llvm.loop.interleave.count\", i32 4}"
      pure [vMd, iMd]
    AxisUnroll => do
      uMd <- allocMeta "!{!\"llvm.loop.unroll.enable\"}"
      pure [uMd]
    _ => pure []
  let entries = maybe [] (\m => [m]) mpMd ++ axMds
  case entries of
    [] => pure Nothing
    ms => do
      st <- getState
      let lid  = st.metaNext
          refs = joinBy ", " (map (\m => "!" ++ show m) (lid :: ms))
          rhs  = "distinct !{" ++ refs ++ "}"
      putState ({ metaNext := S lid, metaNodes := (lid, rhs) :: st.metaNodes } st)
      pure (Just lid)

emitCountedLoop : FnEmitCtx -> RegionId -> LlvmVal -> String -> Maybe LlvmTy -> AxisKind ->
                  LowerRegionFn ->
                  (String -> EmitM a) ->
                  (a -> LlvmVal -> Maybe LlvmVal -> String -> EmitM ()) ->
                  EmitM (a, FnEmitCtx)
emitCountedLoop fs bodyRgn ext tag yieldTy axis lowerRgn onCond onLatch = do
  rn <- case nmLookup bodyRgn fs.rgnById of
          Just r  => pure r
          Nothing => emitFail "loop op missing body region"
  preLbl   <- getCurBlock
  condLbl  <- freshLabel (tag ++ ".cond")
  bodyLbl  <- freshLabel (tag ++ ".body")
  latchLbl <- freshLabel (tag ++ ".latch")
  afterLbl <- freshLabel (tag ++ ".after")
  emitBr condLbl
  setCurBlock condLbl
  iv <- createPhi llI64 (tag ++ ".iv")
  addPhiIncoming condLbl iv (valI64 0) preLbl
  accState <- onCond preLbl
  cmp <- emitICmp "slt" iv ext
  emitCondBr cmp bodyLbl afterLbl
  yieldPhi <- case yieldTy of
    Nothing => pure Nothing
    Just yt => do
      setCurBlock latchLbl
      yp <- createPhi yt (tag ++ ".val")
      pure (Just yp)
  let vals1 = case rn.params of
                (p0 :: _) => nmInsert p0 iv fs.vals
                []        => fs.vals
      fs1   = { vals := vals1, rgnEntryBlk := nmInsert bodyRgn bodyLbl fs.rgnEntryBlk } fs
  fs2 <- lowerRgn fs1 bodyRgn RetInline (Just (latchLbl, yieldPhi))
  setCurBlock latchLbl
  onLatch accState iv yieldPhi latchLbl
  ivNext <- emitBinOp "add nuw nsw" llI64 iv (valI64 1)
  latchEnd <- getCurBlock
  addPhiIncoming condLbl iv ivNext latchEnd
  mLoopMd <- buildLoopMetadata (loopBodyTerminates fs2 bodyRgn) axis
  case mLoopMd of
    Just lid => emitBrLoopMd condLbl lid
    Nothing  => emitBr condLbl
  setCurBlock afterLbl
  pure (accState, fs2)

combineAcOp : OpsCallbacks -> AcOp -> Ty -> LlvmVal -> LlvmVal -> EmitM LlvmVal
combineAcOp ops ac ty lhs rhs =
  let isFlt = isFloatTy ty
  in case ac of
       AcAdd => emitBinOp (if isFlt then "fadd" else "add") lhs.ty lhs rhs
       AcMul => emitBinOp (if isFlt then "fmul" else "mul") lhs.ty lhs rhs
       AcMin => ops.emitMinMax True ty lhs rhs
       AcMax => ops.emitMinMax False ty lhs rhs
       AcAnd => emitBinOp "and" lhs.ty lhs rhs
       AcOr  => emitBinOp "or" lhs.ty lhs rhs
       AcXor => emitBinOp "xor" lhs.ty lhs rhs

public export
emitRange : LowerRegionFn -> FnEmitCtx -> UOpNode -> LlvmVal -> EmitM FnEmitCtx
emitRange lowerRgn fs nd ext = do
  let (ax, bodyRgn) = case nd.arg of
        ArgRange a r => (a, r)
        _            => (AxisLoop, 0)
  (_, fs') <- emitCountedLoop fs bodyRgn ext "range" Nothing ax lowerRgn
                (\_ => pure ()) (\_, _, _, _ => pure ())
  pure fs'

public export
emitReduce : OpsCallbacks -> LowerRegionFn -> FnEmitCtx -> UOpNode -> LlvmVal -> LlvmVal ->
             EmitM (LlvmVal, FnEmitCtx)
emitReduce ops lowerRgn fs nd ext initVal = do
  let (ac, bodyRgn) = case nd.arg of
        ArgReduce a r => (a, r)
        _             => (AcAdd, 0)
  st <- getState
  let accTy = lowerTy st.layouts nd.ty
  emitCountedLoop fs bodyRgn ext "red" (Just accTy) AxisLoop lowerRgn
    (\preLbl => do
       condLbl <- getCurBlock
       acc <- createPhi accTy "red.acc"
       addPhiIncoming condLbl acc initVal preLbl
       pure (acc, condLbl))
    (\(acc, condLbl), _, mElem, _ =>
       case mElem of
         Nothing   => pure ()
         Just elem => do
           comb <- combineAcOp ops ac nd.ty acc elem
           curL <- getCurBlock
           addPhiIncoming condLbl acc comb curL)
    >>= \((acc, _), fs') => pure (acc, fs')

elemTyOfBuf : Ty -> Ty
elemTyOfBuf (TArray _ el)  = el
elemTyOfBuf (TLArray _ el) = el
elemTyOfBuf (TIOArray el)  = el
elemTyOfBuf (TIORef el)    = el
elemTyOfBuf _              = TInt W64 Signed

public export
emitArrayUpdate : LowerRegionFn -> FnEmitCtx -> UOpNode -> List LlvmVal -> EmitM FnEmitCtx
emitArrayUpdate lowerRgn fs nd srcs = do
  let updRgn = case nd.arg of ArgArrayUpdate r => r; _ => 0
  rn <- case nmLookup updRgn fs.rgnById of
          Just r  => pure r
          Nothing => emitFail "OpArrayUpdate missing body region"
  (bufId, bufVal, idxVal) <- case (nd.src, srcs) of
    (s0 :: _, v0 :: v1 :: _) => pure (s0, v0, v1)
    _                        => emitFail "OpArrayUpdate requires buffer and index operands"
  bufTy <- case nmLookup bufId fs.nodeById of
             Just bn => pure bn.ty
             Nothing => emitFail "OpArrayUpdate missing buffer node"
  st <- getState
  let elemTy = elemTyOfBuf bufTy
      eb     = layoutTySize st.layouts elemTy
      al     = maxOf (alignBytes (layoutTyAlign st.layouts elemTy)) 1
      eLlvm  = lowerTy st.layouts elemTy
  ptr    <- emitElemPtr bufVal idxVal eb (arrayHeaderBytes bufTy)
  oldVal <- emitLoadDecorated eLlvm ptr 0 al elemTy False False
  bodyLbl  <- freshLabel "upd.body"
  afterLbl <- freshLabel "upd.after"
  emitBr bodyLbl
  setCurBlock afterLbl
  newValPhi <- createPhi eLlvm "upd.new"
  let vals1 = case rn.params of
                (p0 :: _) => nmInsert p0 oldVal fs.vals
                []        => fs.vals
      fs1   = { vals := vals1, rgnEntryBlk := nmInsert updRgn bodyLbl fs.rgnEntryBlk } fs
  fs2 <- lowerRgn fs1 updRgn RetInline (Just (afterLbl, Just newValPhi))
  setCurBlock afterLbl
  emitStoreAt newValPhi ptr 0 al
  pure fs2

mulExtents : LlvmVal -> List LlvmVal -> EmitM LlvmVal
mulExtents acc []        = pure acc
mulExtents acc (e :: es) = do
  acc' <- emitBinOp "mul" llI64 acc e
  mulExtents acc' es

public export
emitArrayBuild : LowerRegionFn -> FnEmitCtx -> UOpNode -> List LlvmVal -> EmitM (LlvmVal, FnEmitCtx)
emitArrayBuild lowerRgn fs nd exts = do
  let bodyRgn = case nd.arg of ArgArrayBuild _ r => r; _ => 0
  when (isNothing (nmLookup bodyRgn fs.rgnById)) (emitFail "OpArrayBuild missing body region")
  st <- getState
  let elemTy   = elemTyOfBuf nd.ty
      isObjArr = isObjectArrayTy nd.ty
      hdrBytes : Nat = if isObjArr then 16 else 8
      eb       = maxOf (layoutTySize st.layouts elemTy) 1
      al       = maxOf (alignBytes (layoutTyAlign st.layouts elemTy)) 1
      eLlvm    = lowerTy st.layouts elemTy
  totalElems <- mulExtents (valI64 1) exts
  payload    <- emitBinOp "mul" llI64 totalElems (valI64 eb)
  allocBytes <- emitBinOp "add" llI64 (valI64 hdrBytes) payload
  cell       <- emitAllocCell allocBytes
  emitStoreHeader cell 1 0 False
  when isObjArr $ do
    emitStoreInv totalElems cell 8 8
    when (length exts /= 1) $ do
      dst  <- emitGep8 cell hdrBytes
      msym <- declMemsetI64
      ignore (emitCall LLVoid msym [dst, valI8 0, payload, valFalse])
  case exts of
    [e0] => do
      (_, fs') <- emitCountedLoop fs bodyRgn e0 "ab" (Just eLlvm) AxisUpcast lowerRgn
                    (\_ => pure ())
                    (\_, iv, mVal, _ =>
                       case mVal of
                         Nothing => pure ()
                         Just v  => do
                           ep <- emitElemPtr cell iv eb hdrBytes
                           emitStoreAt v ep 0 al)
      pure (cell, fs')
    _ => pure (cell, fs)
