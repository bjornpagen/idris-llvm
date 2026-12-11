-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Structured counted-loop and array-construction lowering to LLVM 24 IR:
||| `OpRange`, `OpReduce`, `OpArrayUpdate`, and `OpArrayBuild`, with canonical
||| `!llvm.loop.mustprogress` / `!llvm.loop.vectorize.enable` /
||| `!llvm.loop.unroll.enable` metadata and isolated inline sub-region scopes.
module UOp.Emit.LLVM.Loops

import Data.List
import Data.Maybe
import UOp.Arena
import UOp.Bits
import UOp.Effects
import UOp.Emit.Analysis
import UOp.Emit.LLVM.Types
import UOp.Emit.LLVM.Constants
import UOp.Emit.LLVM.RcFast
import UOp.Emit.LLVM.ScalarOps
import UOp.Emit.LLVM.CellOps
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
loopBodyTerminates : FnState -> RegionId -> Bool
loopBodyTerminates fs bodyRgn = all nodeOk fs.fg.nodes
  where
    nodeOk : UOpNode -> Bool
    nodeOk n =
      if not (inSubRegion fs.fg.regions fs.rgnMap bodyRgn n.home) then True
      else case n.op of
        OpLoop      => False
        OpCall      => False
        OpTailCall  => False
        OpMemoForce => False
        OpWait      => False
        OpApply     => False
        OpExtCall   => case n.arg of
          ArgExtSym sid nm => case resolveBuiltinSym sid nm of
            Nothing => False
            Just bs =>
              let eff = (builtinExtSym bs).effects
              in not (eff.diverge || eff.wait)
          _ => False
        _ => True

buildLoopMetadata : Bool -> AxisKind -> EmitM (Maybe Nat)
buildLoopMetadata terminates axis = do
  mpMd  <- if terminates then map Just (internMd "!{!\"llvm.loop.mustprogress\"}") else pure Nothing
  axMds <- case axis of
    AxisUpcast => do
      vMd <- internMd "!{!\"llvm.loop.vectorize.enable\"}"
      pure [vMd]
    AxisUnroll => do
      uMd <- internMd "!{!\"llvm.loop.unroll.enable\"}"
      pure [uMd]
    _ => pure []
  let entries = maybe [] (\m => [m]) mpMd ++ axMds
  case entries of
    [] => pure Nothing
    ms => map Just (freshSelfRefLoopMd ms)

emitCountedLoop : FnState -> RegionId -> LlvmVal -> String -> Maybe LlvmTy -> AxisKind ->
                  LowerRegionFn ->
                  (BlockId -> EmitM a) ->
                  (a -> LlvmVal -> Maybe LlvmVal -> BlockId -> EmitM ()) ->
                  EmitM a
emitCountedLoop fs bodyRgn ext tag yieldTy axis lowerRgn onCond onLatch = do
  rn <- case nmLookup bodyRgn fs.rgnMap of
          Just r  => pure r
          Nothing => failEmit "loop op missing body region"
  preBB   <- getInsertBlock
  condBB  <- mkBB (tag ++ ".cond")
  bodyBB  <- mkBB (tag ++ ".body")
  latchBB <- mkBB (tag ++ ".latch")
  afterBB <- mkBB (tag ++ ".after")
  emitBr condBB
  setInsertPoint condBB
  (ivPhi, iv) <- createPhi lI64 (tag ++ ".iv")
  addPhiIncoming ivPhi (ci64 0) preBB
  accState <- onCond preBB
  cmp <- emitICmp "slt" iv ext
  emitCondBr cmp bodyBB afterBB
  mYield <- case yieldTy of
    Nothing => pure Nothing
    Just yt => do
      setInsertPoint latchBB
      (ypId, ypVal) <- createPhi yt (tag ++ ".val")
      pure (Just (ypId, ypVal))
  let vals1 = case rn.params of
                (p0 :: _) => nmInsert p0 iv fs.vals
                []        => fs.vals
      subFs = { vals := vals1, rgnEntryBB := nmInsert bodyRgn bodyBB fs.rgnEntryBB } fs
  -- Inline sub-region values cannot escape their loop scope; discarding subFs
  -- prevents inner SSA registers from violating dominance in the outer region.
  _ <- lowerRgn subFs bodyRgn RMInlineExit (Just (latchBB, map Builtin.fst mYield))
  setInsertPoint latchBB
  onLatch accState iv (map Builtin.snd mYield) latchBB
  ivNext   <- emitBinOpFlags "add" "nuw nsw" iv (ci64 1)
  latchEnd <- getInsertBlock
  addPhiIncoming ivPhi ivNext latchEnd
  mLoopMd <- buildLoopMetadata (loopBodyTerminates fs bodyRgn) axis
  case mLoopMd of
    Just lid => emitBrLoopMd condBB lid
    Nothing  => emitBr condBB
  setInsertPoint afterBB
  pure accState

combineAcOp : AcOp -> Ty -> LlvmVal -> LlvmVal -> EmitM LlvmVal
combineAcOp ac ty lhs rhs =
  let isFlt = isFloatTy ty
  in case ac of
       AcAdd => emitBinOp (if isFlt then "fadd" else "add") lhs rhs
       AcMul => emitBinOp (if isFlt then "fmul" else "mul") lhs rhs
       AcMin => emitMinMax True ty lhs rhs
       AcMax => emitMinMax False ty lhs rhs
       AcAnd => emitBinOp "and" lhs rhs
       AcOr  => emitBinOp "or" lhs rhs
       AcXor => emitBinOp "xor" lhs rhs

public export
emitRange : LowerRegionFn -> FnState -> UOpNode -> LlvmVal -> EmitM ()
emitRange lowerRgn fs nd ext = do
  let (ax, bodyRgn) = case nd.arg of
        ArgRange a r => (a, r)
        _            => (AxisLoop, 0)
  emitCountedLoop fs bodyRgn ext "range" Nothing ax lowerRgn
    (\_ => pure ()) (\_, _, _, _ => pure ())

public export
emitReduce : LowerRegionFn -> FnState -> UOpNode -> LlvmVal -> LlvmVal -> EmitM LlvmVal
emitReduce lowerRgn fs nd ext initVal = do
  let (ac, bodyRgn) = case nd.arg of
        ArgReduce a r => (a, r)
        _             => (AcAdd, 0)
  st <- getState
  let accTy = llvmTy st.layouts nd.ty
  (accVal, _) <- emitCountedLoop fs bodyRgn ext "red" (Just accTy) AxisLoop lowerRgn
    (\preBB => do
       (accPhi, accV) <- createPhi accTy "red.acc"
       addPhiIncoming accPhi initVal preBB
       pure (accV, accPhi))
    (\(accV, accPhi), _, mElem, _ =>
       case mElem of
         Nothing   => pure ()
         Just elem => do
           comb <- combineAcOp ac nd.ty accV elem
           curL <- getInsertBlock
           addPhiIncoming accPhi comb curL)
  pure accVal

elemTyOfBuf : Ty -> Ty
elemTyOfBuf (TArray _ el)  = el
elemTyOfBuf (TLArray _ el) = el
elemTyOfBuf (TIOArray el)  = el
elemTyOfBuf (TIORef el)    = el
elemTyOfBuf _              = TInt W64 Signed

public export
emitArrayUpdate : LowerRegionFn -> FnState -> UOpNode -> List LlvmVal -> EmitM ()
emitArrayUpdate lowerRgn fs nd srcs = do
  let updRgn = case nd.arg of ArgArrayUpdate r => r; _ => 0
  rn <- case nmLookup updRgn fs.rgnMap of
          Just r  => pure r
          Nothing => failEmit "OpArrayUpdate missing body region"
  (bufId, bufVal, idxVal) <- case (nd.src, srcs) of
    (s0 :: _, v0 :: v1 :: _) => pure (s0, v0, v1)
    _                        => failEmit "OpArrayUpdate requires buffer and index operands"
  bufTy <- case nmLookup bufId fs.nodeMap of
             Just bn => pure bn.ty
             Nothing => failEmit "OpArrayUpdate missing buffer node"
  st <- getState
  let elemTy = elemTyOfBuf bufTy
      eb     = tyLayoutSize st.layouts elemTy
      al     = max (alignBytes (tyLayoutAlign st.layouts elemTy)) 1
      eLlvm  = llvmTy st.layouts elemTy
  ptr     <- emitElemPtr bufVal idxVal eb (arrayHeaderBytes bufTy)
  oldVal  <- loadDecorated eLlvm elemTy ptr 0 al False False
  bodyBB  <- mkBB "upd.body"
  afterBB <- mkBB "upd.after"
  emitBr bodyBB
  setInsertPoint afterBB
  (newPhiId, newPhiVal) <- createPhi eLlvm "upd.new"
  let vals1 = case rn.params of
                (p0 :: _) => nmInsert p0 oldVal fs.vals
                []        => fs.vals
      subFs = { vals := vals1, rgnEntryBB := nmInsert updRgn bodyBB fs.rgnEntryBB } fs
  _ <- lowerRgn subFs updRgn RMInlineExit (Just (afterBB, Just newPhiId))
  setInsertPoint afterBB
  storeAt newPhiVal ptr 0 al

mulExtents : LlvmVal -> List LlvmVal -> EmitM LlvmVal
mulExtents acc []        = pure acc
mulExtents acc (e :: es) = do
  acc' <- emitBinOp "mul" acc e
  mulExtents acc' es

public export
emitArrayBuild : LowerRegionFn -> FnState -> UOpNode -> List LlvmVal -> EmitM LlvmVal
emitArrayBuild lowerRgn fs nd exts = do
  let bodyRgn = case nd.arg of ArgArrayBuild _ r => r; _ => 0
  case nmLookup bodyRgn fs.rgnMap of
    Nothing => failEmit "OpArrayBuild missing body region"
    Just _  => pure ()
  st <- getState
  let elemTy   = elemTyOfBuf nd.ty
      isObjArr = isObjectArrayTy nd.ty
      hdrBytes : Nat = if isObjArr then 16 else 8
      eb       = max (tyLayoutSize st.layouts elemTy) 1
      al       = max (alignBytes (tyLayoutAlign st.layouts elemTy)) 1
      eLlvm    = llvmTy st.layouts elemTy
  totalElems <- mulExtents (ci64 1) exts
  payload    <- emitBinOp "mul" totalElems (ci64 eb)
  allocBytes <- emitBinOp "add" (ci64 hdrBytes) payload
  cell       <- emitAllocCell allocBytes
  storeHeader cell 1 0 False
  if isObjArr
    then do
      storeInv totalElems cell 8 8
      if length exts /= 1
        then do
          dst <- gep8 cell hdrBytes
          emitMemSetZero dst payload 8
        else pure ()
    else pure ()
  case exts of
    [e0] => do
      emitCountedLoop fs bodyRgn e0 "ab" (Just eLlvm) AxisUpcast lowerRgn
        (\_ => pure ())
        (\_, iv, mVal, _ =>
           case mVal of
             Nothing => pure ()
             Just v  => do
               ep <- emitElemPtr cell iv eb hdrBytes
               storeAt v ep 0 al)
      pure cell
    _ => pure cell
