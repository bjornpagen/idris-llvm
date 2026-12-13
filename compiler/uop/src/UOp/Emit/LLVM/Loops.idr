-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Structured counted-loop and array-construction lowering to LLVM 24 IR in
||| flat `Linear.ST`: `OpRange`, `OpReduce`, `OpArrayUpdate`, and `OpArrayBuild`,
||| with canonical `!llvm.loop.mustprogress` / `!llvm.loop.vectorize.enable` /
||| `!llvm.loop.unroll.enable` metadata and undo-trail scoped inline sub-regions.
module UOp.Emit.LLVM.Loops

import Data.List
import Data.Maybe
import Linear.ST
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
import UOp.Pass.STTables
import UOp.Types

%hide Prelude.(>>)
%default total

inSubRegionST : List RegionNode -> STNatMap s RegionNode -> RegionId -> RegionId -> ST s Bool
inSubRegionST [] _ target cur = pure (cur == target)
inSubRegionST (_ :: rest) rmap target cur =
  ifST (cur == target) (pure True) $ do
    mrn <- lookupNatMap rmap cur
    case mrn of
      Nothing => pure False
      Just rn => case rn.parent of
        Nothing => pure False
        Just p  => inSubRegionST rest rmap target p

nodeCanDiverge : UOpNode -> Bool
nodeCanDiverge n = case n.op of
  OpLoop      => True
  OpCall      => True
  OpTailCall  => True
  OpMemoForce => True
  OpWait      => True
  OpApply     => True
  OpExtCall   => case n.arg of
    ArgExtSym sid nm => case resolveBuiltinSym sid nm of
      Nothing => True
      Just bs =>
        let eff = (builtinExtSym bs).effects
        in eff.diverge || eff.wait
    _ => True
  _ => False

||| True iff every node inside `bodyRgn` and its descendant regions is statically
||| guaranteed to terminate (licenses `!{!"llvm.loop.mustprogress"}`).
public export
loopBodyTerminatesST : FnCtx s -> RegionId -> ST s Bool
loopBodyTerminatesST fc bodyRgn = go fc.fg.nodes
  where
    go : List UOpNode -> ST s Bool
    go [] = pure True
    go (n :: rest) =
      ifST (not (nodeCanDiverge n)) (go rest) $ do
        inside <- inSubRegionST fc.fg.regions fc.rgnMap bodyRgn n.home
        ifST inside (pure False) (go rest)

buildLoopMetadata : ModCtx s -> Bool -> AxisKind -> ST s (Maybe Nat)
buildLoopMetadata mod terminates axis = do
  mpMd  <- ifST terminates (map Just (internMd mod "!{!\"llvm.loop.mustprogress\"}")) (pure Nothing)
  axMds <- case axis of
    AxisUpcast => do
      vMd <- internMd mod "!{!\"llvm.loop.vectorize.enable\"}"
      pure [vMd]
    AxisUnroll => do
      uMd <- internMd mod "!{!\"llvm.loop.unroll.enable\"}"
      pure [uMd]
    _ => pure []
  let entries = maybe [] (\m => [m]) mpMd ++ axMds
  case entries of
    [] => pure Nothing
    ms => map Just (freshSelfRefLoopMd mod ms)

emitCountedLoop : FnCtx s -> RegionId -> LlvmVal -> String -> Maybe LlvmTy -> AxisKind ->
                  LowerRegionFn s ->
                  (BlockId -> ST s a) ->
                  (a -> LlvmVal -> Maybe LlvmVal -> BlockId -> ST s ()) ->
                  ST s a
emitCountedLoop fc bodyRgn ext tag yieldTy axis lowerRgn onCond onLatch = do
  let ctx = fc.emit
  mrn <- lookupNatMap fc.rgnMap bodyRgn
  preBB   <- getInsertBlock ctx
  condBB  <- mkBB ctx (tag ++ ".cond")
  bodyBB  <- mkBB ctx (tag ++ ".body")
  latchBB <- mkBB ctx (tag ++ ".latch")
  afterBB <- mkBB ctx (tag ++ ".after")
  emitBr ctx condBB
  setInsertPoint ctx condBB
  (ivPhi, iv) <- createPhi ctx lI64 (tag ++ ".iv")
  addPhiIncoming ctx ivPhi (ci64 0) preBB
  accState <- onCond preBB
  cmp <- emitICmp ctx "slt" iv ext
  emitCondBr ctx cmp bodyBB afterBB
  mYield <- case yieldTy of
    Nothing => pure Nothing
    Just yt => do
      setInsertPoint ctx latchBB
      (ypId, ypVal) <- createPhi ctx yt (tag ++ ".val")
      pure (Just (ypId, ypVal))
  case mrn of
    Nothing => recordError ctx.mod "loop op missing body region"
    Just rn =>
      -- Undo-trail scope isolates inner SSA bindings so inner definitions never
      -- violate dominance in outer regions after the loop exits.
      withInlineScope fc $ do
        case rn.params of
          (p0 :: _) => bindVal fc p0 iv
          []        => pure ()
        insertNatMap fc.rgnEntryBB bodyRgn bodyBB
        lowerRgn fc bodyRgn RMInlineExit (Just (latchBB, map Builtin.fst mYield))
  setInsertPoint ctx latchBB
  onLatch accState iv (map Builtin.snd mYield) latchBB
  ivNext   <- emitBinOpFlags ctx "add" "nuw nsw" iv (ci64 1)
  latchEnd <- getInsertBlock ctx
  addPhiIncoming ctx ivPhi ivNext latchEnd
  terminates <- loopBodyTerminatesST fc bodyRgn
  mLoopMd <- buildLoopMetadata ctx.mod terminates axis
  case mLoopMd of
    Just lid => emitBrLoopMd ctx condBB lid
    Nothing  => emitBr ctx condBB
  setInsertPoint ctx afterBB
  pure accState

combineAcOp : EmitCtx s -> (ac : AcOp) -> (ty : Ty) -> ReduceTyping ac ty ->
              LlvmVal -> LlvmVal -> ST s LlvmVal
combineAcOp ctx AcAdd _  ReduceInt  = emitBinOp ctx "add"
combineAcOp ctx AcAdd _  ReduceFAdd = emitBinOp ctx "fadd"
combineAcOp ctx AcMul _  ReduceInt  = emitBinOp ctx "mul"
combineAcOp ctx AcMul _  ReduceFMul = emitBinOp ctx "fmul"
combineAcOp ctx AcMin ty _          = emitMinMax ctx True ty
combineAcOp ctx AcMax ty _          = emitMinMax ctx False ty
combineAcOp ctx AcAnd _  _          = emitBinOp ctx "and"
combineAcOp ctx AcOr  _  _          = emitBinOp ctx "or"
combineAcOp ctx AcXor _  _          = emitBinOp ctx "xor"

public export
emitRange : LowerRegionFn s -> FnCtx s -> UOpNode -> LlvmVal -> ST s ()
emitRange lowerRgn fc nd ext = do
  let (ax, bodyRgn) = case nd.arg of
        ArgRange a r => (a, r)
        _            => (AxisLoop, 0)
  emitCountedLoop fc bodyRgn ext "range" Nothing ax lowerRgn
    (\_ => pure ()) (\_, _, _, _ => pure ())

public export
emitReduce : LowerRegionFn s -> FnCtx s -> UOpNode -> LlvmVal -> LlvmVal -> ST s LlvmVal
emitReduce lowerRgn fc nd ext initVal = do
  let ctx = fc.emit
  InstReduce ac bodyRgn <- pure nd.instr | _ => failEmitVal ctx "expected reduce"
  Just step <- pure (decideReduceTyping ac nd.ty)
    | Nothing => failEmitVal ctx "invalid reduce combiner for accumulator"
  let accTy = llvmTy ctx.mod.layouts nd.ty
  (accVal, _) <- emitCountedLoop fc bodyRgn ext "red" (Just accTy) AxisLoop lowerRgn
    (\preBB => do
       (accPhi, accV) <- createPhi ctx accTy "red.acc"
       addPhiIncoming ctx accPhi initVal preBB
       pure (accV, accPhi))
    (\(accV, accPhi), _, mElem, _ =>
       whenJustST mElem (\elem => do
         comb <- combineAcOp ctx ac nd.ty step accV elem
         curL <- getInsertBlock ctx
         addPhiIncoming ctx accPhi comb curL))
  pure accVal

elemTyOfBuf : Ty -> Ty
elemTyOfBuf (TArray _ el)  = el
elemTyOfBuf (TLArray _ el) = el
elemTyOfBuf (TIOArray el)  = el
elemTyOfBuf (TIORef el)    = el
elemTyOfBuf _              = TInt W64 Signed

public export
emitArrayUpdate : LowerRegionFn s -> FnCtx s -> UOpNode -> List LlvmVal -> ST s ()
emitArrayUpdate lowerRgn fc nd srcs = do
  let ctx = fc.emit
      updRgn = case nd.arg of ArgArrayUpdate r => r; _ => 0
  mrn <- lookupNatMap fc.rgnMap updRgn
  case (mrn, nd.src, srcs) of
    (Nothing, _, _) => recordError ctx.mod "OpArrayUpdate missing body region"
    (Just rn, s0 :: _, bufVal :: idxVal :: _) => do
      mbn <- lookupNatMap fc.nodeMap s0
      case mbn of
        Nothing => recordError ctx.mod "OpArrayUpdate missing buffer node"
        Just bn => do
          let lays   = ctx.mod.layouts
              bufTy  = bn.ty
              elemTy = elemTyOfBuf bufTy
              eb     = tyLayoutSize lays elemTy
              al     = max (alignBytes (tyLayoutAlign lays elemTy)) 1
              eLlvm  = llvmTy lays elemTy
          ptr     <- emitElemPtr ctx bufVal idxVal eb (arrayHeaderBytes bufTy)
          oldVal  <- loadDecorated ctx eLlvm elemTy ptr 0 al False False
          bodyBB  <- mkBB ctx "upd.body"
          afterBB <- mkBB ctx "upd.after"
          emitBr ctx bodyBB
          setInsertPoint ctx afterBB
          (newPhiId, newPhiVal) <- createPhi ctx eLlvm "upd.new"
          withInlineScope fc $ do
            case rn.params of
              (p0 :: _) => bindVal fc p0 oldVal
              []        => pure ()
            insertNatMap fc.rgnEntryBB updRgn bodyBB
            lowerRgn fc updRgn RMInlineExit (Just (afterBB, Just newPhiId))
          setInsertPoint ctx afterBB
          storeAt ctx newPhiVal ptr 0 al
    _ => recordError ctx.mod "OpArrayUpdate requires buffer and index operands"

public export
emitArrayBuild : LowerRegionFn s -> FnCtx s -> Ty -> RegionId -> LlvmVal -> ST s LlvmVal
emitArrayBuild lowerRgn fc arrTy bodyRgn extent = do
  let ctx      = fc.emit
      lays     = ctx.mod.layouts
      elemTy   = elemTyOfBuf arrTy
      hdrBytes = arrayHeaderBytes arrTy
      eb       = max (tyLayoutSize lays elemTy) 1
      al       = max (alignBytes (tyLayoutAlign lays elemTy)) 1
      eLlvm    = llvmTy lays elemTy
  payload    <- emitBinOp ctx "mul" extent (ci64 eb)
  allocBytes <- emitBinOp ctx "add" (ci64 hdrBytes) payload
  cell       <- emitAllocCell ctx allocBytes
  storeHeader ctx cell 1 0 False
  whenST (isObjectArrayTy arrTy) (storeInv ctx extent cell 8 8)
  emitCountedLoop fc bodyRgn extent "ab" (Just eLlvm) AxisUpcast lowerRgn
    (\_ => pure ())
    (\_, iv, mVal, _ =>
       whenJustST mVal (\v => do
         ep <- emitElemPtr ctx cell iv eb hdrBytes
         storeAt ctx v ep 0 al))
  pure cell
