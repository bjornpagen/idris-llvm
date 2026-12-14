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

||| True iff every node inside `bodyRgn` and its descendant regions is statically
||| guaranteed to terminate (licenses `!{!"llvm.loop.mustprogress"}`).
public export
loopBodyTerminatesST : FnCtx s -> RegionId -> ST s Bool
loopBodyTerminatesST fc bodyRgn = go False fc.fg.nodes
  where
    go : Bool -> List UOpNode -> ST s Bool
    go jumps [] = pure (not jumps || acyclicTransfers fc.fg)
    go jumps (n :: rest) =
      ifST (n.op /= OpJump && localProgress n) (go jumps rest) $ do
        inside <- inSubRegionST fc.fg.regions fc.rgnMap bodyRgn n.home
        ifST inside (ifST (n.op == OpJump) (go True rest) (pure False)) (go jumps rest)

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

-- The rightmost coordinate changes fastest. The body is reached only
-- when the complete product is positive, so no divisor can be zero.
bindOrdinal : FnCtx s -> LlvmVal -> List UOpId -> List LlvmVal -> ST s ()
bindOrdinal fc iv [] [] = pure ()
bindOrdinal fc iv [p] [_] = bindVal fc p iv
bindOrdinal fc iv (p :: ps) (e :: es) = do
  ix <- emitBinOp fc.emit "urem" iv e
  bindVal fc p ix
  q <- emitBinOp fc.emit "udiv" iv e
  bindOrdinal fc q ps es
bindOrdinal fc _ _ _ = recordError fc.emit.mod "iteration argument/extent mismatch"

-- A value-producing loop binds its yield and the only consumer together.
-- A range cannot request an element and a reduction cannot drop one.
emitCountedLoop : FnCtx s -> RegionId -> LlvmVal -> List LlvmVal -> String -> AxisKind -> LowerRegionFn s ->
                  (BlockId -> ST s a) ->
                  Maybe (LlvmTy, a -> LlvmVal -> LlvmVal -> ST s ()) -> ST s a
emitCountedLoop fc bodyRgn ext dims tag axis lowerRgn onCond result = do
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
  mYield <- case result of
    Nothing => pure Nothing
    Just (yt, consume) => do
      setInsertPoint ctx latchBB
      (ypId, ypVal) <- createPhi ctx yt (tag ++ ".val")
      pure (Just (ypId, consume accState iv ypVal))
  case mrn of
    Nothing => recordError ctx.mod "loop op missing body region"
    Just rn =>
      -- Undo-trail scope isolates inner SSA bindings so inner definitions never
      -- violate dominance in outer regions after the loop exits.
      withInlineScope fc $ do
        setInsertPoint ctx bodyBB
        bindOrdinal fc iv (reverse rn.params) (reverse dims)
        insertNatMap fc.rgnEntryBB bodyRgn bodyBB
        lowerRgn fc bodyRgn RMInlineExit (Just (latchBB, map Builtin.fst mYield))
  setInsertPoint ctx latchBB
  whenJustST mYield (\(_, consume) => consume)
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

combineStep : EmitCtx s -> ScalarStep -> LlvmVal -> LlvmVal -> ST s LlvmVal
combineStep ctx (MkScalarStep ac t _) = case ac of
  AcAdd => emitBinOp ctx (if isArithFloatTy t then "fadd" else "add")
  AcMul => emitBinOp ctx (if isArithFloatTy t then "fmul" else "mul")
  AcMin => emitMinMax ctx True t
  AcMax => emitMinMax ctx False t
  AcAnd => emitBinOp ctx "and"
  AcOr  => emitBinOp ctx "or"
  AcXor => emitBinOp ctx "xor"

public export
emitRange : LowerRegionFn s -> FnCtx s -> AxisKind -> RegionId -> LlvmVal -> ST s ()
emitRange lowerRgn fc axis body ext =
  emitCountedLoop fc body ext [ext] "range" axis lowerRgn (\_ => pure ()) Nothing

public export
emitReduce : LowerRegionFn s -> FnCtx s -> Reduction -> LlvmVal -> LlvmVal -> ST s LlvmVal
emitReduce lowerRgn fc red ext initVal = do
  let ctx = fc.emit
      accTy = llvmTy ctx.mod.layouts red.accTy
  (accVal, _) <- emitCountedLoop fc red.bodyId ext [ext] "red" AxisLoop lowerRgn
    (\preBB => do
       (accPhi, accV) <- createPhi ctx accTy "red.acc"
       addPhiIncoming ctx accPhi initVal preBB
       pure (accV, accPhi))
    (Just (accTy, \(accV, accPhi), _, elem => do
       comb <- combineStep ctx red.step accV elem
       curL <- getInsertBlock ctx
       addPhiIncoming ctx accPhi comb curL))
  pure accVal

public export
emitArrayUpdate : LowerRegionFn s -> FnCtx s -> UOpNode -> List LlvmVal -> ST s ()
emitArrayUpdate lowerRgn fc nd srcs = do
  let ctx = fc.emit
  InstArrayUpdate updRgn <- pure nd.instr | _ => recordError ctx.mod "expected array update"
  mrn <- lookupNatMap fc.rgnMap updRgn
  case (mrn, nd.src, srcs) of
    (Nothing, _, _) => recordError ctx.mod "OpArrayUpdate missing body region"
    (Just rn, [s0, _], [bufVal, idxVal]) => do
      mbn <- lookupValueTy fc s0
      case mbn of
        Nothing => recordError ctx.mod "OpArrayUpdate missing buffer node"
        Just bufTy => do
          TLArray 1 elemTy <- pure bufTy | _ => recordError ctx.mod "expected a vector update"
          let lays   = ctx.mod.layouts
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
              [p0] => bindVal fc p0 oldVal
              _ => recordError ctx.mod "update body must bind the old element"
            insertNatMap fc.rgnEntryBB updRgn bodyBB
            lowerRgn fc updRgn RMInlineExit (Just (afterBB, Just newPhiId))
          setInsertPoint ctx afterBB
          storeAt ctx newPhiVal ptr 0 al
    _ => recordError ctx.mod "OpArrayUpdate requires buffer and index operands"

-- Decide emptiness before any multiplication. A later zero extent must
-- suppress even a very large earlier product. Each positive partial
-- product fits signed i64 before multiplying by the next i64 extent.
elementCount : EmitCtx s -> List LlvmVal -> (LlvmVal -> ST s ()) -> ST s LlvmVal
elementCount ctx [] require = pure (ci64 1)
elementCount ctx dims require = do
  empty <- anyEmpty dims (mkConstInt 1 0)
  start <- emitSelect ctx empty (ci64 0) (ci64 1)
  productOf start dims
  where
    anyEmpty : List LlvmVal -> LlvmVal -> ST s LlvmVal
    anyEmpty [] acc = pure acc
    anyEmpty (x :: xs) acc = do
      zero <- emitICmp ctx "sle" x (ci64 0)
      next <- emitBinOp ctx "or" acc zero
      anyEmpty xs next
    productOf : LlvmVal -> List LlvmVal -> ST s LlvmVal
    productOf n [] = pure n
    productOf n (x :: xs) = do
      a <- emitCastInst ctx "zext" n (LInt 128)
      b <- emitCastInst ctx "zext" x (LInt 128)
      wide <- emitBinOp ctx "mul" a b
      valid <- emitICmp ctx "ule" wide (mkConstInt 128 9223372036854775807)
      require valid
      next <- emitCastInst ctx "trunc" wide lI64
      productOf next xs

public export
emitArrayBuild : LowerRegionFn s -> FnCtx s -> UOpNode -> RegionId -> List LlvmVal ->
                 (LlvmVal -> ST s ()) -> ST s LlvmVal
emitArrayBuild lowerRgn fc nd bodyRgn dims require = do
  TArray rank elemTy <- pure nd.ty | _ => failEmitVal fc.emit "expected array build"
  let ctx      = fc.emit
      lays     = ctx.mod.layouts
      hdrBytes = arrayHeaderBytes nd.ty
      eb       = max (tyLayoutSize lays elemTy) 1
      al       = max (alignBytes (tyLayoutAlign lays elemTy)) 1
      eLlvm    = llvmTy lays elemTy
  extent <- elementCount ctx dims require
  cell <- emitAlloc ctx nd AllocHeapObject extent require
  whenST (rank > 1) (storeDims ctx cell 0 dims)
  emitCountedLoop fc bodyRgn extent dims "ab" AxisUpcast lowerRgn
    (\_ => pure ())
    (Just (eLlvm, \_, iv, v => do
       ep <- emitElemPtr ctx cell iv eb hdrBytes
       storeAt ctx v ep 0 al))
  pure cell
  where
    storeDims : EmitCtx s -> LlvmVal -> Nat -> List LlvmVal -> ST s ()
    storeDims _ _ _ [] = pure ()
    storeDims ctx cell i (e :: es) = do
      storeInv ctx e cell (extentOffset i) 8
      storeDims ctx cell (S i) es
