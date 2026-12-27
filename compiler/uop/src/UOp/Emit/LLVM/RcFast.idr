-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Inline Perceus reference-count fast paths (matching runtime/Rc/Rc.h) and
||| Op::Dup / Op::IsUnique / Op::Reset lowering in flat `Linear.ST`.
module UOp.Emit.LLVM.RcFast

import Data.List
import Linear.ST
import UOp.Arena
import UOp.Types
import UOp.Pass.Layout
import UOp.Emit.LLVM.Types
import public UOp.Emit.LLVM.Release
import UOp.Emit.LLVM.Constants

%hide Prelude.(>>)
%default total

-- 1. Heap-cell allocation, niches and managed fields

public export emitIsHeapCell : EmitCtx s -> LlvmVal -> SumLayoutInfo -> ST s LlvmVal
emitIsHeapCell ctx cell si = case si.repr of
  SLPtrNiche u n =>
    let limit = atomLimit u n in if limit == 1
      then emitICmp ctx "ne" cell nullPtr
      else do ai <- emitCastInst ctx "ptrtoint" cell lI64; emitICmp ctx "uge" ai (ci64 limit)
  _ => pure (boolVal True)

public export emitOnSumHeap : EmitCtx s -> LlvmVal -> SumLayoutInfo -> String -> ST s () -> ST s ()
emitOnSumHeap ctx cell si tag body = case si.repr of
  SLPtrNiche _ _ => do c <- emitIsHeapCell ctx cell si; emitIfTrue ctx c tag body
  _ => body

export
emitOnSumHeapValue : EmitCtx s -> LlvmVal -> SumLayoutInfo -> LlvmVal -> String -> ST s LlvmVal -> ST s LlvmVal
emitOnSumHeapValue ctx cell si ev tag fn = case si.repr of
  SLPtrNiche _ _ => do c <- emitIsHeapCell ctx cell si; emitIfValue ctx c ev tag fn
  _ => fn

public export forEachManagedField : EmitCtx s -> LlvmVal -> CtorLayout -> (FieldSlot -> LlvmVal -> ST s ()) -> ST s ()
forEachManagedField ctx cell cl onF =
  forEachST (ctorFields cl) (\s =>
    whenST (managedSlot ctx.mod.layouts s) $ do
      fv <- loadDecorated ctx (llvmTy ctx.mod.layouts s.ty) s.ty cell s.byteOffset (max (alignBytes s.align) 1) False True
      onF s fv)

public export emitAllocCell : EmitCtx s -> LlvmVal -> ST s LlvmVal
emitAllocCell ctx bs = do
  fn <- declRtFull ctx.mod "idris_rt_cell" lPtr "noalias nonnull align 8" [(lI64, "")] EffDefault False False
    (if ctx.mod.opts.checkedRuntime then "" else "allocsize(0) allockind(\"alloc,uninitialized\") \"alloc-family\"=\"idris_rt_cell\"")
  emitRuntime ctx fn [bs] >>= emitLaunderInvGroup ctx

public export data Deallocation = FreeToken | FreeMaybeToken | FreeStr | FreeBytes Nat

export freeCell : EmitCtx s -> LlvmVal -> Deallocation -> ST s ()
freeCell ctx cell how = do
  let (name, nonnull, sizes) : (String, Bool, List LlvmVal) = case how of
        FreeToken => ("idris_rt_free_token", True, [])
        FreeMaybeToken => ("idris_rt_free_maybe_token", False, [])
        FreeStr => ("idris_rt_free_str", True, [])
        FreeBytes bytes => ("idris_rt_free_sized", True, [ci64 bytes])
      attrs = fmtAttrs [(nonnull, "nonnull"), (True, "align 8"), (not ctx.mod.opts.checkedRuntime, "allocptr")]
      params = (lPtr, attrs) :: map (\v => (v.ty, "")) sizes
  fn <- declRtFull ctx.mod name lVoid "" params EffDefault False False
    (if ctx.mod.opts.checkedRuntime then "" else "allockind(\"free\") \"alloc-family\"=\"idris_rt_cell\"")
  ignore (emitRuntime ctx fn (cell :: sizes))

export emitFramePush : EmitCtx s -> Nat -> ST s LlvmVal
emitFramePush ctx bytes = do
  fn <- declRt ctx.mod "idris_rt_frame_push" lPtr [lI64] EffDefault False False False
  emitRuntime ctx fn [ci64 bytes]

export emitFrameTop : EmitCtx s -> ST s LlvmVal
emitFrameTop ctx = do
  fn <- declRt ctx.mod "idris_rt_frame_top" lPtr [] EffDefault False False False
  emitRuntime ctx fn []

export emitFramePop : EmitCtx s -> Nat -> ST s ()
emitFramePop ctx bytes = do
  fn <- declRt ctx.mod "idris_rt_frame_pop" lVoid [lI64] EffDefault False False False
  ignore (emitRuntime ctx fn [ci64 bytes])

-- 2. Inline Perceus RC Fast Paths & Op::Dup / Op::IsUnique / Op::Reset

-- A count is static (0), unique (1), shared or saturated (all ones). One switch
-- names the states: a resting cell keeps its count, a unique cell can run its
-- own arm, and any other count takes the step.
stepCount : EmitCtx s -> LlvmVal -> (tag : String) -> (step : Integer) -> (unique : Maybe (ST s ())) -> ST s LlvmVal
stepCount ctx cell tag step unique = do
  cnt <- loadAt ctx lI32 cell 0 4
  stepBB <- mkBB ctx (tag ++ ".step")
  lasts <- mapListST (\body => map (,body) (mkBB ctx (tag ++ ".last"))) (toList unique)
  doneBB <- mkBB ctx (tag ++ ".done")
  emitSwitch ctx cnt stepBB ([(ci32 0, doneBB), (mkConstInt 32 (-1), doneBB)] ++ map (\(bb, _) => (ci32 1, bb)) lasts)
  forEachST ((stepBB, emitBinOp ctx "add" cnt (mkConstInt 32 step) >>= \n => storeAt ctx n cell 0 4) :: lasts) (\(bb, body) => do
    setInsertPoint ctx bb
    body
    ended <- hasTerminator ctx
    unlessST ended (emitBr ctx doneBB))
  setInsertPoint ctx doneBB
  pure cnt

data CountCall = IncCell | UnshareCell | UniqueCell | LastCell

checkedCount : EmitCtx s -> LlvmVal -> CountCall -> ST s LlvmVal
checkedCount ctx cell op = do
  let (name, ret, eff) = case op of
        IncCell => ("idris_rt_inc_cell", lVoid, EffDefault)
        UnshareCell => ("idris_rt_unshare", lVoid, EffDefault)
        UniqueCell => ("idris_rt_is_unique", lI1, EffArgMemRead)
        LastCell => ("idris_rt_last_cell", lI1, EffDefault)
  fn <- declRt ctx.mod name ret [lPtr] eff False False False
  emitRuntime ctx fn [cell]

emitRetain : EmitCtx s -> LlvmVal -> ST s ()
emitRetain ctx cell = ignore $
  ifST ctx.mod.opts.checkedRuntime (checkedCount ctx cell IncCell)
    (stepCount ctx cell "inc" 1 Nothing)

public export
emitUnshareFast : EmitCtx s -> LlvmVal -> ST s ()
emitUnshareFast ctx cell = ignore $
  ifST ctx.mod.opts.checkedRuntime (checkedCount ctx cell UnshareCell)
    (stepCount ctx cell "unsh" (-1) Nothing)

public export
emitIsUniqueFast : EmitCtx s -> LlvmVal -> ST s LlvmVal
emitIsUniqueFast ctx cell =
  ifST ctx.mod.opts.checkedRuntime (checkedCount ctx cell UniqueCell)
    (do cnt <- loadAt ctx lI32 cell 0 4
        emitICmp ctx "eq" cnt (ci32 1))

||| Give up one reference and run `body` when it was the last.
public export
emitOnLast : EmitCtx s -> LlvmVal -> String -> ST s () -> ST s ()
emitOnLast ctx cell tag body =
  ifST ctx.mod.opts.checkedRuntime
    (do dying <- checkedCount ctx cell LastCell
        emitIfTrue ctx dying tag body)
    (ignore (stepCount ctx cell tag (-1) (Just body)))

||| A word with a clear low bit is the address of a heap integer.
public export
emitOnHeapBig : EmitCtx s -> LlvmVal -> String -> (LlvmVal -> ST s ()) -> ST s ()
emitOnHeapBig ctx word tag body = do
  low <- emitBinOp ctx "and" word (ci64 1)
  isHeap <- emitICmp ctx "eq" low (ci64 0)
  emitIfTrue ctx isHeap tag (emitCastInst ctx "inttoptr" word lPtr >>= body)

public export
emitIsDyingSum : EmitCtx s -> LlvmVal -> SumLayoutInfo -> ST s LlvmVal
emitIsDyingSum ctx cell si = emitOnSumHeapValue ctx cell si (boolVal False) "sh" $
  ifST ctx.mod.opts.checkedRuntime (checkedCount ctx cell LastCell)
    (do cnt <- stepCount ctx cell "last" (-1) (Just (pure ()))
        emitICmp ctx "eq" cnt (ci32 1))

mutual
  -- Products descend structurally. Only unfolding a named sum spends fuel.
  emitDupFuel : Nat -> EmitCtx s -> LlvmVal -> Ty -> ST s ()
  emitDupFuel fuel ctx val (TProd els) = dupProdFuel fuel ctx val 0 els
  emitDupFuel _ ctx val TBig = emitOnHeapBig ctx val "incb" (emitRetain ctx)
  emitDupFuel Z ctx _ (TSum sid) = recordError ctx.mod (ErrOpenType (TSum sid))
  emitDupFuel (S fuel) ctx val (TSum sid) = do
      Just si <- pure (findSum sid ctx.mod.layouts) | Nothing => recordError ctx.mod (ErrOpenType (TSum sid))
      whenST si.needsRC $ case si.repr of
        SLNullPtrOption _ _ _ pty => do
          nn <- emitICmp ctx "ne" val (nullOptionVal pty)
          emitIfTrue ctx nn "dup.opt" (emitDupFuel fuel ctx val pty)
        SLInlineProd slots _ => dupProdFuel fuel ctx val 0 (map snd slots)
        SLInlineOption _ _ slots _ => do
          tag8 <- emitExtractValue ctx val 0 lI8
          isP <- emitICmp ctx "ne" tag8 (mkConstInt 8 0)
          emitIfTrue ctx isP "dup.iopt" (dupProdFuel fuel ctx val 1 (map snd slots))
        SLInlineEither t0 _ t1 _ _ => do
          fv <- emitExtractValue ctx val 1 (llvmTy ctx.mod.layouts t0)
          ifST (t0 == t1) (emitDupFuel fuel ctx fv t0) $ do
            tag8 <- emitExtractValue ctx val 0 lI8
            is0 <- emitICmp ctx "eq" tag8 (mkConstInt 8 0)
            emitIfElse ctx is0 "dup.eith" (emitDupFuel fuel ctx fv t0) (emitDupFuel fuel ctx fv t1)
        _ => emitOnSumHeap ctx val si "dup" (emitRetain ctx val)
  emitDupFuel _ ctx val ty = whenST (isManagedTy ty) $ do
    nn <- emitICmp ctx "ne" val nullPtr
    emitIfTrue ctx nn "incm" (emitRetain ctx val)

  dupProdFuel : Nat -> EmitCtx s -> LlvmVal -> Nat -> List Ty -> ST s ()
  dupProdFuel _ _ _ _ [] = pure ()
  dupProdFuel fuel ctx agg i (t :: ts) = do
    whenST (isManagedTy t) $ do
      fv <- emitExtractValue ctx agg i (llvmTy ctx.mod.layouts t)
      emitDupFuel fuel ctx fv t
    dupProdFuel fuel ctx agg (S i) ts

public export
emitDup : EmitCtx s -> LlvmVal -> Ty -> ST s ()
emitDup ctx val ty = emitDupFuel (S (sumCount ctx.mod.layouts)) ctx val ty

public export
emitIsUnique : EmitCtx s -> LlvmVal -> Ty -> ST s LlvmVal
emitIsUnique ctx val (TSum sid) =
  case findSum sid ctx.mod.layouts of
    Just si => ifST (si.maxCellBytes == 0) (pure (boolVal False))
                 (emitOnSumHeapValue ctx val si (boolVal False) "uniq" (emitIsUniqueFast ctx val))
    Nothing => failEmitVal ctx (ErrOpenType (TSum sid))
emitIsUnique ctx val _ = emitIsUniqueFast ctx val
