-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Inline Perceus reference-count fast paths (matching runtime/Rc/Rc.h) and
||| Op::Dup / Op::IsUnique / Op::Reset lowering in flat `Linear.ST`.
module UOp.Emit.LLVM.RcFast

import Data.List
import Linear.ST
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

public export emitOnSumHeap : EmitCtx s -> LlvmVal -> Maybe SumLayoutInfo -> String -> ST s () -> ST s ()
emitOnSumHeap ctx cell (Just si) tag body = case si.repr of
  SLPtrNiche _ _ => do c <- emitIsHeapCell ctx cell si; emitIfTrue ctx c tag body
  _ => body
emitOnSumHeap _ _ Nothing _ body = body

public export emitOnSumHeapValue : EmitCtx s -> LlvmVal -> Maybe SumLayoutInfo -> LlvmVal -> String -> ST s LlvmVal -> ST s LlvmVal
emitOnSumHeapValue ctx cell (Just si) ev tag fn = case si.repr of
  SLPtrNiche _ _ => do c <- emitIsHeapCell ctx cell si; emitIfValue ctx c ev tag fn
  _ => fn
emitOnSumHeapValue _ _ Nothing _ _ fn = fn

public export forEachManagedField : EmitCtx s -> LlvmVal -> CtorLayout -> (FieldSlot -> LlvmVal -> ST s ()) -> ST s ()
forEachManagedField ctx cell cl onF =
  forEachST (ctorFields cl) (\s =>
    whenST (managedSlot ctx.mod.layouts s) $ do
      fv <- loadDecorated ctx (llvmTy ctx.mod.layouts s.ty) s.ty cell s.byteOffset (max (alignBytes s.align) 1) False True
      onF s fv)

public export forEachManagedProdField : EmitCtx s -> LlvmVal -> List Ty -> (LlvmVal -> Ty -> ST s ()) -> ST s ()
forEachManagedProdField ctx val tys onF = go 0 tys
  where
    go : Nat -> List Ty -> ST s ()
    go _ [] = pure ()
    go i (t :: ts) = do
      whenST (isManagedTy t) $ do
        fv <- emitExtractValue ctx val i (llvmTy ctx.mod.layouts t)
        onF fv t
      go (S i) ts

public export rtCell : ModCtx s -> ST s String
rtCell mod =
  declRtFull mod "idris_rt_cell" lPtr "noalias nonnull align 8" [(lI64, "")] EffDefault False False
    (if mod.opts.checkedRuntime then "" else "allocsize(0) allockind(\"alloc,uninitialized\") \"alloc-family\"=\"idris_rt_cell\"")

public export emitAllocCell : EmitCtx s -> LlvmVal -> ST s LlvmVal
emitAllocCell ctx bs = do
  fn <- rtCell ctx.mod
  raw <- emitCall ctx CCC lPtr fn [bs]
  emitLaunderInvGroup ctx raw

public export declFreeRt : ModCtx s -> String -> List LlvmTy -> Bool -> ST s String
declFreeRt mod nm ats nn0 =
  let a0 = fmtAttrs [if nn0 then Just "nonnull" else Nothing, Just "align 8", if mod.opts.checkedRuntime then Nothing else Just "allocptr"]
      ps = case ats of [] => []; (t :: ts) => (t, a0) :: map (\x => (x, "")) ts
  in declRtFull mod nm lVoid "" ps EffDefault False False
       (if mod.opts.checkedRuntime then "" else "allockind(\"free\") \"alloc-family\"=\"idris_rt_cell\"")

public export rtFreeToken : ModCtx s -> ST s String
rtFreeToken mod = declFreeRt mod "idris_rt_free_token" [lPtr] True

public export emitFreeSized : EmitCtx s -> LlvmVal -> Nat -> ST s ()
emitFreeSized ctx c bs = do
  fn <- declFreeRt ctx.mod "idris_rt_free_sized" [lPtr, lI64] True
  _ <- emitCall ctx CCC lVoid fn [c, ci64 bs]
  pure ()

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

checkedCount : EmitCtx s -> LlvmVal -> String -> LlvmTy -> LlvmMemEff -> ST s LlvmVal
checkedCount ctx cell name ret eff = do
  fn <- declRt ctx.mod name ret [lPtr] eff False False False
  emitCall ctx CCC ret fn [cell]

emitRetain : EmitCtx s -> LlvmVal -> ST s ()
emitRetain ctx cell = ignore $
  ifST ctx.mod.opts.checkedRuntime (checkedCount ctx cell "idris_rt_inc_cell" lVoid EffDefault)
    (stepCount ctx cell "inc" 1 Nothing)

public export
emitUnshareFast : EmitCtx s -> LlvmVal -> ST s ()
emitUnshareFast ctx cell = ignore $
  ifST ctx.mod.opts.checkedRuntime (checkedCount ctx cell "idris_rt_unshare" lVoid EffDefault)
    (stepCount ctx cell "unsh" (-1) Nothing)

public export
emitIsUniqueFast : EmitCtx s -> LlvmVal -> ST s LlvmVal
emitIsUniqueFast ctx cell =
  ifST ctx.mod.opts.checkedRuntime (checkedCount ctx cell "idris_rt_is_unique" lI1 EffArgMemRead)
    (do cnt <- loadAt ctx lI32 cell 0 4
        emitICmp ctx "eq" cnt (ci32 1))

||| Give up one reference and run `body` when it was the last.
public export
emitOnLast : EmitCtx s -> LlvmVal -> String -> ST s () -> ST s ()
emitOnLast ctx cell tag body =
  ifST ctx.mod.opts.checkedRuntime
    (do dying <- checkedCount ctx cell "idris_rt_last_cell" lI1 EffDefault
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
emitIsDyingSum : EmitCtx s -> LlvmVal -> Maybe SumLayoutInfo -> ST s LlvmVal
emitIsDyingSum ctx cell msi = emitOnSumHeapValue ctx cell msi (boolVal False) "sh" $
  ifST ctx.mod.opts.checkedRuntime (checkedCount ctx cell "idris_rt_last_cell" lI1 EffDefault)
    (do cnt <- stepCount ctx cell "last" (-1) (Just (pure ()))
        emitICmp ctx "eq" cnt (ci32 1))

mutual
  emitDupFuel : Nat -> EmitCtx s -> LlvmVal -> Ty -> ST s ()
  emitDupFuel Z _ _ _ = pure ()
  emitDupFuel (S fuel) ctx val ty =
    whenST (isManagedTy ty) $ case ty of
      TProd els => dupProdFuel fuel ctx val 0 els
      TBig => emitOnHeapBig ctx val "incb" (emitRetain ctx)
      TSum sid => do
        whenJustST (findSum sid ctx.mod.layouts) (\si =>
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
              ifST (t0 == t1)
                (emitDupFuel fuel ctx fv t0)
                (do tag8 <- emitExtractValue ctx val 0 lI8
                    is0 <- emitICmp ctx "eq" tag8 (mkConstInt 8 0)
                    emitIfElse ctx is0 "dup.eith"
                      (emitDupFuel fuel ctx fv t0)
                      (emitDupFuel fuel ctx fv t1))
            _ => emitOnSumHeap ctx val (Just si) "dup" (emitRetain ctx val))
      _ => do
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
                 (emitOnSumHeapValue ctx val (Just si) (boolVal False) "uniq" (emitIsUniqueFast ctx val))
    Nothing => pure (boolVal False)
emitIsUnique ctx val _ = emitIsUniqueFast ctx val

||| Lower `Op::Reset` using a supplied sum child-release helper emitter.
public export
emitResetWith : (ModCtx s -> SumLayoutInfo -> ST s String) -> EmitCtx s -> LlvmVal -> Ty -> ST s LlvmVal
emitResetWith ensureRelChildren ctx cell ty = do
  let msi = case ty of
              TSum sid => findSum sid ctx.mod.layouts
              _        => Nothing
  case msi of
    Just si => ifST (si.maxCellBytes == 0) (pure nullPtr) (goReset msi)
    Nothing => goReset Nothing
  where
    goReset : Maybe SumLayoutInfo -> ST s LlvmVal
    goReset msi = emitOnSumHeapValue ctx cell msi nullPtr "reset.heap" $ do
      uniq <- emitIsUniqueFast ctx cell
      emitIfElseValue ctx uniq "reset"
        (do whenJustST msi (\si =>
              whenST (sumNeedsReleaseHelper ctx.mod.layouts si) $ do
                fn <- ensureRelChildren ctx.mod si
                _ <- emitCall ctx CCC lVoid fn [cell]
                pure ())
            pure cell)
        (do emitUnshareFast ctx cell; pure nullPtr)
