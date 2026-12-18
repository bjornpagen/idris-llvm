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

||| Single-branch inline RC increment/decrement: `sub(cnt, 1) <u 0xFFFFFFFE`
||| excludes both static (`cnt == 0`) and saturated (`cnt == 0xFFFFFFFF`) cells.
public export
emitAdjustCountFast : EmitCtx s -> LlvmVal -> Bool -> ST s ()
emitAdjustCountFast ctx cell inc =
  ifST ctx.mod.opts.checkedRuntime
    (do fn <- declRt ctx.mod (if inc then "idris_rt_inc_cell" else "idris_rt_unshare") lVoid [lPtr] EffDefault False False False
        _ <- emitCall ctx CCC lVoid fn [cell]
        pure ())
    (do cnt <- loadAt ctx lI32 cell 0 4
        sub1 <- emitBinOp ctx "sub" cnt (ci32 1)
        ok <- emitICmp ctx "ult" sub1 (mkConstInt 32 0xFFFFFFFE)
        emitIfTrue ctx ok (if inc then "inc.f" else "unsh.f") $ do
          nv <- ifST inc (emitBinOp ctx "add" cnt (ci32 1)) (pure sub1)
          storeAt ctx nv cell 0 4)

public export
emitUnshareFast : EmitCtx s -> LlvmVal -> ST s ()
emitUnshareFast ctx cell = emitAdjustCountFast ctx cell False

public export
emitIsUniqueFast : EmitCtx s -> LlvmVal -> ST s LlvmVal
emitIsUniqueFast ctx cell =
  ifST ctx.mod.opts.checkedRuntime
    (do fn <- declRt ctx.mod "idris_rt_is_unique" lI1 [lPtr] EffArgMemRead False False False
        emitCall ctx CCC lI1 fn [cell])
    (do cnt <- loadAt ctx lI32 cell 0 4
        emitICmp ctx "eq" cnt (ci32 1))

||| Single-branch decrement-or-last test: `sub(cnt, 2) <u 0xFFFFFFFD` decrements
||| shared counts (`2..0xFFFFFFFE`) while returning `cnt == 1` for unique cells.
public export
emitLastCellFast : EmitCtx s -> LlvmVal -> ST s LlvmVal
emitLastCellFast ctx cell =
  ifST ctx.mod.opts.checkedRuntime
    (do fn <- declRt ctx.mod "idris_rt_last_cell" lI1 [lPtr] EffDefault False False False
        emitCall ctx CCC lI1 fn [cell])
    (do cnt <- loadAt ctx lI32 cell 0 4
        sub2 <- emitBinOp ctx "sub" cnt (ci32 2)
        shared <- emitICmp ctx "ult" sub2 (mkConstInt 32 0xFFFFFFFD)
        emitIfTrue ctx shared "last.dec" $ do
          sub1 <- emitBinOp ctx "sub" cnt (ci32 1)
          storeAt ctx sub1 cell 0 4
        emitICmp ctx "eq" cnt (ci32 1))

public export
emitLastMaybeCellFast : EmitCtx s -> LlvmVal -> ST s LlvmVal
emitLastMaybeCellFast ctx cell =
  ifST ctx.mod.opts.checkedRuntime
    (do fn <- declRt ctx.mod "idris_rt_last_maybe_cell" lI1 [lPtr] EffDefault False False False
        emitCall ctx CCC lI1 fn [cell])
    (do nn <- emitICmp ctx "ne" cell nullPtr
        emitIfValue ctx nn (boolVal False) "lastm" (emitLastCellFast ctx cell))

public export
emitLastBigFast : EmitCtx s -> LlvmVal -> ST s LlvmVal
emitLastBigFast ctx word =
  ifST ctx.mod.opts.checkedRuntime
    (do fn <- declRt ctx.mod "idris_rt_last_big" lI1 [lI64] EffDefault False False False
        emitCall ctx CCC lI1 fn [word])
    (do low <- emitBinOp ctx "and" word (ci64 1)
        isHeap <- emitICmp ctx "eq" low (ci64 0)
        emitIfValue ctx isHeap (boolVal False) "lastb" $ do
          p <- emitCastInst ctx "inttoptr" word lPtr
          emitLastCellFast ctx p)

public export
emitIsDyingSum : EmitCtx s -> LlvmVal -> Maybe SumLayoutInfo -> ST s LlvmVal
emitIsDyingSum ctx cell msi = emitOnSumHeapValue ctx cell msi (boolVal False) "sh" (emitLastCellFast ctx cell)

mutual
  emitDupFuel : Nat -> EmitCtx s -> LlvmVal -> Ty -> ST s ()
  emitDupFuel Z _ _ _ = pure ()
  emitDupFuel (S fuel) ctx val ty =
    whenST (isManagedTy ty) $ case ty of
      TProd els => dupProdFuel fuel ctx val 0 els
      TBig =>
        ifST ctx.mod.opts.checkedRuntime
          (do fn <- declRt ctx.mod "idris_rt_inc_big" lVoid [lI64] EffDefault False False False
              _ <- emitCall ctx CCC lVoid fn [val]
              pure ())
          (do low <- emitBinOp ctx "and" val (ci64 1)
              isHeap <- emitICmp ctx "eq" low (ci64 0)
              emitIfTrue ctx isHeap "incb" $ do
                p <- emitCastInst ctx "inttoptr" val lPtr
                emitAdjustCountFast ctx p True)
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
            _ => emitOnSumHeap ctx val (Just si) "dup" (emitAdjustCountFast ctx val True))
      _ =>
        ifST ctx.mod.opts.checkedRuntime
          (do fn <- declRt ctx.mod "idris_rt_inc_maybe_cell" lVoid [lPtr] EffDefault False False False
              _ <- emitCall ctx CCC lVoid fn [val]
              pure ())
          (do nn <- emitICmp ctx "ne" val nullPtr
              emitIfTrue ctx nn "incm" (emitAdjustCountFast ctx val True))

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
