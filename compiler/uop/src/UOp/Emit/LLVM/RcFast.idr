-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Inline Perceus reference-count fast paths (matching runtime/Rc/Rc.h) and
||| Op::Dup / Op::IsUnique / Op::Reset lowering.
module UOp.Emit.LLVM.RcFast

import Data.List
import UOp.Types
import UOp.Pass.Layout
import UOp.Emit.LLVM.Types
import UOp.Emit.LLVM.Constants

%default total

-- 1. Heap-Cell Allocator, Free, Niche Tests, Managed Fields & Memo Teardown ABI

public export memoPayloadOffset : LlvmEmitOptions -> Nat
memoPayloadOffset opts = if opts.checkedRuntime then 40 else 24

public export sumNeedsReleaseHelper : SumLayoutInfo -> Bool
sumNeedsReleaseHelper si = si.maxCellBytes > 0 && any (\cl => not (ctorIsAtom cl) && any (\s => isManagedTy s.ty) (ctorFields cl)) si.ctors

public export emitIsHeapCell : LlvmVal -> SumLayoutInfo -> EmitM LlvmVal
emitIsHeapCell cell si = case si.repr of
  SLPtrNiche _ fn nc => if fn == 0 && nc == 1 then emitICmp "ne" cell nullPtr else do ai <- emitCastInst "ptrtoint" cell lI64; emitICmp "uge" ai (ci64 (fn + nc))
  _ => pure (boolVal True)

public export emitOnSumHeap : LlvmVal -> Maybe SumLayoutInfo -> String -> EmitM () -> EmitM ()
emitOnSumHeap cell (Just si) tag body = case si.repr of
  SLPtrNiche _ _ _ => do c <- emitIsHeapCell cell si; emitIfTrue c tag body
  _ => body
emitOnSumHeap _ Nothing _ body = body

public export emitOnSumHeapValue : LlvmVal -> Maybe SumLayoutInfo -> LlvmVal -> String -> EmitM LlvmVal -> EmitM LlvmVal
emitOnSumHeapValue cell (Just si) ev tag fn = case si.repr of
  SLPtrNiche _ _ _ => do c <- emitIsHeapCell cell si; emitIfValue c ev tag fn
  _ => fn
emitOnSumHeapValue _ Nothing _ _ fn = fn

public export forEachManagedField : LlvmVal -> CtorLayout -> (FieldSlot -> LlvmVal -> EmitM ()) -> EmitM ()
forEachManagedField cell cl onF = do
  st <- getState
  forEachM (ctorFields cl) (\s => if isManagedTy s.ty then do fv <- loadDecorated (llvmTy st.layouts s.ty) s.ty cell s.byteOffset (max (alignBytes s.align) 1) False True; onF s fv else pure ())

public export forEachManagedProdField : LlvmVal -> List Ty -> (LlvmVal -> Ty -> EmitM ()) -> EmitM ()
forEachManagedProdField val tys onF = do st <- getState; go st.layouts 0 tys
  where
    go : LayoutTable -> Nat -> List Ty -> EmitM ()
    go _ _ [] = pure ()
    go lays i (t :: ts) = do if isManagedTy t then do fv <- emitExtractValue val i (llvmTy lays t); onF fv t else pure (); go lays (S i) ts

public export rtCell : EmitM String
rtCell = do
  st <- getState
  declRtFull "idris_rt_cell" lPtr "noalias nonnull align 8" [(lI64, "")] EffDefault False False
    (if st.opts.checkedRuntime then "" else "allocsize(0) allockind(\"alloc,uninitialized\") \"alloc-family\"=\"idris_rt_cell\"")

public export emitAllocCell : LlvmVal -> EmitM LlvmVal
emitAllocCell bs = do fn <- rtCell; raw <- emitCall CCC lPtr fn [bs]; emitLaunderInvGroup raw

public export declFreeRt : String -> List LlvmTy -> Bool -> EmitM String
declFreeRt nm ats nn0 = do
  st <- getState
  let a0 = fmtAttrs [if nn0 then Just "nonnull" else Nothing, Just "align 8", if st.opts.checkedRuntime then Nothing else Just "allocptr"]
      ps = case ats of [] => []; (t :: ts) => (t, a0) :: map (\x => (x, "")) ts
  declRtFull nm lVoid "" ps EffDefault False False (if st.opts.checkedRuntime then "" else "allockind(\"free\") \"alloc-family\"=\"idris_rt_cell\"")

public export rtFreeToken : EmitM String
rtFreeToken = declFreeRt "idris_rt_free_token" [lPtr] True

public export emitFreeSized : LlvmVal -> Nat -> EmitM ()
emitFreeSized c bs = do fn <- declFreeRt "idris_rt_free_sized" [lPtr, lI64] True; _ <- emitCall CCC lVoid fn [c, ci64 bs]; pure ()

public export emitCallMemoDrop : LlvmVal -> EmitM ()
emitCallMemoDrop c = do fp <- loadAt lPtr c 16 0; _ <- emitIndirectCall CCC lVoid fp [c]; pure ()

public export ensureLiveMemoHead : EmitM String
ensureLiveMemoHead = do
  st <- getState
  case st.liveMemoHead of
    Just gv => pure gv
    Nothing => do addGlobal "@__idris_live_memos = internal global ptr null, align 8"; modifyState (\s => { liveMemoHead := Just "__idris_live_memos" } s); pure "__idris_live_memos"

public export ensureMemoUntrackFn : EmitM String
ensureMemoUntrackFn = do
  st <- getState
  case st.memoUntrackFn of
    Just fn => pure fn
    Nothing => do
      modifyState (\s => { memoUntrackFn := Just "__idris_memo_untrack" } s)
      emitHelperFn "__idris_memo_untrack" lVoid "" [(lPtr, "")] CCC False False (\args => case args of
        [cell] => do
          hGv <- ensureLiveMemoHead
          let hp = mkConst lPtr (llvmGlobalRef hGv)
          prev <- loadAt lPtr cell 24 0; next <- loadAt lPtr cell 32 0; hasP <- emitICmp "ne" prev nullPtr
          emitIfElse hasP "mu.p" (storeAt next prev 32 0) (do ch <- loadAt lPtr hp 0 0; ih <- emitICmp "eq" ch cell; emitIfTrue ih "mu.h" (storeAt next hp 0 0))
          hasN <- emitICmp "ne" next nullPtr; emitIfTrue hasN "mu.n" (storeAt prev next 24 0)
          storeAt nullPtr cell 24 0; storeAt nullPtr cell 32 0; emitRetVoid
        _ => emitRetVoid)

-- 2. Inline Perceus RC Fast Paths & Op::Dup / Op::IsUnique / Op::Reset

||| Single-branch inline RC increment/decrement: `sub(cnt, 1) <u 0xFFFFFFFE`
||| excludes both static (`cnt == 0`) and saturated (`cnt == 0xFFFFFFFF`) cells.
public export
emitAdjustCountFast : LlvmVal -> Bool -> EmitM ()
emitAdjustCountFast cell inc = do
  st <- getState
  if st.opts.checkedRuntime
    then do
      fn <- declRt (if inc then "idris_rt_inc_cell" else "idris_rt_unshare") lVoid [lPtr] EffDefault False False False
      _ <- emitCall CCC lVoid fn [cell]
      pure ()
    else do
      cnt <- loadAt lI32 cell 0 4
      sub1 <- emitBinOp "sub" cnt (ci32 1)
      ok <- emitICmp "ult" sub1 (mkConstInt 32 0xFFFFFFFE)
      emitIfTrue ok (if inc then "inc.f" else "unsh.f") $ do
        nv <- if inc then emitBinOp "add" cnt (ci32 1) else pure sub1
        storeAt nv cell 0 4

public export
emitUnshareFast : LlvmVal -> EmitM ()
emitUnshareFast cell = emitAdjustCountFast cell False

public export
emitIsUniqueFast : LlvmVal -> EmitM LlvmVal
emitIsUniqueFast cell = do
  st <- getState
  if st.opts.checkedRuntime
    then do
      fn <- declRt "idris_rt_is_unique" lI1 [lPtr] EffArgMemRead False False False
      emitCall CCC lI1 fn [cell]
    else do
      cnt <- loadAt lI32 cell 0 4
      emitICmp "eq" cnt (ci32 1)

||| Single-branch decrement-or-last test: `sub(cnt, 2) <u 0xFFFFFFFD` decrements
||| shared counts (`2..0xFFFFFFFE`) while returning `cnt == 1` for unique cells.
public export
emitLastCellFast : LlvmVal -> EmitM LlvmVal
emitLastCellFast cell = do
  st <- getState
  if st.opts.checkedRuntime
    then do
      fn <- declRt "idris_rt_last_cell" lI1 [lPtr] EffDefault False False False
      emitCall CCC lI1 fn [cell]
    else do
      cnt <- loadAt lI32 cell 0 4
      sub2 <- emitBinOp "sub" cnt (ci32 2)
      shared <- emitICmp "ult" sub2 (mkConstInt 32 0xFFFFFFFD)
      emitIfTrue shared "last.dec" $ do
        sub1 <- emitBinOp "sub" cnt (ci32 1)
        storeAt sub1 cell 0 4
      emitICmp "eq" cnt (ci32 1)

public export
emitLastMaybeCellFast : LlvmVal -> EmitM LlvmVal
emitLastMaybeCellFast cell = do
  st <- getState
  if st.opts.checkedRuntime
    then do
      fn <- declRt "idris_rt_last_maybe_cell" lI1 [lPtr] EffDefault False False False
      emitCall CCC lI1 fn [cell]
    else do
      nn <- emitICmp "ne" cell nullPtr
      emitIfValue nn (boolVal False) "lastm" (emitLastCellFast cell)

public export
emitLastBigFast : LlvmVal -> EmitM LlvmVal
emitLastBigFast word = do
  st <- getState
  if st.opts.checkedRuntime
    then do
      fn <- declRt "idris_rt_last_big" lI1 [lI64] EffDefault False False False
      emitCall CCC lI1 fn [word]
    else do
      low <- emitBinOp "and" word (ci64 1)
      isHeap <- emitICmp "eq" low (ci64 0)
      emitIfValue isHeap (boolVal False) "lastb" $ do
        p <- emitCastInst "inttoptr" word lPtr
        emitLastCellFast p

public export
emitIsDyingSum : LlvmVal -> Maybe SumLayoutInfo -> EmitM LlvmVal
emitIsDyingSum cell msi = emitOnSumHeapValue cell msi (boolVal False) "sh" (emitLastCellFast cell)

mutual
  public export
  emitDup : LlvmVal -> Ty -> EmitM ()
  emitDup val ty =
    if not (isManagedTy ty) then pure ()
    else case ty of
      TProd els => do st <- getState; dupProd st.layouts val 0 els
      TBig => do
        st <- getState
        if st.opts.checkedRuntime
          then do fn <- declRt "idris_rt_inc_big" lVoid [lI64] EffDefault False False False; _ <- emitCall CCC lVoid fn [val]; pure ()
          else do
            low <- emitBinOp "and" val (ci64 1)
            isHeap <- emitICmp "eq" low (ci64 0)
            emitIfTrue isHeap "incb" $ do p <- emitCastInst "inttoptr" val lPtr; emitAdjustCountFast p True
      TSum sid => do
        st <- getState
        case findSum sid st.layouts of
          Just si => if si.maxCellBytes > 0 then emitOnSumHeap val (Just si) "dup" (emitAdjustCountFast val True) else pure ()
          Nothing => pure ()
      _ => do
        st <- getState
        if st.opts.checkedRuntime
          then do fn <- declRt "idris_rt_inc_maybe_cell" lVoid [lPtr] EffDefault False False False; _ <- emitCall CCC lVoid fn [val]; pure ()
          else do nn <- emitICmp "ne" val nullPtr; emitIfTrue nn "incm" (emitAdjustCountFast val True)

  dupProd : LayoutTable -> LlvmVal -> Nat -> List Ty -> EmitM ()
  dupProd _ _ _ [] = pure ()
  dupProd lays agg i (t :: ts) = do
    if isManagedTy t then do fv <- emitExtractValue agg i (llvmTy lays t); emitDup fv t else pure ()
    dupProd lays agg (S i) ts

public export
emitIsUnique : LlvmVal -> Ty -> EmitM LlvmVal
emitIsUnique val (TSum sid) = do
  st <- getState
  case findSum sid st.layouts of
    Just si => if si.maxCellBytes == 0 then pure (boolVal False)
               else emitOnSumHeapValue val (Just si) (boolVal False) "uniq" (emitIsUniqueFast val)
    Nothing => pure (boolVal False)
emitIsUnique val _ = emitIsUniqueFast val

||| Lower `Op::Reset` using a supplied sum child-release helper emitter.
public export
emitResetWith : (SumLayoutInfo -> EmitM String) -> LlvmVal -> Ty -> EmitM LlvmVal
emitResetWith ensureRelChildren cell ty = do
  st <- getState
  let msi = case ty of TSum sid => findSum sid st.layouts; _ => Nothing
  case msi of
    Just si => if si.maxCellBytes == 0 then pure nullPtr else goReset msi
    Nothing => goReset Nothing
  where
    goReset : Maybe SumLayoutInfo -> EmitM LlvmVal
    goReset msi = emitOnSumHeapValue cell msi nullPtr "reset.heap" $ do
      uniq <- emitIsUniqueFast cell
      emitIfElseValue uniq "reset"
        (do case msi of
              Just si => if sumNeedsReleaseHelper si then do fn <- ensureRelChildren si; _ <- emitCall CCC lVoid fn [cell]; pure () else pure ()
              Nothing => pure ()
            pure cell)
        (do emitUnshareFast cell; pure nullPtr)
