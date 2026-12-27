-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Inline Perceus reference-count fast paths (matching runtime/Rc/Rc.h) and
||| Op::Dup / Op::IsUnique / Op::Reset lowering in flat `Linear.ST`.
module UOp.Emit.LLVM.RcFast

import Control.WellFounded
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
      fv <- loadDecorated ctx s.ty cell s.byteOffset (max (alignBytes s.align) 1) False True
      onF s fv)

-- Dynamic allocations omit `allockind("alloc,uninitialized")` so release `-O3`
-- cannot elide an OOM-aborting allocation+free pair and break strict failure.
emitAllocCellFlag : EmitCtx s -> Bool -> LlvmVal -> ST s LlvmVal
emitAllocCellFlag ctx fixedSmall bs =
  declRtSym ctx.mod (RtCell fixedSmall) >>= \fn => emitRuntime ctx fn [bs] >>= emitLaunderInvGroup ctx

public export emitAllocCellDyn : EmitCtx s -> LlvmVal -> ST s LlvmVal
emitAllocCellDyn ctx = emitAllocCellFlag ctx False

public export emitAllocCell : EmitCtx s -> LlvmVal -> ST s LlvmVal
emitAllocCell ctx = emitAllocCellFlag ctx True

public export data Deallocation = FreeToken | FreeMaybeToken | FreeStr | FreeBytes Nat

export freeCell : EmitCtx s -> LlvmVal -> Deallocation -> ST s ()
freeCell ctx cell how = do
  let (sym, sizes) = case how of
        FreeToken       => (RtFreeToken, [])
        FreeMaybeToken  => (RtFreeMaybeToken, [])
        FreeStr         => (RtFreeStr, [])
        FreeBytes bytes => (RtFreeSized, [ci64 bytes])
  fn <- declRtSym ctx.mod sym
  ignore (emitRuntime ctx fn (cell :: sizes))

export emitFramePush : EmitCtx s -> Nat -> ST s LlvmVal
emitFramePush ctx bytes = declRtSym ctx.mod RtFramePush >>= \fn => emitRuntime ctx fn [ci64 bytes]

export emitFrameTop : EmitCtx s -> ST s LlvmVal
emitFrameTop ctx = declRtSym ctx.mod RtFrameTop >>= \fn => emitRuntime ctx fn []

export emitFramePop : EmitCtx s -> Nat -> ST s ()
emitFramePop ctx bytes = declRtSym ctx.mod RtFramePop >>= \fn => ignore (emitRuntime ctx fn [ci64 bytes])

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
  let sym = case op of
        IncCell     => RtIncCell
        UnshareCell => RtUnshare
        UniqueCell  => RtIsUnique
        LastCell    => RtLastCell
  fn <- declRtSym ctx.mod sym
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

||| Shared inline/null-niched sum traversal reused by `RcFast.emitDupAt`,
||| `Drop.dropTyAt`, and `Drop.visitCafAt` so all three emit identical guards.
public export
emitInlineSum : EmitCtx s -> String -> SumLayoutInfo -> LlvmVal ->
                (want : Ty -> ST s Bool) -> (stepOpt : Ty -> LlvmVal -> ST s ()) ->
                (step : Ty -> LlvmVal -> ST s ()) -> ST s () -> ST s ()
emitInlineSum ctx pfx si val want stepOpt step onHeap = case si.repr of
  SLNullPtrOption _ _ _ pty => do
    nn <- emitICmp ctx "ne" val (nullOptionVal pty)
    emitIfTrue ctx nn (pfx ++ ".opt") (stepOpt pty val)
  SLInlineProd slots _ => stepFields 0 (map snd slots)
  SLInlineOption _ _ slots _ => do
    tag8 <- emitExtractValue ctx val 0 lI8
    isP <- emitICmp ctx "ne" tag8 (mkConstInt 8 0)
    emitIfTrue ctx isP (pfx ++ ".iopt") (stepFields 1 (map snd slots))
  SLInlineEither t0 _ t1 _ _ => withLlvmTy ctx t0 $ \lt => do
    fv <- emitExtractValue ctx val 1 lt
    ifST (t0 == t1) (step t0 fv) $ do
      tag8 <- emitExtractValue ctx val 0 lI8
      is0 <- emitICmp ctx "eq" tag8 (mkConstInt 8 0)
      emitIfElse ctx is0 (pfx ++ ".eith") (step t0 fv) (step t1 fv)
  _ => onHeap
  where
    stepFields : Nat -> List Ty -> ST s ()
    stepFields _ [] = pure ()
    stepFields i (t :: ts) = do
      whenST !(want t) (withLlvmTy ctx t (\lt => emitExtractValue ctx val i lt >>= step t))
      stepFields (S i) ts

record DupSink (0 s : Type) (v : Type) where
  constructor MkDupSink
  onErr       : VerifyError -> ST s ()
  onField     : v -> Nat -> LlvmTy -> (v -> ST s ()) -> ST s ()
  onBig       : v -> ST s ()
  onOpt       : v -> Ty -> (v -> ST s ()) -> ST s ()
  onInlineOpt : v -> ST s () -> ST s ()
  onEither    : v -> LlvmTy -> (same : Bool) -> (v -> ST s ()) -> (v -> ST s ()) -> ST s ()
  onHeapSum   : v -> SumLayoutInfo -> ST s ()
  onBuilder   : v -> ST s ()
  onPtr       : v -> ST s ()

-- O(1) `rankOfSum` + erased `SizeAccessible` rank descent shared by LLVM emission and retain counting.
walkDupAt : {tbl : LayoutTable} -> (bound : Nat) -> (0 acc : SizeAccessible bound) ->
            (order : SumOrder tbl) -> PhysSumTable order -> DupSink s v -> v -> Ty -> ST s ()
walkDupAt {tbl} bound acc order phys sink val (TProd els) = dupProdAt bound acc 0 els
  where
    dupProdAt : (b : Nat) -> (0 a : SizeAccessible b) -> Nat -> List Ty -> ST s ()
    dupProdAt _ _ _ [] = pure ()
    dupProdAt b a i (t :: ts) = do
      whenST (isTrackedLayoutTy t tbl) $ case resolvePhysTy phys t of
        Left err      => sink.onErr err
        Right (lt, _) => sink.onField val i lt (\fv => walkDupAt b a order phys sink fv t)
      dupProdAt b a (S i) ts
walkDupAt _ _ _ _ sink val TBig = sink.onBig val
walkDupAt {tbl} bound (Access rec) order phys sink val (TSum sid) = case rankOfSum order sid of
  Nothing => sink.onErr (ErrOpenType (TSum sid))
  Just (si, rk) => whenST si.needsRC $
    let stepChild : Ty -> v -> ST s ()
        stepChild ty v = case decLTE (S rk) bound of
          EYes lt => walkDupAt rk (rec rk lt) order phys sink v ty
          ENo _   => sink.onErr (ErrOpenType (TSum sid))
        stepFields : Nat -> List Ty -> ST s ()
        stepFields _ [] = pure ()
        stepFields i (t :: ts) = do
          whenST (isTrackedLayoutTy t tbl) $ case resolvePhysTy phys t of
            Left err      => sink.onErr err
            Right (lt, _) => sink.onField val i lt (stepChild t)
          stepFields (S i) ts
    in case si.repr of
      SLNullPtrOption _ _ _ pty  => sink.onOpt val pty (stepChild pty)
      SLInlineProd slots _       => stepFields 0 (map snd slots)
      SLInlineOption _ _ slots _ => sink.onInlineOpt val (stepFields 1 (map snd slots))
      SLInlineEither t0 _ t1 _ _ => case resolvePhysTy phys t0 of
        Left err      => sink.onErr err
        Right (lt, _) => sink.onEither val lt (t0 == t1) (stepChild t0) (stepChild t1)
      _ => sink.onHeapSum val si
walkDupAt _ _ _ _ sink val TBuilder = sink.onBuilder val
walkDupAt {tbl} _ _ _ phys sink val ty = whenST (isTrackedLayoutTy ty tbl) $
  case resolvePhysTy phys ty of
    Left err      => sink.onErr err
    Right (lt, _) => whenST (lt == lPtr) (sink.onPtr val)

llvmDupSink : EmitCtx s -> DupSink s LlvmVal
llvmDupSink ctx = MkDupSink
  (recordError ctx.mod)
  (\v, i, lt, k => emitExtractValue ctx v i lt >>= k)
  (\v => emitOnHeapBig ctx v "incb" (emitRetain ctx))
  (\v, pty, k => do
    nn <- emitICmp ctx "ne" v (nullOptionVal pty)
    emitIfTrue ctx nn "dup.opt" (k v))
  (\v, k => do
    tag8 <- emitExtractValue ctx v 0 lI8
    isP <- emitICmp ctx "ne" tag8 (mkConstInt 8 0)
    emitIfTrue ctx isP "dup.iopt" k)
  (\v, lt, same, k0, k1 => do
    fv <- emitExtractValue ctx v 1 lt
    ifST same (k0 fv) $ do
      tag8 <- emitExtractValue ctx v 0 lI8
      is0 <- emitICmp ctx "eq" tag8 (mkConstInt 8 0)
      emitIfElse ctx is0 "dup.eith" (k0 fv) (k1 fv))
  (\v, si => emitOnSumHeap ctx v si "dup" (emitRetain ctx v))
  (\v => do
    cell <- emitExtractValue ctx v 0 lPtr
    nn <- emitICmp ctx "ne" cell nullPtr
    emitIfTrue ctx nn "dupb" (emitRetain ctx cell))
  (\v => do
    nn <- emitICmp ctx "ne" v nullPtr
    emitIfTrue ctx nn "incm" (emitRetain ctx v))

public export
emitDup : EmitCtx s -> LlvmVal -> Ty -> ST s ()
emitDup ctx val ty =
  let b = 3 + sumCount ctx.mod.layouts
  in walkDupAt b (sizeAccessible b) ctx.mod.sumOrder ctx.mod.physSums (llvmDupSink ctx) val ty

||| Count retain sites emitted by `emitDup` without constructing a sealed `ModCtx`.
export
countDupRetains : {tbl : LayoutTable} -> (order : SumOrder tbl) -> PhysSumTable order -> Ty -> Either VerifyError Nat
countDupRetains {tbl} order phys ty = runST (\s => do
  cnt <- newSTRef (the Nat 0)
  err <- newSTRef (the (Maybe VerifyError) Nothing)
  let bump : ST s ()
      bump = modifySTRef cnt S
      sink : DupSink s ()
      sink = MkDupSink
        (\e => modifySTRef err (\cur => maybe (Just e) Just cur))
        (\_, _, _, k => k ())
        (\_ => bump)
        (\_, _, k => k ())
        (\_, k => k)
        (\_, _, same, k0, k1 => ifST same (k0 ()) (k0 () >> k1 ()))
        (\_, _ => bump)
        (\_ => bump)
        (\_ => bump)
      b = 3 + sumCount tbl
  walkDupAt b (sizeAccessible b) order phys sink () ty
  Nothing <- readSTRef err | Just e => pure (Left e)
  Right <$> readSTRef cnt)

public export
emitIsUnique : EmitCtx s -> LlvmVal -> Ty -> ST s LlvmVal
emitIsUnique ctx val (TSum sid) =
  case findSum sid ctx.mod.layouts of
    Just si => ifST (si.maxCellBytes == 0) (pure (boolVal False))
                 (emitOnSumHeapValue ctx val si (boolVal False) "uniq" (emitIsUniqueFast ctx val))
    Nothing => failEmitVal ctx (ErrOpenType (TSum sid))
emitIsUnique ctx val _ = emitIsUniqueFast ctx val
