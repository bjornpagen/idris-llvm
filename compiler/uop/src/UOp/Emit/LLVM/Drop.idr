-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Typed releases follow the component graph. Acyclic calls descend the graph.
||| Every cycle uses tail calls and keeps pending siblings on the frame stack.
module UOp.Emit.LLVM.Drop

import Data.List
import Data.Maybe
import Data.Nat
import Linear.ST
import UOp.Op
import UOp.Types
import UOp.Pass.Layout
import UOp.Pass.InlineGraph
import UOp.Emit.LLVM.Release
import UOp.Pass.STTables
import UOp.Pass.TailLoop
import UOp.Emit.LLVM.Types
import UOp.Emit.LLVM.Constants
import UOp.Emit.LLVM.RcFast
import UOp.Emit.LLVM.Shard

%hide Prelude.(>>)
%default total

-- 1. Helper Symbol Naming & Release Component Planning

-- A local definition and a hidden import claim the same symbol slot.
-- A helper must always refer to a sum of this module.
claimSymbol : ModCtx s -> STBitSet s -> Nat -> ST s Bool
claimSymbol mod seen sid = do
  Just slot <- pure (sumSlot sid mod.layouts)
    | Nothing => do recordError mod "missing release layout"; pure False
  taken <- testBitST seen slot
  unlessST taken (setBitST seen slot)
  pure (not taken)

-- Register all local definitions before emitting any body. The remaining
-- first uses need one hidden import, including calls inside generated helpers.
callSumRelease : EmitCtx s -> Nat -> LlvmVal -> ST s ()
callSumRelease ctx sid val = do
  stepped <- isJust <$> lookupSumEntry ctx.mod.sumSccGroup sid
  let nm = sumReleaseName sid
      cc = if stepped then CCTail else CCC
  whenST (ctx.mod.shardRole /= ShardSingle) $ do
    fresh <- claimSymbol ctx.mod ctx.mod.sumReleaseKnown sid
    whenST fresh $ do
      let args = (lPtr, cellArgAttrs 8) :: (if stepped then [(lI64, "")] else [])
      _ <- declareHiddenExtern ctx.mod (MkExternDecl nm "" "nounwind" lVoid args True cc)
      pure ()
  _ <- emitCall ctx cc lVoid nm (if stepped then [val, ci64 0] else [val])
  pure ()

-- Charge the same region weight as fnWeight for each constructor arm and
-- for the two conditional blocks surrounding a managed field's last use.
releaseWeight : SumLayoutInfo -> Nat
releaseWeight si = foldl cost 1 si.ctors
  where
    cost : Nat -> CtorLayout -> Nat
    cost w cl = if ctorIsAtom cl then w
                else w + 4 + 8 * length (filter managedSlot (ctorFields cl))

public export
releaseGroups : LayoutTable -> LlvmEmitOptions -> List ReleaseGroup
releaseGroups tbl opts =
  if opts.emitNvptxIr then [] else runST (\s => do
    let cap = sumCount tbl
    adj <- newSTIdTable {s} cap (the (List Nat) [])
    forRangeST 0 cap (\slot =>
      whenJustST (sumAtSlot slot tbl) (\si =>
        eachReleaseTarget si (\tid =>
          whenJustST (sumSlot tid tbl) (\target => modifyIdTable adj slot (target ::)))))
    groups <- strongComponentsST adj
    out <- newSTVec {s} cap
    forEachST groups (\ids => case ids of
      [] => pure ()
      slot :: rest => do
        let Just first = sumAtSlot slot tbl | Nothing => pure ()
        let members = first :: mapMaybe (flip sumAtSlot tbl) rest
        whenST (any sumNeedsReleaseHelper members) $ do
          edges <- readIdTableOr adj slot []
          let stepped = not (isNil rest) || elem slot edges
              weight = foldl (\w, si => w + releaseWeight si) 0 members
          _ <- pushSTVec out (MkReleaseGroup (if stepped then Just first.sumId else Nothing) members weight)
          pure ())
    toListSTVec out)

-- 2. Container and value drops

freeTokCall : EmitCtx s -> LlvmVal -> ST s ()
freeTokCall ctx v = do ft <- rtFreeToken ctx.mod; _ <- emitCall ctx CCC lVoid ft [v]; pure ()

-- Only use a sized release when the layout fixes the allocation class.
public export
freeSumCell : EmitCtx s -> LlvmVal -> Nat -> CtorLayout -> ST s ()
freeSumCell ctx val sid cl = do
  entry <- lookupSumEntry ctx.mod.unsizedCells sid
  unknown <- case entry of
    Nothing => pure False
    Just RawSum => pure True
    Just (ReusedCtors cs) => containsNatMap cs cl.ctorId
  ifST unknown (freeTokCall ctx val) (emitFreeSized ctx val (ctorTotalBytes cl))

-- Only the last owner crosses a sum boundary. A component can defer
-- just that action without duplicating the container traversal or RC.
Sink : Type -> Type
Sink s = Nat -> LlvmVal -> ST s ()

mutual
  dropSlot : Sink s -> EmitCtx s -> LlvmVal -> Ty -> ST s ()
  dropSlot sink ctx elem elTy = whenST (isManagedTy elTy) $ case elTy of
    TSum sid => do
      case findSum sid ctx.mod.layouts of
        Just si => unlessST (si.maxCellBytes == 0) (dropNZ elem elTy)
        Nothing => dropNZ elem elTy
    TProd els => dropProd sink ctx elem 0 els Nothing
    _ => dropNZ elem elTy
    where
      dropNZ : LlvmVal -> Ty -> ST s ()
      dropNZ v t = case v.ty of
        LPtr    => do nn <- emitICmp ctx "ne" v nullPtr; emitIfTrue ctx nn "drop.nn" (dropValue sink ctx v t DropFull)
        LInt bw => do nz <- emitICmp ctx "ne" v (mkConstInt bw 0); emitIfTrue ctx nz "drop.nz" (dropValue sink ctx v t DropFull)
        _       => dropValue sink ctx v t DropFull

  dropProd : Sink s -> EmitCtx s -> LlvmVal -> Nat -> List Ty -> Maybe DropKind -> ST s ()
  dropProd _ _ _ _ [] _ = pure ()
  dropProd sink ctx agg i (t :: ts) mDk = do
    whenST (isManagedTy t) $ do
      fv <- emitExtractValue ctx agg i (llvmTy ctx.mod.layouts t)
      case mDk of
        Nothing => dropSlot sink ctx fv t
        Just dk => dropValue sink ctx fv t dk
    dropProd sink ctx agg (S i) ts mDk

  dropObjArray : Sink s -> EmitCtx s -> LlvmVal -> Ty -> Ty -> ST s ()
  dropObjArray sink ctx val arrTy elTy = do
    whenST (isManagedTy elTy) $ do
      let lays = ctx.mod.layouts
          slot = slotLayout lays elTy
      len <- loadAt ctx lI64 val cellHeaderBytes wordBytes; preBB <- getInsertBlock ctx
      condBB <- mkBB ctx "drop.oarr.cond"; bodyBB <- mkBB ctx "drop.oarr.body"; doneBB <- mkBB ctx "drop.oarr.done"
      emitBr ctx condBB; setInsertPoint ctx condBB
      (ivPhi, iv) <- createPhi ctx lI64 "drop.oarr.i"; addPhiIncoming ctx ivPhi (ci64 0) preBB
      lt <- emitICmp ctx "slt" iv len; emitCondBr ctx lt bodyBB doneBB; setInsertPoint ctx bodyBB
      ep <- emitElemPtr ctx val iv slot (arrayHeaderBytes arrTy)
      el <- loadAt ctx (llvmTy lays elTy) ep 0 (slotAlign slot)
      dropSlot sink ctx el elTy
      nxt <- emitBinOpFlags ctx "add" "nuw nsw" iv (ci64 1); bEnd <- getInsertBlock ctx
      addPhiIncoming ctx ivPhi nxt bEnd; emitBr ctx condBB
      setInsertPoint ctx doneBB
    freeTokCall ctx val

  dropValue : Sink s -> EmitCtx s -> LlvmVal -> Ty -> DropKind -> ST s ()
  dropValue sink ctx val ty dk = whenST (isManagedTy ty || ty == TReuseTok) $ case dk of
    DropToken      => freeTokCall ctx val
    DropMaybeToken => do fn <- declFreeRt ctx.mod "idris_rt_free_maybe_token" [lPtr] False; _ <- emitCall ctx CCC lVoid fn [val]; pure ()
    _ => case ty of
      TProd els => dropProd sink ctx val 0 els (Just dk)
      TBuilder => do
        cell <- emitExtractValue ctx val 0 lPtr
        lfn <- declRt ctx.mod "idris_rt_last_maybe_cell" lI1 [lPtr] EffDefault False False False
        isL <- emitCall ctx CCC lI1 lfn [cell]
        emitIfTrue ctx isL "drop.bld" (freeTokCall ctx cell)
      _ => case dk of
        DropUnshare => case ty of
          TSum sid => do
            case findSum sid ctx.mod.layouts of
              Just si => whenST (si.maxCellBytes > 0) (emitOnSumHeap ctx val (Just si) "unsh" (emitUnshareFast ctx val))
              Nothing => emitUnshareFast ctx val
          _ => emitUnshareFast ctx val
        _ => case ty of
          TBig => do
            isL <- emitLastBigFast ctx val
            emitIfTrue ctx isL "drop.big" (do p <- emitCastInst ctx "inttoptr" val lPtr; freeTokCall ctx p)
          TSum sid => do
            whenJustST (findSum sid ctx.mod.layouts) (\si =>
              unlessST (si.maxCellBytes == 0) $
                emitOnSumHeap ctx val (Just si) "niche" $ do
                  isL <- emitLastCellFast ctx val
                  emitIfTrue ctx isL "drop.sum" $
                    ifST (sumNeedsReleaseHelper si)
                      (sink sid val)
                      (case si.uniformCellBytes of
                         Just sz => do
                           unknown <- isJust <$> lookupSumEntry ctx.mod.unsizedCells sid
                           ifST unknown (freeTokCall ctx val) (emitFreeSized ctx val sz)
                         Nothing => freeTokCall ctx val))
          _ => do
            let lays = ctx.mod.layouts
            isL <- emitLastMaybeCellFast ctx val
            emitIfTrue ctx isL "drop.cell" $ case ty of
              TIORef el    => do
                let slot = slotLayout lays el
                whenST (isManagedTy el) $ do
                  v <- loadAt ctx (llvmTy lays el) val cellHeaderBytes (slotAlign slot)
                  dropSlot sink ctx v el
                emitFreeSized ctx val (refBytes slot)
              TIOArray el  => dropObjArray sink ctx val ty el
              TArray _ el  => dropObjArray sink ctx val ty el
              TLArray _ el => dropObjArray sink ctx val ty el
              _            => freeTokCall ctx val

public export
emitDropIfNonNull : EmitCtx s -> LlvmVal -> Ty -> ST s ()
emitDropIfNonNull ctx = dropSlot (callSumRelease ctx) ctx

public export
emitDropOfTy : EmitCtx s -> LlvmVal -> Ty -> DropKind -> ST s ()
emitDropOfTy ctx = dropValue (callSumRelease ctx) ctx

-- 3. Sum child release and recursive components

public export ensureSumReleaseChildrenHelper : ModCtx s -> SumLayoutInfo -> ST s String
ensureSumReleaseChildrenHelper mod si = do
  let nm = sumReleaseChildName si.sumId
  fresh <- claimSymbol mod mod.sumReleaseChildDone si.sumId
  whenST fresh $ do
    _ <- emitHelperFn mod nm lVoid "" [(lPtr, cellArgAttrs 8)] CCC True True (\ctx, args => case args of
      [cur] => do
        exitBB <- mkBB ctx "exit"
        emitSumCtorFieldSwitch ctx cur si "relc.c" exitBB (\cl => do
          forEachManagedField ctx cur cl (\s, fv => emitDropOfTy ctx fv s.ty DropFull)
          emitBr ctx exitBB)
        setInsertPoint ctx exitBB; emitRetVoid ctx
      _ => emitRetVoid ctx)
    pure ()
  pure nm

mapStored : Step a -> (a -> ST s b) -> ST s (Step b)
mapStored (Fixed sid) _ = pure (Fixed sid)
mapStored (Stored x) f = do y <- f x; pure (Stored y)

frameBytes : Step a -> Nat
frameBytes (Fixed _) = 8
frameBytes (Stored _) = 16

record PendingRelease where
  constructor Pending
  cell : LlvmVal
  step : Step LlvmVal

resume : EmitCtx s -> Step LlvmVal -> List LlvmVal -> ST s ()
resume ctx (Fixed sid) = emitMustTailVoid ctx (sumReleaseName sid)
resume ctx (Stored fp) = emitMustTailIndirectVoid ctx fp

pushRelease : EmitCtx s -> PendingRelease -> ST s ()
pushRelease ctx item = do
  push <- declRt ctx.mod "idris_rt_frame_push" lPtr [lI64] EffDefault False False False
  frame <- emitCall ctx CCC lPtr push [ci64 (frameBytes item.step)]
  storeAt ctx item.cell frame 0 8
  _ <- mapStored item.step (\fp => storeAt ctx fp frame 8 8)
  pure ()

popRelease : EmitCtx s -> Step () -> LlvmVal -> ST s ()
popRelease ctx shape cnt = do
  let bytes = frameBytes shape
  topFn <- declRt ctx.mod "idris_rt_frame_top" lPtr [] EffDefault False False False
  popFn <- declRt ctx.mod "idris_rt_frame_pop" lVoid [lI64] EffDefault False False False
  top <- emitCall ctx CCC lPtr topFn []
  frame <- gep8Signed ctx top (negate (cast bytes))
  cell <- loadAt ctx lPtr frame 0 8
  step <- mapStored shape (\_ => loadAt ctx lPtr frame 8 8)
  _ <- emitCall ctx CCC lVoid popFn [ci64 bytes]
  rem <- emitBinOpFlags ctx "sub" "nsw" cnt (ci64 1)
  resume ctx step [cell, rem]

emitSccPop : ModCtx s -> ST s ()
emitSccPop mod = do
  _ <- emitHelperFn mod sccPopName lVoid "" [(lPtr, ""), (lI64, "")] CCTail False True (\ctx, args => case args of
    [_, cnt] => popRelease ctx (Stored ()) cnt
    _ => emitRetVoid ctx)
  pure ()

-- Allocate the cursor once, on the first arm that actually needs it.
-- A spine has no cursor and never pushes a sibling.
record Cursor where
  constructor MkCursor
  nextCell : LlvmVal
  nextStep : Step LlvmVal
  depth : LlvmVal

cursorFor : EmitCtx s -> Step () -> STRef s (Maybe Cursor) -> ST s Cursor
cursorFor ctx shape cache = do
  Just cursor <- readSTRef cache
    | Nothing => do
        c <- emitEntryAlloca ctx "nc" lPtr 0
        f <- mapStored shape (\_ => emitEntryAlloca ctx "ns" lPtr 0)
        n <- emitEntryAlloca ctx "np" lI64 0
        let cursor = MkCursor c f n
        writeSTRef cache (Just cursor)
        pure cursor
  pure cursor

emitSumSccStep : ModCtx s -> Nat -> Step () -> SumLayoutInfo -> ST s ()
emitSumSccStep mod myGrp shape si = do
  _ <- emitHelperFn mod (sumReleaseName si.sumId) lVoid "" [(lPtr, cellArgAttrs 8), (lI64, "")] CCTail False True (\ctx, args =>
    case args of [c, p] => emitStepBody ctx c p; _ => emitRetVoid ctx)
  pure ()
  where
    -- A field may contain several owners, even on its first visit.
    -- Only a cell that passed its last-owner gate can occupy the cursor.
    enqueue : EmitCtx s -> Cursor -> Nat -> LlvmVal -> ST s ()
    enqueue ctx (MkCursor ncS nsS npS) sid cell = do
      group <- lookupSumEntry mod.sumSccGroup sid
      ifST (resumesIn (Just myGrp) group)
        (do prev <- loadAt ctx lPtr ncS 0 0
            has <- emitICmp ctx "ne" prev nullPtr
            emitIfTrue ctx has "scc.sp" $ do
              ps <- mapStored nsS (\slot => loadAt ctx lPtr slot 0 0)
              pushRelease ctx (Pending prev ps)
              old <- loadAt ctx lI64 npS 0 0
              more <- emitBinOpFlags ctx "add" "nuw" old (ci64 1)
              storeAt ctx more npS 0 0
            storeAt ctx cell ncS 0 0
            _ <- mapStored nsS (\slot => storeAt ctx (mkConst lPtr (llvmGlobalRef (sumReleaseName sid))) slot 0 0)
            pure ())
        (callSumRelease ctx sid cell)

    emitStepBody : EmitCtx s -> LlvmVal -> LlvmVal -> ST s ()
    emitStepBody ctx argCell argPushed = do
      entryBB <- getInsertBlock ctx
      loopBB <- mkBB ctx "loop"
      defBB <- mkBB ctx "def"; popOrRetBB <- mkBB ctx "pop.ret"; retBB <- mkBB ctx "ret"; popBB <- mkBB ctx "pop"
      emitBr ctx loopBB
      setInsertPoint ctx loopBB
      (cellPhi, curCell) <- createPhi ctx lPtr "cur"
      (pushedPhi, initPushed) <- createPhi ctx lI64 "cur.p"
      addPhiIncoming ctx cellPhi argCell entryBB
      addPhiIncoming ctx pushedPhi argPushed entryBB
      setInsertPoint ctx popOrRetBB; (popPushedPhi, popPushed) <- createPhi ctx lI64 "pushed"
      isZ <- emitICmp ctx "eq" popPushed (ci64 0); emitCondBr ctx isZ retBB popBB
      setInsertPoint ctx retBB; emitRetVoid ctx; setInsertPoint ctx popBB
      case shape of
        Fixed _ => popRelease ctx shape popPushed
        Stored _ => emitMustTailVoid ctx sccPopName [nullPtr, popPushed]
      setInsertPoint ctx defBB; freeTokCall ctx curCell; addPhiIncoming ctx popPushedPhi initPushed defBB; emitBr ctx popOrRetBB
      setInsertPoint ctx loopBB
      let selfRef = mkConst lPtr (llvmGlobalRef (sumReleaseName si.sumId))
      cache <- newSTRef (the (Maybe Cursor) Nothing)
      let tailOrPop : LlvmVal -> Step LlvmVal -> LlvmVal -> LlvmVal -> ST s ()
          tailOrPop cond fp cell pushed = do
            goBB <- mkBB ctx "scc.go"; curBB <- getInsertBlock ctx
            addPhiIncoming ctx popPushedPhi pushed curBB
            emitCondBr ctx cond goBB popOrRetBB; setInsertPoint ctx goBB
            case fp of
              Fixed target =>
                if target == si.sumId
                  then do addPhiIncoming ctx cellPhi cell goBB
                          addPhiIncoming ctx pushedPhi pushed goBB
                          emitBr ctx loopBB
                  else resume ctx (Fixed target) [cell, pushed]
              Stored fnVal => do
                otherBB <- mkBB ctx "scc.other"
                isSelf <- emitICmp ctx "eq" fnVal selfRef
                addPhiIncoming ctx cellPhi cell goBB
                addPhiIncoming ctx pushedPhi pushed goBB
                emitCondBr ctx isSelf loopBB otherBB
                setInsertPoint ctx otherBB
                resume ctx (Stored fnVal) [cell, pushed]
      emitSumCtorFieldSwitch ctx curCell si "c" defBB (\cl => do
        children <- newSTRef (the (List (Ty, LlvmVal)) [])
        forEachManagedField ctx curCell cl (\slot, fv => do
          crossing <- anyListST (\sid => resumesIn (Just myGrp) <$> lookupSumEntry mod.sumSccGroup sid)
                                (releaseTargets slot.ty)
          ifST crossing (modifySTRef children ((slot.ty, fv) ::)) (emitDropOfTy ctx fv slot.ty DropFull))
        rev <- readSTRef children
        case rev of
          [] => do
            freeSumCell ctx curCell si.sumId cl
            bb <- getInsertBlock ctx; addPhiIncoming ctx popPushedPhi initPushed bb; emitBr ctx popOrRetBB
          [(TSum cSid, fv)] => do
            dying <- emitIsDyingSum ctx fv (findSum cSid mod.layouts)
            freeSumCell ctx curCell si.sumId cl
            tailOrPop dying (Fixed cSid) fv initPushed
          fs => do
            cursor@(MkCursor ncS nsS npS) <- cursorFor ctx shape cache
            storeAt ctx nullPtr ncS 0 0
            _ <- mapStored nsS (\slot => storeAt ctx nullPtr slot 0 0)
            storeAt ctx initPushed npS 0 0
            forEachST (reverse fs) (\(ty, fv) => dropValue (enqueue ctx cursor) ctx fv ty DropFull)
            freeSumCell ctx curCell si.sumId cl
            nc <- loadAt ctx lPtr ncS 0 0
            ns <- mapStored nsS (\slot => loadAt ctx lPtr slot 0 0)
            np <- loadAt ctx lI64 npS 0 0
            has <- emitICmp ctx "ne" nc nullPtr
            tailOrPop has ns nc np)

emitSumRelease : ModCtx s -> SumLayoutInfo -> ST s ()
emitSumRelease mod si = do
  _ <- emitHelperFn mod (sumReleaseName si.sumId) lVoid "" [(lPtr, cellArgAttrs 8)] CCC True True (\ctx, args => case args of
    [cell] => do
      defBB <- mkBB ctx "def"
      emitSumCtorFieldSwitch ctx cell si "rel.c" defBB (\cl => do
        forEachManagedField ctx cell cl (\slot, fv => emitDropOfTy ctx fv slot.ty DropFull)
        freeSumCell ctx cell si.sumId cl
        emitRetVoid ctx)
      setInsertPoint ctx defBB; freeTokCall ctx cell; emitRetVoid ctx
    _ => emitRetVoid ctx)
  pure ()

public export
emitSumReleases : ModCtx s -> Bool -> List ReleaseGroup -> ST s ()
emitSumReleases mod hasSharedPop groups = do
  forEachST groups (\g => forEachST g.members (\si => do
    _ <- claimSymbol mod mod.sumReleaseKnown si.sumId
    pure ()))
  let defs = case mod.shardRole of
               ShardSingle => mod
               _ => { helperVis := VisHidden } mod
  case mod.shardRole of
    ShardMultiLeaf => whenST (any needsSharedPop groups) $ do
      _ <- declareHiddenExtern mod (MkExternDecl sccPopName "" "nounwind" lVoid [(lPtr, ""), (lI64, "")] True CCTail)
      pure ()
    _ => whenST hasSharedPop (emitSccPop defs)
  forEachST groups (\g => case g.stepGroup of
    Nothing => forEachST g.members (emitSumRelease defs)
    Just c => forEachST g.members (emitSumSccStep defs c (stepShape g)))

public export emitReset : EmitCtx s -> LlvmVal -> Ty -> ST s LlvmVal
emitReset = emitResetWith ensureSumReleaseChildrenHelper
