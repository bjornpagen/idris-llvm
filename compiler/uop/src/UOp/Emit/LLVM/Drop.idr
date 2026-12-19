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
releaseWeight : LayoutTable -> SumLayoutInfo -> Nat
releaseWeight tbl si = foldl cost 1 si.ctors
  where
    cost : Nat -> CtorLayout -> Nat
    cost w cl = if ctorIsAtom cl then w
                else w + 4 + 8 * length (filter (managedSlot tbl) (ctorFields cl))

-- A singleton recursive sum whose constructors each have at most one direct
-- self-link (and no indirect self-links through nested containers/products)
-- never pushes pending siblings onto the frame stack.
isLinearSpine : LayoutTable -> SumLayoutInfo -> Bool
isLinearSpine tbl si = all ctorSpine si.ctors
  where
    ctorSpine : CtorLayout -> Bool
    ctorSpine cl =
      let selfSlots = filter (\s => managedSlot tbl s && elem si.sumId (releaseTargets tbl s.ty)) (ctorFields cl)
      in case selfSlots of
           [] => True
           [s] => s.ty == TSum si.sumId
           _ => False

-- A null-niched list whose only managed field is its self-link can walk the
-- entire chain in a single runtime loop with the sole-shard bin hoisted.
pureScalarSpine : LayoutTable -> SumLayoutInfo -> Maybe (CtorLayout, FieldSlot)
pureScalarSpine tbl si = case si.repr of
  SLPtrNiche u n =>
    if atomLimit u n /= 1 then Nothing
    else case filter (not . ctorIsAtom) si.ctors of
      [cl] => case filter (managedSlot tbl) (ctorFields cl) of
        [s] => if s.ty == TSum si.sumId then Just (cl, s) else Nothing
        _ => Nothing
      _ => Nothing
  _ => Nothing

public export
releaseGroups : LayoutTable -> LlvmEmitOptions -> List ReleaseGroup
releaseGroups tbl opts =
  if opts.emitNvptxIr then [] else runST (\s => do
    let cap = sumCount tbl
    adj <- newSTIdTable {s} cap (the (List Nat) [])
    forRangeST 0 cap (\slot =>
      whenJustST (sumAtSlot slot tbl) (\si =>
        eachReleaseTarget tbl si (\tid =>
          whenJustST (sumSlot tid tbl) (\target => modifyIdTable adj slot (target ::)))))
    groups <- strongComponentsST adj
    out <- newSTVec {s} cap
    forEachST groups (\ids => case ids of
      [] => pure ()
      slot :: rest => do
        let Just first = sumAtSlot slot tbl | Nothing => pure ()
        let members = first :: mapMaybe (flip sumAtSlot tbl) rest
        whenST (any (sumNeedsReleaseHelper tbl) members) $ do
          edges <- readIdTableOr adj slot []
          let kind = if not (isNil rest) then RelStepped first.sumId
                     else if elem slot edges then
                       if isLinearSpine tbl first then RelSpine first.sumId else RelStepped first.sumId
                     else RelAcyclic
              weight = foldl (\w, si => w + releaseWeight tbl si) 0 members
          _ <- pushSTVec out (MkReleaseGroup kind members weight)
          pure ())
    toListSTVec out)

-- 2. Container and value drops

freeStrCall : EmitCtx s -> LlvmVal -> ST s ()
freeStrCall ctx v = do fn <- declFreeRt ctx.mod "idris_rt_free_str" [lPtr] True; _ <- emitCall ctx CCC lVoid fn [v]; pure ()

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
  dropSlotFuel : Nat -> Sink s -> EmitCtx s -> LlvmVal -> Ty -> ST s ()
  dropSlotFuel Z _ _ _ _ = pure ()
  dropSlotFuel (S fuel) sink ctx elem elTy = whenST (isManagedTy elTy) $ case elTy of
    TSum sid => do
      case findSum sid ctx.mod.layouts of
        Just si => whenST si.needsRC $ case si.repr of
          SLNullPtrOption _ _ _ pty => do
            nn <- emitICmp ctx "ne" elem (nullOptionVal pty)
            emitIfTrue ctx nn "drop.opt" (dropValueFuel fuel sink ctx elem pty DropFull)
          SLInlineProd slots _ => dropProdFuel fuel sink ctx elem 0 (map snd slots) Nothing
          SLInlineOption _ _ slots _ => do
            tag8 <- emitExtractValue ctx elem 0 lI8
            isP <- emitICmp ctx "ne" tag8 (mkConstInt 8 0)
            emitIfTrue ctx isP "drop.iopt" (dropProdFuel fuel sink ctx elem 1 (map snd slots) Nothing)
          SLInlineEither t0 _ t1 _ _ => do
            fv <- emitExtractValue ctx elem 1 (llvmTy ctx.mod.layouts t0)
            ifST (t0 == t1)
              (dropSlotFuel fuel sink ctx fv t0)
              (do tag8 <- emitExtractValue ctx elem 0 lI8
                  is0 <- emitICmp ctx "eq" tag8 (mkConstInt 8 0)
                  emitIfElse ctx is0 "drop.eith"
                    (dropSlotFuel fuel sink ctx fv t0)
                    (dropSlotFuel fuel sink ctx fv t1))
          _ => dropNZ fuel elem elTy
        Nothing => dropNZ fuel elem elTy
    TProd els => dropProdFuel fuel sink ctx elem 0 els Nothing
    _ => dropNZ fuel elem elTy
    where
      dropNZ : Nat -> LlvmVal -> Ty -> ST s ()
      dropNZ f v t = case v.ty of
        LPtr    => do nn <- emitICmp ctx "ne" v nullPtr; emitIfTrue ctx nn "drop.nn" (dropValueFuel f sink ctx v t DropFull)
        LInt bw => do nz <- emitICmp ctx "ne" v (mkConstInt bw 0); emitIfTrue ctx nz "drop.nz" (dropValueFuel f sink ctx v t DropFull)
        _       => dropValueFuel f sink ctx v t DropFull

  dropProdFuel : Nat -> Sink s -> EmitCtx s -> LlvmVal -> Nat -> List Ty -> Maybe DropKind -> ST s ()
  dropProdFuel _ _ _ _ _ [] _ = pure ()
  dropProdFuel fuel sink ctx agg i (t :: ts) mDk = do
    whenST (isManagedTy t) $ do
      fv <- emitExtractValue ctx agg i (llvmTy ctx.mod.layouts t)
      case mDk of
        Nothing => dropSlotFuel fuel sink ctx fv t
        Just dk => dropValueFuel fuel sink ctx fv t dk
    dropProdFuel fuel sink ctx agg (S i) ts mDk

  dropObjArrayFuel : Nat -> Sink s -> EmitCtx s -> LlvmVal -> Ty -> Ty -> ST s ()
  dropObjArrayFuel fuel sink ctx val arrTy elTy = do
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
      dropSlotFuel fuel sink ctx el elTy
      nxt <- emitBinOpFlags ctx "add" "nuw nsw" iv (ci64 1); bEnd <- getInsertBlock ctx
      addPhiIncoming ctx ivPhi nxt bEnd; emitBr ctx condBB
      setInsertPoint ctx doneBB
    freeTokCall ctx val

  dropValueFuel : Nat -> Sink s -> EmitCtx s -> LlvmVal -> Ty -> DropKind -> ST s ()
  dropValueFuel Z _ _ _ _ _ = pure ()
  dropValueFuel (S fuel) sink ctx val ty dk = whenST (isManagedTy ty || ty == TReuseTok) $ case dk of
    DropToken      => freeTokCall ctx val
    DropMaybeToken => do fn <- declFreeRt ctx.mod "idris_rt_free_maybe_token" [lPtr] False; _ <- emitCall ctx CCC lVoid fn [val]; pure ()
    _ => case ty of
      TProd els => dropProdFuel fuel sink ctx val 0 els (Just dk)
      TBuilder => do
        cell <- emitExtractValue ctx val 0 lPtr
        lfn <- declRt ctx.mod "idris_rt_last_maybe_cell" lI1 [lPtr] EffDefault False False False
        isL <- emitCall ctx CCC lI1 lfn [cell]
        emitIfTrue ctx isL "drop.bld" (freeStrCall ctx cell)
      TSum sid => do
        whenJustST (findSum sid ctx.mod.layouts) (\si =>
          whenST si.needsRC $ case si.repr of
            SLNullPtrOption _ _ _ pty => do
              nn <- emitICmp ctx "ne" val (nullOptionVal pty)
              emitIfTrue ctx nn "drop.opt" (dropValueFuel fuel sink ctx val pty dk)
            SLInlineProd slots _ => dropProdFuel fuel sink ctx val 0 (map snd slots) (Just dk)
            SLInlineOption _ _ slots _ => do
              tag8 <- emitExtractValue ctx val 0 lI8
              isP <- emitICmp ctx "ne" tag8 (mkConstInt 8 0)
              emitIfTrue ctx isP "drop.iopt" (dropProdFuel fuel sink ctx val 1 (map snd slots) (Just dk))
            SLInlineEither t0 _ t1 _ _ => do
              fv <- emitExtractValue ctx val 1 (llvmTy ctx.mod.layouts t0)
              ifST (t0 == t1)
                (dropValueFuel fuel sink ctx fv t0 dk)
                (do tag8 <- emitExtractValue ctx val 0 lI8
                    is0 <- emitICmp ctx "eq" tag8 (mkConstInt 8 0)
                    emitIfElse ctx is0 "drop.eith"
                      (dropValueFuel fuel sink ctx fv t0 dk)
                      (dropValueFuel fuel sink ctx fv t1 dk))
            _ => case dk of
              DropUnshare => emitOnSumHeap ctx val (Just si) "unsh" (emitUnshareFast ctx val)
              _ => emitOnSumHeap ctx val (Just si) "niche" $ do
                isL <- emitLastCellFast ctx val
                emitIfTrue ctx isL "drop.sum" $
                  ifST (sumNeedsReleaseHelper ctx.mod.layouts si)
                    (sink sid val)
                    (case si.uniformCellBytes of
                       Just sz => do
                         unknown <- isJust <$> lookupSumEntry ctx.mod.unsizedCells sid
                         ifST unknown (freeTokCall ctx val) (emitFreeSized ctx val sz)
                       Nothing => freeTokCall ctx val))
      _ => case dk of
        DropUnshare => emitUnshareFast ctx val
        _ => case ty of
          TBig => do
            isL <- emitLastBigFast ctx val
            emitIfTrue ctx isL "drop.big" (do p <- emitCastInst ctx "inttoptr" val lPtr; freeTokCall ctx p)
          _ => do
            let lays = ctx.mod.layouts
            isL <- emitLastMaybeCellFast ctx val
            emitIfTrue ctx isL "drop.cell" $ case ty of
              TIORef el    => do
                let slot = slotLayout lays el
                whenST (isManagedTy el) $ do
                  v <- loadAt ctx (llvmTy lays el) val cellHeaderBytes (slotAlign slot)
                  dropSlotFuel fuel sink ctx v el
                emitFreeSized ctx val (refBytes slot)
              TIOArray el  => dropObjArrayFuel fuel sink ctx val ty el
              TArray _ el  => dropObjArrayFuel fuel sink ctx val ty el
              TLArray _ el => dropObjArrayFuel fuel sink ctx val ty el
              TStr         => freeStrCall ctx val
              _            => freeTokCall ctx val

dropValue : Sink s -> EmitCtx s -> LlvmVal -> Ty -> DropKind -> ST s ()
dropValue sink ctx val ty dk = dropValueFuel (S (sumCount ctx.mod.layouts)) sink ctx val ty dk

public export
emitDropIfNonNull : EmitCtx s -> LlvmVal -> Ty -> ST s ()
emitDropIfNonNull ctx = dropSlotFuel (S (sumCount ctx.mod.layouts)) (callSumRelease ctx) ctx

public export
emitDropOfTy : EmitCtx s -> LlvmVal -> Ty -> DropKind -> ST s ()
emitDropOfTy ctx = dropValue (callSumRelease ctx) ctx

-- 3. Sum child release and recursive components

public export ensureSumReleaseChildrenHelper : ModCtx s -> SumLayoutInfo -> ST s String
ensureSumReleaseChildrenHelper mod si = do
  let nm = sumReleaseChildName si.sumId
  fresh <- claimSymbol mod mod.sumReleaseChildDone si.sumId
  whenST fresh $ do
    let tier = if length si.ctors >= 8 then OptColdSize else OptCold
    _ <- emitHelperFn mod nm lVoid "" [(lPtr, cellArgAttrs 8)] CCC tier True (\ctx, args => case args of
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
  _ <- emitHelperFn mod sccPopName lVoid "" [(lPtr, ""), (lI64, "")] CCTail OptHot True (\ctx, args => case args of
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
  let tier = if length si.ctors >= 8 then OptSize else OptHot
  _ <- emitHelperFn mod (sumReleaseName si.sumId) lVoid "" [(lPtr, cellArgAttrs 8), (lI64, "")] CCTail tier True (\ctx, args =>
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
      let stepDirect : Nat -> LlvmVal -> LlvmVal -> ST s ()
          stepDirect target cell pushed =
            if target == si.sumId then do
              bb <- getInsertBlock ctx
              addPhiIncoming ctx cellPhi cell bb
              addPhiIncoming ctx pushedPhi pushed bb
              emitBr ctx loopBB
            else resume ctx (Fixed target) [cell, pushed]
      let runCursor : CtorLayout -> List (Ty, LlvmVal) -> ST s ()
          runCursor cl fs = do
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
            tailOrPop has ns nc np
      emitSumCtorFieldSwitch ctx curCell si "c" defBB (\cl => do
        children <- newSTRef (the (List (Ty, LlvmVal)) [])
        forEachManagedField ctx curCell cl (\slot, fv => do
          crossing <- anyListST (\sid => resumesIn (Just myGrp) <$> lookupSumEntry mod.sumSccGroup sid)
                                (releaseTargets mod.layouts slot.ty)
          ifST crossing (modifySTRef children ((slot.ty, fv) ::)) (emitDropOfTy ctx fv slot.ty DropFull))
        rev <- readSTRef children
        case rev of
          [] => do
            freeSumCell ctx curCell si.sumId cl
            bb <- getInsertBlock ctx; addPhiIncoming ctx popPushedPhi initPushed bb; emitBr ctx popOrRetBB
          [(TSum cSid, fv)] => case findSum cSid mod.layouts of
            Just csi => ifST (sumHasHeapCell csi.repr)
              (do dying <- emitIsDyingSum ctx fv (Just csi)
                  freeSumCell ctx curCell si.sumId cl
                  tailOrPop dying (Fixed cSid) fv initPushed)
              (runCursor cl rev)
            Nothing => do
              dying <- emitIsDyingSum ctx fv Nothing
              freeSumCell ctx curCell si.sumId cl
              tailOrPop dying (Fixed cSid) fv initPushed
          [(TSum sB, fvB), (TSum sA, fvA)] =>
            case (findSum sA mod.layouts, findSum sB mod.layouts) of
              (Just csiA, Just csiB) =>
                ifST (sumHasHeapCell csiA.repr && sumHasHeapCell csiB.repr)
                  (do -- Prefer a self-link as the tail-looped second child so
                      -- spine traversal (`List Plan`, `Tree` right-spine) loops
                      -- directly without stack allocas or indirect branches.
                      let ((s1, csi1, fv1), (s2, csi2, fv2)) =
                            if sA == si.sumId && sB /= si.sumId
                              then ((sB, csiB, fvB), (sA, csiA, fvA))
                              else ((sA, csiA, fvA), (sB, csiB, fvB))
                      ifST (s1 == s2)
                        (do d1 <- emitIsDyingSum ctx fv1 (Just csi1)
                            c1 <- emitSelect ctx d1 fv1 nullPtr
                            d2 <- emitIsDyingSum ctx fv2 (Just csi2)
                            d2BB <- mkBB ctx "scc.d2"
                            spBB <- mkBB ctx "scc.sp"
                            doneBB <- mkBB ctx "scc.done"
                            curBB <- getInsertBlock ctx
                            emitCondBr ctx d2 d2BB doneBB
                            setInsertPoint ctx d2BB
                            has1 <- emitICmp ctx "ne" c1 nullPtr
                            emitCondBr ctx has1 spBB doneBB
                            setInsertPoint ctx spBB
                            let sp1 : Step LlvmVal = case shape of
                                  Fixed _ => Fixed s1
                                  Stored _ => Stored (mkConst lPtr (llvmGlobalRef (sumReleaseName s1)))
                            pushRelease ctx (Pending c1 sp1)
                            more <- emitBinOpFlags ctx "add" "nuw" initPushed (ci64 1)
                            spEndBB <- getInsertBlock ctx
                            emitBr ctx doneBB
                            setInsertPoint ctx doneBB
                            (nextPhi, nextCell) <- createPhi ctx lPtr "scc.nx"
                            (pushPhi, nextPushed) <- createPhi ctx lI64 "scc.np"
                            addPhiIncoming ctx nextPhi c1 curBB
                            addPhiIncoming ctx pushPhi initPushed curBB
                            addPhiIncoming ctx nextPhi fv2 d2BB
                            addPhiIncoming ctx pushPhi initPushed d2BB
                            addPhiIncoming ctx nextPhi fv2 spEndBB
                            addPhiIncoming ctx pushPhi more spEndBB
                            freeSumCell ctx curCell si.sumId cl
                            hasNext <- emitICmp ctx "ne" nextCell nullPtr
                            tailOrPop hasNext (Fixed s2) nextCell nextPushed)
                        (do d1 <- emitIsDyingSum ctx fv1 (Just csi1)
                            d2 <- emitIsDyingSum ctx fv2 (Just csi2)
                            freeSumCell ctx curCell si.sumId cl
                            d2BB <- mkBB ctx "scc.d2"; not2BB <- mkBB ctx "scc.nd2"
                            bothBB <- mkBB ctx "scc.both"; only2BB <- mkBB ctx "scc.o2"
                            only1BB <- mkBB ctx "scc.o1"; noneBB <- mkBB ctx "scc.none"
                            emitCondBr ctx d2 d2BB not2BB
                            setInsertPoint ctx d2BB
                            emitCondBr ctx d1 bothBB only2BB
                            setInsertPoint ctx bothBB
                            let sp1 : Step LlvmVal = case shape of
                                  Fixed _ => Fixed s1
                                  Stored _ => Stored (mkConst lPtr (llvmGlobalRef (sumReleaseName s1)))
                            pushRelease ctx (Pending fv1 sp1)
                            more <- emitBinOpFlags ctx "add" "nuw" initPushed (ci64 1)
                            stepDirect s2 fv2 more
                            setInsertPoint ctx only2BB
                            stepDirect s2 fv2 initPushed
                            setInsertPoint ctx not2BB
                            emitCondBr ctx d1 only1BB noneBB
                            setInsertPoint ctx only1BB
                            stepDirect s1 fv1 initPushed
                            setInsertPoint ctx noneBB
                            addPhiIncoming ctx popPushedPhi initPushed noneBB
                            emitBr ctx popOrRetBB))
                  (runCursor cl rev)
              _ => runCursor cl rev
          fs => runCursor cl fs)

emitSumSpineRelease : ModCtx s -> SumLayoutInfo -> ST s ()
emitSumSpineRelease mod si = do
  let tier = if length si.ctors >= 8 then OptSize else OptHot
  _ <- emitHelperFn mod (sumReleaseName si.sumId) lVoid "" [(lPtr, cellArgAttrs 8)] CCC tier True (\ctx, args => case args of
    [argCell] => do
      unknown <- isJust <$> lookupSumEntry mod.unsizedCells si.sumId
      case (unknown, pureScalarSpine mod.layouts si) of
        (False, Just (cl, selfSlot)) => do
          fn <- declRt ctx.mod "idris_rt_free_spine" lVoid [lPtr, lI64, lI64] EffDefault False False False
          _ <- emitCall ctx CCC lVoid fn [argCell, ci64 selfSlot.byteOffset, ci64 (ctorTotalBytes cl)]
          emitRetVoid ctx
        _ => do
          entryBB <- getInsertBlock ctx
          loopBB <- mkBB ctx "loop"
          defBB <- mkBB ctx "def"
          retBB <- mkBB ctx "ret"
          emitBr ctx loopBB
          setInsertPoint ctx loopBB
          (cellPhi, curCell) <- createPhi ctx lPtr "cur"
          addPhiIncoming ctx cellPhi argCell entryBB
          setInsertPoint ctx retBB; emitRetVoid ctx
          setInsertPoint ctx defBB; freeTokCall ctx curCell; emitBr ctx retBB
          setInsertPoint ctx loopBB
          emitSumCtorFieldSwitch ctx curCell si "c" defBB (\cl => do
            selfRef <- newSTRef (the (Maybe LlvmVal) Nothing)
            forEachManagedField ctx curCell cl (\slot, fv =>
              ifST (slot.ty == TSum si.sumId)
                (writeSTRef selfRef (Just fv))
                (emitDropOfTy ctx fv slot.ty DropFull))
            mNext <- readSTRef selfRef
            case mNext of
              Nothing => do
                freeSumCell ctx curCell si.sumId cl
                emitBr ctx retBB
              Just nextCell => do
                dying <- emitIsDyingSum ctx nextCell (Just si)
                freeSumCell ctx curCell si.sumId cl
                curBB <- getInsertBlock ctx
                addPhiIncoming ctx cellPhi nextCell curBB
                emitCondBr ctx dying loopBB retBB)
    _ => emitRetVoid ctx)
  pure ()

emitSumRelease : ModCtx s -> SumLayoutInfo -> ST s ()
emitSumRelease mod si = do
  let tier = if length si.ctors >= 8 then OptColdSize else OptCold
  _ <- emitHelperFn mod (sumReleaseName si.sumId) lVoid "" [(lPtr, cellArgAttrs 8)] CCC tier True (\ctx, args => case args of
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
  forEachST groups (\g => case g.releaseKind of
    RelAcyclic   => forEachST g.members (emitSumRelease defs)
    RelSpine _   => forEachST g.members (emitSumSpineRelease defs)
    RelStepped c => forEachST g.members (emitSumSccStep defs c (stepShape g)))

public export emitReset : EmitCtx s -> LlvmVal -> Ty -> ST s LlvmVal
emitReset = emitResetWith ensureSumReleaseChildrenHelper
