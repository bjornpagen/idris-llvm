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
import UOp.Pass.STTables
import UOp.Pass.TailLoop
import UOp.Emit.LLVM.Types
import UOp.Emit.LLVM.Constants
import UOp.Emit.LLVM.RcFast
import UOp.Emit.LLVM.Shard

%hide Prelude.(>>)
%default total

-- 1. Helper Symbol Naming & Release Component Planning

public export sumReleaseName, sumReleaseChildName, sumSccStepName : Nat -> String
sumReleaseName      sid = "__idris_release_sum_" ++ show sid
sumReleaseChildName sid = "__idris_release_children_sum_" ++ show sid
sumSccStepName      sid = "__idris_release_step_" ++ show sid

-- Register all local definitions before emitting any body. The remaining
-- first uses need one hidden import, including calls inside generated helpers.
callSumRelease : EmitCtx s -> Nat -> LlvmVal -> ST s ()
callSumRelease ctx sid val = do
  let nm = sumReleaseName sid
  whenST (ctx.mod.shardRole /= ShardSingle) $ do
    done <- testBitST ctx.mod.sumReleaseKnown sid
    unlessST done $ do
      setBitST ctx.mod.sumReleaseKnown sid
      _ <- declareHiddenExtern ctx.mod (MkExternDecl nm "" "nounwind cold" lVoid [(lPtr, cellArgAttrs 8)] True CCC)
      pure ()
  _ <- emitCall ctx CCC lVoid nm [val]
  pure ()

data ReleaseEdge = DirectChild Nat | MemoChild Nat

targetSum : ReleaseEdge -> Nat
targetSum (DirectChild tid) = tid
targetSum (MemoChild tid) = tid

releaseEdge : Ty -> Maybe ReleaseEdge
releaseEdge (TSum sid)         = Just (DirectChild sid)
releaseEdge (TMemo (TSum sid)) = Just (MemoChild sid)
releaseEdge _                  = Nothing

-- Charge the same region weight as fnWeight for each constructor arm and
-- for the two conditional blocks surrounding a managed field's last use.
releaseWeight : SumLayoutInfo -> Nat
releaseWeight si = foldl cost 1 si.ctors
  where
    cost : Nat -> CtorLayout -> Nat
    cost w cl = if ctorIsAtom cl then w
                else w + 4 + 8 * length (filter managedSlot (ctorFields cl))

-- Only checked memo steps may touch the entry unit's live-memo list.
hasMemo : SumLayoutInfo -> Bool
hasMemo si = any (any viaMemo . ctorFields) si.ctors
  where
    viaMemo : FieldSlot -> Bool
    viaMemo field = case releaseEdge field.ty of Just (MemoChild _) => True; _ => False

public export
releaseGroups : LayoutTable -> LlvmEmitOptions -> List ReleaseGroup
releaseGroups tbl opts =
  if opts.emitNvptxIr then [] else runST (\s => do
    let cap = foldl (\n, si => max n (S si.sumId)) 0 tbl.sums
    adj <- newSTIdTable {s} cap (the (List Nat) [])
    forEachST tbl.sums (\si =>
      whenST (si.maxCellBytes > 0) $
        forEachST si.ctors (\cl =>
          forEachST (ctorFields cl) (\slot =>
            case releaseEdge slot.ty of
              Just edge => do
                let tid = targetSum edge
                whenST (isJust (findSum tid tbl)) (modifyIdTable adj si.sumId (tid ::))
              Nothing => pure ())))
    groups <- strongComponentsST adj
    out <- newSTVec {s} (length tbl.sums)
    forEachST groups (\ids => case ids of
      [] => pure ()
      sid :: rest => do
        let members = mapMaybe (flip findSum tbl) ids
        whenST (any sumNeedsReleaseHelper members) $ do
          edges <- readIdTableOr adj sid []
          let stepped = not (isNil rest) || elem sid edges
              pinned = opts.checkedRuntime && stepped && any hasMemo members
              weight = foldl (\w, si => w + releaseWeight si) 0 members
          _ <- pushSTVec out (MkReleaseGroup (if stepped then Just sid else Nothing) members weight pinned)
          pure ())
    toListSTVec out)

-- 2. Container and value drops

uniformNonAtomBytes : List CtorLayout -> Nat -> Maybe Nat
uniformNonAtomBytes [] acc = if acc > 0 then Just acc else Nothing
uniformNonAtomBytes (cl :: rest) acc = if ctorIsAtom cl then uniformNonAtomBytes rest acc else
  let sz = ctorTotalBytes cl in if acc == 0 || acc == sz then uniformNonAtomBytes rest sz else Nothing

freeTokCall : EmitCtx s -> LlvmVal -> ST s ()
freeTokCall ctx v = do ft <- rtFreeToken ctx.mod; _ <- emitCall ctx CCC lVoid ft [v]; pure ()

-- Only use a sized release when the layout fixes the allocation class.
public export
freeSumCell : EmitCtx s -> LlvmVal -> Nat -> CtorLayout -> ST s ()
freeSumCell ctx val sid cl = do
  entry <- lookupNatMap ctx.mod.unsizedCells sid
  unknown <- case entry of
    Nothing => pure False
    Just RawSum => pure True
    Just (ReusedCtors cs) => containsNatMap cs cl.ctorId
  ifST unknown (freeTokCall ctx val) (emitFreeSized ctx val (ctorTotalBytes cl))

mutual
  public export emitDropIfNonNull : EmitCtx s -> LlvmVal -> Ty -> ST s ()
  emitDropIfNonNull ctx elem elTy = whenST (isManagedTy elTy) $ case elTy of
    TSum sid => do
      msi <- lookupSum ctx.mod sid
      case msi of
        Just si => unlessST (si.maxCellBytes == 0) (dropNZ elem elTy)
        Nothing => dropNZ elem elTy
    TProd els => dropProd ctx elem 0 els Nothing
    _ => dropNZ elem elTy
    where
      dropNZ : LlvmVal -> Ty -> ST s ()
      dropNZ v t = case v.ty of
        LPtr    => do nn <- emitICmp ctx "ne" v nullPtr; emitIfTrue ctx nn "drop.nn" (emitDropOfTy ctx v t DropFull)
        LInt bw => do nz <- emitICmp ctx "ne" v (mkConstInt bw 0); emitIfTrue ctx nz "drop.nz" (emitDropOfTy ctx v t DropFull)
        _       => emitDropOfTy ctx v t DropFull

  dropProd : EmitCtx s -> LlvmVal -> Nat -> List Ty -> Maybe DropKind -> ST s ()
  dropProd _ _ _ [] _ = pure ()
  dropProd ctx agg i (t :: ts) mDk = do
    whenST (isManagedTy t) $ do
      fv <- emitExtractValue ctx agg i (llvmTy ctx.mod.layouts t)
      case mDk of
        Nothing => emitDropIfNonNull ctx fv t
        Just dk => emitDropOfTy ctx fv t dk
    dropProd ctx agg (S i) ts mDk

  dropObjArray : EmitCtx s -> LlvmVal -> Ty -> ST s ()
  dropObjArray ctx val elTy = do
    whenST (isManagedTy elTy) $ do
      let lays = ctx.mod.layouts
          eb = max (tyLayoutSize lays elTy) 1
          al = max (alignBytes (tyLayoutAlign lays elTy)) 1
      len <- loadAt ctx lI64 val 8 8; preBB <- getInsertBlock ctx
      condBB <- mkBB ctx "drop.oarr.cond"; bodyBB <- mkBB ctx "drop.oarr.body"; doneBB <- mkBB ctx "drop.oarr.done"
      emitBr ctx condBB; setInsertPoint ctx condBB
      (ivPhi, iv) <- createPhi ctx lI64 "drop.oarr.i"; addPhiIncoming ctx ivPhi (ci64 0) preBB
      lt <- emitICmp ctx "slt" iv len; emitCondBr ctx lt bodyBB doneBB; setInsertPoint ctx bodyBB
      ep <- emitElemPtr ctx val iv eb 16; el <- loadAt ctx (llvmTy lays elTy) ep 0 al; emitDropIfNonNull ctx el elTy
      nxt <- emitBinOpFlags ctx "add" "nuw nsw" iv (ci64 1); bEnd <- getInsertBlock ctx
      addPhiIncoming ctx ivPhi nxt bEnd; emitBr ctx condBB
      setInsertPoint ctx doneBB
    freeTokCall ctx val

  public export emitDropOfTy : EmitCtx s -> LlvmVal -> Ty -> DropKind -> ST s ()
  emitDropOfTy ctx val ty dk = whenST (isManagedTy ty || ty == TReuseTok) $ case dk of
    DropToken      => freeTokCall ctx val
    DropMaybeToken => do fn <- declFreeRt ctx.mod "idris_rt_free_maybe_token" [lPtr] False; _ <- emitCall ctx CCC lVoid fn [val]; pure ()
    _ => case ty of
      TProd els => dropProd ctx val 0 els (Just dk)
      TBuilder => do
        cell <- emitExtractValue ctx val 0 lPtr
        lfn <- declRt ctx.mod "idris_rt_last_maybe_cell" lI1 [lPtr] EffDefault False False False
        isL <- emitCall ctx CCC lI1 lfn [cell]
        emitIfTrue ctx isL "drop.bld" (freeTokCall ctx cell)
      _ => case dk of
        DropUnshare => case ty of
          TSum sid => do
            msi <- lookupSum ctx.mod sid
            case msi of
              Just si => whenST (si.maxCellBytes > 0) (emitOnSumHeap ctx val (Just si) "unsh" (emitUnshareFast ctx val))
              Nothing => emitUnshareFast ctx val
          _ => emitUnshareFast ctx val
        _ => case ty of
          TBig => do
            isL <- emitLastBigFast ctx val
            emitIfTrue ctx isL "drop.big" (do p <- emitCastInst ctx "inttoptr" val lPtr; freeTokCall ctx p)
          TSum sid => do
            msi <- lookupSum ctx.mod sid
            whenJustST msi (\si =>
              unlessST (si.maxCellBytes == 0) $
                emitOnSumHeap ctx val (Just si) "niche" $ do
                  isL <- emitLastCellFast ctx val
                  emitIfTrue ctx isL "drop.sum" $
                    ifST (sumNeedsReleaseHelper si)
                      (callSumRelease ctx sid val)
                      (case uniformNonAtomBytes si.ctors 0 of
                         Just sz => do
                           unknown <- containsNatMap ctx.mod.unsizedCells sid
                           ifST unknown (freeTokCall ctx val) (emitFreeSized ctx val sz)
                         Nothing => freeTokCall ctx val))
          _ => do
            let lays = ctx.mod.layouts
            isL <- emitLastMaybeCellFast ctx val
            emitIfTrue ctx isL "drop.cell" $ case ty of
              TMemo _      => emitCallMemoDrop ctx val
              TIORef el    =>
                ifST (isManagedTy el)
                  (do v <- loadAt ctx (llvmTy lays el) val 8 (max (alignBytes (tyLayoutAlign lays el)) 1)
                      emitDropIfNonNull ctx v el
                      emitFreeSized ctx val (8 + tyLayoutSize lays el))
                  (freeTokCall ctx val)
              TIOArray el  => dropObjArray ctx val el
              TArray _ el  => dropObjArray ctx val el
              TLArray _ el => dropObjArray ctx val el
              _            => freeTokCall ctx val

-- 3. Sum child release and recursive components

public export ensureSumReleaseChildrenHelper : ModCtx s -> SumLayoutInfo -> ST s String
ensureSumReleaseChildrenHelper mod si = do
  let nm = sumReleaseChildName si.sumId
  done <- testBitST mod.sumReleaseChildDone si.sumId
  unlessST done $ do
    setBitST mod.sumReleaseChildDone si.sumId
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

sccPopName : String
sccPopName = "__idris_release_scc_pop"

-- A singleton component knows the next step even after a sibling pops.
-- Only a mutual component carries a step through the cursor and frames.
data Step a = Fixed Nat | Stored a

stepShape : ReleaseGroup -> Step ()
stepShape g = case g.members of
  [si] => Fixed si.sumId
  _ => Stored ()

export
needsSharedPop : ReleaseGroup -> Bool
needsSharedPop g = case stepShape g of
  Fixed _ => False
  Stored _ => isJust g.stepGroup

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
resume ctx (Fixed sid) = emitMustTailVoid ctx (sumSccStepName sid)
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
  _ <- emitHelperFn mod (sumSccStepName si.sumId) lVoid "" [(lPtr, cellArgAttrs 8), (lI64, "")] CCTail False True (\ctx, args =>
    case args of [c, p] => emitStepBody ctx c p; _ => emitRetVoid ctx)
  pure ()
  where
    emitMultiScc : EmitCtx s -> Cursor -> LlvmVal -> LlvmVal ->
                   CtorLayout -> List (ReleaseEdge, LlvmVal) ->
                   (LlvmVal -> Step LlvmVal -> LlvmVal -> LlvmVal -> ST s ()) -> ST s ()
    emitMultiScc ctx (MkCursor ncS nsS npS) curCell initPushed cl fields tailOrPop = do
      storeAt ctx nullPtr ncS 0 0
      _ <- mapStored nsS (\slot => storeAt ctx nullPtr slot 0 0)
      storeAt ctx initPushed npS 0 0
      let enqueue : LlvmVal -> Nat -> Bool -> ST s ()
          enqueue v cSid mayPrev = do
            mChSi <- lookupSum mod cSid
            emitOnSumHeap ctx v mChSi "scc.h" $ do
              isL <- emitLastCellFast ctx v
              emitIfTrue ctx isL "scc.p" $ do
                whenST mayPrev $ do
                  prev <- loadAt ctx lPtr ncS 0 0; hasP <- emitICmp ctx "ne" prev nullPtr
                  emitIfTrue ctx hasP "scc.sp" $ do
                    ps <- mapStored nsS (\slot => loadAt ctx lPtr slot 0 0)
                    pushRelease ctx (Pending prev ps)
                    oldNp <- loadAt ctx lI64 npS 0 0; newNp <- emitBinOp ctx "add" oldNp (ci64 1); storeAt ctx newNp npS 0 0
                storeAt ctx v ncS 0 0
                _ <- mapStored nsS (\slot => storeAt ctx (mkConst lPtr (llvmGlobalRef (sumSccStepName cSid))) slot 0 0)
                pure ()
      let goFields : Bool -> List (ReleaseEdge, LlvmVal) -> ST s ()
          goFields _ [] = pure ()
          goFields mayPrev ((edge, fv) :: rest) = do
            case edge of
              DirectChild cSid => enqueue fv cSid mayPrev
              MemoChild elSid => do
                isL <- emitLastMaybeCellFast ctx fv
                emitIfTrue ctx isL "scc.memo" $ do
                  stPtr <- gep8 ctx fv 4; stVal <- loadAt ctx lI32 stPtr 0 0; isC <- emitICmp ctx "eq" stVal (ci32 2)
                  emitIfElse ctx isC "scc.m"
                    (do storeAt ctx (ci32 3) stPtr 0 0
                        rv <- loadAt ctx (llvmTy mod.layouts (TSum elSid)) fv (memoPayloadOffset mod.opts) 0
                        whenST mod.opts.checkedRuntime $ do
                          ut <- ensureMemoUntrackFn mod; _ <- emitCall ctx CCC lVoid ut [fv]; pure ()
                        freeTokCall ctx fv; enqueue rv elSid mayPrev)
                    (emitCallMemoDrop ctx fv)
            goFields True rest
      goFields False fields
      freeSumCell ctx curCell si.sumId cl
      nc <- loadAt ctx lPtr ncS 0 0
      ns <- mapStored nsS (\slot => loadAt ctx lPtr slot 0 0)
      np <- loadAt ctx lI64 npS 0 0
      hasNc <- emitICmp ctx "ne" nc nullPtr; tailOrPop hasNc ns nc np

    emitStepBody : EmitCtx s -> LlvmVal -> LlvmVal -> ST s ()
    emitStepBody ctx curCell initPushed = do
      entryBB <- getInsertBlock ctx
      defBB <- mkBB ctx "def"; popOrRetBB <- mkBB ctx "pop.ret"; retBB <- mkBB ctx "ret"; popBB <- mkBB ctx "pop"
      setInsertPoint ctx popOrRetBB; (popPushedPhi, popPushed) <- createPhi ctx lI64 "pushed"
      isZ <- emitICmp ctx "eq" popPushed (ci64 0); emitCondBr ctx isZ retBB popBB
      setInsertPoint ctx retBB; emitRetVoid ctx; setInsertPoint ctx popBB
      case shape of
        Fixed _ => popRelease ctx shape popPushed
        Stored _ => emitMustTailVoid ctx sccPopName [nullPtr, popPushed]
      setInsertPoint ctx defBB; freeTokCall ctx curCell; addPhiIncoming ctx popPushedPhi initPushed defBB; emitBr ctx popOrRetBB
      setInsertPoint ctx entryBB
      cache <- newSTRef (the (Maybe Cursor) Nothing)
      let tailOrPop : LlvmVal -> Step LlvmVal -> LlvmVal -> LlvmVal -> ST s ()
          tailOrPop cond fp cell pushed = do
            goBB <- mkBB ctx "scc.go"; curBB <- getInsertBlock ctx
            addPhiIncoming ctx popPushedPhi pushed curBB
            emitCondBr ctx cond goBB popOrRetBB; setInsertPoint ctx goBB
            resume ctx fp [cell, pushed]
      emitSumCtorFieldSwitch ctx curCell si "c" defBB (\cl => do
        children <- newSTRef (the (List (ReleaseEdge, LlvmVal)) [])
        forEachManagedField ctx curCell cl (\slot, fv => do
          let drop = emitDropOfTy ctx fv slot.ty DropFull
          case releaseEdge slot.ty of
            Nothing => drop
            Just edge => do
              groupId <- lookupNatMap mod.sumSccGroup (targetSum edge)
              ifST (groupId == Just myGrp) (modifySTRef children ((edge, fv) ::)) drop)
        rev <- readSTRef children
        case reverse rev of
          [] => do
            freeSumCell ctx curCell si.sumId cl
            bb <- getInsertBlock ctx; addPhiIncoming ctx popPushedPhi initPushed bb; emitBr ctx popOrRetBB
          [(DirectChild cSid, fv)] => do
            layout <- lookupSum mod cSid
            dying <- emitIsDyingSum ctx fv layout
            freeSumCell ctx curCell si.sumId cl
            tailOrPop dying (Fixed cSid) fv initPushed
          fs => do
            cursor <- cursorFor ctx shape cache
            emitMultiScc ctx cursor curCell initPushed cl fs tailOrPop)

emitSumRelease : ModCtx s -> Maybe Nat -> SumLayoutInfo -> ST s ()
emitSumRelease mod groupId si = do
  _ <- emitHelperFn mod (sumReleaseName si.sumId) lVoid "" [(lPtr, cellArgAttrs 8)] CCC True True (\ctx, args => case args of
    [cell] => case groupId of
      Just _ => do
        _ <- emitCall ctx CCTail lVoid (sumSccStepName si.sumId) [cell, ci64 0]
        emitRetVoid ctx
      Nothing => do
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
    setBitST mod.sumReleaseKnown si.sumId
    whenJustST g.stepGroup (insertNatMap mod.sumSccGroup si.sumId)))
  let defs = case mod.shardRole of
               ShardSingle => mod
               _ => { helperVis := VisHidden } mod
  case mod.shardRole of
    ShardMultiLeaf => whenST (any needsSharedPop groups) $ do
      _ <- declareHiddenExtern mod (MkExternDecl sccPopName "" "nounwind" lVoid [(lPtr, ""), (lI64, "")] True CCTail)
      pure ()
    _ => whenST hasSharedPop (emitSccPop defs)
  forEachST groups (\g => do
    forEachST g.members (emitSumRelease defs g.stepGroup)
    whenJustST g.stepGroup (\groupId => forEachST g.members (emitSumSccStep mod groupId (stepShape g))))

public export emitReset : EmitCtx s -> LlvmVal -> Ty -> ST s LlvmVal
emitReset = emitResetWith ensureSumReleaseChildrenHelper
