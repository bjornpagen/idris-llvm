-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Typed O(1)-stack Perceus release helpers (0-self direct, 1-self spine loop,
||| multi-self dying-list worklist, and mutually recursive tailcc SCC step
||| helpers with O(V + E) iterative `Linear.ST` Kosaraju SCC detection).
module UOp.Emit.LLVM.Drop

import Data.List
import Data.Maybe
import Data.Nat
import Linear.ST
import UOp.Op
import UOp.Types
import UOp.Pass.Layout
import UOp.Pass.STTables
import UOp.Emit.LLVM.Types
import UOp.Emit.LLVM.Constants
import UOp.Emit.LLVM.RcFast
import UOp.Emit.LLVM.Shard

%hide Prelude.(>>)
%default total

-- 1. Helper Symbol Naming & O(V + E) Iterative Linear.ST Kosaraju SCC Detection

public export sumReleaseName, sumReleaseChildName, sumSccStepName : Nat -> String
sumReleaseName      sid = "__idris_release_sum_" ++ show sid
sumReleaseChildName sid = "__idris_release_children_sum_" ++ show sid
sumSccStepName      sid = "__idris_release_step_" ++ show sid

-- A leaf imports only the release symbols it calls, including calls inside
-- generated helpers. The owner can refer directly to forward definitions.
callSumRelease : EmitCtx s -> Nat -> LlvmVal -> ST s ()
callSumRelease ctx sid val = do
  let nm = sumReleaseName sid
  whenST (ctx.mod.shardRole == ShardMultiLeaf && not ctx.mod.opts.emitNvptxIr) $ do
    done <- testBitST ctx.mod.sumReleaseDone sid
    unlessST done $ do
      setBitST ctx.mod.sumReleaseDone sid
      _ <- declareHiddenExtern ctx.mod (MkExternDecl nm "" "nounwind cold" lVoid [(lPtr, cellArgAttrs 8)] True CCC)
      pure ()
  _ <- emitCall ctx CCC lVoid nm [val]
  pure ()

extractSumRef : Ty -> Maybe (Nat, Bool)
extractSumRef (TSum sid)         = Just (sid, False)
extractSumRef (TMemo (TSum sid)) = Just (sid, True)
extractSumRef _                  = Nothing

addEdgeST : STNatMap s (List Nat) -> STRef s Nat -> Nat -> Nat -> ST s ()
addEdgeST m edgeCnt u v = do
  cur <- lookupNatMapOr m u []
  unlessST (elem v cur) $ do
    insertNatMap m u (v :: cur)
    modifySTRef edgeCnt S

||| Populate `mod.sumSccGroup` in O(S + E) using flat `STBitSet` + `STVec` Kosaraju.
public export
computeSumSccs : ModCtx s -> ST s ()
computeSumSccs mod = do
  let cap = mod.sumCap
      nSums = length mod.layouts.sums
  adj <- newSTNatMap cap
  revAdj <- newSTNatMap cap
  selfMemo <- newSTBitSet cap
  edgeCntRef <- newSTRef (the Nat 0)
  forEachST mod.layouts.sums (\si =>
    whenST (si.maxCellBytes > 0) $
      forEachST si.ctors (\cl =>
        unlessST (ctorIsAtom cl) $
          forEachST (ctorFields cl) (\slot =>
            case extractSumRef slot.ty of
              Just (tid, isM) => do
                mt <- lookupSum mod tid
                whenJustST mt (\_ => do
                  addEdgeST adj edgeCntRef si.sumId tid
                  addEdgeST revAdj edgeCntRef tid si.sumId
                  whenST (isM && tid == si.sumId) (setBitST selfMemo si.sumId))
              Nothing => pure ())))
  -- Pass 1: iterative postorder DFS on `adj` (exact upper bound: 2 * nSums + edges + 1).
  edgeCnt <- readSTRef edgeCntRef
  let maxSteps = 2 * nSums + edgeCnt + 1
  vis1 <- newSTBitSet cap
  order <- newSTVec nSums
  stk <- newSTVec (max 16 (2 * nSums))
  forEachST mod.layouts.sums (\si => do
    let root = si.sumId
    seen <- testBitST vis1 root
    unlessST seen $ do
      _ <- pushSTVec stk (root, False)
      whileFuelST maxSteps (do
        mp <- popSTVec stk
        case mp of
          Nothing => pure False
          Just (u, True) => do
            _ <- pushSTVec order u
            pure True
          Just (u, False) => do
            done <- testBitST vis1 u
            ifST done (pure True) $ do
              setBitST vis1 u
              _ <- pushSTVec stk (u, True)
              nbrs <- lookupNatMapOr adj u []
              forEachST nbrs (\v => do
                vs <- testBitST vis1 v
                unlessST vs (do _ <- pushSTVec stk (v, False); pure ()))
              pure True))
  -- Pass 2: reverse-postorder components on `revAdj`.
  vis2 <- newSTBitSet cap
  compStk <- newSTVec (max 8 nSums)
  compMem <- newSTVec (max 8 nSums)
  nextGrpRef <- newSTRef (the Nat 1)
  ordLen <- lenSTVec order
  forDownST ordLen (\idx => do
    mu <- readSTVec order idx
    whenJustST mu (\u => do
      seen <- testBitST vis2 u
      unlessST seen $ do
        clearSTVec compMem
        setBitST vis2 u
        _ <- pushSTVec compStk u
        whileFuelST (S nSums) (do
          mp <- popSTVec compStk
          case mp of
            Nothing => pure False
            Just w => do
              _ <- pushSTVec compMem w
              nbrs <- lookupNatMapOr revAdj w []
              forEachST nbrs (\v => do
                vs <- testBitST vis2 v
                unlessST vs (do setBitST vis2 v; _ <- pushSTVec compStk v; pure ()))
              pure True)
        cLen <- lenSTVec compMem
        isSelfM <- testBitST selfMemo u
        whenST (cLen > 1 || (cLen == 1 && isSelfM)) $ do
          gid <- readSTRef nextGrpRef
          writeSTRef nextGrpRef (S gid)
          forEachVecST compMem (\w => insertNatMap mod.sumSccGroup w gid)))

-- 2. Shared Ctor-Field Switch and Container/Value Drops

public export
emitSumCtorFieldSwitch : EmitCtx s -> LlvmVal -> SumLayoutInfo -> String -> BlockId ->
                         (CtorLayout -> ST s ()) -> ST s ()
emitSumCtorFieldSwitch ctx cell si armPfx defBB onCtor = case filter (not . ctorIsAtom) si.ctors of
  [] => emitBr ctx defBB
  [cl] => onCtor cl
  pCtors => do
    raw <- loadAt ctx lI32 cell 4 4
    tag <- emitBinOp ctx "and" raw (ci32 0xFFFF)
    armList <- mapListST (\cl => do bb <- mkBB ctx (armPfx ++ show cl.ctorId); pure (cl, bb)) pCtors
    emitSwitch ctx tag defBB (map (\(cl, bb) => (ci32 cl.ctorId, bb)) armList)
    forEachST armList (\(cl, bb) => do setInsertPoint ctx bb; onCtor cl)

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

-- 3. Sum Child-Release, Iterative 0/1/Multi-Self Release, and SCC Step Helpers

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

public export ensureSccPopFn : ModCtx s -> ST s String
ensureSccPopFn mod = do
  let nm = "__idris_release_scc_pop"
  done <- readSTRef mod.sccPopDoneRef
  unlessST done $ do
    writeSTRef mod.sccPopDoneRef True
    _ <- emitHelperFn mod nm lVoid "" [(lPtr, ""), (lI64, "")] CCTail False True (\ctx, args => case args of
      [_, cnt] => do
        topFn <- declRt mod "idris_rt_frame_top" lPtr [] EffDefault False False False
        popFn <- declRt mod "idris_rt_frame_pop" lVoid [lI64] EffDefault False False False
        top <- emitCall ctx CCC lPtr topFn []; itemPtr <- gep8Signed ctx top (-16)
        curCell <- loadAt ctx lPtr itemPtr 0 0; curStep <- loadAt ctx lPtr itemPtr 8 0
        _ <- emitCall ctx CCC lVoid popFn [ci64 16]; rem <- emitBinOpFlags ctx "sub" "nsw" cnt (ci64 1)
        emitMustTailIndirectVoid ctx curStep [curCell, rem]
      _ => emitRetVoid ctx)
    pure ()
  pure nm

public export ensureSumSccStepHelper : ModCtx s -> Nat -> ST s String
ensureSumSccStepHelper mod sid = do
  let nm = sumSccStepName sid
  done <- testBitST mod.sumSccStepDone sid
  unlessST done $ do
    popName <- ensureSccPopFn mod
    setBitST mod.sumSccStepDone sid
    _ <- emitHelperFn mod nm lVoid "" [(lPtr, cellArgAttrs 8), (lI64, "")] CCTail False True (\ctx, args =>
      case args of [c, p] => emitStepBody ctx sid popName c p; _ => emitRetVoid ctx)
    pure ()
  pure nm
  where
    emitMultiScc : EmitCtx s -> Maybe (LlvmVal, LlvmVal, LlvmVal) -> String -> LlvmVal -> LlvmVal ->
                   CtorLayout -> List (FieldSlot, LlvmVal) ->
                   (LlvmVal -> LlvmVal -> LlvmVal -> LlvmVal -> ST s ()) -> ST s ()
    emitMultiScc ctx Nothing _ curCell _ cl _ _ = do freeSumCell ctx curCell sid cl; emitRetVoid ctx
    emitMultiScc ctx (Just (ncS, nsS, npS)) fPush curCell initPushed cl fields tailOrPop = do
      let mod = ctx.mod
      storeAt ctx nullPtr ncS 0 0; storeAt ctx nullPtr nsS 0 0; storeAt ctx initPushed npS 0 0
      let enqueue : LlvmVal -> Nat -> Bool -> ST s ()
          enqueue v cSid mayPrev = do
            let chFn = mkConst lPtr (llvmGlobalRef (sumSccStepName cSid))
            mChSi <- lookupSum mod cSid
            emitOnSumHeap ctx v mChSi "scc.h" $ do
              isL <- emitLastCellFast ctx v
              emitIfTrue ctx isL "scc.p" $ do
                whenST mayPrev $ do
                  prev <- loadAt ctx lPtr ncS 0 0; hasP <- emitICmp ctx "ne" prev nullPtr
                  emitIfTrue ctx hasP "scc.sp" $ do
                    sl <- emitCall ctx CCC lPtr fPush [ci64 16]; ps <- loadAt ctx lPtr nsS 0 0
                    storeAt ctx prev sl 0 0; storeAt ctx ps sl 8 0
                    oldNp <- loadAt ctx lI64 npS 0 0; newNp <- emitBinOp ctx "add" oldNp (ci64 1); storeAt ctx newNp npS 0 0
                storeAt ctx v ncS 0 0; storeAt ctx chFn nsS 0 0
      let goFields : Nat -> List (FieldSlot, LlvmVal) -> ST s ()
          goFields _ [] = pure ()
          goFields idx ((slot, fv) :: rest) = do
            case slot.ty of
              TSum cSid => enqueue fv cSid (idx > 0)
              TMemo (TSum elSid) => do
                isL <- emitLastMaybeCellFast ctx fv
                emitIfTrue ctx isL "scc.memo" $ do
                  stPtr <- gep8 ctx fv 4; stVal <- loadAt ctx lI32 stPtr 0 0; isC <- emitICmp ctx "eq" stVal (ci32 2)
                  emitIfElse ctx isC "scc.m"
                    (do storeAt ctx (ci32 3) stPtr 0 0
                        rv <- loadAt ctx (llvmTy mod.layouts (TSum elSid)) fv (memoPayloadOffset mod.opts) 0
                        whenST mod.opts.checkedRuntime $ do
                          ut <- ensureMemoUntrackFn mod; _ <- emitCall ctx CCC lVoid ut [fv]; pure ()
                        freeTokCall ctx fv; enqueue rv elSid (idx > 0))
                    (emitCallMemoDrop ctx fv)
              _ => pure ()
            goFields (S idx) rest
      goFields 0 fields; freeSumCell ctx curCell sid cl
      nc <- loadAt ctx lPtr ncS 0 0; ns <- loadAt ctx lPtr nsS 0 0; np <- loadAt ctx lI64 npS 0 0
      hasNc <- emitICmp ctx "ne" nc nullPtr; tailOrPop hasNc ns nc np

    emitStepBody : EmitCtx s -> Nat -> String -> LlvmVal -> LlvmVal -> ST s ()
    emitStepBody ctx sid popName curCell initPushed = do
      let mod = ctx.mod
      entryBB <- getInsertBlock ctx
      defBB <- mkBB ctx "def"; popOrRetBB <- mkBB ctx "pop.ret"; retBB <- mkBB ctx "ret"; popBB <- mkBB ctx "pop"
      setInsertPoint ctx popOrRetBB; (popPushedPhi, popPushed) <- createPhi ctx lI64 "pushed"
      isZ <- emitICmp ctx "eq" popPushed (ci64 0); emitCondBr ctx isZ retBB popBB
      setInsertPoint ctx retBB; emitRetVoid ctx; setInsertPoint ctx popBB; emitMustTailVoid ctx popName [nullPtr, popPushed]
      setInsertPoint ctx defBB; freeTokCall ctx curCell; addPhiIncoming ctx popPushedPhi initPushed defBB; emitBr ctx popOrRetBB
      setInsertPoint ctx entryBB
      msi <- lookupSum mod sid
      mGrp <- lookupNatMap mod.sumSccGroup sid
      case (msi, mGrp) of
        (Just si, Just myGrp) => do
          let isSccFST : Ty -> ST s Bool
              isSccFST t = case extractSumRef t of
                Just (tid, _) => do tg <- lookupNatMap mod.sumSccGroup tid; pure (tg == Just myGrp)
                Nothing => pure False
          needsMRef <- newSTRef False
          forEachST si.ctors (\cl =>
            unlessST (ctorIsAtom cl) $ do
              cntRef <- newSTRef (the Nat 0)
              hasMemoRef <- newSTRef False
              forEachST (ctorFields cl) (\s => do
                ok <- isSccFST s.ty
                whenST ok $ do
                  modifySTRef cntRef S
                  case s.ty of TMemo _ => writeSTRef hasMemoRef True; _ => pure ())
              c <- readSTRef cntRef; hm <- readSTRef hasMemoRef
              whenST (c > 1 || hm) (writeSTRef needsMRef True))
          needsM <- readSTRef needsMRef
          mSlots <- ifST needsM
                      (do nc <- emitEntryAlloca ctx "nc" lPtr 0; ns <- emitEntryAlloca ctx "ns" lPtr 0; np <- emitEntryAlloca ctx "np" lI64 0; pure (Just (nc, ns, np)))
                      (pure Nothing)
          fPush <- declRt mod "idris_rt_frame_push" lPtr [lI64] EffDefault False False False
          let tailOrPop : LlvmVal -> LlvmVal -> LlvmVal -> LlvmVal -> ST s ()
              tailOrPop cond fp cell pushed = do
                goBB <- mkBB ctx "scc.go"; curBB <- getInsertBlock ctx
                addPhiIncoming ctx popPushedPhi pushed curBB
                emitCondBr ctx cond goBB popOrRetBB; setInsertPoint ctx goBB
                emitMustTailIndirectVoid ctx fp [cell, pushed]
          emitSumCtorFieldSwitch ctx curCell si "c" defBB (\cl => do
            sccRef <- newSTRef (the (List (FieldSlot, LlvmVal)) [])
            forEachManagedField ctx curCell cl (\slot, fv => do
              inScc <- isSccFST slot.ty
              ifST inScc
                (modifySTRef sccRef ((slot, fv) ::))
                (emitDropOfTy ctx fv slot.ty DropFull))
            sccRev <- readSTRef sccRef
            case reverse sccRev of
              [] => do
                freeSumCell ctx curCell sid cl
                bb <- getInsertBlock ctx; addPhiIncoming ctx popPushedPhi initPushed bb; emitBr ctx popOrRetBB
              [(s0, fv0)] => case s0.ty of
                TSum cSid => do
                  mChSi <- lookupSum mod cSid
                  dying <- emitIsDyingSum ctx fv0 mChSi; freeSumCell ctx curCell sid cl
                  tailOrPop dying (mkConst lPtr (llvmGlobalRef (sumSccStepName cSid))) fv0 initPushed
                _ => emitMultiScc ctx mSlots fPush curCell initPushed cl [(s0, fv0)] tailOrPop
              fs => emitMultiScc ctx mSlots fPush curCell initPushed cl fs tailOrPop)
        _ => emitBr ctx defBB

public export ensureSumReleaseHelper : ModCtx s -> SumLayoutInfo -> ST s String
ensureSumReleaseHelper mod si = do
  let nm = sumReleaseName si.sumId
  done <- testBitST mod.sumReleaseDone si.sumId
  unlessST done $ do
    setBitST mod.sumReleaseDone si.sumId
    mGrp <- lookupNatMap mod.sumSccGroup si.sumId
    case mGrp of
      Just _ => do
        _ <- emitHelperFn mod nm lVoid "" [(lPtr, cellArgAttrs 8)] CCC True True (\ctx, args => case args of
          [a0] => do _ <- emitCall ctx CCTail lVoid (sumSccStepName si.sumId) [a0, ci64 0]; emitRetVoid ctx
          _ => emitRetVoid ctx)
        pure ()
      Nothing => do _ <- emitNonScc nm si; pure ()
  pure nm
  where
    maxSelfOf : SumLayoutInfo -> Nat
    maxSelfOf info = foldl (\m, cl => max m (if ctorIsAtom cl then 0 else length (filter (\s => s.ty == TSum info.sumId) (ctorFields cl)))) 0 info.ctors

    foldSelf : EmitCtx s -> SumLayoutInfo -> List LlvmVal -> LlvmVal -> LlvmVal -> Nat -> ST s (LlvmVal, LlvmVal)
    foldSelf _ _ [] nc wl _ = pure (nc, wl)
    foldSelf ctx sinfo (fv :: rest) nc wl i = do
      dying <- emitIsDyingSum ctx fv (Just sinfo)
      ifST (i == 0)
        (do nc1 <- emitSelect ctx dying fv nullPtr; foldSelf ctx sinfo rest nc1 wl 1)
        (do preBB <- getInsertBlock ctx; dBB <- mkBB ctx "sd"; mBB <- mkBB ctx "sm"
            emitCondBr ctx dying dBB mBB; setInsertPoint ctx dBB
            hasP <- emitICmp ctx "ne" nc nullPtr
            newWl <- emitIfValue ctx hasP wl "sp" (do dp <- declRt ctx.mod "idris_rt_dying_push" lPtr [lPtr, lPtr] EffDefault False False False; emitCall ctx CCC lPtr dp [nc, wl])
            dEnd <- getInsertBlock ctx; emitBr ctx mBB; setInsertPoint ctx mBB
            (ncP, nc1) <- createPhi ctx lPtr "nc"; addPhiIncoming ctx ncP nc preBB; addPhiIncoming ctx ncP fv dEnd
            (wP, wl1) <- createPhi ctx lPtr "nw"; addPhiIncoming ctx wP wl preBB; addPhiIncoming ctx wP newWl dEnd
            foldSelf ctx sinfo rest nc1 wl1 (S i))

    emitNonScc : String -> SumLayoutInfo -> ST s String
    emitNonScc nm info = let maxSelf = maxSelfOf info in
      emitHelperFn mod nm lVoid "" [(lPtr, cellArgAttrs 8)] CCC True True (\ctx, args => case args of
        [arg0] => do
          entryBB <- getInsertBlock ctx; defBB <- mkBB ctx "def"
          ifST (maxSelf == 0)
            (do emitSumCtorFieldSwitch ctx arg0 info "rel.c" defBB (\cl => do
                  forEachManagedField ctx arg0 cl (\s, fv => emitDropOfTy ctx fv s.ty DropFull)
                  freeSumCell ctx arg0 info.sumId cl; emitRetVoid ctx)
                setInsertPoint ctx defBB; freeTokCall ctx arg0; emitRetVoid ctx)
            (do let needWl = maxSelf > 1
                loopBB <- mkBB ctx "loop"
                mPopBB <- ifST needWl (map Just (mkBB ctx "pop")) (pure Nothing)
                exitBB <- mkBB ctx "exit"
                emitBr ctx loopBB; setInsertPoint ctx loopBB
                (curPhi, curV) <- createPhi ctx lPtr "cur"; addPhiIncoming ctx curPhi arg0 entryBB
                mWl <- ifST needWl
                         (do (p, v) <- createPhi ctx lPtr "wl"; addPhiIncoming ctx p nullPtr entryBB; pure (Just (p, v)))
                         (pure Nothing)
                mPopWl : Maybe PhiId <- case mPopBB of
                  Nothing => pure Nothing
                  Just popBB => do
                    setInsertPoint ctx popBB; (pPhi, pVal) <- createPhi ctx lPtr "pop.wl"; takeBB <- mkBB ctx "take"
                    hasW <- emitICmp ctx "ne" pVal nullPtr; emitCondBr ctx hasW takeBB exitBB
                    setInsertPoint ctx takeBB; addPhiIncoming ctx curPhi pVal takeBB
                    dnFn <- declRt ctx.mod "idris_rt_dying_next" lPtr [lPtr] EffDefault False False False
                    nxtWl <- emitCall ctx CCC lPtr dnFn [pVal]
                    whenJustST mWl (\(wp, _) => addPhiIncoming ctx wp nxtWl takeBB)
                    emitBr ctx loopBB; pure (Just pPhi)
                let branchDone : Maybe LlvmVal -> ST s ()
                    branchDone mwl = case (mPopBB, mPopWl, mwl) of
                      (Just pB, Just pP, Just wV) => do bb <- getInsertBlock ctx; addPhiIncoming ctx pP wV bb; emitBr ctx pB
                      _ => emitBr ctx exitBB
                setInsertPoint ctx defBB; freeTokCall ctx curV; branchDone (map Builtin.snd mWl); setInsertPoint ctx loopBB
                emitSumCtorFieldSwitch ctx curV info "rel.c" defBB (\cl => do
                  selfRef <- newSTRef (the (List LlvmVal) [])
                  forEachManagedField ctx curV cl (\slot, fv =>
                    ifST (slot.ty == TSum info.sumId)
                      (modifySTRef selfRef (fv ::))
                      (emitDropOfTy ctx fv slot.ty DropFull))
                  selfRev <- readSTRef selfRef
                  (nextCur, wlOut) <- foldSelf ctx info (reverse selfRev) nullPtr (fromMaybe nullPtr (map Builtin.snd mWl)) 0
                  freeSumCell ctx curV info.sumId cl
                  case selfRev of
                    [] => branchDone (map (const wlOut) mWl)
                    _ => do
                      endBB <- getInsertBlock ctx; addPhiIncoming ctx curPhi nextCur endBB
                      whenJustST mWl (\(wp, _) => addPhiIncoming ctx wp wlOut endBB)
                      whenJustST mPopWl (\pp => addPhiIncoming ctx pp wlOut endBB)
                      hasNc <- emitICmp ctx "ne" nextCur nullPtr
                      emitCondBr ctx hasNc loopBB (fromMaybe exitBB mPopBB))
                setInsertPoint ctx exitBB; emitRetVoid ctx)
        _ => emitRetVoid ctx)

public export emitAllSumReleaseHelpers : ModCtx s -> ST s ()
emitAllSumReleaseHelpers mod =
  unlessST (mod.opts.emitNvptxIr || mod.shardRole == ShardMultiLeaf) $ do
    computeSumSccs mod
    let defs = case mod.shardRole of
                 ShardMultiRoot => { helperVis := VisHidden } mod
                 _ => mod
    forEachST mod.layouts.sums (\si =>
      whenST (sumNeedsReleaseHelper si) (do _ <- ensureSumReleaseHelper defs si; pure ()))
    forEachST mod.layouts.sums (\si => do
      mg <- lookupNatMap mod.sumSccGroup si.sumId
      whenJustST mg (\_ => do _ <- ensureSumSccStepHelper mod si.sumId; pure ()))

public export emitReset : EmitCtx s -> LlvmVal -> Ty -> ST s LlvmVal
emitReset = emitResetWith ensureSumReleaseChildrenHelper
