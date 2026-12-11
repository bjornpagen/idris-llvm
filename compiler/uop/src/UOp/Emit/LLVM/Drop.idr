-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Typed O(1)-stack Perceus release helpers (0-self direct, 1-self spine loop,
||| multi-self dying-list worklist, and mutually recursive tailcc SCC step
||| helpers with fuel-free Kosaraju SCC detection).
module UOp.Emit.LLVM.Drop

import Control.WellFounded
import Data.List
import Data.Maybe
import Data.Nat
import Data.SnocList
import UOp.Op
import UOp.Types
import UOp.Pass.Layout
import UOp.Emit.LLVM.Types
import UOp.Emit.LLVM.Constants
import UOp.Emit.LLVM.RcFast

%default total

-- 1. Helper Symbol Naming & Fuel-Free Kosaraju SCC Detection

public export sumReleaseName, sumReleaseChildName, sumSccStepName : Nat -> String
sumReleaseName      sid = "__idris_release_sum_" ++ show sid
sumReleaseChildName sid = "__idris_release_children_sum_" ++ show sid
sumSccStepName      sid = "__idris_release_step_" ++ show sid

extractSumRef : Ty -> Maybe (Nat, Bool)
extractSumRef (TSum sid)         = Just (sid, False)
extractSumRef (TMemo (TSum sid)) = Just (sid, True)
extractSumRef _                  = Nothing

data RemoveRes : Nat -> Type where
  RemNone : RemoveRes n
  RemHit  : (rem : List Nat) -> (0 lt : LT (length rem) n) -> RemoveRes n

removeNatView : Nat -> (xs : List Nat) -> RemoveRes (length xs)
removeNatView _ [] = RemNone
removeNatView k (x :: xs) = if k == x then RemHit xs reflexive else case removeNatView k xs of
  RemNone => RemNone; RemHit r lt => RemHit (x :: r) (LTESucc lt)

data DfsRes : Nat -> Type where
  DfsSame : List Nat -> DfsRes n
  DfsDrop : (rem : List Nat) -> (0 lt : LT (length rem) n) -> List Nat -> DfsRes n

dfsNode : NatMap (List Nat) -> Nat -> (unvis : List Nat) -> (0 acc : SizeAccessible unvis) -> List Nat -> DfsRes (length unvis)
dfsNode adj u unvis (Access rec) out = case removeNatView u unvis of
  RemNone => DfsSame out
  RemHit u1 lt => case go (fromMaybe [] (nmLookup u adj)) u1 (rec u1 lt) out of
    DfsSame o1       => DfsDrop u1 lt (u :: o1)
    DfsDrop u2 lt2 o1 => DfsDrop u2 (transitive lt2 (lteSuccLeft lt)) (u :: o1)
  where
    go : List Nat -> (cur : List Nat) -> (0 cacc : SizeAccessible cur) -> List Nat -> DfsRes (length cur)
    go [] _ _ accOut = DfsSame accOut
    go (v :: vs) cur cacc@(Access crec) accOut = case dfsNode adj v cur cacc accOut of
      DfsSame o1 => go vs cur cacc o1
      DfsDrop uN ltN o1 => case go vs uN (crec uN ltN) o1 of
        DfsSame o2        => DfsDrop uN ltN o2
        DfsDrop u3 lt3 o2 => DfsDrop u3 (transitive lt3 (lteSuccLeft ltN)) o2

dfsAll : NatMap (List Nat) -> List Nat -> (unvis : List Nat) -> (0 acc : SizeAccessible unvis) -> List Nat -> List Nat
dfsAll _ [] _ _ out = out
dfsAll adj (v :: vs) unvis acc@(Access rec) out = case dfsNode adj v unvis acc out of
  DfsSame o1 => dfsAll adj vs unvis acc o1; DfsDrop u1 lt1 o1 => dfsAll adj vs u1 (rec u1 lt1) o1

collectComps : NatMap (List Nat) -> List Nat -> (unvis : List Nat) -> (0 acc : SizeAccessible unvis) -> List (List Nat)
collectComps _ [] _ _ = []
collectComps revAdj (u :: rest) unvis acc@(Access rec) = case dfsNode revAdj u unvis acc [] of
  DfsSame _ => collectComps revAdj rest unvis acc; DfsDrop u1 lt1 comp => comp :: collectComps revAdj rest u1 (rec u1 lt1)

public export ensureSumSccsComputed : EmitM ()
ensureSumSccsComputed = do
  st <- getState
  if st.sumSccsComputed then pure () else do
    let allIds = map (.sumId) st.layouts.sums
        (adj, revAdj, selfMemo) = buildGraph st.layouts st.layouts.sums nmEmpty nmEmpty nsEmpty
        order = dfsAll adj allIds allIds (sizeAccessible allIds) []
        grpMap = assignGroups 1 selfMemo (collectComps revAdj order allIds (sizeAccessible allIds)) nmEmpty
    putState ({ sumSccGroup := grpMap, sumSccsComputed := True } st)
  where
    addEdge : Nat -> Nat -> NatMap (List Nat) -> NatMap (List Nat)
    addEdge u v m = let cur = fromMaybe [] (nmLookup u m) in if elem v cur then m else nmInsert u (v :: cur) m
    buildGraph : LayoutTable -> List SumLayoutInfo -> NatMap (List Nat) -> NatMap (List Nat) -> NatSet -> (NatMap (List Nat), NatMap (List Nat), NatSet)
    buildGraph _ [] a r sm = (a, r, sm)
    buildGraph lays (si :: rest) a r sm = if si.maxCellBytes == 0 then buildGraph lays rest a r sm else
      let (a1, r1, sm1) = foldl (\(aa, rr, ss), cl => if ctorIsAtom cl then (aa, rr, ss) else foldl (\(a0, r0, s0), slot => case extractSumRef slot.ty of
            Just (tid, isM) => case findSum tid lays of Just _ => (addEdge si.sumId tid a0, addEdge tid si.sumId r0, if isM && tid == si.sumId then nsInsert si.sumId s0 else s0); Nothing => (a0, r0, s0)
            Nothing => (a0, r0, s0)) (aa, rr, ss) (ctorFields cl)) (a, r, sm) si.ctors
      in buildGraph lays rest a1 r1 sm1
    assignGroups : Nat -> NatSet -> List (List Nat) -> NatMap Nat -> NatMap Nat
    assignGroups _ _ [] acc = acc
    assignGroups gid sm (c :: cs) acc = case c of
      [] => assignGroups gid sm cs acc
      [w] => if nsMember w sm then assignGroups (S gid) sm cs (nmInsert w gid acc) else assignGroups gid sm cs acc
      _ => assignGroups (S gid) sm cs (foldl (\m, w => nmInsert w gid m) acc c)

-- 2. Shared Ctor-Field Switch and Container/Value Drops

public export emitSumCtorFieldSwitch : LlvmVal -> SumLayoutInfo -> String -> BlockId -> (CtorLayout -> EmitM ()) -> EmitM ()
emitSumCtorFieldSwitch cell si armPfx defBB onCtor = case filter (not . ctorIsAtom) si.ctors of
  [] => emitBr defBB
  [cl] => onCtor cl
  pCtors => do
    raw <- loadAt lI32 cell 4 4; tag <- emitBinOp "and" raw (ci32 0xFFFF)
    arms <- foldM (\acc, cl => do bb <- mkBB (armPfx ++ show cl.ctorId); pure (acc :< (cl, bb))) [<] pCtors
    let armList = arms <>> []
    emitSwitch tag defBB (map (\(cl, bb) => (ci32 cl.ctorId, bb)) armList)
    forEachM armList (\(cl, bb) => do setInsertPoint bb; onCtor cl)

uniformNonAtomBytes : List CtorLayout -> Nat -> Maybe Nat
uniformNonAtomBytes [] acc = if acc > 0 then Just acc else Nothing
uniformNonAtomBytes (cl :: rest) acc = if ctorIsAtom cl then uniformNonAtomBytes rest acc else
  let sz = ctorTotalBytes cl in if acc == 0 || acc == sz then uniformNonAtomBytes rest sz else Nothing

freeTokCall : LlvmVal -> EmitM ()
freeTokCall v = do ft <- rtFreeToken; _ <- emitCall CCC lVoid ft [v]; pure ()

mutual
  public export emitDropIfNonNull : LlvmVal -> Ty -> EmitM ()
  emitDropIfNonNull elem elTy = if not (isManagedTy elTy) then pure () else case elTy of
    TSum sid => do st <- getState; case findSum sid st.layouts of Just si => if si.maxCellBytes == 0 then pure () else dropNZ elem elTy; Nothing => dropNZ elem elTy
    TProd els => do st <- getState; dropProd st.layouts elem 0 els Nothing
    _ => dropNZ elem elTy
    where
      dropNZ : LlvmVal -> Ty -> EmitM ()
      dropNZ v t = case v.ty of
        LPtr    => do nn <- emitICmp "ne" v nullPtr; emitIfTrue nn "drop.nn" (emitDropOfTy v t DropFull)
        LInt bw => do nz <- emitICmp "ne" v (mkConstInt bw 0); emitIfTrue nz "drop.nz" (emitDropOfTy v t DropFull)
        _       => emitDropOfTy v t DropFull

  dropProd : LayoutTable -> LlvmVal -> Nat -> List Ty -> Maybe DropKind -> EmitM ()
  dropProd _ _ _ [] _ = pure ()
  dropProd lays agg i (t :: ts) mDk = do
    if isManagedTy t
      then do fv <- emitExtractValue agg i (llvmTy lays t); case mDk of Nothing => emitDropIfNonNull fv t; Just dk => emitDropOfTy fv t dk
      else pure ()
    dropProd lays agg (S i) ts mDk

  dropObjArray : LayoutTable -> LlvmVal -> Ty -> EmitM ()
  dropObjArray lays val elTy = do
    if isManagedTy elTy
      then do
        let eb = max (tyLayoutSize lays elTy) 1; al = max (alignBytes (tyLayoutAlign lays elTy)) 1
        len <- loadAt lI64 val 8 8; preBB <- getInsertBlock
        condBB <- mkBB "drop.oarr.cond"; bodyBB <- mkBB "drop.oarr.body"; doneBB <- mkBB "drop.oarr.done"
        emitBr condBB; setInsertPoint condBB; (ivPhi, iv) <- createPhi lI64 "drop.oarr.i"; addPhiIncoming ivPhi (ci64 0) preBB
        lt <- emitICmp "slt" iv len; emitCondBr lt bodyBB doneBB; setInsertPoint bodyBB
        ep <- emitElemPtr val iv eb 16; el <- loadAt (llvmTy lays elTy) ep 0 al; emitDropIfNonNull el elTy
        nxt <- emitBinOpFlags "add" "nuw nsw" iv (ci64 1); bEnd <- getInsertBlock; addPhiIncoming ivPhi nxt bEnd; emitBr condBB
        setInsertPoint doneBB
      else pure ()
    freeTokCall val

  public export emitDropOfTy : LlvmVal -> Ty -> DropKind -> EmitM ()
  emitDropOfTy val ty dk = if not (isManagedTy ty) && ty /= TReuseTok then pure () else case dk of
    DropToken      => freeTokCall val
    DropMaybeToken => do fn <- declFreeRt "idris_rt_free_maybe_token" [lPtr] False; _ <- emitCall CCC lVoid fn [val]; pure ()
    _ => case ty of
      TProd els => do st <- getState; dropProd st.layouts val 0 els (Just dk)
      TBuilder => do
        cell <- emitExtractValue val 0 lPtr; lfn <- declRt "idris_rt_last_maybe_cell" lI1 [lPtr] EffDefault False False False
        isL <- emitCall CCC lI1 lfn [cell]; emitIfTrue isL "drop.bld" (freeTokCall cell)
      _ => case dk of
        DropUnshare => case ty of
          TSum sid => do st <- getState; case findSum sid st.layouts of Just si => if si.maxCellBytes > 0 then emitOnSumHeap val (Just si) "unsh" (emitUnshareFast val) else pure (); Nothing => emitUnshareFast val
          _ => emitUnshareFast val
        _ => case ty of
          TBig => do isL <- emitLastBigFast val; emitIfTrue isL "drop.big" (do p <- emitCastInst "inttoptr" val lPtr; freeTokCall p)
          TSum sid => do
            st <- getState
            case findSum sid st.layouts of
              Nothing => pure ()
              Just si => if si.maxCellBytes == 0 then pure () else emitOnSumHeap val (Just si) "niche" $ do
                isL <- emitLastCellFast val
                emitIfTrue isL "drop.sum" $
                  if sumNeedsReleaseHelper si
                    then do modifyState (\s => { neededSumHelpers := nsInsert sid s.neededSumHelpers } s); _ <- emitCall CCC lVoid (sumReleaseName sid) [val]; pure ()
                    else case uniformNonAtomBytes si.ctors 0 of Just sz => emitFreeSized val sz; Nothing => freeTokCall val
          _ => do
            st <- getState; isL <- emitLastMaybeCellFast val
            emitIfTrue isL "drop.cell" $ case ty of
              TMemo _      => emitCallMemoDrop val
              TIORef el    => if isManagedTy el then do v <- loadAt (llvmTy st.layouts el) val 8 (max (alignBytes (tyLayoutAlign st.layouts el)) 1); emitDropIfNonNull v el; emitFreeSized val (8 + tyLayoutSize st.layouts el) else freeTokCall val
              TIOArray el  => dropObjArray st.layouts val el
              TArray _ el  => dropObjArray st.layouts val el
              TLArray _ el => dropObjArray st.layouts val el
              _            => freeTokCall val

-- 3. Sum Child-Release, Iterative 0/1/Multi-Self Release, and SCC Step Helpers

public export ensureSumReleaseChildrenHelper : SumLayoutInfo -> EmitM String
ensureSumReleaseChildrenHelper si = do
  st <- getState
  case nmLookup si.sumId st.sumReleaseChildHelpers of
    Just nm => pure nm
    Nothing => let nm = sumReleaseChildName si.sumId in do
      putState ({ sumReleaseChildHelpers := nmInsert si.sumId nm st.sumReleaseChildHelpers } st)
      emitHelperFn nm lVoid "" [(lPtr, cellArgAttrs 8)] CCC True True (\args => case args of
        [cur] => do exitBB <- mkBB "exit"; emitSumCtorFieldSwitch cur si "relc.c" exitBB (\cl => do forEachManagedField cur cl (\s, fv => emitDropOfTy fv s.ty DropFull); emitBr exitBB); setInsertPoint exitBB; emitRetVoid
        _ => emitRetVoid)

public export ensureSccPopFn : EmitM String
ensureSccPopFn = do
  st <- getState
  case st.sccPopFn of
    Just nm => pure nm
    Nothing => let nm = "__idris_release_scc_pop" in do
      putState ({ sccPopFn := Just nm } st)
      emitHelperFn nm lVoid "" [(lPtr, ""), (lI64, "")] CCTail False True (\args => case args of
        [_, cnt] => do
          topFn <- declRt "idris_rt_frame_top" lPtr [] EffDefault False False False; popFn <- declRt "idris_rt_frame_pop" lVoid [lI64] EffDefault False False False
          top <- emitCall CCC lPtr topFn []; itemPtr <- gep8Signed top (-16)
          curCell <- loadAt lPtr itemPtr 0 0; curStep <- loadAt lPtr itemPtr 8 0
          _ <- emitCall CCC lVoid popFn [ci64 16]; rem <- emitBinOpFlags "sub" "nsw" cnt (ci64 1)
          emitMustTailIndirectVoid curStep [curCell, rem]
        _ => emitRetVoid)

public export ensureSumSccStepHelper : Nat -> EmitM String
ensureSumSccStepHelper sid = do
  ensureSumSccsComputed; st <- getState
  case nmLookup sid st.sumSccStepHelpers of
    Just nm => pure nm
    Nothing => let nm = sumSccStepName sid in do
      popName <- ensureSccPopFn
      modifyState (\s => { sumSccStepHelpers := nmInsert sid nm s.sumSccStepHelpers } s)
      emitHelperFn nm lVoid "" [(lPtr, cellArgAttrs 8), (lI64, "")] CCTail False True (\args => case args of [c, p] => emitStepBody sid popName c p; _ => emitRetVoid)
  where
    emitStepBody : Nat -> String -> LlvmVal -> LlvmVal -> EmitM ()
    emitStepBody sid popName curCell initPushed = do
      st <- getState; entryBB <- getInsertBlock
      defBB <- mkBB "def"; popOrRetBB <- mkBB "pop.ret"; retBB <- mkBB "ret"; popBB <- mkBB "pop"
      setInsertPoint popOrRetBB; (popPushedPhi, popPushed) <- createPhi lI64 "pushed"
      isZ <- emitICmp "eq" popPushed (ci64 0); emitCondBr isZ retBB popBB
      setInsertPoint retBB; emitRetVoid; setInsertPoint popBB; emitMustTailVoid popName [nullPtr, popPushed]
      setInsertPoint defBB; freeTokCall curCell; addPhiIncoming popPushedPhi initPushed defBB; emitBr popOrRetBB
      setInsertPoint entryBB
      case (findSum sid st.layouts, nmLookup sid st.sumSccGroup) of
        (Just si, Just myGrp) => do
          let isSccF : Ty -> Bool
              isSccF t = case extractSumRef t of Just (tid, _) => nmLookup tid st.sumSccGroup == Just myGrp; Nothing => False
              needsM = any (\cl => not (ctorIsAtom cl) && let sf = filter (\s => isSccF s.ty) (ctorFields cl) in length sf > 1 || any (\s => case s.ty of TMemo _ => True; _ => False) sf) si.ctors
          mSlots <- if needsM then do nc <- emitEntryAlloca "nc" lPtr 0; ns <- emitEntryAlloca "ns" lPtr 0; np <- emitEntryAlloca "np" lI64 0; pure (Just (nc, ns, np)) else pure Nothing
          fPush <- declRt "idris_rt_frame_push" lPtr [lI64] EffDefault False False False
          let tailOrPop : LlvmVal -> LlvmVal -> LlvmVal -> LlvmVal -> EmitM ()
              tailOrPop cond fp cell pushed = do goBB <- mkBB "scc.go"; curBB <- getInsertBlock; addPhiIncoming popPushedPhi pushed curBB; emitCondBr cond goBB popOrRetBB; setInsertPoint goBB; emitMustTailIndirectVoid fp [cell, pushed]
          emitSumCtorFieldSwitch curCell si "c" defBB (\cl => do
            sccRev <- foldM (\acc, slot => if isManagedTy slot.ty then do
                fv <- loadDecorated (llvmTy st.layouts slot.ty) slot.ty curCell slot.byteOffset (max (alignBytes slot.align) 1) False True
                if isSccF slot.ty then pure ((slot, fv) :: acc) else do emitDropOfTy fv slot.ty DropFull; pure acc
              else pure acc) [] (ctorFields cl)
            case reverse sccRev of
              [] => do emitFreeSized curCell (ctorTotalBytes cl); bb <- getInsertBlock; addPhiIncoming popPushedPhi initPushed bb; emitBr popOrRetBB
              [(s0, fv0)] => case s0.ty of
                TSum cSid => do
                  modifyState (\s => { neededSccStepHelpers := nsInsert cSid s.neededSccStepHelpers } s)
                  dying <- emitIsDyingSum fv0 (findSum cSid st.layouts); emitFreeSized curCell (ctorTotalBytes cl)
                  tailOrPop dying (mkConst lPtr (llvmGlobalRef (sumSccStepName cSid))) fv0 initPushed
                _ => emitMultiScc st mSlots fPush curCell initPushed cl [(s0, fv0)] tailOrPop
              fs => emitMultiScc st mSlots fPush curCell initPushed cl fs tailOrPop)
        _ => emitBr defBB
      where
        emitMultiScc : LlvmEmitState -> Maybe (LlvmVal, LlvmVal, LlvmVal) -> String -> LlvmVal -> LlvmVal -> CtorLayout -> List (FieldSlot, LlvmVal) -> (LlvmVal -> LlvmVal -> LlvmVal -> LlvmVal -> EmitM ()) -> EmitM ()
        emitMultiScc _ Nothing _ curCell _ cl _ _ = do emitFreeSized curCell (ctorTotalBytes cl); emitRetVoid
        emitMultiScc st (Just (ncS, nsS, npS)) fPush curCell initPushed cl fields tailOrPop = do
          storeAt nullPtr ncS 0 0; storeAt nullPtr nsS 0 0; storeAt initPushed npS 0 0
          let enqueue : LlvmVal -> Nat -> Bool -> EmitM ()
              enqueue v cSid mayPrev = do
                modifyState (\s => { neededSccStepHelpers := nsInsert cSid s.neededSccStepHelpers } s)
                let chFn = mkConst lPtr (llvmGlobalRef (sumSccStepName cSid))
                emitOnSumHeap v (findSum cSid st.layouts) "scc.h" $ do
                  isL <- emitLastCellFast v
                  emitIfTrue isL "scc.p" $ do
                    if mayPrev
                      then do
                        prev <- loadAt lPtr ncS 0 0; hasP <- emitICmp "ne" prev nullPtr
                        emitIfTrue hasP "scc.sp" $ do
                          sl <- emitCall CCC lPtr fPush [ci64 16]; ps <- loadAt lPtr nsS 0 0
                          storeAt prev sl 0 0; storeAt ps sl 8 0
                          oldNp <- loadAt lI64 npS 0 0; newNp <- emitBinOp "add" oldNp (ci64 1); storeAt newNp npS 0 0
                      else pure ()
                    storeAt v ncS 0 0; storeAt chFn nsS 0 0
          let goFields : Nat -> List (FieldSlot, LlvmVal) -> EmitM ()
              goFields _ [] = pure ()
              goFields idx ((slot, fv) :: rest) = do
                case slot.ty of
                  TSum cSid => enqueue fv cSid (idx > 0)
                  TMemo (TSum elSid) => do
                    isL <- emitLastMaybeCellFast fv
                    emitIfTrue isL "scc.memo" $ do
                      stPtr <- gep8 fv 4; stVal <- loadAt lI32 stPtr 0 0; isC <- emitICmp "eq" stVal (ci32 2)
                      emitIfElse isC "scc.m"
                        (do storeAt (ci32 3) stPtr 0 0; rv <- loadAt (llvmTy st.layouts (TSum elSid)) fv (memoPayloadOffset st.opts) 0
                            if st.opts.checkedRuntime then do ut <- ensureMemoUntrackFn; _ <- emitCall CCC lVoid ut [fv]; pure () else pure ()
                            freeTokCall fv; enqueue rv elSid (idx > 0))
                        (emitCallMemoDrop fv)
                  _ => pure ()
                goFields (S idx) rest
          goFields 0 fields; emitFreeSized curCell (ctorTotalBytes cl)
          nc <- loadAt lPtr ncS 0 0; ns <- loadAt lPtr nsS 0 0; np <- loadAt lI64 npS 0 0
          hasNc <- emitICmp "ne" nc nullPtr; tailOrPop hasNc ns nc np

public export ensureSumReleaseHelper : SumLayoutInfo -> EmitM String
ensureSumReleaseHelper si = do
  ensureSumSccsComputed; st <- getState
  case nmLookup si.sumId st.sumReleaseHelpers of
    Just nm => pure nm
    Nothing => let nm = sumReleaseName si.sumId in do
      putState ({ sumReleaseHelpers := nmInsert si.sumId nm st.sumReleaseHelpers } st)
      case nmLookup si.sumId st.sumSccGroup of
        Just _ => do
          modifyState (\s => { neededSccStepHelpers := nsInsert si.sumId s.neededSccStepHelpers } s)
          emitHelperFn nm lVoid "" [(lPtr, cellArgAttrs 8)] CCC True True (\args => case args of
            [a0] => do _ <- emitCall CCTail lVoid (sumSccStepName si.sumId) [a0, ci64 0]; emitRetVoid
            _ => emitRetVoid)
        Nothing => emitNonScc nm si
  where
    maxSelfOf : SumLayoutInfo -> Nat
    maxSelfOf info = foldl (\m, cl => max m (if ctorIsAtom cl then 0 else length (filter (\s => s.ty == TSum info.sumId) (ctorFields cl)))) 0 info.ctors
    foldSelf : SumLayoutInfo -> List LlvmVal -> LlvmVal -> LlvmVal -> Nat -> EmitM (LlvmVal, LlvmVal)
    foldSelf _ [] nc wl _ = pure (nc, wl)
    foldSelf sinfo (fv :: rest) nc wl i = do
      dying <- emitIsDyingSum fv (Just sinfo)
      if i == 0 then do nc1 <- emitSelect dying fv nullPtr; foldSelf sinfo rest nc1 wl 1
        else do
          preBB <- getInsertBlock; dBB <- mkBB "sd"; mBB <- mkBB "sm"; emitCondBr dying dBB mBB; setInsertPoint dBB
          hasP <- emitICmp "ne" nc nullPtr
          newWl <- emitIfValue hasP wl "sp" (do dp <- declRt "idris_rt_dying_push" lPtr [lPtr, lPtr] EffDefault False False False; emitCall CCC lPtr dp [nc, wl])
          dEnd <- getInsertBlock; emitBr mBB; setInsertPoint mBB
          (ncP, nc1) <- createPhi lPtr "nc"; addPhiIncoming ncP nc preBB; addPhiIncoming ncP fv dEnd
          (wP, wl1) <- createPhi lPtr "nw"; addPhiIncoming wP wl preBB; addPhiIncoming wP newWl dEnd
          foldSelf sinfo rest nc1 wl1 (S i)
    emitNonScc : String -> SumLayoutInfo -> EmitM String
    emitNonScc nm info = let maxSelf = maxSelfOf info in
      emitHelperFn nm lVoid "" [(lPtr, cellArgAttrs 8)] CCC True True (\args => case args of
        [arg0] => do
          entryBB <- getInsertBlock; defBB <- mkBB "def"
          if maxSelf == 0
            then do
              emitSumCtorFieldSwitch arg0 info "rel.c" defBB (\cl => do forEachManagedField arg0 cl (\s, fv => emitDropOfTy fv s.ty DropFull); emitFreeSized arg0 (ctorTotalBytes cl); emitRetVoid)
              setInsertPoint defBB; freeTokCall arg0; emitRetVoid
            else do
              let needWl = maxSelf > 1
              loopBB <- mkBB "loop"; mPopBB <- if needWl then map Just (mkBB "pop") else pure Nothing; exitBB <- mkBB "exit"
              emitBr loopBB; setInsertPoint loopBB
              (curPhi, curV) <- createPhi lPtr "cur"; addPhiIncoming curPhi arg0 entryBB
              mWl <- if needWl then do (p, v) <- createPhi lPtr "wl"; addPhiIncoming p nullPtr entryBB; pure (Just (p, v)) else pure Nothing
              mPopWl : Maybe PhiId <- case mPopBB of
                Nothing => pure Nothing
                Just popBB => do
                  setInsertPoint popBB; (pPhi, pVal) <- createPhi lPtr "pop.wl"; takeBB <- mkBB "take"
                  hasW <- emitICmp "ne" pVal nullPtr; emitCondBr hasW takeBB exitBB; setInsertPoint takeBB; addPhiIncoming curPhi pVal takeBB
                  dnFn <- declRt "idris_rt_dying_next" lPtr [lPtr] EffDefault False False False; nxtWl <- emitCall CCC lPtr dnFn [pVal]
                  case mWl of Just (wp, _) => addPhiIncoming wp nxtWl takeBB; Nothing => pure ()
                  emitBr loopBB; pure (Just pPhi)
              let branchDone : Maybe LlvmVal -> EmitM ()
                  branchDone mwl = case (mPopBB, mPopWl, mwl) of
                    (Just pB, Just pP, Just wV) => do bb <- getInsertBlock; addPhiIncoming pP wV bb; emitBr pB
                    _ => emitBr exitBB
              setInsertPoint defBB; freeTokCall curV; branchDone (map Builtin.snd mWl); setInsertPoint loopBB
              emitSumCtorFieldSwitch curV info "rel.c" defBB (\cl => do
                selfRev <- foldM (\acc, slot => if isManagedTy slot.ty then do
                    st1 <- getState; fv <- loadDecorated (llvmTy st1.layouts slot.ty) slot.ty curV slot.byteOffset (max (alignBytes slot.align) 1) False True
                    if slot.ty == TSum info.sumId then pure (fv :: acc) else do emitDropOfTy fv slot.ty DropFull; pure acc
                  else pure acc) [] (ctorFields cl)
                (nextCur, wlOut) <- foldSelf info (reverse selfRev) nullPtr (fromMaybe nullPtr (map Builtin.snd mWl)) 0
                emitFreeSized curV (ctorTotalBytes cl)
                case selfRev of
                  [] => branchDone (map (const wlOut) mWl)
                  _ => do
                    endBB <- getInsertBlock; addPhiIncoming curPhi nextCur endBB
                    case mWl of Just (wp, _) => addPhiIncoming wp wlOut endBB; Nothing => pure ()
                    case mPopWl of Just pp => addPhiIncoming pp wlOut endBB; Nothing => pure ()
                    hasNc <- emitICmp "ne" nextCur nullPtr; emitCondBr hasNc loopBB (fromMaybe exitBB mPopBB))
              setInsertPoint exitBB; emitRetVoid
        _ => emitRetVoid)

public export emitAllSumReleaseHelpers : EmitM ()
emitAllSumReleaseHelpers = do
  st <- getState
  if st.opts.emitNvptxIr then pure () else do
    ensureSumSccsComputed
    forEachM st.layouts.sums (\si => if sumNeedsReleaseHelper si then do _ <- ensureSumReleaseHelper si; pure () else pure ())
    st1 <- getState
    forEachM st1.layouts.sums (\si => case nmLookup si.sumId st1.sumSccGroup of
      Just _ => do _ <- ensureSumSccStepHelper si.sumId; pure ()
      Nothing => pure ())

public export emitReset : LlvmVal -> Ty -> EmitM LlvmVal
emitReset = emitResetWith ensureSumReleaseChildrenHelper
