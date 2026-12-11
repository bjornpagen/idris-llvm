-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Generalized Tail Recursion Modulo Cons (TRMC) in flat O(N + E) `Linear.ST`:
||| - Multi-branch recursive types (binary trees, red-black trees, ASTs) where
|||   earlier non-tail recursive calls remain strictly intact before constructor
|||   allocation and only the last self-call in evaluation order becomes the
|||   destination-passing `OpHole` hole.
||| - Multi-constructor chains (`topId /= botId`), sibling non-recursive ctors,
|||   and both fresh `OpCon` and FBIP `OpReuse` cells.
||| - Two representation-driven lowering shapes (`TrmcPlan`):
|||   * `TrmcSingleLoop`: 0 non-tail self-calls remain -> single-fn `OpLoop` +
|||     `HoleRoot`/`HoleField`/`HoleFill`/`HoleTake` + `OpJump`.
|||   * `TrmcSplitWorker`: >=1 earlier non-tail self-calls remain -> zero-alloca
|||     peeled entry + `(root, curHole)` tail-recursive `__trmc` worker so
|||     `FrameCycles` frame-stacks ONLY the earlier non-tail calls while the
|||     final TRMC spine runs in O(1) frame & stack space with zero stack allocas.
module UOp.Pass.TailTrmc

import Data.Bits
import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Typed
import UOp.Types
import UOp.Wire
import UOp.Pass.Borrow
import UOp.Pass.Layout
import UOp.Pass.STTables
import UOp.Pass.TailLoop

%hide Prelude.(>>)
%default total

-- Parsed TRMC boundary types (no boolean blindness, no downstream arg re-parsing)

public export
data TrmcBotKind
  = BotCon   Nat Nat
  | BotReuse Nat Nat Bits64

public export
Eq TrmcBotKind where
  BotCon s1 c1      == BotCon s2 c2      = s1 == s2 && c1 == c2
  BotReuse s1 c1 m1 == BotReuse s2 c2 m2 = s1 == s2 && c1 == c2 && m1 == m2
  _                 == _                 = False

public export
record TrmcArm where
  constructor MkTrmcArm
  rgnId        : RegionId
  callId       : UOpId
  callArgs     : List UOpId
  topId        : UOpId
  botId        : UOpId
  holeFieldIdx : Nat
  botKind      : TrmcBotKind

public export
data TrmcPlan
  = TrmcSingleLoop  FnGraph
  | TrmcSplitWorker FnGraph FnGraph

-- Sum/layout table construction & constructor parsing

listAtT : Nat -> List a -> Maybe a
listAtT _     []        = Nothing
listAtT Z     (x :: _)  = Just x
listAtT (S k) (_ :: xs) = listAtT k xs

public export
buildSumTablesST : UIRModule -> LayoutTable ->
                   ST s (STNatMap s (List (List Ty)), STNatMap s SumLayoutInfo)
buildSumTablesST mod layouts = do
  let sCap = max 4 (foldl (\m, (sid, _) => max m (S sid)) 0 mod.sums)
  let lCap = max 4 (foldl (\m, si => max m (S si.sumId)) 0 layouts.sums)
  cTbl <- newSTNatMap sCap
  lTbl <- newSTNatMap lCap
  forEachST mod.sums     (\(sid, cs) => insertNatMap cTbl sid cs)
  forEachST layouts.sums (\si        => insertNatMap lTbl si.sumId si)
  pure (cTbl, lTbl)

parseTrmcCtorNodeST : STNatMap s (List (List Ty)) -> STNatMap s SumLayoutInfo ->
                      UOpNode -> ST s (Maybe (TrmcBotKind, List UOpId, List Ty))
parseTrmcCtorNodeST sumCtorsTbl sumLayoutTbl nd =
  case (nd.op, nd.arg, nd.src) of
    (OpCon, ArgCon sid cid hmask, fs) =>
      ifST (hmask == 0 && not (isStaticCellFlag nd.flags)) (validate sid cid (BotCon sid cid) fs) (pure Nothing)
    (OpReuse, ArgReuse sid cid mask, _ :: fs) =>
      validate sid cid (BotReuse sid cid mask) fs
    _ => pure Nothing
  where
    validate : Nat -> Nat -> TrmcBotKind -> List UOpId -> ST s (Maybe (TrmcBotKind, List UOpId, List Ty))
    validate sid cid bk fs = do
      mCs <- lookupNatMap sumCtorsTbl sid
      case mCs >>= listAtT cid of
        Nothing => pure Nothing
        Just fieldTys => do
          mSl <- lookupNatMap sumLayoutTbl sid
          let okLayout = case mSl of
                Nothing => True
                Just sl => sumKind sl /= ZeroWord && maybe True (not . ctorIsAtom) (findCtor cid sl)
          pure (if okLayout then Just (bk, fs, fieldTys) else Nothing)

-- 1. Generalized per-region TRMC arm discovery (multi-branch + multi-ctor chains)

record SearchEnv (0 s : Type) where
  constructor MkSearchEnv
  seCtors  : STNatMap s (List (List Ty))
  seLayout : STNatMap s SumLayoutInfo
  seArena  : STFnArena s
  seNCap   : Nat
  seFg     : FnGraph
  seUses   : STIdTable s Nat
  sePos    : STNatMap s Nat
  seRn     : RegionNode
  seTopId  : UOpId
  seBest   : STRef s (Maybe (Nat, TrmcArm))
  seWork   : STVec s (UOpId, Nat, List UOpId)

checkSelfFieldST : SearchEnv s -> UOpId -> TrmcBotKind -> List UOpId ->
                   Nat -> UOpId -> Ty -> ST s ()
checkSelfFieldST env curId botKind chain fi fid fty =
  whenST (fi < 64 && fty == env.seFg.retTy) $ do
    Just fNd <- lookupNodeST env.seArena fid | Nothing => pure ()
    case (fNd.op, fNd.arg) of
      (OpCall, ArgCall _ nm) => do
        fUses <- readIdTableOr env.seUses fid 0
        whenST (nm == env.seFg.fnName && length fNd.src == length env.seFg.params
                && fNd.home == env.seRn.rgnId && fUses == 1) $ do
          Just cIdx <- lookupNatMap env.sePos fid | Nothing => pure ()
          curBest <- readSTRef env.seBest
          let better = maybe True (\(bIdx, _) => cIdx > bIdx) curBest
          whenST better $ do
            clean <- hasCleanTrailingGapST env.seArena.nodeMap env.seNCap env.seFg.params
                       env.seRn cIdx fid (\u => elem u chain)
            whenST clean $
              writeSTRef env.seBest (Just (cIdx, MkTrmcArm env.seRn.rgnId fid fNd.src env.seTopId curId fi botKind))
      _ => pure ()

enqueueChildCtorST : SearchEnv s -> Nat -> Nat -> List UOpId -> UOpId -> ST s ()
enqueueChildCtorST env curIdx remDepth chain fid =
  unlessST (elem fid chain) $ do
    Just fNd <- lookupNodeST env.seArena fid | Nothing => pure ()
    fUses <- readIdTableOr env.seUses fid 0
    whenST (fNd.home == env.seRn.rgnId && fUses == 1) $ do
      mChildP <- parseTrmcCtorNodeST env.seCtors env.seLayout fNd
      whenST (isJust mChildP) $ do
        Just nIdx <- lookupNatMap env.sePos fid | Nothing => pure ()
        whenST (nIdx < curIdx) $ do
          _ <- pushSTVec env.seWork (fid, minus remDepth 1, fid :: chain)
          pure ()

visitChainCtorST : SearchEnv s -> UOpId -> Nat -> List UOpId -> ST s ()
visitChainCtorST env curId remDepth chain = do
  Just curNd <- lookupNodeST env.seArena curId | Nothing => pure ()
  Just (botKind, fieldIds, ctorFieldTys) <- parseTrmcCtorNodeST env.seCtors env.seLayout curNd
    | Nothing => pure ()
  fiRef <- newSTRef (the Nat 0)
  forEachST (zip fieldIds ctorFieldTys) (\(fid, fty) => do
    fi <- readSTRef fiRef
    writeSTRef fiRef (S fi)
    checkSelfFieldST env curId botKind chain fi fid fty)
  whenST (remDepth > 0) $ do
    Just curIdx <- lookupNatMap env.sePos curId | Nothing => pure ()
    forEachST fieldIds (enqueueChildCtorST env curIdx remDepth chain)

findTrmcArmInRegionST : STNatMap s (List (List Ty)) -> STNatMap s SumLayoutInfo ->
                        STFnArena s -> Nat -> FnGraph -> STIdTable s Nat ->
                        STBitSet s -> STNatMap s Nat -> RegionNode -> ST s (Maybe TrmcArm)
findTrmcArmInRegionST sumCtorsTbl sumLayoutTbl arena nCap fg uses fnRetBS stmtPos rn = do
  isFr <- testBitST fnRetBS rn.rgnId
  ifST (not isFr || length rn.stmts < 2) (pure Nothing) $ do
    Just termNd <- lookupNodeST arena rn.term | Nothing => pure Nothing
    case (termNd.op, termNd.src) of
      (OpReturn, [topId]) => do
        Just topNd <- lookupNodeST arena topId | Nothing => pure Nothing
        topUses <- readIdTableOr uses topId 0
        mTopP   <- parseTrmcCtorNodeST sumCtorsTbl sumLayoutTbl topNd
        ifST (isNothing mTopP || topNd.home /= rn.rgnId || topNd.ty /= fg.retTy || topUses /= 1)
          (pure Nothing) $ do
            idxRef <- newSTRef (the Nat 0)
            forEachST rn.stmts (\sId => do
              i <- readSTRef idxRef
              writeSTRef idxRef (S i)
              insertNatMap stmtPos sId i)
            hasTop  <- containsNatMap stmtPos topId
            bestRef <- newSTRef (the (Maybe (Nat, TrmcArm)) Nothing)
            whenST hasTop $ do
              work <- newSTVec 8
              let env = MkSearchEnv sumCtorsTbl sumLayoutTbl arena nCap fg uses stmtPos rn topId bestRef work
              _ <- pushSTVec work (topId, the Nat 8, [topId])
              whileFuelST 64 $ do
                mItem <- popSTVec work
                case mItem of
                  Nothing => pure False
                  Just (curId, remDepth, chain) => do
                    visitChainCtorST env curId remDepth chain
                    pure True
            forEachST rn.stmts (deleteNatMap stmtPos)
            mBest <- readSTRef bestRef
            pure (map Builtin.snd mBest)
      _ => pure Nothing

-- 2. Whole-function TRMC analysis & shared hole patching

record TrmcAnalysis (0 s : Type) where
  constructor MkTrmcAnalysis
  retSid           : Nat
  arena            : STFnArena s
  nCap             : Nat
  fnRetBS          : STBitSet s
  armsVec          : STVec s TrmcArm
  armCnt           : Nat
  armRgnBS         : STBitSet s
  hasOtherSelfCall : Bool

analyzeTrmcInFnST : STNatMap s (List (List Ty)) -> STNatMap s SumLayoutInfo ->
                    FnGraph -> ST s (Maybe (TrmcAnalysis s))
analyzeTrmcInFnST sumCtorsTbl sumLayoutTbl fg0 =
  case fg0.retTy of
    TSum retSid =>
      ifST (isNil fg0.nodes || isNil fg0.regions || hasLoopBlockingOps fg0) (pure Nothing) $ do
        arena   <- loadFnArenaST fg0
        nCap0   <- readSTRef arena.nextNode
        rCap0   <- readSTRef arena.nextRgn
        let nCap = max 1 nCap0
        let rCap = max 1 rCap0
        uses      <- countNodeUsesTableST nCap fg0.nodes
        fnRetBS   <- computeFnRetRgnsST arena.rgnMap fg0.regions rCap
        stmtPos   <- newSTNatMap (max 4 nCap)
        armsVec   <- newSTVec 4
        armRgnBS  <- newSTBitSet rCap
        armCallBS <- newSTBitSet nCap
        forEachST fg0.regions (\rn => do
          mArm <- findTrmcArmInRegionST sumCtorsTbl sumLayoutTbl arena nCap fg0 uses fnRetBS stmtPos rn
          whenJustST mArm (\arm => do
            _ <- pushSTVec armsVec arm
            setBitST armRgnBS  arm.rgnId
            setBitST armCallBS arm.callId))
        armCnt <- lenSTVec armsVec
        ifST (armCnt == 0) (pure Nothing) $ do
          otherRef <- newSTRef False
          forEachST fg0.nodes (\nd => do
            seen <- readSTRef otherRef
            unlessST seen $
              case (nd.op, nd.arg) of
                (OpCall, ArgCall _ nm) =>
                  whenST (nm == fg0.fnName) $ do
                    isFr <- testBitST fnRetBS nd.home
                    isAr <- testBitST armCallBS nd.nodeId
                    whenST (isFr && not isAr) (writeSTRef otherRef True)
                _ => pure ())
          hasOther <- readSTRef otherRef
          pure (Just (MkTrmcAnalysis retSid arena nCap fnRetBS armsVec armCnt armRgnBS hasOther))
    _ => pure Nothing

patchBotCtorForHoleST : STFnArena s -> Nat -> Ty -> TrmcArm -> ST s ()
patchBotCtorForHoleST arena retSid retTy arm = do
  let bitMask : Bits64 = shiftL 1 (restrict 63 (cast arm.holeFieldIdx))
  case arm.botKind of
    BotCon sid cid => do
      Just bNd <- lookupNodeST arena arm.botId | Nothing => pure ()
      putNodeST arena ({ src := removeAtIdx arm.holeFieldIdx bNd.src, arg := ArgCon sid cid bitMask } bNd)
    BotReuse sid cid mask => do
      phId <- appendFreshNodeST arena OpConst 0 retTy arm.rgnId [] (ArgConst (CAtom retSid 0))
      Just bNd <- lookupNodeST arena arm.botId | Nothing => pure ()
      putNodeST arena ({ src := replaceAtIdx (S arm.holeFieldIdx) phId bNd.src
                       , arg := ArgReuse sid cid (mask .&. complement bitMask) } bNd)

removeCallAndAppendST : STFnArena s -> RegionId -> UOpId -> List UOpId -> ST s (Maybe UOpId)
removeCallAndAppendST arena rid callId extraStmts = do
  Just rn <- lookupRegionST arena rid | Nothing => pure Nothing
  let stmts1 = maybe rn.stmts (\cPos => removeAtIdx cPos rn.stmts) (findStmtIdx rn callId)
  putRegionST arena ({ stmts := stmts1 ++ extraStmts } rn)
  pure (Just rn.term)

-- 3. Strategy A: Single-function `OpLoop` + `HoleRoot`/`HoleTake` (0 other non-tail calls)

lowerAnalyzedSingleLoopST : FnGraph -> TrmcAnalysis s -> ST s FnGraph
lowerAnalyzedSingleLoopST fg0 an = do
  let holeTy = THolePtr fg0.retTy
  lp <- wrapFnBodyInStateLoopST an.arena holeTy Owned OpHole (ArgHole HoleRoot) True
  removedBS <- newSTBitSet an.nCap
  forRangeST 0 an.armCnt (\i => do
    Just arm <- readSTVec an.armsVec i | Nothing => pure ()
    patchBotCtorForHoleST an.arena an.retSid fg0.retTy arm
    fillId     <- appendFreshNodeST an.arena OpHole 0 TUnit  arm.rgnId [lp.loopStateId, arm.topId] (ArgHole HoleFill)
    nextHoleId <- appendFreshNodeST an.arena OpHole 0 holeTy arm.rgnId [arm.botId] (ArgHole (HoleField arm.holeFieldIdx))
    mTermId    <- removeCallAndAppendST an.arena arm.rgnId arm.callId [fillId, nextHoleId]
    whenJustST mTermId (\tid => rewriteTermToJumpST an.arena tid nextHoleId arm.callArgs lp.loopR)
    setBitST removedBS arm.callId)
  rewriteStateLoopExitsST an.arena an.fnRetBS lp (testBitST an.armRgnBS) (\rid, val, _ => do
    fillId <- appendFreshNodeST an.arena OpHole 0 TUnit     rid [lp.loopStateId, val] (ArgHole HoleFill)
    takeId <- appendFreshNodeST an.arena OpHole 0 fg0.retTy rid [lp.initStateId]      (ArgHole HoleTake)
    Just rn <- lookupRegionST an.arena rid | Nothing => pure takeId
    putRegionST an.arena ({ stmts := rn.stmts ++ [fillId, takeId] } rn)
    pure takeId)
  compactFnArenaST an.arena removedBS

-- 4. Strategy B: Zero-alloca peeled entry + `(root, curHole)` `__trmc` tail worker

freshWorkerName : StrMap () -> String -> String
freshWorkerName used base =
  let cand0 = base ++ "__trmc"
  in maybe cand0 (const (go 1024 1)) (smLookup cand0 used)
  where
    go : Nat -> Nat -> String
    go Z _ = base ++ "__trmc_x"
    go (S fuel) k =
      let cand = base ++ "__trmc_" ++ show k
      in maybe cand (const (go fuel (S k))) (smLookup cand used)

rewriteTermToTailCallST : STFnArena s -> UOpId -> List UOpId -> String -> ST s ()
rewriteTermToTailCallST arena termId args callee = do
  Just tn <- lookupNodeST arena termId | Nothing => pure ()
  putNodeST arena ({ op := OpTailCall, ty := TUnit, flags := nfMustTail
                   , src := args, arg := ArgCall 0 callee } tn)

rewriteWorkerExitST : STFnArena s -> String -> String -> Nat -> Ty ->
                      UOpId -> UOpId -> RegionId -> ST s ()
rewriteWorkerExitST wArena origName workerName paramLen retTy rootParamId holeParamId rid = do
  Just rn <- lookupRegionST wArena rid | Nothing => pure ()
  Just tc <- lookupNodeST wArena rn.term | Nothing => pure ()
  case (tc.op, tc.src, tc.arg) of
    (OpReturn, [v], _) => do
      fillId <- appendFreshNodeST wArena OpHole 0 TUnit rid [holeParamId, v] (ArgHole HoleFill)
      putRegionST wArena ({ stmts := rn.stmts ++ [fillId] } rn)
      putNodeST wArena ({ src := [rootParamId] } tc)
    (OpTailCall, tcSrc, ArgCall cid nm) =>
      ifST (nm == origName && length tcSrc == paramLen)
        (rewriteTermToTailCallST wArena rn.term (rootParamId :: holeParamId :: tcSrc) workerName)
        (do callId <- appendFreshNodeST wArena OpCall 0 retTy rid tcSrc (ArgCall cid nm)
            fillId <- appendFreshNodeST wArena OpHole 0 TUnit rid [holeParamId, callId] (ArgHole HoleFill)
            putRegionST wArena ({ stmts := rn.stmts ++ [callId, fillId] } rn)
            putNodeST wArena (MkUOpNode rn.term OpReturn 0 TUnit rid [rootParamId] ArgNone))
    _ => pure ()

lowerAnalyzedSplitWorkerST : StrMap () -> FnGraph -> TrmcAnalysis s -> ST s (FnGraph, FnGraph)
lowerAnalyzedSplitWorkerST usedNames fg0 an = do
  let origName   = fg0.fnName
  let workerName = freshWorkerName usedNames origName
  let holeTy     = THolePtr fg0.retTy
  let paramLen   = length fg0.params

  entryRemovedBS <- newSTBitSet an.nCap
  forRangeST 0 an.armCnt (\i => do
    Just arm <- readSTVec an.armsVec i | Nothing => pure ()
    patchBotCtorForHoleST an.arena an.retSid fg0.retTy arm
    h0Id    <- appendFreshNodeST an.arena OpHole 0 holeTy arm.rgnId [arm.botId] (ArgHole (HoleField arm.holeFieldIdx))
    mTermId <- removeCallAndAppendST an.arena arm.rgnId arm.callId [h0Id]
    whenJustST mTermId (\tid =>
      rewriteTermToTailCallST an.arena tid (arm.topId :: h0Id :: arm.callArgs) workerName)
    setBitST entryRemovedBS arm.callId)
  fgEntry <- compactFnArenaST an.arena entryRemovedBS

  wArena <- loadFnArenaST ({ fnName := workerName } fg0)
  rootParamId <- appendFreshNodeST wArena OpParam 0 fg0.retTy fg0.root [] (ArgParamSlot 0 Owned)
  holeParamId <- appendFreshNodeST wArena OpParam 0 holeTy    fg0.root [] (ArgParamSlot 1 Owned)
  mRootRn <- lookupRegionST wArena fg0.root
  whenJustST mRootRn (\rootRn => do
    slotRef <- newSTRef (the Nat 2)
    forEachST rootRn.params (\pid => do
      sl <- readSTRef slotRef
      writeSTRef slotRef (S sl)
      Just pn <- lookupNodeST wArena pid | Nothing => pure ()
      case pn.arg of
        ArgParamSlot _ m => putNodeST wArena ({ arg := ArgParamSlot sl m } pn)
        _                => pure ())
    putRegionST wArena ({ params := rootParamId :: holeParamId :: rootRn.params } rootRn))
  writeSTRef wArena.paramsRef ((fg0.retTy, Owned) :: (holeTy, Owned) :: fg0.params)

  wRemovedBS <- newSTBitSet an.nCap
  forRangeST 0 an.armCnt (\i => do
    Just arm <- readSTVec an.armsVec i | Nothing => pure ()
    patchBotCtorForHoleST wArena an.retSid fg0.retTy arm
    fillId     <- appendFreshNodeST wArena OpHole 0 TUnit  arm.rgnId [holeParamId, arm.topId] (ArgHole HoleFill)
    nextHoleId <- appendFreshNodeST wArena OpHole 0 holeTy arm.rgnId [arm.botId] (ArgHole (HoleField arm.holeFieldIdx))
    mTermId    <- removeCallAndAppendST wArena arm.rgnId arm.callId [fillId, nextHoleId]
    whenJustST mTermId (\tid =>
      rewriteTermToTailCallST wArena tid (rootParamId :: nextHoleId :: arm.callArgs) workerName)
    setBitST wRemovedBS arm.callId)

  rLen <- lenSTVec wArena.rgnOrder
  forRangeST 0 rLen (\i => do
    Just rid <- readSTVec wArena.rgnOrder i | Nothing => pure ()
    isArm <- testBitST an.armRgnBS rid
    isFr  <- testBitST an.fnRetBS rid
    whenST (isFr && not isArm) $
      rewriteWorkerExitST wArena origName workerName paramLen fg0.retTy rootParamId holeParamId rid)
  fgWorker <- compactFnArenaST wArena wRemovedBS
  pure (fgEntry, fgWorker)

-- 5. Public entry points

public export
lowerTrmcPlanInFnST : StrMap () -> STNatMap s (List (List Ty)) ->
                      STNatMap s SumLayoutInfo -> FnGraph -> ST s (Maybe TrmcPlan)
lowerTrmcPlanInFnST usedNames sumCtorsTbl sumLayoutTbl fg0 = do
  Just an <- analyzeTrmcInFnST sumCtorsTbl sumLayoutTbl fg0 | Nothing => pure Nothing
  ifST an.hasOtherSelfCall
    (do (fgE, fgW) <- lowerAnalyzedSplitWorkerST usedNames fg0 an
        pure (Just (TrmcSplitWorker fgE fgW)))
    (do fg1 <- lowerAnalyzedSingleLoopST fg0 an
        pure (Just (TrmcSingleLoop fg1)))

public export
lowerTrmcPlanInFn : UIRModule -> LayoutTable -> FnGraph -> Maybe TrmcPlan
lowerTrmcPlanInFn mod layouts fg0 =
  let usedNames = foldl (\m, f => smInsert f.fnName () m) smEmpty mod.fns
  in runST (\s => do
    (cTbl, lTbl) <- buildSumTablesST {s} mod layouts
    lowerTrmcPlanInFnST usedNames cTbl lTbl fg0)

public export
lowerTrmcInFnST : STNatMap s (List (List Ty)) -> STNatMap s SumLayoutInfo ->
                  FnGraph -> ST s (Maybe FnGraph)
lowerTrmcInFnST sumCtorsTbl sumLayoutTbl fg0 = do
  Just an <- analyzeTrmcInFnST sumCtorsTbl sumLayoutTbl fg0 | Nothing => pure Nothing
  fg1 <- lowerAnalyzedSingleLoopST fg0 an
  pure (Just fg1)

public export
lowerTrmcInFn : UIRModule -> LayoutTable -> FnGraph -> Maybe FnGraph
lowerTrmcInFn mod layouts fg0 = runST (\s => do
  (cTbl, lTbl) <- buildSumTablesST {s} mod layouts
  lowerTrmcInFnST cTbl lTbl fg0)
