-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Generalized Tail Recursion Modulo Cons (TRMC) in flat O(N + E) `Linear.ST`:
||| - Multi-branch recursive types (binary trees, red-black trees, ASTs) where
|||   earlier non-tail recursive calls remain strictly intact before constructor
|||   allocation and only the last self-call in evaluation order becomes the
|||   destination-passing `OpHole` hole.
||| - An uninitialized field is always in a fresh cell. Its enclosing cells
|||   may be fresh or recycled.
||| - Two representation-driven lowering shapes (`TrmcPlan`):
|||   * `TrmcSingleLoop`: 0 non-tail self-calls remain -> single-fn loop +
|||     `HoleRoot`/`HoleField`/`HoleFill`/`HoleTake` + `OpJump`.
|||   * `TrmcSplitWorker`: >=1 earlier non-tail self-calls remain -> zero-alloca
|||     peeled entry + `(root, curHole)` tail-recursive `__trmc` worker so
|||     `FrameCycles` frame-stacks ONLY the earlier non-tail calls while the
|||     final TRMC spine runs in O(1) frame & stack space with zero stack allocas.
module UOp.Pass.TailTrmc

import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Typed
import UOp.Types
import UOp.Pass.Destination
import UOp.Pass.InlineGraph
import UOp.Pass.Layout
import UOp.Pass.OptNotes
import UOp.Pass.STTables
import UOp.Pass.TailLoop

%hide Prelude.(>>)
%default total

record TrmcArm where
  constructor MkTrmcArm
  call      : UOpNode
  topId     : UOpId
  cell      : UOpNode
  field     : Nat
  postDrops : List (UOpId, UOpId)

public export
data TrmcPlan
  = TrmcSingleLoop  FnGraph
  | TrmcSplitWorker FnGraph FnGraph

destination : LayoutTable -> String -> Ty -> Nat -> UOpId -> List (UOpId, UOpId) -> UOpNode -> UOpNode -> Maybe TrmcArm
destination layouts name ty arity top pDrops call con = do
  InstCall callee <- Just call.instr | _ => Nothing
  _ <- guard (callee == name && call.ty == ty && length call.src == arity)
  case (con.instr, con.src) of
    (InstCon sid cid FreshCell, fields) => do
      _ <- guard (con.ty == TSum sid)
      i <- findStmtIdx call.nodeId fields
      mask <- destinationMask layouts sid cid i call.ty
      let cell = (mkStmtNode con.nodeId (TSum sid) con.home (removeAt i fields) (InstCon sid cid (formation mask))).node
      pure (MkTrmcArm call top cell i pDrops)
    (InstReuse sid cid plan, tok :: fields) => do
      _ <- guard (con.ty == TSum sid && needsToken plan && reuseHoleMask plan == 0)
      i <- findStmtIdx call.nodeId fields
      mask <- destinationMask layouts sid cid i call.ty
      let keep = reuseMask plan
      _ <- guard (prim__and_Bits64 keep mask == 0)
      let cell = (mkStmtNode con.nodeId (TSum sid) con.home (tok :: removeAt i fields)
                    (InstReuse sid cid (OpenReuse (keepsTag plan) keep mask))).node
      pure (MkTrmcArm call top cell i pDrops)
    _ => Nothing

-- Each constructor wraps the preceding result once. A retain for an
-- immutable projected field stays immediately before its construction.
-- A post-call `DropFull` of a temporary passed to a borrowed parameter is
-- also recorded so single-loop TRMC can promote that loop parameter to `Owned`.
findArm : LayoutTable -> STFnArena s -> STIdTable s Nat -> Nat ->
          RegionNode -> ST s (Maybe TrmcArm)
findArm layouts arena uses arity rn = do
  Just term <- lookupNodeST arena rn.term | Nothing => pure Nothing
  (InstReturn, [top]) <- pure (term.instr, term.src) | _ => pure Nothing
  walk top Nothing [] (reverse rn.stmts)
  where
    walk : UOpId -> Maybe UOpNode -> List (UOpId, UOpId) -> List UOpId -> ST s (Maybe TrmcArm)
    walk _ _ _ [] = pure Nothing
    walk top outer pDrops (u :: us) = do
      Just n <- lookupNodeST arena u | Nothing => pure Nothing
      count <- readIdTableOr uses u 0
      True <- pure (n.home == rn.rgnId) | False => pure Nothing
      case (outer, n.instr, n.src, count) of
        (Just parent, InstDup, [v], 0) => do
          True <- pure (parent.op == OpCon && elem v parent.src) | False => pure Nothing
          Just candidate <- lookupNodeST arena v | Nothing => pure Nothing
          let (ty, [p], InstField _ _ _) = viewNode candidate | _ => pure Nothing
          Just owner <- lookupST arena.argMap p | Nothing => pure Nothing
          if owner.argMode == Borrow && immutableLeaf ty
            then walk top outer pDrops us
            else pure Nothing
        (Just parent, InstDrop DropFull, [v], 0) =>
          if v /= top && not (elem v parent.src)
            then walk top outer ((n.nodeId, v) :: pDrops) us
            else pure Nothing
        (_, _, _, 1) => case outer of
          Nothing => if u == top && n.ty == arena.retTy
                       then walk top (Just n) pDrops us else pure Nothing
          Just parent => case n.instr of
            InstCall _ => pure (destination layouts arena.fnName arena.retTy arity top pDrops n parent)
            _ => case enclosingField layouts parent n of
              Just _ => walk top (Just n) pDrops us
              Nothing => pure Nothing
        _ => pure Nothing

record TrmcAnalysis (0 s : Type) where
  constructor MkTrmcAnalysis
  body             : RegionNode
  arena            : STFnArena s
  removed          : STBitSet s
  fnRetBS          : STBitSet s
  armsVec          : STVec s TrmcArm
  armCnt           : Nat
  armRgnBS         : STBitSet s
  hasOtherSelfCall : Bool
  promotedSlots    : List Nat

isTrackedTrmcTy : LayoutTable -> Ty -> Bool
isTrackedTrmcTy lays ty = not (isStrictlyLinearTy ty) && isManagedTy ty && case ty of
  TSum sid => maybe True (.needsRC) (findSum sid lays)
  _        => True

findUniqueSlot : UOpId -> List UOpId -> Maybe Nat
findUniqueSlot target xs = go 0 Nothing xs
  where
    go : Nat -> Maybe Nat -> List UOpId -> Maybe Nat
    go _ found [] = found
    go i found (u :: us) =
      if u == target then
        case found of
          Nothing => go (S i) (Just i) us
          Just _  => Nothing
      else go (S i) found us

insertUniqNat : Nat -> List Nat -> List Nat
insertUniqNat x [] = [x]
insertUniqNat x (y :: ys) = if x == y then y :: ys else if x < y then x :: y :: ys else y :: insertUniqNat x ys

validatePostDropsST : LayoutTable -> STIdTable s Nat -> RegionNode -> List TrmcArm -> ST s (Maybe (List Nat))
validatePostDropsST layouts uses body arms = go arms []
  where
    checkOne : TrmcArm -> List Nat -> (UOpId, UOpId) -> ST s (Maybe (List Nat))
    checkOne arm acc (_, v) = do
      2 <- readIdTableOr uses v 0 | _ => pure Nothing
      Just slot <- pure (findUniqueSlot v arm.call.src) | Nothing => pure Nothing
      Just arg <- pure (nthList slot body.args) | Nothing => pure Nothing
      ifST (arg.argMode == Borrow && isTrackedTrmcTy layouts arg.argTy)
        (pure (Just (insertUniqNat slot acc)))
        (pure Nothing)

    checkArm : List Nat -> TrmcArm -> ST s (Maybe (List Nat))
    checkArm acc arm =
      if arm.topId /= arm.cell.nodeId
        then pure Nothing
        else foldListST (\mAcc, p => case mAcc of
          Nothing => pure Nothing
          Just xs => checkOne arm xs p) (Just acc) arm.postDrops

    go : List TrmcArm -> List Nat -> ST s (Maybe (List Nat))
    go [] acc = pure (Just acc)
    go (a :: as) acc = do
      Just acc1 <- checkArm acc a | Nothing => pure Nothing
      go as acc1

analyzeTrmcInFnST : LayoutTable -> FnGraph -> ST s (Maybe (TrmcAnalysis s))
analyzeTrmcInFnST layouts fg0 =
  case fg0.retTy of
    TSum _ =>
      ifST (hasLoopBlockingOps fg0 || isGpuKernelFn fg0) (pure Nothing) $ do
        arena   <- loadFnArenaST fg0
        Just body <- lookupRegionST arena fg0.root | Nothing => pure Nothing
        let arity = length body.args
        nCap <- readSTRef arena.nextNode
        rCap <- readSTRef arena.nextRgn
        uses      <- countNodeUsesTableST nCap fg0.nodes
        fnRetBS   <- computeFnRetRgnsST arena.rgnMap fg0.regions rCap
        armsVec   <- newSTVec 4
        armRgnBS  <- newSTBitSet rCap
        armCallBS <- newSTBitSet nCap
        forEachST fg0.regions (\rn => do
          returns <- testBitST fnRetBS rn.rgnId
          whenST returns $ do
            Just arm <- findArm layouts arena uses arity rn | Nothing => pure ()
            _ <- pushSTVec armsVec arm
            setBitST armRgnBS rn.rgnId
            setBitST armCallBS arm.call.nodeId)
        armCnt <- lenSTVec armsVec
        ifST (armCnt == 0) (pure Nothing) $ do
          otherRef <- newSTRef False
          forEachST fg0.nodes (\nd => do
            seen <- readSTRef otherRef
            unlessST seen $
              case nd.instr of
                InstCall nm =>
                  whenST (nm == fg0.fnName) $ do
                    isFr <- testBitST fnRetBS nd.home
                    isAr <- testBitST armCallBS nd.nodeId
                    whenST (isFr && not isAr) (writeSTRef otherRef True)
                _ => pure ())
          hasOther <- readSTRef otherRef
          armsList <- toListSTVec armsVec
          let hasPostDrops = any (not . null . (.postDrops)) armsList
          ifST (not hasPostDrops)
            (pure (Just (MkTrmcAnalysis body arena armCallBS fnRetBS armsVec armCnt armRgnBS hasOther []))) $ do
              -- Post-call borrowed-temp drops are supported for single-loop TRMC
              -- with no non-arm self-calls or self-tail-calls.
              let hasSelfTail = any (\nd => nd.instr == InstTailCall fg0.fnName) fg0.nodes
              ifST (hasOther || hasSelfTail) (pure Nothing) $ do
                Just pSlots <- validatePostDropsST layouts uses body armsList | Nothing => pure Nothing
                pure (Just (MkTrmcAnalysis body arena armCallBS fnRetBS armsVec armCnt armRgnBS False pSlots))
    _ => pure Nothing

data Route = Enter String | Worker String UOpId UOpId | Loop RegionId UOpId

rewriteTermToTailCallST : STFnArena s -> UOpId -> List UOpId -> String -> ST s ()
rewriteTermToTailCallST arena termId args callee = do
  Just tn <- lookupNodeST arena termId | Nothing => pure ()
  putNodeST arena (mkTermNode termId tn.home args (InstTailCall callee)).node

-- Take the field address while the fresh cell is still owned here.
-- Every enclosing constructor consumes its child, right up to the fill.
openArms : STFnArena s -> TrmcAnalysis s -> Route -> ST s ()
openArms arena an route =
  forRangeST 0 an.armCnt (\i => do
    Just a <- readSTVec an.armsVec i | Nothing => pure ()
    let rid = a.call.home
    Just r <- lookupRegionST arena rid | Nothing => pure ()
    putNodeST arena a.cell
    dest <- appendFreshStmtST arena (THolePtr arena.retTy) rid [a.cell.nodeId] (InstHole (HoleField a.field))
    region <- expandStmtsST (\u => pure (if u == a.cell.nodeId then [u, dest] else [u])) r
    let next = dest :: a.call.src
    let fill = \slot => do
          u <- appendFreshStmtST arena TUnit rid [slot, a.topId] (InstHole HoleFill)
          putRegionST arena ({stmts $= (++ [u])} region)
    case route of
      Enter name => do
        putRegionST arena region
        rewriteTermToTailCallST arena r.term (a.topId :: next) name
      Worker name root slot => do
        fill slot
        rewriteTermToTailCallST arena r.term (root :: next) name
      Loop target slot => do
        fill slot
        rewriteTermToJumpST arena r.term dest a.call.src target)

promoteLoopArgs : List Nat -> Nat -> List BlockArg -> List BlockArg
promoteLoopArgs _ _ [] = []
promoteLoopArgs slots i (a :: as) =
  let a' = if elem i slots then { argMode := Owned } a else a
  in a' :: promoteLoopArgs slots (S i) as

promotedArgIds : List Nat -> List BlockArg -> List UOpId
promotedArgIds slots args = mapMaybe (\i => map argId (nthList i args)) slots

lowerAnalyzedSingleLoopST : FnGraph -> TrmcAnalysis s -> ST s FnGraph
lowerAnalyzedSingleLoopST fg0 an = do
  lp <- wrapFnBodyInStateLoopST an.arena an.body (Destination fg0.retTy)
  -- When post-call borrowed-temp drops exist, promote those loop parameters
  -- to `Owned`: dup once on entry, drop old loop arg on each backedge & exit.
  let pSlots = an.promotedSlots
  unlessST (null pSlots) $ do
    Just rootRn <- lookupRegionST an.arena lp.newRootR | Nothing => pure ()
    dups <- mapListST (\u => appendFreshStmtST an.arena TUnit lp.newRootR [u] InstDup)
              (promotedArgIds pSlots rootRn.args)
    putRegionST an.arena ({ stmts $= (++ dups), decls := [(length rootRn.stmts + length dups, lp.loopR)] } rootRn)
    Just loopRn <- lookupRegionST an.arena lp.loopR | Nothing => pure ()
    case loopRn.args of
      (hArg :: origLoopArgs) =>
        putRegionST an.arena ({ args := hArg :: promoteLoopArgs pSlots 0 origLoopArgs } loopRn)
      [] => pure ()
  openArms an.arena an (Loop lp.loopR lp.loopStateId)
  unlessST (null pSlots) $ do
    let origBodyArgs = an.body.args
    forRangeST 0 an.armCnt (\i => do
      Just a <- readSTVec an.armsVec i | Nothing => pure ()
      forEachST a.postDrops (\(dropId, _) => setBitST an.removed dropId)
      let rid = a.call.home
          droppedVals = map snd a.postDrops
      extraDups <- newSTVec 4
      extraDrops <- newSTVec 4
      forEachST pSlots (\slot => do
        Just loopArg <- pure (nthList slot origBodyArgs) | Nothing => pure ()
        Just nextVal <- pure (nthList slot a.call.src) | Nothing => pure ()
        unlessST (nextVal == loopArg.argId) $ do
          unlessST (elem nextVal droppedVals) $ do
            dId <- appendFreshStmtST an.arena TUnit rid [nextVal] InstDup
            _ <- pushSTVec extraDups dId; pure ()
          rId <- appendFreshStmtST an.arena TUnit rid [loopArg.argId] (InstDrop DropFull)
          _ <- pushSTVec extraDrops rId; pure ())
      exDups <- toListSTVec extraDups
      exDrops <- toListSTVec extraDrops
      let exList = exDups ++ exDrops
      unlessST (null exList) $ do
        Just r <- lookupRegionST an.arena rid | Nothing => pure ()
        r' <- expandStmtsST (\u => pure (if u == a.cell.nodeId then exList ++ [u] else [u])) r
        putRegionST an.arena r')
  let exitLoopDrops = promotedArgIds pSlots an.body.args
  rewriteStateLoopExitsST an.arena an.fnRetBS lp (testBitST an.armRgnBS) (\rid, val, _ => do
    drops <- mapListST (\u => appendFreshStmtST an.arena TUnit rid [u] (InstDrop DropFull)) exitLoopDrops
    fillId <- appendFreshStmtST an.arena TUnit rid [lp.loopStateId, val] (InstHole HoleFill)
    takeId <- appendFreshStmtST an.arena fg0.retTy rid [lp.initStateId] (InstHole HoleTake) {result = Refl}
    Just rn <- lookupRegionST an.arena rid | Nothing => pure takeId
    putRegionST an.arena ({ stmts := rn.stmts ++ drops ++ [fillId, takeId] } rn)
    pure takeId)
  compactFnArenaST an.arena an.removed

-- 4. Strategy B: Zero-alloca peeled entry + `(root, curHole)` `__trmc` tail worker

freshWorkerName : StrMap Nat -> String -> String
freshWorkerName used base =
  let stem = "__trmc_" ++ base in case smLookup stem used of
    Nothing => stem
    Just _ => pick stem (size used)
  where
    size : StrMap Nat -> Nat
    size SME = 0
    size (SMT _ l _ _ _ r) = S (size l + size r)

    -- One key is the bare stem. At least one of these distinct
    -- suffixes is free even if every other key is a collision.
    pick : String -> Nat -> String
    pick stem Z = stem ++ "_0"
    pick stem (S n) =
      let name = stem ++ "_" ++ show (S n)
      in case smLookup name used of Nothing => name; Just _ => pick stem n

rewriteWorkerExitST : STFnArena s -> String -> String -> Nat -> Ty ->
                      UOpId -> UOpId -> RegionId -> ST s ()
rewriteWorkerExitST wArena origName workerName paramLen retTy rootParamId holeParamId rid = do
  Just rn <- lookupRegionST wArena rid | Nothing => pure ()
  Just tc <- lookupNodeST wArena rn.term | Nothing => pure ()
  case (tc.instr, tc.src) of
    (InstReturn, [v]) => do
      fillId <- appendFreshStmtST wArena TUnit rid [holeParamId, v] (InstHole HoleFill)
      putRegionST wArena ({ stmts := rn.stmts ++ [fillId] } rn)
      putNodeST wArena (mkTermNode tc.nodeId tc.home [rootParamId] InstReturn).node
    (InstTailCall nm, tcSrc) =>
      ifST (nm == origName && length tcSrc == paramLen)
        (rewriteTermToTailCallST wArena rn.term (rootParamId :: holeParamId :: tcSrc) workerName)
        (do callId <- appendFreshStmtST wArena retTy rid tcSrc (InstCall nm) {result = Refl}
            fillId <- appendFreshStmtST wArena TUnit rid [holeParamId, callId] (InstHole HoleFill)
            putRegionST wArena ({ stmts := rn.stmts ++ [callId, fillId] } rn)
            putNodeST wArena (mkTermNode rn.term rid [rootParamId] InstReturn).node)
    _ => pure ()

lowerAnalyzedSplitWorkerST : StrMap Nat -> FnGraph -> TrmcAnalysis s -> ST s (FnGraph, FnGraph)
lowerAnalyzedSplitWorkerST usedNames fg0 an = do
  let origName   = fg0.fnName
  let workerName = freshWorkerName usedNames origName
  let holeTy     = THolePtr fg0.retTy
  let paramLen   = length an.body.args

  openArms an.arena an (Enter workerName)
  fgEntry <- compactFnArenaST an.arena an.removed

  wArena <- loadFnArenaST ({ fnName := workerName } fg0)
  rootArg <- freshArgST wArena fg0.retTy Owned
  holeArg <- freshArgST wArena holeTy Owned
  putRegionST wArena ({args $= (rootArg ::) . (holeArg ::)} an.body)
  let rootParamId = rootArg.argId
      holeParamId = holeArg.argId

  openArms wArena an (Worker workerName rootParamId holeParamId)

  rLen <- lenSTVec wArena.rgnOrder
  forRangeST 0 rLen (\i => do
    Just rid <- readSTVec wArena.rgnOrder i | Nothing => pure ()
    isArm <- testBitST an.armRgnBS rid
    isFr  <- testBitST an.fnRetBS rid
    whenST (isFr && not isArm) $
      rewriteWorkerExitST wArena origName workerName paramLen fg0.retTy rootParamId holeParamId rid)
  fgWorker <- compactFnArenaST wArena an.removed
  pure (fgEntry, fgWorker)

-- Keeping the scrutinee just to recycle it across recursion can force
-- an unbounded stack of saved owners. Prefer a loan when each result
-- constructor immediately wraps a self call. This decision grants no
-- rewrite rights. The counted suffix must still satisfy findArm.
export
freshResultsST : LayoutTable -> FnGraph -> Nat -> STTable s UOpNode -> STTable s RegionNode -> ST s Bool
freshResultsST layouts fg arity nodes regions = allListST eligible fg.nodes
  where
    eligible : UOpNode -> ST s Bool
    eligible n = if n.op /= OpCon || n.ty /= fg.retTy then pure True else do
      Just r <- lookupST regions n.home | Nothing => pure False
      Just candidate <- lookupST nodes r.term | Nothing => pure False
      let (_, [v], InstReturn) = viewNode candidate | _ => pure False
      True <- pure (v == n.nodeId) | False => pure False
      top :: prev :: _ <- pure (reverse r.stmts) | _ => pure False
      Just call <- lookupST nodes prev | Nothing => pure False
      pure (top == v && isJust (destination layouts fg.fnName fg.retTy arity v [] call n))

-- Diagnose why TRMC declined on a self-recursive function returning a sum.
-- Only invoked when `--opt-notes` is enabled and matches `fg0.fnName`.
diagnoseTrmcDeclineST : OptNoteLog s -> LayoutTable -> FnGraph -> ST s ()
diagnoseTrmcDeclineST noteLog layouts fg0 =
  whenST (optNotesMatches noteLog.cfg fg0.fnName && any (\n => n.instr == InstCall fg0.fnName) fg0.nodes) $
    case fg0.retTy of
      TSum _ =>
        ifST (hasLoopBlockingOps fg0 || isGpuKernelFn fg0)
          (emitOptNoteST noteLog PassTrmc fg0.fnName SubjFn (OptDeclined DeclTrmcBlockingOps)) $ do
            arena <- loadFnArenaST fg0
            Just body <- lookupRegionST arena fg0.root | Nothing => pure ()
            let arity = length body.args
            rCap <- readSTRef arena.nextRgn
            fnRetBS <- computeFnRetRgnsST arena.rgnMap fg0.regions rCap
            foundReason <- newSTRef (the (Maybe OptDeclineReason) Nothing)
            forEachST fg0.regions (\rn => whenST (isNothing !(readSTRef foundReason)) $ do
              returns <- testBitST fnRetBS rn.rgnId
              whenST returns $ do
                Just term <- lookupNodeST arena rn.term | Nothing => pure ()
                case (term.instr, term.src) of
                  (InstReturn, [top]) => do
                    Just topNd <- lookupNodeST arena top | Nothing => pure ()
                    ifST (topNd.op == OpCon || topNd.op == OpReuse)
                      (case reverse rn.stmts of
                         (u0 :: u1 :: _) =>
                           ifST (u0 == top)
                             (do Just prev <- lookupNodeST arena u1 | Nothing => pure ()
                                 case prev.instr of
                                   InstCall nm =>
                                     if nm == fg0.fnName
                                       then writeSTRef foundReason (Just DeclTrmcNonHoleField)
                                       else writeSTRef foundReason (Just (DeclTrmcInterveningStmt prev.op))
                                   _ => writeSTRef foundReason (Just (DeclTrmcInterveningStmt prev.op)))
                             (writeSTRef foundReason (Just DeclTrmcNoConsWrap))
                         _ => writeSTRef foundReason (Just DeclTrmcNoConsWrap))
                      (pure ())
                  _ => pure ())
            reason <- map (fromMaybe DeclTrmcNoConsWrap) (readSTRef foundReason)
            emitOptNoteST noteLog PassTrmc fg0.fnName SubjFn (OptDeclined reason)
      _ => emitOptNoteST noteLog PassTrmc fg0.fnName SubjFn (OptDeclined DeclTrmcNonSumReturn)

-- 5. Public entry points

public export
lowerTrmcPlanInFnWithNotesST : OptNoteLog s -> StrMap Nat -> LayoutTable -> FnGraph -> ST s (Maybe TrmcPlan)
lowerTrmcPlanInFnWithNotesST noteLog usedNames layouts fg0 = do
  mAn <- analyzeTrmcInFnST layouts fg0
  case mAn of
    Nothing => do
      diagnoseTrmcDeclineST noteLog layouts fg0
      pure Nothing
    Just an =>
      ifST an.hasOtherSelfCall
        (do (fgE, fgW) <- lowerAnalyzedSplitWorkerST usedNames fg0 an
            emitOptNoteST noteLog PassTrmc fg0.fnName SubjFn (OptApplied AppTrmcWorker)
            pure (Just (TrmcSplitWorker fgE fgW)))
        (do fg1 <- lowerAnalyzedSingleLoopST fg0 an
            emitOptNoteST noteLog PassTrmc fg0.fnName SubjFn (OptApplied AppTrmcLoop)
            pure (Just (TrmcSingleLoop fg1)))

public export
lowerTrmcPlanInFnST : StrMap Nat -> LayoutTable -> FnGraph -> ST s (Maybe TrmcPlan)
lowerTrmcPlanInFnST usedNames layouts fg0 = do
  noteLog <- newOptNoteLog OptNotesOff
  lowerTrmcPlanInFnWithNotesST noteLog usedNames layouts fg0

public export
lowerTrmcInFn : LayoutTable -> FnGraph -> Maybe FnGraph
lowerTrmcInFn layouts fg0 = runST (\s => do
  Just an <- analyzeTrmcInFnST {s} layouts fg0 | Nothing => pure Nothing
  Just <$> lowerAnalyzedSingleLoopST fg0 an)
