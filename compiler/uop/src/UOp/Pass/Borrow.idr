-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Ownership classification helpers and flat O(1) `Linear.ST` greatest-fixpoint
||| interprocedural borrow inference over parameter dependency graphs.
|||
||| Preserves FBIP reuse candidates (`TSum` destructured and rebuilt at the same
||| cell byte size via `UOp.Pass.Layout`) and preserves tail calls (never borrowing
||| a callee parameter when any `OpTailCall` passes an owned value).
module UOp.Pass.Borrow

import Data.Bits
import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Types
import UOp.Wire
import UOp.Pass.Demand
import UOp.Pass.Layout

%hide Prelude.(>>)
%default total

-- Shared ownership classification helpers (used by Borrow, StaticPromote, PerceusLive, Perceus)

public export nfStaticCell : Bits16
nfStaticCell = 1

public export isStaticCellFlag : Bits16 -> Bool
isStaticCellFlag fl = (fl .&. nfStaticCell) /= 0

||| Compile-time constants and `.rodata` static cells (`rc == 0`, immortal):
||| never dup'd, never dropped, never reset, and safe across tail calls.
public export isImmortalVal : UOpNode -> Bool
isImmortalVal nd = nd.op == OpConst || (nd.op == OpCon && isStaticCellFlag nd.flags)

-- Several keys can reach one region. A default also receives every constructor
-- whose key is absent, including atoms that have no entry in a reuse-size table.
armCtorIdST : SumLayoutInfo -> RegionId -> List (Integer, RegionId) -> RegionId -> ST s (Maybe Nat)
armCtorIdST si cur arms defR =
  ifST (cur /= defR)
    (pure $ case filter (\(_, r) => r == cur) arms of
       [(k, _)] => if k >= 0 then Just (cast k) else Nothing
       _ => Nothing)
    (do elsewhere <- newSTTable (length arms)
        forEachST arms (\(k, r) => whenST (r /= cur && k >= 0) (insertST elsewhere (cast k) ()))
        soleRemaining elsewhere Nothing si.ctors)
  where
    soleRemaining : STTable s () -> Maybe Nat -> List CtorLayout -> ST s (Maybe Nat)
    soleRemaining _ found [] = pure found
    soleRemaining elsewhere found (cl :: rest) = do
      covered <- lookupST elsewhere cl.ctorId
      case (covered, found) of
        (Just _, _) => soleRemaining elsewhere found rest
        (Nothing, Nothing) => soleRemaining elsewhere (Just cl.ctorId) rest
        (Nothing, Just _) => pure Nothing

||| Constructor facts used both to select a reuse size and to unpack a unique cell.
public export
findKnownCtorIdST : SumLayoutInfo -> (UOpId -> ST s (Maybe UOpNode)) -> (RegionId -> ST s (Maybe RegionNode)) ->
                    Nat -> RegionId -> UOpNode -> ST s (Maybe Nat)
findKnownCtorIdST si nodeAt regionAt maxSteps start val = case val.instr of
  InstCon _ cid _ => pure (Just cid)
  InstReuse _ cid _ => pure (Just cid)
  _ => case si.ctors of
    [only] => pure (Just only.ctorId)
    _ => do
      curRef <- newSTRef start
      hitRef <- newSTRef (the (Maybe Nat) Nothing)
      whileFuelST maxSteps (do
        cur <- readSTRef curRef
        Just rn <- regionAt cur | Nothing => pure False
        let Just pr = rn.parent | Nothing => pure False
        hit <- atParent pr cur
        case hit of
          Just cid => writeSTRef hitRef (Just cid) >> pure False
          Nothing => writeSTRef curRef pr >> pure True)
      readSTRef hitRef
  where
    atParent : RegionId -> RegionId -> ST s (Maybe Nat)
    atParent pr cur = do
      Just parent <- regionAt pr | Nothing => pure Nothing
      Just (MkUOpNode _ _ _ _ [sc] (InstSwitch arms defR)) <- nodeAt parent.term | _ => pure Nothing
      Just (MkUOpNode _ _ _ _ [x] InstTag) <- nodeAt sc | _ => pure Nothing
      ifST (x == val.nodeId) (armCtorIdST si cur arms defR) (pure Nothing)

public export isStrictlyLinearTy : Ty -> Bool
isStrictlyLinearTy TReuseTok    = True
isStrictlyLinearTy (THolePtr _) = True
isStrictlyLinearTy TBuilder     = True
isStrictlyLinearTy _            = False

public export isPerceusTrackedTy : Ty -> Bool
isPerceusTrackedTy (THolePtr _) = False
isPerceusTrackedTy TReuseTok    = False
isPerceusTrackedTy t            = isManagedTy t

public export isIsolatedMemRegion : RegionKind -> Bool
isIsolatedMemRegion RgnLambda     = True
isIsolatedMemRegion RgnMemo       = True
isIsolatedMemRegion RgnUpdateBody = True
isIsolatedMemRegion _             = False

public export dropKindForTy : Ty -> DropKind
dropKindForTy TReuseTok = DropMaybeToken
dropKindForTy _         = DropFull

public export data ValOwnKind = VOUnmanaged | VOOwned | VOBorrowed | VOBorrowedView

public export
Eq ValOwnKind where
  VOUnmanaged    == VOUnmanaged    = True
  VOOwned        == VOOwned        = True
  VOBorrowed     == VOBorrowed     = True
  VOBorrowedView == VOBorrowedView = True
  _              == _              = False

public export
Show ValOwnKind where
  show VOUnmanaged    = "Unmanaged"
  show VOOwned        = "Owned"
  show VOBorrowed     = "Borrowed"
  show VOBorrowedView = "BorrowedView"

||| Whether a value of type `t` requires Perceus RC tracking under `layouts`.
||| Pure-atom sum types (`maxCellBytes == 0`) are unboxed immediates and need zero RC.
public export
isTrackedLayoutTy : Ty -> LayoutTable -> Bool
isTrackedLayoutTy t layouts =
  if not (isPerceusTrackedTy t) then False
  else case t of
    TSum sid    => case findSum sid layouts of Just si => si.maxCellBytes > 0; Nothing => True
    TProd elems => anyTracked elems
    _           => True
  where
    anyTracked : List Ty -> Bool
    anyTracked [] = False
    anyTracked (e :: es) = isTrackedLayoutTy e layouts || anyTracked es

-- Shared flat Linear.ST helpers (one source of truth across Borrow, StaticPromote, PerceusLive, Perceus)

public export maxNodeCap : List UOpNode -> Nat -> Nat
maxNodeCap [] acc = acc
maxNodeCap (nd :: rest) acc = maxNodeCap rest (max acc (S nd.nodeId))

public export maxRgnCap : List RegionNode -> Nat -> Nat
maxRgnCap [] acc = acc
maxRgnCap (rn :: rest) acc = maxRgnCap rest (max acc (S rn.rgnId))

public export maxSumLayoutCap : List SumLayoutInfo -> Nat -> Nat
maxSumLayoutCap [] acc = acc
maxSumLayoutCap (si :: rest) acc = maxSumLayoutCap rest (max acc (S si.sumId))

public export
buildSumLayoutTblST : LayoutTable -> ST s (STTable s SumLayoutInfo, Nat)
buildSumLayoutTblST layouts = do
  let sCap = maxSumLayoutCap layouts.sums 1
  tbl <- newSTTable sCap
  forEachST layouts.sums (\si => insertST tbl si.sumId si)
  pure (tbl, sCap)

public export
isTrackedTyST : STTable s SumLayoutInfo -> Ty -> ST s Bool
isTrackedTyST sumTbl t =
  ifST (not (isPerceusTrackedTy t)) (pure False) $ case t of
    TSum sid => do msi <- lookupST sumTbl sid; pure (maybe True (\si => si.maxCellBytes > 0) msi)
    TProd es => anyTrk es
    _        => pure True
  where
    anyTrk : List Ty -> ST s Bool
    anyTrk [] = pure False
    anyTrk (e :: es) = do ok <- isTrackedTyST sumTbl e; ifST ok (pure True) (anyTrk es)

public export
anyInBitSetST : STBitSet s -> List Nat -> ST s Bool
anyInBitSetST _ [] = pure False
anyInBitSetST bs (x :: xs) = do m <- testBitST bs x; ifST m (pure True) (anyInBitSetST bs xs)

public export
clearDirtyBitsST : STBitSet s -> STVec s Nat -> ST s ()
clearDirtyBitsST bs dirty = do
  n <- lenSTVec dirty
  forRangeST 0 n (\i => do mu <- readSTVec dirty i; whenJustST mu (clearBitST bs))
  clearSTVec dirty

-- Flat O(1) Linear.ST interprocedural borrow inference

record FnBorrowMeta (0 s : Type) where
  constructor MkFnBorrowMeta
  fg         : FnGraph
  pOff, pLen, nodeCap : Nat
  nodeTbl    : STTable s UOpNode
  rgnTbl     : STTable s RegionNode
  mRoot      : Maybe RegionNode
  destructed : STBitSet s

record BorrowEnv (0 s : Type) where
  constructor MkBorrowEnv
  sumTbl     : STTable s SumLayoutInfo
  fnIdByName : StrMap Nat
  fnMetas    : STVec s (FnBorrowMeta s)
  origBorrow : STBitSet s
  candBorrow : STBitSet s
  clearDeps  : STTable s (List Nat)
  clearWork  : STVec s Nat
  clearInQ   : STBitSet s

enqueueClear : BorrowEnv s -> Nat -> ST s ()
enqueueClear env gs = do
  isCand <- testBitST env.candBorrow gs
  whenST isCand $ do
    clearBitST env.candBorrow gs
    inQ <- testBitST env.clearInQ gs
    unlessST inQ (setBitST env.clearInQ gs >> (do _ <- pushSTVec env.clearWork gs; pure ()))

addClearDep : BorrowEnv s -> Nat -> Nat -> ST s ()
addClearDep env depGs targetGs = do
  isOrig <- testBitST env.origBorrow depGs
  unlessST isOrig $ do
    isCand <- testBitST env.candBorrow depGs
    ifST isCand
      (modifyST env.clearDeps depGs (\cur => Just (targetGs :: fromMaybe [] cur)))
      (enqueueClear env targetGs)

-- Tail-call argument derivation via OpField/OpGuard/OpWhere: disqualifies `calleeGs`
-- immediately if an owned/non-root source is reachable, else links reached caller params.
linkTailArg : BorrowEnv s -> FnBorrowMeta s -> Nat -> UOpId ->
              STBitSet s -> STVec s UOpId -> STVec s UOpId -> STVec s Nat -> ST s ()
linkTailArg env caller calleeGs startId vis dirty stk reached = do
  clearSTVec stk; clearSTVec reached
  badRef <- newSTRef False
  _ <- pushSTVec stk startId
  whileFuelST (S caller.nodeCap) $ do
    mCur <- popSTVec stk
    case mCur of
      Nothing => pure False
      Just cur => do
        bad <- readSTRef badRef
        ifST bad (pure False) $ do
          seen <- testBitST vis cur
          ifST seen (pure True) $ do
            setBitST vis cur; _ <- pushSTVec dirty cur
            mNd <- lookupST caller.nodeTbl cur
            case mNd of
              Nothing => pure True
              Just nd => do
                trk <- isTrackedTyST env.sumTbl nd.ty
                ifST (not trk || isImmortalVal nd) (pure True) $ case (nd.op, nd.arg, nd.src) of
                  (OpParam, ArgParamSlot slot _, _) =>
                    ifST (nd.home == caller.fg.root && slot < caller.pLen)
                      (do _ <- pushSTVec reached (caller.pOff + slot); pure True)
                      (writeSTRef badRef True >> pure False)
                  (OpField, _, s :: _)    => do _ <- pushSTVec stk s; pure True
                  (OpGuard, _, s :: _)    => do _ <- pushSTVec stk s; pure True
                  (OpWhere, _, [_, t, f]) => do _ <- pushSTVec stk t; _ <- pushSTVec stk f; pure True
                  _ => writeSTRef badRef True >> pure False
  clearDirtyBitsST vis dirty
  bad <- readSTRef badRef
  ifST bad (enqueueClear env calleeGs) $ do
    nR <- lenSTVec reached
    forRangeST 0 nR (\i => do mg <- readSTVec reached i; whenJustST mg (\cgs => addClearDep env cgs calleeGs))

-- Resolve the target once, then visit every occurrence of each actual.
-- A direct call depends on the evolving mode of its callee slot.
checkSrcUses : BorrowEnv s -> FnBorrowMeta s -> STTable s Nat -> UOpNode -> ST s ()
checkSrcUses env meta pSlotTbl nd = case nd.instr of
  InstCall _ nm => direct nm
  InstTailCall _ nm => direct nm
  InstExtCall sid nm => fixed (fromMaybe (BySignature []) (externalModes sid nm (length nd.src)))
  InstJump target => jump target
  InstLoop target => jump target
  InstMemoForce MemoShared _ => pure ()
  InstReturn => forEachST nd.src (\u => candidate u (\gs => do
    d <- testBitST meta.destructed u
    unlessST d (enqueueClear env gs)))
  _ => unlessST (elem nd.op [OpField, OpTag, OpLoad, OpArrayIndex, OpArrayView, OpIsUnique, OpGuard])
                (forEachST nd.src consume)
  where
    candidate : UOpId -> (Nat -> ST s ()) -> ST s ()
    candidate u use = do
      Just pi <- lookupST pSlotTbl u | Nothing => pure ()
      let gs = meta.pOff + pi
      still <- testBitST env.candBorrow gs
      whenST still (use gs)

    consume : UOpId -> ST s ()
    consume u = candidate u (enqueueClear env)

    fixed : OperandModes -> ST s ()
    fixed modes = foldOperandModes (lookupST meta.nodeTbl)
                    (\_, u, m => unlessST (m == Borrow) (consume u)) () modes nd.src

    link : Nat -> Nat -> List UOpId -> ST s ()
    link _ _ [] = pure ()
    link _ Z us = forEachST us consume
    link off (S n) (u :: us) = candidate u (addClearDep env off) >> link (S off) n us

    direct : String -> ST s ()
    direct nm = do
      Just i <- pure (smLookup nm env.fnIdByName) | Nothing => forEachST nd.src consume
      Just callee <- readSTVec env.fnMetas i | Nothing => forEachST nd.src consume
      link callee.pOff callee.pLen nd.src

    jump : RegionId -> ST s ()
    jump r = do
      target <- lookupST meta.rgnTbl r
      fixed (ByRegion (maybe [] (.params) target))

checkTailCallArgs : BorrowEnv s -> FnBorrowMeta s -> FnBorrowMeta s ->
                    STBitSet s -> STVec s UOpId -> STVec s UOpId -> STVec s Nat ->
                    Nat -> List UOpId -> ST s ()
checkTailCallArgs _ _ _ _ _ _ _ _ [] = pure ()
checkTailCallArgs env caller callee vis dirty stk reached idx (argId :: rest) = do
  whenST (idx < callee.pLen) $ do
    let calleeGs = callee.pOff + idx
    isCand <- testBitST env.candBorrow calleeGs
    whenST isCand (linkTailArg env caller calleeGs argId vis dirty stk reached)
  checkTailCallArgs env caller callee vis dirty stk reached (S idx) rest

buildBorrowEnv : Demands -> List FnGraph -> LayoutTable -> ST s (BorrowEnv s, Nat)
buildBorrowEnv boundaries fns layouts = do
  (sumTbl, sumCap) <- buildSumLayoutTblST layouts
  let (fnMap, totP) = indexNames fns 0 smEmpty 0
  fnMetas <- newSTVec (length fns); origBorrow <- newSTBitSet totP; candBorrow <- newSTBitSet totP
  clearDeps <- newSTTable totP; clearWork <- newSTVec (min totP 64); clearInQ <- newSTBitSet totP
  reuseSums <- newSTBitSet sumCap; offRef <- newSTRef (the Nat 0)
  forEachST fns (\fg => do
    pOff <- readSTRef offRef
    let pLen = length fg.params
    writeSTRef offRef (pOff + pLen)
    let nCap = maxNodeCap fg.nodes 1
    nodeTbl <- newSTTable nCap; rgnTbl <- newSTTable (maxRgnCap fg.regions 1); destr <- newSTBitSet nCap
    clearAllST reuseSums
    forEachST fg.regions (\rn => insertST rgnTbl rn.rgnId rn)
    forEachST fg.nodes (\nd => do
      insertST nodeTbl nd.nodeId nd
      case (nd.op, nd.arg, nd.src) of
        (OpField, _, s :: _) => setBitST destr s
        (OpTag,   _, s :: _) => setBitST destr s
        (OpCon, ArgCon sid cid 0, _) => unlessST (isStaticCellFlag nd.flags) $ do
          msi <- lookupST sumTbl sid
          whenJustST msi (\si => whenST (si.maxCellBytes > 0) $
            whenJustST (findCtor cid si) (\c => whenST (not (ctorIsAtom c) && ctorTotalBytes c >= 8) (setBitST reuseSums sid)))
        _ => pure ())
    mRoot <- lookupST rgnTbl fg.root
    -- Every declaration contributes its existing loans. Only private
    -- binders can become new loans, since all their callers are visible.
    let candidates = if privateBoundary boundaries fg.fnName then maybe [] (.params) mRoot else []
    initFnSlots sumTbl origBorrow candBorrow destr reuseSums pOff fg.params candidates
    _ <- pushSTVec fnMetas (MkFnBorrowMeta fg pOff pLen nCap nodeTbl rgnTbl mRoot destr); pure ())
  pure (MkBorrowEnv sumTbl fnMap fnMetas origBorrow candBorrow clearDeps clearWork clearInQ, totP)
  where
    indexNames : List FnGraph -> Nat -> StrMap Nat -> Nat -> (StrMap Nat, Nat)
    indexNames [] _ m tot = (m, tot)
    indexNames (fg :: rest) fi m tot =
      indexNames rest (S fi) (maybe (smInsert fg.fnName fi m) (const m) (smLookup fg.fnName m)) (tot + length fg.params)

    initFnSlots : STTable s SumLayoutInfo -> STBitSet s -> STBitSet s -> STBitSet s -> STBitSet s ->
                  Nat -> List (Ty, OwnershipMode) -> List UOpId -> ST s ()
    initFnSlots _ _ _ _ _ _ [] _ = pure ()
    initFnSlots sumTbl origB candB destr rSums gs ((ty, mode) :: ps) pids = do
      whenST (mode == Borrow) (setBitST origB gs)
      case pids of
        [] => initFnSlots sumTbl origB candB destr rSums (S gs) ps []
        (pId :: pRest) => do
          whenST (mode == Owned && not (isStrictlyLinearTy ty)) $ do
            trk <- isTrackedTyST sumTbl ty
            whenST trk $ do
              okFbip <- case ty of
                TSum sid => do d <- testBitST destr pId; ifST d (map not (testBitST rSums sid)) (pure True)
                _ => pure True
              whenST okFbip (setBitST candB gs)
          initFnSlots sumTbl origB candB destr rSums (S gs) ps pRest

applyBorrowToFn : STBitSet s -> FnBorrowMeta s -> ST s (FnGraph, Nat)
applyBorrowToFn candBorrow meta = do
  anyProm <- foldRangeST 0 meta.pLen False (\acc, i => ifST acc (pure True) (testBitST candBorrow (meta.pOff + i)))
  ifST (not anyProm) (pure (meta.fg, 0)) $ do
    pVec <- newSTVec meta.pLen; cntRef <- newSTRef (the Nat 0); idxRef <- newSTRef (the Nat 0)
    forEachST meta.fg.params (\(t, m) => do
      i <- readSTRef idxRef; writeSTRef idxRef (S i)
      prom <- testBitST candBorrow (meta.pOff + i)
      ifST prom (do _ <- pushSTVec pVec (t, Borrow); modifySTRef cntRef S) (do _ <- pushSTVec pVec (t, m); pure ()))
    params' <- toListSTVec pVec; cnt <- readSTRef cntRef
    case meta.mRoot of
      Nothing   => pure ({ params := params' } meta.fg, cnt)
      Just root => do
        promSlotTbl <- newSTTable meta.nodeCap; writeSTRef idxRef 0
        forEachST root.params (\pid => do
          i <- readSTRef idxRef; writeSTRef idxRef (S i)
          whenST (i < meta.pLen) $ do prom <- testBitST candBorrow (meta.pOff + i); whenST prom (insertST promSlotTbl pid i))
        nVec <- newSTVec (length meta.fg.nodes)
        forEachST meta.fg.nodes (\nd => do
          mSl <- lookupST promSlotTbl nd.nodeId
          _ <- pushSTVec nVec (maybe nd (\sl => { instr := InstParam sl Borrow } nd) mSl); pure ())
        nodes' <- toListSTVec nVec
        pure ({ params := params', nodes := nodes' } meta.fg, cnt)

||| Run interprocedural borrow inference on a module, returning the rewritten
||| module and the exact number of parameters promoted from `Owned` to `Borrow`.
public export
runBorrowInference : Demands -> UIRModule -> LayoutTable -> (UIRModule, Nat)
runBorrowInference boundaries mod layouts =
  if isNil mod.fns then (mod, 0)
  else runST (\s => do
    (env, totP) <- buildBorrowEnv {s} boundaries mod.fns layouts
    nFns <- lenSTVec env.fnMetas
    forRangeST 0 nFns (\fi => do
      mMeta <- readSTVec env.fnMetas fi
      whenJustST mMeta (\meta => do
        vis <- newSTBitSet meta.nodeCap; dirty <- newSTVec 16; stk <- newSTVec 16; reached <- newSTVec 8
        forEachST meta.fg.nodes (\nd => case (nd.op, nd.arg) of
          (OpTailCall, ArgCall _ calleeNm) => whenJustST (smLookup calleeNm env.fnIdByName) (\cfi => do
            mCallee <- readSTVec env.fnMetas cfi
            whenJustST mCallee (\cMeta => checkTailCallArgs env meta cMeta vis dirty stk reached 0 nd.src))
          _ => pure ())
        whenJustST meta.mRoot (\root => do
          pSlotTbl <- newSTTable meta.nodeCap; hasCand <- newSTRef False; idxRef <- newSTRef (the Nat 0)
          forEachST root.params (\pid => do
            pi <- readSTRef idxRef; writeSTRef idxRef (S pi)
            whenST (pi < meta.pLen) $ do
              isCand <- testBitST env.candBorrow (meta.pOff + pi)
              whenST isCand (insertST pSlotTbl pid pi >> writeSTRef hasCand True))
          anyC <- readSTRef hasCand
          whenST anyC $ forEachST meta.fg.nodes (checkSrcUses env meta pSlotTbl))))
    whileFuelST (S totP) $ do
      mDep <- popSTVec env.clearWork
      case mDep of
        Nothing    => pure False
        Just depGs => do mTs <- lookupST env.clearDeps depGs; whenJustST mTs (\ts => forEachST ts (enqueueClear env)); pure True
    outFns <- newSTVec nFns; totCnt <- newSTRef (the Nat 0)
    forRangeST 0 nFns (\fi => do
      mMeta <- readSTVec env.fnMetas fi
      whenJustST mMeta (\meta => do (fg', c) <- applyBorrowToFn env.candBorrow meta; _ <- pushSTVec outFns fg'; modifySTRef totCnt (+ c)))
    fns' <- toListSTVec outFns; cnt <- readSTRef totCnt
    pure ({ fns := fns' } mod, cnt))
