-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Floating heap-read anchoring, operand borrow/consume classification,
||| cross-region extracted-field ownership promotion, and flat O(1) `Linear.ST`
||| worklist backward liveness fixpoint for Perceus.
module UOp.Pass.PerceusLive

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
import UOp.Pass.Layout
import UOp.Pass.Borrow
import UOp.Pass.Demand

%hide Prelude.(>>)
%default total

-- Flat O(1) per-function index (shared directly with Perceus RC & Reuse)

public export
record FnIndexST (0 s : Type) where
  constructor MkFnIndexST
  nodeTbl            : STTable s UOpNode
  rgnTbl             : STTable s RegionNode
  nodesByRgn         : STTable s (List UOpNode)
  scopeChildren      : STTable s (List RegionId)
  trackedNodes       : STBitSet s
  trackedNonIm       : STBitSet s
  baseOwnKind        : STTable s ValOwnKind
  baseViewContainers : STTable s (List UOpId)
  basePromotedLoads  : STBitSet s
  nodeCap, rgnCap, sumCap, nodeCount, rgnCount : Nat

public export
buildFnParamsMap : UIRModule -> StrMap (List (Ty, OwnershipMode))
buildFnParamsMap mod = go mod.fns smEmpty
  where
    go : List FnGraph -> StrMap (List (Ty, OwnershipMode)) -> StrMap (List (Ty, OwnershipMode))
    go [] acc = acc
    go (fg :: rest) acc = go rest (smInsert fg.fnName fg.params acc)

public export
childBodyOf : UOpNode -> Maybe RegionId
childBodyOf nd = case (nd.op, nd.arg) of
  (OpArrayBuild, ArgArrayBuild _ bR) => Just bR
  (OpRange,      ArgRange _ bR)      => Just bR
  (OpReduce,     ArgReduce _ bR)     => Just bR
  _                                  => Nothing

classifyNodeKindST : STTable s SumLayoutInfo -> UOpNode -> ST s ValOwnKind
classifyNodeKindST sumTbl nd = do
  trk <- isTrackedTyST sumTbl nd.ty
  ifST (not trk || isImmortalVal nd) (pure VOUnmanaged) $
    pure $ case nd.op of
      OpParam      => case nd.arg of ArgParamSlot _ Borrow => VOBorrowed; _ => VOOwned
      OpCon        => VOOwned
      OpReuse      => VOOwned
      OpReset      => VOOwned
      OpAlloc      => VOOwned
      OpArrayBuild => VOOwned
      OpMemoDelay  => VOOwned
      OpMemoForce  => VOOwned
      OpExchange   => VOOwned
      OpCall       => VOOwned
      OpExtCall    => VOOwned
      OpApply      => VOOwned
      OpLambda     => VOOwned
      OpHole       => case nd.arg of ArgHole HoleTake => VOOwned; _ => VOUnmanaged
      OpCast       => case nd.ty of TBig => VOOwned; _ => VOBorrowedView
      OpField      => VOBorrowedView
      OpLoad       => VOBorrowedView
      OpArrayIndex => VOBorrowedView
      OpArrayView  => VOBorrowedView
      OpWhere      => VOBorrowedView
      OpGuard      => VOBorrowedView
      OpReduce     => VOBorrowedView
      OpFrameOp    => VOBorrowedView
      _            => VOUnmanaged

public export
buildFnIndexST : STTable s SumLayoutInfo -> Nat -> FnGraph -> ST s (FnIndexST s)
buildFnIndexST sumTbl sumCap fg = do
  let nCap = maxNodeCap fg.nodes 1; rCap = maxRgnCap fg.regions 1
  let nCnt = length fg.nodes;       rCnt = length fg.regions
  nTbl <- newSTTable nCap; rTbl <- newSTTable rCap; byRgn <- newSTTable rCap; sCh <- newSTTable rCap
  trk <- newSTBitSet nCap; trkNI <- newSTBitSet nCap
  ok0 <- newSTTable nCap; vc0 <- newSTTable nCap; pr0 <- newSTBitSet nCap
  forEachST fg.nodes (\nd => do
    insertST nTbl nd.nodeId nd
    modifyST byRgn nd.home (\cur => Just (nd :: fromMaybe [] cur))
    isTrk <- isTrackedTyST sumTbl nd.ty
    whenST isTrk $ do
      setBitST trk nd.nodeId
      unlessST (isImmortalVal nd) $ do
        setBitST trkNI nd.nodeId
        ifST (nd.op == OpLoad && not (isStrictlyLinearTy nd.ty))
          (insertST ok0 nd.nodeId VOOwned >> setBitST pr0 nd.nodeId)
          (do k <- classifyNodeKindST sumTbl nd
              case k of
                VOUnmanaged => pure ()
                VOBorrowedView => do
                  insertST ok0 nd.nodeId VOBorrowedView
                  let vcs = case (nd.op, nd.src) of
                              (OpField,      s :: _)    => [s]
                              (OpArrayIndex, s :: _)    => [s]
                              (OpArrayView,  s :: _)    => [s]
                              (OpGuard,      s :: _)    => [s]
                              (OpCast,       s :: _)    => [s]
                              (OpWhere,      [_, t, f]) => [t, f]
                              _                         => []
                  unlessST (isNil vcs) (insertST vc0 nd.nodeId vcs)
                _ => insertST ok0 nd.nodeId k))
  forEachST fg.regions (\rn => insertST rTbl rn.rgnId rn)
  forEachST (reverse fg.regions) (\rn =>
    unlessST (isIsolatedMemRegion rn.kind) $
      whenJustST rn.parent (\p => modifyST sCh p (\cur => Just (rn.rgnId :: fromMaybe [] cur))))
  pure (MkFnIndexST nTbl rTbl byRgn sCh trk trkNI ok0 vc0 pr0 nCap rCap sumCap nCnt rCnt)

-- 1. Floating heap-read & tracked-pure anchoring in flat Linear.ST

||| Anchor unscheduled heap-reading pure ops (`OpField`, `OpTag`, `OpArrayIndex`),
||| `TBig` casts, and pure ops with tracked operands into their home region's `stmts`
||| in causal order so Perceus drops containers only after every read completes.
public export
anchorFloatingHeapReadsST : STTable s SumLayoutInfo -> FnGraph -> ST s FnGraph
anchorFloatingHeapReadsST sumTbl fg =
  ifST (isNil fg.nodes || isNil fg.regions) (pure fg) $ do
    let nCap = maxNodeCap fg.nodes 1; rCap = maxRgnCap fg.regions 1; nCnt = length fg.nodes
    scheduled <- newSTBitSet nCap; nodeTbl <- newSTTable nCap; tracked <- newSTBitSet nCap
    allFloating <- newSTBitSet nCap; hasFloatRef <- newSTRef False
    forEachST fg.regions (\rn => forEachST rn.stmts (setBitST scheduled))
    forEachST fg.nodes (\nd => do
      insertST nodeTbl nd.nodeId nd
      trk <- isTrackedTyST sumTbl nd.ty
      whenST trk (setBitST tracked nd.nodeId))
    forEachST fg.nodes (\nd => do
      sched <- testBitST scheduled nd.nodeId
      unlessST sched $ do
        need <- ifST (nd.op == OpField || nd.op == OpTag || nd.op == OpArrayIndex || (nd.op == OpCast && nd.ty == TBig))
                  (pure True)
                  (ifST (opRole nd.op == RolePure && nd.op /= OpConst) (anyInBitSetST tracked nd.src) (pure False))
        whenST need (setBitST allFloating nd.nodeId >> writeSTRef hasFloatRef True))
    hasFloat <- readSTRef hasFloatRef
    ifST (not hasFloat) (pure fg) $ do
      fltByRgn <- newSTTable rCap
      forEachBitST allFloating (\fid => do
        mNd <- lookupST nodeTbl fid
        whenJustST mNd (\fnd => modifyST fltByRgn fnd.home (\cur => Just (fid :: fromMaybe [] cur))))
      vis <- newSTBitSet nCap; dirty <- newSTVec 16; stk <- newSTVec 16
      inRgn <- newSTBitSet nCap; posTbl <- newSTTable nCap; stmtsVec <- newSTVec 16
      posRef <- newSTRef (the Nat 0); outRgns <- newSTVec (length fg.regions)
      forEachST fg.regions (\rn => do
        mRaw <- lookupST fltByRgn rn.rgnId
        case mRaw of
          Nothing => do _ <- pushSTVec outRgns rn; pure ()
          Just rawRev => do
            clearSTVec stmtsVec; idxRef <- newSTRef (the Nat 0)
            forEachST rn.stmts (\s => do
              i <- readSTRef idxRef; writeSTRef idxRef (S i)
              _ <- pushSTVec stmtsVec s; insertST posTbl s i; setBitST inRgn s)
            forEachST (reverse rawRev) (\fid => do
              mFnd <- lookupST nodeTbl fid
              whenJustST mFnd (\fnd => do
                writeSTRef posRef 0; clearSTVec stk
                let add = discoverST vis dirty stk
                forEachST fnd.src add
                whileFuelST nCnt $ do
                  Just u <- popSTVec stk | Nothing => pure False
                  inR <- testBitST inRgn u
                  ifST inR
                    (do mIdx <- lookupST posTbl u
                        whenJustST mIdx (\i => modifySTRef posRef (\p => max p (S i))))
                    (do mSn <- lookupST nodeTbl u
                        whenJustST mSn (\sn => whenST (opRole sn.op == RolePure) $
                          forEachST sn.src add))
                  pure True
                clearDirtyBitsST vis dirty
                pos <- readSTRef posRef; len <- lenSTVec stmtsVec
                -- Carry the displaced statement forward and append only
                -- the last one. Publish each position after its slot changes.
                carry <- foldRangeST (min pos len) len (Just fid) (\pending, i =>
                  case pending of
                    Nothing => pure Nothing
                    Just u => do
                      old <- replaceSTVec stmtsVec i u
                      whenJustST old (\_ => insertST posTbl u i)
                      pure old)
                whenJustST carry (\u => do
                  dst <- pushSTVec stmtsVec u
                  insertST posTbl u dst
                  setBitST inRgn fid)))
            newStmts <- toListSTVec stmtsVec
            forEachST newStmts (clearBitST inRgn)
            _ <- pushSTVec outRgns ({ stmts := newStmts } rn); pure ())
      rgns' <- toListSTVec outRgns
      pure ({ regions := rgns' } fg)

-- 2. Operand borrow/consume classification (ZERO string comparisons for ExtSym!)

public export
record OperandRoles where
  constructor MkOperandRoles
  consumed, borrowed : List UOpId

collectFloatingPureDepsST : FnIndexST s -> STBitSet s -> STBitSet s -> STVec s UOpId ->
                            STVec s UOpId -> UOpId -> STVec s UOpId -> ST s ()
collectFloatingPureDepsST idx scheduled vis dirty stk rootVal borVec = do
  let add = discoverST vis dirty stk
  clearSTVec stk
  add rootVal
  whileFuelST idx.nodeCount $ do
    Just cur <- popSTVec stk | Nothing => pure False
    Just nd <- lookupST idx.nodeTbl cur | Nothing => pure True
    isSch <- testBitST scheduled cur
    unlessST (nd.op == OpParam || isSch || opRole nd.op /= RolePure) $
      forEachST nd.src (\u => do
        isT <- testBitST idx.trackedNonIm u
        whenST isT (do _ <- pushSTVec borVec u; pure ())
        add u)
    pure True
  clearDirtyBitsST vis dirty

classifyNodeOperandsST : StrMap (List (Ty, OwnershipMode)) -> FnIndexST s -> STBitSet s ->
                         STBitSet s -> STVec s UOpId -> STVec s UOpId ->
                         STVec s UOpId -> STVec s UOpId -> UOpNode -> ST s OperandRoles
classifyNodeOperandsST fnParamsMap idx scheduled vis dirty stk consVec borVec nd = do
  clearSTVec consVec; clearSTVec borVec
  case nd.instr of
    InstCon _ _ _       => addAll False nd.src
    InstMemoDelay _ _   => addAll False nd.src
    InstReuse _ _ _     => case nd.src of (_ :: fs) => addAll False fs; [] => pure ()
    InstReset           => addFirst False nd.src
    InstDrop _          => addFirst False nd.src
    InstReturn          => addFirst False nd.src
    InstMemoForce m _   => addFirst (m /= MemoConsume) nd.src
    InstHole HoleFill   => case nd.src of (_ :: val :: _) => addRole False val; _ => pure ()
    InstExchange _ _    => case exchangeTransfer nd.src of
      Just (address, replacement) => addAll True address >> addRole False replacement
      Nothing => addAll True nd.src
    InstCall _ nm      => addCall nm
    InstTailCall _ nm  => addCall nm
    InstExtCall sid nm => addByModes (fromMaybe (BySignature []) (externalModes sid nm (length nd.src)))
    InstJump targetR => do
      mTrn <- lookupST idx.rgnTbl targetR
      addByModes (ByRegion (maybe [] (.params) mTrn))
    InstLoop _       => pure ()
    _                => addAll True nd.src
  cs <- toListSTVec consVec; bs <- toListSTVec borVec
  pure (MkOperandRoles cs bs)
  where
    addRole : Bool -> UOpId -> ST s ()
    addRole isBorrow u = do
      isT <- testBitST idx.trackedNonIm u
      whenST isT (do _ <- pushSTVec (if isBorrow then borVec else consVec) u; pure ())
      collectFloatingPureDepsST idx scheduled vis dirty stk u borVec

    addAll : Bool -> List UOpId -> ST s ()
    addAll _ [] = pure ()
    addAll b (u :: us) = addRole b u >> addAll b us

    addFirst : Bool -> List UOpId -> ST s ()
    addFirst _ [] = pure ()
    addFirst b (u :: _) = addRole b u

    addByModes : OperandModes -> ST s ()
    addByModes modes = foldOperandModes (lookupST idx.nodeTbl)
                          (\_, u, m => addRole (m == Borrow) u) () modes nd.src

    addCall : String -> ST s ()
    addCall nm = addByModes (BySignature (fromMaybe [] (smLookup nm fnParamsMap)))

-- 3. Scope ancestors, field promotion, and O(1) worklist backward liveness

public export
anyScopeAncestorST : Nat -> STTable s RegionNode -> RegionId -> Bool ->
                     (RegionNode -> ST s Bool) -> ST s Bool
anyScopeAncestorST rgnCount rgnTbl startR includeSelf pred = do
  curRef <- newSTRef (Just startR); firstRef <- newSTRef True; hitRef <- newSTRef False
  whileFuelST (S rgnCount) $ do
    mCur <- readSTRef curRef
    case mCur of
      Nothing => pure False
      Just cur => do
        mRn <- lookupST rgnTbl cur
        case mRn of
          Nothing => writeSTRef curRef Nothing >> pure False
          Just rn => do
            first <- readSTRef firstRef
            ok <- ifST (includeSelf || not first) (pred rn) (pure False)
            ifST ok (writeSTRef hitRef True >> pure False) $
              ifST (isIsolatedMemRegion rn.kind) (writeSTRef curRef Nothing >> pure False)
                (writeSTRef firstRef False >> writeSTRef curRef rn.parent >> pure True)
  readSTRef hitRef

scopeAncestorsIntoST : Nat -> STTable s RegionNode -> RegionId -> STBitSet s -> ST s ()
scopeAncestorsIntoST rgnCount rgnTbl startR out = do
  clearAllST out; curRef <- newSTRef (Just startR)
  whileFuelST (S rgnCount) $ do
    mCur <- readSTRef curRef
    case mCur of
      Nothing => pure False
      Just cur => do
        mRn <- lookupST rgnTbl cur
        case mRn of
          Nothing => writeSTRef curRef Nothing >> pure False
          Just rn => do
            setBitST out cur
            ifST (isIsolatedMemRegion rn.kind) (writeSTRef curRef Nothing >> pure False)
              (writeSTRef curRef rn.parent >> pure True)

hasScopeAncestorST : FnIndexST s -> RegionId -> RegionId -> ST s Bool
hasScopeAncestorST idx startR target =
  anyScopeAncestorST idx.rgnCount idx.rgnTbl startR True (\a => pure (a.rgnId == target))

public export
record PerceusScopeST (0 s : Type) where
  constructor MkPerceusScopeST
  scopeRoot          : RegionId
  scopeRgns          : List RegionId
  scopeSet           : STBitSet s
  promotedFieldOwned : STBitSet s
  scheduled          : STBitSet s
  rolesTbl           : STTable s OperandRoles
  liveInTbl          : STTable s (STBitSet s)

||| Promoted loads and promoted fields are unconditionally `VOOwned` with empty
||| view containers; all other nodes read immutable `idx.baseOwnKind` in O(1).
public export
scopeOwnKindST : FnIndexST s -> PerceusScopeST s -> UOpId -> ST s ValOwnKind
scopeOwnKindST idx sc u = do
  prom <- testBitST sc.promotedFieldOwned u
  ifST prom (pure VOOwned) (map (fromMaybe VOUnmanaged) (lookupST idx.baseOwnKind u))

public export
scopeViewContainersST : FnIndexST s -> PerceusScopeST s -> UOpId -> ST s (List UOpId)
scopeViewContainersST idx sc u = do
  prom <- testBitST sc.promotedFieldOwned u
  ifST prom (pure []) (map (fromMaybe []) (lookupST idx.baseViewContainers u))

public export
scopeRolesST : PerceusScopeST s -> UOpId -> ST s OperandRoles
scopeRolesST sc u = map (fromMaybe (MkOperandRoles [] [])) (lookupST sc.rolesTbl u)

public export
scopeLiveInST : PerceusScopeST s -> RegionId -> ST s (Maybe (STBitSet s))
scopeLiveInST sc r = lookupST sc.liveInTbl r

-- The mark is itself the discovery set. A live bit stays set and a
-- last-use tag can only increase during one traversal. Every push thus
-- consumes a distinct tracked node, including through shared views.
data Marks : Type -> Type where
  Live : STBitSet s -> Marks s
  Needed : STBitSet s -> STVec s Nat -> Marks s
  Last : STArray s n Nat -> STVec s Nat -> Nat -> Marks s

markContainersST : FnIndexST s -> PerceusScopeST s -> STVec s Nat -> Marks s -> Nat -> ST s ()
markContainersST idx sc pending marks u = do
  clearSTVec pending
  enqueue marks u
  whileFuelST idx.nodeCount $ do
    Just cur <- popSTVec pending | Nothing => pure False
    vcs <- scopeViewContainersST idx sc cur
    forEachST vcs (enqueue marks)
    pure True
  where
    enqueue : Marks s -> Nat -> ST s ()
    enqueue dest v = do
      k <- scopeOwnKindST idx sc v
      unlessST (k == VOUnmanaged) $ case dest of
        Live seen => do
          False <- testBitST seen v | True => pure ()
          setBitST seen v
          _ <- pushSTVec pending v
          pure ()
        Needed seen dirty => discoverST seen dirty pending v
        Last tags dirty tag => do
          prev <- fromMaybe 0 <$> readSTArrayNat tags v
          whenST (prev < tag) $ do
            whenST (prev == 0) (do _ <- pushSTVec dirty v; pure ())
            writeSTArrayNat tags v tag
            _ <- pushSTVec pending v
            pure ()

public export
markLiveIntoST : FnIndexST s -> PerceusScopeST s -> STBitSet s -> STVec s UOpId -> UOpId -> ST s ()
markLiveIntoST idx sc live stk = markContainersST idx sc stk (Live live)

export
markLastNeedST : FnIndexST s -> PerceusScopeST s -> STVec s Nat ->
                 STArray s n Nat -> STVec s Nat -> Nat -> Nat -> ST s ()
markLastNeedST idx sc stk tags dirty tag = markContainersST idx sc stk (Last tags dirty tag)

export
markStmtNeedST : FnIndexST s -> PerceusScopeST s -> STVec s Nat ->
                 STBitSet s -> STVec s Nat -> Nat -> ST s ()
markStmtNeedST idx sc stk seen dirty = markContainersST idx sc stk (Needed seen dirty)

public export
markRolesIntoST : FnIndexST s -> PerceusScopeST s -> STBitSet s -> STVec s UOpId -> OperandRoles -> ST s ()
markRolesIntoST idx sc live stk roles =
  forEachST roles.consumed (markLiveIntoST idx sc live stk) >>
  forEachST roles.borrowed (markLiveIntoST idx sc live stk)

public export
unionChildMinusParamsIntoST : FnIndexST s -> PerceusScopeST s -> RegionId -> STBitSet s -> ST s ()
unionChildMinusParamsIntoST idx sc childR live = do
  inSc <- testBitST sc.scopeSet childR
  whenST inSc $ do
    mChildLive <- lookupST sc.liveInTbl childR
    whenJustST mChildLive (unionInPlaceST live)
    mCrn <- lookupST idx.rgnTbl childR
    whenJustST mCrn (\crn => forEachST crn.params (clearBitST live))

public export
stepBackwardStmtIntoST : FnIndexST s -> PerceusScopeST s -> STBitSet s -> STVec s UOpId -> UOpId -> ST s ()
stepBackwardStmtIntoST idx sc live stk sid = do
  clearBitST live sid
  mSn <- lookupST idx.nodeTbl sid
  whenJustST mSn (\sn => do
    whenJustST (childBodyOf sn) (\bR => unionChildMinusParamsIntoST idx sc bR live)
    roles <- scopeRolesST sc sid
    markRolesIntoST idx sc live stk roles)

public export
computeTermLiveIntoST : FnIndexST s -> PerceusScopeST s -> STBitSet s -> STVec s UOpId -> RegionNode -> ST s ()
computeTermLiveIntoST idx sc live stk rn = do
  clearAllST live
  mTn <- lookupST idx.nodeTbl rn.term
  whenJustST mTn (\tn => do
    case (tn.op, tn.arg) of
      (OpSwitch, ArgSwitch arms defR) => forEachST (defR :: map Builtin.snd arms) unionRgn
      (OpWait,   ArgWait resR canR)   => unionRgn resR >> unionRgn canR
      (OpJump,   ArgJump targetR)     => unionChildMinusParamsIntoST idx sc targetR live
      _ => pure ()
    roles <- scopeRolesST sc rn.term
    markRolesIntoST idx sc live stk roles)
  where
    unionRgn : RegionId -> ST s ()
    unionRgn r = do inSc <- testBitST sc.scopeSet r; whenST inSc (do mL <- lookupST sc.liveInTbl r; whenJustST mL (unionInPlaceST live))

discoverScopeRgnsST : FnIndexST s -> RegionId -> ST s (List RegionId, STBitSet s)
discoverScopeRgnsST idx rootR = do
  seen <- newSTBitSet idx.rgnCap; stk <- newSTVec (min idx.rgnCap 32); out <- newSTVec (min idx.rgnCap 32)
  _ <- pushSTVec stk rootR
  whileFuelST (S idx.rgnCount) $ do
    mR <- popSTVec stk
    case mR of
      Nothing => pure False
      Just r => do
        vis <- testBitST seen r
        unlessST vis $ do
          setBitST seen r; _ <- pushSTVec out r
          mCh <- lookupST idx.scopeChildren r
          whenJustST mCh (\ch => forEachST (reverse ch) (\c => do _ <- pushSTVec stk c; pure ()))
        pure True
  rgns <- toListSTVec out
  pure (rgns, seen)

-- Precomputed per-scope region summaries & cross-region field promotion

reusableCon : UOpNode -> Maybe (Nat, Nat)
reusableCon nd = case nd.instr of
  InstCon sid ctor 0 => if isStaticCellFlag nd.flags then Nothing else Just (sid, ctor)
  _ => Nothing

regionOutTargetsST : STTable s UOpNode -> RegionNode -> ST s (List RegionId)
regionOutTargetsST nodeTbl rn = do
  out <- newSTVec 8
  forEachST rn.stmts (\s => do mSn <- lookupST nodeTbl s; whenJustST (mSn >>= childBodyOf) (\bR => do _ <- pushSTVec out bR; pure ()))
  mTn <- lookupST nodeTbl rn.term
  whenJustST mTn (\tn => case (tn.op, tn.arg) of
    (OpJump,   ArgJump tR)          => do _ <- pushSTVec out tR; pure ()
    (OpSwitch, ArgSwitch arms defR) => forEachST (defR :: map Builtin.snd arms) (\t => do _ <- pushSTVec out t; pure ())
    (OpWait,   ArgWait resR canR)   => do _ <- pushSTVec out resR; _ <- pushSTVec out canR; pure ()
    (OpLoop,   ArgRegion bR)        => do _ <- pushSTVec out bR; pure ()
    _                               => pure ())
  toListSTVec out

dropLE : Nat -> List Nat -> List Nat
dropLE _ [] = []
dropLE bound (x :: xs) = if x <= bound then dropLE bound xs else x :: xs

promoteFieldsInScopeST : DropOrder -> FnIndexST s -> List RegionId -> STBitSet s -> STBitSet s -> STBitSet s -> ST s ()
promoteFieldsInScopeST order idx scopeRgns scopeSet callMoves promSet = do
  rgnHasCall <- newSTBitSet idx.rgnCap; rgnConSums <- newSTTable idx.rgnCap
  rebuilt <- newSTBitSet idx.nodeCap
  useRgnsByVal <- newSTTable idx.nodeCap; rgnOutTgts <- newSTTable idx.rgnCap
  forEachST scopeRgns (\r => do
    mNodes <- lookupST idx.nodesByRgn r
    whenJustST mNodes (\rNodes => forEachST rNodes (\nd => do
      whenST (nd.op == OpCall) (setBitST rgnHasCall nd.home)
      whenJustST (reusableCon nd) (\(sid, ctor) => do
        modifyST rgnConSums nd.home (\cur => Just (sid :: fromMaybe [] cur))
        -- A descendant rebuilding a record from its own fields can reuse
        -- that record even when the surrounding container has a different type.
        forEachST nd.src (\u => do
          Just (MkUOpNode _ _ _ _ [v] (InstField s c _)) <- lookupST idx.nodeTbl u | _ => pure ()
          whenST (s == sid && c == ctor) $ do
            Just origin <- lookupST idx.nodeTbl v | Nothing => pure ()
            whenST (origin.home /= r) (setBitST rebuilt v)))
      forEachST nd.src (\s => modifyST useRgnsByVal s (\cur =>
        case cur of Just (h :: t) => if h == nd.home then cur else Just (nd.home :: h :: t); _ => Just [nd.home]))))
    mRn <- lookupST idx.rgnTbl r
    whenJustST mRn (\rn => do tgts <- regionOutTargetsST idx.nodeTbl rn; insertST rgnOutTgts r tgts))
  ancOfR <- newSTBitSet idx.rgnCap; descSeen <- newSTBitSet idx.rgnCap; fwdSet <- newSTBitSet idx.rgnCap
  loopSet <- newSTBitSet idx.rgnCap; descConSums <- newSTBitSet idx.sumCap
  rWork <- newSTVec 16; descVec <- newSTVec 16; loopVec <- newSTVec 8
  forEachST scopeRgns (\r => do
    mRn <- lookupST idx.rgnTbl r
    whenJustST mRn (\rn => do
      hasCand <- hasCandidateField rn.stmts
      whenST hasCand $ do
        scopeAncestorsIntoST idx.rgnCount idx.rgnTbl r ancOfR
        clearAllST descSeen; clearAllST fwdSet; clearAllST loopSet; clearSTVec rWork; clearSTVec descVec
        mInitCh <- lookupST idx.scopeChildren r
        whenJustST mInitCh (\ch => forEachST (reverse ch) (\c => do _ <- pushSTVec rWork c; pure ()))
        whileFuelST (S idx.rgnCount) $ do
          mCur <- popSTVec rWork
          case mCur of
            Nothing => pure False
            Just cur => do
              seen <- testBitST descSeen cur
              unlessST (cur == r || seen) $ do
                setBitST descSeen cur; setBitST fwdSet cur; _ <- pushSTVec descVec cur
                mCh <- lookupST idx.scopeChildren cur
                whenJustST mCh (\ch => forEachST (reverse ch) (\c => do _ <- pushSTVec rWork c; pure ()))
              pure True
        descRgns <- toListSTVec descVec
        let classifyTgts : List RegionId -> ST s ()
            classifyTgts ts = forEachST ts (\t => do
              inSc <- testBitST scopeSet t; inFwd <- testBitST fwdSet t
              whenST (inSc && t /= r && not inFwd) $ do
                mTrn <- lookupST idx.rgnTbl t
                whenJustST mTrn (\trn => do
                  isAnc <- testBitST ancOfR t
                  ifST (trn.kind == RgnLoop && isAnc) (setBitST loopSet t)
                    (setBitST fwdSet t >> (do _ <- pushSTVec rWork t; pure ()))))
        clearSTVec rWork; forEachST descRgns (\d => do _ <- pushSTVec rWork d; pure ())
        mInitTgts <- lookupST rgnOutTgts r; whenJustST mInitTgts classifyTgts
        whileFuelST (S idx.rgnCount) $ do
          mCur <- popSTVec rWork
          case mCur of Nothing => pure False; Just cur => do mT <- lookupST rgnOutTgts cur; whenJustST mT classifyTgts; pure True
        clearSTVec loopVec; forEachBitST loopSet (\lp => do _ <- pushSTVec loopVec lp; pure ())
        backLoops <- toListSTVec loopVec
        descHasCall <- anyInBitSetST rgnHasCall descRgns
        clearAllST descConSums
        forEachST descRgns (\cr => do mCs <- lookupST rgnConSums cr; whenJustST mCs (\cs => forEachST cs (setBitST descConSums)))
        let stmtLen = length rn.stmts
        lastUse <- newSTTable idx.nodeCap; consAsc <- newSTTable idx.sumCap
        callsRef <- newSTRef (the (List Nat) []); jRef <- newSTRef (minus stmtLen 1)
        forEachST (reverse rn.stmts) (\sid => do
          j <- readSTRef jRef; mNd <- lookupST idx.nodeTbl sid
          whenJustST mNd (\nd => do
            forEachST nd.src (\u => do prev <- lookupST lastUse u; whenST (isNothing prev) (insertST lastUse u j))
            whenST (nd.op == OpCall) (modifySTRef callsRef (j ::))
            whenJustST (reusableCon nd) (\(sumId, _) => modifyST consAsc sumId (\cur => Just (j :: fromMaybe [] cur))))
          writeSTRef jRef (minus j 1))
        mTn <- lookupST idx.nodeTbl rn.term; let termSrc = maybe [] (.src) mTn
        let usedAtOrAfter : Nat -> UOpId -> ST s Bool
            usedAtOrAfter startIdx val = do
              mMaxJ <- lookupST lastUse val
              ifST (maybe False (>= startIdx) mMaxJ || elem val termSrc) (pure True) $ do
                mUR <- lookupST useRgnsByVal val
                case mUR of
                  Nothing => pure False
                  Just uRgns => do
                    hitFwd <- anyInBitSetST fwdSet uRgns
                    ifST hitFwd (pure True) $
                      ifST (isNil backLoops) (pure False) $ do
                        mVnd <- lookupST idx.nodeTbl val
                        case mVnd of Nothing => pure False; Just vnd => checkBackLoops vnd.home uRgns backLoops
        curIdxRef <- newSTRef (the Nat 0)
        forEachST rn.stmts (\fid => do
          curIdx <- readSTRef curIdxRef; writeSTRef curIdxRef (S curIdx)
          callsCur <- readSTRef callsRef
          let callsNext = dropLE curIdx callsCur
          writeSTRef callsRef callsNext
          isProm <- testBitST promSet fid
          unlessST isProm $ do
            mOk <- lookupST idx.baseOwnKind fid
            whenST (mOk == Just VOBorrowedView) $ do
              mFnd <- lookupST idx.nodeTbl fid
              whenJustST mFnd (\fnd => case (fnd.op, fnd.src) of
                (OpField, cid :: _) => unlessST (isStrictlyLinearTy fnd.ty) $ do
                  cidProm <- testBitST promSet cid
                  cidOwn <- ifST cidProm (pure True) (do mc <- lookupST idx.baseOwnKind cid; pure (mc == Just VOOwned))
                  whenST cidOwn $ do
                    mCnd <- lookupST idx.nodeTbl cid
                    let cSum = case mCnd of Just cnd => (case cnd.ty of TSum s => Just s; _ => Nothing); Nothing => Nothing
                    mFirstCon <- case cSum of
                      Nothing => pure Nothing
                      Just sid => do
                        mList <- lookupST consAsc sid
                        let trimmed = dropLE curIdx (fromMaybe [] mList)
                        insertST consAsc sid trimmed
                        pure (case trimmed of (x :: _) => Just x; [] => Nothing)
                    let mFirstCall = case callsNext of (x :: _) => Just x; [] => Nothing
                    -- When a field outlives a call that takes its container,
                    -- retain the field itself so the container can move unshared.
                    moves <- ifST (immutableLeaf fnd.ty) (testBitST callMoves cid) (pure False)
                    let crosses : Nat -> ST s Bool
                        crosses at = do
                          live <- usedAtOrAfter at fid
                          ifST live (ifST moves (pure True) (map not (usedAtOrAfter at cid))) (pure False)
                    pCon <- case mFirstCon of
                      Nothing => pure False
                      Just fc => do fU <- usedAtOrAfter fc fid; ifST fU (map not (usedAtOrAfter fc cid)) (pure False)
                    pCall <- case mFirstCall of
                      Nothing => pure False
                      Just fcl => do hit <- crosses fcl; ifST hit (pure True) (crosses (S fcl))
                    dCon <- case cSum of Just sid => testBitST descConSums sid; Nothing => pure False
                    -- Promoting a child may release its container and siblings earlier.
                    rebuild <- case order of
                      SilentDrops => testBitST rebuilt fid
                      ObservableDrops => pure False
                    pDesc <- ifST (descHasCall || dCon || rebuild || moves) (crosses stmtLen) (pure False)
                    whenST (pCon || pCall || pDesc) (setBitST promSet fid)
                _ => pure ()))))
  where
    -- A scope-wide transfer in another arm cannot justify retaining a
    -- mutable child or a compound value with its own in-place descendants.
    immutableLeaf : Ty -> Bool
    immutableLeaf TBig = True
    immutableLeaf TStr = True
    immutableLeaf _ = False

    hasCandidateField : List UOpId -> ST s Bool
    hasCandidateField [] = pure False
    hasCandidateField (s :: ss) = do
      pr <- testBitST promSet s
      ifST pr (hasCandidateField ss) $ do
        mk <- lookupST idx.baseOwnKind s
        ifST (mk == Just VOBorrowedView)
          (do mSn <- lookupST idx.nodeTbl s
              case mSn of
                Just sn => ifST (sn.op == OpField && not (isStrictlyLinearTy sn.ty)) (pure True) (hasCandidateField ss)
                Nothing => hasCandidateField ss)
          (hasCandidateField ss)

    anyUseInLoop : List RegionId -> RegionId -> ST s Bool
    anyUseInLoop [] _ = pure False
    anyUseInLoop (cr :: crs) lp = do ok <- hasScopeAncestorST idx cr lp; ifST ok (pure True) (anyUseInLoop crs lp)

    checkBackLoops : RegionId -> List RegionId -> List RegionId -> ST s Bool
    checkBackLoops _ _ [] = pure False
    checkBackLoops vHome uRgns (lp :: lps) = do
      defIn <- hasScopeAncestorST idx vHome lp
      ifST defIn (checkBackLoops vHome uRgns lps) $ do
        uIn <- anyUseInLoop uRgns lp
        ifST uIn (pure True) (checkBackLoops vHome uRgns lps)

-- Worklist backward liveness fixpoint (O(1) monotone union + reverse-CFG wakeups)

computeLiveInFixpointST : FnIndexST s -> PerceusScopeST s -> ST s ()
computeLiveInFixpointST idx sc = do
  preds <- newSTTable idx.rgnCap; workVec <- newSTVec (max 4 (length sc.scopeRgns)); inQueue <- newSTBitSet idx.rgnCap
  forEachST sc.scopeRgns (\r => do
    bs <- newSTBitSet idx.nodeCap; insertST sc.liveInTbl r bs; setBitST inQueue r; _ <- pushSTVec workVec r
    mRn <- lookupST idx.rgnTbl r
    whenJustST mRn (\rn => do
      let addPred : RegionId -> ST s ()
          addPred succ = do inSc <- testBitST sc.scopeSet succ; whenST inSc (modifyST preds succ (\cur => Just (r :: fromMaybe [] cur)))
      forEachST rn.stmts (\sid => do mSn <- lookupST idx.nodeTbl sid; whenJustST (mSn >>= childBodyOf) addPred)
      mTn <- lookupST idx.nodeTbl rn.term
      whenJustST mTn (\tn => case (tn.op, tn.arg) of
        (OpSwitch, ArgSwitch arms defR) => forEachST (defR :: map Builtin.snd arms) addPred
        (OpWait,   ArgWait resR canR)   => addPred resR >> addPred canR
        (OpJump,   ArgJump targetR)     => addPred targetR
        _                               => pure ())))
  curLive <- newSTBitSet idx.nodeCap; markStk <- newSTVec 32
  whileFuelST (S (length sc.scopeRgns * S idx.nodeCount)) $ do
    mR <- popSTVec workVec
    case mR of
      Nothing => pure False
      Just r => do
        clearBitST inQueue r
        mRn <- lookupST idx.rgnTbl r
        whenJustST mRn (\rn => do
          computeTermLiveIntoST idx sc curLive markStk rn
          forEachST (reverse rn.stmts) (stepBackwardStmtIntoST idx sc curLive markStk)
          forEachST rn.params (clearBitST curLive)
          mLiveR <- lookupST sc.liveInTbl r
          whenJustST mLiveR (\liveR => do
            changed <- unionInPlaceChangedST liveR curLive
            whenST changed $ do
              mPs <- lookupST preds r
              whenJustST mPs (\ps => forEachST ps (\p => do
                q <- testBitST inQueue p; unlessST q (setBitST inQueue p >> (do _ <- pushSTVec workVec p; pure ()))))))
        pure True

public export
record CallFacts where
  constructor Calls
  modes : StrMap (List (Ty, OwnershipMode))
  cleanup : DropOrder

||| Full scope analysis in `Linear.ST`: scope discovery, `OpLoad` + cross-region
||| `OpField` ownership promotion, cached operand roles, and worklist liveness fixpoint.
public export
analyzePerceusScopeST : CallFacts -> FnIndexST s -> RegionId -> ST s (PerceusScopeST s)
analyzePerceusScopeST calls idx scopeRoot = do
  (scopeRgns, scopeSet) <- discoverScopeRgnsST idx scopeRoot
  scheduled <- newSTBitSet idx.nodeCap
  forEachST scopeRgns (\r => do mRn <- lookupST idx.rgnTbl r; whenJustST mRn (\rn => forEachST rn.stmts (setBitST scheduled)))
  promSet <- newSTBitSet idx.nodeCap; unionInPlaceST promSet idx.basePromotedLoads
  callMoves <- newSTBitSet idx.nodeCap
  rolesTbl <- newSTTable idx.nodeCap; vis <- newSTBitSet idx.nodeCap; dirty <- newSTVec 16
  stk <- newSTVec 16; consVec <- newSTVec 8; borVec <- newSTVec 8
  let classifyOne : UOpId -> ST s ()
      classifyOne u = do
        mNd <- lookupST idx.nodeTbl u
        whenJustST mNd (\nd => do
          roles <- classifyNodeOperandsST calls.modes idx scheduled vis dirty stk consVec borVec nd
          whenST (nd.op == OpCall || nd.op == OpTailCall) (forEachST roles.consumed (setBitST callMoves))
          insertST rolesTbl u roles)
  forEachST scopeRgns (\r => do mRn <- lookupST idx.rgnTbl r; whenJustST mRn (\rn => forEachST rn.stmts classifyOne >> classifyOne rn.term))
  promoteFieldsInScopeST calls.cleanup idx scopeRgns scopeSet callMoves promSet
  liveInTbl <- newSTTable idx.rgnCap
  let sc = MkPerceusScopeST scopeRoot scopeRgns scopeSet promSet scheduled rolesTbl liveInTbl
  computeLiveInFixpointST idx sc
  pure sc
