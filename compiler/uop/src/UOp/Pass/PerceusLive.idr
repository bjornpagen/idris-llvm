-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Operand borrow/consume classification, loop loan stabilization,
||| cross-region extracted-field ownership promotion, and flat O(1) `Linear.ST`
||| worklist backward liveness fixpoint for Perceus.
module UOp.Pass.PerceusLive

import Data.Bits
import Data.List
import Data.Maybe
import Data.SortedMap as SM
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
import UOp.Pass.STTables

%hide Prelude.(>>)
%default total

-- Flat O(1) per-function index (shared directly with Perceus RC & Reuse)

public export
record FnIndexST (0 s : Type) where
  constructor MkFnIndexST
  defs               : STNatMap s Definition
  rgnTbl             : STTable s RegionNode
  nodesByRgn         : STTable s (List UOpNode)
  scopeChildren      : STTable s (List RegionId)
  trackedNonIm       : STBitSet s
  baseOwnKind        : STTable s ValOwnKind
  baseViewContainers : STTable s (List UOpId)
  basePromotedLoads  : STBitSet s
  nodeCap, rgnCap, rgnCount : Nat

public export
buildFnParamsMap : UIRModule -> StrMap (List (Ty, OwnershipMode))
buildFnParamsMap mod = go mod.fns smEmpty
  where
    go : List FnGraph -> StrMap (List (Ty, OwnershipMode)) -> StrMap (List (Ty, OwnershipMode))
    go [] acc = acc
    go (fg :: rest) acc = go rest (smInsert fg.fnName fg.params acc)

public export
childBodyOf : UOpNode -> Maybe RegionId
childBodyOf nd = case nd.instr of
  InstArrayBuild _ bR => Just bR
  InstRange _ bR => Just bR
  InstReduce _ bR => Just bR
  _ => Nothing

export
resultAtST : STNatMap s Definition -> UOpId -> ST s (Maybe UOpNode)
resultAtST defs u = do
  Just (Result n) <- lookupST defs u | _ => pure Nothing
  pure (Just n)

-- A borrowed loop or join argument may outlive any one of the local
-- owners flowing into it. Follow views and actual-to-slot edges at
-- once. One unstable arrival changes the slot on *every* predecessor,
-- even when further repeats only permute the slots.
secureLoansST : FnIndexST s -> FnGraph -> ST s ()
secureLoansST idx fg = whenST (any hasLoan fg.regions) $ do
  uses <- newSTNatMap idx.nodeCap
  moving <- newVisitWorklist idx.nodeCap
  let own : UOpId -> ST s ()
      own u = do _ <- pushWorklist moving u; pure ()
  forEachST fg.regions (\r => forEachST r.args (\a => do
    whenST (a.argMode /= Borrow) (own a.argId)))
  forEachST fg.nodes (\n => do
    tracked <- testBitST idx.trackedNonIm n.nodeId
    whenST tracked $ do
      roots <- lookupST idx.baseViewContainers n.nodeId
      case roots of
        Nothing => own n.nodeId
        Just ps => forEachST ps (\p => consNatMap uses p n.nodeId)
    let InstJump target = n.instr | _ => pure ()
    Just r <- lookupST idx.rgnTbl target | Nothing => pure ()
    forEachST (zip n.src r.args) (\(u, a) =>
      whenST (a.argMode == Borrow) (consNatMap uses u a.argId)))
  drainVisitOnce moving (\u => do
    children <- lookupNatMapOr uses u []
    pushAllWorklist moving children)
  forEachST fg.regions (\r => whenST (hasLoan r) $ do
    args <- mapListST (promote moving r.rgnId) r.args
    insertST idx.rgnTbl r.rgnId ({ args := args } r))
  where
    hasLoan : RegionNode -> Bool
    hasLoan r = isLabelKind r.kind &&
                any (\a => a.argMode == Borrow && isManagedTy a.argTy) r.args

    promote : STWorklist s VisitOnce -> RegionId -> BlockArg -> ST s BlockArg
    promote moving r a = do
      Just VOBorrowed <- lookupST idx.baseOwnKind a.argId | _ => pure a
      True <- isVisited moving a.argId | False => pure a
      insertST idx.baseOwnKind a.argId VOOwned
      let owner = { argMode := Owned } a
      insertST idx.defs a.argId (Argument r owner)
      pure owner

public export
buildFnIndexST : STTable s SumLayoutInfo -> FnGraph -> ST s (FnIndexST s)
buildFnIndexST sumTbl fg = do
  let nCap = definitionCapacity fg; rCap = regionCapacity fg
  let rCnt = length fg.regions
  defs <- definitionTableST fg
  rTbl <- newSTTable rCap; byRgn <- newSTTable rCap; sCh <- newSTTable rCap
  trkNI <- newSTBitSet nCap
  ok0 <- newSTTable nCap; vc0 <- newSTTable nCap; pr0 <- newSTBitSet nCap
  forEachST fg.nodes (\nd => do
    modifyST byRgn nd.home (\cur => Just (nd :: fromMaybe [] cur))
    isTrk <- isTrackedTyST sumTbl nd.ty
    whenST (isTrk && not (isImmortalVal nd)) $ do
      setBitST trkNI nd.nodeId
      -- Loads take a credit at execution. A projected value has no
      -- credit until retained, and instead owes every backing root.
      case loanParents nd of
        roots@(_ :: _) => do
          insertST ok0 nd.nodeId VOBorrowedView
          insertST vc0 nd.nodeId roots
        [] => case nd.op of
          OpReduce => insertST ok0 nd.nodeId VOBorrowedView
          OpFrameOp => insertST ok0 nd.nodeId VOBorrowedView
          OpLoad => ifST (isStrictlyLinearTy nd.ty)
            (insertST ok0 nd.nodeId VOBorrowedView)
            (insertST ok0 nd.nodeId VOOwned >> setBitST pr0 nd.nodeId)
          _ => insertST ok0 nd.nodeId VOOwned)
  forEachST fg.regions (\rn => do
    insertST rTbl rn.rgnId rn
    forEachST rn.args (\arg => do
      tracked <- isTrackedTyST sumTbl arg.argTy
      whenST tracked $ do
        setBitST trkNI arg.argId
        insertST ok0 arg.argId (if arg.argMode == Borrow then VOBorrowed else VOOwned)))
  forEachST (reverse fg.regions) (\rn =>
    unlessST (isIsolatedKind rn.kind) $
      whenJustST rn.parent (\p => modifyST sCh p (\cur => Just (rn.rgnId :: fromMaybe [] cur))))
  let index = MkFnIndexST defs rTbl byRgn sCh trkNI ok0 vc0 pr0 nCap rCap rCnt
  secureLoansST index fg
  pure index

homeOfST : FnIndexST s -> UOpId -> ST s (Maybe RegionId)
homeOfST idx u = map (map defHome) (lookupST idx.defs u)

-- Every tracked use is scheduled. Classify each operand occurrence once.

public export
record OperandRoles where
  constructor MkOperandRoles
  consumed, borrowed : List UOpId

classifyNodeOperandsST : StrMap (List (Ty, OwnershipMode)) -> FnIndexST s ->
                         STVec s UOpId -> STVec s UOpId -> UOpNode -> ST s OperandRoles
classifyNodeOperandsST fnParamsMap idx consVec borVec nd = do
  clearSTVec consVec; clearSTVec borVec
  case nd.instr of
    InstCon _ _ _       => addAll False nd.src
    InstMemoDelay _ _   => addAll False nd.src
    InstReuse _ _ _     => case nd.src of (_ :: fs) => addAll False fs; [] => pure ()
    InstReset _         => case nd.src of
      cell :: projections => addRole False cell >> addAll True projections
      [] => pure ()
    InstDrop _          => addFirst False nd.src
    InstReturn          => addFirst False nd.src
    InstMemoForce _     => addFirst True nd.src
    InstHole HoleFill   => case nd.src of (_ :: val :: _) => addRole False val; _ => pure ()
    InstExchange _ _    => case exchangeTransfer nd.src of
      Just (address, replacement) => addAll True address >> addRole False replacement
      Nothing => addAll True nd.src
    InstCall _ nm      => addCall nm
    InstTailCall _ nm  => addCall nm
    InstExtCall sid nm => addByModes (externalModes sid nm (length nd.src))
    InstJump targetR => do
      mTrn <- lookupST idx.rgnTbl targetR
      addByModes (map (BySignature . map argSpec . (.args)) mTrn)
    _                => addAll True nd.src
  cs <- toListSTVec consVec; bs <- toListSTVec borVec
  pure (MkOperandRoles cs bs)
  where
    addRole : Bool -> UOpId -> ST s ()
    addRole isBorrow u = do
      isT <- testBitST idx.trackedNonIm u
      whenST isT (do _ <- pushSTVec (if isBorrow then borVec else consVec) u; pure ())

    addAll : Bool -> List UOpId -> ST s ()
    addAll _ [] = pure ()
    addAll b (u :: us) = addRole b u >> addAll b us

    addFirst : Bool -> List UOpId -> ST s ()
    addFirst _ [] = pure ()
    addFirst b (u :: _) = addRole b u

    addByModes : Maybe OperandModes -> ST s ()
    addByModes Nothing = addAll False nd.src
    addByModes (Just modes) = foldOperandModes (\_, u, m => addRole (m == Borrow) u) () modes nd.src

    addCall : String -> ST s ()
    addCall nm = addByModes (map BySignature (smLookup nm fnParamsMap))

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
              ifST (isIsolatedKind rn.kind) (writeSTRef curRef Nothing >> pure False)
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
            ifST (isIsolatedKind rn.kind) (writeSTRef curRef Nothing >> pure False)
              (writeSTRef curRef rn.parent >> pure True)

hasScopeAncestorST : FnIndexST s -> RegionId -> RegionId -> ST s Bool
hasScopeAncestorST idx startR target =
  anyScopeAncestorST idx.rgnCount idx.rgnTbl startR True (\a => pure (a.rgnId == target))

public export
record PerceusScopeST (0 s : Type) where
  constructor MkPerceusScopeST
  scopeRgns          : List RegionId
  scopeSet           : STBitSet s
  promotedFieldOwned : STBitSet s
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
  whileFuelST idx.nodeCap $ do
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
  mSn <- resultAtST idx.defs sid
  whenJustST mSn (\sn => do
    whenJustST (childBodyOf sn) (\bR => unionChildMinusParamsIntoST idx sc bR live)
    roles <- scopeRolesST sc sid
    markRolesIntoST idx sc live stk roles)

public export
computeTermLiveIntoST : FnIndexST s -> PerceusScopeST s -> STBitSet s -> STVec s UOpId -> RegionNode -> ST s ()
computeTermLiveIntoST idx sc live stk rn = do
  clearAllST live
  mTn <- resultAtST idx.defs rn.term
  whenJustST mTn (\tn => do
    case tn.instr of
      InstSwitch arms defR => forEachST (switchEntries arms defR) (unionRgn . fst)
      InstJump targetR => unionChildMinusParamsIntoST idx sc targetR live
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

regionOutTargetsST : STNatMap s Definition -> RegionNode -> ST s (List RegionId)
regionOutTargetsST defs rn = do
  out <- newSTVec 8
  forEachST rn.stmts (\s => do mSn <- resultAtST defs s; whenJustST (mSn >>= childBodyOf) (\bR => do _ <- pushSTVec out bR; pure ()))
  mTn <- resultAtST defs rn.term
  whenJustST mTn (\tn => case tn.instr of
    InstJump tR => do _ <- pushSTVec out tR; pure ()
    InstSwitch arms defR => forEachST (switchEntries arms defR) (\(t, _) => do _ <- pushSTVec out t; pure ())
    _                               => pure ())
  toListSTVec out

dropLE : Nat -> List Nat -> List Nat
dropLE _ [] = []
dropLE bound (x :: xs) = if x <= bound then dropLE bound xs else x :: xs

promoteFieldsInScopeST : DropOrder -> FnIndexST s -> List RegionId -> STBitSet s -> STBitSet s -> STBitSet s -> STBitSet s -> ST s ()
promoteFieldsInScopeST order idx scopeRgns scopeSet callMoves beyond promSet = do
  rgnHasCall <- newSTBitSet idx.rgnCap; rgnConSums <- newSTTable idx.rgnCap
  rebuilt <- newSTBitSet idx.nodeCap
  backing <- newSTTable idx.nodeCap
  -- The reverse and forward scans of a region are consecutive. One
  -- region stamp scopes each use without clearing a function-wide table.
  packaged <- newSTTable idx.nodeCap
  lastUse <- newSTTable idx.nodeCap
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
          Just (MkUOpNode _ _ _ _ [v] (InstField s c _)) <- resultAtST idx.defs u | _ => pure ()
          whenST (s == sid && c == ctor) $ do
            Just home <- homeOfST idx v | Nothing => pure ()
            whenST (home /= r) (setBitST rebuilt v)))
      forEachST nd.src (\s => modifyST useRgnsByVal s (\cur =>
        case cur of Just (h :: t) => if h == nd.home then cur else Just (nd.home :: h :: t); _ => Just [nd.home]))))
    mRn <- lookupST idx.rgnTbl r
    whenJustST mRn (\rn => do tgts <- regionOutTargetsST idx.defs rn; insertST rgnOutTgts r tgts))
  ancOfR <- newSTBitSet idx.rgnCap; descSeen <- newSTBitSet idx.rgnCap; fwdSet <- newSTBitSet idx.rgnCap
  loopSet <- newSTBitSet idx.rgnCap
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
        -- Sum IDs belong to the whole module. Index only constructors
        -- seen here, with a descendant flag and ordered local positions.
        constructors <- newSTRef (the (SM.SortedMap Nat (Bool, List Nat)) SM.empty)
        forEachST descRgns $ \cr => do
          Just cs <- lookupST rgnConSums cr | Nothing => pure ()
          modifySTRef constructors (\m => foldl (\acc, k => SM.insert k (True, []) acc) m cs)
        let stmtLen = length rn.stmts
        let local : STTable s (RegionId, Nat) -> UOpId -> ST s (Maybe Nat)
            local table u = do
              Just (home, j) <- lookupST table u | Nothing => pure Nothing
              pure (if home == r then Just j else Nothing)
        callsRef <- newSTRef (the (List Nat) []); jRef <- newSTRef (minus stmtLen 1)
        forEachST (reverse rn.stmts) (\sid => do
          j <- readSTRef jRef; mNd <- resultAtST idx.defs sid
          whenJustST mNd (\nd => do
            forEachST nd.src (\u => do prev <- local lastUse u; whenST (isNothing prev) (insertST lastUse u (r,j)))
            whenST (nd.op == OpCall) (modifySTRef callsRef (j ::))
            whenJustST (reusableCon nd) (\(sumId, _) => do
              modifySTRef constructors $ \m =>
                let (below, js) = fromMaybe (False, []) (SM.lookup sumId m)
                in SM.insert sumId (below, j :: js) m
              case order of
                ObservableDrops => pure ()
                SilentDrops => forEachST nd.src (\u => do
                  Just (MkUOpNode _ _ (TSum _) _ _ (InstField _ _ _)) <- resultAtST idx.defs u | _ => pure ()
                  Just [p] <- lookupST idx.baseViewContainers u | _ => pure ()
                  -- Keep the earliest assembly after the final read of p.
                  Nothing <- local lastUse p | Just _ => pure ()
                  insertST packaged p (r,j))))
          writeSTRef jRef (minus j 1))
        mTn <- resultAtST idx.defs rn.term; let termSrc = maybe [] (.src) mTn
        let usedAtOrAfter : Nat -> UOpId -> ST s Bool
            usedAtOrAfter startIdx val = do
              mMaxJ <- local lastUse val
              ifST (maybe False (>= startIdx) mMaxJ || elem val termSrc) (pure True) $ do
                mUR <- lookupST useRgnsByVal val
                case mUR of
                  Nothing => pure False
                  Just uRgns => do
                    hitFwd <- anyInBitSetST fwdSet uRgns
                    ifST hitFwd (pure True) $
                      ifST (isNil backLoops) (pure False) $ do
                        home <- homeOfST idx val
                        case home of Nothing => pure False; Just h => checkBackLoops h uRgns backLoops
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
              mFnd <- resultAtST idx.defs fid
              parent <- lookupST idx.baseViewContainers fid
              whenJustST mFnd (\fnd => case (fnd.op, parent) of
                (OpField, Just [cid]) => unlessST (isStrictlyLinearTy fnd.ty) $ do
                  cidProm <- testBitST promSet cid
                  direct <- ifST cidProm (pure True) (do mc <- lookupST idx.baseOwnKind cid; pure (mc == Just VOOwned))
                  root <- ifST direct (pure (Just cid)) (lookupST backing cid)
                  whenJustST root $ \owner => do
                    -- A retained projection starts a new chain. Otherwise
                    -- keep its actual owner across immutable field reads.
                    case order of
                      SilentDrops => insertST backing fid owner
                      ObservableDrops => pure ()
                    mTy <- map (map defTy) (lookupST idx.defs cid)
                    (dCon, mFirstCon) <- case mTy of
                      Just (TSum sid) => do
                        m <- readSTRef constructors
                        let Just (below, js) = SM.lookup sid m | Nothing => pure (False, Nothing)
                        let rest = dropLE curIdx js
                        whenST (maybe False (<= curIdx) (head' js)) $
                          writeSTRef constructors (SM.insert sid (below, rest) m)
                        pure (below, head' rest)
                      _ => pure (False, Nothing)
                    let mFirstCall = case callsNext of (x :: _) => Just x; [] => Nothing
                    -- An immutable leaf can cross a move of its container
                    -- without interfering with any in-place descendants.
                    moves <- ifST (immutableLeaf fnd.ty)
                      (ifST !(testBitST beyond fid) (pure True) (testBitST callMoves cid))
                      (pure False)
                    let crosses : Nat -> ST s Bool
                        crosses at = do
                          True <- usedAtOrAfter at fid | False => pure False
                          False <- pure moves | True => pure True
                          False <- usedAtOrAfter at cid | True => pure False
                          -- The immediate projection can die before a
                          -- call while its owner is still demanded later
                          -- in this block, strictly after every leaf use.
                          True <- pure (not direct && immutableLeaf fnd.ty) | False => pure True
                          Just j <- local lastUse owner | Nothing => pure True
                          False <- testBitST callMoves owner | True => pure True
                          ifST (at < j) (usedAtOrAfter j fid) (pure True)
                    let outlives : Nat -> Nat -> ST s Bool
                        outlives start end = do
                          used <- usedAtOrAfter end fid
                          ifST used (map not (usedAtOrAfter start cid)) (pure False)
                    pCon <- case mFirstCon of
                      Nothing => pure False
                      Just fc => outlives fc fc
                    -- The first constructor taking a sibling may have a
                    -- different result type. Reserve this leaf only when
                    -- it survives the transfer and its owner does not.
                    pSib <- case !(local packaged cid) of
                      Just fc => ifST (curIdx < fc) (outlives fc (S fc)) (pure False)
                      Nothing => pure False
                    pCall <- case mFirstCall of
                      Nothing => pure False
                      Just fcl => do hit <- crosses fcl; ifST hit (pure True) (crosses (S fcl))
                    -- Promoting a child may release its container and siblings earlier.
                    rebuild <- case order of
                      SilentDrops => testBitST rebuilt fid
                      ObservableDrops => pure False
                    pDesc <- ifST (descHasCall || dCon || rebuild || moves) (crosses stmtLen) (pure False)
                    whenST (pCon || pCall || pDesc || pSib) (setBitST promSet fid)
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
          (do mSn <- resultAtST idx.defs s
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
  edges <- newSTRef (the Nat 0)
  forEachST sc.scopeRgns (\r => do
    bs <- newSTBitSet idx.nodeCap; insertST sc.liveInTbl r bs; setBitST inQueue r; _ <- pushSTVec workVec r
    mRn <- lookupST idx.rgnTbl r
    whenJustST mRn (\rn => do
      let addPred : RegionId -> ST s ()
          addPred succ = do
            inSc <- testBitST sc.scopeSet succ
            whenST inSc $ do
              consNatMap preds succ r
              modifySTRef edges S
      forEachST rn.stmts (\sid => do mSn <- resultAtST idx.defs sid; whenJustST (mSn >>= childBodyOf) addPred)
      mTn <- resultAtST idx.defs rn.term
      whenJustST mTn (\tn => case tn.instr of
        InstSwitch arms defR => forEachST (switchEntries arms defR) (addPred . fst)
        InstJump targetR => addPred targetR
        _                               => pure ())))
  curLive <- newSTBitSet idx.nodeCap; markStk <- newSTVec 32
  -- A pop spends either the initial region visit or a new live bit
  -- propagated along a predecessor edge. One bit can wake many edges.
  edgeCount <- readSTRef edges
  whileFuelST (length sc.scopeRgns + edgeCount * idx.nodeCap) $ do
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
  promSet <- newSTBitSet idx.nodeCap; unionInPlaceST promSet idx.basePromotedLoads
  callMoves <- newSTBitSet idx.nodeCap
  beyond <- newSTBitSet idx.nodeCap
  packed <- newSTTable idx.nodeCap
  rolesTbl <- newSTTable idx.nodeCap
  consVec <- newSTVec 8; borVec <- newSTVec 8
  let classifyOne : UOpId -> ST s ()
      classifyOne u = do
        mNd <- resultAtST idx.defs u
        whenJustST mNd (\nd => do
          roles <- classifyNodeOperandsST calls.modes idx consVec borVec nd
          whenST (nd.op == OpCall || nd.op == OpTailCall) (forEachST roles.consumed (setBitST callMoves))
          -- A constructor can take a record or rebuild it from fields.
          -- Observe a crossing only at a later constructor in this same
          -- block. Sibling arms cannot supply this evidence.
          case (calls.cleanup, nd.instr) of
            (SilentDrops, InstCon s c 0) => do
              forEachST roles.consumed $ \v => do
                Just [p] <- lookupST idx.baseViewContainers v | _ => pure ()
                Just r <- lookupST packed p | Nothing => pure ()
                whenST (r == nd.home) (setBitST beyond v)
              forEachST roles.consumed $ \v => do
                insertST packed v nd.home
                Just (MkUOpNode _ _ _ _ [p] (InstField t k _)) <- resultAtST idx.defs v | _ => pure ()
                whenST (s == t && c == k) (insertST packed p nd.home)
            _ => pure ()
          insertST rolesTbl u roles)
  forEachST scopeRgns (\r => do mRn <- lookupST idx.rgnTbl r; whenJustST mRn (\rn => forEachST rn.stmts classifyOne >> classifyOne rn.term))
  promoteFieldsInScopeST calls.cleanup idx scopeRgns scopeSet callMoves beyond promSet
  liveInTbl <- newSTTable idx.rgnCap
  let sc = MkPerceusScopeST scopeRgns scopeSet promSet rolesTbl liveInTbl
  computeLiveInFixpointST idx sc
  pure sc
