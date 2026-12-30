-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Operand borrow/consume classification, loop loan stabilization,
||| cross-region extracted-field ownership promotion, and flat O(1) `Linear.ST`
||| worklist backward liveness fixpoint for Perceus.
module UOp.Pass.Perceus.Live

import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.Types
import UOp.Pass.Layout
import UOp.Pass.Graph
import UOp.Pass.STTables

%hide Prelude.(>>)
%default total

public export
anyInBitSetST : STSet (Id space) s -> List (Id space) -> ST s Bool
anyInBitSetST bs = anyListST (testBitST bs)

public export
clearDirtyBitsST : STSet (Id space) s -> STVec s (Id space) -> ST s ()
clearDirtyBitsST bs dirty = do
  n <- lenSTVec dirty
  forRangeST 0 n (\i => do mu <- readSTVec dirty i; whenJustST mu (clearBitST bs))
  clearSTVec dirty

export
discoverST : STSet (Id space) s -> STVec s (Id space) -> STVec s (Id space) -> Id space -> ST s ()
discoverST seen dirty pending u = do
  False <- testBitST seen u | True => pure ()
  setBitST seen u
  ignore (pushSTVec dirty u)
  ignore (pushSTVec pending u)

-- Flat O(1) per-function index (shared directly with Perceus RC & Reuse)

public export
record FnIndexST (0 s : Type) where
  constructor MkFnIndexST
  defs               : STMap UOpId s Definition
  rgnTbl             : STMap RegionId s RegionNode
  nodesByRgn         : STMap RegionId s (List UOpNode)
  scopeChildren      : STMap RegionId s (List RegionId)
  trackedNonIm       : STSet UOpId s
  baseOwnKind        : STMap UOpId s ValOwnKind
  baseViewContainers : STMap UOpId s (List UOpId)
  basePromotedLoads  : STSet UOpId s
  nodeCap            : Bound Definitions
  rgnCap             : Bound Regions
  rgnCount           : Nat
  hasTracked         : Bool
  loansPromoted      : STRef s Bool

public export
childBodyOf : UOpNode -> Maybe RegionId
childBodyOf nd = case nd.instr of
  InstArrayBuild _ bR => Just bR
  InstRange _ bR => Just bR
  InstReduce _ _ bR => Just bR
  _ => Nothing

export
resultAtST : STMap UOpId s Definition -> UOpId -> ST s (Maybe UOpNode)
resultAtST defs u = do
  Just (Result n) <- lookupST defs u | _ => pure Nothing
  pure (Just n)

-- A borrowed loop or join argument may outlive any one of the local
-- owners flowing into it. Follow views and actual-to-slot edges at
-- once. One unstable arrival changes the slot on *every* predecessor,
-- even when further repeats only permute the slots.
secureLoansST : LayoutTable -> FnIndexST s -> FnGraph -> ST s ()
secureLoansST layouts idx fg = whenST (any hasLoan fg.regions) $ do
  uses <- newSTNatMap idx.nodeCap
  ownSeeds <- newSTVec 16
  let own : UOpId -> ST s ()
      own u = ignore (pushSTVec ownSeeds u)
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
  seeds <- toListSTVec ownSeeds
  let promoteLoans : (UOpId -> ST s Bool) -> ST s ()
      promoteLoans isMoving = forEachST fg.regions (\r => whenST (hasLoan r) $ do
        args <- mapListST (promote isMoving r.rgnId) r.args
        insertST idx.rgnTbl r.rgnId ({ args := args } r))
  case !(visitOnceCheckedST idx.nodeCap seeds (\u => lookupNatMapOr uses u [])) of
    Left _ => promoteLoans (\_ => pure True)
    Right moving => promoteLoans (memberVisited moving)
  where
    hasLoan : RegionNode -> Bool
    hasLoan r = isLabelKind r.kind &&
                any (\a => a.argMode == Borrow && isTrackedLayoutTy a.argTy layouts) r.args

    promote : (UOpId -> ST s Bool) -> RegionId -> BlockArg -> ST s BlockArg
    promote isMoving r a = do
      Just VOBorrowed <- lookupST idx.baseOwnKind a.argId | _ => pure a
      True <- isMoving a.argId | False => pure a
      insertST idx.baseOwnKind a.argId VOOwned
      writeSTRef idx.loansPromoted True
      let owner = { argMode := Owned } a
      insertST idx.defs a.argId (Argument r owner)
      pure owner

public export
buildFnIndexST : LayoutTable -> FnGraph -> ST s (FnIndexST s)
buildFnIndexST layouts fg = do
  let nCap = definitionCapacity fg; rCap = regionCapacity fg
  let rCnt = length fg.regions
  defs <- newSTTable nCap
  rTbl <- newSTTable rCap; byRgn <- newSTTable rCap; sCh <- newSTTable rCap
  trkNI <- newSTBitSet nCap; hasTrkRef <- newSTRef False
  ok0 <- newSTTable nCap; vc0 <- newSTTable nCap; pr0 <- newSTBitSet nCap
  forEachST fg.nodes (\nd => do
    insertST defs nd.nodeId (Result nd)
    consNatMap byRgn nd.home nd
    whenST (isTrackedLayoutTy nd.ty layouts && not (isImmortalVal nd)) $ do
      setBitST trkNI nd.nodeId
      writeSTRef hasTrkRef True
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
      insertST defs arg.argId (Argument rn.rgnId arg)
      whenST (isTrackedLayoutTy arg.argTy layouts) $ do
        setBitST trkNI arg.argId
        writeSTRef hasTrkRef True
        insertST ok0 arg.argId (if arg.argMode == Borrow then VOBorrowed else VOOwned)))
  forEachST (reverse fg.regions) (\rn =>
    unlessST (isIsolatedKind rn.kind) $
      whenJustST rn.parent (\p => consNatMap sCh p rn.rgnId))
  hasTrk <- readSTRef hasTrkRef
  promotedRef <- newSTRef False
  let index = MkFnIndexST defs rTbl byRgn sCh trkNI ok0 vc0 pr0 nCap rCap rCnt hasTrk promotedRef
  whenST hasTrk (secureLoansST layouts index fg)
  pure index

homeOfST : FnIndexST s -> UOpId -> ST s (Maybe RegionId)
homeOfST idx u = map (map defHome) (lookupST idx.defs u)

-- Every tracked use is scheduled. Classify each operand occurrence once.

public export
record OperandRoles where
  constructor MkOperandRoles
  consumed, borrowed : List UOpId

classifyNodeOperandsST : (FnId -> Maybe (List BlockArg)) -> FnIndexST s ->
                         STVec s UOpId -> STVec s UOpId -> UOpNode -> ST s OperandRoles
classifyNodeOperandsST lookupCalleeArgs idx consVec borVec nd = do
  clearSTVec consVec; clearSTVec borVec
  case nd.instr of
    InstCon _ _ _       => addAll False nd.src
    InstReuse _ _ _     => case nd.src of (_ :: fs) => addAll False fs; [] => pure ()
    InstReset _         => case nd.src of
      cell :: projections => addRole False cell >> addAll True projections
      [] => pure ()
    InstDrop _          => addFirst False nd.src
    InstReturn          => addFirst False nd.src
    InstHole HoleFill   => case nd.src of (_ :: val :: _) => addRole False val; _ => pure ()
    InstExchange _ _    => case exchangeTransfer nd.src of
      Just (address, replacement) => addAll True address >> addRole False replacement
      Nothing => addAll True nd.src
    InstCall fn      => addCall fn
    InstTailCall fn  => addCall fn
    InstExtCall target => addByModes (Just (externalModes target (length nd.src)))
    InstJump targetR => do
      mTrn <- lookupST idx.rgnTbl targetR
      addByModes (map (ByArguments . (.args)) mTrn)
    _                => addAll True nd.src
  cs <- toListSTVec consVec; bs <- toListSTVec borVec
  pure (MkOperandRoles cs bs)
  where
    addRole : Bool -> UOpId -> ST s ()
    addRole isBorrow u = do
      isT <- testBitST idx.trackedNonIm u
      whenST isT (ignore (pushSTVec (if isBorrow then borVec else consVec) u))

    addAll : Bool -> List UOpId -> ST s ()
    addAll _ [] = pure ()
    addAll b (u :: us) = addRole b u >> addAll b us

    addFirst : Bool -> List UOpId -> ST s ()
    addFirst _ [] = pure ()
    addFirst b (u :: _) = addRole b u

    addByModes : Maybe OperandModes -> ST s ()
    addByModes Nothing = addAll False nd.src
    addByModes (Just modes) = foldOperandModes (\_, u, m => addRole (m == Borrow) u) () modes nd.src

    addCall : FnId -> ST s ()
    addCall fn = addByModes (map ByArguments (lookupCalleeArgs fn))

-- 3. Scope ancestors, field promotion, and O(1) worklist backward liveness

-- Include the isolating region and stop there (cycle-safe via caller-reused dirty-cleared trail).
anyAncestorST : FnIndexST s -> STSet RegionId s -> STVec s RegionId ->
                (RegionId -> ST s Bool) -> RegionId -> ST s Bool
anyAncestorST idx seen dirty visit start = do
  curRef <- newSTRef start
  hitRef <- newSTRef False
  whileFuelST (S idx.rgnCap.size) $ do
    r <- readSTRef curRef
    ifST (r.ordinal >= idx.rgnCap.size) (pure False) $ do
      vis <- testBitST seen r
      ifST vis (pure False) $ do
        setBitST seen r
        ignore (pushSTVec dirty r)
        Just rn <- lookupST idx.rgnTbl r | Nothing => pure False
        stop <- visit r
        ifST stop (writeSTRef hitRef True >> pure False) $ do
          case rn.parent of
            Nothing => pure False
            Just parent => ifST (isIsolatedKind rn.kind) (pure False) (writeSTRef curRef parent >> pure True)
  clearDirtyBitsST seen dirty
  readSTRef hitRef

public export
record PerceusScopeST (0 s : Type) where
  constructor MkPerceusScopeST
  scopeRgns          : List RegionId
  scopeSet           : STSet RegionId s
  promotedFieldOwned : STSet UOpId s
  rolesTbl           : STMap UOpId s OperandRoles
  liveInTbl          : STMap RegionId s (STSet UOpId s)

||| Promoted loads and promoted fields are unconditionally `VOOwned` with empty
||| view containers; all other nodes read immutable `idx.baseOwnKind` in O(1).
public export
scopeOwnKindST : FnIndexST s -> PerceusScopeST s -> UOpId -> ST s ValOwnKind
scopeOwnKindST idx sc u = do
  prom <- testBitST sc.promotedFieldOwned u
  ifST prom (pure VOOwned) (map (fromMaybe VOUnmanaged) (lookupST idx.baseOwnKind u))

scopeViewContainersST : FnIndexST s -> PerceusScopeST s -> UOpId -> ST s (List UOpId)
scopeViewContainersST idx sc u = do
  prom <- testBitST sc.promotedFieldOwned u
  ifST prom (pure []) (map (fromMaybe []) (lookupST idx.baseViewContainers u))

public export
scopeRolesST : PerceusScopeST s -> UOpId -> ST s OperandRoles
scopeRolesST sc u = map (fromMaybe (MkOperandRoles [] [])) (lookupST sc.rolesTbl u)

public export
scopeLiveInST : PerceusScopeST s -> RegionId -> ST s (Maybe (STSet UOpId s))
scopeLiveInST sc r = lookupST sc.liveInTbl r

-- The mark is itself the discovery set. A live bit stays set and a
-- last-use tag can only increase during one traversal. Every push thus
-- consumes a distinct tracked node, including through shared views.
data Marks : Type -> Type where
  Live : STSet UOpId s -> Marks s
  Needed : STSet UOpId s -> STVec s UOpId -> Marks s
  Last : STIdTable UOpId s Nat -> STVec s UOpId -> Nat -> Marks s

markContainersST : FnIndexST s -> PerceusScopeST s -> STVec s UOpId -> Marks s -> UOpId -> ST s ()
markContainersST idx sc pending marks u = do
  clearSTVec pending
  enqueue marks u
  whileFuelST idx.nodeCap.size $ do
    Just cur <- popSTVec pending | Nothing => pure False
    vcs <- scopeViewContainersST idx sc cur
    forEachST vcs (enqueue marks)
    pure True
  where
    enqueue : Marks s -> UOpId -> ST s ()
    enqueue dest v = do
      True <- testBitST idx.trackedNonIm v | False => pure ()
      case dest of
        Live seen => do
          False <- testBitST seen v | True => pure ()
          setBitST seen v
          ignore (pushSTVec pending v)
        Needed seen dirty => discoverST seen dirty pending v
        Last tags dirty tag => do
          prev <- fromMaybe 0 <$> readIdTable tags v
          whenST (prev < tag) $ do
            whenST (prev == 0) (ignore (pushSTVec dirty v))
            writeIdTable tags v tag
            ignore (pushSTVec pending v)

markLiveIntoST : FnIndexST s -> PerceusScopeST s -> STSet UOpId s -> STVec s UOpId -> UOpId -> ST s ()
markLiveIntoST idx sc live stk = markContainersST idx sc stk (Live live)

export
markLastNeedST : FnIndexST s -> PerceusScopeST s -> STVec s UOpId ->
                 STIdTable UOpId s Nat -> STVec s UOpId -> Nat -> UOpId -> ST s ()
markLastNeedST idx sc stk tags dirty tag = markContainersST idx sc stk (Last tags dirty tag)

export
markStmtNeedST : FnIndexST s -> PerceusScopeST s -> STVec s UOpId ->
                 STSet UOpId s -> STVec s UOpId -> UOpId -> ST s ()
markStmtNeedST idx sc stk seen dirty = markContainersST idx sc stk (Needed seen dirty)

markRolesIntoST : FnIndexST s -> PerceusScopeST s -> STSet UOpId s -> STVec s UOpId -> OperandRoles -> ST s ()
markRolesIntoST idx sc live stk roles =
  forEachST roles.consumed (markLiveIntoST idx sc live stk) >>
  forEachST roles.borrowed (markLiveIntoST idx sc live stk)

public export
unionChildMinusParamsIntoST : FnIndexST s -> PerceusScopeST s -> RegionId -> STSet UOpId s -> ST s ()
unionChildMinusParamsIntoST idx sc childR live = do
  inSc <- testBitST sc.scopeSet childR
  whenST inSc $ do
    mChildLive <- lookupST sc.liveInTbl childR
    whenJustST mChildLive (unionInPlaceST live)
    mCrn <- lookupST idx.rgnTbl childR
    whenJustST mCrn (\crn => forEachST crn.params (clearBitST live))

stepBackwardStmtIntoST : FnIndexST s -> PerceusScopeST s -> STSet UOpId s -> STVec s UOpId -> UOpId -> ST s ()
stepBackwardStmtIntoST idx sc live stk sid = do
  clearBitST live sid
  mSn <- resultAtST idx.defs sid
  whenJustST mSn (\sn => do
    whenJustST (childBodyOf sn) (\bR => unionChildMinusParamsIntoST idx sc bR live)
    roles <- scopeRolesST sc sid
    markRolesIntoST idx sc live stk roles)

public export
computeTermLiveIntoST : FnIndexST s -> PerceusScopeST s -> STSet UOpId s -> STVec s UOpId -> RegionNode -> ST s ()
computeTermLiveIntoST idx sc live stk rn = do
  clearAllST live
  mTn <- resultAtST idx.defs rn.term
  whenJustST mTn (\tn => do
    case tn.instr of
      InstSwitch arms defR => forEachST (switchTargets arms defR) unionRgn
      InstJump targetR => unionChildMinusParamsIntoST idx sc targetR live
      _ => pure ()
    roles <- scopeRolesST sc rn.term
    markRolesIntoST idx sc live stk roles)
  where
    unionRgn : RegionId -> ST s ()
    unionRgn r = do inSc <- testBitST sc.scopeSet r; whenST inSc (do mL <- lookupST sc.liveInTbl r; whenJustST mL (unionInPlaceST live))

discoverScopeRgnsST : FnIndexST s -> RegionId -> ST s (List RegionId, STSet RegionId s)
discoverScopeRgnsST idx rootR = do
  rgns <- collectSubtreeRegionsST idx.rgnCap idx.scopeChildren rootR
  seen <- newSTBitSet idx.rgnCap
  forEachST rgns (setBitST seen)
  pure (rgns, seen)

-- Precomputed per-scope region summaries & cross-region field promotion

reusableCon : UOpNode -> Maybe (Nat, Nat)
reusableCon nd = case nd.instr of
  InstCon sid ctor FreshCell => Just (sid, ctor)
  _ => Nothing

forTargetsST : UOpNode -> (RegionId -> ST s ()) -> ST s ()
forTargetsST nd visit = case nd.instr of
  InstJump t => visit t
  InstSwitch arms defR => forEachST (switchTargets arms defR) visit
  _ => whenJustST (childBodyOf nd) visit

dropLE : Nat -> List Nat -> List Nat
dropLE _ [] = []
dropLE bound (x :: xs) = if x <= bound then dropLE bound xs else x :: xs

promoteFieldsInScopeST : FnIndexST s -> List RegionId -> List RegionNode -> STSet RegionId s -> STSet UOpId s -> STSet UOpId s -> STSet UOpId s -> ST s ()
promoteFieldsInScopeST _ _ [] _ _ _ _ = pure ()
promoteFieldsInScopeST idx scopeRgns candidates scopeSet callMoves beyond promSet = do
  rgnHasCall <- newSTBitSet idx.rgnCap; rgnConSums <- newSTTable idx.rgnCap
  rebuilt <- newSTBitSet idx.nodeCap
  delivered <- newSTBitSet idx.nodeCap
  backing <- newSTTable idx.nodeCap
  -- The reverse and forward scans of a region are consecutive. One
  -- region stamp scopes each use without clearing a function-wide table.
  packaged <- newSTTable idx.nodeCap
  lastUse <- newSTTable idx.nodeCap
  useRgnsByVal <- newSTTable idx.nodeCap; rgnOutTgts <- newSTTable idx.rgnCap
  forEachST scopeRgns (\r => do
    mNodes <- lookupST idx.nodesByRgn r
    whenJustST mNodes (\rNodes => forEachST rNodes (\nd => do
      -- Reachability admits each forward target once, in any discovery order.
      forTargetsST nd (consNatMap rgnOutTgts r)
      whenST (nd.op == OpCall) (setBitST rgnHasCall nd.home)
      whenJustST (reusableCon nd) (\(sid, ctor) => do
        consNatMap rgnConSums nd.home sid
        -- A descendant rebuilding a record from its own fields can reuse
        -- that record even when the surrounding container has a different type.
        forEachST nd.src (\u => do
          Just candidate <- resultAtST idx.defs u | Nothing => pure ()
          let (ty, [v], InstField s c _) = viewNode candidate | _ => pure ()
          -- Packing a projected sum across a region boundary also
          -- requires its surviving siblings to outlive the parent.
          -- The target constructor need not rebuild the source type.
          case ty of
            TSum _ => whenST (candidate.home /= r) (setBitST delivered v)
            _ => pure ()
          whenST (s == sid && c == ctor) $ do
            Just home <- homeOfST idx v | Nothing => pure ()
            whenST (home /= r) (setBitST rebuilt v)))
      forEachST nd.src (\s => modifyST useRgnsByVal s (\cur =>
        case cur of Just (h :: t) => if h == nd.home then cur else Just (nd.home :: h :: t); _ => Just [nd.home])))))
  ancOfR <- newSTBitSet idx.rgnCap; fwdSet <- newSTBitSet idx.rgnCap
  loopSet <- newSTBitSet idx.rgnCap
  ancDirty <- newSTVec 8; fwdDirty <- newSTVec 16; loopVec <- newSTVec 8
  descSeen <- newSTBitSet idx.rgnCap; descDirty <- newSTVec 16; descWork <- newSTVec 16
  fwdWork <- newSTVec 16
  termSrcBS <- newSTBitSet idx.nodeCap; termSrcDirty <- newSTVec 8
  usedAfterLocal <- newSTTable idx.nodeCap
  walkSeen <- newSTBitSet idx.rgnCap; walkDirty <- newSTVec 8
  let markBit : STSet RegionId s -> STVec s RegionId -> RegionId -> ST s ()
      markBit bs dirty d = do
        False <- testBitST bs d | True => pure ()
        setBitST bs d
        ignore (pushSTVec dirty d)
  forEachST candidates (\rn => do
        let r = rn.rgnId
        _ <- anyAncestorST idx walkSeen walkDirty (\a => markBit ancOfR ancDirty a >> pure False) r
        -- Collect strict descendants using caller-reused dirty-cleared scratch.
        clearSTVec descWork
        descAcc <- newSTVec 8
        whenST (within idx.rgnCap r) (discoverST descSeen descDirty descWork r)
        _ <- whileFuelST (S idx.rgnCap.size) $ do
          Just cur <- popSTVec descWork | Nothing => pure False
          whenST (cur /= r) (ignore (pushSTVec descAcc cur) >> markBit fwdSet fwdDirty cur)
          cs <- lookupNatMapOr idx.scopeChildren cur []
          forEachST (reverse cs) (\c => whenST (within idx.rgnCap c) (discoverST descSeen descDirty descWork c))
          pure True
        clearDirtyBitsST descSeen descDirty
        descRgns <- toListSTVec descAcc
        let enqueueFwd : List RegionId -> ST s ()
            enqueueFwd ts = forEachST ts (\t => do
              inSc <- testBitST scopeSet t; inFwd <- testBitST fwdSet t
              whenST (inSc && t /= r && not inFwd) $ do
                mTrn <- lookupST idx.rgnTbl t
                whenJustST mTrn (\trn => do
                  isAnc <- testBitST ancOfR t
                  ifST (trn.kind == RgnLoop && isAnc)
                    (markBit loopSet loopVec t)
                    (markBit fwdSet fwdDirty t >> ignore (pushSTVec fwdWork t))))
        clearSTVec fwdWork
        forEachST (r :: descRgns) (\d => whenJustST !(lookupST rgnOutTgts d) enqueueFwd)
        _ <- whileFuelST (S idx.rgnCap.size) $ do
          Just cur <- popSTVec fwdWork | Nothing => pure False
          whenJustST !(lookupST rgnOutTgts cur) enqueueFwd
          pure True
        fwdOverflow <- map (> 0) (lenSTVec fwdWork)
        clearSTVec fwdWork
        backLoops <- toListSTVec loopVec
        descHasCall <- anyInBitSetST rgnHasCall descRgns
        -- Sum IDs belong to the whole module. Index only constructors
        -- seen here, with a descendant flag and ordered local positions.
        constructors <- newSTRef (the (SM.SortedMap Nat (Bool, List Nat)) SM.empty)
        forEachST descRgns $ \cr => do
          Just cs <- lookupST rgnConSums cr | Nothing => pure ()
          modifySTRef constructors (\m => foldl (\acc, k => SM.insert k (True, []) acc) m cs)
        let stmtLen = length rn.stmts
        let local : STMap UOpId s (RegionId, Nat) -> UOpId -> ST s (Maybe Nat)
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
              forEachST nd.src (\u => do
                Just candidate <- resultAtST idx.defs u | Nothing => pure ()
                let (TSum _, _, InstField _ _ _) = viewNode candidate | _ => pure ()
                Just [p] <- lookupST idx.baseViewContainers u | _ => pure ()
                -- Keep the earliest assembly after the final read of p.
                Nothing <- local lastUse p | Just _ => pure ()
                insertST packaged p (r,j))))
          writeSTRef jRef (minus j 1))
        mTn <- resultAtST idx.defs rn.term
        whenJustST mTn (\tn => forEachST tn.src (\u =>
          whenST (within idx.nodeCap u) $ do
            False <- testBitST termSrcBS u | True => pure ()
            setBitST termSrcBS u
            ignore (pushSTVec termSrcDirty u)))
        let usedBeyondLocal : UOpId -> ST s Bool
            usedBeyondLocal val = do
              let compute : ST s Bool
                  compute = do
                    ans <- case !(lookupST useRgnsByVal val) of
                      Nothing => pure False
                      Just uRgns => do
                        hitFwd <- anyInBitSetST fwdSet uRgns
                        ifST hitFwd (pure True) $
                          ifST (isNil backLoops) (pure False) $ do
                            home <- homeOfST idx val
                            case home of Nothing => pure False; Just h => checkBackLoops walkSeen walkDirty h uRgns backLoops
                    insertST usedAfterLocal val (r, ans)
                    pure ans
              case !(lookupST usedAfterLocal val) of
                Just (home, ans) => if home == r then pure ans else compute
                Nothing => compute
        let usedAtOrAfter : Nat -> UOpId -> ST s Bool
            usedAtOrAfter startIdx val = do
              False <- pure fwdOverflow | True => pure True
              mMaxJ <- local lastUse val
              ifST (maybe False (>= startIdx) mMaxJ) (pure True) $ do
                inTerm <- ifST (within idx.nodeCap val) (testBitST termSrcBS val) (pure False)
                ifST inTerm (pure True) (usedBeyondLocal val)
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
                    insertST backing fid owner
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
                          -- A nested projection must not be promoted while
                          -- its grandparent owner stays live across the call,
                          -- except an immutable leaf strictly after owner's
                          -- last use.
                          True <- pure (not direct) | False => pure True
                          ifST (immutableLeaf fnd.ty)
                            (do Just j <- local lastUse owner | Nothing => pure True
                                False <- testBitST callMoves owner | True => pure True
                                ifST (at < j) (usedAtOrAfter j fid) (pure True))
                            (map not (usedAtOrAfter at owner))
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
                    rebuild <- testBitST rebuilt fid
                    handoff <- testBitST delivered cid
                    pDesc <- ifST (descHasCall || dCon || rebuild || moves || handoff) (crosses stmtLen) (pure False)
                    whenST (pCon || pCall || pDesc || pSib) (setBitST promSet fid)
                _ => pure ()))
        clearDirtyBitsST termSrcBS termSrcDirty
        clearDirtyBitsST ancOfR ancDirty
        clearDirtyBitsST fwdSet fwdDirty
        clearDirtyBitsST loopSet loopVec)
  where
    checkBackLoops : STSet RegionId s -> STVec s RegionId -> RegionId -> List RegionId -> List RegionId -> ST s Bool
    checkBackLoops wSeen wDirty vHome uRgns = anyListST $ \lp => do
      let inside = anyAncestorST idx wSeen wDirty (\r => pure (r == lp))
      False <- inside vHome | True => pure False
      anyListST inside uRgns

-- Worklist backward liveness fixpoint (canonical STWorklist + monotone union)

computeLiveInFixpointST : FnIndexST s -> PerceusScopeST s -> STMap RegionId s (List RegionId) -> Nat -> ST s ()
computeLiveInFixpointST idx sc preds edgeCount = do
  wl <- newSTWorklist idx.rgnCap
  forEachST sc.scopeRgns (\r => do
    bs <- newSTBitSet idx.nodeCap; insertST sc.liveInTbl r bs; ignore (pushWorklist wl r))
  curLive <- newSTBitSet idx.nodeCap; markStk <- newSTVec 32
  -- Monotone backward bitset fixpoint over finite `|R| * |V|` state space:
  -- each wake-up after the initial pass requires at least one new live bit.
  whileFuelST (length sc.scopeRgns + edgeCount * idx.nodeCap.size) $ do
    Just r <- popWorklist wl | Nothing => pure False
    mRn <- lookupST idx.rgnTbl r
    whenJustST mRn (\rn => do
      computeTermLiveIntoST idx sc curLive markStk rn
      forEachST (reverse rn.stmts) (stepBackwardStmtIntoST idx sc curLive markStk)
      forEachST rn.params (clearBitST curLive)
      mLiveR <- lookupST sc.liveInTbl r
      whenJustST mLiveR (\liveR => do
        changed <- unionInPlaceChangedST liveR curLive
        whenST changed $
          whenJustST !(lookupST preds r) (\ps => forEachST ps (ignore . pushWorklist wl))))
    pure True

||| Full scope analysis in `Linear.ST`: scope discovery, `OpLoad` + cross-region
||| `OpField` ownership promotion, cached operand roles, and worklist liveness fixpoint.
public export
analyzePerceusScopeST : (FnId -> Maybe (List BlockArg)) -> FnIndexST s -> RegionId -> ST s (PerceusScopeST s)
analyzePerceusScopeST lookupCalleeArgs idx scopeRoot = do
  (scopeRgns, scopeSet) <- discoverScopeRgnsST idx scopeRoot
  promSet <- newSTBitSet idx.nodeCap; unionInPlaceST promSet idx.basePromotedLoads
  callMoves <- newSTBitSet idx.nodeCap
  beyond <- newSTBitSet idx.nodeCap
  packed <- newSTTable idx.nodeCap
  rolesTbl <- newSTTable idx.nodeCap
  preds <- newSTTable idx.rgnCap
  edges <- newSTRef (the Nat 0)
  consVec <- newSTVec 8; borVec <- newSTVec 8
  -- Collect promotion sites during operand classification. A projection
  -- can be promoted only once, and all regions still contribute uses.
  let classifyOne : Bool -> UOpId -> ST s Bool
      classifyOne found u = do
        case !(resultAtST idx.defs u) of
         Nothing => pure found
         Just nd => do
          forTargetsST nd $ \target => do
            True <- testBitST scopeSet target | False => pure ()
            consNatMap preds target nd.home
            modifySTRef edges S
          roles <- classifyNodeOperandsST lookupCalleeArgs idx consVec borVec nd
          whenST (nd.op == OpCall || nd.op == OpTailCall) (forEachST roles.consumed (setBitST callMoves))
          -- A constructor can take a record or rebuild it from fields.
          -- Observe a crossing only at a later constructor in this same
          -- block. Sibling arms cannot supply this evidence.
          case nd.instr of
            InstCon s c FreshCell => do
              forEachST roles.consumed $ \v => do
                Just [p] <- lookupST idx.baseViewContainers v | _ => pure ()
                Just r <- lookupST packed p | Nothing => pure ()
                whenST (r == nd.home) (setBitST beyond v)
              forEachST roles.consumed $ \v => do
                insertST packed v nd.home
                Just candidate <- resultAtST idx.defs v | Nothing => pure ()
                let (_, [p], InstField t k _) = viewNode candidate | _ => pure ()
                whenST (s == t && c == k) (insertST packed p nd.home)
            _ => pure ()
          insertST rolesTbl u roles
          let True = not found && nd.op == OpField && not (isStrictlyLinearTy nd.ty) | False => pure found
          False <- testBitST promSet u | True => pure False
          pure (!(lookupST idx.baseOwnKind u) == Just VOBorrowedView)
      classify : List RegionNode -> RegionId -> ST s (List RegionNode)
      classify acc r = do
        Just rn <- lookupST idx.rgnTbl r | Nothing => pure acc
        found <- foldListST classifyOne False rn.stmts
        _ <- classifyOne found rn.term
        pure (if found then rn :: acc else acc)
  candidates <- foldListST classify [] scopeRgns
  promoteFieldsInScopeST idx scopeRgns (reverse candidates) scopeSet callMoves beyond promSet
  liveInTbl <- newSTTable idx.rgnCap
  let sc = MkPerceusScopeST scopeRgns scopeSet promSet rolesTbl liveInTbl
  computeLiveInFixpointST idx sc preds !(readSTRef edges)
  pure sc
