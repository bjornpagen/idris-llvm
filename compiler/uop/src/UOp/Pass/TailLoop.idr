-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Shared tail-pass primitives in flat O(1) `Linear.ST` (`STTables`):
||| `NF_MUST_TAIL` / `NF_TRMC_LOOP` flags, `STFnArena` mutable graph builder,
||| O(R) memoized region-chain bitsets, iterative Tarjan call-graph SCCs over
||| `STBitMatrix`/`STIdTable`/`STVec`, trailing-gap safety checks, state-loop
||| wrapping, and self-recursive `OpTailCall` -> `OpLoop` + `OpJump` promotion.
module UOp.Pass.TailLoop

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
import UOp.Pass.Borrow
import UOp.Pass.Layout
import UOp.Pass.STTables

%hide Prelude.(>>)
%default total

-- Canonical UOpNode bit flags matching `core/UOp/Types.h`

public export
nfMustTail : Bits16
nfMustTail = 2

public export
nfTrmcLoop : Bits16
nfTrmcLoop = 8

public export
hasFlag : Bits16 -> Bits16 -> Bool
hasFlag fl bit = (fl .&. bit) /= 0

-- Basic flat arena & list helpers (preserved for external callers)

public export
nextNodeIdT : FnGraph -> UOpId
nextNodeIdT fg = go 0 fg.nodes
  where
    go : Nat -> List UOpNode -> Nat
    go acc [] = acc
    go acc (n :: ns) = go (max acc (S n.nodeId)) ns

public export
nextRegionIdT : FnGraph -> RegionId
nextRegionIdT fg = go 0 fg.regions
  where
    go : Nat -> List RegionNode -> Nat
    go acc [] = acc
    go acc (r :: rs) = go (max acc (S r.rgnId)) rs

public export
appendFreshNode : Op -> Bits16 -> Ty -> RegionId -> List UOpId -> ArgPayload -> FnGraph -> (UOpId, FnGraph)
appendFreshNode op flags ty home srcs arg fg =
  let nid = nextNodeIdT fg
      nd  = MkUOpNode nid op flags ty home srcs arg
  in (nid, { nodes := fg.nodes ++ [nd] } fg)

public export
updateNodeT : UOpNode -> FnGraph -> FnGraph
updateNodeT nd fg = { nodes := go fg.nodes } fg
  where
    go : List UOpNode -> List UOpNode
    go [] = [nd]
    go (x :: xs) = if x.nodeId == nd.nodeId then nd :: xs else x :: go xs

public export
updateRegionT : RegionNode -> FnGraph -> FnGraph
updateRegionT rn fg = { regions := go fg.regions } fg
  where
    go : List RegionNode -> List RegionNode
    go [] = [rn]
    go (x :: xs) = if x.rgnId == rn.rgnId then rn :: xs else x :: go xs

public export
findStmtIdx : RegionNode -> UOpId -> Maybe Nat
findStmtIdx rn u = go 0 rn.stmts
  where
    go : Nat -> List UOpId -> Maybe Nat
    go _ [] = Nothing
    go idx (s :: ss) = if s == u then Just idx else go (S idx) ss

public export
removeAtIdx : Nat -> List a -> List a
removeAtIdx _ [] = []
removeAtIdx Z (_ :: xs) = xs
removeAtIdx (S k) (x :: xs) = x :: removeAtIdx k xs

public export
replaceAtIdx : Nat -> a -> List a -> List a
replaceAtIdx _ _ [] = []
replaceAtIdx Z v (_ :: xs) = v :: xs
replaceAtIdx (S k) v (x :: xs) = x :: replaceAtIdx k v xs

public export
insertAfterIdx : Nat -> a -> List a -> List a
insertAfterIdx _ v [] = [v]
insertAfterIdx Z v (x :: xs) = x :: v :: xs
insertAfterIdx (S k) v (x :: xs) = x :: insertAfterIdx k v xs

public export
dropPrefixN : Nat -> List a -> List a
dropPrefixN Z xs = xs
dropPrefixN _ [] = []
dropPrefixN (S k) (_ :: xs) = dropPrefixN k xs

public export
isValueSubRegionKind : RegionKind -> Bool
isValueSubRegionKind RgnLambda     = True
isValueSubRegionKind RgnMemo       = True
isValueSubRegionKind RgnArrayBody  = True
isValueSubRegionKind RgnRangeBody  = True
isValueSubRegionKind RgnReduceBody = True
isValueSubRegionKind RgnUpdateBody = True
isValueSubRegionKind _             = False

-- Tail-recursive ST list helpers (zero __fr)

public export
mapListST : (a -> ST s b) -> List a -> ST s (List b)
mapListST _ [] = pure []
mapListST f xs = do
  acc <- newSTRef (the (List b) [])
  forEachST xs (\x => do y <- f x; modifySTRef acc (y ::))
  rev <- readSTRef acc
  pure (reverse rev)

public export
filterListST : (a -> ST s Bool) -> List a -> ST s (List a)
filterListST _ [] = pure []
filterListST p xs = do
  acc <- newSTRef (the (List a) [])
  forEachST xs (\x => do keep <- p x; whenST keep (modifySTRef acc (x ::)))
  rev <- readSTRef acc
  pure (reverse rev)

-- Mutable O(1) FnGraph editor (`STFnArena`)

public export
record STFnArena (0 s : Type) where
  constructor MkSTFnArena
  fnName    : String
  paramsRef : STRef s (List (Ty, OwnershipMode))
  retTy     : Ty
  rootRef   : STRef s RegionId
  nodeMap   : STNatMap s UOpNode
  nodeOrder : STVec s UOpId
  rgnMap    : STNatMap s RegionNode
  rgnOrder  : STVec s RegionId
  nextNode  : STRef s UOpId
  nextRgn   : STRef s RegionId

public export
newEmptyFnArenaST : String -> Ty -> Nat -> Nat -> ST s (STFnArena s)
newEmptyFnArenaST name rTy initNCap initRCap = do
  pRef  <- newSTRef (the (List (Ty, OwnershipMode)) [])
  rtRef <- newSTRef (the RegionId 0)
  nMap  <- newSTNatMap (max 4 initNCap)
  nOrd  <- newSTVec (max 4 initNCap)
  rMap  <- newSTNatMap (max 4 initRCap)
  rOrd  <- newSTVec (max 4 initRCap)
  nxtN  <- newSTRef (the UOpId 0)
  nxtR  <- newSTRef (the RegionId 1)
  let root0 = MkRegionNode 0 Nothing RgnFnBody [] [] 0
  insertNatMap rMap 0 root0
  _ <- pushSTVec rOrd 0
  pure (MkSTFnArena name pRef rTy rtRef nMap nOrd rMap rOrd nxtN nxtR)

public export
loadFnArenaST : FnGraph -> ST s (STFnArena s)
loadFnArenaST fg = do
  let nCap = max 4 (nextNodeIdT fg)
  let rCap = max 4 (nextRegionIdT fg)
  pRef  <- newSTRef fg.params
  rtRef <- newSTRef fg.root
  nMap  <- newSTNatMap nCap
  nOrd  <- newSTVec (max 4 (length fg.nodes))
  rMap  <- newSTNatMap rCap
  rOrd  <- newSTVec (max 4 (length fg.regions))
  nxtN  <- newSTRef (nextNodeIdT fg)
  nxtR  <- newSTRef (nextRegionIdT fg)
  forEachST fg.nodes (\nd => do
    insertNatMap nMap nd.nodeId nd
    _ <- pushSTVec nOrd nd.nodeId
    pure ())
  forEachST fg.regions (\rn => do
    insertNatMap rMap rn.rgnId rn
    _ <- pushSTVec rOrd rn.rgnId
    pure ())
  pure (MkSTFnArena fg.fnName pRef fg.retTy rtRef nMap nOrd rMap rOrd nxtN nxtR)

public export
appendFreshNodeST : STFnArena s -> Op -> Bits16 -> Ty -> RegionId -> List UOpId -> ArgPayload -> ST s UOpId
appendFreshNodeST arena op flags ty home srcs arg = do
  nid <- readSTRef arena.nextNode
  writeSTRef arena.nextNode (S nid)
  insertNatMap arena.nodeMap nid (MkUOpNode nid op flags ty home srcs arg)
  _ <- pushSTVec arena.nodeOrder nid
  pure nid

public export
appendFreshRegionST : STFnArena s -> Maybe RegionId -> RegionKind -> List UOpId -> List UOpId -> UOpId -> ST s RegionId
appendFreshRegionST arena par kind params stmts term = do
  rid <- readSTRef arena.nextRgn
  writeSTRef arena.nextRgn (S rid)
  insertNatMap arena.rgnMap rid (MkRegionNode rid par kind params stmts term)
  _ <- pushSTVec arena.rgnOrder rid
  pure rid

public export
lookupNodeST : STFnArena s -> UOpId -> ST s (Maybe UOpNode)
lookupNodeST arena = lookupNatMap arena.nodeMap

public export
lookupRegionST : STFnArena s -> RegionId -> ST s (Maybe RegionNode)
lookupRegionST arena = lookupNatMap arena.rgnMap

public export
putNodeST : STFnArena s -> UOpNode -> ST s ()
putNodeST arena nd = do
  has <- containsNatMap arena.nodeMap nd.nodeId
  insertNatMap arena.nodeMap nd.nodeId nd
  unlessST has $ do
    _ <- pushSTVec arena.nodeOrder nd.nodeId
    nxt <- readSTRef arena.nextNode
    whenST (S nd.nodeId > nxt) (writeSTRef arena.nextNode (S nd.nodeId))

public export
putRegionST : STFnArena s -> RegionNode -> ST s ()
putRegionST arena rn = do
  has <- containsNatMap arena.rgnMap rn.rgnId
  insertNatMap arena.rgnMap rn.rgnId rn
  unlessST has $ do
    _ <- pushSTVec arena.rgnOrder rn.rgnId
    nxt <- readSTRef arena.nextRgn
    whenST (S rn.rgnId > nxt) (writeSTRef arena.nextRgn (S rn.rgnId))

public export
deleteNodeST : STFnArena s -> UOpId -> ST s ()
deleteNodeST arena = deleteNatMap arena.nodeMap

public export
deleteRegionST : STFnArena s -> RegionId -> ST s ()
deleteRegionST arena = deleteNatMap arena.rgnMap

public export
freezeFnArenaST : STFnArena s -> ST s FnGraph
freezeFnArenaST arena = do
  ps   <- readSTRef arena.paramsRef
  rt   <- readSTRef arena.rootRef
  nLen <- lenSTVec arena.nodeOrder
  nOut <- newSTVec nLen
  forRangeST 0 nLen (\i => do
    mUid <- readSTVec arena.nodeOrder i
    whenJustST mUid (\uid => do
      mNd <- lookupNatMap arena.nodeMap uid
      whenJustST mNd (\nd => do _ <- pushSTVec nOut nd; pure ())))
  rLen <- lenSTVec arena.rgnOrder
  rOut <- newSTVec rLen
  forRangeST 0 rLen (\i => do
    mRid <- readSTVec arena.rgnOrder i
    whenJustST mRid (\rid => do
      mRn <- lookupNatMap arena.rgnMap rid
      whenJustST mRn (\rn => do _ <- pushSTVec rOut rn; pure ())))
  nds  <- toListSTVec nOut
  rgns <- toListSTVec rOut
  pure (MkFnGraph arena.fnName ps arena.retTy rt nds rgns)

public export
compactFnArenaST : STFnArena s -> STBitSet s -> ST s FnGraph
compactFnArenaST arena removedBS = do
  ps    <- readSTRef arena.paramsRef
  rt    <- readSTRef arena.rootRef
  nCap  <- readSTRef arena.nextNode
  idMap <- newSTNatMap (max 4 nCap)
  nLen  <- lenSTVec arena.nodeOrder
  keptV <- newSTVec nLen
  idxR  <- newSTRef (the Nat 0)
  forRangeST 0 nLen (\i => do
    mUid <- readSTVec arena.nodeOrder i
    whenJustST mUid (\uid => do
      rem <- testBitST removedBS uid
      unlessST rem $ do
        mNd <- lookupNatMap arena.nodeMap uid
        whenJustST mNd (\nd => do
          newId <- readSTRef idxR
          writeSTRef idxR (S newId)
          insertNatMap idMap uid newId
          _ <- pushSTVec keptV nd
          pure ())))
  kLen <- lenSTVec keptV
  nOut <- newSTVec kLen
  forRangeST 0 kLen (\i => do
    mNd <- readSTVec keptV i
    whenJustST mNd (\nd => do
      nid' <- lookupNatMapOr idMap nd.nodeId nd.nodeId
      src' <- mapListST (\u => lookupNatMapOr idMap u u) nd.src
      _ <- pushSTVec nOut ({ nodeId := nid', src := src' } nd)
      pure ()))
  rLen <- lenSTVec arena.rgnOrder
  rOut <- newSTVec rLen
  forRangeST 0 rLen (\i => do
    mRid <- readSTVec arena.rgnOrder i
    whenJustST mRid (\rid => do
      mRn <- lookupNatMap arena.rgnMap rid
      whenJustST mRn (\rn => do
        ps' <- mapListST (\u => lookupNatMapOr idMap u u) rn.params
        ss0 <- filterListST (\u => do rm <- testBitST removedBS u; pure (not rm)) rn.stmts
        ss' <- mapListST (\u => lookupNatMapOr idMap u u) ss0
        t'  <- lookupNatMapOr idMap rn.term rn.term
        _ <- pushSTVec rOut ({ params := ps', stmts := ss', term := t' } rn)
        pure ())))
  nds  <- toListSTVec nOut
  rgns <- toListSTVec rOut
  pure (MkFnGraph arena.fnName ps arena.retTy rt nds rgns)

-- Unified O(R) memoized region-chain bitset evaluator

public export
data RgnStep = RgnStopFalse | RgnStopTrue | RgnFollowParent

||| Evaluate a parent-chain property across every region in strict O(R) using
||| a 4-state `STIdTable` (0=unseen, 1=false, 2=true, 3=visiting) and `STVec`.
public export
computeRgnPredSetST : STNatMap s RegionNode -> List RegionNode -> Nat ->
                      (RegionNode -> RgnStep) -> ST s (STBitSet s)
computeRgnPredSetST rgnMap rgns rCap stepFn = do
  let cap = max 1 rCap
  let rCnt = length rgns
  state <- newSTIdTable cap (the Nat 0)
  outBS <- newSTBitSet cap
  trail <- newSTVec (max 4 (min rCnt 32))
  curR  <- newSTRef (the (Maybe RegionId) Nothing)
  resR  <- newSTRef (the Nat 1)
  forEachST rgns (\rn0 => do
    st0 <- readIdTableOr state rn0.rgnId 0
    whenST (st0 == 0) $ do
      clearSTVec trail
      writeSTRef curR (Just rn0.rgnId)
      writeSTRef resR 1
      whileFuelST (S rCnt) $ do
        mc <- readSTRef curR
        case mc of
          Nothing => pure False
          Just cur => do
            st <- readIdTableOr state cur 0
            ifST (st == 1 || st == 2)
              (do writeSTRef resR st; pure False)
              (ifST (st == 3)
                (do writeSTRef resR 1; pure False)
                (do writeIdTable state cur 3
                    _ <- pushSTVec trail cur
                    mRn <- lookupNatMap rgnMap cur
                    case mRn of
                      Nothing => do writeSTRef resR 1; pure False
                      Just rn => case stepFn rn of
                        RgnStopFalse    => do writeSTRef resR 1; pure False
                        RgnStopTrue     => do writeSTRef resR 2; pure False
                        RgnFollowParent => case rn.parent of
                          Nothing => do writeSTRef resR 1; pure False
                          Just p  => do writeSTRef curR (Just p); pure True))
      ans <- readSTRef resR
      tLen <- lenSTVec trail
      forRangeST 0 tLen (\i => do
        mR <- readSTVec trail i
        whenJustST mR (\r => do
          writeIdTable state r ans
          whenST (ans == 2) (setBitST outBS r))))
  pure outBS

public export
computeFnRetRgnsST : STNatMap s RegionNode -> List RegionNode -> Nat -> ST s (STBitSet s)
computeFnRetRgnsST rgnMap rgns rCap =
  computeRgnPredSetST rgnMap rgns rCap (\rn =>
    if isValueSubRegionKind rn.kind then RgnStopFalse
    else case rn.parent of Nothing => RgnStopTrue; Just _ => RgnFollowParent)

public export
computeInLoopRgnsST : STNatMap s RegionNode -> List RegionNode -> Nat -> ST s (STBitSet s)
computeInLoopRgnsST rgnMap rgns rCap =
  computeRgnPredSetST rgnMap rgns rCap (\rn =>
    if rn.kind == RgnLoop then RgnStopTrue
    else case rn.parent of Nothing => RgnStopFalse; Just _ => RgnFollowParent)

public export
computeDescRgnsST : STNatMap s RegionNode -> List RegionNode -> Nat -> RegionId -> ST s (STBitSet s)
computeDescRgnsST rgnMap rgns rCap anc =
  computeRgnPredSetST rgnMap rgns rCap (\rn =>
    if rn.rgnId == anc then RgnStopTrue
    else case rn.parent of Nothing => RgnStopFalse; Just _ => RgnFollowParent)

||| True iff returning from `rgnId` returns from the enclosing function (not a
||| value-producing sub-region such as `RgnLambda`, `RgnMemo`, or `RgnRangeBody`).
public export
isFnReturningRegion : FnGraph -> RegionId -> Bool
isFnReturningRegion fg rgnId = runST (\s => do
  let rCap = max 1 (nextRegionIdT fg)
  rMap <- newSTNatMap {s} rCap
  forEachST fg.regions (\rn => insertNatMap rMap rn.rgnId rn)
  bs <- computeFnRetRgnsST rMap fg.regions rCap
  testBitST bs rgnId)

-- Exact O(N + E) use-count table & dense node compaction (preserving RegionIds)

public export
countNodeUsesTableST : Nat -> List UOpNode -> ST s (STIdTable s Nat)
countNodeUsesTableST nCap nodes = do
  tbl <- newSTIdTable (max 1 nCap) (the Nat 0)
  forEachST nodes (\nd => forEachST nd.src (\u => modifyIdTable tbl u S))
  pure tbl

public export
countNodeUses : FnGraph -> List (UOpId, Nat)
countNodeUses fg = runST (\s => do
  let nCap = max 1 (nextNodeIdT fg)
  tbl <- newSTNatMap {s} nCap
  forEachST fg.nodes (\nd =>
    forEachST nd.src (\u => modifyNatMap tbl u (\mc => Just (S (fromMaybe 0 mc)))))
  toListNatMap tbl)

public export
useCountOf : UOpId -> List (UOpId, Nat) -> Nat
useCountOf _ [] = 0
useCountOf u ((k, n) :: rest) = if u == k then n else useCountOf u rest

public export
compactRemovedNodes : List UOpId -> FnGraph -> FnGraph
compactRemovedNodes [] fg = fg
compactRemovedNodes removed fg = runST (\s => do
  arena <- loadFnArenaST {s} fg
  nCap  <- readSTRef arena.nextNode
  remBS <- newSTBitSet (max 1 nCap)
  forEachST removed (setBitST remBS)
  compactFnArenaST arena remBS)

-- Trailing-gap reordering safety checks (for TRMC & AccumLoop) in O(N + E)

isBorrowParamAt : Nat -> List (Ty, OwnershipMode) -> Bool
isBorrowParamAt _ [] = False
isBorrowParamAt Z ((_, Borrow) :: _) = True
isBorrowParamAt Z _ = False
isBorrowParamAt (S k) (_ :: ps) = isBorrowParamAt k ps

public export
collectUnsafeDropTargetsST : STNatMap s UOpNode -> Nat -> List (Ty, OwnershipMode) -> UOpNode -> ST s (STBitSet s)
collectUnsafeDropTargetsST nodeMap nCap fnParams callNd = do
  let cap = max 1 nCap
  unsafeBS <- newSTBitSet cap
  wl       <- newVisitWorklist cap
  idxRef   <- newSTRef (the Nat 0)
  forEachST callNd.src (\u => do
    idx <- readSTRef idxRef
    writeSTRef idxRef (S idx)
    setBitST unsafeBS u
    whenST (isBorrowParamAt idx fnParams) (do _ <- pushWorklist wl u; pure ()))
  drainVisitOnce wl (\cur => do
    mNd <- lookupNatMap nodeMap cur
    whenJustST mNd (\nd =>
      case (nd.op, nd.src) of
        (OpField,      s :: _)    => do setBitST unsafeBS s; _ <- pushWorklist wl s; pure ()
        (OpLoad,       s :: _)    => do setBitST unsafeBS s; _ <- pushWorklist wl s; pure ()
        (OpArrayIndex, s :: _)    => do setBitST unsafeBS s; _ <- pushWorklist wl s; pure ()
        (OpArrayView,  s :: _)    => do setBitST unsafeBS s; _ <- pushWorklist wl s; pure ()
        (OpGuard,      s :: _)    => do setBitST unsafeBS s; _ <- pushWorklist wl s; pure ()
        (OpWhere,      [_, t, f]) => do
          setBitST unsafeBS t; _ <- pushWorklist wl t
          setBitST unsafeBS f; _ <- pushWorklist wl f
          pure ()
        _ => pure ()))
  pure unsafeBS

public export
collectUnsafeDropTargets : FnGraph -> UOpNode -> List UOpId
collectUnsafeDropTargets fg callNd = runST (\s => do
  let nCap = max 1 (nextNodeIdT fg)
  nMap <- newSTNatMap {s} nCap
  forEachST fg.nodes (\nd => insertNatMap nMap nd.nodeId nd)
  bs <- collectUnsafeDropTargetsST nMap nCap fg.params callNd
  outRef <- newSTRef (the (List UOpId) [])
  forEachBitST bs (\u => modifySTRef outRef (u ::))
  readSTRef outRef)

public export
isSafeReorderedStmtST : Maybe UOpNode -> STBitSet s -> ST s Bool
isSafeReorderedStmtST Nothing _ = pure False
isSafeReorderedStmtST (Just mid) unsafeBS =
  ifST (not (opMayHaveEffect mid.op) || mid.op == OpDup || mid.op == OpCon || mid.op == OpReuse)
    (pure True)
    (case (mid.op, mid.src) of
       (OpDrop,  [x]) => do u <- testBitST unsafeBS x; pure (not u)
       (OpReset, [x]) => do u <- testBitST unsafeBS x; pure (not u)
       _              => pure False)

public export
isSafeReorderedStmt : Maybe UOpNode -> List UOpId -> Bool
isSafeReorderedStmt Nothing _ = False
isSafeReorderedStmt (Just mid) unsafeDrops =
  if not (opMayHaveEffect mid.op) || mid.op == OpDup || mid.op == OpCon || mid.op == OpReuse
    then True
    else case (mid.op, mid.src) of
      (OpDrop,  [x]) => not (elem x unsafeDrops)
      (OpReset, [x]) => not (elem x unsafeDrops)
      _              => False

public export
hasCleanTrailingGapST : STNatMap s UOpNode -> Nat -> List (Ty, OwnershipMode) ->
                        RegionNode -> Nat -> UOpId -> (UOpId -> Bool) -> ST s Bool
hasCleanTrailingGapST nodeMap nCap fnParams rn callStmtIdx callId skipPred = do
  mCall <- lookupNatMap nodeMap callId
  case mCall of
    Nothing => pure False
    Just callNd => do
      unsafeBS <- collectUnsafeDropTargetsST nodeMap nCap fnParams callNd
      let trailing = dropPrefixN (S callStmtIdx) rn.stmts
      okRef <- newSTRef True
      forEachST trailing (\sid => do
        ok <- readSTRef okRef
        whenST (ok && not (skipPred sid)) $ do
          mNd <- lookupNatMap nodeMap sid
          safe <- isSafeReorderedStmtST mNd unsafeBS
          unlessST safe (writeSTRef okRef False))
      readSTRef okRef

public export
hasCleanTrailingGap : FnGraph -> RegionNode -> Nat -> UOpId -> (UOpId -> Bool) -> Bool
hasCleanTrailingGap fg rn callStmtIdx callId skipPred = runST (\s => do
  let nCap = max 1 (nextNodeIdT fg)
  nMap <- newSTNatMap {s} nCap
  forEachST fg.nodes (\nd => insertNatMap nMap nd.nodeId nd)
  hasCleanTrailingGapST nMap nCap fg.params rn callStmtIdx callId skipPred)

public export
hasLoopBlockingOps : FnGraph -> Bool
hasLoopBlockingOps fg =
  any (\nd => hasFlag nd.flags nfTrmcLoop
           || nd.op == OpLoop || nd.op == OpJoin || nd.op == OpWait || nd.op == OpHole) fg.nodes

-- State-loop wrapping shared by TRMC & AccumLoop (in STFnArena)

public export
record StateLoopInfo where
  constructor MkStateLoopInfo
  newRootR    : RegionId
  loopR       : RegionId
  initStateId : UOpId
  loopStateId : UOpId

public export
wrapFnBodyInStateLoopST : STFnArena s -> Ty -> OwnershipMode -> Op -> ArgPayload -> Bool -> ST s StateLoopInfo
wrapFnBodyInStateLoopST arena stateTy stateMode initOp initArg addInitStmt = do
  loopR <- readSTRef arena.rootRef
  newRootR <- readSTRef arena.nextRgn
  writeSTRef arena.nextRgn (S newRootR)
  initStateId <- appendFreshNodeST arena initOp 0 stateTy newRootR [] initArg
  ps <- readSTRef arena.paramsRef
  entryParamsVec <- newSTVec (max 4 (length ps))
  idxRef <- newSTRef (the Nat 0)
  forEachST ps (\(ty, mode) => do
    idx <- readSTRef idxRef
    writeSTRef idxRef (S idx)
    pid <- appendFreshNodeST arena OpParam 0 ty newRootR [] (ArgParamSlot idx mode)
    _ <- pushSTVec entryParamsVec pid
    pure ())
  entryParams <- toListSTVec entryParamsVec
  let initArgs = initStateId :: entryParams
  loopOpId <- appendFreshNodeST arena OpLoop nfTrmcLoop TUnit newRootR initArgs (ArgRegion loopR)
  jumpId   <- appendFreshNodeST arena OpJump 0          TUnit newRootR initArgs (ArgJump loopR)
  let entryStmts = if addInitStmt then [initStateId, loopOpId] else [loopOpId]
  let entryRn = MkRegionNode newRootR Nothing RgnFnBody entryParams entryStmts jumpId
  loopStateId <- appendFreshNodeST arena OpParam 0 stateTy loopR [] (ArgParamSlot 0 stateMode)
  mLoopRn <- lookupRegionST arena loopR
  whenJustST mLoopRn (\loopRn => do
    sIdxRef <- newSTRef (the Nat 1)
    forEachST loopRn.params (\pid => do
      sIdx <- readSTRef sIdxRef
      writeSTRef sIdxRef (S sIdx)
      mPn <- lookupNodeST arena pid
      whenJustST mPn (\pn =>
        case pn.arg of
          ArgParamSlot _ m => putNodeST arena ({ arg := ArgParamSlot sIdx m } pn)
          _                => pure ()))
    putRegionST arena ({ parent := Just newRootR
                       , kind   := RgnLoop
                       , params := loopStateId :: loopRn.params } loopRn))
  insertNatMap arena.rgnMap newRootR entryRn
  _ <- pushSTVec arena.rgnOrder newRootR
  writeSTRef arena.rootRef newRootR
  pure (MkStateLoopInfo newRootR loopR initStateId loopStateId)

public export
wrapFnBodyInStateLoop : Ty -> OwnershipMode -> Op -> ArgPayload -> Bool -> FnGraph ->
                        (StateLoopInfo, FnGraph)
wrapFnBodyInStateLoop stateTy stateMode initOp initArg addInitStmt fg0 = runST (\s => do
  arena <- loadFnArenaST {s} fg0
  lp <- wrapFnBodyInStateLoopST arena stateTy stateMode initOp initArg addInitStmt
  fg1 <- freezeFnArenaST arena
  pure (lp, fg1))

public export
rewriteTermToJumpST : STFnArena s -> UOpId -> UOpId -> List UOpId -> RegionId -> ST s ()
rewriteTermToJumpST arena termId stateVal args loopR = do
  mTn <- lookupNodeST arena termId
  whenJustST mTn (\tn =>
    putNodeST arena ({ op := OpJump, ty := TUnit, flags := 0
                     , src := stateVal :: args, arg := ArgJump loopR } tn))

public export
rewriteTermToJump : UOpId -> UOpId -> List UOpId -> RegionId -> FnGraph -> FnGraph
rewriteTermToJump termId stateVal args loopR fg = runST (\s => do
  arena <- loadFnArenaST {s} fg
  rewriteTermToJumpST arena termId stateVal args loopR
  freezeFnArenaST arena)

public export
rewriteStateLoopExitsST : STFnArena s -> STBitSet s -> StateLoopInfo ->
                          (RegionId -> ST s Bool) ->
                          (RegionId -> UOpId -> Bool -> ST s UOpId) -> ST s ()
rewriteStateLoopExitsST arena fnRetBS lp skipRgn finishVal = do
  rLen <- lenSTVec arena.rgnOrder
  ps   <- readSTRef arena.paramsRef
  let paramLen = length ps
  forRangeST 0 rLen (\i => do
    mRid <- readSTVec arena.rgnOrder i
    whenJustST mRid (\rid => do
      skip <- ifST (rid == lp.newRootR) (pure True) $ do
        sk <- skipRgn rid
        ifST sk (pure True) (do fr <- testBitST fnRetBS rid; pure (not fr))
      unlessST skip $ do
        mRn <- lookupRegionST arena rid
        whenJustST mRn (\rn => do
          mTc <- lookupNodeST arena rn.term
          whenJustST mTc (\tc =>
            case (tc.op, tc.src, tc.arg) of
              (OpReturn, [v], _) => do
                resId <- finishVal rid v False
                mTn <- lookupNodeST arena rn.term
                whenJustST mTn (\tn => putNodeST arena ({ src := [resId] } tn))
              (OpTailCall, tcSrc, ArgCall cid nm) =>
                ifST (nm == arena.fnName && length tcSrc == paramLen)
                  (rewriteTermToJumpST arena rn.term lp.loopStateId tcSrc lp.loopR)
                  (do callId <- appendFreshNodeST arena OpCall 0 arena.retTy rid tcSrc (ArgCall cid nm)
                      mRn1 <- lookupRegionST arena rid
                      whenJustST mRn1 (\rn1 => putRegionST arena ({ stmts := rn1.stmts ++ [callId] } rn1))
                      resId <- finishVal rid callId True
                      putNodeST arena (MkUOpNode rn.term OpReturn 0 TUnit rid [resId] ArgNone))
              _ => pure ()))))

public export
rewriteStateLoopExits : StateLoopInfo -> (RegionId -> Bool) ->
                        (RegionId -> UOpId -> Bool -> FnGraph -> (UOpId, FnGraph)) ->
                        FnGraph -> FnGraph
rewriteStateLoopExits lp skipRgn finishVal fg0 =
  let rgnIds = map (.rgnId) fg0.regions
      rCap   = max 1 (nextRegionIdT fg0)
      fnRetList : List Bool = runST (\s => do
        rMap <- newSTNatMap {s} rCap
        forEachST fg0.regions (\rn => insertNatMap rMap rn.rgnId rn)
        bs <- computeFnRetRgnsST rMap fg0.regions rCap
        mapListST (testBitST bs) rgnIds)
  in foldl stepRgn fg0 (zip rgnIds fnRetList)
  where
    stepRgn : FnGraph -> (RegionId, Bool) -> FnGraph
    stepRgn fg (rid, isFnRet) =
      if rid == lp.newRootR || skipRgn rid || not isFnRet then fg
      else case lookupRegion rid fg.regions of
        Nothing => fg
        Just rn =>
          case lookupNode rn.term fg.nodes of
            Nothing => fg
            Just tc =>
              case (tc.op, tc.src, tc.arg) of
                (OpReturn, [v], _) =>
                  let (resId, fg1) = finishVal rid v False fg
                  in case lookupNode rn.term fg1.nodes of
                       Just tn => updateNodeT ({ src := [resId] } tn) fg1
                       Nothing => fg1
                (OpTailCall, tcSrc, ArgCall cid nm) =>
                  if nm == fg.fnName && length tcSrc == length fg.params
                    then rewriteTermToJump rn.term lp.loopStateId tcSrc lp.loopR fg
                    else
                      let (callId, fg1) = appendFreshNode OpCall 0 fg.retTy rid tcSrc (ArgCall cid nm) fg
                          fg2 = case lookupRegion rid fg1.regions of
                                  Just rn1 => updateRegionT ({ stmts := rn1.stmts ++ [callId] } rn1) fg1
                                  Nothing  => fg1
                          (resId, fg3) = finishVal rid callId True fg2
                          retNd = MkUOpNode rn.term OpReturn 0 TUnit rid [resId] ArgNone
                      in updateNodeT retNd fg3
                _ => fg

-- Interprocedural call-graph Iterative Tarjan SCC in Linear.ST (`STBitMatrix` + `STIdTable` + `STVec`)

gpuKernelFlagBit : Bits16
gpuKernelFlagBit = 4

public export
isGpuKernelFn : FnGraph -> Bool
isGpuKernelFn fg = any (\nd => hasFlag nd.flags gpuKernelFlagBit) fg.nodes

public export
record CallGraphInfo where
  constructor MkCallGraphInfo
  adj        : List (Nat, List Nat)
  nonTailAdj : List (Nat, List Nat)
  sccs       : List (List Nat)

public export
lookupNatAdj : Nat -> List (Nat, List Nat) -> List Nat
lookupNatAdj _ [] = []
lookupNatAdj k ((k', vs) :: rest) = if k == k' then vs else lookupNatAdj k rest

public export
record STCallGraph (0 s : Type) where
  constructor MkSTCallGraph
  nFns   : Nat
  adjTbl : STIdTable s (List Nat)
  ntTbl  : STIdTable s (List Nat)
  ntMat  : STBitMatrix s
  sccs   : List (List Nat)

buildNameIndexMap : Nat -> List FnGraph -> StrMap Nat -> StrMap Nat
buildNameIndexMap _ [] acc = acc
buildNameIndexMap i (fg :: rest) acc =
  let acc1 = case smLookup fg.fnName acc of Just _ => acc; Nothing => smInsert fg.fnName i acc
  in buildNameIndexMap (S i) rest acc1

||| O(F + E + N log F) interprocedural call graph and Iterative Tarjan SCC
||| decomposition backed by `STBitMatrix`, `STIdTable`, `STVec`, and `STBitSet`.
public export
computeCallGraphST : UIRModule -> ST s (STCallGraph s)
computeCallGraphST mod = do
  let nFns    = length mod.fns
  let nameMap = buildNameIndexMap 0 mod.fns smEmpty
  adjMat   <- newSTBitMatrix nFns nFns
  ntMat    <- newSTBitMatrix nFns nFns
  adjTbl   <- newSTIdTable nFns (the (List Nat) [])
  ntTbl    <- newSTIdTable nFns (the (List Nat) [])
  edgesRef <- newSTRef (the Nat 0)
  fnIdxRef <- newSTRef (the Nat 0)
  forEachST mod.fns (\fg => do
    u <- readSTRef fnIdxRef
    writeSTRef fnIdxRef (S u)
    unlessST (fg.fnName == "idris_main" || isGpuKernelFn fg) $ do
      let rCap = max 1 (nextRegionIdT fg)
      rMap <- newSTNatMap rCap
      forEachST fg.regions (\rn => insertNatMap rMap rn.rgnId rn)
      fnRetBS <- computeFnRetRgnsST rMap fg.regions rCap
      forEachST fg.nodes (\nd => do
        inRet <- testBitST fnRetBS nd.home
        whenST inRet $
          case (nd.op, nd.arg) of
            (OpCall, ArgCall _ nm) =>
              whenJustST (smLookup nm nameMap) (\v => do
                hasA <- testMatrixBit adjMat u v
                unlessST hasA $ do
                  setMatrixBit adjMat u v
                  modifyIdTable adjTbl u (v ::)
                  modifySTRef edgesRef S
                hasNt <- testMatrixBit ntMat u v
                unlessST hasNt $ do
                  setMatrixBit ntMat u v
                  modifyIdTable ntTbl u (v ::))
            (OpTailCall, ArgCall _ nm) =>
              whenJustST (smLookup nm nameMap) (\v => do
                hasA <- testMatrixBit adjMat u v
                unlessST hasA $ do
                  setMatrixBit adjMat u v
                  modifyIdTable adjTbl u (v ::)
                  modifySTRef edgesRef S)
            _ => pure ()))
  -- Iterative Tarjan SCC (1-based `disc`, 0 = unvisited)
  totalEdges <- readSTRef edgesRef
  let dfsFuel = S (2 * nFns + totalEdges + 1)
  disc      <- newSTIdTable nFns (the Nat 0)
  low       <- newSTIdTable nFns (the Nat 0)
  onStk     <- newSTBitSet nFns
  tarjanStk <- newSTVec (max 4 (min nFns 64))
  callStk   <- newSTVec (max 4 (min nFns 64))
  sccsVec   <- newSTVec (max 4 (min nFns 64))
  timerRef  <- newSTRef (the Nat 1)
  forRangeST 0 nFns (\start => do
    d0 <- readIdTableOr disc start 0
    whenST (d0 == 0) $ do
      t0 <- readSTRef timerRef
      writeSTRef timerRef (S t0)
      writeIdTable disc start t0
      writeIdTable low  start t0
      setBitST onStk start
      _ <- pushSTVec tarjanStk start
      ns0 <- readIdTableOr adjTbl start []
      _ <- pushSTVec callStk (start, ns0)
      whileFuelST dfsFuel $ do
        mTop <- popSTVec callStk
        case mTop of
          Nothing => pure False
          Just (u, []) => do
            du <- readIdTableOr disc u 0
            lu <- readIdTableOr low  u 0
            whenST (lu == du) $ do
              compRef <- newSTRef (the (List Nat) [])
              whileFuelST (S nFns) $ do
                mW <- popSTVec tarjanStk
                case mW of
                  Nothing => pure False
                  Just w  => do
                    clearBitST onStk w
                    modifySTRef compRef (w ::)
                    pure (w /= u)
              comp <- readSTRef compRef
              _ <- pushSTVec sccsVec comp
              pure ()
            mPar <- popSTVec callStk
            case mPar of
              Nothing => pure True
              Just (p, pRem) => do
                lp <- readIdTableOr low p 0
                whenST (lu < lp) (writeIdTable low p lu)
                _ <- pushSTVec callStk (p, pRem)
                pure True
          Just (u, v :: rest) => do
            _ <- pushSTVec callStk (u, rest)
            dv <- readIdTableOr disc v 0
            ifST (dv == 0)
              (do tv <- readSTRef timerRef
                  writeSTRef timerRef (S tv)
                  writeIdTable disc v tv
                  writeIdTable low  v tv
                  setBitST onStk v
                  _ <- pushSTVec tarjanStk v
                  nvs <- readIdTableOr adjTbl v []
                  _ <- pushSTVec callStk (v, nvs)
                  pure True)
              (do inS <- testBitST onStk v
                  whenST inS $ do
                    lu <- readIdTableOr low u 0
                    whenST (dv < lu) (writeIdTable low u dv)
                  pure True))
  sccs <- toListSTVec sccsVec
  pure (MkSTCallGraph nFns adjTbl ntTbl ntMat sccs)

||| O(1) for singleton SCCs via `STBitMatrix`, O(|scc| + intra-nt-edges) for
||| multi-function SCCs using a caller-owned scratch `STBitSet`.
public export
sccHasIntraNonTailST : STCallGraph s -> STBitSet s -> List Nat -> ST s Bool
sccHasIntraNonTailST cg _ [] = pure False
sccHasIntraNonTailST cg _ [u] = testMatrixBit cg.ntMat u u
sccHasIntraNonTailST cg scratchBS scc = do
  forEachST scc (setBitST scratchBS)
  hitRef <- newSTRef False
  forEachST scc (\u => do
    hit <- readSTRef hitRef
    unlessST hit $ do
      nts <- readIdTableOr cg.ntTbl u []
      forEachST nts (\v => do
        h2 <- readSTRef hitRef
        unlessST h2 $ do
          inScc <- testBitST scratchBS v
          whenST inScc (writeSTRef hitRef True)))
  forEachST scc (clearBitST scratchBS)
  readSTRef hitRef

public export
computeCallGraphSccs : UIRModule -> CallGraphInfo
computeCallGraphSccs mod = runST (\s => do
  cg <- computeCallGraphST {s} mod
  aRev  <- foldIdTable (\acc, i, vs => (i, vs) :: acc) (the (List (Nat, List Nat)) []) cg.adjTbl
  ntRev <- foldIdTable (\acc, i, vs => (i, vs) :: acc) (the (List (Nat, List Nat)) []) cg.ntTbl
  pure (MkCallGraphInfo (reverse aRev) (reverse ntRev) cg.sccs))

public export
sccHasIntraNonTail : CallGraphInfo -> List Nat -> Bool
sccHasIntraNonTail info scc =
  any (\u => any (\v => elem v scc) (lookupNatAdj u info.nonTailAdj)) scc

||| Names of functions belonging to a multi-function mutually recursive SCC
||| containing at least one intra-SCC non-tail call (matching `FrameCycles.cpp`).
public export
computeMultiFnSccNames : UIRModule -> List String
computeMultiFnSccNames mod = runST (\s => do
  cg <- computeCallGraphST {s} mod
  scratchBS <- newSTBitSet (max 1 cg.nFns)
  multiBS   <- newSTBitSet (max 1 cg.nFns)
  forEachST cg.sccs (\scc =>
    whenST (length scc > 1) $ do
      hasNt <- sccHasIntraNonTailST cg scratchBS scc
      whenST hasNt (forEachST scc (setBitST multiBS)))
  outRef <- newSTRef (the (List String) [])
  idxRef <- newSTRef (the Nat 0)
  forEachST mod.fns (\fg => do
    i <- readSTRef idxRef
    writeSTRef idxRef (S i)
    inM <- testBitST multiBS i
    whenST inM (modifySTRef outRef (fg.fnName ::)))
  rev <- readSTRef outRef
  pure (reverse rev))

public export
computeMultiFnSccSet : UIRModule -> StrMap ()
computeMultiFnSccSet mod = foldl (\m, nm => smInsert nm () m) smEmpty (computeMultiFnSccNames mod)

-- Pure self-recursive `OpTailCall` -> `OpLoop` + `OpJump` promotion

public export
lowerSelfTailLoopInFn : FnGraph -> Maybe FnGraph
lowerSelfTailLoopInFn fg0 =
  if isNil fg0.nodes || isNil fg0.regions || hasLoopBlockingOps fg0 then Nothing
  else runST (\s => do
    arena   <- loadFnArenaST {s} fg0
    rCap    <- readSTRef arena.nextRgn
    fnRetBS <- computeFnRetRgnsST arena.rgnMap fg0.regions rCap
    let paramLen = length fg0.params
    hasNonTailRef <- newSTRef False
    forEachST fg0.nodes (\nd => do
      bad <- readSTRef hasNonTailRef
      unlessST bad $
        case (nd.op, nd.arg) of
          (OpCall, ArgCall _ nm) =>
            whenST (nm == fg0.fnName) $ do
              fr <- testBitST fnRetBS nd.home
              whenST fr (writeSTRef hasNonTailRef True)
          _ => pure ())
    hasNonTail <- readSTRef hasNonTailRef
    ifST hasNonTail (pure Nothing) $ do
      selfTailVec <- newSTVec 8
      forEachST fg0.regions (\rn => do
        fr <- testBitST fnRetBS rn.rgnId
        whenST fr $ do
          mTn <- lookupNodeST arena rn.term
          whenJustST mTn (\tn =>
            case (tn.op, tn.arg) of
              (OpTailCall, ArgCall _ nm) =>
                whenST (nm == fg0.fnName && length tn.src == paramLen)
                  (do _ <- pushSTVec selfTailVec rn.rgnId; pure ())
              _ => pure ()))
      stCnt <- lenSTVec selfTailVec
      ifST (stCnt == 0) (pure Nothing) $ do
        loopR <- readSTRef arena.rootRef
        newRootR <- readSTRef arena.nextRgn
        writeSTRef arena.nextRgn (S newRootR)
        entryParamsVec <- newSTVec (max 4 paramLen)
        idxRef <- newSTRef (the Nat 0)
        forEachST fg0.params (\(ty, mode) => do
          idx <- readSTRef idxRef
          writeSTRef idxRef (S idx)
          pid <- appendFreshNodeST arena OpParam 0 ty newRootR [] (ArgParamSlot idx mode)
          _ <- pushSTVec entryParamsVec pid
          pure ())
        entryParams <- toListSTVec entryParamsVec
        loopOpId <- appendFreshNodeST arena OpLoop nfTrmcLoop TUnit newRootR entryParams (ArgRegion loopR)
        jumpId   <- appendFreshNodeST arena OpJump 0          TUnit newRootR entryParams (ArgJump loopR)
        let entryRn = MkRegionNode newRootR Nothing RgnFnBody entryParams [loopOpId] jumpId
        mLoopRn <- lookupRegionST arena loopR
        whenJustST mLoopRn (\loopRn =>
          putRegionST arena ({ parent := Just newRootR, kind := RgnLoop } loopRn))
        insertNatMap arena.rgnMap newRootR entryRn
        _ <- pushSTVec arena.rgnOrder newRootR
        writeSTRef arena.rootRef newRootR
        forRangeST 0 stCnt (\i => do
          mRid <- readSTVec selfTailVec i
          whenJustST mRid (\rid => do
            mRn <- lookupRegionST arena rid
            whenJustST mRn (\rn => do
              mTn <- lookupNodeST arena rn.term
              whenJustST mTn (\tn =>
                putNodeST arena ({ op := OpJump, ty := TUnit, flags := 0, arg := ArgJump loopR } tn)))))
        fgOut <- freezeFnArenaST arena
        pure (Just fgOut))
