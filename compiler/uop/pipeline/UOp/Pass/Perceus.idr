-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Exact Perceus DUP/DROP insertion, FBIP Reset+Reuse pairing (same-region and
||| cross-region switch-arm trees using target-exact 2-pass physical cell byte
||| sizes from `UOp.Pass.Layout`), uniqueness
||| promise verification, and linked memory planning on `Linear.ST`.
module UOp.Pass.Perceus

import Data.Bits
import Data.DPair
import Data.SortedMap as SM
import Data.SortedSet as SS
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Linear.ST
import UOp.Arena
import UOp.DisplayName
import UOp.Effects
import UOp.ExtSym
import UOp.Id.Numbered
import UOp.Literal
import UOp.Module
import UOp.Op
import UOp.Types
import UOp.Pass.Carrier
import UOp.Pass.Graph
import UOp.Pass.ExpandReuse
import UOp.Pass.Inline
import UOp.Pass.DirectResult.Owner
import UOp.Pass.Layout
import UOp.Pass.OptNotes
import UOp.Pass.Rewrite.Rules
import UOp.Pass.STTables
import UOp.Props
import UOp.Refusal
import public UOp.Pass.Borrow
import public UOp.Pass.Perceus.Live

%hide Prelude.(>>)
%hide UOp.Id.Numbered.fromInteger
%default total

public export
record MemoryStats where
  constructor MkMemoryStats
  borrowParams, dupsInserted, dropsInserted, resetsInserted, reusesPaired : Nat

public export
Show MemoryStats where
  show s = "MemoryStats{borrow=" ++ show s.borrowParams ++ ", dups=" ++ show s.dupsInserted
        ++ ", drops=" ++ show s.dropsInserted ++ ", resets=" ++ show s.resetsInserted
        ++ ", reuses=" ++ show s.reusesPaired ++ "}"

record MemCounters (0 s : Type) where
  constructor MkMemCounters
  dupsRef, dropsRef, resetsRef, reusesRef : STRef s Nat

-- A consumed occurrence can spend a local credit only once. A copy
-- requires either a reserved credit or a loan from the old environment.
data Payment : Bool -> Bool -> Type where
  Spend : Payment True False
  Copy : (0 needed : held = True -> keep = True) -> Payment held keep

pay : (held, keep : Bool) -> Payment held keep
pay True False = Spend
pay True True = Copy id
pay False _ = Copy (\Refl impossible)

intersectsST : STSet UOpId s -> STSet UOpId s -> ST s Bool
intersectsST a b = do
  hit <- newSTRef False
  forEachBitST a (\x => do h <- readSTRef hit; unlessST h (do m <- testBitST b x; whenST m (writeSTRef hit True)))
  readSTRef hit

record FnMutEnv (0 s : Type) where
  constructor MkFnMutEnv
  retTy             : Ty
  defs              : STMap UOpId s Definition
  rgnTbl            : STMap RegionId s RegionNode
  nextIdRef         : STRef s (Bound Definitions)
  rgnCount          : Nat
  rgnCap            : Bound Regions
  paramCtors        : List (UOpId, Nat)
  counters          : MemCounters s
  note              : OptSubject -> OptOutcome -> ST s ()

putResultST : FnMutEnv s -> UOpNode -> ST s ()
putResultST env n = insertST env.defs n.nodeId (Result n)

appendDropST : FnMutEnv s -> RegionId -> UOpId -> DropKind -> ST s UOpId
appendDropST env home val kind = do
  nid <- allotST env.nextIdRef
  putResultST env (mkStmtNode nid TUnit home [val] (InstDrop kind)).node
  modifySTRef env.counters.dropsRef S
  pure nid

emitDupST : FnMutEnv s -> RegionId -> UOpId -> STVec s UOpId -> ST s ()
emitDupST env home val outStmts = do
  ty <- map (map defTy) (lookupST env.defs val)
  whenJustST ty (\t => unlessST (isStrictlyLinearTy t) $ do
    nid <- allotST env.nextIdRef
    putResultST env (mkStmtNode nid TUnit home [val] InstDup).node
    modifySTRef env.counters.dupsRef S
    ignore (pushSTVec outStmts nid))

emitDropST : FnMutEnv s -> RegionId -> UOpId -> STVec s UOpId -> ST s ()
emitDropST env home val outStmts = do
  ty <- map (map defTy) (lookupST env.defs val)
  whenJustST ty (\t => do
    nid <- appendDropST env home val (dropKindForTy t)
    ignore (pushSTVec outStmts nid))

runPerceusForScopeST : CalleeModes -> FnIndexST s -> FnMutEnv s -> RegionId -> ST s ()
runPerceusForScopeST calls idx env scopeRoot = do
  sc <- analyzePerceusScopeST (\fn => calleeArgs fn calls) idx scopeRoot
  let nCap = idx.nodeCap
  ownedAtEntry <- newSTTable idx.rgnCap
  qVec <- newSTVec (max 4 (length sc.scopeRgns)); qHead <- newSTRef (the Nat 0)
  rootOwn <- newSTBitSet nCap
  insertST ownedAtEntry scopeRoot rootOwn
  ignore (pushSTVec qVec scopeRoot)
  -- One last-use table per scope replaces a bit set per statement.
  lastNeed <- newSTIdTable nCap (the Nat 0); lnDirty <- newSTVec 32; termLive <- newSTBitSet nCap
  markStk <- newSTVec 32; stmtNeed <- newSTBitSet nCap; needDirty <- newSTVec 16
  outStmts <- newSTVec 32; borAtTail <- newSTBitSet nCap; borDirty <- newSTVec 8
  branchLive <- newSTBitSet nCap
  let enqueueChild : RegionId -> Maybe (STSet UOpId s) -> Bool -> ST s ()
      enqueueChild childR mOwnedOut maskLive = do
        inSc <- testBitST sc.scopeSet childR
        whenST inSc $ do
          hasE <- containsST ownedAtEntry childR
          unlessST hasE $ do
            entry <- newSTBitSet nCap
            whenJustST mOwnedOut (unionInPlaceST entry)
            whenST maskLive $ do
              mCl <- scopeLiveInST sc childR
              case mCl of Just cl => intersectInPlaceST entry cl; Nothing => clearAllST entry
            insertST ownedAtEntry childR entry
            ignore (pushSTVec qVec childR)
  let setLastNeed : UOpId -> Nat -> ST s ()
      setLastNeed u tag = do
        prev <- map (fromMaybe 0) (readIdTable lastNeed u)
        whenST (tag > prev) $ do
          whenST (prev == 0) (ignore (pushSTVec lnDirty u))
          writeIdTable lastNeed u tag
  let markLastNeed = markLastNeedST idx sc markStk lastNeed lnDirty
  let dropDeadKeepMask : RegionId -> STSet UOpId s -> Maybe (STSet UOpId s) -> ST s ()
      dropDeadKeepMask r owned mKeep =
        forEachBitST owned (\v => do
          k <- case mKeep of Just km => testBitST km v; Nothing => pure False
          unlessST k (clearBitST owned v >> emitDropST env r v outStmts))
  let consumeWithPred : RegionId -> OperandRoles -> STSet UOpId s -> (UOpId -> ST s Bool) -> ST s ()
      consumeWithPred r roles owned keepPred =
        -- All copies execute before the call or jump. Only the local
        -- credit ledger changes while processing repeated actuals.
        forEachST roles.consumed (\u => do
          k <- scopeOwnKindST idx sc u
          case k of
            VOOwned => do
              held <- testBitST owned u
              keep <- keepPred u
              case pay held keep of
                Spend => clearBitST owned u
                Copy _ => emitDupST env r u outStmts
            VOBorrowed     => emitDupST env r u outStmts
            VOBorrowedView => emitDupST env r u outStmts
            VOUnmanaged    => pure ())
  let markNeedDirty = markStmtNeedST idx sc markStk stmtNeed needDirty
  let flushRegion : RegionId -> RegionNode -> ST s ()
      flushRegion r rn = do
        stmts' <- toListSTVec outStmts
        insertST env.rgnTbl r (insertBindings rn stmts')
  let childLiveInfo : RegionId -> ST s (Maybe (STSet UOpId s, List UOpId))
      childLiveInfo bR = do
        inSc <- testBitST sc.scopeSet bR
        ifST inSc
          (do mBl <- scopeLiveInST sc bR
              mBr <- lookupST env.rgnTbl bR
              pure (map (\bl => (bl, maybe [] (.params) mBr)) mBl))
          (pure Nothing)
  let emitBranchTerm : RegionId -> RegionNode -> STSet UOpId s -> List RegionId -> ST s ()
      emitBranchTerm r rn owned children = do
        clearAllST branchLive
        forEachST children (\cr => do
          inSc <- testBitST sc.scopeSet cr
          whenST inSc (do mL <- scopeLiveInST sc cr; whenJustST mL (unionInPlaceST branchLive)))
        dropDeadKeepMask r owned (Just branchLive)
        forEachST children (\cr => enqueueChild cr (Just owned) False)
        flushRegion r rn
  whileFuelST (S (length sc.scopeRgns)) $ do
    hd <- readSTRef qHead; qLen <- lenSTVec qVec
    ifST (hd >= qLen) (pure False) $ do
      writeSTRef qHead (S hd)
      mR <- readSTVec qVec hd
      whenJustST mR (\r => do
        mRn <- lookupST env.rgnTbl r
        whenJustST mRn (\rn => do
          clearSTVec outStmts
          let kLen = length rn.stmts
          computeTermLiveIntoST idx sc termLive markStk rn
          forEachBitST termLive (\u => setLastNeed u (S kLen))
          jRef <- newSTRef kLen
          forEachST (reverse rn.stmts) (\sid => do
            j1 <- readSTRef jRef; writeSTRef jRef (minus j1 1)
            mSn <- resultAtST env.defs sid
            whenJustST mSn (\sn => do
              whenJustST (childBodyOf sn) (\bR =>
                whenJustST !(childLiveInfo bR) (\(bl, bPs) => case bPs of
                  [] => forEachBitST bl (\u => setLastNeed u j1)
                  _  => let bSet = SS.fromList bPs in forEachBitST bl (\u => unlessST (SS.contains u bSet) (setLastNeed u j1))))
              roles <- scopeRolesST sc sid
              forEachST roles.consumed (markLastNeed j1)
              forEachST roles.borrowed (markLastNeed j1)))
          mOwn0 <- lookupST ownedAtEntry r
          owned <- case mOwn0 of Just o => pure o; Nothing => newSTBitSet nCap
          case rn.kind of
            RgnSwitchArm  => do mLi <- scopeLiveInST sc r; dropDeadKeepMask r owned mLi
            _             => pure ()
          forEachST rn.params (\p => do
            k <- scopeOwnKindST idx sc p
            whenST (k == VOOwned) $ do
              ln <- map (fromMaybe 0) (readIdTable lastNeed p)
              ifST (ln == 0) (emitDropST env r p outStmts) (setBitST owned p))
          idxRef <- newSTRef (the Nat 0)
          forEachST rn.stmts (\sid => do
            curIdx <- readSTRef idxRef; writeSTRef idxRef (S curIdx)
            let afterTag = S curIdx
            mSCopy <- resultAtST env.defs sid
            whenJustST mSCopy (\sCopy => do
              let mChildBody = childBodyOf sCopy
              whenJustST mChildBody (\bR => enqueueChild bR Nothing False)
              roles <- scopeRolesST sc sid
              -- An actual may borrow a field while another actual moves
              -- the container. Preserve the whole loan through the call.
              forEachST roles.borrowed markNeedDirty
              consumeWithPred r roles owned (\u => do
                pinned <- testBitST stmtNeed u
                ifST pinned (pure True) (map (\m => fromMaybe 0 m > afterTag) (readIdTable lastNeed u)))
              forEachST roles.consumed (\c => do
                s <- testBitST stmtNeed c
                unlessST s (setBitST stmtNeed c >> ignore (pushSTVec needDirty c)))
              mChildLiveInfo <- maybe (pure Nothing) childLiveInfo mChildBody
              forEachBitST owned (\v => do
                ln <- map (fromMaybe 0) (readIdTable lastNeed v)
                unlessST (ln > afterTag) $ do
                  inN <- testBitST stmtNeed v
                  unlessST inN $ do
                    inCh <- case mChildLiveInfo of
                              Nothing => pure False
                              Just (bl, bPs) => do b <- testBitST bl v; pure (b && not (elem v bPs))
                    unlessST inCh (clearBitST owned v >> emitDropST env r v outStmts))
              clearDirtyBitsST stmtNeed needDirty
              ignore (pushSTVec outStmts sid)
              kSid <- scopeOwnKindST idx sc sid
              whenST (kSid == VOOwned) $ do
                liveAft <- map (\m => fromMaybe 0 m > afterTag) (readIdTable lastNeed sid)
                isProm <- testBitST sc.promotedFieldOwned sid
                ifST isProm
                  (whenST liveAft (emitDupST env r sid outStmts >> setBitST owned sid))
                  (ifST (not liveAft) (emitDropST env r sid outStmts) (setBitST owned sid))
              forEachBitST owned (\v => do
                ln <- map (fromMaybe 0) (readIdTable lastNeed v)
                unlessST (ln > afterTag) (clearBitST owned v >> emitDropST env r v outStmts))))
          mTerm <- resultAtST env.defs rn.term
          whenJustST mTerm (\termCopy => do
            termRoles <- scopeRolesST sc rn.term
            case termCopy.instr of
              InstReturn => do
                consumeWithPred r termRoles owned (\_ => pure False)
                dropDeadKeepMask r owned Nothing
                flushRegion r rn
              InstTailCall nm place => do
                forEachST termRoles.borrowed (markStmtNeedST idx sc markStk borAtTail borDirty)
                demote <- intersectsST owned borAtTail
                consumeWithPred r termRoles owned (testBitST borAtTail)
                ifST demote
                  (do dropDeadKeepMask r owned (Just borAtTail)
                      putResultST env
                        (mkStmtNode termCopy.nodeId (fromMaybe env.retTy (calleeRetTy nm calls)) termCopy.home termCopy.src (InstCall nm place) {result = Refl}).node
                      ignore (pushSTVec outStmts rn.term)
                      retId <- allotST env.nextIdRef
                      putResultST env (mkTermNode retId r [rn.term] InstReturn).node
                      dropDeadKeepMask r owned Nothing
                      flushRegion r ({ term := retId } rn))
                  (do dropDeadKeepMask r owned Nothing
                      flushRegion r rn)
                clearDirtyBitsST borAtTail borDirty
              InstSwitch arms defR => emitBranchTerm r rn owned (switchTargets arms defR)
              InstJump targetR => do
                clearAllST branchLive
                unionChildMinusParamsIntoST idx sc targetR branchLive
                forEachST termRoles.borrowed (markStmtNeedST idx sc markStk branchLive borDirty)
                clearSTVec borDirty
                consumeWithPred r termRoles owned (testBitST branchLive)
                dropDeadKeepMask r owned (Just branchLive)
                enqueueChild targetR (Just owned) True
                flushRegion r rn
              InstCrash _ _ => do
                dropDeadKeepMask r owned Nothing
                flushRegion r rn
              _ => flushRegion r rn)
          nLn <- lenSTVec lnDirty
          forRangeST 0 nLn (\di => do mu <- readSTVec lnDirty di; whenJustST mu (\u => writeIdTable lastNeed u 0))
          clearSTVec lnDirty))
      pure True

-- Only a physical write can be skipped. Reconstructing a zero-byte
-- value across a continuation requires neither a slot nor a saved origin.
reuseUnchangedMaskST : STMap UOpId s Definition -> UOpId -> SumLayoutInfo ->
                       Nat -> List UOpId -> ST s Bits64
reuseUnchangedMaskST defs dead si cid args = do
  let Just cl = findCtor cid si | Nothing => pure 0
  foldListST mark 0 (ctorFields cl)
  where
    mark : Bits64 -> FieldSlot -> ST s Bits64
    mark mask f = do
      let True = f.byteSize /= 0 | False => pure mask
      let Just k = natToFin f.logicalIdx 64 | Nothing => pure mask
      let Just u = getAt f.logicalIdx args | Nothing => pure mask
      Just d <- lookupST defs u | Nothing => pure mask
      pure (if projection d == Just (dead, si.sumId, cid, f.logicalIdx)
              then mask .|. shiftL 1 k else mask)

-- Byte capacity alone does not license repurposing a caller's cell.
-- Only an allocation immediately retired on the same statement spine
-- can change constructor. There is no intervening instruction to publish,
-- duplicate or borrow it. A declaration executes only through a jump.
data Unpublished : Maybe UOpId -> UOpId -> Type where
  AtBirth : (0 birth : UOpNode) -> (0 sid,cid : Nat) ->
            (0 fresh : birth.instr = InstCon sid cid FreshCell) ->
            (0 issued : birth.nodeId = u) ->
            (0 adjacent : prev = Just u) -> Unpublished prev u

data ReuseScope : Maybe UOpId -> UOpId -> Type where
  KeepConstructor : ReuseScope prev u
  Unobserved : (0 reason : Unpublished prev u) -> ReuseScope prev u

reuseScope : (prev : Maybe UOpId) -> (u : UOpId) -> Definition -> ReuseScope prev u
reuseScope (Just p) u (Result n) with (decEq p u)
  _ | No _ = KeepConstructor
  _ | Yes eq with (n.instr) proof fresh
    _ | InstCon sid cid FreshCell with (decEq n.nodeId u)
      _ | Yes issued = Unobserved (AtBirth n sid cid fresh issued (cong Just eq))
      _ | No _ = KeepConstructor
    _ | _ = KeepConstructor
reuseScope _ _ _ = KeepConstructor

conReuseBytes : LayoutTable -> UOpNode -> Maybe Nat
conReuseBytes layouts conNd = case conNd.instr of
  InstCon sid cid FreshCell => findSum sid layouts >>= flip cellBytes cid
  _ => Nothing

isFullDropNode : UOpNode -> Maybe UOpId
isFullDropNode nd = case (nd.instr, nd.src) of (InstDrop DropFull, [x]) => Just x; _ => Nothing

record DropCell where
  constructor Retiring
  info : SumLayoutInfo
  sourceCid, bytes : Nat
  dead : UOpId
  release : UOpNode
  0 spent : isFullDropNode release = Just dead
  0 priorStmt : Maybe UOpId
  eligibility : ReuseScope priorStmt dead

visitDrops : FnMutEnv s -> LayoutTable -> List UOpId ->
             (Nat -> DropCell -> ST s ()) -> ST s ()
visitDrops env layouts stmts visit = walk 0 Nothing stmts
  where
    inspect : Nat -> Maybe UOpId -> UOpNode -> ST s ()
    inspect i prev nd with (isFullDropNode nd) proof spent
      _ | Nothing = pure ()
      _ | Just x = do
        Just d <- lookupST env.defs x | Nothing => pure ()
        let TSum sid = defTy d | _ => pure ()
        let False = (case d of Result n => isImmortalVal n; _ => False) | True => pure ()
        let Just si = findSum sid layouts | Nothing => pure ()
        -- Establish the source at retirement. A later choice of arm
        -- cannot justify a reset that executes before the switch.
        Just cid <- map (<|> lookup x env.paramCtors)
                      (knownCtorIdST si (resultAtST env.defs) (lookupST env.rgnTbl) (S env.rgnCount) nd.home x)
          | Nothing => whenST (sumHasHeapCell si.repr)
                         (env.note (SubjNode x) (OptDeclined DeclReuseUnknownTag))
        Just bytes <- pure (cellBytes si cid) | Nothing => pure ()
        visit i (Retiring si cid bytes x nd spent prev (reuseScope prev x d))

    one : Nat -> Maybe UOpId -> UOpId -> ST s ()
    one i prev id = do
      Just dropNd <- resultAtST env.defs id | Nothing => pure ()
      inspect i prev dropNd

    walk : Nat -> Maybe UOpId -> List UOpId -> ST s ()
    walk _ _ [] = pure ()
    walk i prev (u :: us) = do
      one i prev u
      walk (S i) (Just u) us

turnDropToResetST : FnMutEnv s -> DropCell -> ST s ()
turnDropToResetST env cell = do
  putResultST env (mkStmtNode cell.release.nodeId TReuseTok cell.release.home [cell.dead] (InstReset ReleaseFields)).node
  modifySTRef env.counters.dropsRef (\d => minus d 1); modifySTRef env.counters.resetsRef S

-- The chosen mask and source permission stay with the constructor
-- across scoring and the two-region search.
data License : DropCell -> Nat -> Nat -> Bits64 -> Type where
  UpdateCell : {0 cell : DropCell} -> (0 family : cell.info.sumId = sid) ->
               (0 tag : cell.sourceCid = cid) -> License cell sid cid bits
  RetagSameSum : {0 cell : DropCell} -> (0 family : cell.info.sumId = sid) ->
                 (0 sameBytes : cellBytes cell.info cid = Just cell.bytes) ->
                 License cell sid cid 0
  RetireFresh : {0 cell : DropCell} -> (0 unused : Unpublished cell.priorStmt cell.dead) ->
                License cell sid cid 0

0 sameMaybeNat : (a : Maybe Nat) -> (b : Nat) -> (a == Just b) = True -> a = Just b
sameMaybeNat Nothing _ eq = absurd eq
sameMaybeNat (Just x) b eq = cong Just (equalNatSound x b eq)

record Candidate (0 cell : DropCell) where
  constructor Reusable
  construct : UOpNode
  targetSid, targetCid : Nat
  mask : Bits64
  0 freshTarget : construct.instr = InstCon targetSid targetCid FreshCell
  0 authorized : License cell targetSid targetCid mask

-- Exact lexicographic matching weight: `(sameCtorMatch, preservedFields, byteSize)`.
MatchWeight : Type
MatchWeight = (Nat, Nat, Nat)

addWeight : MatchWeight -> MatchWeight -> MatchWeight
addWeight (a1, b1, c1) (a2, b2, c2) = (a1 + a2, b1 + b2, c1 + c2)

matchCandidateST : FnMutEnv s -> (cell : DropCell) -> UOpNode -> ST s (Maybe (Candidate cell, MatchWeight))
matchCandidateST env cell n with (n.instr) proof fresh
  _ | InstCon sid cid FreshCell with (cell.eligibility)
    _ | Unobserved unused =
      pure (Just (Reusable n sid cid 0 fresh (RetireFresh unused), (0, 0, cell.bytes)))
    _ | KeepConstructor with (cell.info.sumId == sid) proof valid
      _ | False = pure Nothing
      _ | True with (cell.sourceCid == cid) proof same
        _ | False with (cellBytes cell.info cid == Just cell.bytes) proof eqBytes
          _ | False = pure Nothing
          _ | True  =
            pure (Just (Reusable n sid cid 0 fresh
              (RetagSameSum (equalNatSound cell.info.sumId sid valid) (sameMaybeNat _ _ eqBytes)),
              (0, 0, cell.bytes)))
        _ | True = do
          mask <- reuseUnchangedMaskST env.defs cell.dead cell.info cid n.src
          pure (Just (Reusable n sid cid mask fresh
            (UpdateCell (equalNatSound cell.info.sumId sid valid) (equalNatSound cell.sourceCid cid same)),
            (1, cast (countBits64 mask), cell.bytes)))
  _ | _ = pure Nothing

rewriteConToReuseST : FnMutEnv s -> (cell : DropCell) -> Candidate cell -> ST s ()
rewriteConToReuseST env cell (Reusable n sid cid mask _ _) = do
  putResultST env (mkStmtNode n.nodeId (TSum sid) n.home (cell.release.nodeId :: n.src)
                              (InstReuse sid cid (TryReuse mask))).node
  modifySTRef env.counters.reusesRef S

-- Exact brute-force max-weight bipartite matching for arms with <= 6 drops x <= 6
-- fresh constructors per byte-size class (<= 720 perms), maximizing lexicographic
-- `(sameCtorMatch, preservedFields, byteSize)`. Every chosen edge carries its
-- `License` proof witness. Larger blocks fall back to best-weight unused edge.
MatchedPair : Type
MatchedPair = (cell : DropCell ** Candidate cell)

RowEdges : Type
RowEdges = (cell : DropCell ** List (Nat, Candidate cell, MatchWeight))

exactBipartiteMatch : Bits8 -> List RowEdges -> (MatchWeight, List MatchedPair)
exactBipartiteMatch _ [] = ((0, 0, 0), [])
exactBipartiteMatch used ((cell ** edges) :: rest) =
  let best0 = exactBipartiteMatch used rest
  in tryEdges best0 edges
  where
    tryEdges : (MatchWeight, List MatchedPair) -> List (Nat, Candidate cell, MatchWeight) -> (MatchWeight, List MatchedPair)
    tryEdges best [] = best
    tryEdges best ((k, cand, w) :: es) =
      let bit : Bits8
          bit = maybe 0 (shiftL 1) (natToFin k 8)
      in if (used .&. bit) /= 0 then tryEdges best es
         else let (rw, rps) = exactBipartiteMatch (used .|. bit) rest
                  tw = addWeight w rw
              in tryEdges (if tw > fst best then (tw, (cell ** cand) :: rps) else best) es

fallbackMatch : List Nat -> List RowEdges -> List MatchedPair
fallbackMatch _ [] = []
fallbackMatch used ((cell ** edges) :: rest) =
  case foldl pick Nothing edges of
    Nothing => fallbackMatch used rest
    Just (k, cand, _) => (cell ** cand) :: fallbackMatch (k :: used) rest
  where
    pick : Maybe (Nat, Candidate cell, MatchWeight) -> (Nat, Candidate cell, MatchWeight) ->
           Maybe (Nat, Candidate cell, MatchWeight)
    pick best e@(k, _, w) =
      if elem k used then best
      else case best of
        Nothing => Just e
        Just (_, _, bw) => if w > bw then Just e else best

-- Same-region pairing: partition drops and fresh constructors by exact byte size
-- (different sizes never match) and solve exact max-weight bipartite matching.
pairSameRegionST : FnMutEnv s -> LayoutTable -> RegionId -> ST s ()
pairSameRegionST env layouts rgnId = do
  Just rn <- lookupST env.rgnTbl rgnId | Nothing => pure ()
  consBySize <- newSTTable 64
  dropsBySize <- newSTTable 64
  dropSizes <- newSTVec 8
  hasConRef <- newSTRef False
  idxRef <- newSTRef (the Nat 0)
  forEachST rn.stmts (\s => do
    i <- readSTRef idxRef; writeSTRef idxRef (S i)
    whenJustST !(resultAtST env.defs s) (\nd =>
      whenJustST (conReuseBytes layouts nd) (\sz => do
        writeSTRef hasConRef True
        pool <- case !(lookupST consBySize sz) of
                  Just p => pure p
                  Nothing => do p <- newSTVec 4; insertST consBySize sz p; pure p
        ignore (pushSTVec pool (i, nd)))))
  whenST !(readSTRef hasConRef) $ do
    visitDrops env layouts rn.stmts $ \i, cell => do
      Just _ <- lookupST consBySize cell.bytes
        | Nothing => env.note (SubjNode cell.dead) (OptDeclined (DeclReuseNoMatchingCon cell.bytes))
      dPool <- case !(lookupST dropsBySize cell.bytes) of
                 Just p => pure p
                 Nothing => do p <- newSTVec 4; insertST dropsBySize cell.bytes p; ignore (pushSTVec dropSizes cell.bytes); pure p
      ignore (pushSTVec dPool (i, cell))
    forEachST !(toListSTVec dropSizes) $ \sz => do
      Just dPool <- lookupST dropsBySize sz | Nothing => pure ()
      Just cPool <- lookupST consBySize sz | Nothing => pure ()
      ds <- toListSTVec dPool
      cs <- toListSTVec cPool
      let indexedCs = indexFrom 0 cs
      rows <- mapListST (\(i, cell) => do
        edges <- foldListST (\acc, (k, (j, con)) =>
          ifST (j > i)
            (map (\mc => maybe acc (\(cand, w) => (k, cand, w) :: acc) mc) (matchCandidateST env cell con))
            (pure acc)) [] indexedCs
        let revEdges = reverse edges
        whenST (isNil revEdges) (env.note (SubjNode cell.dead) (OptDeclined DeclReuseCtorMismatch))
        pure (cell ** revEdges)) ds
      let liveRows = filter (\(_ ** es) => not (isNil es)) rows
          chosen = if length liveRows <= 6 && length cs <= 6
                     then snd (exactBipartiteMatch 0 liveRows)
                     else fallbackMatch [] liveRows
      forEachST chosen (\(cell ** cand) => do
        env.note (SubjNode cell.dead) (OptApplied (AppPerceusReuseSame cell.bytes))
        turnDropToResetST env cell
        rewriteConToReuseST env cell cand)

switchArms : UOpNode -> List RegionId
switchArms n = case n.instr of InstSwitch arms defR => switchTargets arms defR; _ => []

-- Collapse a switch tree only if every live path reaches the same join
-- without a matching cell. Each bypassing crash still owes a token drop.
crossNextRegionsST : FnMutEnv s -> LayoutTable ->
                     STSet RegionId s -> STVec s RegionId -> STVec s RegionId ->
                     Nat -> Maybe Nat -> RegionNode -> ST s (List RegionId)
crossNextRegionsST env layouts seen dirty work bytes minDeclPos rn = do
  Just term <- resultAtST env.defs rn.term | Nothing => pure []
  let arms = switchArms term
  let [(pos,j)] = rn.decls | _ => pure arms
  let True = maybe True (<= pos) minDeclPos | False => pure arms
  Just join <- lookupST env.rgnTbl j | Nothing => pure arms
  let True = join.kind == RgnJoin && join.parent == Just rn.rgnId | False => pure arms
  case term.instr of
    InstJump dst => pure (if dst == j then [j] else [])
    InstSwitch _ _ => do
      clearSTVec work
      forEachST arms (ignore . pushSTVec work)
      result <- scan j (S env.rgnCount) False []
      clearDirtyBitsST seen dirty
      pure (fromMaybe arms result)
    _ => pure []
  where
    matches : UOpId -> ST s Bool
    matches id = do
      Just n <- resultAtST env.defs id | Nothing => pure False
      pure (conReuseBytes layouts n == Just bytes)

    -- Each pop must discover a distinct region. One final pop proves
    -- exhaustion; a duplicate, bad edge or unfinished frontier fails closed.
    scan : RegionId -> Nat -> Bool -> List RegionId -> ST s (Maybe (List RegionId))
    scan _ Z _ _ = pure Nothing
    scan j (S left) reached crashes = do
      Just r <- popSTVec work | Nothing => pure (if reached then Just (j :: crashes) else Nothing)
      let True = r.raw < env.rgnCap.limit | False => pure Nothing
      False <- testBitST seen r | True => pure Nothing
      setBitST seen r
      ignore (pushSTVec dirty r)
      Just arm <- lookupST env.rgnTbl r | Nothing => pure Nothing
      let True = arm.kind == RgnSwitchArm && isNil arm.decls | False => pure Nothing
      False <- anyListST matches arm.stmts | True => pure Nothing
      Just exit <- resultAtST env.defs arm.term | Nothing => pure Nothing
      case exit.instr of
        InstJump dst => ifST (dst == j) (scan j left True crashes) (pure Nothing)
        InstCrash _ _ => scan j left reached (r :: crashes)
        InstSwitch _ _ => do
          let kids = switchArms exit
          let False = isNil kids | True => pure Nothing
          forEachST kids (ignore . pushSTVec work)
          scan j left reached crashes
        _ => pure Nothing

findBestConInArmST : FnMutEnv s -> LayoutTable -> (cell : DropCell) ->
                     List UOpId -> ST s (Maybe (Candidate cell))
findBestConInArmST env layouts cell stmts = do
  best <- newSTRef (the (Maybe (Candidate cell, MatchWeight)) Nothing)
  forEachST stmts (\s => whenJustST !(resultAtST env.defs s) (\cNd =>
    whenST (conReuseBytes layouts cNd == Just cell.bytes) $
      whenJustST !(matchCandidateST env cell cNd) (\item@(_, w) => do
        Just (_, prior) <- readSTRef best | Nothing => writeSTRef best (Just item)
        whenST (w > prior) (writeSTRef best (Just item)))))
  map (map fst) (readSTRef best)

-- Each switch lists distinct children and each arm has one lexical
-- parent. Stop a path at its first reuse. In reverse parent order,
-- a split carrying the token either spends it below or drops it at
-- entry to each inactive sibling. No token exists for an empty plan.
pairCrossRegionST : FnMutEnv s -> LayoutTable ->
                    STSet RegionId s -> STVec s RegionId ->
                    STSet RegionId s -> STVec s RegionId ->
                    STSet RegionId s -> STVec s RegionId -> STVec s RegionId ->
                    STVec s RegionId -> STVec s (RegionId, List RegionId) -> RegionId -> ST s ()
pairCrossRegionST env layouts active activeDirty seen seenDirty joinSeen joinDirty joinWork work parents rgnId = do
  Just rn <- lookupST env.rgnTbl rgnId | Nothing => pure ()
  root <- resultAtST env.defs rn.term
  let hasRoot = maybe False ((== OpSwitch) . (.op)) root || length rn.decls == 1
  whenST hasRoot $ do
    visitDrops env layouts rn.stmts $ \dropIdx,cell => do
      rootArms <- crossNextRegionsST env layouts joinSeen joinDirty joinWork cell.bytes (Just (S dropIdx)) rn
      unlessST (isNil rootArms) $ do
        clearSTVec work; clearSTVec parents
        hits <- newSTRef {a = List (Candidate cell)} []
        descend rgnId rootArms
        whileFuelST (S env.rgnCount) $ do
          Just cr <- popSTVec work | Nothing => pure False
          Just arm <- lookupST env.rgnTbl cr | Nothing => pure True
          hit <- findBestConInArmST env layouts cell arm.stmts
          case hit of
            Just con => markActive cr >> modifySTRef hits (con ::)
            Nothing => descend cr !(crossNextRegionsST env layouts joinSeen joinDirty joinWork cell.bytes Nothing arm)
          pure True
        leftover <- lenSTVec work
        chosen <- ifST (leftover == 0) (readSTRef hits) (pure [])
        ifST (isNil chosen)
          (env.note (SubjNode cell.dead)
             (OptDeclined (DeclReuseNoMatchingCon cell.bytes))) $ do
          env.note (SubjNode cell.dead)
            (OptApplied (AppPerceusReuseCross cell.bytes))
          turnDropToResetST env cell
          forEachST chosen (rewriteConToReuseST env cell)
          forDownST !(lenSTVec parents) $ \i => do
            Just (parent,arms) <- readSTVec parents i | Nothing => pure ()
            whenST !(anyInBitSetST active arms) $ do
              markActive parent
              forEachST arms $ \cr => do
                False <- testBitST active cr | True => pure ()
                Just arm <- lookupST env.rgnTbl cr | Nothing => pure ()
                dropTok <- appendDropST env cr cell.release.nodeId DropMaybeToken
                insertST env.rgnTbl cr (insertBindings arm (dropTok :: arm.stmts))
        clearDirtyBitsST active activeDirty
        clearDirtyBitsST seen seenDirty
  where
    markActive : RegionId -> ST s ()
    markActive r = do
      False <- testBitST active r | True => pure ()
      setBitST active r
      ignore (pushSTVec activeDirty r)

    descend : RegionId -> List RegionId -> ST s ()
    descend _ [] = pure ()
    descend r arms = do
      ignore (pushSTVec parents (r,arms))
      forEachST (reverse arms) (discoverST seen seenDirty work)

runReusePairingOnEnvST : FnMutEnv s -> LayoutTable -> List RegionId -> ST s ()
runReusePairingOnEnvST env layouts rgnIds = do
  forEachST rgnIds (pairSameRegionST env layouts)
  active <- newSTBitSet env.rgnCap
  activeDirty <- newSTVec 16
  seen <- newSTBitSet env.rgnCap
  seenDirty <- newSTVec 16
  joinSeen <- newSTBitSet env.rgnCap
  joinDirty <- newSTVec 8
  joinWork <- newSTVec 8
  workVec <- newSTVec 16; orderVec <- newSTVec 16
  forEachST rgnIds (pairCrossRegionST env layouts active activeDirty seen seenDirty joinSeen joinDirty joinWork workVec orderVec)

-- Fresh results occupy one contiguous suffix. Pairing can turn an inserted
-- drop into a reset, so read the final definition for each id exactly once.
materializeFnST : FnGraph -> FnIndexST s -> Bound Definitions -> ST s FnGraph
materializeFnST fg idx end = do
  out <- newSTVec (length fg.nodes + minus end.size idx.nodeCap.size)
  let emit : UOpId -> ST s ()
      emit u = whenJustST !(resultAtST idx.defs u) (\n => ignore (pushSTVec out n))
  forEachST fg.nodes (emit . (.nodeId))
  forRangeST idx.nodeCap.size end.size (emit . idAt)
  rs <- mapListST (\r => lookupNatMapOr idx.rgnTbl r.rgnId r) fg.regions
  ns <- toListSTVec out
  pure ({nodes := ns, regions := rs} fg)

public export
ownedGraph : Demands -> List FnGraph -> UIRModule
ownedGraph d fs = let m = demandProgram d in MkUIRModule m.roots m.nextFn m.sums m.closures fs

public export
record MemoryAllocation (0 d : Demands) where
  constructor MkMemoryAllocation
  outFns : List FnGraph
  delta  : DeltaRow (demandProgram d).fns outFns
  prepared : CalleeModes
  stats  : MemoryStats
  notes  : List OptNote

alignMemoryDelta : (before : List FnGraph) -> List (Bool, FnGraph) -> (out : List FnGraph ** DeltaRow before out)
alignMemoryDelta orig tagged = go orig tagged (\ks, d => (ks ** d))
  where
    go : (rem : List FnGraph) -> List (Bool, FnGraph) ->
         ((ks : List FnGraph) -> DeltaRow rem ks -> (out : List FnGraph ** DeltaRow orig out)) ->
         (out : List FnGraph ** DeltaRow orig out)
    go [] [] finish = finish [] DeltaNil
    go [] added finish = finish (map snd added) DeltaAdd
    go (_ :: fs) [] finish = go fs [] (\ks, d => finish ks (DeltaDrop d))
    go (f :: fs) ((changed, g) :: gs) finish =
      if not changed && f == g
        then go fs gs (\ks, d => finish (f :: ks) (DeltaKeep d))
        else go fs gs (\ks, d => finish (g :: ks) (DeltaReplace d))

-- The old element is the sole argument to a closed, single-use computation.
-- Both guards remain on the outer spine. Nothing can see the slot while
-- its ownership is held by the update body.
record SlotBody where
  constructor ClosedSlot
  load : UOpNode
  write : UOpId
  array, index, result : UOpId
  body : List UOpNode

slotBodyST : LayoutTable -> CallScope s -> STSet UOpId s -> UOpNode -> List UOpId -> ST s (Maybe SlotBody)
slotBodyST layouts scope inside load rest = do
  let (InstLoad, TSum sid, [a,i]) = (load.instr, load.ty, load.src) | _ => pure Nothing
  collect a i sid [] rest
  where
    sameIndex : UOpId -> ST s UOpId
    sameIndex u = do
      Just n <- lookupST scope.nodes u | Nothing => pure u
      pure $ case (n.instr, n.src) of
        (InstGuard GuardInBounds _ _, [v,_]) => v
        _ => u

    -- Count inner edges, including the store's one use of the result.
    -- Equality with the total use count excludes every escaping value.
    closed : List UOpNode -> ST s Bool
    closed body = do
      let defs = load.nodeId :: map (.nodeId) body
          edge : Maybe Nat -> UOpId -> ST s (Maybe Nat)
          edge Nothing _ = pure Nothing
          edge (Just n) u = do
            False <- testBitST inside u | True => pure (Just (S n))
            Just x <- lookupST scope.nodes u | Nothing => pure Nothing
            pure (if x.op == OpConst then Just n else Nothing)
      forEachST defs (setBitST inside)
      uses <- foldListST (\n,u => map (\k => n + fromMaybe 0 k) (readIdTable scope.uses u)) (the Nat 0) defs
      local <- foldListST edge (Just 1) (concatMap (.src) body)
      forEachST defs (clearBitST inside)
      pure (local == Just uses)

    finish : UOpId -> UOpId -> UOpId -> List UOpNode -> List UOpId -> ST s (Maybe SlotBody)
    finish _ _ _ _ [] = pure Nothing
    finish a i result body (u :: us) = do
      Just n <- lookupST scope.nodes u | Nothing => pure Nothing
      case (n.instr, n.src) of
        (InstLoad, [b]) => if a == b then finish a i result body us else pure Nothing
        (InstGuard GuardInBounds _ _, [v,len]) => do
          Just size <- lookupST scope.nodes len | Nothing => pure Nothing
          True <- pure (size.instr == InstLoad && size.src == [a]) | False => pure Nothing
          True <- pure (v == !(sameIndex i)) | False => pure Nothing
          finish a i result body us
        (InstStore, [b,j,x]) => do
          True <- pure (a == b && result == x) | False => pure Nothing
          True <- pure (!(sameIndex i) == !(sameIndex j)) | False => pure Nothing
          True <- closed body | False => pure Nothing
          pure (Just (ClosedSlot load u a j result (reverse body)))
        _ => pure Nothing

    collect : UOpId -> UOpId -> Nat -> List UOpNode -> List UOpId -> ST s (Maybe SlotBody)
    collect _ _ _ _ [] = pure Nothing
    collect a i sid acc (u :: us) = do
      Just n <- lookupST scope.nodes u | Nothing => pure Nothing
      case (n.instr, n.src) of
        (InstField sId _ _, [x]) =>
          if x == load.nodeId && sId == sid then collect a i sid (n :: acc) us else pure Nothing
        (InstExtCall (RustCall key), _) =>
          if isPureSealedRuntime key then collect a i sid (n :: acc) us else pure Nothing
        (InstCon sId cid FreshCell, _) => do
          let Just si = findSum sid layouts | Nothing => pure Nothing
          let [_] = si.ctors | _ => pure Nothing
          if sId == sid && isJust (cellBytes si cid) then finish a i u (n :: acc) us else pure Nothing
        _ => pure Nothing

slotBodiesST : LayoutTable -> FnGraph -> ST s FnGraph
slotBodiesST layouts fg = do
  let True = any (\n => n.op == OpStore) fg.nodes && any (\n => n.op == OpLoad && isSum n.ty) fg.nodes
    | False => pure fg
  scope <- indexScope fg
  inside <- newSTBitSet (definitionCapacity fg)
  extras <- newSTVec 4
  bodies <- newSTVec 2
  next <- newSTRef (definitionCapacity fg)
  regions <- newSTRef (regionCapacity fg)
  let move : SlotBody -> ST s ()
      move plan = do
        r <- allotST regions
        ret <- allotST next
        let home = plan.load.home
            arg = MkBlockArg plan.load.nodeId plan.load.ty Owned
            importValue : UOpId -> ST s UOpId
            importValue u = do
              Just n <- lookupST scope.nodes u | Nothing => pure u
              let True = n.op == OpConst | False => pure u
              fresh <- allotST next
              ignore (pushSTVec extras (relabelNode fresh r n (sameSrc n.src)))
              pure fresh
        deleteST scope.nodes plan.load.nodeId
        forEachST plan.body (\n => do
          xs <- remapSrcM importValue n.src
          insertST scope.nodes n.nodeId (relabelNode n.nodeId r n xs))
        insertST scope.nodes plan.write (mkStmtNode plan.write TUnit home [plan.array,plan.index] (InstArrayUpdate r)).node
        ignore (pushSTVec extras (mkTermNode ret r [plan.result] InstReturn).node)
        ignore (pushSTVec bodies (MkRegionNode r (Just home) RgnUpdateBody [arg] [] (map (.nodeId) plan.body) ret))
      visit : List UOpId -> ST s ()
      visit [] = pure ()
      visit (u :: us) = do
        whenJustST !(lookupST scope.nodes u) (\n => whenST (n.op == OpLoad) $ whenJustST !(slotBodyST layouts scope inside n us) move)
        visit us
  forEachST fg.regions (visit . (.stmts))
  roots <- toListSTVec bodies
  let False = isNil roots | True => pure fg
  ns <- mapListST (lookupST scope.nodes . (.nodeId)) fg.nodes
  rs <- mapListST (\rn => do
    let local = \u => map (maybe False (\n => n.home == rn.rgnId)) (lookupST scope.nodes u)
    map (retainBindings rn) (filterListST local rn.stmts)) fg.regions
  more <- toListSTVec extras
  pure ({nodes := catMaybes ns ++ more, regions := rs ++ roots} fg)
  where
    isSum : Ty -> Bool
    isSum (TSum _) = True
    isSum _ = False

allocatePrepared : OptNotesConfig -> LayoutTable -> CalleeModes -> Nat ->
                   (List (Bool,FnGraph), MemoryStats, List OptNote)
allocatePrepared cfg layouts calls count =
    runST $ \s => do
      counters <- MkMemCounters <$> newSTRef {s} 0 <*> newSTRef 0 <*> newSTRef 0 <*> newSTRef 0
      log <- newOptNoteLog cfg
      bodies <- mapListST (\input => do
        fg <- slotBodiesST layouts input
        False <- pure (isNil fg.nodes || isNil fg.regions) | True => pure (False, fg)
        idx <- buildFnIndexST layouts fg
        False <- pure (not idx.hasTracked) | True => pure (False, fg)
        nxtRef <- newSTRef idx.nodeCap
        let env = MkFnMutEnv fg.retTy idx.defs idx.rgnTbl nxtRef idx.rgnCount idx.rgnCap
                    (calleeParamCtors fg.fnId calls) counters (emitOptNoteST log PassPerceusReuse fg.fnName)
            isoRoots = map (.rgnId) (filter (\rn => rn.rgnId /= fg.root && isIsolatedKind rn.kind) fg.regions)
        forEachST (fg.root :: isoRoots) (runPerceusForScopeST calls idx env)
        runReusePairingOnEnvST env layouts (map (.rgnId) fg.regions)
        -- Every reuse starts from an inserted drop. Loan promotion alone
        -- can change the region arguments without adding a result.
        end <- readSTRef nxtRef
        promoted <- readSTRef idx.loansPromoted
        ifST (not promoted && end.limit == idx.nodeCap.limit)
          (pure (False, fg))
          (map (True,) (materializeFnST fg idx end))) (calleeBodies calls)
      stats <- MkMemoryStats count <$> readSTRef counters.dupsRef <*> readSTRef counters.dropsRef
                                   <*> readSTRef counters.resetsRef <*> readSTRef counters.reusesRef
      notes <- readOptNotesST log
      pure (bodies,stats,notes)

-- There is one allocation. Each rewrite that removed an original call
-- must transport its uniqueness obligation, even if the callee is dead.
export
allocateRowsWithNotes : RustRegistry -> OptNotesConfig -> (FnId -> Bool) -> LayoutTable ->
                        (d : Demands) -> Either VerifyError (MemoryAllocation d)
allocateRowsWithNotes imports cfg protect layouts d = do
    exposed <- exposeOwnerCases protect d
    (calls, count, borrowed) <- preparedCallsWithNotes imports cfg protect layouts exposed
    let (bodies,stats,notes) = allocatePrepared cfg layouts calls count
    case alignMemoryDelta (demandProgram d).fns bodies of
      (outFns ** delta) => Right (MkMemoryAllocation outFns delta calls stats (borrowed ++ notes))

public export
record Repaid (0 fs : List FnGraph) where
  constructor Recounted
  horizon : Bound Functions
  bodies : List FnGraph
  delta : DeltaRow fs bodies
  stats : MemoryStats
  notes : List OptNote

public export
renewedGraph : Demands -> Repaid fs -> UIRModule
renewedGraph d change =
  let m = demandProgram d in MkUIRModule m.roots change.horizon m.sums m.closures change.bodies

-- Keep the original inferred modes on surviving parameters. Only the
-- certified owner enters the reader as a loan. The receiver consumes the
-- original owner in place of the product, under the same obligations.
priorModes : FnGraph -> FnGraph -> Maybe (List OwnershipMode)
priorModes before prepared = do
  r <- fastRootRegion before
  p <- fastRootRegion prepared
  let root : RegionNode -> RegionNode
      root = \b => if b.rgnId == prepared.root then r else b
  () <- guard (p.stmts == r.stmts && p.term == r.term &&
         map (\a => (a.argId,a.argTy)) p.args == map (\a => (a.argId,a.argTy)) r.args &&
         ({regions $= map root} prepared) == before)
  pure (map (.argMode) p.args)

modesFor : Maybe Nat -> Bool -> FnGraph -> FnGraph -> FnGraph -> Maybe FnGraph
modesFor loan split before prepared after = do
  modes <- priorModes before prepared
  t <- fastRootRegion after
  let next = if split then take (minus (length modes) 1) modes ++ [Owned] ++ drop (minus (length modes) 1) modes
                        else modes
      move = maybe next (\i => setNth i Borrow next) loan
  -- A carried read result is a trailing unmanaged scalar. Preserve the
  -- exact modes of the template even when allocating a private copy.
  rest <- case drop (length move) t.args of
    [] => Just []
    [a] => guard (isUnboxedScalar a.argTy && not (isManagedTy a.argTy)) $> [Owned]
    _ => Nothing
  () <- guard (length move + length rest == length t.args)
  let fresh = zipWith (\m,a => MkBlockArg a.argId a.argTy m) (move ++ rest) t.args
      change : RegionNode -> RegionNode
      change = \b => if b.rgnId == after.root then {args := fresh} b else b
  pure ({regions $= map change} after)

redeem : List FnGraph -> SM.SortedMap FnId FnGraph -> SS.SortedSet FnId ->
         (fs : List FnGraph) -> (gs : List FnGraph ** DeltaRow fs gs)
redeem more changed retire [] = (more ** DeltaAdd)
redeem more changed retire (f :: fs) =
  let (gs ** delta) = redeem more changed retire fs in
  if SS.contains f.fnId retire then (gs ** DeltaDrop delta) else
    case SM.lookup f.fnId changed of
      Nothing => (f :: gs ** DeltaKeep delta)
      Just g => (g :: gs ** DeltaReplace delta)

-- Recompute only affected revisions against the same physical plan.
-- If preparation also changed a body, the original revision is retained.
export
renew : OptNotesConfig -> LayoutTable -> (d : Demands) -> (a : MemoryAllocation d) ->
        (FnId -> Bool) -> Maybe (Repaid a.outFns)
renew cfg layouts d a prior = do
  Element image valid <- offer d prior
  let edges = image.receipts
      worker = SM.fromList (map (\e => (e.worker,e.port.ordinal)) edges)
      receiver = SS.fromList (mapMaybe (\e => case e.use of Unpack r => Just r.callee; _ => Nothing) edges)
      retire = image.removed
      dirty = SS.fromList (SM.keys image.bodies)
      stale = \k => SS.contains k dirty || SS.contains k retire
      templates = SS.fromList (map fst image.extra)
      touched : FnGraph -> Bool
      touched = \f => stale f.fnId || SS.contains f.fnId templates
      byFn : List FnGraph -> SM.SortedMap FnId FnGraph
      byFn = \fs => SM.fromList (map (\f => (f.fnId,f)) (filter touched fs))
      original = byFn (demandProgram d).fns
      prepared = byFn (calleeBodies a.prepared)
      prepare : FnId -> FnGraph -> Maybe FnGraph
      prepare k next = do
        before <- SM.lookup k original
        fg <- SM.lookup k prepared
        modesFor (SM.lookup k worker) (SS.contains k receiver) before fg next
      inferred : FnId -> Maybe Nat
      inferred k = do
        before <- SM.lookup k original
        fg <- SM.lookup k prepared
        modes <- priorModes before fg
        r <- fastRootRegion before
        let loans = length (filter (== Borrow) modes)
        pure (minus loans (length (filter ((== Borrow) . (.argMode)) r.args)))
  () <- guard (not (null edges) && SM.keys original == SM.keys prepared)
  gone <- traverse inferred (SS.toList retire)
  gained <- traverse (inferred . fst) image.extra
  changed <- traverse (uncurry prepare) (SM.toList image.bodies)
  fresh <- traverse (uncurry prepare) image.extra
  let cap = spanning (.fnId) (demandProgram d).nextFn fresh
      calls = patchModes ({nextFn := cap} (demandProgram d)) a.prepared (changed ++ fresh)
      loans = minus (a.stats.borrowParams + length (SM.keys worker) + sum gained) (sum gone)
      (new,stats,notes) = allocatePrepared cfg layouts calls loans
      edited = SM.fromList (map (\(_,f) => (f.fnId,f)) new)
      old = filter (stale . (.fnId)) a.outFns
      count : Op -> Nat
      count = \op => foldl (\i,g => i + length (filter ((== op) . (.op)) g.nodes)) Z old
      allStats = MkMemoryStats stats.borrowParams
        (minus (stats.dupsInserted + a.stats.dupsInserted) (count OpDup))
        (minus (stats.dropsInserted + a.stats.dropsInserted) (count OpDrop))
        (minus (stats.resetsInserted + a.stats.resetsInserted) (count OpReset))
        (minus (stats.reusesPaired + a.stats.reusesPaired) (count OpReuse))
      log = if not (optNotesEnabled cfg) then [] else
        let affected = SS.fromList (map (.fnName) old)
            discarded = SS.fromList (map (.fnName) (filter (flip SS.contains retire . (.fnId)) old))
            keep : OptNote -> Bool
            keep n = not (SS.contains n.fnName (case n.pass of PassBorrow => discarded; _ => affected))
            loan : (FnId, Nat) -> Maybe OptNote
            loan (k, i) = do
              f <- SM.lookup k original
              () <- guard (optNotesMatches cfg f.fnName)
              pure (MkOptNote PassBorrow f.fnName (SubjParam i) (OptApplied AppBorrowInferred))
        in filter keep a.notes ++ mapMaybe loan (SM.toList worker)
  () <- guard (length (filter touched a.outFns) == length (SM.keys prepared))
  extra <- traverse (\f => SM.lookup f.fnId edited) fresh
  let (fs ** delta) = redeem extra edited retire a.outFns
  pure (Recounted cap fs delta allStats (log ++ notes))

-- Forward branch-scoped exclusivity check for `Unique` parameters, calls, and resets.

uniqRefuse : Loc -> String -> UOpId -> String -> UnsupportedDiag
uniqRefuse place fnName v reason = MkDiag
  (MkRefusal RefUniqueness (ownershipSubject fnName ++ " v" ++ show v ++ " (" ++ reason ++ ")")
                           "transfer the sole owner without retaining aliases") place

standsAt : FnGraph -> Loc
standsAt fg = fromMaybe (MkLoc (displayFnName fg.fnName) 1 1) (functionPlace fg)

-- What a refusal says. The check asks for far more owners than it refuses,
-- and naming a call can mean a search, so the text is made once one is raised.
data Refused : Type where
  AtValue : (at : Loc) -> (caller : String) -> UOpId -> (reason : String) -> Refused
  AtCall  : (caller : FnGraph) -> (place : Maybe Loc) -> UOpId -> (reason : String) -> (callee : FnId) -> Refused
  -- A shared field spoils the whole owner it is asked of.
  InField : Nat -> Refused -> Refused
  -- The control flow is not one the check can follow.
  Unresolved : (at : Loc) -> (what : String) -> Refused

uniqTrackedNonSumTy : Ty -> Bool
uniqTrackedNonSumTy TStr = True; uniqTrackedNonSumTy TBig = True; uniqTrackedNonSumTy TBuffer = True
uniqTrackedNonSumTy (TArray _ _) = True; uniqTrackedNonSumTy (TLArray _ _) = True
uniqTrackedNonSumTy (TIOArray _) = True; uniqTrackedNonSumTy (TIORef _) = True
uniqTrackedNonSumTy (TClosure _) = True; uniqTrackedNonSumTy (TMemo _) = True
uniqTrackedNonSumTy _ = False

uniqTrackedTy : Ty -> Bool
uniqTrackedTy (TSum _) = True
uniqTrackedTy t        = uniqTrackedNonSumTy t

-- Nullary atoms own no reusable payload. Static payload cells are still shared.
uniqAtom : UOpNode -> Bool
uniqAtom nd = case nd.instr of
  InstConst (CAtom _ _) => True
  _ => False

uniqTrackedVal : CheckedBody PhPostMemory ds -> UOpId -> Bool
uniqTrackedVal cb u = case bodyDef cb u of
  Nothing => True
  Just (Argument _ a) => uniqTrackedTy a.argTy
  Just (Result nd) => uniqTrackedTy nd.ty && not (uniqAtom nd)

-- A credit can depend on a function result or on every incoming edge
-- of a private formal. Local proofs have no premises.
Port : Type
Port = (FnId, Maybe UOpId)

-- Bounded projection path from a port: up to `maxGrantDepth` explicit field
-- projections (`Shallow`), widened to `Deep` beyond that so recursive spines
-- remain finite and strictly deep-checked.
maxGrantDepth : Nat
maxGrantDepth = 4

data Path = Shallow (List Nat) | Deep

Eq Path where
  Shallow xs == Shallow ys = xs == ys
  Deep == Deep = True
  _ == _ = False

Ord Path where
  compare (Shallow xs) (Shallow ys) = compare xs ys
  compare (Shallow _) Deep = LT
  compare Deep (Shallow _) = GT
  compare Deep Deep = EQ

extendPath : Path -> Nat -> Path
extendPath (Shallow ps) i = if length ps < maxGrantDepth then Shallow (ps ++ [i]) else Deep
extendPath Deep _ = Deep

-- A heap cell can be fresh while some of its fields are shared. Obligations
-- track exact projection paths (`Shallow []` = shell, `Shallow [i]` = field i,
-- `Deep` = all transitive descendants).
Need : Type
Need = (Port, Path)

Premises : Type
Premises = SS.SortedSet Need

-- A grant records shell premises (`direct`), symbolic port/path promises
-- (`promises`), and optional per-field sub-grants (`fields = Nothing` means
-- all local fields are owned subject to `direct` and `promises`).
record Grant where
  constructor Owns
  direct   : Premises
  promises : Premises
  fields   : Maybe (List (Nat, Maybe Grant))

mutual
  sameGrant : Grant -> Grant -> Bool
  sameGrant (Owns d ps Nothing) (Owns e qs Nothing) = d == e && ps == qs
  sameGrant (Owns d ps (Just fs)) (Owns e qs (Just gs)) = d == e && ps == qs && sameFields fs gs
  sameGrant _ _ = False

  sameFields : List (Nat, Maybe Grant) -> List (Nat, Maybe Grant) -> Bool
  sameFields [] [] = True
  sameFields ((i, Nothing) :: fs) ((j, Nothing) :: gs) = i == j && sameFields fs gs
  sameFields ((i, Just a) :: fs) ((j, Just b) :: gs) = i == j && sameGrant a b && sameFields fs gs
  sameFields _ _ = False

entire : Premises -> Grant
entire deps = Owns deps SS.empty Nothing

promised : Port -> Grant
promised port =
  let need = SS.singleton (port, Shallow []) in
  Owns need need Nothing

promisedShell : Port -> Grant
promisedShell port = Owns SS.empty (SS.singleton (port, Shallow [])) Nothing

mutual
  collapseDeepAt : Nat -> Grant -> Either Nat Premises
  collapseDeepAt k (Owns d ps mf) =
    let base = foldl (\acc, (port, _) => SS.insert (port, Deep) acc) d ps in
    case mf of
      Nothing => Right base
      Just entries => go k base entries
    where
      go : Nat -> Premises -> List (Nat, Maybe Grant) -> Either Nat Premises
      go _ acc [] = Right acc
      go _ _ ((i, Nothing) :: _) = Left i
      go Z acc ((i, Just (Owns d' ps' mf')) :: rest) = case mf' of
        Nothing =>
          let base' = foldl (\a, (port, _) => SS.insert (port, Deep) a) (SS.union acc d') ps' in
          go Z base' rest
        Just _ => Left i
      go (S j) acc ((_, Just sub) :: rest) = do
        subDeps <- collapseDeepAt j sub
        go (S j) (SS.union acc subDeps) rest

  capGrant : Nat -> Grant -> Maybe Grant
  capGrant Z g = case collapseDeepAt (S maxGrantDepth) g of
    Right deps => Just (entire deps)
    Left _ => Nothing
  capGrant (S k) (Owns d ps Nothing) = Just (Owns d ps Nothing)
  capGrant (S k) (Owns d ps (Just entries)) =
    Just (Owns d ps (Just (map (\(i, mg) => (i, mg >>= capGrant k)) entries)))

resolvePathAt : Nat -> Grant -> Path -> Either Nat Premises
resolvePathAt _ (Owns d _ _) (Shallow []) = Right d
resolvePathAt k g Deep = collapseDeepAt k g
resolvePathAt Z g _ = collapseDeepAt (S maxGrantDepth) g
resolvePathAt (S k) (Owns d ps mf) (Shallow (i :: rest)) =
  let promDeps = foldl (\acc, (port, p) =>
                   SS.insert (port, foldl extendPath p (i :: rest)) acc) SS.empty ps in
  case mf of
    Nothing => Right (SS.union d promDeps)
    Just entries => case lookup i entries of
      Just (Just sub) => do
        subDeps <- resolvePathAt k sub (Shallow rest)
        Right (SS.union d (SS.union promDeps subDeps))
      _ => Left i

projectField : Grant -> Nat -> Maybe Grant
projectField (Owns d ps mf) i =
  let stepped = foldl (\acc, (port, p) => SS.insert (port, extendPath p i) acc) SS.empty ps
      d' = SS.union d stepped in
  case mf of
    Nothing => Just (Owns d' stepped Nothing)
    Just entries => case lookup i entries of
      Just (Just (Owns gd gps gmf)) => Just (Owns (SS.union d' gd) (SS.union stepped gps) gmf)
      _ => Nothing

mutual
  bothAt : Nat -> Maybe Grant -> Maybe Grant -> Maybe Grant
  bothAt k (Just a) (Just b) = Just (everyEdgeAt k a b)
  bothAt _ _ _ = Nothing

  mergeFields : Nat -> List (Nat, Maybe Grant) -> List (Nat, Maybe Grant) -> List (Nat, Maybe Grant)
  mergeFields _ [] ys = map (\(i, _) => (i, Nothing)) ys
  mergeFields _ xs [] = map (\(i, _) => (i, Nothing)) xs
  mergeFields k ((i, x) :: xs) ((j, y) :: ys) = case compare i j of
    EQ => (i, bothAt k x y) :: mergeFields k xs ys
    LT => (i, Nothing) :: mergeFields k xs ((j, y) :: ys)
    GT => (j, Nothing) :: mergeFields k ((i, x) :: xs) ys

  everyEdgeAt : Nat -> Grant -> Grant -> Grant
  everyEdgeAt Z (Owns d1 ps1 mf1) (Owns d2 ps2 mf2) =
    let d = SS.union d1 d2
        ps = SS.union ps1 ps2 in
    case (mf1, mf2) of
      (Nothing, Nothing) => Owns d ps Nothing
      _ => Owns d ps (Just [(0, Nothing)])
  everyEdgeAt (S k) (Owns d1 ps1 mf1) (Owns d2 ps2 mf2) =
    let d = SS.union d1 d2
        ps = SS.union ps1 ps2
        mf = case (mf1, mf2) of
               (Nothing, Nothing) => Nothing
               (Nothing, Just fs2) => Just fs2
               (Just fs1, Nothing) => Just fs1
               (Just fs1, Just fs2) => Just (mergeFields k fs1 fs2) in
    Owns d ps mf

everyEdge : Grant -> Grant -> Grant
everyEdge = everyEdgeAt (S maxGrantDepth)

both : Maybe Grant -> Maybe Grant -> Maybe Grant
both = bothAt (S maxGrantDepth)

-- What one caller hands a parameter, or one body returns. The call is to
-- blame when that is not enough; a call that a pass made blames no one.
record Supply where
  constructor From
  blame : Maybe Refused
  grant : Maybe Grant

record Claims where
  constructor Links
  needed : SM.SortedMap Need Refused
  proved : SM.SortedMap Port (List Supply)

noClaims : Claims
noClaims = Links SM.empty SM.empty

mergeClaims : Claims -> Claims -> Claims
mergeClaims x y = Links (SM.mergeLeft x.needed y.needed) (SM.mergeWith (flip (++)) x.proved y.proved)

record UniqState where
  constructor MkUniqState
  excl       : SM.SortedMap UOpId Grant
  claims     : Claims
  fromUnique : SS.SortedSet UOpId
  parentOf   : SM.SortedMap UOpId UOpId
  childrenOf : SM.SortedMap UOpId (List UOpId)
  projected  : SM.SortedMap (UOpId, Nat) Bool
  pending    : SS.SortedSet UOpId

emptyUniqState : UniqState
emptyUniqState = MkUniqState SM.empty noClaims SS.empty SM.empty SM.empty SM.empty SS.empty

uniqRevoke : Nat -> UOpId -> UniqState -> UniqState
uniqRevoke fuel root st = down fuel (up fuel root st) root
  where
    up : Nat -> UOpId -> UniqState -> UniqState
    up Z _ s = s
    up (S k) u s =
      let s1 = { excl $= SM.delete u } s in
      maybe s1 (\p => up k p s1) (SM.lookup u s1.parentOf)

    down : Nat -> UniqState -> UOpId -> UniqState
    down Z s _ = s
    down (S k) s u =
      let s1 = { excl $= SM.delete u } s in
      foldl (down k) s1 (fromMaybe [] (SM.lookup u s1.childrenOf))

-- Every projected field has at most one parent. Two live paths overlap
-- exactly when they still share a root. Detaching a field makes a new root.
sharedOperands : Nat -> SM.SortedMap UOpId UOpId -> List UOpId -> UOpId -> Bool
sharedOperands _ _ [] = const False
sharedOperands _ _ [_] = const False
sharedOperands bound parents us =
  let (_, repeated) = foldl mark (SS.empty, SS.empty) us in
  \u => SS.contains (owner bound u) repeated
  where
    owner : Nat -> UOpId -> UOpId
    owner Z u = u
    owner (S k) u = maybe u (owner k) (SM.lookup u parents)

    mark : (SS.SortedSet UOpId, SS.SortedSet UOpId) -> UOpId -> (SS.SortedSet UOpId, SS.SortedSet UOpId)
    mark (seen, repeated) u =
      let k = owner bound u in
      if SS.contains k seen then (seen, SS.insert k repeated) else (SS.insert k seen, repeated)

record UniqEnv (0 ds : Declarations) where
  constructor MkUniqEnv
  fnName     : String
  layouts    : LayoutTable
  body       : CheckedBody PhPostMemory ds
  params     : FnId -> List BlockArg
  isExported : FnId -> Bool
  place      : Loc
  fuel       : Nat

uniqAvailable : UniqEnv ds -> UniqState -> UOpId -> Maybe Grant
uniqAvailable env st u = if maybe False uniqAtom (bodyNode env.body u)
                            then Just (entire SS.empty) else SM.lookup u st.excl

-- Unique protects reusable cells. Strings, big integers and arrays
-- have reference counts but cannot transfer a Unique cell on projection.
cellField : LayoutTable -> Ty -> Bool
cellField layouts t@(TSum _) = requiresCredit layouts t
cellField layouts t@(TProd _) = requiresCredit layouts t
cellField _ _ = False

ownsField : UniqEnv ds -> UOpId -> Bool
ownsField env u = case bodyDef env.body u of
  Nothing => True
  Just d => cellField env.layouts (defTy d) && not (maybe False uniqAtom (bodyNode env.body u))

requireOwner : Path -> UniqEnv ds -> UOpId -> Refused -> UniqState ->
               Either Refused UniqState
requireOwner path env u why st = case uniqAvailable env st u of
  Nothing => Left why
  Just grant => do
    Right deps <- pure (resolvePathAt (S maxGrantDepth) grant path) | Left i => Left (InField i why)
    Right ({ claims->needed $= \m => foldl (\a, f => SM.insert f why a) m deps } st)

uniqConsumeTracked : UniqEnv ds -> List UOpId -> UniqState -> UniqState
uniqConsumeTracked env us st =
  foldl (\acc, u => if uniqTrackedVal env.body u then uniqRevoke env.fuel u acc else acc) st us

notOwned : String
notOwned = "argument is not exclusively owned, a copy may survive"

uniqCheckCall : UniqEnv ds -> UOpId -> FnId -> Maybe Loc -> List UOpId -> UniqState ->
                Either Refused UniqState
uniqCheckCall env callId callee place args envΓ =
  let modes = env.params callee
      shared = sharedOperands env.fuel envΓ.parentOf (filter (uniqTrackedVal env.body) args) in
  go shared modes args envΓ
  where
    refuse : UOpId -> String -> Refused
    refuse u reason = AtCall (checkedGraph env.body) place u reason callee

    supply : UOpId -> Maybe Grant -> List Supply
    supply u owner = [From (place $> refuse u notOwned) owner]

    go : (UOpId -> Bool) -> List BlockArg -> List UOpId -> UniqState -> Either Refused UniqState
    go shared (MkBlockArg a _ Unique :: ms) (u :: us) s = do
      _ <- when (shared u) $ Left (refuse callId "aliased operands passed to Unique parameter")
      let exported = env.isExported callee
      let path = if exported then Deep else Shallow []
      paid <- requireOwner path env u (refuse u notOwned) s
      let linked = if exported then paid else
            { claims->proved $= SM.insertWith (++) (callee, Just a) (supply u (uniqAvailable env s u)) } paid
      go shared ms us (uniqRevoke env.fuel u linked)
    go shared (MkBlockArg a t Owned :: ms) (u :: us) s =
      let next = case t of
            TSum _ => let deps = if shared u then Nothing else uniqAvailable env s u in
                      { claims->proved $= SM.insertWith (++) (callee, Just a) (supply u deps) } s
            _ => s
      in go shared ms us (uniqConsumeTracked env [u] next)
    go shared (MkBlockArg _ _ Borrow :: ms) (_ :: us) s = go shared ms us s
    go _ [] [] s = Right s
    go _ _ _ _ = Left (refuse callId "ownership arity changed")

uniqStep : UniqEnv ds -> UOpNode -> UniqState -> Either Refused UniqState
uniqStep env nd envΓ =
  let buildFields : (UOpId -> Bool) -> Nat -> List UOpId -> List (Nat, Maybe Grant)
      buildFields _ _ [] = []
      buildFields aliases i (v :: vs) =
        let entry = if not (ownsField env v)
                      then Just (entire SS.empty)
                      else if aliases v
                        then Nothing
                        else SM.lookup v envΓ.excl >>= capGrant maxGrantDepth
        in (i, entry) :: buildFields aliases (S i) vs
      simplifyFields : List (Nat, Maybe Grant) -> Maybe (List (Nat, Maybe Grant))
      simplifyFields [] = Nothing
      simplifyFields entries =
        if all (\(_, mg) => case mg of
                  Just (Owns d ps Nothing) => null d && null ps
                  _ => False) entries
          then Nothing
          else Just entries
      -- Construction creates one logical parent even when its representation
      -- is inline. Projection spends the corresponding field's grant. Only
      -- the reset planner can turn a physical cell into a reuse token.
      mkFresh : Maybe Grant -> List UOpId -> UniqState
      mkFresh tok fields =
        let tracked = filter (ownsField env) fields
            aliases = sharedOperands env.fuel envΓ.parentOf tracked
            s1 = foldl (\acc, u => uniqRevoke env.fuel u acc) envΓ tracked
        in case tok of
          Nothing => s1
          Just owner =>
            let raw = Owns owner.direct SS.empty (simplifyFields (buildFields aliases 0 fields))
            in { excl $= SM.insert nd.nodeId raw } s1
  in case nd.instr of
    InstAlloc AllocCaf => Right envΓ
    InstAlloc _ => Right (uniqConsumeTracked env nd.src envΓ)
    InstStore => Right (uniqConsumeTracked env nd.src envΓ)
    InstExchange _ _ => Right (uniqConsumeTracked env nd.src envΓ)
    InstArrayUpdate _ => Right (uniqConsumeTracked env nd.src envΓ)
    InstDrop _ => Right (uniqConsumeTracked env nd.src envΓ)
    InstCon _ _ FreshCell => Right (mkFresh (Just (entire SS.empty)) nd.src)
    InstCon _ _ StaticCell => Right envΓ
    InstCon _ _ (OpenFields _ _) => Right (mkFresh (Just (entire SS.empty)) nd.src)
    InstReuse _ _ _ => case nd.src of
      tok :: fields => Right (mkFresh (SM.lookup tok envΓ.excl) fields)
      [] => Right envΓ
    InstField sid cid fIdx => case nd.src of
      [p] =>
        -- Reading a field for its tag does not copy it. Even a read
        -- without a credit must invalidate the parent on a later DUP.
        if not (cellField env.layouts nd.ty) then Right envΓ
        else
          let prior = SM.lookup (p, fIdx) envΓ.projected in
          if prior == Just True then Right (uniqRevoke env.fuel p envΓ)
          else
            let pExcl = SM.lookup p envΓ.excl
                -- Skip dominating-tag search when `p` is neither exclusively
                -- owned nor tracked under an exclusive parent chain.
                needsTag = isNothing prior && (isJust pExcl || isJust (SM.lookup p envΓ.parentOf))
                tagOk = \si =>
                  let n = length si.ctors in
                  runST (\s => knownCtorIdWithCountST {s} n (if n == 1 then Just 0 else Nothing)
                          (pure . bodyNode env.body) (pure . bodyRegion env.body) env.fuel nd.home p) == Just cid
                grant = needsTag && maybe False tagOk (findSum sid env.layouts)
            in Right $ { excl $= if grant then SM.update (const (pExcl >>= flip projectField fIdx)) nd.nodeId else id
                       , parentOf $= SM.insert nd.nodeId p
                       , childrenOf $= SM.insert p (nd.nodeId :: fromMaybe [] (SM.lookup p envΓ.childrenOf))
                       , projected $= SM.insert (p, fIdx) grant
                       , fromUnique $= if SS.contains p envΓ.fromUnique then SS.insert nd.nodeId else id
                       } envΓ
      _ => Right envΓ
    InstReset mode => case nd.src of
      x :: _ => do
        paid <- if SS.contains x envΓ.fromUnique
                  then requireOwner (Shallow []) env x (AtValue env.place env.fnName x "Unique value was shared before reset") envΓ
                  else Right envΓ
        -- ReleaseFields gives back the sole cell or a null token.
        -- The latter allocates on reuse. Fields still need their own credits.
        let s1 = uniqRevoke env.fuel x paid
            token = case mode of ReleaseFields => Just (entire SS.empty); _ => SM.lookup x envΓ.excl
        Right ({ excl $= SM.update (const token) nd.nodeId } s1)
      [] => Right envΓ
    InstCall callee place => do
      paid <- uniqCheckCall env nd.nodeId callee place nd.src envΓ
      Right $ case nd.ty of
        TSum _ => { excl $= SM.insert nd.nodeId (promised (callee, Nothing)) } paid
        _ => paid
    InstLambda _ _ => Right (uniqConsumeTracked env nd.src envΓ)
    InstMemoDelay _ _ => Right (uniqConsumeTracked env nd.src envΓ)
    _ => Right (if nd.op == OpWhere then uniqConsumeTracked env (drop 1 nd.src) envΓ else envΓ)

flushPending : UniqEnv ds -> UniqState -> UniqState
flushPending env st =
  let items = Prelude.toList st.pending in
  if isNil items then st
  else { pending := SS.empty } (uniqConsumeTracked env items st)

-- A run of retained projections can transfer ownership when its tree is
-- released. The retained paths must form a cut: retaining both an ancestor
-- and its child leaves two live routes to the child. Until the release,
-- no observer may use any of the provisional credits.
uniqWalk : UniqEnv ds -> UniqState -> List UOpId -> Either Refused UniqState
uniqWalk env st0 = walk st0.pending ({ pending := SS.empty } st0)
  where
    independent : UOpId -> Bool
    independent u = case bodyDef env.body u of
      Nothing => False
      Just d => isJust (inspectTy (FirstOrder SharedCall) (\_, _ => Nothing) (defTy d) ())

    rootOf : Nat -> SM.SortedMap UOpId UOpId -> UOpId -> UOpId
    rootOf Z _ u = u
    rootOf (S k) parents u = maybe u (rootOf k parents) (SM.lookup u parents)

    isStrictDesc : Nat -> SM.SortedMap UOpId UOpId -> UOpId -> UOpId -> Bool
    isStrictDesc Z _ _ _ = False
    isStrictDesc (S k) parents target u = case SM.lookup u parents of
      Nothing => False
      Just p => p == target || isStrictDesc k parents target p

    settle : SS.SortedSet UOpId -> UOpId -> UniqState -> (SS.SortedSet UOpId, UniqState)
    settle pending root st =
      let items = Prelude.toList pending
          (inTree, outside) = partition (isStrictDesc env.fuel st.parentOf root) items
          rootTop = rootOf env.fuel st.parentOf root
          outsideShares = any (\u => rootOf env.fuel st.parentOf u == rootTop) outside
      in if not outsideShares && all (beneath env.fuel) inTree
            then (SS.fromList outside, foldl detach st inTree)
            else (SS.empty, uniqConsumeTracked env items st)
      where
        beneath : Nat -> UOpId -> Bool
        beneath Z _ = False
        beneath (S k) u = case SM.lookup u st.parentOf of
          Nothing => False
          Just p => isJust (SM.lookup u st.excl) && isJust (SM.lookup p st.excl) &&
                    not (SS.contains p pending) && (p == root || beneath k p)

        detach : UniqState -> UOpId -> UniqState
        detach s u = case SM.lookup u s.parentOf of
          Nothing => s
          Just p => { parentOf $= SM.delete u, childrenOf $= SM.updateExisting (filter (/= u)) p } s

    walk : SS.SortedSet UOpId -> UniqState -> List UOpId -> Either Refused UniqState
    walk pending st [] = Right ({ pending := pending } st)
    walk pending st (u :: rest) = do
      Just n <- pure (bodyNode env.body u) | Nothing => walk pending st rest
      let consume : Lazy UniqState = uniqConsumeTracked env (Prelude.toList pending) st
      case (n.instr, n.src) of
        (InstDup, [v]) =>
          if isJust (SM.lookup v st.parentOf) && not (SS.contains v pending)
             then walk (SS.insert v pending) st rest
             else if isNothing (SM.lookup v st.parentOf) &&
                     not (any (\p => rootOf env.fuel st.parentOf p == v) (Prelude.toList pending))
                     then walk pending (uniqConsumeTracked env [v] st) rest
                     else walk SS.empty (uniqConsumeTracked env [v] (force consume)) rest
        _ => do
          let (keep, ready) = case (n.instr, n.src) of
                (InstField _ _ _, _) => (pending, st)
                (InstTag, _) => (pending, st)
                (InstGuard _ _ _, _) => (pending, st)
                (InstReset ReleaseFields, [v]) => settle pending v st
                (InstDrop DropFull, [v]) => if independent v then (pending, st) else settle pending v st
                (InstExtCall (BuiltinCall b), vs) =>
                  if canEliminate (builtinExtSym b).effects && independent u && all independent vs
                    then (pending, st) else (SS.empty, force consume)
                (InstExtCall (RustCall nm), vs) =>
                  if isPureSealedRuntime nm && independent u && all independent vs
                    then (pending, st) else (SS.empty, force consume)
                _ => (SS.empty, force consume)
          next <- uniqStep env n ready
          walk keep next rest

record Exits where
  constructor CheckedExits
  requires : Claims
  result : Maybe Grant
  incoming : SM.SortedMap RegionId UniqState

-- Each path has already paid for its jump. Only credits present on
-- every incoming edge survive, with all their outstanding premises.
meetEntries : UniqState -> UniqState -> UniqState
meetEntries x y =
  let held = mapMaybe (\(u, a) => map (\b => (u, everyEdge a b)) (SM.lookup u y.excl)) (SM.toList x.excl) in
  MkUniqState (SM.fromList held) noClaims
    (SS.union x.fromUnique y.fromUnique) (SM.mergeLeft x.parentOf y.parentOf)
    (SM.mergeWith Data.List.union x.childrenOf y.childrenOf) (SM.mergeWith (\a,b => a || b) x.projected y.projected)
    SS.empty

meetExits : Exits -> Exits -> Exits
meetExits x y = CheckedExits (mergeClaims x.requires y.requires) (both x.result y.result)
                            (SM.mergeWith meetEntries x.incoming y.incoming)

exitWith : Claims -> Maybe Grant -> Exits
exitWith c result = CheckedExits c result SM.empty

uniqCheckRgn : Nat -> UniqEnv ds -> RegionId -> UniqState -> Either Refused Exits
uniqCheckRgn Z env rid _ =
  Left (Unresolved env.place (displayFnName env.fnName ++ " region " ++ show rid ++ " revisited during uniqueness check"))
uniqCheckRgn (S k) env rid envΓ0 = case bodyRegion env.body rid of
  Nothing => Right (exitWith envΓ0.claims Nothing)
  Just r => do
    let stStart = if isIsolatedKind r.kind then emptyUniqState
                  else foldl (\acc, a => if a.argMode == Unique && uniqTrackedTy a.argTy
                                           then { excl $= SM.insertWith (\_, old => old) a.argId (entire SS.empty)
                                                , fromUnique $= SS.insert a.argId } acc
                                           else acc) envΓ0 r.args
    envΓ1 <- uniqWalk env stStart r.stmts
    let flushed : Lazy UniqState = flushPending env envΓ1
    exits <- case bodyNode env.body r.term of
      Nothing => Right (exitWith (force flushed).claims Nothing)
      Just term => case term.instr of
        InstReturn =>
          let s = force flushed in
          Right (exitWith s.claims (case term.src of
            [v] => uniqAvailable env s v
            _ => Nothing))
        InstCrash _ _ => Right (exitWith (force flushed).claims (Just (entire SS.empty)))
        InstTailCall callee place => do
          paid <- uniqCheckCall env term.nodeId callee place term.src (force flushed)
          Right (exitWith paid.claims (Just (promised (callee, Nothing))))
        InstSwitch arms defR => do
          let start = { claims := noClaims } envΓ1
          foldlM (\acc, child => map (meetExits acc) (uniqCheckRgn k env child start))
            (exitWith envΓ1.claims (Just (entire SS.empty))) (switchTargets arms defR)
        InstJump target => case bodyRegion env.body target of
          Nothing => Right (exitWith (force flushed).claims Nothing)
          Just jr => do
            let s0 = force flushed
                pairs = zip jr.args term.src
                tracked = filter (uniqTrackedVal env.body) term.src
                shared = sharedOperands env.fuel s0.parentOf tracked
            _ <- when (any (\(a, u) => a.argMode == Unique && shared u) pairs) $
              Left (AtValue env.place env.fnName term.nodeId "aliased operands jumped to Unique join parameter")
            let checkUnique : UniqState -> (BlockArg, UOpId) -> Either Refused UniqState
                checkUnique s (a, u) =
                  if a.argMode == Unique && uniqTrackedTy a.argTy
                    then requireOwner (Shallow []) env u (AtValue env.place env.fnName u "non-exclusive argument jumped to Unique join parameter") s
                    else Right s
            paid <- foldlM checkUnique s0 pairs
            let sRevoked = foldl (\s, (a, u) => case a.argMode of
                                   Unique => if uniqTrackedTy a.argTy then uniqRevoke env.fuel u s else s
                                   Owned  => uniqConsumeTracked env [u] s
                                   Borrow => s) paid pairs
                jSt = foldl (\s, (a, u) =>
                        let isTracked = uniqTrackedTy a.argTy
                            wasExcl = if shared u then Nothing else uniqAvailable env s0 u in
                        case a.argMode of
                          Unique => if isTracked
                                      then { excl $= SM.update (const wasExcl) a.argId, fromUnique $= SS.insert a.argId } s
                                      else s
                          Owned  => if isTracked
                                      then { excl $= SM.update (const wasExcl) a.argId } s
                                      else s
                          Borrow => s) sRevoked pairs
            Right (CheckedExits paid.claims (Just (entire SS.empty)) (SM.singleton target ({ claims := noClaims, pending := SS.empty } jSt)))
        _ => Right (exitWith (force flushed).claims Nothing)
    -- A checked declaration can jump only to an earlier sibling or
    -- an enclosing label. Process each continuation once, after all uses.
    foldlM (\acc, (_, label) => case SM.lookup label acc.incoming of
      Nothing => Right acc
      Just entry => meetExits ({ incoming $= SM.delete label } acc) <$> around env.fuel label entry)
      exits (reverse r.decls)
  where
    -- A loop's back edge returns to its own label. What one round gives up,
    -- the next starts without, so the header keeps what every round keeps.
    around : Nat -> RegionId -> UniqState -> Either Refused Exits
    around rounds label entry = do
      child <- uniqCheckRgn k env label entry
      let Just back = SM.lookup label child.incoming | Nothing => Right child
          held = (meetEntries entry back).excl
          False = all (\(u, a) => maybe False (sameGrant a) (SM.lookup u held)) (SM.toList entry.excl)
            | True => Right ({ incoming $= SM.delete label } child)
      case rounds of
        S more => around more label ({ excl := held } entry)
        Z      => { incoming $= SM.delete label } <$> uniqCheckRgn k env label ({ excl := SM.empty } entry)

uniqCheckFn : LayoutTable -> (FnId -> Bool) -> (lp : LinkedProof PhPostMemory imports m) ->
              CheckedBody PhPostMemory (linkedDeclarations lp) -> Either Refused Claims
uniqCheckFn layouts exported lp cb = do
  let fg = checkedGraph cb
  _ <- traverse_ (\r => traverse_ (\a =>
    if a.argMode == Unique && uniqTrackedNonSumTy a.argTy
      then Left (AtValue (standsAt fg) fg.fnName a.argId "Unique parameter must be a sum type, not a tracked non-sum value")
      else Right ()) r.args) fg.regions
  let params = \fn => fromMaybe [] (linkedBody lp fn >>= (.rootArgs) . checkedGraph)
      env = MkUniqEnv fg.fnName layouts cb params exported (standsAt fg) (S (bodyNodeCount cb + bodyRegionCount cb))
      seed : UniqState -> BlockArg -> UniqState
      seed st (MkBlockArg u (TSum _) Owned) = { excl $= SM.insert u (promised (fg.fnId, Just u)) } st
      seed st (MkBlockArg u (TSum _) Unique) =
        { excl $= SM.insert u (promisedShell (fg.fnId, Just u))
        , fromUnique $= SS.insert u } st
      seed st _ = st
      incoming = if exported fg.fnId then emptyUniqState else foldl seed emptyUniqState (fromMaybe [] fg.rootArgs)
  root <- uniqCheckRgn (S (length fg.regions)) env fg.root incoming
  nested <- traverse (\r => uniqCheckRgn (S (length fg.regions)) env r.rgnId emptyUniqState)
                     (filter (isIsolatedKind . (.kind)) fg.regions)
  _ <- when (any (isJust . SM.leftMost . (.incoming)) (root :: nested)) $
    Left (Unresolved (standsAt fg) (displayFnName fg.fnName ++ " has an unresolved ownership transfer"))
  let claims = foldl (\acc, x => mergeClaims acc x.requires) root.requires nested
  Right ({ proved $= SM.insert (fg.fnId, Nothing) [From Nothing root.result] } claims)

-- Every finite execution crosses an actual incoming edge and a returning
-- branch. Check the union of those obligations once per demanded (port, path).
-- A private `Unique` formal with zero reachable call sites is dead code whose
-- declared contract is vacuously satisfied; uncalled `Owned` formals still fail.
checkClaims : SS.SortedSet Port -> Claims -> Either Refused ()
checkClaims uniquePorts c = visit (256 * (length (SM.keys c.proved) + length (SM.keys c.needed) + 1)) SS.empty c.needed
  where
    pay : Path -> Refused -> Supply -> Either Refused (List (Need, Refused))
    pay path asked (From blame owner) = do
      let why = fromMaybe asked blame
      Just grant <- pure owner | Nothing => Left why
      Right deps <- pure (resolvePathAt (S maxGrantDepth) grant path) | Left i => Left (InField i why)
      Right (map (, why) (Prelude.toList deps))

    visit : Nat -> Premises -> SM.SortedMap Need Refused -> Either Refused ()
    visit Z _ pending = maybe (Right ()) (Left . snd) (SM.leftMost pending)
    visit (S k) seen pending = case SM.pop pending of
      Nothing => Right ()
      Just ((key@(port, path), why), more) => case SM.lookup port c.proved of
        Nothing =>
          if SS.contains port uniquePorts
            then visit k (SS.insert key seen) more
            else Left why
        Just supplies => do
          deps <- concat <$> traverse (pay path why) (reverse supplies)
          let visited = SS.insert key seen
          visit k visited (foldl (\m, (f, asked) => if SS.contains f visited then m else SM.insert f asked m) more deps)

callRefusal : Loc -> FnGraph -> UOpId -> String -> String -> UnsupportedDiag
callRefusal at caller u reason callee = uniqRefuse at caller.fnName u (reason ++ " in call to " ++ callee)

-- The first source call that promises a sole owner, in `fns` or in what only
-- passes reach from them: a force runs a suspension, which makes the call.
promisedWithin : LinkedProof PhPostMemory imports m -> Nat -> SS.SortedSet FnId -> List FnId -> Maybe UnsupportedDiag
promisedWithin _ Z _ _ = Nothing
promisedWithin _ _ _ [] = Nothing
promisedWithin lp (S k) seen (fn :: rest) =
  if SS.contains fn seen then promisedWithin lp k seen rest else case linkedBody lp fn of
    Nothing => promisedWithin lp k seen rest
    Just cb =>
      let fg = checkedGraph cb
          asks = mapMaybe (demand fg) fg.nodes in
      case mapMaybe id asks of
        found :: _ => Just found
        [] => promisedWithin lp k (SS.insert fn seen) (rest ++ mapMaybe (map (.callee) . directCall) fg.nodes)
  where
    demand : FnGraph -> UOpNode -> Maybe (Maybe UnsupportedDiag)
    demand fg nd = do
      (callee, place) <- the (Maybe (FnId, Maybe Loc)) $ case nd.instr of
        InstCall callee place => Just (callee, place)
        InstTailCall callee place => Just (callee, place)
        _ => Nothing
      target <- map checkedGraph (linkedBody lp callee)
      (_, u) <- find ((== Unique) . (.argMode) . fst) (zip (fromMaybe [] target.rootArgs) nd.src)
      Just (map (\at => callRefusal at fg u notOwned (ownershipSubject target.fnName)) place)

tell : LinkedProof PhPostMemory imports m -> (calls : Nat) -> Refused -> UnsupportedDiag
tell lp calls why = case why of
  AtValue at caller u reason => uniqRefuse at caller u reason
  InField i whole => { refusal.what $= (++ (" field " ++ show i)) } (tell lp calls whole)
  Unresolved at what => MkDiag (MkRefusal RefUniqueness what "use a tail call for recursive control flow") at
  AtCall fg place u reason callee =>
    let name = maybe (show callee) (ownershipSubject . (.fnName) . checkedGraph) (linkedBody lp callee) in
    case place of
      Just at => callRefusal at fg u reason name
      -- No one wrote this call, so the source call inside it that asked is named.
      Nothing => fromMaybe (callRefusal (standsAt fg) fg u reason name) (promisedWithin lp calls SS.empty [callee])

-- Retain the per-definition proof inputs of a successful module check.
-- The constructor is private. Claims have the same order as linkedBodies.
export
data Promises : (0 table : LayoutTable) -> (0 m : UIRModule) ->
                (0 linked : LinkedProof PhPostMemory imports m) -> Type where
  Settled : List Claims -> Promises table m linked

settle : (layouts : LayoutTable) -> (m : UIRModule) ->
         (lp : LinkedProof PhPostMemory imports m) ->
         List (Maybe Claims) -> Either UnsupportedDiag (Promises layouts m lp)
settle layouts m lp kept =
  if not (any (any (any (\a => a.argMode == Unique) . (.args)) . (.regions)) m.fns) then Right (Settled [])
  else
    let rootSet = SS.fromList (forget m.roots)
        isExp = flip SS.contains rootSet
        uniquePorts = foldl (\acc, fg =>
          if isExp fg.fnId then acc
          else foldl (\s, a => case a of
                 MkBlockArg u (TSum _) Unique => SS.insert (fg.fnId, Just u) s
                 _ => s) acc (fromMaybe [] fg.rootArgs)) SS.empty m.fns
        bodies = linkedBodies lp
        collect : List (Maybe Claims) -> List (CheckedBody PhPostMemory (linkedDeclarations lp)) ->
                  Either Refused (List Claims)
        collect _ [] = Right []
        collect [] fs = traverse (uniqCheckFn layouts isExp lp) fs
        collect (row :: rs) (fg :: fs) = do
          c <- case row of
            Nothing => uniqCheckFn layouts isExp lp fg
            Just c => Right c
          cs <- collect rs fs
          Right (c :: cs)
        calls = foldl (\n, fg => n + length fg.nodes) 1 m.fns
    in mapFst (tell lp calls) (do
         all <- collect kept bodies
         _ <- checkClaims uniquePorts (foldl mergeClaims noClaims all)
         Right (Settled all))

export
checkUniquenessPromises : (layouts : LayoutTable) -> (m : UIRModule) ->
                          (lp : LinkedProof PhPostMemory imports m) ->
                          Either UnsupportedDiag (Promises layouts m lp)
checkUniquenessPromises layouts m lp = settle layouts m lp []

-- An identical row consults only the root argument lists of its callees,
-- including the argument IDs to which ownership grants are attached.
-- Always settle the union anew, so an edited supply invalidates its users.
export
recheckPromises : (layouts : LayoutTable) -> (m : UIRModule) ->
  (prior : LinkedProof PhPostMemory imports m) -> Promises layouts m prior ->
  (cap : Bound Functions) -> (fs : List FnGraph) -> DeltaRow m.fns fs ->
  (lp : LinkedProof PhPostMemory imports (MkUIRModule m.roots cap m.sums m.closures fs)) ->
  Either UnsupportedDiag (Promises layouts (MkUIRModule m.roots cap m.sums m.closures fs) lp)
recheckPromises layouts m prior (Settled old) cap fs delta lp =
  settle layouts (MkUIRModule m.roots cap m.sums m.closures fs) lp (align m.fns fs delta old)
  where
    sameArgs : UOpNode -> Bool
    sameArgs n = case directCall n of
      Nothing => True
      Just c => (linkedBody prior c.callee >>= (.rootArgs) . checkedGraph) ==
                (linkedBody lp c.callee >>= (.rootArgs) . checkedGraph)
    align : (xs, ys : List FnGraph) -> DeltaRow xs ys -> List Claims -> List (Maybe Claims)
    align _ _ _ [] = []
    align [] [] DeltaNil _ = []
    align _ _ DeltaAdd _ = []
    align (_ :: xs) ys (DeltaDrop d) (_ :: cs) = align xs ys d cs
    align (_ :: xs) (_ :: ys) (DeltaReplace d) (_ :: cs) = Nothing :: align xs ys d cs
    align (_ :: xs) (g :: ys) (DeltaKeep d) (c :: cs) =
      (if all sameArgs g.nodes then Just c else Nothing) :: align xs ys d cs
