-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Exact Perceus DUP/DROP insertion, FBIP Reset+Reuse pairing (same-region and
||| cross-region switch-arm trees using target-exact 2-pass physical cell byte
||| sizes from `UOp.Pass.Layout`), dead-parameter stripping, uniqueness
||| promise verification, and top-level `runMemoryPass` orchestration on `Linear.ST`.
module UOp.Pass.Perceus

import Array.Core
import Data.Bits
import Data.DPair
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.SortedMap
import Linear.ST
import UOp.DisplayName
import UOp.Arena
import UOp.Switch
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Types
import UOp.Typed
import UOp.Pass.Demand
import UOp.Pass.ExpandReuse
import UOp.Pass.Layout
import UOp.Pass.OptNotes
import UOp.Pass.InlineUtil
import UOp.Pass.STTables
import UOp.Pass.Tail
import public UOp.Pass.Borrow
import public UOp.Pass.PerceusLive

%hide Prelude.(>>)
%default total

-- Memory pass statistics & mutable counters

public export
record MemoryStats where
  constructor MkMemoryStats
  borrowParams, dupsInserted, dropsInserted, resetsInserted, reusesPaired : Nat

public export
Eq MemoryStats where
  a == b = a.borrowParams == b.borrowParams && a.dupsInserted == b.dupsInserted
        && a.dropsInserted == b.dropsInserted && a.resetsInserted == b.resetsInserted
        && a.reusesPaired == b.reusesPaired

public export
Show MemoryStats where
  show s = "MemoryStats{borrow=" ++ show s.borrowParams ++ ", dups=" ++ show s.dupsInserted
        ++ ", drops=" ++ show s.dropsInserted ++ ", resets=" ++ show s.resetsInserted
        ++ ", reuses=" ++ show s.reusesPaired ++ "}"

public export zeroMemoryStats : MemoryStats
zeroMemoryStats = MkMemoryStats 0 0 0 0 0

record MemCounters (0 s : Type) where
  constructor MkMemCounters
  dupsRef, dropsRef, resetsRef, reusesRef : STRef s Nat

newMemCounters : MemoryStats -> ST s (MemCounters s)
newMemCounters st = do
  d1 <- newSTRef st.dupsInserted; d2 <- newSTRef st.dropsInserted
  r1 <- newSTRef st.resetsInserted; r2 <- newSTRef st.reusesPaired
  pure (MkMemCounters d1 d2 r1 r2)

readMemStats : Nat -> MemCounters s -> ST s MemoryStats
readMemStats bCnt c = do
  dups <- readSTRef c.dupsRef; drops <- readSTRef c.dropsRef
  resets <- readSTRef c.resetsRef; reuses <- readSTRef c.reusesRef
  pure (MkMemoryStats bCnt dups drops resets reuses)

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

-- 1. Exact Perceus DUP/DROP insertion in flat Linear.ST
--    Uses one reusable `lastNeed : STIdTable UOpId s Nat` per scope instead of
--    allocating one BitSet per statement (O(S + |uses|) time & O(1) queries).

record FnMutEnv (0 s : Type) where
  constructor MkFnMutEnv
  fnName            : String
  retTy             : Ty
  defs              : STMap UOpId s Definition
  rgnTbl            : STMap RegionId s RegionNode
  nextIdRef         : STRef s (Bound Definitions)
  newNodesVec       : STVec s UOpNode
  rgnCount          : Nat
  rgnCap            : Bound Regions
  paramCtors        : List (UOpId, Nat)
  counters          : MemCounters s
  optNotes          : OptNoteLog s

putResultST : FnMutEnv s -> UOpNode -> ST s ()
putResultST env n = insertST env.defs n.nodeId (Result n)

freshResultIdST : FnMutEnv s -> ST s UOpId
freshResultIdST env = allotST env.nextIdRef

appendNodeST : FnMutEnv s -> CheckedNode role -> ST s ()
appendNodeST env checked = do
  putResultST env checked.node
  _ <- pushSTVec env.newNodesVec checked.node
  pure ()

appendDropST : FnMutEnv s -> RegionId -> UOpId -> DropKind -> ST s UOpId
appendDropST env home val kind = do
  nid <- freshResultIdST env
  appendNodeST env (mkStmtNode nid TUnit home [val] (InstDrop kind))
  modifySTRef env.counters.dropsRef S
  pure nid

emitDupST : FnMutEnv s -> RegionId -> UOpId -> STVec s UOpId -> ST s ()
emitDupST env home val outStmts = do
  ty <- map (map defTy) (lookupST env.defs val)
  whenJustST ty (\t => unlessST (isStrictlyLinearTy t) $ do
    nid <- freshResultIdST env
    appendNodeST env (mkStmtNode nid TUnit home [val] InstDup)
    modifySTRef env.counters.dupsRef S; _ <- pushSTVec outStmts nid; pure ())

emitDropST : FnMutEnv s -> RegionId -> UOpId -> STVec s UOpId -> ST s ()
emitDropST env home val outStmts = do
  ty <- map (map defTy) (lookupST env.defs val)
  whenJustST ty (\t => do
    nid <- appendDropST env home val (dropKindForTy t)
    _ <- pushSTVec outStmts nid; pure ())

runPerceusForScopeST : CalleeModes -> FnIndexST s -> FnMutEnv s -> RegionId -> ST s ()
runPerceusForScopeST calls idx env scopeRoot = do
  sc <- analyzePerceusScopeST calls idx scopeRoot
  let nCap = idx.nodeCap
  ownedAtEntry <- newSTTable idx.rgnCap
  qVec <- newSTVec (max 4 (length sc.scopeRgns)); qHead <- newSTRef (the Nat 0)
  rootOwn <- newSTBitSet nCap
  insertST ownedAtEntry scopeRoot rootOwn
  _ <- pushSTVec qVec scopeRoot
  lastNeed <- newSTIdTable nCap (the Nat 0); lnDirty <- newSTVec 32; termLive <- newSTBitSet nCap
  markStk <- newSTVec 32; stmtNeed <- newSTBitSet nCap; needDirty <- newSTVec 16
  outStmts <- newSTVec 32; borAtTail <- newSTBitSet nCap; liveAny <- newSTBitSet nCap; keepAcross <- newSTBitSet nCap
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
            _ <- pushSTVec qVec childR
            pure ()
  let setLastNeed : UOpId -> Nat -> ST s ()
      setLastNeed u tag = do
        prev <- map (fromMaybe 0) (readIdTable lastNeed u)
        whenST (tag > prev) $ do
          whenST (prev == 0) (do _ <- pushSTVec lnDirty u; pure ())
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
  let emitBranchTerm : RegionId -> RegionNode -> STSet UOpId s -> List RegionId -> ST s ()
      emitBranchTerm r rn owned children = do
        clearAllST liveAny
        forEachST children (\cr => do
          inSc <- testBitST sc.scopeSet cr
          whenST inSc (do mL <- scopeLiveInST sc cr; whenJustST mL (unionInPlaceST liveAny)))
        dropDeadKeepMask r owned (Just liveAny)
        forEachST children (\cr => enqueueChild cr (Just owned) False)
        stmts' <- toListSTVec outStmts
        insertST env.rgnTbl r (insertBindings rn stmts')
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
              whenJustST (childBodyOf sn) (\bR => do
                inSc <- testBitST sc.scopeSet bR
                whenST inSc $ do
                  mBl <- scopeLiveInST sc bR; mBr <- lookupST env.rgnTbl bR
                  let bPs = maybe [] (.params) mBr
                  whenJustST mBl (\bl => forEachBitST bl (\u => unlessST (elem u bPs) (setLastNeed u j1))))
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
                unlessST s (setBitST stmtNeed c >> (do _ <- pushSTVec needDirty c; pure ())))
              mChildLiveInfo <- case mChildBody of
                Nothing => pure Nothing
                Just bR => do
                  inSc <- testBitST sc.scopeSet bR
                  ifST inSc
                    (do mBl <- scopeLiveInST sc bR; mBr <- lookupST env.rgnTbl bR
                        pure (map (\bl => (bl, maybe [] (.params) mBr)) mBl))
                    (pure Nothing)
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
              _ <- pushSTVec outStmts sid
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
                stmts' <- toListSTVec outStmts; insertST env.rgnTbl r (insertBindings rn stmts')
              InstTailCall nm => do
                clearAllST borAtTail
                forEachST termRoles.borrowed (markLiveIntoST idx sc borAtTail markStk)
                demote <- intersectsST owned borAtTail
                consumeWithPred r termRoles owned (testBitST borAtTail)
                ifST demote
                  (do dropDeadKeepMask r owned (Just borAtTail)
                      putResultST env
                        (mkStmtNode termCopy.nodeId env.retTy termCopy.home termCopy.src (InstCall nm) {result = Refl}).node
                      _ <- pushSTVec outStmts rn.term
                      retId <- freshResultIdST env
                      appendNodeST env (mkTermNode retId r [rn.term] InstReturn)
                      dropDeadKeepMask r owned Nothing
                      stmts' <- toListSTVec outStmts
                      insertST env.rgnTbl r (insertBindings ({ term := retId } rn) stmts'))
                  (do dropDeadKeepMask r owned Nothing
                      stmts' <- toListSTVec outStmts; insertST env.rgnTbl r (insertBindings rn stmts'))
              InstSwitch arms defR => emitBranchTerm r rn owned (switchTargets arms defR)
              InstJump targetR => do
                clearAllST keepAcross
                unionChildMinusParamsIntoST idx sc targetR keepAcross
                consumeWithPred r termRoles owned (testBitST keepAcross)
                dropDeadKeepMask r owned (Just keepAcross)
                enqueueChild targetR (Just owned) True
                stmts' <- toListSTVec outStmts; insertST env.rgnTbl r (insertBindings rn stmts')
              _ => do stmts' <- toListSTVec outStmts; insertST env.rgnTbl r (insertBindings rn stmts'))
          nLn <- lenSTVec lnDirty
          forRangeST 0 nLn (\di => do mu <- readSTVec lnDirty di; whenJustST mu (\u => writeIdTable lastNeed u 0))
          clearSTVec lnDirty))
      pure True

-- 2. FBIP Reset+Reuse pairing using target-exact 2-pass physical cell sizes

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

cellBytes : SumLayoutInfo -> Nat -> Maybe Nat
cellBytes si cid = do
  if not (sumHasHeapCell si.repr) then Nothing else do
    cl <- findCtor cid si
    if ctorIsAtom cl then Nothing else Just (ctorTotalBytes cl)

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
reuseScope (Just p) u (Result n) with (p == u) proof same
  _ | False = KeepConstructor
  _ | True with (n.instr) proof fresh
    _ | InstCon sid cid FreshCell with (n.nodeId == u) proof issued
      _ | True = Unobserved (AtBirth n sid cid fresh (ordinalInjective (equalNatSound n.nodeId.ordinal u.ordinal issued))
                                     (cong Just (ordinalInjective (equalNatSound p.ordinal u.ordinal same))))
      _ | False = KeepConstructor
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
                      (findKnownCtorIdST si (resultAtST env.defs) (lookupST env.rgnTbl) (S env.rgnCount) nd.home x)
          | Nothing => whenST (sumHasHeapCell si.repr)
                         (emitOptNoteST env.optNotes PassPerceusReuse env.fnName (SubjNode x) (OptDeclined DeclReuseUnknownTag))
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
  RetireFresh : {0 cell : DropCell} -> (0 unused : Unpublished cell.priorStmt cell.dead) ->
                License cell sid cid 0

0 repurpose : (cell : DropCell) -> (sid,cid : Nat) ->
              Either ((cell.info.sumId /= sid) = True) ((cell.sourceCid /= cid) = True) ->
              License cell sid cid bits -> (Unpublished cell.priorStmt cell.dead, bits = 0)
repurpose cell sid _ (Left diff) (UpdateCell same _) =
  absurd (UOp.Switch.apart cell.info.sumId sid diff same)
repurpose cell _ cid (Right diff) (UpdateCell _ same) =
  absurd (UOp.Switch.apart cell.sourceCid cid diff same)
repurpose _ _ _ _ (RetireFresh unused) = (unused, Refl)

record Candidate (0 cell : DropCell) where
  constructor Reusable
  construct : UOpNode
  targetSid, targetCid : Nat
  mask : Bits64
  0 freshTarget : construct.instr = InstCon targetSid targetCid FreshCell
  0 authorized : License cell targetSid targetCid mask

enqueueCandidate : {0 cell : DropCell} -> STRef s (List (Candidate cell)) -> Candidate cell -> ST s ()
enqueueCandidate choices item =
  modifySTRef choices (\cs => case cs of
    [] => [item]
    c :: _ => if item.mask == 0 then cs
              else if c.mask == 0 then [item]
              else item :: cs)

consider : FnMutEnv s -> (cell : DropCell) -> STRef s (List (Candidate cell)) -> UOpNode -> ST s ()
consider env cell choices n with (n.instr) proof fresh
  _ | InstCon sid cid FreshCell with (cell.eligibility)
    _ | Unobserved unused = enqueueCandidate choices (Reusable n sid cid 0 fresh (RetireFresh unused))
    _ | KeepConstructor with (cell.info.sumId == sid) proof valid
      _ | False = pure ()
      _ | True with (cell.sourceCid == cid) proof same
        _ | False = pure ()
        _ | True = do
          mask <- reuseUnchangedMaskST env.defs cell.dead cell.info cid n.src
          enqueueCandidate choices (Reusable n sid cid mask fresh
            (UpdateCell (equalNatSound cell.info.sumId sid valid) (equalNatSound cell.sourceCid cid same)))
  _ | _ = pure ()

-- Single candidates need no score. Competing masks are immutable
-- machine words. Prefer the earlier statement on a tie, since the
-- pool was accumulated in reverse order.
choose : {0 cell : DropCell} -> List (Candidate cell) -> Maybe (Candidate cell)
choose [] = Nothing
choose [only] = Just only
choose (c :: rest@(_ :: _)) =
  Just (fst (foldl better (c, countBits64 c.mask) rest))
  where
    better : {0 cell : DropCell} ->
             (Candidate cell, Bits64) -> Candidate cell -> (Candidate cell, Bits64)
    better old new = let score = countBits64 new.mask in
      if score >= snd old then (new, score) else old

rewriteConToReuseST : FnMutEnv s -> (cell : DropCell) -> Candidate cell -> ST s ()
rewriteConToReuseST env cell (Reusable n sid cid mask _ _) = do
  putResultST env (mkStmtNode n.nodeId (TSum sid) n.home (cell.release.nodeId :: n.src)
                              (InstReuse sid cid (TryReuse mask))).node
  modifySTRef env.counters.reusesRef S

-- Same-region pairing using per-byte-size-class `STTable s (STVec s (Nat, UOpId))` pools
pairSameRegionST : FnMutEnv s -> LayoutTable -> RegionId -> ST s ()
pairSameRegionST env layouts rgnId = do
  mRn <- lookupST env.rgnTbl rgnId
  whenJustST mRn (\rn => do
    consBySize <- newSTTable 64; hasDropRef <- newSTRef False; hasConRef <- newSTRef False; idxRef <- newSTRef (the Nat 0)
    forEachST rn.stmts (\s => do
      i <- readSTRef idxRef; writeSTRef idxRef (S i)
      mNd <- resultAtST env.defs s
      whenJustST mNd (\nd => do
        whenST (isJust (isFullDropNode nd)) (writeSTRef hasDropRef True)
        whenJustST (conReuseBytes layouts nd) (\sz => do
          writeSTRef hasConRef True
          mPool <- lookupST consBySize sz
          pool <- case mPool of Just p => pure p; Nothing => do p <- newSTVec 4; insertST consBySize sz p; pure p
          _ <- pushSTVec pool (i, s); pure ())))
    hd <- readSTRef hasDropRef; hc <- readSTRef hasConRef
    whenST (hd && hc) $ do
      visitDrops env layouts rn.stmts $ \i,cell => do
        Just pool <- lookupST consBySize cell.bytes
          | Nothing => emitOptNoteST env.optNotes PassPerceusReuse env.fnName (SubjNode cell.dead)
                         (OptDeclined (DeclReuseNoMatchingCon cell.bytes))
        choices <- newSTRef {a = List (Candidate cell)} []; pLen <- lenSTVec pool
        forRangeST 0 pLen $ \pi => do
          Just (j,cId) <- readSTVec pool pi | Nothing => pure ()
          whenST (j > i) $ do
            Just con <- resultAtST env.defs cId | Nothing => pure ()
            consider env cell choices con
        Just con <- map choose (readSTRef choices)
          | Nothing => emitOptNoteST env.optNotes PassPerceusReuse env.fnName (SubjNode cell.dead)
                         (OptDeclined DeclReuseCtorMismatch)
        emitOptNoteST env.optNotes PassPerceusReuse env.fnName (SubjNode cell.dead)
          (OptApplied (AppPerceusReuseSame cell.bytes))
        turnDropToResetST env cell
        rewriteConToReuseST env cell con)

switchArmTargetsST : FnMutEnv s -> RegionId -> ST s (List RegionId)
switchArmTargetsST env rgnId = do
  Just rn <- lookupST env.rgnTbl rgnId | Nothing => pure []
  Just n <- resultAtST env.defs rn.term | Nothing => pure []
  let InstSwitch arms defR = n.instr | _ => pure []
  pure (switchTargets arms defR)

-- When a region declares a single `RgnJoin` that strictly post-dominates its
-- pre-join switch tree (every non-crash leaf jumps to that join and no
-- pre-join arm allocates a matching cell), an unconsumed reuse token flows
-- through every pre-join arm straight into the join without being dropped.
postDomJoinST : FnMutEnv s -> LayoutTable -> Nat -> Maybe Nat -> RegionId -> ST s (Maybe RegionId)
postDomJoinST env layouts bytes minDeclPos rgnId = do
  Just rn <- lookupST env.rgnTbl rgnId | Nothing => pure Nothing
  let [(declPos, jId)] = rn.decls | _ => pure Nothing
  let True = maybe True (\req => declPos >= req) minDeclPos | False => pure Nothing
  Just jRn <- lookupST env.rgnTbl jId | Nothing => pure Nothing
  let True = jRn.kind == RgnJoin && jRn.parent == Just rgnId | False => pure Nothing
  Just termNd <- resultAtST env.defs rn.term | Nothing => pure Nothing
  case termNd.instr of
    InstJump dst => pure (if dst == jId then Just jId else Nothing)
    InstSwitch arms defR => do
      let seeds = switchTargets arms defR
      ifST (isNil seeds) (pure Nothing) $ do
        chk <- newSTVec 8
        forEachST seeds (\a => do _ <- pushSTVec chk a; pure ())
        okRef <- newSTRef True
        hitJRef <- newSTRef False
        whileFuelST (S env.rgnCount) $ do
          ok <- readSTRef okRef
          ifST (not ok) (pure False) $ do
            Just aId <- popSTVec chk | Nothing => pure False
            Just aRn <- lookupST env.rgnTbl aId | Nothing => (writeSTRef okRef False >> pure False)
            ifST (aRn.kind /= RgnSwitchArm || not (isNil aRn.decls))
              (writeSTRef okRef False >> pure False) $ do
                hasCon <- hasMatchingConST aRn.stmts
                ifST hasCon (writeSTRef okRef False >> pure False) $ do
                  Just aTerm <- resultAtST env.defs aRn.term
                    | Nothing => (writeSTRef okRef False >> pure False)
                  case aTerm.instr of
                    InstJump dst =>
                      ifST (dst == jId)
                        (writeSTRef hitJRef True >> pure True)
                        (writeSTRef okRef False >> pure False)
                    InstCrash _ _ => pure True
                    InstSwitch aArms aDef => do
                      let kids = switchTargets aArms aDef
                      ifST (isNil kids)
                        (writeSTRef okRef False >> pure False)
                        (forEachST kids (\k => do _ <- pushSTVec chk k; pure ()) >> pure True)
                    _ => writeSTRef okRef False >> pure False
        ok <- readSTRef okRef
        hitJ <- readSTRef hitJRef
        rem <- lenSTVec chk
        pure (if ok && hitJ && rem == 0 then Just jId else Nothing)
    _ => pure Nothing
  where
    hasMatchingConST : List UOpId -> ST s Bool
    hasMatchingConST [] = pure False
    hasMatchingConST (s :: ss) = do
      mNd <- resultAtST env.defs s
      case mNd of
        Just nd => if conReuseBytes layouts nd == Just bytes then pure True else hasMatchingConST ss
        Nothing => hasMatchingConST ss

crossNextRegionsST : FnMutEnv s -> LayoutTable -> Nat -> Maybe Nat -> RegionId -> ST s (List RegionId)
crossNextRegionsST env layouts bytes minDeclPos rgnId = do
  mJoin <- postDomJoinST env layouts bytes minDeclPos rgnId
  case mJoin of
    Just jId => pure [jId]
    Nothing => switchArmTargetsST env rgnId

findBestConInArmST : FnMutEnv s -> LayoutTable -> (cell : DropCell) ->
                     List UOpId -> ST s (Maybe (Candidate cell))
findBestConInArmST env layouts cell stmts = do
  choices <- newSTRef []
  forEachST stmts (\s => do
    mCNd <- resultAtST env.defs s
    whenJustST mCNd (\cNd => do
      whenST (conReuseBytes layouts cNd == Just cell.bytes) (consider env cell choices cNd)))
  map choose (readSTRef choices)

-- Each switch lists distinct children and each arm has one lexical
-- parent. Stop a path at its first reuse. In reverse parent order,
-- a split carrying the token either spends it below or drops it at
-- entry to each inactive sibling. No token exists for an empty plan.
pairCrossRegionST : FnMutEnv s -> LayoutTable ->
                    STSet RegionId s -> STVec s RegionId ->
                    STVec s (RegionId, List RegionId) -> RegionId -> ST s ()
pairCrossRegionST env layouts active work parents rgnId = do
  Just rn <- lookupST env.rgnTbl rgnId | Nothing => pure ()
  rootSw <- switchArmTargetsST env rgnId
  let hasRoot = not (isNil rootSw) || length rn.decls == 1
  whenST hasRoot $ do
    visitDrops env layouts rn.stmts $ \dropIdx,cell => do
      rootArms <- crossNextRegionsST env layouts cell.bytes (Just (S dropIdx)) rgnId
      unlessST (isNil rootArms) $ do
        clearAllST active; clearSTVec work; clearSTVec parents
        hits <- newSTRef {a = List (Candidate cell)} []
        descend rgnId rootArms
        whileFuelST (S env.rgnCount) $ do
          Just cr <- popSTVec work | Nothing => pure False
          Just arm <- lookupST env.rgnTbl cr | Nothing => pure True
          hit <- findBestConInArmST env layouts cell arm.stmts
          case hit of
            Just con => setBitST active cr >> modifySTRef hits (con ::)
            Nothing => descend cr !(crossNextRegionsST env layouts cell.bytes Nothing cr)
          pure True
        chosen <- readSTRef hits
        ifST (isNil chosen)
          (emitOptNoteST env.optNotes PassPerceusReuse env.fnName (SubjNode cell.dead)
             (OptDeclined (DeclReuseNoMatchingCon cell.bytes))) $ do
          emitOptNoteST env.optNotes PassPerceusReuse env.fnName (SubjNode cell.dead)
            (OptApplied (AppPerceusReuseCross cell.bytes))
          turnDropToResetST env cell
          forEachST chosen (rewriteConToReuseST env cell)
          forDownST !(lenSTVec parents) $ \i => do
            Just (parent,arms) <- readSTVec parents i | Nothing => pure ()
            whenST !(anyInBitSetST active arms) $ do
              setBitST active parent
              forEachST arms $ \cr => do
                False <- testBitST active cr | True => pure ()
                Just arm <- lookupST env.rgnTbl cr | Nothing => pure ()
                dropTok <- appendDropST env cr cell.release.nodeId DropMaybeToken
                insertST env.rgnTbl cr (insertBindings arm (dropTok :: arm.stmts))
  where
    descend : RegionId -> List RegionId -> ST s ()
    descend _ [] = pure ()
    descend r arms = do
      _ <- pushSTVec parents (r,arms)
      forEachST (reverse arms) (\cr => do _ <- pushSTVec work cr; pure ())

runReusePairingOnEnvST : FnMutEnv s -> LayoutTable -> List RegionId -> ST s ()
runReusePairingOnEnvST env layouts rgnIds = do
  forEachST rgnIds (pairSameRegionST env layouts)
  active <- newSTBitSet env.rgnCap
  workVec <- newSTVec 16; orderVec <- newSTVec 16
  forEachST rgnIds (pairCrossRegionST env layouts active workVec orderVec)

materializeFnST : FnGraph -> STMap UOpId s Definition -> STMap RegionId s RegionNode -> STVec s UOpNode -> ST s FnGraph
materializeFnST fg nTbl rTbl newVec = do
  nNew <- lenSTVec newVec
  outNodes <- newSTVec (length fg.nodes + nNew)
  forEachST fg.nodes (\nd => do m <- resultAtST nTbl nd.nodeId; _ <- pushSTVec outNodes (fromMaybe nd m); pure ())
  forRangeST 0 nNew (\i => do
    mN <- readSTVec newVec i
    whenJustST mN (\nd => do m <- resultAtST nTbl nd.nodeId; _ <- pushSTVec outNodes (fromMaybe nd m); pure ()))
  outRgns <- newSTVec (length fg.regions)
  forEachST fg.regions (\rn => do m <- lookupST rTbl rn.rgnId; _ <- pushSTVec outRgns (fromMaybe rn m); pure ())
  ns' <- toListSTVec outNodes; rs' <- toListSTVec outRgns
  pure ({ nodes := ns', regions := rs' } fg)

-- 3. Each occurrence keeps its formal alive until its exact receiving slot
-- disappears. A forwarding cycle with no initial deletion stays intact.
record Formals (0 ds : Demands) where
  constructor Slots
  first, arity : Nat
  args : List BlockArg
  0 ownerGraph : FnGraph
  0 removable : canStripParams ds ownerGraph.fnName = True
  0 root : ownerGraph.rootArgs = Just args
  0 width : arity = length args

indexFormals : (ds : Demands) -> (StrMap (Formals ds), Nat)
indexFormals ds = foldl add (smEmpty, 0) (demandProgram ds).fns
  where
    add : (StrMap (Formals ds), Nat) -> FnGraph -> (StrMap (Formals ds), Nat)
    add acc@(names, next) f with (canStripParams ds f.fnName) proof ok
      _ | False = acc
      _ | True with (f.rootArgs) proof found
        _ | Just (x :: xs) =
          let row = Slots next (length (x :: xs)) (x :: xs) f ok found Refl
          in (smInsert f.fnName row names, next + row.arity)
        _ | _ = acc

-- An unused capture beside an exclusive argument can otherwise keep
-- an alias alive across the transfer that needs the exclusive credit.
omissible : BlockArg -> Bool
omissible (MkBlockArg _ ty Owned) = not (isStrictlyLinearTy ty)
omissible _ = False

data Projection : Nat -> (0 formals : List BlockArg) -> Type where
  Rest : Projection n bs
  Save : Projection n bs -> Projection (S n) (b :: bs)
  Omit : (0 permit : omissible b = True) -> Projection n bs -> Projection (S n) (b :: bs)

project : (xs : List a) -> Projection (length xs) bs -> List a
project xs Rest = xs
project (x :: xs) (Save ps) = x :: project xs ps
project (_ :: xs) (Omit _ ps) = project xs ps

0 protect : BlockArg -> List BlockArg -> List BlockArg
protect x rest = if omissible x then rest else x :: rest

0 obligations : List BlockArg -> List BlockArg
obligations [] = []
obligations (x :: xs) = protect x (obligations xs)

0 ignored : (x : BlockArg) -> (xs : List BlockArg) ->
            omissible x = True -> xs = protect x xs
ignored x xs permit with (omissible x)
  ignored x xs Refl | True = Refl
  ignored x xs Refl | False impossible

-- Every borrow, exclusive argument and linear token survives in order.
0 preservesObligations : (xs : List BlockArg) -> (ps : Projection (length xs) xs) ->
                         obligations (project xs ps) = obligations xs
preservesObligations xs Rest = Refl
preservesObligations (x :: xs) (Save ps) =
  cong (protect x) (preservesObligations xs ps)
preservesObligations (x :: xs) (Omit permit ps) =
  trans (preservesObligations xs ps) (ignored x (obligations xs) permit)

omitSlot : (b : BlockArg) -> Projection n bs -> Projection (S n) (b :: bs)
omitSlot b ps with (omissible b) proof permit
  _ | True = Omit permit ps
  _ | False = Save ps

projections : STWorklist Nat s VisitOnce -> Nat -> (xs : List BlockArg) -> ST s (Projection (length xs) xs)
projections _ _ [] = pure Rest
projections dead i (x :: xs) = do
  more <- projections dead (S i) xs
  if !(isVisited dead i) then pure (omitSlot x more)
    else pure (case more of Rest => Rest; _ => Save more)

record CallMask where
  constructor MaskFor
  arity : Nat
  0 formals : List BlockArg
  edits : Projection arity formals

MaskTable : Type
MaskTable = StrMap CallMask

select : MaskTable -> String -> (xs : List a) -> Maybe (List a)
select masks name xs = case smLookup name masks of
  Just (MaskFor n _ ps) => applyAt n ps
  Nothing => Nothing
  where
    applyAt : (n : Nat) -> Projection n bs -> Maybe (List a)
    applyAt n ps with (n == length xs) proof eq
      _ | True = Just (project xs (replace {p=(\k => Projection k bs)} (equalNatSound n (length xs) eq) ps))
      _ | False = Nothing

-- Only operands of linked direct transfers may disappear. Other uses keep
-- their full count, including captures, ordered effects and explicit drops.
usesOf : StrMap (Formals d) -> STIdTable Nat s Nat -> STNatMap s (List Nat) -> FnGraph -> ST s ()
usesOf names uses callers f = do
  Just root <- pure (smLookup f.fnName names) | Nothing => pure ()
  ids <- newSTNatMap (definitionCapacity f)
  -- Protected positions keep an irreducible use. A forwarding caller
  -- cannot lose its actual while the receiving formal still exists.
  _ <- foldListST (\k, a => do
    insertNatMap ids a.argId k
    unlessST (omissible a) (modifyIdTable uses k S)
    pure (S k)) root.first root.args
  forEachST f.nodes $ \n => do
    let dst = do
          ct <- directCall n
          target <- smLookup ct.callee names
          if length n.src == target.arity then Just target.first else Nothing
    _ <- foldListST (\pos, u => do
      Just k <- lookupNatMap ids u | Nothing => pure (map S pos)
      modifyIdTable uses k S
      whenJustST pos (\j => consNatMap callers j k)
      pure (map S pos)) dst n.src
    pure ()

prepareCalls : Demands -> UIRModule
prepareCalls demands =
  let m = demandProgram demands
      (names, count) = indexFormals demands
  in runST (\s => do
    uses <- newSTIdTable {s} count Z
    callers <- newSTNatMap count
    forEachST m.fns (usesOf names uses callers)
    dead <- newVisitWorklist count
    forRangeST 0 count (\k => do
      Just 0 <- readIdTable uses k | _ => pure ()
      _ <- pushWorklist dead k; pure ())
    drainVisitOnce dead $ \j => do
      edges <- lookupNatMapOr callers j []
      forEachST edges $ \k => do
        Just (S n) <- readIdTable uses k | _ => pure ()
        writeIdTable uses k n
        whenST (n == 0) (do _ <- pushWorklist dead k; pure ())
    masks <- collect dead names smEmpty
    case masks of
      SME => pure m
      _ => pure ({ fns $= map (projectCalls masks) } m))
  where
    collect : STWorklist Nat s VisitOnce -> StrMap (Formals demands) -> MaskTable -> ST s MaskTable
    collect dead SME acc = pure acc
    collect dead (SMT _ l _ name slot r) acc = do
      masks <- collect dead l acc
      ps <- projections dead slot.first slot.args
      collect dead r $ case ps of
        Rest => masks
        _ => smInsert name (MaskFor slot.arity slot.args (replace {p=(\k => Projection k slot.args)} (sym slot.width) ps)) masks

    projectCalls : MaskTable -> FnGraph -> FnGraph
    projectCalls masks f = { nodes $= map strip, regions $= map binders } f
      where
        binders : RegionNode -> RegionNode
        binders r = if r.rgnId /= f.root then r else
          maybe r (\xs => { args := xs } r) (select masks f.fnName r.args)
        strip : UOpNode -> UOpNode
        strip n = fromMaybe n $ do
          ct <- directCall n
          xs <- select masks ct.callee n.src
          pure (retargetCall n ct.callee xs)

public export
eliminateDeadParams : UIRModule -> UIRModule
eliminateDeadParams = prepareCalls . observeCalls

-- 4. Uniqueness promise verification (`in_place` / `Unique` parameter checks)

public export
record UniquenessRefusal where
  constructor MkUniquenessRefusal
  what, guidance : String

public export
Eq UniquenessRefusal where
  a == b = a.what == b.what && a.guidance == b.guidance

public export
uniquenessDiagnostic : String -> UniquenessRefusal -> String
uniquenessDiagnostic source r =
  "unsupported (uniqueness): " ++ r.what ++ "\n  where: " ++ source ++
  ":0:0\n  why: uniqueness\n  guidance: " ++ r.guidance

public export
Show UniquenessRefusal where
  show = uniquenessDiagnostic "<module>"

-- A single live constructor refines an obligation. Different constructors
-- meet at the full sum. Missing evidence never removes an incoming edge.
data Domain = EveryCtor | AtCtor Nat

cover : Domain -> Domain -> Domain
cover (AtCtor a) (AtCtor b) = if a == b then AtCtor a else EveryCtor
cover _ _ = EveryCtor

restricts : Domain -> Domain -> Bool
restricts (AtCtor a) (AtCtor b) = a /= b
restricts _ _ = False

0 Accepts : Domain -> Nat -> Type
Accepts EveryCtor _ = ()
Accepts (AtCtor a) x = a = x

0 notExcluded : (a,b : Domain) -> Accepts a x -> Accepts b x -> restricts a b = True -> Void
notExcluded (AtCtor i) (AtCtor j) ai bj diff =
  UOp.Switch.apart i j diff (trans ai (sym bj))
notExcluded EveryCtor _ _ _ Refl impossible
notExcluded (AtCtor _) EveryCtor _ _ Refl impossible

-- Field type and index do not identify the constructor whose
-- ownership is transferred. Each step must name the observed tag.
data Identifies : Domain -> Nat -> Type where
  KnownField : (0 agrees : {x : Nat} -> Accepts d x -> c = x) -> Identifies d c
  MissingField : Identifies d c

identify : (d : Domain) -> (c : Nat) -> Identifies d c
identify EveryCtor _ = MissingField
identify (AtCtor t) c with (t == c) proof equal
  _ | True = KnownField {d = AtCtor t} {c} (\prf => trans (sym (equalNatSound t c equal)) prf)
  _ | False = MissingField

-- A slot is scheduled once at a single constructor and at most once
-- again at the whole sum. A later refinement can never narrow a visit.
record Pressure (0 s : Type) where
  constructor Needed
  -- Keep the consumer that required the transfer even when the failure
  -- is several forwarding calls upstream of the actual projection.
  scope : STNatMap s (Domain,Nat)
  jobs : STWorklist Nat s Requeue

strengthen : Domain -> Maybe Domain -> Maybe Domain
strengthen d Nothing = Just d
strengthen d (Just EveryCtor) = Nothing
strengthen EveryCtor (Just (AtCtor _)) = Just EveryCtor
strengthen (AtCtor i) (Just (AtCtor j)) = if i == j then Nothing else Just EveryCtor

-- A supplied or previously demanded tag survives the join.
0 coverAccepts : (d,e : Domain) -> Either (Accepts d x) (Accepts e x) -> Accepts (cover d e) x
coverAccepts EveryCtor _ _ = ()
coverAccepts (AtCtor _) EveryCtor _ = ()
coverAccepts (AtCtor i) (AtCtor j) prf with (i == j) proof same
  _ | False = ()
  _ | True = either id (\p => trans (equalNatSound i j same) p) prf

-- The first request installs its exact domain. Every subsequent one
-- either leaves the join in place or widens to the terminal domain.
0 advanceDomain : (d,e : Domain) ->
    Either (strengthen d (Just e) = Nothing, cover d e = e)
           (strengthen d (Just e) = Just EveryCtor, cover d e = EveryCtor)
advanceDomain EveryCtor EveryCtor = Left (Refl, Refl)
advanceDomain (AtCtor _) EveryCtor = Left (Refl, Refl)
advanceDomain EveryCtor (AtCtor _) = Right (Refl, Refl)
advanceDomain (AtCtor i) (AtCtor j) with (i == j) proof same
  _ | False = Right (Refl, Refl)
  _ | True = Left (Refl, cong AtCtor (equalNatSound i j same))


request : Pressure s -> Domain -> Nat -> Nat -> ST s ()
request asks want consumer k = do
  Just d <- map (strengthen want . map fst) (lookupNatMap asks.scope k) | Nothing => pure ()
  insertNatMap asks.scope k (d,consumer)
  _ <- pushWorklist asks.jobs k
  pure ()

directTag : UOpNode -> Domain
directTag n = case n.instr of
  InstCon _ c _ => AtCtor c
  InstReuse _ c _ => AtCtor c
  InstConst (CAtom _ c) => AtCtor c
  _ => EveryCtor

-- Field inventory is closed only when external entries and calls
-- cannot supply an aggregate, including through a container.
plainInput : Ty -> Bool
plainInput (TSum _) = False
plainInput (TProd _) = False
plainInput (TIORef _) = False
plainInput (TIOArray _) = False
plainInput (TArray _ _) = False
plainInput (TLArray _ _) = False
plainInput (THolePtr _) = False
plainInput (TClosure _) = False
plainInput (TMemo _) = False
plainInput (TVec _ ty) = plainInput ty
plainInput _ = True

-- A binding or function result has one slot regardless of the number
-- of predecessors. A dynamic constructor or successful reuse starts a
-- lifetime. An extracted field needs both a retired parent and the
-- field's own exclusive origin at each reachable construction site.
record Endpoint where
  constructor Site
  result, inputs : Nat
  internal : Bool
  produces : Domain

FieldKey : Type
FieldKey = (Nat,Nat,Nat)

-- A selected path was checked against its observed constructors when
-- the parent retired. The next field identifies the current value.
-- Only the last field inherits the consumer's original demand.
0 UsesField : Domain -> List FieldKey -> Nat -> Type
UsesField final [] x = Accepts final x
UsesField _ ((_,c,_) :: _) x = c = x

data FieldPressure : Domain -> List FieldKey -> Type where
  Needs : {0 final : Domain} -> {0 rest : List FieldKey} -> (d : Domain) ->
          (0 covers : {x : Nat} -> UsesField final rest x -> Accepts d x) ->
          FieldPressure final rest

fieldPressure : (final : Domain) -> (rest : List FieldKey) -> FieldPressure final rest
fieldPressure final [] = Needs final (\prf => prf)
fieldPressure _ ((_,c,_) :: _) = Needs (AtCtor c) (\prf => prf)

pressFields : (Domain -> FieldKey -> ST s ()) -> Domain -> FieldKey -> List FieldKey -> ST s ()
pressFields issue final key rest = do
  let Needs d _ = fieldPressure final rest
  issue d key
  case rest of
    [] => pure ()
    k :: ks => pressFields issue final k ks

-- A specific construction site can be irrelevant even when another
-- site with the same field key is under pressure. Never register a
-- disjoint producer in the shared list of suppliers.
data Arrival : Domain -> Nat -> Type where
  PossibleSite : Arrival d c
  ExcludedSite : (0 impossibleHere : Accepts d c -> Void) -> Arrival d c

arrival : (d : Domain) -> (c : Nat) -> Arrival d c
arrival d c with (restricts d (AtCtor c)) proof diff
  _ | True = ExcludedSite (\hit => notExcluded {x=c} d (AtCtor c) hit Refl diff)
  _ | False = PossibleSite

-- A constructor consumes its fields on entry. A reuse has the same
-- logical fields after its token, including fields whose bytes stay put.
fieldsOf : UOpNode -> Maybe (Nat,Nat,List UOpId)
fieldsOf n = case (n.instr,n.src) of
  (InstCon t c FreshCell, args) => Just (t,c,args)
  (InstReuse t c _, _ :: args) => Just (t,c,args)
  _ => Nothing

-- A failed source is the evidence against a handoff. Keep the original
-- value and the competing route, and resolve names only on refusal.
data Objection = Unproven | SharedRoot | SharedChild | BorrowedInput
               | UnknownInput | Selection (List UOpId) | Retained Nat

data Obstacle = AtValue String UOpId Objection | AtBoundary

-- Keep the identity of the deciding switch as well as its destination.
-- An unknown path conflicts with every possible choice.
data Exposure = Anywhere | Choice RegionId RegionId Exposure

-- A cell can be retired at most once per path. A retained field
-- has the same restriction on its copies. Only when
-- several appear do we need the index. A terminal cannot repeat, extend
-- any prior terminal, or be an ancestor of a prior terminal.
-- Each previously chosen arm indexes the next switch to compare.
-- Nothing at a visited arm means the copy occurs at that prefix.
Branches : Type
Branches = SortedMap (Maybe RegionId) (Maybe RegionId)

data Paths = One Exposure | Split Branches
data Copies = RetainedPaths Paths | Escaped

-- Every overlapping pair has a group at its shorter path: one use
-- there is direct. Equal field paths use one projection or climb fails.
-- Disjoint children require the selected path's complete supply proof.
-- A reset also sees earlier descendants, never just later ones.
record Offers where
  constructor Group
  direct : List Nat
  directPath : Exposure
  beforeCut : List (Exposure,Nat)
  afterCut : List (Exposure,Nat)
  cut : Maybe (Paths,Nat)

addDirect : Nat -> Offers -> Offers
addDirect slot g = { direct $= (slot ::), directPath := Anywhere } g

data Retirement = ReturnedCell | ResetCell


-- A retained projection can outlive its parent loan. Only a handoff
-- of the same value can carry that parent's in-place obligation.
data Ingress = SameValue Nat | BorrowedParent Nat

record Supply (0 s : Type) where
  constructor Links
  upstream : STNatMap s (List Ingress)
  downstream : STNatMap s (List Nat)
  lost : STNatMap s Obstacle
  promised, recycled, retains : STWorklist Nat s VisitOnce
  loans : STBitSet s
  uses : STRef s (List (String,UOpId,Offers))
  selected : STNatMap s (List (Nat,FieldKey,List FieldKey))
  variants : KeyIndex (Nat, Nat)
  fields : STNatMap s (List (FieldKey,Nat))
  boundaries : STRef s (List (Nat,Nat))
  failures : STNatMap s (List (Nat,Obstacle))
  resetTags : STNatMap s Domain
  inbound : STNatMap s Domain
  needsTag : STRef s (List (Nat,Nat,Nat,Obstacle))
  projections : STRef s (SortedMap FieldKey Domain)
  sealedInputs : STRef s Bool
  childLost : STRef s (List (Nat,FieldKey,Nat,Obstacle))

-- A selector can expose either input under another identity.
aliases : UOpNode -> List UOpId
aliases n = case n.ty of
  TSum _ => case n.instr of
    InstWhere => loanParents n
    InstGuard _ _ _ => loanParents n
    _ => []
  _ => []

extra : Nat -> UOpNode -> Nat
extra k n = case fieldsOf n of
  Just (_,_,xs) => S (k + length xs)
  Nothing => case n.instr of
    InstReset _ => S k
    _ => if isNil (aliases n) then k else S k

-- A direct result is known only when every possible return is covered.
-- Forwarded and multiple returns are left open.
resultDomain : FnGraph -> Domain
resultDomain f = case f.retTy of
  TSum _ => case foldl exit [] f.nodes of
    [Just u] => maybe EveryCtor directTag (find (\n => n.nodeId == u) f.nodes)
    _ => EveryCtor
  _ => EveryCtor
  where
    exit : List (Maybe UOpId) -> UOpNode -> List (Maybe UOpId)
    exit xs n = case n.instr of
      InstReturn => head' n.src :: xs
      InstTailCall _ => Nothing :: xs
      _ => xs

indexSlots : Demands -> (StrMap Endpoint, Nat)
indexSlots demands = foldl enter (smEmpty, 0) (demandProgram demands).fns
  where
    enter : (StrMap Endpoint, Nat) -> FnGraph -> (StrMap Endpoint, Nat)
    enter (names, next) f =
      let (args, end) = foldl (\(start, pos), r =>
              (if f.root == r.rgnId then pos else start, pos + length r.args))
              (S next, S next) f.regions
          limit = foldl extra end f.nodes
      in (smInsert f.fnName (Site next args (privateBoundary demands f.fnName) (resultDomain f)) names, limit)

-- A single activation assigns at most one successor to each switch.
-- Jumps into a join do not assign a switch. Two successive switches
-- on the same path can therefore never be mistaken for alternatives.
data Visits : Exposure -> (RegionId -> RegionId) -> Type where
  OpenPath : Visits Anywhere history
  Follow : (0 chose : history deciding = arm) -> Visits xs history ->
           Visits (Choice deciding arm xs) history

0 Separated : Exposure -> Exposure -> Type
Separated x y = {trace : RegionId -> RegionId} -> Visits x trace -> Visits y trace -> Void

0 diverged : (a,b : RegionId) -> (a /= b) = True -> p = q ->
             Separated (Choice p a xs) (Choice q b ys)
diverged a b different Refl (Follow left _) (Follow right _) =
  UOp.Switch.apart a.ordinal b.ordinal different (cong (.ordinal) (trans (sym left) right))

0 deeper : Separated x y -> Separated (Choice p a x) (Choice q b y)
deeper disjoint (Follow _ x) (Follow _ y) = disjoint x y

data Conflict : Exposure -> Exposure -> Type where
  Possible : Conflict x y
  Apart : (0 disjoint : Separated x y) -> Conflict x y

overlap : (x, y : Exposure) -> Conflict x y
overlap (Choice p a xs) (Choice q b ys) with (p == q) proof same
  _ | False = Possible
  _ | True with (a /= b) proof different
    _ | True = Apart (diverged a b different (ordinalInjective (equalNatSound p.ordinal q.ordinal same)))
    _ | False = case overlap xs ys of
      Apart separate => Apart (deeper separate)
      Possible => Possible
overlap _ _ = Possible

0 coVisited : (x,y : Exposure) -> Visits x trace -> Visits y trace ->
              overlap x y = Possible
coVisited x y left right with (overlap x y)
  _ | Possible = Refl
  _ | Apart separate = absurd (separate left right)

-- Only a switch arm or a checked lexical join shares this activation.
-- A loop backedge, memo or iterator body starts another history.
previous : RegionNode -> Maybe RegionId
previous r = case r.kind of
  RgnSwitchArm => r.parent
  RgnJoin => r.parent
  _ => Nothing

record ArmKey (0 r : RegionId) (0 armRows : List (RegionId,SwitchFact)) where
  constructor SoleTag
  cid : Nat
  0 exact : AtEntry r (SoleKey (cast cid)) armRows

0 dispatchedTag : (x : Integer) -> (arms : List (Integer,RegionId)) -> (d : RegionId) ->
    (key : ArmKey (dispatch x arms d) (switchEntries arms d)) -> (x == cast key.cid) = True
dispatchedTag x arms d key = everyArrival x arms d key.exact

-- Only an exact switch entry or a sole remaining constructor in the
-- complete sum can fix a destination's discriminator.
indexArms : STMap RegionId s (UOpId,Nat) -> UOpId -> Nat -> List (Integer,RegionId) -> RegionId -> ST s ()
indexArms table parent size arms defaultR = do
  loop (switchEntries arms defaultR) (\p => p)
  whenJustST (defaultCtor size arms defaultR) (\c => insertNatMap table defaultR (parent,c))
  where
    mark : (r : RegionId) -> ArmKey r (switchEntries arms defaultR) -> ST s ()
    mark r tag = insertNatMap table r (parent,tag.cid)

    loop : (xs : List (RegionId,SwitchFact)) ->
           (0 embed : {r : RegionId} -> {f : SwitchFact} ->
                      AtEntry r f xs -> AtEntry r f (switchEntries arms defaultR)) -> ST s ()
    loop [] _ = pure ()
    loop ((r,fact) :: rest) embed = do
      case fact of
        SoleKey k => do
          Just (Element c evidence) <- pure (constructorKey size k) | Nothing => pure ()
          mark r (SoleTag c (replace {p = \x => AtEntry r (SoleKey x) (switchEntries arms defaultR)}
                                    (fst evidence) (embed ThisEntry)))
        _ => pure ()
      loop rest (embed . InTail)

-- Match the very same tag operand in this activation. An intervening
-- decision about another value can never constrain this one.
resetDemand : STMap RegionId s RegionNode -> STMap RegionId s (UOpId,Nat) -> List RegionNode ->
              RegionId -> UOpId -> ST s (Maybe Nat)
resetDemand blocks decisions fuel atReset u = walk fuel atReset
  where
    walk : List RegionNode -> RegionId -> ST s (Maybe Nat)
    walk [] _ = pure Nothing
    walk (_ :: rest) r = do
      Just body <- lookupNatMap blocks r | Nothing => pure Nothing
      Just p <- pure (previous body) | Nothing => pure Nothing
      Just (v,c) <- lookupNatMap decisions r | Nothing => walk rest p
      ifST (v == u) (pure (Just c)) (walk rest p)

under : STMap RegionId s RegionNode -> List RegionNode -> RegionId -> RegionId -> ST s Exposure
under blocks fuel home r = ifST (home == r) (pure Anywhere) (trace fuel r Anywhere)
  where
    trace : List RegionNode -> RegionId -> Exposure -> ST s Exposure
    trace [] _ _ = pure Anywhere
    trace (_ :: rest) use path = do
      Just block <- lookupNatMap blocks use | Nothing => pure Anywhere
      Just p <- pure (previous block) | Nothing => pure Anywhere
      let longer = if block.kind == RgnSwitchArm then Choice p use path else path
      ifST (home == p) (pure longer) (trace rest p longer)

-- Joining exposures can forget branch facts, never an actual path.
0 Covers : Exposure -> Exposure -> Type
Covers broad narrow = {path : RegionId -> RegionId} -> Visits narrow path -> Visits broad path

record CoveringPath (0 x,y : Exposure) where
  constructor CoversBoth
  broad : Exposure
  0 onLeft : Covers broad x
  0 onRight : Covers broad y

0 liftPath : p = q -> a = b -> Covers xs ys -> Covers (Choice p a xs) (Choice q b ys)
liftPath Refl Refl move (Follow chose prf) = Follow chose (move prf)

common : (x,y : Exposure) -> CoveringPath x y
common (Choice p a xs) (Choice q b ys) with (p == q) proof sameSource
  _ | False = CoversBoth Anywhere (\_ => OpenPath) (\_ => OpenPath)
  _ | True with (a == b) proof same
    _ | True = let CoversBoth z left right = common xs ys in
               CoversBoth (Choice p a z) (liftPath Refl Refl left)
                 (liftPath (ordinalInjective (equalNatSound p.ordinal q.ordinal sameSource))
                           (ordinalInjective (equalNatSound a.ordinal b.ordinal same)) right)
    _ | False = CoversBoth Anywhere (\_ => OpenPath) (\_ => OpenPath)
common _ _ = CoversBoth Anywhere (\_ => OpenPath) (\_ => OpenPath)

admit : Maybe RegionId -> Branches -> Exposure -> Maybe Branches
admit here table Anywhere = case Data.SortedMap.lookup here table of
  Just _ => Nothing
  Nothing => Just (Data.SortedMap.insert here Nothing table)
admit here table (Choice p r rest) = case Data.SortedMap.lookup here table of
  Just Nothing => Nothing
  Just (Just q) => if p == q then admit (Just r) table rest else Nothing
  Nothing => admit (Just r) (Data.SortedMap.insert here (Just p) table) rest

-- A path already in the trie follows exact discriminators all the way
-- to a terminal. A prefix is not an occurrence of the longer path.
data Represented : Maybe RegionId -> Branches -> Exposure -> Type where
  Stops : (0 found : Data.SortedMap.lookup key table = Just Nothing) ->
          Represented key table Anywhere
  Branch : (0 found : Data.SortedMap.lookup key table = Just (Just p)) ->
           Represented (Just r) table xs -> Represented key table (Choice p r xs)

0 coRejected : (key : Maybe RegionId) -> (table : Branches) -> (x,y : Exposure) ->
               Represented key table x -> Visits x trace -> Visits y trace ->
               admit key table y = Nothing
coRejected key table Anywhere Anywhere (Stops found) _ _ = rewrite found in Refl
coRejected key table Anywhere (Choice _ _ _) (Stops found) _ _ = rewrite found in Refl
coRejected key table (Choice _ _ _) Anywhere (Branch found _) _ _ = rewrite found in Refl
coRejected key table (Choice p a xs) (Choice q b ys) (Branch found seen)
           (Follow left old) (Follow right new) with (q == p) proof equal
  _ | False = rewrite found in rewrite equal in Refl
  _ | True =
    let same = trans (sym right) (trans (cong trace (ordinalInjective (equalNatSound q.ordinal p.ordinal equal))) left)
    in rewrite found in rewrite equal in rewrite same in
      coRejected (Just a) table xs ys seen old new

0 disjointAdmission : (key : Maybe RegionId) -> (table : Branches) -> (x,y : Exposure) ->
    Represented key table x -> admit key table y = Just out -> Separated x y
disjointAdmission key table x y seen fresh old new =
  case trans (sym fresh) (coRejected key table x y seen old new) of
    Refl impossible


0 Recorded : Paths -> Exposure -> Type
Recorded (One y) x = y = x
Recorded (Split table) x = Represented Nothing table x

data Contact : Paths -> Exposure -> Type where
  MayMeet : Contact paths y
  Separate : (0 apart : (x : Exposure) -> Recorded paths x -> Separated x y) -> Contact paths y

contact : (paths : Paths) -> (y : Exposure) -> Contact paths y
contact (One x) y = case overlap x y of
  Possible => MayMeet
  Apart proofXY => Separate (\_, Refl => proofXY)
contact (Split table) y with (admit Nothing table y) proof fresh
  _ | Nothing = MayMeet
  _ | Just _ = Separate (\x, present => disjointAdmission Nothing table x y present fresh)

-- Keep the union of disjoint visits. A common prefix alone would
-- also cover unrelated siblings of two mutually exclusive resets.
extendPaths : Exposure -> Paths -> Maybe Paths
extendPaths x (One y) = case overlap x y of
  Possible => Nothing
  Apart _ => map Split (admit Nothing Data.SortedMap.empty y >>= \t => admit Nothing t x)
extendPaths x (Split tree) = map Split (admit Nothing tree x)

retainAt : Exposure -> Maybe Copies -> Maybe Copies
retainAt x Nothing = Just (RetainedPaths (One x))
retainAt x (Just (RetainedPaths ps)) = Just (maybe Escaped RetainedPaths (extendPaths x ps))
retainAt _ _ = Just Escaped

recordReset : Maybe Exposure -> Nat -> Offers -> Offers
recordReset (Just x) k (Group d p b a Nothing) = Group d p b a (Just (One x,k))
recordReset (Just x) k g@(Group d p b a (Just (prior,h))) =
  case extendPaths x prior of
    Nothing => addDirect k g
    Just paths => if k == h then Group d p b a (Just (paths,k)) else addDirect k g
recordReset Nothing k g = addDirect k g

-- If both operations can execute in a single activation, recording
-- another retirement always preserves it as a direct use.
0 repeated : (x,y : Exposure) -> (k,h : Nat) -> (ps : Paths) -> Recorded ps y ->
             Visits x trace -> Visits y trace ->
             recordReset (Just x) k (Group d p b a (Just (ps,h))) =
             Group (k :: d) Anywhere b a (Just (ps,h))
repeated x y k h (One y) Refl left right = rewrite coVisited x y left right in Refl
repeated x y k h (Split tree) present left right =
  rewrite coRejected Nothing tree y x present right left in Refl

unionSite : Exposure -> Maybe Exposure -> Maybe Exposure
unionSite x Nothing = Just x
unionSite x (Just y) = Just (common x y).broad

-- A saved event from another arm is unusable unless its region is on
-- the current path. Only verified single-entry edges extend that path.
data History : RegionId -> List RegionId -> Type where
  Earlier : (0 atRegion : Elem r path) -> History r path
  Unavailable : History r path

history : (r : RegionId) -> (path : List RegionId) -> History r path
history r path = findOn path id
  where
    findOn : (xs : List RegionId) -> (0 embed : Elem r xs -> Elem r path) -> History r path
    findOn [] _ = Unavailable
    findOn (a :: xs) embed with (r == a) proof eq
      _ | True = Earlier (embed (replace {p = \v => Elem v (a :: xs)} (sym (ordinalInjective (equalNatSound r.ordinal a.ordinal eq))) Here))
      _ | False = findOn xs (embed . There)

0 noSibling : (r : RegionId) -> (path : List RegionId) -> Not (Elem r path) ->
              history r path = Unavailable
noSibling r path absent with (history r path)
  _ | Earlier present = absurd (absent present)
  _ | Unavailable = Refl

indexSupply : Demands -> StrMap Endpoint -> Supply s -> FnGraph -> ST s ()
indexSupply calls names links f = do
  Just fn <- pure (smLookup f.fnName names) | Nothing => pure ()
  let cap = definitionCapacity f
      height = regionCapacity f
  blocks <- fromListNatMap height (map (\r => (r.rgnId,r)) f.regions)
  returns <- computeFnRetRgnsST blocks f.regions height
  sites <- newSTNatMap height
  decisions <- newSTNatMap height
  origin <- newSTNatMap {a = (RegionId,Nat)} cap
  defs <- definitionTableST f
  released <- newSTNatMap {a = List ((RegionId,Nat),Retirement)} cap
  exposures <- newSTNatMap {a = Copies} cap
  nested <- newSTNatMap {a = List (FieldKey,Nat,Exposure)} cap
  children <- newSTNatMap height
  histories <- newSTNatMap height
  paths <- newSTRef (the (SortedMap (UOpId,Nat,Nat) Copies) Data.SortedMap.empty)
  retained <- newSTNatMap {a = List (RegionId,Nat)} cap
  offers <- newSTNatMap {a = Offers} cap
  copies <- newSTNatMap {a = Exposure} cap
  next <- newSTRef (S fn.result)
  unlessST (fn.internal || all (plainInput . fst) f.params) (writeSTRef links.sealedInputs False)
  let supplier : UOpId -> ST s Domain
      supplier u = do
        Just n <- resultAtST defs u | Nothing => pure EveryCtor
        case n.instr of
          InstCall name => pure (maybe EveryCtor (.produces) (smLookup name names))
          _ => pure (directTag n)
      recordFields : Nat -> Nat -> Nat -> List UOpId -> ST s ()
      recordFields _ _ _ [] = pure ()
      recordFields t c i (u :: us) = do
        let key = (t,c,i)
        fact <- supplier u
        old <- readSTRef links.projections
        case Data.SortedMap.lookup key old of
          Just EveryCtor => pure ()
          prior => writeSTRef links.projections (Data.SortedMap.insert key (maybe fact (cover fact) prior) old)
        recordFields t c (S i) us
      refuse : Nat -> UOpId -> Objection -> ST s ()
      refuse dst v why = insertNatMap links.lost dst (AtValue f.fnName v why)
      link : Nat -> Nat -> ST s ()
      link dst k = consNatMap links.upstream dst (SameValue k) >> consNatMap links.downstream k dst
      -- Escapes through fields follow every ancestor, even when the
      -- projection is ambiguous or does not own a credit of its own.
      ancestry : List UOpNode -> UOpId -> List (UOpId,UOpId,FieldKey) ->
                 ST s (List (UOpId,UOpId,FieldKey))
      ancestry [] _ acc = pure acc
      ancestry (_ :: rest) v acc = do
        Just candidate <- resultAtST defs v | Nothing => pure acc
        let (TSum _, [parent], InstField t c i) = viewNode candidate | _ => pure acc
        ancestry rest parent ((parent,v,(t,c,i)) :: acc)
      sourceOf : UOpId -> List (UOpId,UOpId,FieldKey) -> UOpId
      sourceOf u [] = u
      sourceOf _ ((root,_) :: _) = root
      retainedLoan : UOpId -> ST s ()
      retainedLoan u = do
        Just (_, source) <- lookupNatMap origin u | Nothing => pure ()
        True <- testBitST links.loans source | False => pure ()
        _ <- pushWorklist links.retains source
        pure ()
      -- A transferred extra credit can persist inside a different
      -- object even after the local count returns to one.
      siteOf : RegionId -> UOpId -> ST s Exposure
      siteOf r u = do
        Just (home, _) <- lookupNatMap origin u | Nothing => pure Anywhere
        under blocks f.regions home r
      expose : Bool -> RegionId -> UOpId -> ST s ()
      expose dup r u = do
        edges <- ancestry f.nodes u []
        -- A projection inside a loop can expose the same outer cell on
        -- every iteration. Only its ultimate owner anchors the decision.
        site <- siteOf r (sourceOf u edges)
        whenJustST (last' edges) $ \(_,_,leaf) =>
          forEachST edges $ \(p,_,(_,pc,_)) => do
            retainedLoan p
            consNatMap nested p (leaf,pc,site)
        retainedLoan u
        if isNil edges then modifyNatMap copies u (unionSite site)
           else modifyNatMap exposures u (if dup then retainAt site else const (Just Escaped))
      dominates : RegionId -> RegionId -> ST s Bool
      dominates a b = do
        path <- lookupNatMapOr histories b []
        pure $ case history a path of
          Earlier _ => True
          Unavailable => False
      findDom : (a -> RegionId) -> RegionId -> List a -> ST s (Maybe a)
      findDom at r xs = go Nothing xs
        where
          go : Maybe a -> List a -> ST s (Maybe a)
          go acc [] = pure acc
          go acc (x :: rest) =
            ifST !(dominates (at x) r)
              (case acc of Nothing => go (Just x) rest; Just _ => pure Nothing)
              (go acc rest)
      before : (RegionId,Nat) -> (RegionId,Nat) -> ST s Bool
      before (a,i) (b,j) =
        ifST (a == b) (pure (i < j)) (dominates a b)
      fieldTag : UOpId -> UOpId -> Nat -> ST s Domain
      fieldTag parent child sid = do
        Just (_, 1) <- pure (lookupKey sid links.variants) | _ => do
          Just v <- resultAtST defs child | Nothing => pure EveryCtor
          Nothing <- resetDemand blocks decisions f.regions v.home parent
            | Just i => pure (AtCtor i)
          supplier parent
        pure (AtCtor 0)
      -- Each independently retained prefix starts a new lifetime. Its
      -- old owner must be gone before the next copy or the final offer.
      detach : Nat -> RegionId -> Maybe (RegionId,Nat) -> UOpId ->
               List (UOpId,UOpId,FieldKey) -> ST s Bool
      detach _ _ _ _ [] = pure True
      detach dst atUse after owner ((parent,v,(sid,c,i)) :: rest) = do
        observed <- fieldTag parent v sid
        -- A narrowed private entry may have no switch left. Its tag
        -- obligation is discharged only after every caller was indexed.
        True <- (case identify observed c of
          KnownField _ => pure True
          MissingField => do
            EveryCtor <- pure observed | _ => pure False
            True <- pure (fn.internal && any (\a => a.argId == parent) (fromMaybe [] f.rootArgs)) | False => pure False
            Just (_,k) <- lookupNatMap origin parent | Nothing => pure False
            modifySTRef links.needsTag ((k,c,dst,AtValue f.fnName v Unproven) ::)
            pure True) | False => pure False
        table <- readSTRef paths
        Just (RetainedPaths _) <- pure (Data.SortedMap.lookup (parent,c,i) table) | _ => pure False
        Just seen <- lookupNatMap exposures v
          | Nothing => ifST (isNil rest) (pure False) (detach dst atUse after owner rest)
        Just copy <- findDom fst atUse !(lookupNatMapOr retained v []) | Nothing => pure False
        Just (retire,_) <- findDom (fst . fst) atUse !(lookupNatMapOr released owner []) | Nothing => pure False
        let False = (case seen of Escaped => True; _ => False) | True => pure False
        True <- maybe (pure True) (\pos => before pos copy) after | False => pure False
        True <- before copy retire | False => pure False
        detach dst atUse (Just retire) v rest
      intact : RegionId -> Nat -> UOpId -> RegionId -> ST s ()
      intact r dst root home = do
        Just threat <- lookupNatMap copies root | Nothing => pure ()
        use <- under blocks f.regions home r
        case overlap threat use of
          Apart _ => pure ()
          Possible => refuse dst root SharedRoot
      readUses : UOpId -> ST s Offers
      readUses u = lookupNatMapOr offers u (Group [] Anywhere [] [] Nothing)
      pending : RegionId -> Nat -> UOpId -> Offers -> ST s Offers
      pending r dst p g = do
        path <- siteOf r p
        pure ({ beforeCut $= ((path,dst) ::) } g)
      projected : RegionId -> Nat -> UOpId -> Offers -> ST s Offers
      projected r dst p g = do
        Just ((from,_),reset) <- findDom (fst . fst) r !(lookupNatMapOr released p []) | Nothing => pending r dst p g
        True <- dominates f.root from | False => pending r dst p g
        case reset of
          ResetCell => do
            path <- siteOf r p
            pure ({ afterCut $= ((path,dst) ::) } g)
          ReturnedCell => pending from dst p g
      offer : Bool -> RegionId -> Nat -> UOpId -> ST s ()
      offer checkChildren r dst u = do
        -- Only a single direct offer in a non-reentrant scope can
        -- exclude a sibling projection. A second offer or any unproven
        -- retirement widens the path permanently.
        g <- readUses u
        path <- ifST (isNil g.direct)
                  (ifST !(dominates f.root r) (siteOf r u) (pure Anywhere))
                  (pure Anywhere)
        insertNatMap offers u ({ direct := dst :: g.direct, directPath := path } g)
        edges <- ancestry f.nodes u []
        let root = sourceOf u edges
        forEachST edges $ \(p,_) => do
          insertNatMap offers p !(projected r dst p !(readUses p))
          Just (_,src) <- lookupNatMap origin p | Nothing => pure ()
          whenST !(testBitST links.loans src) (consNatMap links.upstream dst (BorrowedParent src))
        whenST checkChildren $ forEachST !(lookupNatMapOr nested u []) $ \(leaf,pc,threat) => do
            use <- siteOf r root
            case overlap threat use of
              Apart _ => pure ()
              Possible => modifySTRef links.childLost ((dst,leaf,pc,AtValue f.fnName u SharedChild) ::)
        Just (home, source) <- lookupNatMap origin root | Nothing => do
          Just v <- resultAtST defs u | Nothing => refuse dst root Unproven
          let AtCtor c = directTag v | EveryCtor => refuse dst root Unproven
          consNatMap links.failures dst (c,AtValue f.fnName root Unproven)
        -- Require a distinct credit and retirement of every backing
        -- before accepting a projected field as a new exclusive source.
        True <- detach dst r Nothing root edges | False => refuse dst u Unproven
        case edges of
          [] => link dst source
          ((_,_,key) :: more) =>
            consNatMap links.selected dst (source,key,map (snd . snd) more)
        intact r dst root home
      actuals : RegionId -> Nat -> List UOpId -> ST s ()
      actuals _ _ [] = pure ()
      actuals r dst (u :: us) = offer True r dst u >> actuals r (S dst) us
      incoming : Nat -> List UOpId -> ST s ()
      incoming _ [] = pure ()
      incoming dst (u :: us) = do
        d <- supplier u
        modifyNatMap links.inbound dst (\old => Just (maybe d (cover d) old))
        incoming (S dst) us
      transfer : RegionId -> Endpoint -> List UOpId -> ST s ()
      transfer r dest args = do
        whenST (dest.internal && (not fn.internal || externalCalls calls f.fnName /= 0)) (incoming dest.inputs args)
        actuals r dest.inputs args
  forEachST f.regions $ \r => do
    whenJustST r.parent (\p => consNatMap children p r.rgnId)
    pos <- readSTRef next
    insertNatMap sites r.rgnId pos
    forEachST r.args $ \a => do
      k <- readSTRef next
      writeSTRef next (S k)
      let TSum t = a.argTy | _ => pure ()
      insertNatMap origin a.argId (r.rgnId,k)
      whenST (r.kind == RgnFnBody && not (fn.internal)) $
        modifySTRef links.boundaries ((t,k) ::)
      whenST (a.argMode == Borrow) (setBitST links.loans k)
      whenST (a.argMode == Unique) $ do
        _ <- pushWorklist links.promised k
        pure ()
      -- External entries can rely only on their declared contract.
      let supplied = case r.kind of
            RgnFnBody => a.argMode == Unique || fn.internal
            _ => isLabelKind r.kind
      unlessST (supplied && a.argMode /= Borrow) $
        refuse k a.argId (if a.argMode == Borrow then BorrowedInput else UnknownInput)
  forEachST f.nodes $ \n => do
    let add = \k => insertNatMap origin n.nodeId (n.home,k)
    case (n.ty,n.instr,n.src) of
      (TSum _, InstCall name, _) => whenJustST (smLookup name names) (add . (.result))
      (_, InstField _ _ _, [_]) => pure ()
      _ => do
        k <- readSTRef next
        let new = extra k n
        whenST (k /= new) $ do
          writeSTRef next new
          add k
          unlessST (isNil (aliases n)) (refuse k n.nodeId (Selection (aliases n)))
  -- Foreign borrowers and retaining writes can keep a copy.
  forEachST f.nodes $ \n => do
    case (n.ty, n.instr, n.src) of
      (TSum _, InstField _ c i, [parent]) => do
        edges <- ancestry f.nodes parent []
        site <- siteOf n.home (sourceOf parent edges)
        modifySTRef paths (\old =>
          let key = (parent,c,i) in
          maybe old (\v => Data.SortedMap.insert key v old) (retainAt site (Data.SortedMap.lookup key old)))
      _ => pure ()
    case n.instr of
      InstCon t c (OpenFields _ _) => writeSTRef links.sealedInputs False
      InstCon t c _ => recordFields t c 0 n.src
      InstReuse t c _ => recordFields t c 0 (drop 1 n.src)
      InstExtCall _ => unlessST (plainInput n.ty) (writeSTRef links.sealedInputs False)
      _ => pure ()
    let retained = if retainsInSlot n.instr then n.src else case n.instr of
          InstDup => n.src
          InstExtCall _ => n.src
          _ => aliases n
    forEachST retained (expose (n.op == OpDup) n.home)
  -- Arena admission proves every region reaches this root. Visit the
  -- parent before its children regardless of physical storage order.
  -- Linked jumps into a join must be in the declaring scope. The
  -- parent reaches its exit first. Never inherit the jumping arm's
  -- choice in the join. Loop and value bodies have fresh histories.
  work <- newVisitWorklist height
  _ <- pushWorklist work f.root
  drainVisitOnce work $ \rid => do
    Just r <- lookupNatMap blocks rid | Nothing => pure ()
    pushAllWorklist work !(lookupNatMapOr children rid [])
    path <- maybe (pure []) (\p => lookupNatMapOr histories p []) (previous r)
    insertNatMap histories rid (rid :: path)
    pos <- newSTRef 0
    forEachST (r.stmts ++ [r.term]) $ \id => do
      i <- readSTRef pos
      writeSTRef pos (S i)
      Just n <- resultAtST defs id | Nothing => pure ()
      case (n.instr,n.src) of
        (InstSwitch arms d,[sc]) => do
          Just tag <- resultAtST defs sc | Nothing => pure ()
          let ([u], InstTag) = (tag.src,tag.instr) | _ => pure ()
          Just subject <- lookupNatMap defs u | Nothing => pure ()
          let TSum sid = defTy subject | _ => pure ()
          let Just (_, size) = lookupKey sid links.variants | Nothing => pure ()
          indexArms decisions u size arms d
        (InstDup,[u]) => consNatMap retained u (r.rgnId,i)
        (InstDrop DropFull,[u]) => consNatMap released u ((r.rgnId,i),ReturnedCell)
        (InstReset _,u :: _) => consNatMap released u ((r.rgnId,i),ResetCell)
        _ => pure ()
      whenJustST (fieldsOf n) $ \(t,c,xs) => do
        Just (_,k) <- lookupNatMap origin id | Nothing => pure ()
        actuals r.rgnId (S k) xs
        forRangeST 0 (length xs) (\j => consNatMap links.fields k ((t,c,j),S k + j))

      case n.instr of
        InstReset _ => whenJustST (head' n.src) $ \u => do
          tag <- resetDemand blocks decisions f.regions n.home u
          let demand = maybe EveryCtor AtCtor tag
              mark = \k => do
                modifyNatMap links.resetTags k (\old => Just (maybe demand (cover demand) old))
                _ <- pushWorklist links.recycled k
                pure ()
          case !(lookupNatMap origin u) of
            Just (home,k) => do
              mark k
              g <- readUses u
              once <- dominates f.root n.home
              borrowed <- testBitST links.loans k
              -- Only disjoint retirements can share an obligation.
              cut <- ifST (once && not borrowed) (map Just (siteOf n.home u)) (pure Nothing)
              insertNatMap offers u (recordReset cut k g)
              intact n.home k u home
            Nothing => whenJustST !(lookupNatMap origin n.nodeId) $ \(_,k) => do
              offer False n.home k u
              edges <- ancestry f.nodes u []
              whenJustST !(lookupNatMap origin (sourceOf u edges)) (\(_,src) => consNatMap links.downstream src k)
              mark k
        InstJump r => do
          Just slot <- lookupNatMap sites r | Nothing => pure ()
          actuals n.home slot n.src
        InstCall name => whenJustST (smLookup name names) (\dst => transfer n.home dst n.src)
        InstTailCall name => whenJustST (smLookup name names) (\dst => do
          transfer n.home dst n.src
          exits <- testBitST returns n.home
          whenST exits (link fn.result dst.result))
        InstReturn => do
          exits <- testBitST returns n.home
          whenST exits (forEachST n.src (offer True n.home fn.result))
        _ => unlessST (isNil (aliases n)) $ do
          Just (_,k) <- lookupNatMap origin n.nodeId | _ => pure ()
          forEachST (aliases n) (offer True n.home k)

  groups <- readSTRef links.uses
  writeSTRef links.uses !(foldIdMap (\acc, v, g => case g of
      Group [] _ _ _ Nothing => acc
      Group [] _ [] _ _ => acc
      Group [_] _ [] [] Nothing => acc
      _ => (f.fnName,v,g) :: acc) groups offers)

-- Preserve the actual loan occurrence for the rejection diagnostic.
record Retainer (0 slots : List Nat) where
  constructor Retains
  slot : Nat
  0 evidence : Elem slot slots

-- The intact owner can leave through a different switch arm. Discharge
-- a projected use only when the two arms cannot run together.
compete : Exposure -> List Nat -> (Exposure,Nat) -> List Nat
compete direct ks (path,k) = case overlap path direct of
  Apart _ => ks
  Possible => k :: ks

0 coCharged : (direct,path : Exposure) -> (ks : List Nat) -> (k : Nat) ->
              Visits direct trace -> Visits path trace ->
              compete direct ks (path,k) = k :: ks
coCharged direct path ks k a b = rewrite coVisited path direct b a in Refl

-- A borrower may retain a reference inside a different result. Trace
-- that possibility through intervening forwarding loans. Count each
-- group of actual uses once, even with many loans of the same object.
closeLoans : Supply s -> ST s ()
closeLoans links = do
  drainVisitOnce links.retains $ \k => do
    sources <- lookupNatMapOr links.upstream k []
    forEachST sources $ \source => do
      let a = case source of SameValue i => i; BorrowedParent i => i
      True <- testBitST links.loans a | False => pure ()
      _ <- pushWorklist links.retains a
      pure ()
  groups <- readSTRef links.uses
  forEachST groups $ \(name,v,Group direct directPath priorUses later cut) => do
    -- Compare actual switch sites only after seeing every sibling.
    -- A projection before retirement may overlap a later reset.
    let classify : (List Nat,List Nat) -> (Exposure,Nat) -> (List Nat,List Nat)
        classify (xs,ys) (path,k) = case cut of
          Nothing => (xs,compete directPath ys (path,k))
          Just (ps,_) => case contact ps path of
            Separate _ => (xs,k :: ys)
            MayMeet => (k :: xs,ys)
    let post = foldl (compete directPath) [] (reverse later)
        (early,late) = foldl classify ([],post) priorUses
    let lose : Nat -> Nat -> ST s ()
        lose loan k = insertNatMap links.lost k (AtValue name v (Retained loan))
        prior : Nat -> ST s ()
        prior loan = forEachST direct (lose loan) >> whenJustST cut (lose loan . snd)
    Just (Retains loan _) <- retaining direct
      | Nothing => do
          Just (Retains loan _) <- retaining early
            | Nothing => whenJustST !(retaining late) (\x => forEachST direct (lose x.slot))
          prior loan
    prior loan
    forEachST early (lose loan)
    forEachST late (lose loan)
  where
    retaining : (xs : List Nat) -> ST s (Maybe (Retainer xs))
    retaining xs = seek xs (\x => x)
      where
        seek : (ys : List Nat) -> (0 embed : {k : Nat} -> Elem k ys -> Elem k xs) ->
               ST s (Maybe (Retainer xs))
        seek [] _ = pure Nothing
        seek (x :: rest) embed = do
          True <- isVisited links.retains x | False => seek rest (\p => embed (There p))
          pure (Just (Retains x (embed Here)))

spread : STWorklist Nat s VisitOnce -> STNatMap s (List Nat) -> ST s ()
spread jobs edges = drainVisitOnce jobs (\u => lookupNatMapOr edges u [] >>= pushAllWorklist jobs)

-- Slots follow indexSlots. No node is kept alive by a diagnostic.
slotLabel : StrMap Endpoint -> List FnGraph -> Nat -> String
slotLabel names fs k = case foldl owner Nothing fs of
  Nothing => "slot " ++ show k
  Just (f,first) => ownershipSubject f.fnName ++ " " ++
    (if k == first then "result" else args (S first) f.regions f.nodes)
  where
    owner : Maybe (FnGraph,Nat) -> FnGraph -> Maybe (FnGraph,Nat)
    owner current f = case smLookup f.fnName names of
      Just e => if e.result <= k then Just (f,e.result) else current
      Nothing => current
    body : Nat -> List UOpNode -> String
    body _ [] = "slot " ++ show k
    body start (n :: ns) =
      let end = extra start n in
      if k < end then "r" ++ show n.home ++ " v" ++ show n.nodeId ++
        (if k == start then "" else " field " ++ show (minus k (S start)))
      else body end ns
    args : Nat -> List RegionNode -> List UOpNode -> String
    args start [] ns = body start ns
    args start (r :: rs) ns =
      let end = start + length r.args in
      if k < end then "r" ++ show r.rgnId ++ " argument " ++ show (S (minus k start))
      else args end rs ns

refusal : StrMap Endpoint -> List FnGraph -> Nat -> Nat -> Obstacle -> UniquenessRefusal
refusal names fs k consumer why =
  MkUniquenessRefusal ("cannot establish exclusive ownership for " ++ label k ++
    " from " ++ cause why ++ if consumer == k then "" else " required by " ++ label consumer)
    "transfer the sole owner without retaining aliases"
  where
    label : Nat -> String
    label = slotLabel names fs
    reason : Objection -> String
    reason Unproven = "no exclusive origin or ordered release of the parent"
    reason SharedRoot = "a copy may survive on this path"
    reason SharedChild = "a field may still be aliased"
    reason BorrowedInput = "a borrowed argument conveys no exclusive credit"
    reason UnknownInput = "entry does not guarantee a sole owner"
    reason (Selection vs) = "may alias inputs " ++ show vs
    reason (Retained loan) = "a loan through " ++ label loan ++ " may retain an alias"
    cause : Obstacle -> String
    cause AtBoundary = "an external input with unverified fields"
    cause (AtValue name v why) =
      let loc = do
            f <- find (\g => g.fnName == name) fs
            case find (\n => n.nodeId == v) f.nodes of
              Just n => Just n.home
              Nothing => map (.rgnId) (find (\r => any (\a => a.argId == v) r.args) f.regions)
      in displayFnName name ++ maybe "" (\r => " r" ++ show r) loc ++ " v" ++ show v ++ " (" ++ reason why ++ ")"

||| The count verifier proves the actual credit is live. Require also
||| that its provenance is exclusive and every route to a promised
||| reset preserves that exclusivity, independently of schedule order.
public export
checkUniquenessPromises : (m : UIRModule) ->
                          (0 linked : LinkedProof PhPostMemory imports m) ->
                          Either UniquenessRefusal ()
checkUniquenessPromises m _ =
  if not (any hasUniqueSumParam m.fns) then Right ()
  else let calls = observeCalls m; (names, size) = indexSlots calls in runST $ \s => do
    up <- newSTNatMap {s} size
    down <- newSTNatMap size
    lost <- newSTNatMap size
    starts <- newVisitWorklist size
    ends <- newVisitWorklist size
    retains <- newVisitWorklist size
    loans <- newSTBitSet size
    uses <- newSTRef []
    selected <- newSTNatMap size
    fields <- newSTNatMap size
    outside <- newSTRef []
    failures <- newSTNatMap size
    tags <- newSTNatMap size
    inbound <- newSTNatMap size
    needsTag <- newSTRef []
    projects <- newSTRef (the (SortedMap FieldKey Domain) Data.SortedMap.empty)
    sealed <- newSTRef True
    childLost <- newSTRef []
    let variants = keyIndex fst (map (\(t,cs) => (t,length cs)) m.sums)
    let links = Links up down lost starts ends retains loans uses selected variants fields outside failures tags inbound needsTag projects sealed childLost
    forEachST m.fns (indexSupply calls names links)
    forEachST !(readSTRef needsTag) $ \(k,c,dst,why) => do
      fact <- lookupNatMapOr links.inbound k EveryCtor
      case identify fact c of
        KnownField _ => pure ()
        MissingField => insertNatMap lost dst why
    closeLoans links
    spread starts down
    -- Start exactly at reached resets. Traverse their predecessors
    -- with the observed discriminator, widening at conflicting uses.
    required <- pure (Needed !(newSTNatMap size) !(newSTWorklist size))
    forEachBitST (visitedSet ends) $ \k => do
      True <- isVisited starts k | False => pure ()
      request required !(lookupNatMapOr tags k EveryCtor) k k
    inventory <- readSTRef projects
    closed <- readSTRef sealed
    table <- newSTRef (the (SortedMap FieldKey (Maybe Domain, List Nat)) Data.SortedMap.empty)
    fault <- newSTRef Nothing
    let demand : Domain -> FieldKey -> ST s ()
        demand want key = do
          old <- readSTRef table
          let (prior,sites) = fromMaybe (Nothing,[]) (Data.SortedMap.lookup key old)
          Just d <- pure (strengthen want prior) | Nothing => pure ()
          writeSTRef table (Data.SortedMap.insert key (Just d,sites) old)
          forEachST sites (\i => request required d i i)
        reach : Nat -> Domain -> (Nat,FieldKey,List FieldKey) -> ST s ()
        reach dst want (root,key@(_,c,_),rest) = case rest of
          [] => do
            let fact = fromMaybe EveryCtor (Data.SortedMap.lookup key inventory)
            unlessST (closed && restricts want fact) $ do
              request required (AtCtor c) dst root
              demand want key
          _ => do
            request required (AtCtor c) dst root
            pressFields demand want key rest
    drainWorklist (size + size) required.jobs $ \k => do
      (want,consumer) <- lookupNatMapOr required.scope k (EveryCtor,k)
      whenJustST !(lookupNatMap lost k) (\why => writeSTRef fault (Just (k,why)))
      forEachST !(lookupNatMapOr failures k []) $ \(c,why) =>
        unlessST (restricts want (AtCtor c)) (writeSTRef fault (Just (k,why)))
      forEachST !(lookupNatMapOr up k []) $ \source => case source of
        SameValue i => request required want consumer i
        BorrowedParent _ => pure ()
      forEachST !(lookupNatMapOr selected k []) (reach k want)
      forEachST !(lookupNatMapOr fields k []) $ \(key@(_,c,_),src) => do
        let PossibleSite = arrival want c | ExcludedSite _ => pure ()
        old <- readSTRef table
        let (d,sites) = fromMaybe (Nothing,[]) (Data.SortedMap.lookup key old)
        writeSTRef table (Data.SortedMap.insert key (d,src :: sites) old)
        whenJustST d (\needed => request required needed src src)
    keys <- readSTRef table
    roots <- readSTRef outside
    let active = mapMaybe (\(key,val) => if isJust (fst val) then Just key else Nothing) (Data.SortedMap.toList keys)
    forEachST roots $ \(t,k) =>
      whenST (any (\(a,_,_) => a == t) active && !(containsNatMap required.scope k))
        (writeSTRef fault (Just (k,AtBoundary)))
    forEachST !(readSTRef childLost) $ \(k,leaf,pc,why) => do
      Just (want,_) <- lookupNatMap required.scope k | Nothing => pure ()
      let PossibleSite = arrival want pc | ExcludedSite _ => pure ()
      whenST (maybe False (isJust . fst) (Data.SortedMap.lookup leaf keys))
        (writeSTRef fault (Just (k,why)))
    case !(readSTRef fault) of
      Nothing => pure (Right ())
      Just (k,why) => do
        (_,consumer) <- lookupNatMapOr required.scope k (EveryCtor,k)
        pure (Left (refusal names m.fns k consumer why))

-- 5. Top-level memory pass orchestration

runPerceusOnFnST : CalleeModes -> LayoutTable ->
                   MemCounters s -> OptNoteLog s -> FnGraph -> ST s FnGraph
runPerceusOnFnST calls layouts counters noteLog fg =
  ifST (isNil fg.nodes || isNil fg.regions) (pure fg) $ do
    idx <- buildFnIndexST layouts fg
    nxtRef <- newSTRef idx.nodeCap; newVec <- newSTVec 32
    let env = MkFnMutEnv fg.fnName fg.retTy idx.defs idx.rgnTbl nxtRef newVec idx.rgnCount idx.rgnCap (calleeParamCtors fg.fnName calls) counters noteLog
    let isoRoots = map (.rgnId) (filter (\rn => rn.rgnId /= fg.root && isIsolatedKind rn.kind) fg.regions)
    forEachST (fg.root :: isoRoots) (runPerceusForScopeST calls idx env)
    runReusePairingOnEnvST env layouts (map (.rgnId) fg.regions)
    materializeFnST fg idx.defs idx.rgnTbl newVec

-- Preparation reaches a separate fixed point on each module. A physical
-- body depends only on its exact prepared graph, the common layouts,
-- and the modes of every direct call it makes. Eq ConstVal
-- compares represented words, so also check the original integer bits.
sameInputs : CalleeModes -> CalleeModes -> FnGraph -> FnGraph -> FnGraph -> Bool
sameInputs earlier current f g result =
  result.fnName == f.fnName && calleeParamCtors f.fnName earlier == calleeParamCtors f.fnName current
    && { nodes := [] } f == { nodes := [] } g && agree f.nodes g.nodes
  where
    same : UOpNode -> UOpNode -> Bool
    same x y = case directCall x of
      Just ct => case calleeArgs ct.callee earlier of
        Just ps => maybe False (sameArgumentSpecs ps) (calleeArgs ct.callee current)
        Nothing => False
      Nothing => case (x.instr, y.instr) of
        (InstConst (CBits _ _ a), InstConst (CBits _ _ b)) => a == b
        _ => True

    agree : List UOpNode -> List UOpNode -> Bool
    agree [] [] = True
    agree (x :: xs) (y :: ys) = x == y && same x y && agree xs ys
    agree _ _ = False

record CompletedRows where
  constructor Finished
  facts : CalleeModes
  rows : StrMap (FnGraph, FnGraph)

-- The sole reusable body is the result at this name in the selected run.
-- Only the proofs of lookup and input agreement erase.
data RowPlan : (0 source : Maybe CompletedRows) -> (0 calls : CalleeModes) -> (0 f : FnGraph) -> Type where
  Fresh : RowPlan source calls f
  Shared : (0 g : FnGraph) -> (body : FnGraph) ->
           (0 found : smLookup f.fnName sel.rows = Just (g, body)) ->
           (0 exact : sameInputs calls sel.facts f g body = True) ->
           RowPlan (Just sel) calls f

chooseRow : (source : Maybe CompletedRows) -> (calls : CalleeModes) -> (f : FnGraph) -> RowPlan source calls f
chooseRow Nothing _ _ = Fresh
chooseRow (Just sel) calls f with (smLookup f.fnName sel.rows) proof found
  _ | Nothing = Fresh
  _ | Just (g, body) with (sameInputs calls sel.facts f g body) proof same
    _ | False = Fresh
    _ | True = Shared g body found same

runMemoryModuleWithNotes : OptNotesConfig -> CalleeModes -> UIRModule -> LayoutTable -> Nat -> Maybe CompletedRows ->
                           (UIRModule, MemoryStats, List OptNote)
runMemoryModuleWithNotes noteCfg calls mod layouts borrowCnt reuse =
  if isNil mod.fns then (mod, { borrowParams := borrowCnt } zeroMemoryStats, [])
  else runST (\s => do
    counters <- newMemCounters {s} zeroMemoryStats
    noteLog <- newOptNoteLog noteCfg
    outFns <- newSTVec (length mod.fns)
    forEachST mod.fns (\fg => do
      fg' <- case chooseRow reuse calls fg of
        Shared _ done _ _ => pure done
        Fresh => runPerceusOnFnST calls layouts counters noteLog fg
      _ <- pushSTVec outFns fg'; pure ())
    fns' <- toListSTVec outFns; st <- readMemStats borrowCnt counters
    notes <- readOptNotesST noteLog
    pure ({ fns := fns' } mod, st, notes))

runMemoryModule : CalleeModes -> UIRModule -> LayoutTable -> Nat -> Maybe CompletedRows ->
                  (UIRModule, MemoryStats)
runMemoryModule calls mod layouts borrowCnt reuse =
  let (m, st, _) = runMemoryModuleWithNotes OptNotesOff calls mod layouts borrowCnt reuse
  in (m, st)

-- Borrowing a fresh value across a returned call would require a drop
-- on the way back. Expose tail transfers before choosing ownership.
preparedCallsWithNotes : OptNotesConfig -> (String -> Bool) -> Demands -> LayoutTable ->
                         (CalleeModes, UIRModule, Nat, List OptNote)
preparedCallsWithNotes noteCfg protected demands layouts =
  runBorrowInferenceWithNotes noteCfg protected demands (exposeTailCalls (prepareCalls demands)) layouts

-- Keep the input and its actual result together only while discharging
-- the original promise. Stats always come from the selected module.
export
data MemoryRun : (0 layouts : LayoutTable) -> Type where
  Rows : (calls : CalleeModes) -> (source : UIRModule) -> (0 count : Nat) ->
         (result : (UIRModule, MemoryStats)) ->
         (notes : List OptNote) ->
         (0 produced : runMemoryModule calls source layouts count Nothing = result) ->
         MemoryRun layouts

export
allocateRowsWithNotes : OptNotesConfig -> (String -> Bool) -> Demands -> (layouts : LayoutTable) -> MemoryRun layouts
allocateRowsWithNotes noteCfg protected demands layouts =
  let (calls, source, count, bNotes) = preparedCallsWithNotes noteCfg protected demands layouts in
  case optNotesEnabled noteCfg of
    False => Rows calls source count (runMemoryModule calls source layouts count Nothing) [] Refl
    True  =>
      let (_, _, mNotes) = runMemoryModuleWithNotes noteCfg calls source layouts count Nothing
      in Rows calls source count (runMemoryModule calls source layouts count Nothing) (bNotes ++ mNotes) Refl

export
memoryOutput : MemoryRun layouts -> (UIRModule, MemoryStats)
memoryOutput (Rows _ _ _ result _ _) = result

export
memoryNotes : MemoryRun layouts -> List OptNote
memoryNotes (Rows _ _ _ _ notes _) = notes

export
originalMemory : Demands -> (layouts : LayoutTable) -> MemoryRun layouts -> UIRModule
originalMemory demands layouts (Rows current source _ (owned, _) _ _) =
  let (earlier, original, count, _) = preparedCallsWithNotes OptNotesOff (const False) demands layouts
      rows = foldl (\acc, (g, f) => smInsert g.fnName (g, f) acc) smEmpty (zip source.fns owned.fns)
  in fst (runMemoryModule earlier original layouts count (Just (Finished current rows)))

public export
runMemoryPassWithStats : Demands -> LayoutTable -> (UIRModule, MemoryStats)
runMemoryPassWithStats demands layouts = memoryOutput (allocateRowsWithNotes OptNotesOff (const False) demands layouts)

public export
runMemoryPass : Demands -> LayoutTable -> UIRModule
runMemoryPass demands layouts = Builtin.fst (runMemoryPassWithStats demands layouts)
