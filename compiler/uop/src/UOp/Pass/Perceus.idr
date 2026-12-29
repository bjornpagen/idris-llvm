-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Exact Perceus DUP/DROP insertion, FBIP Reset+Reuse pairing (same-region and
||| cross-region switch-arm trees using target-exact 2-pass physical cell byte
||| sizes from `UOp.Pass.Layout`), uniqueness
||| promise verification, and linked memory planning on `Linear.ST`.
module UOp.Pass.Perceus

import Data.Bits
import Data.SortedMap as SM
import Data.SortedSet as SS
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Linear.ST
import UOp.Arena
import UOp.DisplayName
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Types
import UOp.Typed
import UOp.Pass.Carrier
import UOp.Pass.ExpandReuse
import UOp.Pass.Inline
import UOp.Pass.Layout
import UOp.Pass.OptNotes
import UOp.Pass.STTables
import UOp.Props
import public UOp.Pass.Borrow
import public UOp.Pass.Perceus.Live

%hide Prelude.(>>)
%default total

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
  newNodesVec       : STVec s UOpNode
  rgnCount          : Nat
  rgnCap            : Bound Regions
  paramCtors        : List (UOpId, Nat)
  counters          : MemCounters s
  note              : OptSubject -> OptOutcome -> ST s ()

putResultST : FnMutEnv s -> UOpNode -> ST s ()
putResultST env n = insertST env.defs n.nodeId (Result n)

freshResultIdST : FnMutEnv s -> ST s UOpId
freshResultIdST env = allotST env.nextIdRef

appendNodeST : FnMutEnv s -> CheckedNode nodeClass -> ST s ()
appendNodeST env checked = do
  putResultST env checked.node
  ignore (pushSTVec env.newNodesVec checked.node)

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
              InstTailCall nm => do
                forEachST termRoles.borrowed (markStmtNeedST idx sc markStk borAtTail borDirty)
                demote <- intersectsST owned borAtTail
                consumeWithPred r termRoles owned (testBitST borAtTail)
                ifST demote
                  (do dropDeadKeepMask r owned (Just borAtTail)
                      putResultST env
                        (mkStmtNode termCopy.nodeId env.retTy termCopy.home termCopy.src (InstCall nm) {result = Refl}).node
                      ignore (pushSTVec outStmts rn.term)
                      retId <- freshResultIdST env
                      appendNodeST env (mkTermNode retId r [rn.term] InstReturn)
                      dropDeadKeepMask r owned Nothing
                      flushRegion r ({ term := retId } rn))
                  (do dropDeadKeepMask r owned Nothing
                      flushRegion r rn)
                clearDirtyBitsST borAtTail borDirty
              InstSwitch arms defR => emitBranchTerm r rn owned (switchTargets arms defR)
              InstJump targetR => do
                clearAllST branchLive
                unionChildMinusParamsIntoST idx sc targetR branchLive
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

-- Both searches visit statements in order. Retain one licensed winner,
-- replacing it only for a strictly larger number of untouched fields.
select : {0 cell : DropCell} -> STRef s (Maybe (Candidate cell, Bits64)) -> Candidate cell -> ST s ()
select best item = do
  let score = countBits64 item.mask
  Just (_,prior) <- readSTRef best | Nothing => writeSTRef best (Just (item, score))
  whenST (score > prior) (writeSTRef best (Just (item, score)))

consider : FnMutEnv s -> (cell : DropCell) -> STRef s (Maybe (Candidate cell, Bits64)) -> UOpNode -> ST s ()
consider env cell choices n with (n.instr) proof fresh
  _ | InstCon sid cid FreshCell with (cell.eligibility)
    _ | Unobserved unused = select choices (Reusable n sid cid 0 fresh (RetireFresh unused))
    _ | KeepConstructor with (cell.info.sumId == sid) proof valid
      _ | False = pure ()
      _ | True with (cell.sourceCid == cid) proof same
        _ | False with (cellBytes cell.info cid == Just cell.bytes) proof eqBytes
          _ | False = pure ()
          _ | True  =
            select choices (Reusable n sid cid 0 fresh
              (RetagSameSum (equalNatSound cell.info.sumId sid valid) (sameMaybeNat _ _ eqBytes)))
        _ | True = do
          mask <- reuseUnchangedMaskST env.defs cell.dead cell.info cid n.src
          select choices (Reusable n sid cid mask fresh
            (UpdateCell (equalNatSound cell.info.sumId sid valid) (equalNatSound cell.sourceCid cid same)))
  _ | _ = pure ()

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
          ignore (pushSTVec pool (i, s)))))
    hd <- readSTRef hasDropRef; hc <- readSTRef hasConRef
    whenST (hd && hc) $ do
      visitDrops env layouts rn.stmts $ \i,cell => do
        Just pool <- lookupST consBySize cell.bytes
          | Nothing => env.note (SubjNode cell.dead)
                         (OptDeclined (DeclReuseNoMatchingCon cell.bytes))
        choices <- newSTRef Nothing; pLen <- lenSTVec pool
        forRangeST 0 pLen $ \pi => do
          Just (j,cId) <- readSTVec pool pi | Nothing => pure ()
          whenST (j > i) $ do
            Just con <- resultAtST env.defs cId | Nothing => pure ()
            consider env cell choices con
        Just (con,_) <- readSTRef choices
          | Nothing => env.note (SubjNode cell.dead)
                         (OptDeclined DeclReuseCtorMismatch)
        env.note (SubjNode cell.dead)
          (OptApplied (AppPerceusReuseSame cell.bytes))
        turnDropToResetST env cell
        rewriteConToReuseST env cell con)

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
      let True = r.ordinal < env.rgnCap.size | False => pure Nothing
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
  choices <- newSTRef Nothing
  forEachST stmts (\s => do
    mCNd <- resultAtST env.defs s
    whenJustST mCNd (\cNd => do
      whenST (conReuseBytes layouts cNd == Just cell.bytes) (consider env cell choices cNd)))
  map (map fst) (readSTRef choices)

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

materializeFnST : FnGraph -> STMap UOpId s Definition -> STMap RegionId s RegionNode -> STVec s UOpNode -> ST s FnGraph
materializeFnST fg nTbl rTbl newVec = do
  nNew <- lenSTVec newVec
  outNodes <- newSTVec (length fg.nodes + nNew)
  forEachST fg.nodes (\nd => do m <- resultAtST nTbl nd.nodeId; ignore (pushSTVec outNodes (fromMaybe nd m)))
  forRangeST 0 nNew (\i => do
    mN <- readSTVec newVec i
    whenJustST mN (\nd => do m <- resultAtST nTbl nd.nodeId; ignore (pushSTVec outNodes (fromMaybe nd m))))
  outRgns <- newSTVec (length fg.regions)
  forEachST fg.regions (\rn => do m <- lookupST rTbl rn.rgnId; ignore (pushSTVec outRgns (fromMaybe rn m)))
  ns' <- toListSTVec outNodes; rs' <- toListSTVec outRgns
  pure ({ nodes := ns', regions := rs' } fg)

public export
ownedGraph : Demands -> List FnGraph -> UIRModule
ownedGraph d fs = let m = demandProgram d in MkUIRModule m.roots m.nextFn m.sums m.closures fs

-- There is one allocation. Each rewrite that removed an original call
-- must transport its uniqueness obligation, even if the callee is dead.
export
allocateRowsWithNotes : RustRegistry -> OptNotesConfig -> (FnId -> Bool) -> LayoutTable ->
                        Demands -> Either VerifyError (List FnGraph, MemoryStats, List OptNote)
allocateRowsWithNotes imports cfg protect layouts d = do
    exposed <- exposeOwnerCases protect d
    (calls, count, borrowed) <- preparedCallsWithNotes imports cfg protect layouts exposed
    runST $ \s => do
      counters <- MkMemCounters <$> newSTRef {s} 0 <*> newSTRef 0 <*> newSTRef 0 <*> newSTRef 0
      log <- newOptNoteLog cfg
      bodies <- mapListST (\fg => do
        False <- pure (isNil fg.nodes || isNil fg.regions) | True => pure fg
        d0 <- readSTRef counters.dupsRef; r0 <- readSTRef counters.dropsRef
        s0 <- readSTRef counters.resetsRef; u0 <- readSTRef counters.reusesRef
        idx <- buildFnIndexST layouts fg
        nxtRef <- newSTRef idx.nodeCap
        newVec <- newSTVec 32
        let env = MkFnMutEnv fg.retTy idx.defs idx.rgnTbl nxtRef newVec idx.rgnCount idx.rgnCap
                    (calleeParamCtors fg.fnId calls) counters (emitOptNoteST log PassPerceusReuse fg.fnName)
            isoRoots = map (.rgnId) (filter (\rn => rn.rgnId /= fg.root && isIsolatedKind rn.kind) fg.regions)
        forEachST (fg.root :: isoRoots) (runPerceusForScopeST calls idx env)
        runReusePairingOnEnvST env layouts (map (.rgnId) fg.regions)
        d1 <- readSTRef counters.dupsRef; r1 <- readSTRef counters.dropsRef
        s1 <- readSTRef counters.resetsRef; u1 <- readSTRef counters.reusesRef
        ifST (d0 == d1 && r0 == r1 && s0 == s1 && u0 == u1)
          (pure fg)
          (materializeFnST fg idx.defs idx.rgnTbl newVec)) (calleeBodies calls)
      stats <- MkMemoryStats count <$> readSTRef counters.dupsRef <*> readSTRef counters.dropsRef
                                   <*> readSTRef counters.resetsRef <*> readSTRef counters.reusesRef
      pure (Right (bodies, stats, borrowed ++ !(readOptNotesST log)))

-- Forward branch-scoped exclusivity check for `Unique` parameters, calls, and resets.

public export
record UniquenessRefusal where
  constructor MkUniquenessRefusal
  what, guidance : String

public export
Eq UniquenessRefusal where
  a == b = a.what == b.what && a.guidance == b.guidance

public export
Show UniquenessRefusal where
  show r = "unsupported (uniqueness): " ++ r.what ++ "\n  where: <module>:0:0\n  why: uniqueness\n  guidance: " ++ r.guidance

uniqRefuse : String -> UOpId -> String -> UniquenessRefusal
uniqRefuse fnName v reason =
  MkUniquenessRefusal
    (displayFnName fnName ++ " v" ++ show v ++ " (" ++ reason ++ ")")
    "transfer the sole owner without retaining aliases"

uniqTrackedNonSumTy : Ty -> Bool
uniqTrackedNonSumTy TStr = True; uniqTrackedNonSumTy TBig = True; uniqTrackedNonSumTy TBuffer = True
uniqTrackedNonSumTy (TArray _ _) = True; uniqTrackedNonSumTy (TLArray _ _) = True
uniqTrackedNonSumTy (TIOArray _) = True; uniqTrackedNonSumTy (TIORef _) = True
uniqTrackedNonSumTy (TClosure _) = True; uniqTrackedNonSumTy (TMemo _) = True
uniqTrackedNonSumTy _ = False

uniqTrackedTy : Ty -> Bool
uniqTrackedTy (TSum _) = True
uniqTrackedTy t        = uniqTrackedNonSumTy t

uniqTrackedVal : CheckedBody PhPostMemory ds -> UOpId -> Bool
uniqTrackedVal cb u = case bodyDef cb u of
  Nothing => True
  Just (Argument _ a) => uniqTrackedTy a.argTy
  Just (Result nd) => case nd.instr of
    InstConst (CAtom _ _) => False
    _                     => uniqTrackedTy nd.ty

record UniqState where
  constructor MkUniqState
  excl       : SS.SortedSet UOpId
  fromUnique : SS.SortedSet UOpId
  knownTag   : SM.SortedMap UOpId Nat
  parentOf   : SM.SortedMap UOpId UOpId
  childrenOf : SM.SortedMap UOpId (List UOpId)
  projected  : SS.SortedSet (UOpId, Nat)

emptyUniqState : UniqState
emptyUniqState = MkUniqState SS.empty SS.empty SM.empty SM.empty SM.empty SS.empty

uniqRevoke : Nat -> UOpId -> UniqState -> UniqState
uniqRevoke fuel root st = down fuel (up fuel root st) root
  where
    up : Nat -> UOpId -> UniqState -> UniqState
    up Z _ s = s
    up (S k) u s =
      let s1 = { excl $= SS.delete u } s in
      maybe s1 (\p => up k p s1) (SM.lookup u s1.parentOf)

    down : Nat -> UniqState -> UOpId -> UniqState
    down Z s _ = s
    down (S k) s u =
      let s1 = { excl $= SS.delete u } s in
      foldl (down k) s1 (fromMaybe [] (SM.lookup u s1.childrenOf))

uniqLineage : Nat -> SM.SortedMap UOpId UOpId -> UOpId -> List UOpId
uniqLineage Z _ u = [u]
uniqLineage (S k) ps u = maybe [u] (\p => u :: uniqLineage k ps p) (SM.lookup u ps)

uniqSelfAlias : Nat -> SM.SortedMap UOpId UOpId -> List UOpId -> Bool
uniqSelfAlias _ _ [] = False
uniqSelfAlias fuel ps (x :: xs) =
  let lx = uniqLineage fuel ps x in
  any (\y => any (`elem` uniqLineage fuel ps y) lx) xs || uniqSelfAlias fuel ps xs

record UniqEnv (0 ds : Declarations) where
  constructor MkUniqEnv
  fnName    : String
  body      : CheckedBody PhPostMemory ds
  sigs      : SM.SortedMap FnId (List (Ty, OwnershipMode))
  ctorCount : SM.SortedMap Nat Nat
  fuel      : Nat

uniqConsumeTracked : UniqEnv ds -> List UOpId -> UniqState -> UniqState
uniqConsumeTracked env us st =
  foldl (\acc, u => if uniqTrackedVal env.body u then uniqRevoke env.fuel u acc else acc) st us

uniqCheckCall : UniqEnv ds -> UOpId -> List (Ty, OwnershipMode) -> List UOpId -> UniqState ->
                Either UniquenessRefusal UniqState
uniqCheckCall env callId modes args envΓ =
  let tracked = filter (uniqTrackedVal env.body) args in
  if any (\(_, m) => m == Unique) modes && uniqSelfAlias env.fuel envΓ.parentOf tracked
    then Left (uniqRefuse env.fnName callId "aliased operands passed to Unique parameter")
    else go modes args envΓ
  where
    go : List (Ty, OwnershipMode) -> List UOpId -> UniqState -> Either UniquenessRefusal UniqState
    go ((_, Unique) :: ms) (u :: us) s =
      if not (SS.contains u s.excl)
        then Left (uniqRefuse env.fnName u "argument passed to Unique parameter is not exclusively owned")
        else go ms us (uniqRevoke env.fuel u s)
    go ((_, Owned) :: ms) (u :: us) s = go ms us (uniqConsumeTracked env [u] s)
    go ((_, Borrow) :: ms) (_ :: us) s = go ms us s
    go _ (u :: us) s = go [] us (uniqConsumeTracked env [u] s)
    go _ [] s = Right s

uniqStep : UniqEnv ds -> UOpNode -> UniqState -> Either UniquenessRefusal UniqState
uniqStep env nd envΓ =
  let mkFresh : Nat -> Bool -> List UOpId -> UniqState
      mkFresh cid tokOk fields =
        let tracked = filter (uniqTrackedVal env.body) fields
            allExcl = tokOk && all (`SS.contains` envΓ.excl) tracked && not (uniqSelfAlias env.fuel envΓ.parentOf tracked)
            s1 = foldl (\acc, u => uniqRevoke env.fuel u acc) envΓ tracked
        in { knownTag $= SM.insert nd.nodeId cid, excl $= if allExcl then SS.insert nd.nodeId else id } s1
  in case nd.instr of
    InstAlloc AllocCaf => Right envΓ
    InstCon _ cid FreshCell => Right (mkFresh cid True nd.src)
    InstCon _ _ StaticCell => Right envΓ
    InstCon _ cid (OpenFields _ _) => Right (mkFresh cid True nd.src)
    InstReuse _ cid _ => case nd.src of
      tok :: fields => Right (mkFresh cid (SS.contains tok envΓ.excl) fields)
      [] => Right envΓ
    InstField sid cid fIdx => case nd.src of
      [p] =>
        let tagOk = SM.lookup sid env.ctorCount == Just 1 || SM.lookup p envΓ.knownTag == Just cid
            fresh = not (SS.contains (p, fIdx) envΓ.projected)
        in if uniqTrackedTy nd.ty && SS.contains p envΓ.excl && tagOk && fresh
             then Right $ { excl $= SS.insert nd.nodeId
                          , parentOf $= SM.insert nd.nodeId p
                          , childrenOf $= SM.insert p (nd.nodeId :: fromMaybe [] (SM.lookup p envΓ.childrenOf))
                          , projected $= SS.insert (p, fIdx)
                          , fromUnique $= if SS.contains p envΓ.fromUnique then SS.insert nd.nodeId else id
                          } envΓ
             else Right envΓ
      _ => Right envΓ
    InstDup => case nd.src of [v] => Right (uniqConsumeTracked env [v] envΓ); _ => Right envΓ
    InstReset _ => case nd.src of
      [x] => if SS.contains x envΓ.fromUnique && not (SS.contains x envΓ.excl)
               then Left (uniqRefuse env.fnName x "Unique value was shared before reset")
               else Right (uniqRevoke env.fuel x envΓ)
      _ => Right envΓ
    InstCall callee => uniqCheckCall env nd.nodeId (fromMaybe [] (SM.lookup callee env.sigs)) nd.src envΓ
    InstLambda _ _ => Right (uniqConsumeTracked env nd.src envΓ)
    InstMemoDelay _ _ => Right (uniqConsumeTracked env nd.src envΓ)
    _ => Right (if nd.op == OpWhere then uniqConsumeTracked env (drop 1 nd.src) envΓ else envΓ)

-- Retaining an exclusive field then releasing its exclusive parent
-- transfers one child credit. No instruction may observe the temporary copy.
moveField : UniqEnv ds -> UniqState -> UOpId -> UOpId -> Maybe UniqState
moveField env st d r = do
  dup <- bodyNode env.body d
  InstDup <- pure dup.instr | _ => Nothing
  [child] <- pure dup.src | _ => Nothing
  parent <- SM.lookup child st.parentOf
  True <- pure (SS.contains child st.excl && SS.contains parent st.excl) | False => Nothing
  reset <- bodyNode env.body r
  InstReset ReleaseFields <- pure reset.instr | _ => Nothing
  True <- pure (reset.src == [parent]) | False => Nothing
  pure ({ parentOf $= SM.delete child, excl $= SS.insert child }
          (uniqRevoke env.fuel parent st))

uniqWalk : UniqEnv ds -> UniqState -> List UOpId -> Either UniquenessRefusal UniqState
uniqWalk env st [] = Right st
uniqWalk env st (u :: rest) =
  case rest of
    r :: more => case moveField env st u r of
      Just moved => uniqWalk env moved more
      Nothing => one
    [] => one
  where
    one : Either UniquenessRefusal UniqState
    one = do
      Just n <- pure (bodyNode env.body u) | Nothing => uniqWalk env st rest
      next <- uniqStep env n st
      uniqWalk env next rest

uniqCheckRgn : Nat -> UniqEnv ds -> RegionId -> UniqState -> Either UniquenessRefusal ()
uniqCheckRgn Z _ _ _ = Right ()
uniqCheckRgn (S k) env rid envΓ0 = case bodyRegion env.body rid of
  Nothing => Right ()
  Just r => do
    let stStart = if isIsolatedKind r.kind then emptyUniqState
                  else foldl (\acc, a => if a.argMode == Unique && uniqTrackedTy a.argTy
                                           then { excl $= SS.insert a.argId, fromUnique $= SS.insert a.argId } acc
                                           else acc) envΓ0 r.args
    envΓ1 <- uniqWalk env stStart r.stmts
    case bodyNode env.body r.term of
      Nothing => Right ()
      Just term => case term.instr of
        InstTailCall callee => () <$ uniqCheckCall env term.nodeId (fromMaybe [] (SM.lookup callee env.sigs)) term.src envΓ1
        InstSwitch arms defR =>
          let scrTag = case term.src of
                         [sc] => case bodyNode env.body sc of
                                   Just sn => case (sn.instr, sn.src) of
                                                (InstTag, [t]) => Just t
                                                _ => Nothing
                                   Nothing => Nothing
                         _ => Nothing
          in do _ <- traverse_ (\(key, armR) => uniqCheckRgn k env armR (maybe envΓ1 (\t => { knownTag $= SM.insert t (cast key) } envΓ1) scrTag)) arms
                uniqCheckRgn k env defR envΓ1
        InstJump target => case bodyRegion env.body target of
          Nothing => Right ()
          Just jr => do
            let tracked = filter (uniqTrackedVal env.body) term.src
            _ <- when (any (\a => a.argMode == Unique) jr.args && uniqSelfAlias env.fuel envΓ1.parentOf tracked) $
              Left (uniqRefuse env.fnName term.nodeId "aliased operands jumped to Unique join parameter")
            let bindArg : UniqState -> (BlockArg, UOpId) -> Either UniquenessRefusal UniqState
                bindArg s (a, u) =
                  let isTracked = uniqTrackedTy a.argTy
                      wasExcl = SS.contains u s.excl in
                  case a.argMode of
                    Unique =>
                      if isTracked
                        then if wasExcl
                               then Right ({ excl $= SS.insert a.argId, fromUnique $= SS.insert a.argId } (uniqRevoke env.fuel u s))
                               else Left (uniqRefuse env.fnName u "non-exclusive argument jumped to Unique join parameter")
                        else Right s
                    Owned =>
                      let s' = uniqConsumeTracked env [u] s in
                      Right (if isTracked && wasExcl then { excl $= SS.insert a.argId } s' else s')
                    Borrow => Right s
            jSt <- foldlM bindArg envΓ1 (zip jr.args term.src)
            uniqCheckRgn k env target jSt
        _ => Right ()

uniqCheckFn : SM.SortedMap FnId (List (Ty, OwnershipMode)) -> SM.SortedMap Nat Nat -> CheckedBody PhPostMemory ds -> Either UniquenessRefusal ()
uniqCheckFn sigs ctorCount cb = do
  let fg = checkedGraph cb
  _ <- traverse_ (\r => traverse_ (\a =>
    if a.argMode == Unique && uniqTrackedNonSumTy a.argTy
      then Left (uniqRefuse fg.fnName a.argId "Unique parameter must be a sum type, not a tracked non-sum value")
      else Right ()) r.args) fg.regions
  let env = MkUniqEnv fg.fnName cb sigs ctorCount (S (bodyNodeCount cb + bodyRegionCount cb))
  _ <- uniqCheckRgn (S (length fg.regions)) env fg.root emptyUniqState
  traverse_ (\r => if isIsolatedKind r.kind
                     then uniqCheckRgn (S (length fg.regions)) env r.rgnId emptyUniqState
                     else Right ()) fg.regions

||| Verify exclusive ownership for every `Unique` parameter, call site, and reset
||| using a forward, branch-scoped analysis over the module's regions.
public export
checkUniquenessPromises : (m : UIRModule) ->
                          (linked : LinkedProof PhPostMemory imports m) ->
                          Either UniquenessRefusal ()
checkUniquenessPromises m lp =
  if not (any (any (any (\a => a.argMode == Unique) . (.args)) . (.regions)) m.fns) then Right ()
  else
    let sigs = foldl (\acc, fg => maybe acc (\r => SM.insert fg.fnId (map (\a => (a.argTy, a.argMode)) r.args) acc)
                                        (find (\r => r.rgnId == fg.root) fg.regions)) SM.empty m.fns
        ctorCount = foldl (\acc, (sid, cs) => SM.insert sid (length cs) acc) SM.empty m.sums
    in traverse_ (uniqCheckFn sigs ctorCount) (linkedBodies lp)
