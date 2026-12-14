-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Exact Perceus DUP/DROP insertion, FBIP Reset+Reuse pairing (same-region and
||| cross-region switch-arm trees using target-exact 2-pass physical cell byte
||| sizes from `UOp.Pass.Layout`), dead-parameter stripping, uniqueness
||| promise verification, and top-level `runMemoryPass` orchestration on `Linear.ST`.
module UOp.Pass.Perceus

import Array.Core
import Data.Bits
import Data.Fin
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.SortedMap
import Data.SortedMap.Dependent as DM
import Decidable.Equality
import Linear.ST
import UOp.Arena
import UOp.Switch
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Types
import UOp.Typed
import UOp.Wire
import UOp.Pass.Demand
import UOp.Pass.ExpandReuse
import UOp.Pass.Layout
import UOp.Pass.InlineUtil
import UOp.Pass.Rewrite
import UOp.Pass.STTables
import UOp.Pass.Tail
import public UOp.Pass.Borrow
import public UOp.Pass.PerceusLive

%hide Prelude.(>>)
%default total

-- A live credit stops the search at this value. An uncounted view
-- instead depends on every possible backing value, including both
-- alternatives of a select. Missing or spent sources have no proof.
data Backing = Pinned | Spent | Through UOpId (List UOpId)

data Readable : (0 source : UOpId -> Backing) -> UOpId -> Type where
  Held : (0 ok : source u = Pinned) -> Readable source u
  Loan : (0 via : source u = Through v vs) ->
         (0 roots : All (Readable source) (v :: vs)) -> Readable source u

-- Evidence is tied to the exact credit query, so an invalidating
-- ownership operation cannot reuse the previous walk.
record Seen (0 source : UOpId -> Backing) (0 u : UOpId) where
  constructor Proven
  0 evidence : Readable source u

record CheckedReads (0 source : UOpId -> Backing) (0 us : List UOpId) where
  constructor ReadOK
  seen : DM.SortedDMap UOpId (\u => Seen source u)
  0 readable : All (Readable source) us

-- A credited projection terminates the path. Otherwise *any* parent
-- can be the actual backing, including the unselected arm of a Where.
data PathTo : (0 source : UOpId -> Backing) -> UOpId -> UOpId -> Type where
  ThisValue : PathTo source u u
  ViaParent : source u = Through v vs -> Elem p (v :: vs) ->
              PathTo source p x -> PathTo source u x

0 noDanglingRead : CheckedReads source us -> Elem u us ->
                   PathTo source u x -> source x = Spent -> Void
noDanglingRead reads atUse path dead = follow (indexAll atUse reads.readable) path dead
  where
    follow : Readable source a -> PathTo source a b -> source b = Spent -> Void
    follow (Held ok) ThisValue gone = case trans (sym ok) gone of Refl impossible
    follow (Loan via _) ThisValue gone = case trans (sym via) gone of Refl impossible
    follow (Held ok) (ViaParent via _ _) _ = case trans (sym ok) via of Refl impossible
    follow (Loan first roots) (ViaParent via atParent next) gone =
      case trans (sym first) via of Refl => follow (indexAll atParent roots) next gone

-- A simple projection path contains at most one occurrence of each
-- definition. Only proofs with all parents discharged enter the memo.
checkReads : Nat -> (source : UOpId -> Backing) ->
             DM.SortedDMap UOpId (\u => Seen source u) -> (us : List UOpId) ->
             Either OwnershipError (CheckedReads source us)
checkReads _ _ seen [] = Right (ReadOK seen [])
checkReads path source seen (u :: us) with (source u) proof origin
  _ | Spent = Left (ErrUseAfterConsume u)
  _ | Pinned = do
    ReadOK done rest <- checkReads path source seen us
    Right (ReadOK done (Held origin :: rest))
  _ | Through v vs = case DM.lookupPrecise u seen of
    Just (Proven known) => do
      ReadOK done rest <- checkReads path source seen us
      Right (ReadOK done (known :: rest))
    Nothing => case path of
      Z => Left (ErrUseAfterConsume u)
      S shorter => do
        ReadOK parents roots <- checkReads shorter source seen (v :: vs)
        ReadOK done rest <- checkReads path source (DM.insert u (Proven (Loan origin roots)) parents) us
        Right (ReadOK done (Loan origin roots :: rest))

backingAt : DenseIndex Backing -> (UOpId -> Bool) -> UOpId -> Backing
backingAt defs credit u = case denseLookup u defs of
  Nothing => Spent
  Just Pinned => Pinned
  Just support => if credit u then Pinned else support

-- Pass the built index to a separate worker. Placing the index under
-- an eta-expanded callback would rebuild the graph at every statement.
readFrom : Nat -> DenseIndex Backing -> ReadCheck
readFrom path defs credit us =
  map (const ()) (checkReads path (backingAt defs credit) DM.empty us)

||| Build one definition index per graph. The count checker supplies
||| current credits on each read, including unpacked slots and loads.
export
prepareReadsWith : (UOpId -> Maybe (UOpId,List UOpId)) -> (Ty -> Bool) -> FnGraph -> ReadCheck
prepareReadsWith via managed fg =
  let cap = definitionCapacity fg
      definitions : DenseIndex Backing
      definitions = runST (\s => do
        slots <- newSTArray {s} cap (the (Maybe Backing) Nothing)
        forEachST fg.nodes (\n => writeSTArrayNat slots n.nodeId (Just (stmt n)))
        forEachST fg.regions (\r => forEachST r.args (\a => writeSTArrayNat slots a.argId (Just (arg a))))
        pure (MkDenseIndex !(freezeSTArray slots)))
  in readFrom cap definitions
  where
    arg : BlockArg -> Backing
    arg a = case a.argMode of
      Borrow => case via a.argId of
        Just (v, vs) => Through v vs
        Nothing => Pinned
      _ => if requiresCredit managed a.argTy then Spent else Pinned

    stmt : UOpNode -> Backing
    stmt n = if isImmortalVal n || not (requiresCredit managed n.ty) then Pinned
             else case loanParents n of [] => Spent; v :: vs => Through v vs

export
prepareReads : (Ty -> Bool) -> FnGraph -> ReadCheck
prepareReads = prepareReadsWith (const Nothing)

||| A jump reads its entire actual vector in the old environment.
||| A Borrow slot must outlive every local credit that could move or
||| be spent in the destination. Assume that invariant on the source
||| slots, then check every edge, including repeats to an outer loop.
||| At the boundary the caller supplies the initial loans. A saved
||| frame can additionally pin a value at one particular transfer.
export
verifyTransfersAt : (UOpNode -> UOpId -> Bool) -> ReadCheck ->
                    SortedMap String FnSig -> FnGraph -> Either OwnershipError ()
verifyTransfersAt pins reads sigs fg =
  traverse_ (incoming (denseFromKeyed (.rgnId) fg.regions)) fg.nodes
  where
    recordLoan : List UOpId -> UOpId -> OwnershipMode -> Either OwnershipError (List UOpId)
    recordLoan loans u Borrow = Right (u :: loans)
    recordLoan loans _ _ = Right loans

    transfer : UOpNode -> OperandModes -> Either OwnershipError ()
    transfer n modes = do
      loans <- foldOperandModes recordLoan [] modes n.src
      case loans of
        [] => Right ()
        _ => reads (pins n) loans

    incoming : DenseIndex RegionNode -> UOpNode -> Either OwnershipError ()
    incoming blocks n = case n.instr of
      InstJump bid => case denseLookup bid blocks of
        Nothing => Left (ErrBranchOwnershipMismatch bid n.src [])
        Just target => transfer n (BySignature (map argSpec target.args))
      InstTailCall name => case Data.SortedMap.lookup name sigs of
        Nothing => Left (ErrUseAfterConsume n.nodeId)
        Just sig => transfer n (BySignature sig.params)
      _ => Right ()

export
verifyTransfers : ReadCheck -> SortedMap String FnSig -> FnGraph -> Either OwnershipError ()
verifyTransfers = verifyTransfersAt (\_, _ => False)

export
verifyIndexed : (Ty -> Bool) -> Phase -> SortedMap String FnSig -> FnGraph -> Either OwnershipError ()
verifyIndexed managed ph signatures fg = do
  let reads = prepareReads managed fg
  _ <- verifyPerceusWith reads managed ph signatures fg
  when (phaseOrd ph >= phaseOrd PhPostMemory) (verifyTransfers reads signatures fg)

public export
verifyPerceus : (Ty -> Bool) -> Phase -> List FnSig -> FnGraph -> Either OwnershipError ()
verifyPerceus managed ph sigs = verifyIndexed managed ph (indexSignatures sigs)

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

intersectsST : STBitSet s -> STBitSet s -> ST s Bool
intersectsST a b = do
  hit <- newSTRef False
  forEachBitST a (\x => do h <- readSTRef hit; unlessST h (do m <- testBitST b x; whenST m (writeSTRef hit True)))
  readSTRef hit

-- 1. Exact Perceus DUP/DROP insertion in flat Linear.ST
--    Uses one reusable `lastNeed : STArray s nodeCap Nat` per scope instead of
--    allocating one BitSet per statement (O(S + |uses|) time & O(1) queries).

record FnMutEnv (0 s : Type) where
  constructor MkFnMutEnv
  retTy             : Ty
  defs              : STNatMap s Definition
  rgnTbl            : STTable s RegionNode
  nextIdRef         : STRef s Nat
  newNodesVec       : STVec s UOpNode
  rgnCount, rgnCap  : Nat
  counters          : MemCounters s

putResultST : FnMutEnv s -> UOpNode -> ST s ()
putResultST env n = insertST env.defs n.nodeId (Result n)

freshResultIdST : FnMutEnv s -> ST s UOpId
freshResultIdST env = do
  nid <- readSTRef env.nextIdRef
  writeSTRef env.nextIdRef (S nid)
  pure nid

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

runPerceusForScopeST : CallFacts -> FnIndexST s -> FnMutEnv s -> RegionId -> ST s ()
runPerceusForScopeST calls idx env scopeRoot = do
  sc <- analyzePerceusScopeST calls idx scopeRoot
  let nCap = idx.nodeCap
  ownedAtEntry <- newSTTable idx.rgnCap
  qVec <- newSTVec (max 4 (length sc.scopeRgns)); qHead <- newSTRef (the Nat 0)
  rootOwn <- newSTBitSet nCap
  insertST ownedAtEntry scopeRoot rootOwn
  _ <- pushSTVec qVec scopeRoot
  lastNeed <- newSTArray nCap (the Nat 0); lnDirty <- newSTVec 32; termLive <- newSTBitSet nCap
  markStk <- newSTVec 32; stmtNeed <- newSTBitSet nCap; needDirty <- newSTVec 16
  outStmts <- newSTVec 32; borAtTail <- newSTBitSet nCap; liveAny <- newSTBitSet nCap; keepAcross <- newSTBitSet nCap
  let enqueueChild : RegionId -> Maybe (STBitSet s) -> Bool -> ST s ()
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
        prev <- map (fromMaybe 0) (readSTArrayNat lastNeed u)
        whenST (tag > prev) $ do
          whenST (prev == 0) (do _ <- pushSTVec lnDirty u; pure ())
          writeSTArrayNat lastNeed u tag
  let markLastNeed = markLastNeedST idx sc markStk lastNeed lnDirty
  let dropDeadKeepMask : RegionId -> STBitSet s -> Maybe (STBitSet s) -> ST s ()
      dropDeadKeepMask r owned mKeep =
        forEachBitST owned (\v => do
          k <- case mKeep of Just km => testBitST km v; Nothing => pure False
          unlessST k (clearBitST owned v >> emitDropST env r v outStmts))
  let consumeWithPred : RegionId -> OperandRoles -> STBitSet s -> (UOpId -> ST s Bool) -> ST s ()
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
  let emitBranchTerm : RegionId -> RegionNode -> STBitSet s -> List RegionId -> ST s ()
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
              ln <- map (fromMaybe 0) (readSTArrayNat lastNeed p)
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
                ifST pinned (pure True) (map (\m => fromMaybe 0 m > afterTag) (readSTArrayNat lastNeed u)))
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
                ln <- map (fromMaybe 0) (readSTArrayNat lastNeed v)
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
                liveAft <- map (\m => fromMaybe 0 m > afterTag) (readSTArrayNat lastNeed sid)
                isProm <- testBitST sc.promotedFieldOwned sid
                ifST isProm
                  (whenST liveAft (emitDupST env r sid outStmts >> setBitST owned sid))
                  (ifST (not liveAft) (emitDropST env r sid outStmts) (setBitST owned sid))
              forEachBitST owned (\v => do
                ln <- map (fromMaybe 0) (readSTArrayNat lastNeed v)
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
                        (mkStmtNode termCopy.nodeId env.retTy termCopy.home termCopy.src (InstCall nm)).node
                      _ <- pushSTVec outStmts rn.term
                      retId <- freshResultIdST env
                      appendNodeST env (mkTermNode retId r [rn.term] InstReturn)
                      dropDeadKeepMask r owned Nothing
                      stmts' <- toListSTVec outStmts
                      insertST env.rgnTbl r (insertBindings ({ term := retId } rn) stmts'))
                  (do dropDeadKeepMask r owned Nothing
                      stmts' <- toListSTVec outStmts; insertST env.rgnTbl r (insertBindings rn stmts'))
              InstSwitch arms defR => emitBranchTerm r rn owned (map fst (switchEntries arms defR))
              InstJump targetR => do
                clearAllST keepAcross
                unionChildMinusParamsIntoST idx sc targetR keepAcross
                consumeWithPred r termRoles owned (testBitST keepAcross)
                dropDeadKeepMask r owned (Just keepAcross)
                enqueueChild targetR (Just owned) True
                stmts' <- toListSTVec outStmts; insertST env.rgnTbl r (insertBindings rn stmts')
              _ => do stmts' <- toListSTVec outStmts; insertST env.rgnTbl r (insertBindings rn stmts'))
          nLn <- lenSTVec lnDirty
          forRangeST 0 nLn (\di => do mu <- readSTVec lnDirty di; whenJustST mu (\u => writeSTArrayNat lastNeed u 0))
          clearSTVec lnDirty))
      pure True

-- 2. FBIP Reset+Reuse pairing using target-exact 2-pass physical cell sizes

-- Only a physical write can be skipped. Reconstructing a zero-byte
-- value across a continuation requires neither a slot nor a saved origin.
reuseUnchangedMaskST : STNatMap s Definition -> UOpId -> SumLayoutInfo -> UOpNode -> ST s Bits64
reuseUnchangedMaskST defs dead si n = do
  let InstCon sid cid _ = n.instr | _ => pure 0
  let True = si.sumId == sid | False => pure 0
  let Just cl = findCtor cid si | Nothing => pure 0
  foldListST (mark cid) 0 (ctorFields cl)
  where
    mark : Nat -> Bits64 -> FieldSlot -> ST s Bits64
    mark cid mask f = do
      let True = f.byteSize /= 0 | False => pure mask
      let Just k = natToFin f.logicalIdx 64 | Nothing => pure mask
      let Just u = getAt f.logicalIdx n.src | Nothing => pure mask
      Just d <- lookupST defs u | Nothing => pure mask
      pure (if projection d == Just (dead, si.sumId, cid, f.logicalIdx)
              then mask .|. shiftL 1 k else mask)

cellBytes : SumLayoutInfo -> Nat -> Maybe Nat
cellBytes si cid = do
  cl <- findCtor cid si
  if ctorIsAtom cl then Nothing else Just (ctorTotalBytes cl)

lookupDropSumInfoST : FnMutEnv s -> STTable s SumLayoutInfo -> UOpId -> ST s (Maybe SumLayoutInfo)
lookupDropSumInfoST env sumTbl deadId = do
  Just d <- lookupST env.defs deadId | Nothing => pure Nothing
  let TSum sid = defTy d | _ => pure Nothing
  case d of
    Result n => ifST (isImmortalVal n) (pure Nothing) (lookupST sumTbl sid)
    Argument _ _ => lookupST sumTbl sid

dropReuseBytesWithInfoST : FnMutEnv s -> UOpId -> SumLayoutInfo -> RegionId -> ST s (Maybe Nat)
dropReuseBytesWithInfoST env xNd xInfo rgnId = do
  mCid <- findKnownCtorIdST xInfo (resultAtST env.defs) (lookupST env.rgnTbl) (S env.rgnCount) rgnId xNd
  pure (maybe xInfo.uniformCellBytes (cellBytes xInfo) mCid)

conReuseBytesST : STTable s SumLayoutInfo -> UOpNode -> ST s (Maybe Nat)
conReuseBytesST sumTbl conNd = case conNd.instr of
  InstCon cSid cCid FreshCell => do
      mInfo <- lookupST sumTbl cSid
      pure (mInfo >>= flip cellBytes cCid)
  _ => pure Nothing

isFullDropNode : UOpNode -> Maybe UOpId
isFullDropNode nd = case (nd.instr, nd.src) of (InstDrop DropFull, [x]) => Just x; _ => Nothing

turnDropToResetST : FnMutEnv s -> UOpNode -> ST s ()
turnDropToResetST env dropNd = do
  putResultST env (mkStmtNode dropNd.nodeId TReuseTok dropNd.home dropNd.src (InstReset ReleaseFields)).node
  modifySTRef env.counters.dropsRef (\d => minus d 1); modifySTRef env.counters.resetsRef S

-- The chosen mask is also the rewrite's exact field certificate. It
-- stays with the constructor while the two regions are being paired.
record Candidate where
  constructor Reusable
  node : UOpNode
  mask : Bits64

consider : FnMutEnv s -> SumLayoutInfo -> UOpId -> STRef s (List Candidate) -> UOpNode -> ST s ()
consider env info dead choices n = do
  mask <- reuseUnchangedMaskST env.defs dead info n
  modifySTRef choices (\cs => case cs of
    [] => [Reusable n mask]
    c :: _ => if mask == 0 then cs
              else if c.mask == 0 then [Reusable n mask]
              else Reusable n mask :: cs)

-- Single candidates need no score. Competing masks are immutable
-- machine words. Prefer the earlier statement on a tie, since the
-- pool was accumulated in reverse order.
choose : List Candidate -> Maybe Candidate
choose [] = Nothing
choose [only] = Just only
choose (c :: rest@(_ :: _)) =
  Just (fst (foldl better (c, countBits64 c.mask) rest))
  where
    better : (Candidate, Bits64) -> Candidate -> (Candidate, Bits64)
    better old new = let score = countBits64 new.mask in
      if score >= snd old then (new, score) else old

rewriteConToReuseST : FnMutEnv s -> UOpId -> Candidate -> ST s ()
rewriteConToReuseST env tokId (Reusable conNd mask) = case conNd.instr of
  InstCon sid cid _ => do
    putResultST env (mkStmtNode conNd.nodeId conNd.ty conNd.home (tokId :: conNd.src) (InstReuse sid cid (TryReuse mask))).node
    modifySTRef env.counters.reusesRef S
  _ => pure ()

-- Same-region pairing using per-byte-size-class `STTable s (STVec s (Nat, UOpId))` pools
pairSameRegionST : FnMutEnv s -> STTable s SumLayoutInfo -> RegionId -> ST s ()
pairSameRegionST env sumTbl rgnId = do
  mRn <- lookupST env.rgnTbl rgnId
  whenJustST mRn (\rn => do
    consBySize <- newSTTable 64; hasDropRef <- newSTRef False; hasConRef <- newSTRef False; idxRef <- newSTRef (the Nat 0)
    forEachST rn.stmts (\s => do
      i <- readSTRef idxRef; writeSTRef idxRef (S i)
      mNd <- resultAtST env.defs s
      whenJustST mNd (\nd => do
        whenST (isJust (isFullDropNode nd)) (writeSTRef hasDropRef True)
        mSz <- conReuseBytesST sumTbl nd
        whenJustST mSz (\sz => do
          writeSTRef hasConRef True
          mPool <- lookupST consBySize sz
          pool <- case mPool of Just p => pure p; Nothing => do p <- newSTVec 4; insertST consBySize sz p; pure p
          _ <- pushSTVec pool (i, s); pure ())))
    hd <- readSTRef hasDropRef; hc <- readSTRef hasConRef
    whenST (hd && hc) $ do
      choices <- newSTRef []; writeSTRef idxRef 0
      forEachST rn.stmts (\s => do
        i <- readSTRef idxRef; writeSTRef idxRef (S i)
        mNd <- resultAtST env.defs s
        whenJustST mNd (\dropNd =>
          whenJustST (isFullDropNode dropNd) (\xId => do
            mInfo <- lookupDropSumInfoST env sumTbl xId
            whenJustST mInfo (\xInfo => do
              mBytes <- dropReuseBytesWithInfoST env xId xInfo rgnId
              whenJustST mBytes (\bytes => do
                mPool <- lookupST consBySize bytes
                whenJustST mPool (\pool => do
                  writeSTRef choices []; pLen <- lenSTVec pool
                  forRangeST 0 pLen (\pi => do
                    mEntry <- readSTVec pool pi
                    whenJustST mEntry (\(j, cId) => whenST (j > i) $ do
                      mCNd <- resultAtST env.defs cId
                      whenJustST mCNd (\cNd => whenST (cNd.op == OpCon) (consider env xInfo xId choices cNd))))
                  mBest <- map choose (readSTRef choices)
                  whenJustST mBest (\con => turnDropToResetST env dropNd >> rewriteConToReuseST env dropNd.nodeId con))))))))

switchArmTargetsST : FnMutEnv s -> RegionId -> ST s (List RegionId)
switchArmTargetsST env rgnId = do
  Just rn <- lookupST env.rgnTbl rgnId | Nothing => pure []
  Just n <- resultAtST env.defs rn.term | Nothing => pure []
  let InstSwitch arms defR = n.instr | _ => pure []
  pure (map fst (switchEntries arms defR))

findBestConInArmST : FnMutEnv s -> STTable s SumLayoutInfo -> SumLayoutInfo -> Nat -> UOpId -> List UOpId -> ST s (Maybe Candidate)
findBestConInArmST env sumTbl xInfo targetBytes deadId stmts = do
  choices <- newSTRef []
  forEachST stmts (\s => do
    mCNd <- resultAtST env.defs s
    whenJustST mCNd (\cNd => do
      mSz <- conReuseBytesST sumTbl cNd
      whenST (mSz == Just targetBytes) (consider env xInfo deadId choices cNd)))
  map choose (readSTRef choices)

-- Cross-region switch-arm Drop(Full, x) -> Reset(x) + arm Reuse + sibling Drop(MaybeToken).
-- Resolve each arm separately because constructors of a sum can differ in size.
pairCrossRegionST : FnMutEnv s -> STTable s SumLayoutInfo ->
                    STBitSet s -> STBitSet s ->
                    STVec s RegionId -> STVec s RegionId -> RegionId -> ST s ()
pairCrossRegionST env sumTbl seenBs hasRBs workVec orderVec rgnId = do
  rootArms <- switchArmTargetsST env rgnId
  unlessST (isNil rootArms) $ do
    mRn <- lookupST env.rgnTbl rgnId
    whenJustST mRn (\rn =>
      forEachST rn.stmts (\s => do
        mNd <- resultAtST env.defs s
        whenJustST mNd (\dropNd =>
          whenJustST (isFullDropNode dropNd) (\xId => do
            mInfo <- lookupDropSumInfoST env sumTbl xId
            whenJustST mInfo (\xInfo => do
              clearAllST seenBs; clearAllST hasRBs; clearSTVec workVec; clearSTVec orderVec
              direct <- newSTTable env.rgnCap
              forEachST (reverse rootArms) (\cr => do _ <- pushSTVec workVec cr; pure ())
              whileFuelST (S env.rgnCount) $ do
                mCr <- popSTVec workVec
                case mCr of
                  Nothing => pure False
                  Just cr => do
                    vis <- testBitST seenBs cr
                    unlessST vis $ do
                      setBitST seenBs cr; _ <- pushSTVec orderVec cr
                      mCrn <- lookupST env.rgnTbl cr
                      whenJustST mCrn (\crn => do
                        mArmBytes <- dropReuseBytesWithInfoST env xId xInfo cr
                        mHit <- case mArmBytes of
                                  Just tb => findBestConInArmST env sumTbl xInfo tb xId crn.stmts
                                  Nothing => pure Nothing
                        case mHit of
                          Just con => insertST direct cr con >> setBitST hasRBs cr
                          Nothing => do
                            subArms <- switchArmTargetsST env cr
                            forEachST (reverse subArms) (\sa => do _ <- pushSTVec workVec sa; pure ()))
                    pure True
              ordLen <- lenSTVec orderVec
              forDownST ordLen (\oi => do
                mCr <- readSTVec orderVec oi
                whenJustST mCr (\cr => do
                  hr <- testBitST hasRBs cr
                  unlessST hr $ do
                    subArms <- switchArmTargetsST env cr
                    anySub <- anyInBitSetST hasRBs subArms
                    whenST anySub (setBitST hasRBs cr)))
              anyRoot <- anyInBitSetST hasRBs rootArms
              whenST anyRoot $ do
                turnDropToResetST env dropNd
                let tokId = dropNd.nodeId
                clearSTVec workVec
                forEachST (reverse rootArms) (\cr => do _ <- pushSTVec workVec cr; pure ())
                whileFuelST (S env.rgnCount) $ do
                  mCr <- popSTVec workVec
                  case mCr of
                    Nothing => pure False
                    Just cr => do
                      mDir <- lookupST direct cr
                      case mDir of
                        Just con => rewriteConToReuseST env tokId con
                        Nothing => do
                          hr <- testBitST hasRBs cr
                          ifST hr
                            (do subArms <- switchArmTargetsST env cr
                                forEachST (reverse subArms) (\sa => do _ <- pushSTVec workVec sa; pure ()))
                            (do mCrn <- lookupST env.rgnTbl cr
                                whenJustST mCrn (\crn => do
                                  dropTok <- appendDropST env cr tokId DropMaybeToken
                                  insertST env.rgnTbl cr (insertBindings crn (dropTok :: crn.stmts))))
                      pure True)))))

runReusePairingOnEnvST : FnMutEnv s -> STTable s SumLayoutInfo -> List RegionId -> ST s ()
runReusePairingOnEnvST env sumTbl rgnIds = do
  forEachST rgnIds (pairSameRegionST env sumTbl)
  seenBs <- newSTBitSet env.rgnCap; hasRBs <- newSTBitSet env.rgnCap
  workVec <- newSTVec 16; orderVec <- newSTVec 16
  forEachST rgnIds (pairCrossRegionST env sumTbl seenBs hasRBs workVec orderVec)

materializeFnST : FnGraph -> STNatMap s Definition -> STTable s RegionNode -> STVec s UOpNode -> ST s FnGraph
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

-- 3. Dead-parameter stripping in Linear.ST

totalModuleParams : List FnGraph -> Nat
totalModuleParams [] = 0
totalModuleParams (fg :: rest) = length fg.params + totalModuleParams rest

filterByMask : List Bool -> List a -> List a
filterByMask [] _ = []
filterByMask _ [] = []
filterByMask (True :: ks) (x :: xs) = x :: filterByMask ks xs
filterByMask (False :: ks) (_ :: xs) = filterByMask ks xs

updateRegionInList : RegionNode -> List RegionNode -> List RegionNode
updateRegionInList rn [] = [rn]
updateRegionInList rn (x :: xs) = if x.rgnId == rn.rgnId then rn :: xs else x :: updateRegionInList rn xs

prepareCalls : Demands -> (DropOrder, UIRModule)
prepareCalls demands =
  let mod = demandProgram demands
      tenv = moduleTypeEnv mod
      drops = computeDropMap tenv
      order = dropOrder tenv drops mod
      -- A closure or memo can own a resource absent from its result type.
      hiddenDrop : FnGraph -> Bool
      hiddenDrop fg = any (\r => r.rgnId /= fg.root &&
                              any (hasEffectfulDropWithMap tenv drops . (.argTy)) r.args) fg.regions
      captured = case order of SilentDrops => False; ObservableDrops => any hiddenDrop mod.fns
  in (order, if isNil mod.fns || captured then mod
  else runST (\s => do
    fnsRef <- newSTRef {s} mod.fns
    whileFuelST (S (totalModuleParams mod.fns)) $ do
      curFns <- readSTRef fnsRef
      strippedRef <- newSTRef (the (StrMap (Nat, List Bool)) smEmpty)
      changedRef <- newSTRef False; outFns <- newSTVec (length curFns)
      -- Keep declared borrowing and uniqueness contracts intact at every call.
      forEachST curFns (\fg =>
        ifST (isNil fg.params || any (\pair => snd pair /= Owned) fg.params
              || not (canStripParams demands fg.fnName))
          (do _ <- pushSTVec outFns fg; pure ())
          (case lookupRegion fg.root fg.regions of
             Nothing => do _ <- pushSTVec outFns fg; pure ()
             Just root => do
                 let nCap = definitionCapacity fg
                 usedBs <- newSTBitSet nCap
                 forEachST fg.nodes (\nd => forEachST nd.src (setBitST usedBs))
                 kVec <- newSTVec (length root.args); allK <- newSTRef True
                 forEachST root.args (\a => do
                   used <- testBitST usedBs a.argId
                   let keep = used || hasEffectfulDropWithMap tenv drops a.argTy
                   unlessST keep (writeSTRef allK False)
                   _ <- pushSTVec kVec keep; pure ())
                 ak <- readSTRef allK
                 ifST ak (do _ <- pushSTVec outFns fg; pure ()) $ do
                   keep <- toListSTVec kVec
                   let stripped = { args $= filterByMask keep } root
                   let fg' = { regions := updateRegionInList stripped fg.regions } fg
                   _ <- pushSTVec outFns fg'
                   modifySTRef strippedRef (smInsert fg.fnName (length keep, keep))
                   writeSTRef changedRef True))
      ch <- readSTRef changedRef
      ifST (not ch) (pure False) $ do
        sm <- readSTRef strippedRef; fns1 <- toListSTVec outFns
        writeSTRef fnsRef (map (\fg => { nodes := map (stripNode sm) fg.nodes } fg) fns1)
        pure True
    fns' <- readSTRef fnsRef
    pure ({ fns := fns' } mod)))
  where
    stripNode : StrMap (Nat, List Bool) -> UOpNode -> UOpNode
    stripNode sm nd = case nd.instr of
      InstCall nm => strip nm
      InstTailCall nm => strip nm
      _ => nd
      where
        strip : String -> UOpNode
        strip nm = case smLookup nm sm of
          Just (kLen, keep) => if length nd.src == kLen then withNodeSrc (filterByMask keep nd.src) nd else nd
          Nothing => nd

public export
eliminateDeadParams : UIRModule -> UIRModule
eliminateDeadParams = snd . prepareCalls . observeCalls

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

-- A binding or function result has one slot regardless of the number
-- of predecessors. A dynamic constructor or successful reuse starts a
-- lifetime. An extracted field needs both a retired parent and the
-- field's own exclusive origin at each reachable construction site.
record Endpoint where
  constructor Site
  result, inputs : Nat
  internal : Bool

FieldKey : Type
FieldKey = (Nat,Nat,Nat)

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

-- Every overlapping pair has a group at its shorter path: one use
-- there is direct. Equal field paths use one projection or climb fails.
-- Disjoint children require the selected path's complete supply proof.
-- A reset also sees earlier descendants, never just later ones.
record Offers where
  constructor Group
  direct : List Nat
  directPath : Exposure
  beforeCut : List (Exposure,Nat)
  afterCut : List Nat
  cut : Maybe (Exposure,Nat)

addDirect : Nat -> Offers -> Offers
addDirect slot g = { direct $= (slot ::), directPath := Anywhere } g

data Retirement = ReturnedCell | ResetCell

record Supply (0 s : Type) where
  constructor Links
  upstream, downstream : STNatMap s (List Nat)
  lost : STNatMap s Obstacle
  promised, recycled, retains : STWorklist s VisitOnce
  loans : STBitSet s
  uses : STRef s (List (String,UOpId,Offers))
  selected : STNatMap s (List (Nat,List FieldKey))
  fields : STNatMap s (List (FieldKey,Nat))
  boundaries : STRef s (List (Nat,Nat))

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
  Nothing => if isNil (aliases n) then k else S k

-- Derive each boundary once from the final linked module. No scan of
-- another function is needed while building the local supply graph.
indexSlots : Demands -> (StrMap Endpoint, Nat)
indexSlots demands = foldl enter (smEmpty, 0) (demandProgram demands).fns
  where
    enter : (StrMap Endpoint, Nat) -> FnGraph -> (StrMap Endpoint, Nat)
    enter (names, next) f =
      let (args, end) = foldl (\(start, pos), r =>
              (if f.root == r.rgnId then pos else start, pos + length r.args))
              (S next, S next) f.regions
          limit = foldl extra end f.nodes
      in (smInsert f.fnName (Site next args (privateBoundary demands f.fnName)) names, limit)

-- A single activation assigns at most one successor to each switch.
-- Jumps into a join do not assign a switch. Two successive switches
-- on the same path can therefore never be mistaken for alternatives.
data Visits : Exposure -> (RegionId -> RegionId) -> Type where
  OpenPath : Visits Anywhere history
  Follow : (0 chose : history deciding = arm) -> Visits xs history ->
           Visits (Choice deciding arm xs) history

0 Separated : Exposure -> Exposure -> Type
Separated x y = {trace : RegionId -> RegionId} -> Visits x trace -> Visits y trace -> Void

0 sameArm : (a,b : Nat) -> (a == b) = True -> a = b
sameArm Z Z _ = Refl
sameArm (S a) (S b) p = cong S (sameArm a b p)
sameArm Z (S _) Refl impossible
sameArm (S _) Z Refl impossible

0 diverged : (a,b : Nat) -> (a /= b) = True -> p = q ->
             Separated (Choice p a xs) (Choice q b ys)
diverged a b different Refl (Follow left _) (Follow right _) =
  UOp.Switch.apart a b different (trans (sym left) right)

0 deeper : Separated x y -> Separated (Choice p a x) (Choice q b y)
deeper disjoint (Follow _ x) (Follow _ y) = disjoint x y

data Conflict : Exposure -> Exposure -> Type where
  Possible : Conflict x y
  Apart : (0 disjoint : Separated x y) -> Conflict x y

overlap : (x, y : Exposure) -> Conflict x y
overlap (Choice p a xs) (Choice q b ys) with (p == q) proof same
  _ | False = Possible
  _ | True with (a /= b) proof different
    _ | True = Apart (diverged a b different (sameArm p q same))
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

under : STNatMap s RegionNode -> List RegionNode -> RegionId -> RegionId -> ST s Exposure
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
                 (liftPath (sameArm p q sameSource) (sameArm a b same) right)
    _ | False = CoversBoth Anywhere (\_ => OpenPath) (\_ => OpenPath)
common _ _ = CoversBoth Anywhere (\_ => OpenPath) (\_ => OpenPath)

-- A second retirement can represent the same obligation only on
-- disjoint paths. A common prefix never loses an incoming visit.
recordReset : Maybe Exposure -> Nat -> Offers -> Offers
recordReset (Just path) k (Group d p b a Nothing) = Group d p b a (Just (path,k))
recordReset (Just path) k g@(Group d p b a (Just (prior,h))) =
  case overlap path prior of
    Possible => addDirect k g
    Apart _ => if k == h then Group d p b a (Just ((common path prior).broad,k))
                         else addDirect k g
recordReset Nothing k g = addDirect k g

-- If both operations can execute in a single activation, recording
-- another retirement always preserves it as a direct use.
0 repeated : (x,y : Exposure) -> (k,h : Nat) -> Visits x trace -> Visits y trace ->
             recordReset (Just x) k (Group d p b a (Just (y,h))) =
             Group (k :: d) Anywhere b a (Just (y,h))
repeated x y k h left right = rewrite coVisited x y left right in Refl

unionSite : Exposure -> Maybe Exposure -> Maybe Exposure
unionSite x Nothing = Just x
unionSite x (Just y) = Just (common x y).broad

-- Each retained projection has at most one DUP on a path. Only when
-- several appear do we need the index. A terminal cannot repeat, extend
-- any prior terminal, or be an ancestor of a prior terminal.
-- Each previously chosen arm indexes the next switch to compare.
-- Nothing at a visited arm means the copy occurs at that prefix.
Branches : Type
Branches = SortedMap (Maybe RegionId) (Maybe RegionId)

data Copies = One Exposure | Split Branches | Escaped

admit : Maybe RegionId -> Branches -> Exposure -> Maybe Branches
admit here table Anywhere = case Data.SortedMap.lookup here table of
  Just _ => Nothing
  Nothing => Just (Data.SortedMap.insert here Nothing table)
admit here table (Choice p r rest) = case Data.SortedMap.lookup here table of
  Just Nothing => Nothing
  Just (Just q) => if p == q then admit (Just r) table rest else Nothing
  Nothing => admit (Just r) (Data.SortedMap.insert here (Just p) table) rest

retainAt : Exposure -> Maybe Copies -> Maybe Copies
retainAt x Nothing = Just (One x)
retainAt x (Just (One first)) =
  Just (maybe Escaped Split (admit Nothing Data.SortedMap.empty first >>= (\t => admit Nothing t x)))
retainAt x (Just (Split table)) = Just (maybe Escaped Split (admit Nothing table x))
retainAt _ _ = Just Escaped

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
      _ | True = Earlier (embed (replace {p = \v => Elem v (a :: xs)} (sym (sameArm r a eq)) Here))
      _ | False = findOn xs (embed . There)

0 noSibling : (r : RegionId) -> (path : List RegionId) -> Not (Elem r path) ->
              history r path = Unavailable
noSibling r path absent with (history r path)
  _ | Earlier present = absurd (absent present)
  _ | Unavailable = Refl

indexSupply : StrMap Endpoint -> Supply s -> FnGraph -> ST s ()
indexSupply names links f = do
  Just fn <- pure (smLookup f.fnName names) | Nothing => pure ()
  let cap = definitionCapacity f
      height = regionCapacity f
  blocks <- fromListNatMap height (map (\r => (r.rgnId,r)) f.regions)
  returns <- computeFnRetRgnsST blocks f.regions height
  sites <- newSTNatMap height
  origin <- newSTNatMap {a = (RegionId,Nat)} cap
  nodes <- fromListNatMap cap (map (\n => (n.nodeId,n)) f.nodes)
  released <- newSTNatMap {a = ((RegionId,Nat),Retirement)} cap
  exposures <- newSTNatMap {a = Copies} cap
  nested <- newSTNatMap {a = Exposure} cap
  children <- newSTNatMap height
  histories <- newSTNatMap height
  paths <- newSTRef (the (SortedMap FieldKey (Maybe UOpId)) Data.SortedMap.empty)
  retained <- newSTNatMap {a = (RegionId,Nat)} cap
  offers <- newSTNatMap {a = Offers} cap
  copies <- newSTNatMap {a = Exposure} cap
  next <- newSTRef (S fn.result)
  let refuse : Nat -> UOpId -> Objection -> ST s ()
      refuse dst v why = insertNatMap links.lost dst (AtValue f.fnName v why)
      link : Nat -> Nat -> ST s ()
      link dst k = consNatMap links.upstream dst k >> consNatMap links.downstream k dst
      -- Escapes through fields follow every ancestor, even when the
      -- projection is ambiguous or does not own a credit of its own.
      ancestry : List UOpNode -> UOpId -> List (UOpId,UOpId,FieldKey) ->
                 ST s (List (UOpId,UOpId,FieldKey))
      ancestry [] _ acc = pure acc
      ancestry (_ :: rest) v acc = do
        Just candidate <- lookupNatMap nodes v | Nothing => pure acc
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
        forEachST edges $ \(p,_) => do
          retainedLoan p
          modifyNatMap nested p (unionSite site)
        retainedLoan u
        if isNil edges then modifyNatMap copies u (unionSite site)
           else modifyNatMap exposures u (if dup then retainAt site else const (Just Escaped))
      dominates : RegionId -> RegionId -> ST s Bool
      dominates a b = do
        path <- lookupNatMapOr histories b []
        pure $ case history a path of
          Earlier _ => True
          Unavailable => False
      before : (RegionId,Nat) -> (RegionId,Nat) -> ST s Bool
      before (a,i) (b,j) =
        ifST (a == b) (pure (i < j)) (dominates a b)
      -- Each independently retained prefix starts a new lifetime. Its
      -- old owner must be gone before the next copy or the final offer.
      detach : RegionId -> Maybe (RegionId,Nat) -> UOpId ->
               List (UOpId,UOpId,FieldKey) -> ST s Bool
      detach _ _ _ [] = pure True
      detach atUse after owner ((parent,v,(_,c,i)) :: rest) = do
        table <- readSTRef paths
        Just (Just _) <- pure (Data.SortedMap.lookup (parent,c,i) table) | _ => pure False
        Just seen <- lookupNatMap exposures v
          | Nothing => ifST (isNil rest) (pure False) (detach atUse after owner rest)
        Just copy <- lookupNatMap retained v | Nothing => pure False
        Just (retire,_) <- lookupNatMap released owner | Nothing => pure False
        let False = (case seen of Escaped => True; _ => False) | True => pure False
        True <- maybe (pure True) (\pos => before pos copy) after | False => pure False
        True <- before copy retire | False => pure False
        True <- dominates (fst retire) atUse | False => pure False
        detach atUse (Just retire) v rest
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
        Just ((from,_),reset) <- lookupNatMap released p | _ => pending r dst p g
        True <- dominates f.root from | False => pending r dst p g
        True <- dominates from r | False => pending r dst p g
        case reset of
          ResetCell => pure ({ afterCut $= (dst ::) } g)
          ReturnedCell => pending from dst p g
      offer : RegionId -> Nat -> UOpId -> ST s ()
      offer r dst u = do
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
          whenST !(testBitST links.loans src) (consNatMap links.upstream dst src)
        whenJustST !(lookupNatMap nested u) $ \threat => do
          use <- siteOf r root
          case overlap threat use of
            Apart _ => pure ()
            Possible => refuse dst u SharedChild
        Just (home, source) <- lookupNatMap origin root | Nothing => refuse dst root Unproven
        -- Require a distinct credit and retirement of every backing
        -- before accepting a projected field as a new exclusive source.
        True <- detach r Nothing root edges | False => refuse dst u Unproven
        case edges of
          [] => link dst source
          _ => consNatMap links.selected dst (source,map (snd . snd) edges)
        intact r dst root home
      actuals : RegionId -> Nat -> List UOpId -> ST s ()
      actuals _ _ [] = pure ()
      actuals r dst (u :: us) = offer r dst u >> actuals r (S dst) us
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
    let TSum _ = n.ty | _ => pure ()
    let add = \k => insertNatMap origin n.nodeId (n.home,k)
    case (n.instr,n.src) of
      (InstCall name, _) => whenJustST (smLookup name names) (add . (.result))
      (InstField t c i, [parent]) => do
        old <- readSTRef paths
        let key = (parent,c,i)
        let val = if isJust (Data.SortedMap.lookup key old) then Nothing else Just n.nodeId
        writeSTRef paths (Data.SortedMap.insert key val old)
      _ => do
        k <- readSTRef next
        let new = extra k n
        whenST (k /= new) $ do
          writeSTRef next new
          add k
          unlessST (isNil (aliases n)) (refuse k n.nodeId (Selection (aliases n)))
  -- Foreign borrowers and retaining writes can keep a copy.
  forEachST f.nodes $ \n => do
    let retained = if retainsInSlot n.instr then n.src else case n.instr of
          InstDup => n.src
          InstExtCall _ _ => n.src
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
      Just n <- lookupNatMap nodes id | Nothing => pure ()
      case (n.instr,n.src) of
        (InstDup,[u]) => insertNatMap retained u (r.rgnId,i)
        (InstDrop DropFull,[u]) => insertNatMap released u ((r.rgnId,i),ReturnedCell)
        (InstReset _,u :: _) => insertNatMap released u ((r.rgnId,i),ResetCell)
        _ => pure ()
      whenJustST (fieldsOf n) $ \(t,c,xs) => do
        Just (_,k) <- lookupNatMap origin id | Nothing => pure ()
        actuals r.rgnId (S k) xs
        forRangeST 0 (length xs) (\j => consNatMap links.fields k ((t,c,j),S k + j))

      case n.instr of
        InstReset _ => whenJustST (head' n.src) $ \u => do
          Just (home,k) <- lookupNatMap origin u | _ => pure ()
          _ <- pushWorklist links.recycled k
          g <- readUses u
          once <- dominates f.root n.home
          borrowed <- testBitST links.loans k
          -- Only disjoint retirements can share an obligation.
          cut <- ifST (once && not borrowed) (map Just (siteOf n.home u)) (pure Nothing)
          insertNatMap offers u (recordReset cut k g)
          intact n.home k u home
        InstJump r => do
          Just slot <- lookupNatMap sites r | Nothing => pure ()
          actuals n.home slot n.src
        InstCall name => whenJustST (smLookup name names) (\dst => actuals n.home dst.inputs n.src)
        InstTailCall name => whenJustST (smLookup name names) (\dst => do
          actuals n.home dst.inputs n.src
          exits <- testBitST returns n.home
          whenST exits (link fn.result dst.result))
        InstReturn => do
          exits <- testBitST returns n.home
          whenST exits (forEachST n.src (offer n.home fn.result))
        _ => unlessST (isNil (aliases n)) $ do
          Just (_,k) <- lookupNatMap origin n.nodeId | _ => pure ()
          forEachST (aliases n) (offer n.home k)

  groups <- readSTRef links.uses
  writeSTRef links.uses !(foldNatMap (\acc, v, g => case g of
      Group [] _ _ _ Nothing => acc
      Group [] _ [] _ _ => acc
      Group [_] _ [] [] Nothing => acc
      _ => (f.fnName,v,g) :: acc) groups offers)

-- Preserve the actual loan occurrence for the rejection diagnostic.
record Retainer (0 slots : List Nat) where
  constructor Retains
  slot : Nat
  0 evidence : Elem slot slots

-- A borrower may retain a reference inside a different result. Trace
-- that possibility through intervening forwarding loans. Count each
-- group of actual uses once, even with many loans of the same object.
closeLoans : Supply s -> ST s ()
closeLoans links = do
  drainVisitOnce links.retains $ \k => do
    sources <- lookupNatMapOr links.upstream k []
    forEachST sources $ \a => do
      True <- testBitST links.loans a | False => pure ()
      _ <- pushWorklist links.retains a
      pure ()
  groups <- readSTRef links.uses
  forEachST groups $ \(name,v,Group direct directPath priorUses later cut) => do
    -- Compare actual switch sites only after seeing every sibling.
    -- A projection before retirement may overlap a later reset.
    -- With no reset, a projection can only compete with a direct
    -- offer on a path that visits both. Ambiguity retains pressure.
    let classify : (List Nat,List Nat) -> (Exposure,Nat) -> (List Nat,List Nat)
        classify (xs,ys) (path,k) = case cut of
          Nothing => case overlap path directPath of
            Apart _ => (xs,ys)
            Possible => (xs,k :: ys)
          Just (whereCut,_) => case overlap path whereCut of
            Apart _ => (xs,k :: ys)
            Possible => (k :: xs,ys)
    let (early,late) = foldl classify ([],later) priorUses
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

spread : STWorklist s VisitOnce -> STNatMap s (List Nat) -> ST s ()
spread jobs edges = drainVisitOnce jobs (\u => lookupNatMapOr edges u [] >>= pushAllWorklist jobs)

-- Slots follow indexSlots. No node is kept alive by a diagnostic.
slotLabel : StrMap Endpoint -> List FnGraph -> Nat -> String
slotLabel names fs k = case foldl owner Nothing fs of
  Nothing => "slot " ++ show k
  Just (f,first) => f.fnName ++ " " ++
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

refusal : StrMap Endpoint -> List FnGraph -> Nat -> Obstacle -> UniquenessRefusal
refusal names fs k why =
  MkUniquenessRefusal ("cannot establish exclusive ownership for " ++ label k ++
    " from " ++ cause why) "transfer the sole owner without retaining aliases"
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
      in name ++ maybe "" (\r => " r" ++ show r) loc ++ " v" ++ show v ++ " (" ++ reason why ++ ")"

||| The count verifier proves the actual credit is live. Require also
||| that its provenance is exclusive and every route to a promised
||| reset preserves that exclusivity, independently of schedule order.
public export
checkUniquenessPromises : (m : UIRModule) ->
                          (0 linked : LinkedProof PhPostMemory imports m.sums m.fns) ->
                          Either UniquenessRefusal ()
checkUniquenessPromises m _ =
  if not (any (hasUniqueSumParam . (.params)) m.fns) then Right ()
  else let (names, size) = indexSlots (observeCalls m) in runST $ \s => do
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
    let links = Links up down lost starts ends retains loans uses selected fields outside
    forEachST m.fns (indexSupply names links)
    closeLoans links
    spread starts down
    spread ends up
    -- The intersection contains precisely the slots on a route from
    -- a promised input to a reset. Every supplier owes that same right.
    required <- newVisitWorklist size
    forEachBitST (visitedSet starts) $ \k => do
      True <- isVisited ends k | False => pure ()
      _ <- pushWorklist required k
      pure ()
    -- A constructed field must itself be exclusive if its enclosing
    -- object is required AND this field is extracted on a required route.
    -- Publish pending suppliers once, regardless of discovery order.
    table <- newSTRef (the (SortedMap FieldKey (Maybe (List Nat))) Data.SortedMap.empty)
    fault <- newSTRef Nothing
    drainVisitOnce required $ \k => do
      whenJustST !(lookupNatMap lost k) (\why => writeSTRef fault (Just (k,why)))
      lookupNatMapOr up k [] >>= pushAllWorklist required
      needs <- lookupNatMapOr selected k []
      forEachST needs $ \(root,ks) => do
        _ <- pushWorklist required root
        forEachST ks $ \key => do
          old <- readSTRef table
          let Just pending = fromMaybe (Just []) (Data.SortedMap.lookup key old) | Nothing => pure ()
          writeSTRef table (Data.SortedMap.insert key Nothing old)
          pushAllWorklist required pending
      stores <- lookupNatMapOr fields k []
      forEachST stores $ \(key,src) => do
        old <- readSTRef table
        case fromMaybe (Just []) (Data.SortedMap.lookup key old) of
          Just pending => writeSTRef table (Data.SortedMap.insert key (Just (src :: pending)) old)
          Nothing => do _ <- pushWorklist required src; pure ()
    keys <- readSTRef table
    roots <- readSTRef outside
    let active = mapMaybe (\(key,val) => if isNothing val then Just key else Nothing) (Data.SortedMap.toList keys)
    forEachST roots $ \(t,k) =>
      whenST (any (\(a,_,_) => a == t) active && !(isVisited required k))
        (writeSTRef fault (Just (k,AtBoundary)))
    case !(readSTRef fault) of
      Nothing => pure (Right ())
      Just (k,why) => pure (Left (refusal names m.fns k why))

-- 5. Top-level memory pass orchestration

runPerceusOnFnST : CallFacts -> STTable s SumLayoutInfo ->
                   MemCounters s -> FnGraph -> ST s FnGraph
runPerceusOnFnST calls sumTbl counters fg =
  ifST (isNil fg.nodes || isNil fg.regions) (pure fg) $ do
    idx <- buildFnIndexST sumTbl fg
    nxtRef <- newSTRef idx.nodeCap; newVec <- newSTVec 32
    let env = MkFnMutEnv fg.retTy idx.defs idx.rgnTbl nxtRef newVec idx.rgnCount idx.rgnCap counters
    let isoRoots = map (.rgnId) (filter (\rn => rn.rgnId /= fg.root && isIsolatedKind rn.kind) fg.regions)
    forEachST (fg.root :: isoRoots) (runPerceusForScopeST calls idx env)
    runReusePairingOnEnvST env sumTbl (map (.rgnId) fg.regions)
    materializeFnST fg idx.defs idx.rgnTbl newVec

-- Preparation reaches a separate fixed point on each module. A physical
-- body depends only on its exact prepared graph, the common layouts and
-- disposal order, and the modes of every direct call it makes. Eq ConstVal
-- compares represented words, so also check the original integer bits.
sameInputs : CallFacts -> CallFacts -> FnGraph -> FnGraph -> FnGraph -> Bool
sameInputs earlier current f g result = case (earlier.cleanup, current.cleanup) of
  (SilentDrops, SilentDrops) =>
    result.fnName == f.fnName && { nodes := [] } f == { nodes := [] } g && agree f.nodes g.nodes
  _ => False
  where
    same : UOpNode -> UOpNode -> Bool
    same x y = case directCallee x of
      Just name => case smLookup name earlier.modes of
        Just ps => smLookup name current.modes == Just ps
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
  facts : CallFacts
  rows : StrMap (FnGraph, FnGraph)

-- The sole reusable body is the result at this name in the selected run.
-- Only the proofs of lookup and input agreement erase.
data RowPlan : (0 source : Maybe CompletedRows) -> (0 calls : CallFacts) -> (0 f : FnGraph) -> Type where
  Fresh : RowPlan source calls f
  Shared : (0 g : FnGraph) -> (body : FnGraph) ->
           (0 found : smLookup f.fnName sel.rows = Just (g, body)) ->
           (0 exact : sameInputs calls sel.facts f g body = True) ->
           RowPlan (Just sel) calls f

chooseRow : (source : Maybe CompletedRows) -> (calls : CallFacts) -> (f : FnGraph) -> RowPlan source calls f
chooseRow Nothing _ _ = Fresh
chooseRow (Just sel) calls f with (smLookup f.fnName sel.rows) proof found
  _ | Nothing = Fresh
  _ | Just (g, body) with (sameInputs calls sel.facts f g body) proof same
    _ | False = Fresh
    _ | True = Shared g body found same

runMemoryModule : CallFacts -> UIRModule -> LayoutTable -> Nat -> Maybe CompletedRows ->
                  (UIRModule, MemoryStats)
runMemoryModule calls mod layouts borrowCnt reuse =
  if isNil mod.fns then (mod, { borrowParams := borrowCnt } zeroMemoryStats)
  else runST (\s => do
    (sumTbl, _) <- buildSumLayoutTblST {s} layouts
    counters <- newMemCounters zeroMemoryStats
    outFns <- newSTVec (length mod.fns)
    forEachST mod.fns (\fg => do
      fg' <- case chooseRow reuse calls fg of
        Shared _ done _ _ => pure done
        Fresh => runPerceusOnFnST calls sumTbl counters fg
      _ <- pushSTVec outFns fg'; pure ())
    fns' <- toListSTVec outFns; st <- readMemStats borrowCnt counters
    pure ({ fns := fns' } mod, st))

-- Borrowing a fresh value across a returned call would require a drop
-- on the way back. Expose tail transfers before choosing ownership.
preparedCalls : Demands -> LayoutTable -> (CallFacts, UIRModule, Nat)
preparedCalls demands layouts =
  let (order, stripped) = prepareCalls demands
      mod0 = exposeTailCalls order stripped
      (mod1, bCount) = runBorrowInference demands mod0 layouts
  in (Calls (buildFnParamsMap mod1) order, mod1, bCount)

-- Keep the input and its actual result together only while discharging
-- the original promise. Stats always come from the selected module.
export
data MemoryRun : (0 layouts : LayoutTable) -> Type where
  Rows : (calls : CallFacts) -> (source : UIRModule) -> (0 count : Nat) ->
         (result : (UIRModule, MemoryStats)) ->
         (0 produced : runMemoryModule calls source layouts count Nothing = result) ->
         MemoryRun layouts

export
allocateRows : Demands -> (layouts : LayoutTable) -> MemoryRun layouts
allocateRows demands layouts =
  let (calls, source, count) = preparedCalls demands layouts in
  Rows calls source count (runMemoryModule calls source layouts count Nothing) Refl

export
memoryOutput : MemoryRun layouts -> (UIRModule, MemoryStats)
memoryOutput (Rows _ _ _ result _) = result

export
originalMemory : Demands -> (layouts : LayoutTable) -> MemoryRun layouts -> UIRModule
originalMemory demands layouts (Rows current source _ (owned, _) _) =
  let (earlier, original, count) = preparedCalls demands layouts
      rows = foldl (\acc, (g, f) => smInsert g.fnName (g, f) acc) smEmpty (zip source.fns owned.fns)
  in fst (runMemoryModule earlier original layouts count (Just (Finished current rows)))

public export
runMemoryPassWithStats : Demands -> LayoutTable -> (UIRModule, MemoryStats)
runMemoryPassWithStats demands layouts = memoryOutput (allocateRows demands layouts)

public export
runMemoryPass : Demands -> LayoutTable -> UIRModule
runMemoryPass demands layouts = Builtin.fst (runMemoryPassWithStats demands layouts)
