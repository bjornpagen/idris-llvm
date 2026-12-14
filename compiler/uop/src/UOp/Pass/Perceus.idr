-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Exact Perceus DUP/DROP insertion, FBIP Reset+Reuse pairing (same-region and
||| cross-region switch-arm trees using target-exact 2-pass physical cell byte
||| sizes from `UOp.Pass.Layout`), dead-parameter stripping, uniqueness
||| promise verification, and top-level `runMemoryPass` orchestration on `Linear.ST`.
module UOp.Pass.Perceus

import Array.Core
import Data.Bits
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.String
import Data.SortedMap
import Data.SortedMap.Dependent as DM
import Decidable.Equality
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Types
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
checkReads : List UOpNode -> (source : UOpId -> Backing) ->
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
      [] => Left (ErrUseAfterConsume u)
      _ :: shorter => do
        ReadOK parents roots <- checkReads shorter source seen (v :: vs)
        ReadOK done rest <- checkReads path source (DM.insert u (Proven (Loan origin roots)) parents) us
        Right (ReadOK done (Loan origin roots :: rest))

||| Build one definition index per graph. The count checker supplies
||| current credits on each read, including unpacked slots and loads.
export
prepareReads : (Ty -> Bool) -> FnGraph -> ReadCheck
prepareReads managed fg =
  let definitions : DenseIndex Backing
      definitions = runST (\s => do
        slots <- newSTArray {s} (definitionCapacity fg) (the (Maybe Backing) Nothing)
        forEachST fg.nodes (\n => writeSTArrayNat slots n.nodeId (Just (stmt n)))
        forEachST fg.regions (\r => forEachST r.args (\a => writeSTArrayNat slots a.argId (Just (arg a))))
        pure (MkDenseIndex !(freezeSTArray slots)))
  in \credit, us => map (const ()) (checkReads fg.nodes (at definitions credit) DM.empty us)
  where
    arg : BlockArg -> Backing
    arg a = if a.argMode == Borrow || not (requiresCredit managed a.argTy) then Pinned else Spent

    stmt : UOpNode -> Backing
    stmt n = if isImmortalVal n || not (requiresCredit managed n.ty) then Pinned
             else case loanParents n of [] => Spent; v :: vs => Through v vs

    at : DenseIndex Backing -> (UOpId -> Bool) -> UOpId -> Backing
    at defs credit u = case denseLookup u defs of
      Nothing => Spent
      Just Pinned => Pinned
      Just support => if credit u then Pinned else support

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
      InstTailCall _ name => case Data.SortedMap.lookup name sigs of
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

appendNodeST : FnMutEnv s -> Bits16 -> Ty -> RegionId -> List UOpId -> Instruction -> ST s UOpId
appendNodeST env flags ty home srcs instr = do
  nid <- readSTRef env.nextIdRef; writeSTRef env.nextIdRef (S nid)
  let nd = MkUOpNode nid flags ty home srcs instr
  putResultST env nd; _ <- pushSTVec env.newNodesVec nd
  pure nid

emitDupST : FnMutEnv s -> RegionId -> UOpId -> STVec s UOpId -> ST s ()
emitDupST env home val outStmts = do
  ty <- map (map defTy) (lookupST env.defs val)
  whenJustST ty (\t => unlessST (isStrictlyLinearTy t) $ do
    nid <- appendNodeST env 0 TUnit home [val] InstDup
    modifySTRef env.counters.dupsRef S; _ <- pushSTVec outStmts nid; pure ())

emitDropST : FnMutEnv s -> RegionId -> UOpId -> STVec s UOpId -> ST s ()
emitDropST env home val outStmts = do
  ty <- map (map defTy) (lookupST env.defs val)
  whenJustST ty (\t => do
    nid <- appendNodeST env 0 TUnit home [val] (InstDrop (dropKindForTy t))
    modifySTRef env.counters.dropsRef S; _ <- pushSTVec outStmts nid; pure ())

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
              InstTailCall fn nm => do
                clearAllST borAtTail
                forEachST termRoles.borrowed (markLiveIntoST idx sc borAtTail markStk)
                demote <- intersectsST owned borAtTail
                consumeWithPred r termRoles owned (testBitST borAtTail)
                ifST demote
                  (do dropDeadKeepMask r owned (Just borAtTail)
                      putResultST env
                        ({ instr := InstCall fn nm, ty := env.retTy,
                           flags := termCopy.flags .&. complement nfMustTailBit } termCopy)
                      _ <- pushSTVec outStmts rn.term
                      retId <- appendNodeST env 0 TUnit r [rn.term] InstReturn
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

mutual
  realTySizeAlignST : STTable s SumLayoutInfo -> Ty -> ST s SizeAlign
  realTySizeAlignST sumTbl (TProd elems) = realProdSizeAlignST sumTbl elems 0 A1
  realTySizeAlignST sumTbl (TSum sid) = do
    mSi <- lookupST sumTbl sid
    pure $ case mSi of
      Just si => case si.repr of
        SLZeroWord     => MkSizeAlign 0 A1
        SLPureEnum cnt => if cnt <= 256 then MkSizeAlign 1 A1 else MkSizeAlign 2 A2
        _              => MkSizeAlign wordBytes A8
      Nothing => MkSizeAlign wordBytes A8
  realTySizeAlignST _ t = pure (scalarSizeAlign t)

  realProdSizeAlignST : STTable s SumLayoutInfo -> List Ty -> Nat -> Align -> ST s SizeAlign
  realProdSizeAlignST _ [] off maxAl = pure (MkSizeAlign (alignUp off maxAl) maxAl)
  realProdSizeAlignST sumTbl (t :: ts) off maxAl = do
    MkSizeAlign bsz al <- realTySizeAlignST sumTbl t
    realProdSizeAlignST sumTbl ts (alignUp off al + bsz) (maxAlign maxAl al)

realCtorTotalBytesST : STTable s SumLayoutInfo -> CtorLayout -> ST s Nat
realCtorTotalBytesST sumTbl cl =
  ifST (ctorIsAtom cl) (pure (ctorTotalBytes cl)) (map (\t => alignUp t A8) (go cellHeaderBytes (ctorFields cl)))
  where
    go : Nat -> List FieldSlot -> ST s Nat
    go acc [] = pure acc
    go acc (s :: ss) = do MkSizeAlign bsz _ <- realTySizeAlignST sumTbl s.ty; go (acc + bsz) ss

data UniformBytes = UBNone | UBOne Nat | UBMismatch

record SumReuseInfoST (0 s : Type) where
  constructor MkSumReuseInfoST
  layout              : SumLayoutInfo
  ctorSizes           : STTable s Nat
  uniformNonAtomBytes : Maybe Nat

buildReuseTableST : STTable s SumLayoutInfo -> Nat -> LayoutTable -> ST s (STTable s (SumReuseInfoST s))
buildReuseTableST sumTbl sumCap layouts = do
  tbl <- newSTTable sumCap
  forEachST layouts.sums (\si =>
    whenST (si.maxCellBytes > 0) $ do
      cm <- newSTTable (max 4 (length si.ctors)); ubRef <- newSTRef UBNone
      forEachST si.ctors (\cl =>
        unlessST (ctorIsAtom cl) $ do
          sz <- realCtorTotalBytesST sumTbl cl
          whenST (sz >= cellHeaderBytes) (insertST cm cl.ctorId sz)
          modifySTRef ubRef (\ub => case ub of
            UBNone => UBOne sz; UBOne s0 => if s0 == sz then UBOne s0 else UBMismatch; UBMismatch => UBMismatch))
      ub <- readSTRef ubRef
      let unif = case ub of UBOne sz => if sz >= cellHeaderBytes then Just sz else Nothing; _ => Nothing
      insertST tbl si.sumId (MkSumReuseInfoST si cm unif))
  pure tbl

reuseUnchangedMaskST : STNatMap s Definition -> UOpId -> UOpNode -> ST s Bits64
reuseUnchangedMaskST defs deadId conNd = case conNd.arg of ArgCon sid cid _ => go sid cid 0 conNd.src 0; _ => pure 0
  where
    go : Nat -> Nat -> Nat -> List UOpId -> Bits64 -> ST s Bits64
    go _ _ _ [] acc = pure acc
    go sid cid idx (fId :: rest) acc = ifST (idx >= 64) (pure acc) $ do
      mFnd <- resultAtST defs fId
      let bit : Bits64 = case mFnd of
            Just fnd => case (fnd.op, fnd.arg, fnd.src) of
              (OpField, ArgField fsid fcid fidx, [cell]) =>
                if cell == deadId && fsid == sid && fcid == cid && fidx == idx
                  then prim__shl_Bits64 1 (cast (cast {to = Integer} idx)) else 0
              _ => 0
            Nothing => 0
      go sid cid (S idx) rest (prim__or_Bits64 acc bit)

lookupDropSumInfoST : FnMutEnv s -> STTable s (SumReuseInfoST s) -> UOpId -> ST s (Maybe (SumReuseInfoST s))
lookupDropSumInfoST env reuseTbl deadId = do
  Just d <- lookupST env.defs deadId | Nothing => pure Nothing
  let TSum sid = defTy d | _ => pure Nothing
  case d of
    Result n => ifST (isImmortalVal n) (pure Nothing) (lookupST reuseTbl sid)
    Argument _ _ => lookupST reuseTbl sid

dropReuseBytesWithInfoST : FnMutEnv s -> UOpId -> SumReuseInfoST s -> RegionId -> ST s (Maybe Nat)
dropReuseBytesWithInfoST env xNd xInfo rgnId = do
  mCid <- findKnownCtorIdST xInfo.layout (resultAtST env.defs) (lookupST env.rgnTbl) (S env.rgnCount) rgnId xNd
  case mCid of Just knownCid => lookupST xInfo.ctorSizes knownCid; Nothing => pure xInfo.uniformNonAtomBytes

conReuseBytesST : STTable s (SumReuseInfoST s) -> UOpNode -> ST s (Maybe Nat)
conReuseBytesST reuseTbl conNd = case (conNd.op, conNd.arg) of
  (OpCon, ArgCon cSid cCid 0) =>
    ifST (isStaticCellFlag conNd.flags) (pure Nothing) $ do
      mInfo <- lookupST reuseTbl cSid
      case mInfo of Just cInfo => lookupST cInfo.ctorSizes cCid; Nothing => pure Nothing
  _ => pure Nothing

isFullDropNode : UOpNode -> Maybe UOpId
isFullDropNode nd = case (nd.op, nd.arg, nd.src) of (OpDrop, ArgDrop DropFull, [x]) => Just x; _ => Nothing

turnDropToResetST : FnMutEnv s -> UOpNode -> ST s ()
turnDropToResetST env dropNd = do
  putResultST env ({ instr := InstReset, ty := TReuseTok } dropNd)
  modifySTRef env.counters.dropsRef (\d => minus d 1); modifySTRef env.counters.resetsRef S

-- The chosen mask is also the rewrite's exact field certificate. It
-- stays with the constructor while the two regions are being paired.
record Candidate where
  constructor Reusable
  node : UOpNode
  mask : Bits64

consider : FnMutEnv s -> UOpId -> STRef s (List Candidate) -> UOpNode -> ST s ()
consider env dead choices n = do
  mask <- reuseUnchangedMaskST env.defs dead n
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
rewriteConToReuseST env tokId (Reusable conNd mask) = case conNd.arg of
  ArgCon sid cid _ => do
    putResultST env ({ instr := InstReuse sid cid mask, src := tokId :: conNd.src } conNd)
    modifySTRef env.counters.reusesRef S
  _ => pure ()

-- Same-region pairing using per-byte-size-class `STTable s (STVec s (Nat, UOpId))` pools
pairSameRegionST : FnMutEnv s -> STTable s (SumReuseInfoST s) -> RegionId -> ST s ()
pairSameRegionST env reuseTbl rgnId = do
  mRn <- lookupST env.rgnTbl rgnId
  whenJustST mRn (\rn => do
    consBySize <- newSTTable 64; hasDropRef <- newSTRef False; hasConRef <- newSTRef False; idxRef <- newSTRef (the Nat 0)
    forEachST rn.stmts (\s => do
      i <- readSTRef idxRef; writeSTRef idxRef (S i)
      mNd <- resultAtST env.defs s
      whenJustST mNd (\nd => do
        whenST (isJust (isFullDropNode nd)) (writeSTRef hasDropRef True)
        mSz <- conReuseBytesST reuseTbl nd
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
            mInfo <- lookupDropSumInfoST env reuseTbl xId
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
                      whenJustST mCNd (\cNd => whenST (cNd.op == OpCon) (consider env xId choices cNd))))
                  mBest <- map choose (readSTRef choices)
                  whenJustST mBest (\con => turnDropToResetST env dropNd >> rewriteConToReuseST env dropNd.nodeId con))))))))

switchArmTargetsST : FnMutEnv s -> RegionId -> ST s (List RegionId)
switchArmTargetsST env rgnId = do
  Just rn <- lookupST env.rgnTbl rgnId | Nothing => pure []
  Just (MkUOpNode _ _ _ _ _ (InstSwitch arms defR)) <- resultAtST env.defs rn.term | _ => pure []
  pure (map fst (switchEntries arms defR))

findBestConInArmST : FnMutEnv s -> STTable s (SumReuseInfoST s) -> Nat -> UOpId -> List UOpId -> ST s (Maybe Candidate)
findBestConInArmST env reuseTbl targetBytes deadId stmts = do
  choices <- newSTRef []
  forEachST stmts (\s => do
    mCNd <- resultAtST env.defs s
    whenJustST mCNd (\cNd => do
      mSz <- conReuseBytesST reuseTbl cNd
      whenST (mSz == Just targetBytes) (consider env deadId choices cNd)))
  map choose (readSTRef choices)

-- Cross-region switch-arm Drop(Full, x) -> Reset(x) + arm Reuse + sibling Drop(MaybeToken).
-- Resolve each arm separately because constructors of a sum can differ in size.
pairCrossRegionST : FnMutEnv s -> STTable s (SumReuseInfoST s) ->
                    STBitSet s -> STBitSet s ->
                    STVec s RegionId -> STVec s RegionId -> RegionId -> ST s ()
pairCrossRegionST env reuseTbl seenBs hasRBs workVec orderVec rgnId = do
  rootArms <- switchArmTargetsST env rgnId
  unlessST (isNil rootArms) $ do
    mRn <- lookupST env.rgnTbl rgnId
    whenJustST mRn (\rn =>
      forEachST rn.stmts (\s => do
        mNd <- resultAtST env.defs s
        whenJustST mNd (\dropNd =>
          whenJustST (isFullDropNode dropNd) (\xId => do
            mInfo <- lookupDropSumInfoST env reuseTbl xId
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
                                  Just tb => findBestConInArmST env reuseTbl tb xId crn.stmts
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
                                  dropTok <- appendNodeST env 0 TUnit cr [tokId] (InstDrop DropMaybeToken)
                                  modifySTRef env.counters.dropsRef S
                                  insertST env.rgnTbl cr (insertBindings crn (dropTok :: crn.stmts))))
                      pure True)))))

runReusePairingOnEnvST : FnMutEnv s -> STTable s (SumReuseInfoST s) -> List RegionId -> ST s ()
runReusePairingOnEnvST env reuseTbl rgnIds = do
  forEachST rgnIds (pairSameRegionST env reuseTbl)
  seenBs <- newSTBitSet env.rgnCap; hasRBs <- newSTBitSet env.rgnCap
  workVec <- newSTVec 16; orderVec <- newSTVec 16
  forEachST rgnIds (pairCrossRegionST env reuseTbl seenBs hasRBs workVec orderVec)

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
    stripNode sm nd = case nd.arg of
      ArgCall _ nm => case smLookup nm sm of
        Just (kLen, keep) => if length nd.src == kLen then { src := filterByMask keep nd.src } nd else nd
        Nothing => nd
      _ => nd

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

demangleIdrisFn : String -> String
demangleIdrisFn raw = pack (map (\c => if c == '_' then '.' else c) (stripLastFnSuffix (stripIdrPrefix (unpack raw))))
  where
    stripIdrPrefix : List Char -> List Char
    stripIdrPrefix ('i' :: 'd' :: 'r' :: '_' :: rest) = rest
    stripIdrPrefix cs = cs

    stripLastFnSuffix : List Char -> List Char
    stripLastFnSuffix cs = maybe cs reverse (findLastCut [] Nothing cs)
      where
        findLastCut : List Char -> Maybe (List Char) -> List Char -> Maybe (List Char)
        findLastCut _ lastHit [] = lastHit
        findLastCut accRev _ ('_' :: '_' :: 'f' :: rest) = findLastCut ('_' :: accRev) (Just accRev) ('_' :: 'f' :: rest)
        findLastCut accRev lastHit (c :: rest) = findLastCut (c :: accRev) lastHit rest

record UniqFnIdxST (0 s : Type) where
  constructor MkUniqFnIdxST
  fg        : FnGraph
  pOff, pLen, rgnCount : Nat
  nodeTbl   : STTable s UOpNode
  rgnTbl    : STTable s RegionNode
  mRoot     : Maybe RegionNode
  paramSlot : STTable s Nat
  dupVals   : STBitSet s

hasPrecedingDupRevST : STTable s UOpNode -> List UOpId -> UOpId -> ST s Bool
hasPrecedingDupRevST _ [] _ = pure False
hasPrecedingDupRevST nodeTbl (sid :: rest) val = do
  mNd <- lookupST nodeTbl sid
  case mNd of
    Nothing => pure False
    Just nd => ifST (nd.op /= OpDup) (pure False) $ case nd.src of
      (s :: _) => ifST (s == val) (pure True) (hasPrecedingDupRevST nodeTbl rest val)
      []       => hasPrecedingDupRevST nodeTbl rest val

-- A field chain visits a strict ancestor of the current definition at
-- each step. Its length is bounded by the definitions of this graph.
peelFieldsST : List UOpNode -> STTable s UOpNode -> UOpId -> ST s UOpId
peelFieldsST [] _ u = pure u
peelFieldsST (_ :: k) nodeTbl u = do
  mNd <- lookupST nodeTbl u
  case mNd of Just nd => (case (nd.op, nd.src) of (OpField, s :: _) => peelFieldsST k nodeTbl s; _ => pure u); Nothing => pure u

listAtU : Nat -> List a -> Maybe a
listAtU _ [] = Nothing
listAtU Z (x :: _) = Just x
listAtU (S k) (_ :: xs) = listAtU k xs

||| Total interprocedural uniqueness-promise verifier. Refuses any call or
||| suspension capture that passes a shared value to an in-place rebuilding parameter.
public export
checkUniquenessPromises : UIRModule -> Either UniquenessRefusal ()
checkUniquenessPromises mod =
  if isNil mod.fns then Right ()
  else runST (\s => do
    let (fnMap, totP) = indexFnSlots mod.fns 0 smEmpty 0
    reqUniq <- newSTBitSet {s} totP; offRef <- newSTRef (the Nat 0)
    forEachST mod.fns (\fg => do
      pOff <- readSTRef offRef; writeSTRef offRef (pOff + length fg.params)
      whenST (hasUniqueSumParam fg.params) $
        whenJustST (lookupRegion fg.root fg.regions) (\root => do
          resets <- newSTBitSet (definitionCapacity fg)
          forEachST fg.nodes (\nd => case (nd.op, nd.src) of (OpReset, x :: _) => setBitST resets x; _ => pure ())
          seedParams reqUniq resets pOff fg.params root.params))
    empty0 <- isEmptyST reqUniq
    ifST empty0 (pure (Right ())) $ do
      ufns <- newSTVec (length mod.fns); writeSTRef offRef 0
      forEachST mod.fns (\fg => do
        pOff <- readSTRef offRef
        let pLen = length fg.params
        writeSTRef offRef (pOff + pLen)
        let nCap = definitionCapacity fg
        nTbl <- newSTTable nCap; rTbl <- newSTTable (regionCapacity fg)
        dups <- newSTBitSet nCap; pSlot <- newSTTable nCap
        forEachST fg.nodes (\nd => do
          insertST nTbl nd.nodeId nd
          case (nd.op, nd.src) of (OpDup, x :: _) => setBitST dups x; _ => pure ())
        forEachST fg.regions (\rn => insertST rTbl rn.rgnId rn)
        mRoot <- lookupST rTbl fg.root
        whenJustST mRoot (\rt => do
          iRef <- newSTRef (the Nat 0)
          forEachST rt.params (\p => do i <- readSTRef iRef; writeSTRef iRef (S i); insertST pSlot p i))
        _ <- pushSTVec ufns (MkUniqFnIdxST fg pOff pLen (length fg.regions) nTbl rTbl mRoot pSlot dups); pure ())
      nFns <- lenSTVec ufns
      let reqArgsOf : UOpNode -> ST s (List UOpId)
          reqArgsOf cnd = case cnd.arg of
            ArgCall _ nm => case smLookup nm fnMap of Just (cOff, cLen) => collectReqArgs reqUniq cOff cLen 0 cnd.src; Nothing => pure []
            _ => pure []
      chRef <- newSTRef False
      whileFuelST (S totP) $ do
        writeSTRef chRef False
        forRangeST 0 nFns (\fi => do
          mU <- readSTVec ufns fi
          whenJustST mU (\ufn => whenJustST ufn.mRoot (\_ =>
            forEachST ufn.fg.regions (\rn => do
              let propArg : List UOpId -> UOpId -> ST s ()
                  propArg revPrev arg = do
                    rootSrc <- peelFieldsST ufn.fg.nodes ufn.nodeTbl arg
                    hasD <- hasPrecedingDupRevST ufn.nodeTbl revPrev rootSrc
                    unlessST hasD $ do
                      mPi <- lookupST ufn.paramSlot rootSrc
                      whenJustST mPi (\pi => whenST (pi < ufn.pLen) $ do
                        let gs = ufn.pOff + pi
                        already <- testBitST reqUniq gs
                        unlessST already (setBitST reqUniq gs >> writeSTRef chRef True))
              revRef <- newSTRef (the (List UOpId) [])
              forEachST rn.stmts (\sid => do
                revPrev <- readSTRef revRef; mNd <- lookupST ufn.nodeTbl sid
                whenJustST mNd (\nd => whenST (nd.op == OpCall) (do args <- reqArgsOf nd; forEachST args (propArg revPrev)))
                writeSTRef revRef (sid :: revPrev))
              mTn <- lookupST ufn.nodeTbl rn.term
              whenJustST mTn (\tn => whenST (tn.op == OpTailCall) $ do
                revAll <- readSTRef revRef; args <- reqArgsOf tn; forEachST args (propArg revAll))))))
        readSTRef chRef
      errRef <- newSTRef (the (Maybe UniquenessRefusal) Nothing)
      let failIfNone : UniquenessRefusal -> ST s ()
          failIfNone ref = do e <- readSTRef errRef; whenST (isNothing e) (writeSTRef errRef (Just ref))
      let isExclUnpacked : UniqFnIdxST s -> RegionId -> UOpId -> ST s Bool
          isExclUnpacked ufn rgnId startCur = go ufn.fg.nodes startCur
            where
              go : List UOpNode -> UOpId -> ST s Bool
              go [] _ = pure False
              go (_ :: step) cur = do
                mNd <- lookupST ufn.nodeTbl cur
                case mNd of
                  Nothing => pure False
                  Just nd => case (nd.op, nd.arg, nd.src) of
                    (OpField, ArgField _ cid fidx, parent :: _) =>
                      let reads = length (filter (\u => case (u.op, u.arg, u.src) of
                                    (OpField, ArgField _ ucid ufidx, up :: _) => up == parent && ucid == cid && ufidx == fidx
                                    _ => False) ufn.fg.nodes)
                      in ifST (reads > 1) (pure False) $ do
                           mPnd <- lookupST ufn.nodeTbl parent; mPi <- lookupST ufn.paramSlot parent
                           uniqP <- case mPi of
                             Nothing => pure False
                             Just sl => case listAtU sl ufn.fg.params of
                               Just (_, Unique) => pure True
                               _ => ifST (sl < ufn.pLen) (testBitST reqUniq (ufn.pOff + sl)) (pure False)
                           anyDup <- testBitST ufn.dupVals parent
                           ifST ((uniqP || maybe False (\p => p.op == OpCall || p.op == OpCon) mPnd) && not anyDup) (pure True) $ do
                             exclByReset <- case mPi of
                               Nothing => pure False
                               Just sl => do
                                 rq <- ifST (sl < ufn.pLen) (testBitST reqUniq (ufn.pOff + sl)) (pure False)
                                 ifST (not rq) (pure False) $
                                   anyScopeAncestorST ufn.rgnCount ufn.rgnTbl rgnId True (\a => anyResetOf ufn.nodeTbl parent a.stmts)
                             ifST exclByReset (pure True) (go step parent)
                    _ => pure False
      let memoCapReqUniq : UniqFnIdxST s -> RegionId -> UOpId -> ST s Bool
          memoCapReqUniq ufn memoR capParam = do
            hitRef <- newSTRef False
            forEachST ufn.fg.regions (\rn => do
              h <- readSTRef hitRef
              unlessST h $ do
                inMemo <- anyScopeAncestorST ufn.rgnCount ufn.rgnTbl rn.rgnId True (\a => pure (a.rgnId == memoR))
                whenST inMemo $ do
                  revRef <- newSTRef (the (List UOpId) [])
                  forEachST rn.stmts (\sid => do
                    h2 <- readSTRef hitRef
                    unlessST h2 $ do
                      revPrev <- readSTRef revRef; mNd <- lookupST ufn.nodeTbl sid
                      whenJustST mNd (\nd => whenST (nd.op == OpCall) $ do
                        args <- reqArgsOf nd
                        forEachST args (\arg => whenST (arg == capParam) $ do
                          hd <- hasPrecedingDupRevST ufn.nodeTbl revPrev capParam; unlessST hd (writeSTRef hitRef True)))
                      writeSTRef revRef (sid :: revPrev))
                  h3 <- readSTRef hitRef
                  unlessST h3 $ do
                    mTn <- lookupST ufn.nodeTbl rn.term
                    whenJustST mTn (\tn => whenST (tn.op == OpTailCall) $ do
                      revAll <- readSTRef revRef; args <- reqArgsOf tn
                      forEachST args (\arg => whenST (arg == capParam) $ do
                        hd <- hasPrecedingDupRevST ufn.nodeTbl revAll capParam; unlessST hd (writeSTRef hitRef True))))
            readSTRef hitRef
      let checkCallNode : UniqFnIdxST s -> RegionNode -> List UOpId -> UOpNode -> ST s ()
          checkCallNode ufn rn revPrev cnd = case cnd.arg of
            ArgCall _ rawCallee => do
              args <- reqArgsOf cnd
              forEachST args (\arg => do
                e <- readSTRef errRef
                whenST (isNothing e) $ do
                  hd <- hasPrecedingDupRevST ufn.nodeTbl revPrev arg
                  whenST hd $ do
                    ex <- isExclUnpacked ufn rn.rgnId arg
                    unlessST ex $ do
                      let callee = demangleIdrisFn rawCallee
                      failIfNone (MkUniquenessRefusal
                        ("shared argument passed to in-place parameter of " ++ callee)
                        ("pass an unshared linear value to " ++ callee)))
            _ => pure ()
      forRangeST 0 nFns (\fi => do
        e0 <- readSTRef errRef
        whenST (isNothing e0) $ do
          mU <- readSTVec ufns fi
          whenJustST mU (\ufn =>
            forEachST ufn.fg.regions (\rn => do
              e1 <- readSTRef errRef
              whenST (isNothing e1) $ do
                revRef <- newSTRef (the (List UOpId) [])
                forEachST rn.stmts (\sid => do
                  e2 <- readSTRef errRef
                  whenST (isNothing e2) $ do
                    revPrev <- readSTRef revRef; mNd <- lookupST ufn.nodeTbl sid
                    whenJustST mNd (\nd => case nd.op of
                      OpCall => checkCallNode ufn rn revPrev nd
                      OpMemoDelay => case nd.arg of
                        ArgMemoDelay _ memoR => do
                          mMr <- lookupST ufn.rgnTbl memoR
                          whenJustST mMr (\mr =>
                            forEachST (zip nd.src mr.params) (\(arg, capParam) => do
                              e3 <- readSTRef errRef
                              whenST (isNothing e3) $ do
                                hd <- hasPrecedingDupRevST ufn.nodeTbl revPrev arg
                                whenST hd $ do
                                  rq <- memoCapReqUniq ufn mr.rgnId capParam
                                  whenST rq $ failIfNone (MkUniquenessRefusal
                                    "shared value captured into a suspension that rebuilds it in place"
                                    "finish reading the value before capturing it into a suspension")))
                        _ => pure ()
                      _ => pure ())
                    writeSTRef revRef (sid :: revPrev))
                e4 <- readSTRef errRef
                whenST (isNothing e4) $ do
                  mTn <- lookupST ufn.nodeTbl rn.term
                  whenJustST mTn (\tn => whenST (tn.op == OpTailCall) $ do
                    revAll <- readSTRef revRef; checkCallNode ufn rn revAll tn))))
      map (maybe (Right ()) Left) (readSTRef errRef))
  where
    indexFnSlots : List FnGraph -> Nat -> StrMap (Nat, Nat) -> Nat -> (StrMap (Nat, Nat), Nat)
    indexFnSlots [] _ m tot = (m, tot)
    indexFnSlots (fg :: rest) off m tot =
      let pLen = length fg.params
      in indexFnSlots rest (off + pLen) (maybe (smInsert fg.fnName (off, pLen) m) (const m) (smLookup fg.fnName m)) (tot + pLen)

    seedParams : STBitSet s -> STBitSet s -> Nat -> List (Ty, OwnershipMode) -> List UOpId -> ST s ()
    seedParams _ _ _ [] _ = pure ()
    seedParams _ _ _ _ [] = pure ()
    seedParams reqUniq resets gs ((ty, mode) :: ps) (pId :: pids) = do
      case (mode, ty) of
        (Unique, TSum _) => do r <- testBitST resets pId; whenST r (setBitST reqUniq gs)
        _                => pure ()
      seedParams reqUniq resets (S gs) ps pids

    collectReqArgs : STBitSet s -> Nat -> Nat -> Nat -> List UOpId -> ST s (List UOpId)
    collectReqArgs _ _ _ _ [] = pure []
    collectReqArgs reqUniq cOff cLen idx (a :: as) =
      ifST (idx >= cLen) (pure []) $ do
        r <- testBitST reqUniq (cOff + idx); rest <- collectReqArgs reqUniq cOff cLen (S idx) as
        pure (if r then a :: rest else rest)

    anyResetOf : STTable s UOpNode -> UOpId -> List UOpId -> ST s Bool
    anyResetOf _ _ [] = pure False
    anyResetOf nodeTbl target (sid :: rest) = do
      mS <- lookupST nodeTbl sid
      let hit = case mS of Just nd => (case (nd.op, nd.src) of (OpReset, x :: _) => x == target; _ => False); Nothing => False
      ifST hit (pure True) (anyResetOf nodeTbl target rest)

-- 5. Top-level memory pass orchestration

runPerceusOnFnST : CallFacts -> STTable s SumLayoutInfo -> Nat ->
                   STTable s (SumReuseInfoST s) -> MemCounters s -> FnGraph -> ST s FnGraph
runPerceusOnFnST calls sumTbl sumCap reuseTbl counters fg =
  ifST (isNil fg.nodes || isNil fg.regions) (pure fg) $ do
    idx <- buildFnIndexST sumTbl sumCap fg
    nxtRef <- newSTRef idx.nodeCap; newVec <- newSTVec 32
    let env = MkFnMutEnv fg.retTy idx.defs idx.rgnTbl nxtRef newVec idx.rgnCount idx.rgnCap counters
    let isoRoots = map (.rgnId) (filter (\rn => rn.rgnId /= fg.root && isIsolatedKind rn.kind) fg.regions)
    forEachST (fg.root :: isoRoots) (runPerceusForScopeST calls idx env)
    runReusePairingOnEnvST env reuseTbl (map (.rgnId) fg.regions)
    materializeFnST fg idx.defs idx.rgnTbl newVec

runMemoryModule : DropOrder -> UIRModule -> LayoutTable -> Nat -> (UIRModule, MemoryStats)
runMemoryModule order mod layouts borrowCnt =
  if isNil mod.fns then (mod, { borrowParams := borrowCnt } zeroMemoryStats)
  else runST (\s => do
    (sumTbl, sumCap) <- buildSumLayoutTblST {s} layouts
    reuseTbl <- buildReuseTableST sumTbl sumCap layouts
    counters <- newMemCounters zeroMemoryStats
    let calls = Calls (buildFnParamsMap mod) order
    outFns <- newSTVec (length mod.fns)
    forEachST mod.fns (\fg => do
      fg' <- runPerceusOnFnST calls sumTbl sumCap reuseTbl counters fg
      _ <- pushSTVec outFns fg'; pure ())
    fns' <- toListSTVec outFns; st <- readMemStats borrowCnt counters
    pure ({ fns := fns' } mod, st))

||| Expose tail transfers before choosing ownership. Borrowing a fresh value
||| across a returned call would require a drop on the way back, turning a
||| constant-space recursion into a chain of live owners and frames.
public export
runMemoryPassWithStats : UIRModule -> LayoutTable -> (UIRModule, MemoryStats)
runMemoryPassWithStats mod layouts =
  -- Removing private slots and forwarding returns preserves the fixed
  -- boundaries. Borrow inference must respect the same external callers.
  let demands = observeCalls mod
      (order, stripped) = prepareCalls demands
      mod0 = exposeTailCalls order stripped
      (mod1, bCount) = runBorrowInference demands mod0 layouts
  in runMemoryModule order mod1 layouts bCount

public export
runMemoryPass : UIRModule -> LayoutTable -> UIRModule
runMemoryPass mod layouts = Builtin.fst (runMemoryPassWithStats mod layouts)

||| A representation change may remove a reset. Check the original calling
||| convention first, but only construct its ownership graph if it can
||| possibly have a promise. Borrow inference cannot introduce Unique.
export
checkOriginalPromises : UIRModule -> LayoutTable -> Either UniquenessRefusal ()
checkOriginalPromises m layouts =
  if any (hasUniqueSumParam . (.params)) m.fns
     then checkUniquenessPromises (runMemoryPass m layouts)
     else Right ()
