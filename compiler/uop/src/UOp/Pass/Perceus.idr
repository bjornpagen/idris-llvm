-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Exact Perceus DUP/DROP insertion, FBIP Reset+Reuse pairing (same-region and
||| cross-region switch-arm trees using target-exact 2-pass physical cell byte
||| sizes matching `core/Mem/Layout.cpp`), dead-parameter stripping, uniqueness
||| promise verification, and top-level `runMemoryPass` orchestration on `Linear.ST`.
module UOp.Pass.Perceus

import Data.Bits
import Data.List
import Data.Maybe
import Data.String
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Types
import UOp.Wire
import UOp.Pass.Layout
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

countMultiplicities : List UOpId -> List (UOpId, Nat)
countMultiplicities [] = []
countMultiplicities (u :: us) = inc u (countMultiplicities us)
  where
    inc : UOpId -> List (UOpId, Nat) -> List (UOpId, Nat)
    inc k [] = [(k, 1)]
    inc k ((k', n) :: rest) = if k == k' then (k', S n) :: rest else (k', n) :: inc k rest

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
  nodeTbl           : STTable s UOpNode
  rgnTbl            : STTable s RegionNode
  nextIdRef         : STRef s Nat
  newNodesVec       : STVec s UOpNode
  rgnCount, rgnCap  : Nat
  counters          : MemCounters s

appendNodeST : FnMutEnv s -> Op -> Bits16 -> Ty -> RegionId -> List UOpId -> ArgPayload -> ST s UOpId
appendNodeST env op flags ty home srcs arg = do
  nid <- readSTRef env.nextIdRef; writeSTRef env.nextIdRef (S nid)
  let nd = MkUOpNode nid op flags ty home srcs arg
  insertST env.nodeTbl nid nd; _ <- pushSTVec env.newNodesVec nd
  pure nid

emitDupST : FnMutEnv s -> RegionId -> UOpId -> STVec s UOpId -> ST s ()
emitDupST env home val outStmts = do
  mVn <- lookupST env.nodeTbl val
  whenJustST mVn (\vn => unlessST (isStrictlyLinearTy vn.ty) $ do
    nid <- appendNodeST env OpDup 0 TUnit home [val] ArgNone
    modifySTRef env.counters.dupsRef S; _ <- pushSTVec outStmts nid; pure ())

emitDropST : FnMutEnv s -> RegionId -> UOpId -> STVec s UOpId -> ST s ()
emitDropST env home val outStmts = do
  mVn <- lookupST env.nodeTbl val
  whenJustST mVn (\vn => do
    nid <- appendNodeST env OpDrop 0 TUnit home [val] (ArgDrop (dropKindForTy vn.ty))
    modifySTRef env.counters.dropsRef S; _ <- pushSTVec outStmts nid; pure ())

runPerceusForScopeST : StrMap (List (Ty, OwnershipMode)) -> FnIndexST s -> FnMutEnv s -> RegionId -> ST s ()
runPerceusForScopeST fnParamsMap idx env scopeRoot = do
  sc <- analyzePerceusScopeST fnParamsMap idx scopeRoot
  let nCap = idx.nodeCap
  ownedAtEntry <- newSTTable idx.rgnCap; hasEntry <- newSTBitSet idx.rgnCap; queued <- newSTBitSet idx.rgnCap
  qVec <- newSTVec (max 4 (length sc.scopeRgns)); qHead <- newSTRef (the Nat 0)
  rootOwn <- newSTBitSet nCap
  insertST ownedAtEntry scopeRoot rootOwn; setBitST hasEntry scopeRoot; setBitST queued scopeRoot
  _ <- pushSTVec qVec scopeRoot
  lastNeed <- newSTArray nCap (the Nat 0); lnDirty <- newSTVec 32; termLive <- newSTBitSet nCap
  markStk <- newSTVec 32; stmtNeed <- newSTBitSet nCap; needDirty <- newSTVec 16
  outStmts <- newSTVec 32; borAtTail <- newSTBitSet nCap; liveAny <- newSTBitSet nCap; keepAcross <- newSTBitSet nCap
  let enqueueChild : RegionId -> Maybe (STBitSet s) -> Bool -> ST s ()
      enqueueChild childR mOwnedOut maskLive = do
        inSc <- testBitST sc.scopeSet childR
        whenST inSc $ do
          hasE <- testBitST hasEntry childR
          unlessST hasE $ do
            entry <- newSTBitSet nCap
            whenJustST mOwnedOut (unionInPlaceST entry)
            whenST maskLive $ do
              mCl <- scopeLiveInST sc childR
              case mCl of Just cl => intersectInPlaceST entry cl; Nothing => clearAllST entry
            insertST ownedAtEntry childR entry; setBitST hasEntry childR
          isQ <- testBitST queued childR
          unlessST isQ (setBitST queued childR >> (do _ <- pushSTVec qVec childR; pure ()))
  let setLastNeed : UOpId -> Nat -> ST s ()
      setLastNeed u tag = do
        prev <- map (fromMaybe 0) (readSTArrayNat lastNeed u)
        whenST (tag > prev) $ do
          whenST (prev == 0) (do _ <- pushSTVec lnDirty u; pure ())
          writeSTArrayNat lastNeed u tag
  let markLastNeed : Nat -> UOpId -> ST s ()
      markLastNeed tag rootVal = do
        clearSTVec markStk; _ <- pushSTVec markStk rootVal
        whileFuelST (S idx.nodeCount) $ do
          mCur <- popSTVec markStk
          case mCur of
            Nothing => pure False
            Just cur => do
              prev <- map (fromMaybe 0) (readSTArrayNat lastNeed cur)
              unlessST (prev >= tag) $ do
                k <- scopeOwnKindST idx sc cur
                unlessST (k == VOUnmanaged) $ do
                  whenST (prev == 0) (do _ <- pushSTVec lnDirty cur; pure ())
                  writeSTArrayNat lastNeed cur tag
                  vcs <- scopeViewContainersST idx sc cur
                  forEachST vcs (\vc => do _ <- pushSTVec markStk vc; pure ())
              pure True
  let dropDeadKeepMask : RegionId -> STBitSet s -> Maybe (STBitSet s) -> ST s ()
      dropDeadKeepMask r owned mKeep =
        forEachBitST owned (\v => do
          k <- case mKeep of Just km => testBitST km v; Nothing => pure False
          unlessST k (clearBitST owned v >> emitDropST env r v outStmts))
  let consumeWithPred : RegionId -> OperandRoles -> STBitSet s -> (UOpId -> ST s Bool) -> ST s ()
      consumeWithPred r roles owned keepPred =
        forEachST (countMultiplicities roles.consumed) (\(u, cnt) => do
          k <- scopeOwnKindST idx sc u
          case k of
            VOOwned => do
              isOwn <- testBitST owned u
              whenST isOwn $ do
                kp <- keepPred u
                let keep = kp || elem u roles.borrowed
                forRangeST 0 (if keep then cnt else minus cnt 1) (\_ => emitDupST env r u outStmts)
                unlessST keep (clearBitST owned u)
            VOBorrowed     => forRangeST 0 cnt (\_ => emitDupST env r u outStmts)
            VOBorrowedView => forRangeST 0 cnt (\_ => emitDupST env r u outStmts)
            VOUnmanaged    => pure ())
  let markNeedDirty : UOpId -> ST s ()
      markNeedDirty rootVal = do
        clearSTVec markStk; _ <- pushSTVec markStk rootVal
        whileFuelST (S idx.nodeCount) $ do
          mCur <- popSTVec markStk
          case mCur of
            Nothing => pure False
            Just cur => do
              seen <- testBitST stmtNeed cur
              unlessST seen $ do
                k <- scopeOwnKindST idx sc cur
                unlessST (k == VOUnmanaged) $ do
                  setBitST stmtNeed cur; _ <- pushSTVec needDirty cur
                  vcs <- scopeViewContainersST idx sc cur
                  forEachST vcs (\vc => do _ <- pushSTVec markStk vc; pure ())
              pure True
  let emitBranchTerm : RegionId -> RegionNode -> STBitSet s -> List RegionId -> ST s ()
      emitBranchTerm r rn owned children = do
        clearAllST liveAny
        forEachST children (\cr => do
          inSc <- testBitST sc.scopeSet cr
          whenST inSc (do mL <- scopeLiveInST sc cr; whenJustST mL (unionInPlaceST liveAny)))
        dropDeadKeepMask r owned (Just liveAny)
        forEachST children (\cr => enqueueChild cr (Just owned) False)
        stmts' <- toListSTVec outStmts
        insertST env.rgnTbl r ({ stmts := stmts' } rn)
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
            mSn <- lookupST env.nodeTbl sid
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
            RgnWaitResume => do mLi <- scopeLiveInST sc r; dropDeadKeepMask r owned mLi
            RgnWaitCancel => do mLi <- scopeLiveInST sc r; dropDeadKeepMask r owned mLi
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
            mSCopy <- lookupST env.nodeTbl sid
            whenJustST mSCopy (\sCopy => do
              let mChildBody = childBodyOf sCopy
              whenJustST mChildBody (\bR => enqueueChild bR Nothing False)
              roles <- scopeRolesST sc sid
              consumeWithPred r roles owned (\u => map (\m => fromMaybe 0 m > afterTag) (readSTArrayNat lastNeed u))
              forEachST roles.borrowed markNeedDirty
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
          mTerm <- lookupST env.nodeTbl rn.term
          whenJustST mTerm (\termCopy => do
            termRoles <- scopeRolesST sc rn.term
            case termCopy.op of
              OpReturn => do
                consumeWithPred r termRoles owned (\_ => pure False)
                dropDeadKeepMask r owned Nothing
                stmts' <- toListSTVec outStmts; insertST env.rgnTbl r ({ stmts := stmts' } rn)
              OpTailCall => do
                clearAllST borAtTail
                forEachST termRoles.borrowed (markLiveIntoST idx sc borAtTail markStk)
                demote <- intersectsST owned borAtTail
                consumeWithPred r termRoles owned (testBitST borAtTail)
                ifST demote
                  (do dropDeadKeepMask r owned (Just borAtTail)
                      insertST env.nodeTbl termCopy.nodeId ({ op := OpCall, ty := env.retTy } termCopy)
                      _ <- pushSTVec outStmts rn.term
                      retId <- appendNodeST env OpReturn 0 TUnit r [rn.term] ArgNone
                      dropDeadKeepMask r owned Nothing
                      stmts' <- toListSTVec outStmts
                      insertST env.rgnTbl r ({ stmts := stmts', term := retId } rn))
                  (do dropDeadKeepMask r owned Nothing
                      stmts' <- toListSTVec outStmts; insertST env.rgnTbl r ({ stmts := stmts' } rn))
              OpSwitch => case termCopy.arg of ArgSwitch arms defR => emitBranchTerm r rn owned (defR :: map Builtin.snd arms); _ => pure ()
              OpWait   => case termCopy.arg of ArgWait resR canR   => emitBranchTerm r rn owned [resR, canR]; _ => pure ()
              OpJump   => case termCopy.arg of
                ArgJump targetR => do
                  clearAllST keepAcross
                  unionChildMinusParamsIntoST idx sc targetR keepAcross
                  consumeWithPred r termRoles owned (testBitST keepAcross)
                  dropDeadKeepMask r owned (Just keepAcross)
                  enqueueChild targetR (Just owned) True
                  stmts' <- toListSTVec outStmts; insertST env.rgnTbl r ({ stmts := stmts' } rn)
                _ => pure ()
              _ => do stmts' <- toListSTVec outStmts; insertST env.rgnTbl r ({ stmts := stmts' } rn))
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
  isSingle            : Bool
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
      insertST tbl si.sumId (MkSumReuseInfoST (sumKind si == Single) cm unif))
  pure tbl

popcount64 : Bits64 -> Nat
popcount64 m = go 64 m 0
  where
    go : Nat -> Bits64 -> Nat -> Nat
    go Z _ acc = acc
    go (S k) v acc = if v == 0 then acc else go k (prim__shr_Bits64 v 1) (if prim__and_Bits64 v 1 /= 0 then S acc else acc)

reuseUnchangedMaskST : STTable s UOpNode -> UOpId -> UOpNode -> ST s Bits64
reuseUnchangedMaskST nodeTbl deadId conNd = case conNd.arg of ArgCon sid cid _ => go sid cid 0 conNd.src 0; _ => pure 0
  where
    go : Nat -> Nat -> Nat -> List UOpId -> Bits64 -> ST s Bits64
    go _ _ _ [] acc = pure acc
    go sid cid idx (fId :: rest) acc = ifST (idx >= 64) (pure acc) $ do
      mFnd <- lookupST nodeTbl fId
      let bit : Bits64 = case mFnd of
            Just fnd => case (fnd.op, fnd.arg, fnd.src) of
              (OpField, ArgField fsid fcid fidx, [cell]) =>
                if cell == deadId && fsid == sid && fcid == cid && fidx == idx
                  then prim__shl_Bits64 1 (cast (cast {to = Integer} idx)) else 0
              _ => 0
            Nothing => 0
      go sid cid (S idx) rest (prim__or_Bits64 acc bit)

findKnownCtorIdST : FnMutEnv s -> STTable s (SumReuseInfoST s) -> RegionId -> UOpId -> ST s (Maybe Nat)
findKnownCtorIdST env reuseTbl walk valId = do
  mVnd <- lookupST env.nodeTbl valId
  case mVnd of
    Nothing  => pure Nothing
    Just vnd => case vnd.ty of
      TSum sid => case (vnd.op, vnd.arg) of
        (OpCon,   ArgCon _ cid _)   => pure (Just cid)
        (OpReuse, ArgReuse _ cid _) => pure (Just cid)
        _ => do
          mInfo <- lookupST reuseTbl sid
          case mInfo of Just info => ifST info.isSingle (pure (Just 0)) walkAnc; Nothing => walkAnc
      _ => pure Nothing
  where
    matchArmKey : RegionId -> List (Integer, RegionId) -> Maybe Nat
    matchArmKey _ [] = Nothing
    matchArmKey r ((k, tgt) :: rest) = if tgt == r && k >= 0 then Just (cast k) else matchArmKey r rest

    walkAnc : ST s (Maybe Nat)
    walkAnc = do
      curRef <- newSTRef (Just walk); hitRef <- newSTRef (the (Maybe Nat) Nothing)
      whileFuelST (S env.rgnCount) $ do
        mCur <- readSTRef curRef
        case mCur of
          Nothing => pure False
          Just cur => do
            mRn <- lookupST env.rgnTbl cur
            case mRn of
              Nothing => writeSTRef curRef Nothing >> pure False
              Just rn => do
                mHit <- case rn.parent of
                  Nothing => pure Nothing
                  Just pr => do
                    mPrn <- lookupST env.rgnTbl pr
                    case mPrn of
                      Nothing  => pure Nothing
                      Just prn => do
                        mPt <- lookupST env.nodeTbl prn.term
                        case mPt of
                          Just pt => case (pt.op, pt.arg, pt.src) of
                            (OpSwitch, ArgSwitch arms _, [scId]) => do
                              mSc <- lookupST env.nodeTbl scId
                              pure $ case mSc of
                                Just sc => case (sc.op, sc.src) of
                                  (OpTag, [tVal]) => if tVal == valId then matchArmKey rn.rgnId arms else Nothing
                                  _ => Nothing
                                Nothing => Nothing
                            _ => pure Nothing
                          Nothing => pure Nothing
                case mHit of Just cid => writeSTRef hitRef (Just cid) >> pure False; Nothing => writeSTRef curRef rn.parent >> pure True
      readSTRef hitRef

lookupDropSumInfoST : FnMutEnv s -> STTable s (SumReuseInfoST s) -> UOpId -> ST s (Maybe (SumReuseInfoST s))
lookupDropSumInfoST env reuseTbl deadId = do
  mX <- lookupST env.nodeTbl deadId
  case mX of
    Just xNd => ifST (xNd.op == OpConst || isStaticCellFlag xNd.flags) (pure Nothing) $
                  case xNd.ty of TSum xSid => lookupST reuseTbl xSid; _ => pure Nothing
    Nothing => pure Nothing

dropReuseBytesWithInfoST : FnMutEnv s -> STTable s (SumReuseInfoST s) -> SumReuseInfoST s ->
                           RegionId -> UOpId -> ST s (Maybe Nat)
dropReuseBytesWithInfoST env reuseTbl xInfo rgnId deadId = do
  mCid <- findKnownCtorIdST env reuseTbl rgnId deadId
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
  insertST env.nodeTbl dropNd.nodeId ({ op := OpReset, ty := TReuseTok, arg := ArgNone } dropNd)
  modifySTRef env.counters.dropsRef (\d => minus d 1); modifySTRef env.counters.resetsRef S

rewriteConToReuseST : FnMutEnv s -> UOpId -> UOpId -> UOpNode -> ST s ()
rewriteConToReuseST env deadId tokId conNd = case conNd.arg of
  ArgCon sid cid _ => do
    mask <- reuseUnchangedMaskST env.nodeTbl deadId conNd
    insertST env.nodeTbl conNd.nodeId ({ op := OpReuse, src := tokId :: conNd.src, arg := ArgReuse sid cid mask } conNd)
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
      mNd <- lookupST env.nodeTbl s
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
      bestRef <- newSTRef (the (Maybe (UOpNode, Nat)) Nothing); writeSTRef idxRef 0
      forEachST rn.stmts (\s => do
        i <- readSTRef idxRef; writeSTRef idxRef (S i)
        mNd <- lookupST env.nodeTbl s
        whenJustST mNd (\dropNd =>
          whenJustST (isFullDropNode dropNd) (\xId => do
            mInfo <- lookupDropSumInfoST env reuseTbl xId
            whenJustST mInfo (\xInfo => do
              mBytes <- dropReuseBytesWithInfoST env reuseTbl xInfo rgnId xId
              whenJustST mBytes (\bytes => do
                mPool <- lookupST consBySize bytes
                whenJustST mPool (\pool => do
                  writeSTRef bestRef Nothing; pLen <- lenSTVec pool
                  forRangeST 0 pLen (\pi => do
                    mEntry <- readSTVec pool pi
                    whenJustST mEntry (\(j, cId) => whenST (j > i) $ do
                      mCNd <- lookupST env.nodeTbl cId
                      whenJustST mCNd (\cNd => whenST (cNd.op == OpCon) $ do
                        mask <- reuseUnchangedMaskST env.nodeTbl xId cNd
                        let sc = popcount64 mask
                        b <- readSTRef bestRef
                        whenST (maybe True (\(_, bsc) => sc > bsc) b) (writeSTRef bestRef (Just (cNd, sc))))))
                  mBest <- readSTRef bestRef
                  whenJustST mBest (\(conNd, _) => turnDropToResetST env dropNd >> rewriteConToReuseST env xId dropNd.nodeId conNd))))))))

switchArmTargetsST : FnMutEnv s -> STBitSet s -> RegionId -> ST s (List RegionId)
switchArmTargetsST env dedupBs rgnId = do
  mRn <- lookupST env.rgnTbl rgnId
  case mRn of
    Nothing => pure []
    Just rn => do
      mTn <- lookupST env.nodeTbl rn.term
      case mTn of
        Just tn => case (tn.op, tn.arg) of
          (OpSwitch, ArgSwitch arms defR) => do
            out <- newSTVec 8
            forEachST (map Builtin.snd arms ++ [defR]) (\r => do
              seen <- testBitST dedupBs r; unlessST seen (setBitST dedupBs r >> (do _ <- pushSTVec out r; pure ())))
            res <- toListSTVec out; forEachST res (clearBitST dedupBs); pure res
          _ => pure []
        Nothing => pure []

findBestConInArmST : FnMutEnv s -> STTable s (SumReuseInfoST s) -> Nat -> UOpId -> List UOpId -> ST s (Maybe UOpId)
findBestConInArmST env reuseTbl targetBytes deadId stmts = do
  bestRef <- newSTRef (the (Maybe (UOpId, Nat)) Nothing)
  forEachST stmts (\s => do
    mCNd <- lookupST env.nodeTbl s
    whenJustST mCNd (\cNd => do
      mSz <- conReuseBytesST reuseTbl cNd
      whenST (mSz == Just targetBytes) $ do
        mask <- reuseUnchangedMaskST env.nodeTbl deadId cNd
        let sc = popcount64 mask
        b <- readSTRef bestRef
        whenST (maybe True (\(_, bsc) => sc > bsc) b) (writeSTRef bestRef (Just (s, sc)))))
  map (map Builtin.fst) (readSTRef bestRef)

-- Cross-region switch-arm Drop(Full, x) -> Reset(x) + arm Reuse + sibling Drop(MaybeToken).
-- Computes per-arm `dropReuseBytesWithInfoST ... cr xId` so multi-size sums learn
-- `x`'s constructor tag from the dominating switch arm `cr`.
pairCrossRegionST : FnMutEnv s -> STTable s (SumReuseInfoST s) ->
                    STBitSet s -> STBitSet s -> STBitSet s ->
                    STVec s RegionId -> STVec s RegionId -> RegionId -> ST s ()
pairCrossRegionST env reuseTbl dedupBs seenBs hasRBs workVec orderVec rgnId = do
  rootArms <- switchArmTargetsST env dedupBs rgnId
  unlessST (isNil rootArms) $ do
    mRn <- lookupST env.rgnTbl rgnId
    whenJustST mRn (\rn =>
      forEachST rn.stmts (\s => do
        mNd <- lookupST env.nodeTbl s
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
                        mArmBytes <- dropReuseBytesWithInfoST env reuseTbl xInfo cr xId
                        mHit <- case mArmBytes of
                                  Just tb => findBestConInArmST env reuseTbl tb xId crn.stmts
                                  Nothing => pure Nothing
                        case mHit of
                          Just conId => insertST direct cr conId >> setBitST hasRBs cr
                          Nothing => do
                            subArms <- switchArmTargetsST env dedupBs cr
                            forEachST (reverse subArms) (\sa => do _ <- pushSTVec workVec sa; pure ()))
                    pure True
              ordLen <- lenSTVec orderVec
              forDownST ordLen (\oi => do
                mCr <- readSTVec orderVec oi
                whenJustST mCr (\cr => do
                  hr <- testBitST hasRBs cr
                  unlessST hr $ do
                    subArms <- switchArmTargetsST env dedupBs cr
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
                        Just conId => do mCNd <- lookupST env.nodeTbl conId; whenJustST mCNd (rewriteConToReuseST env xId tokId)
                        Nothing => do
                          hr <- testBitST hasRBs cr
                          ifST hr
                            (do subArms <- switchArmTargetsST env dedupBs cr
                                forEachST (reverse subArms) (\sa => do _ <- pushSTVec workVec sa; pure ()))
                            (do mCrn <- lookupST env.rgnTbl cr
                                whenJustST mCrn (\crn => do
                                  dropTok <- appendNodeST env OpDrop 0 TUnit cr [tokId] (ArgDrop DropMaybeToken)
                                  modifySTRef env.counters.dropsRef S
                                  insertST env.rgnTbl cr ({ stmts := dropTok :: crn.stmts } crn)))
                      pure True)))))

runReusePairingOnEnvST : FnMutEnv s -> STTable s (SumReuseInfoST s) -> List RegionId -> ST s ()
runReusePairingOnEnvST env reuseTbl rgnIds = do
  forEachST rgnIds (pairSameRegionST env reuseTbl)
  dedupBs <- newSTBitSet env.rgnCap; seenBs <- newSTBitSet env.rgnCap; hasRBs <- newSTBitSet env.rgnCap
  workVec <- newSTVec 16; orderVec <- newSTVec 16
  forEachST rgnIds (pairCrossRegionST env reuseTbl dedupBs seenBs hasRBs workVec orderVec)

materializeFnST : FnGraph -> STTable s UOpNode -> STTable s RegionNode -> STVec s UOpNode -> ST s FnGraph
materializeFnST fg nTbl rTbl newVec = do
  nNew <- lenSTVec newVec
  outNodes <- newSTVec (length fg.nodes + nNew)
  forEachST fg.nodes (\nd => do m <- lookupST nTbl nd.nodeId; _ <- pushSTVec outNodes (fromMaybe nd m); pure ())
  forRangeST 0 nNew (\i => do
    mN <- readSTVec newVec i
    whenJustST mN (\nd => do m <- lookupST nTbl nd.nodeId; _ <- pushSTVec outNodes (fromMaybe nd m); pure ()))
  outRgns <- newSTVec (length fg.regions)
  forEachST fg.regions (\rn => do m <- lookupST rTbl rn.rgnId; _ <- pushSTVec outRgns (fromMaybe rn m); pure ())
  ns' <- toListSTVec outNodes; rs' <- toListSTVec outRgns
  pure ({ nodes := ns', regions := rs' } fg)

public export
runReusePairing : LayoutTable -> FnGraph -> MemoryStats -> (FnGraph, MemoryStats)
runReusePairing layouts fg0 st0 =
  if isNil fg0.nodes || isNil fg0.regions then (fg0, st0)
  else runST (\s => do
    (sumTbl, sumCap) <- buildSumLayoutTblST {s} layouts
    reuseTbl <- buildReuseTableST sumTbl sumCap layouts
    let nCap = maxNodeCap fg0.nodes 1; rCap = maxRgnCap fg0.regions 1
    nTbl <- newSTTable nCap; rTbl <- newSTTable rCap
    forEachST fg0.nodes (\nd => insertST nTbl nd.nodeId nd)
    forEachST fg0.regions (\rn => insertST rTbl rn.rgnId rn)
    nxtRef <- newSTRef nCap; newVec <- newSTVec 16; cnts <- newMemCounters st0
    let env = MkFnMutEnv fg0.retTy nTbl rTbl nxtRef newVec (length fg0.regions) rCap cnts
    runReusePairingOnEnvST env reuseTbl (map (.rgnId) fg0.regions)
    st1 <- readMemStats st0.borrowParams cnts
    ifST (st1.resetsInserted == st0.resetsInserted) (pure (fg0, st1)) $ do
      fg' <- materializeFnST fg0 nTbl rTbl newVec
      pure (fg', st1))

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

public export
eliminateDeadParams : UIRModule -> UIRModule
eliminateDeadParams mod =
  if isNil mod.fns then mod
  else runST (\s => do
    let calledFns = foldl (\acc, fg => foldl addCall acc fg.nodes) smEmpty mod.fns
    fnsRef <- newSTRef {s} mod.fns
    whileFuelST (S (totalModuleParams mod.fns)) $ do
      curFns <- readSTRef fnsRef
      strippedRef <- newSTRef (the (StrMap (Nat, List Bool)) smEmpty)
      changedRef <- newSTRef False; outFns <- newSTVec (length curFns)
      forEachST curFns (\fg =>
        ifST (fg.fnName == "idris_main" || fg.fnName == mod.entryName || isNil fg.params || isNothing (smLookup fg.fnName calledFns))
          (do _ <- pushSTVec outFns fg; pure ())
          (case lookupRegion fg.root fg.regions of
             Nothing => do _ <- pushSTVec outFns fg; pure ()
             Just root =>
               ifST (length root.params /= length fg.params) (do _ <- pushSTVec outFns fg; pure ()) $ do
                 let nCap = maxNodeCap fg.nodes 1
                 usedBs <- newSTBitSet nCap
                 forEachST fg.nodes (\nd => forEachST nd.src (setBitST usedBs))
                 kVec <- newSTVec (length root.params); allK <- newSTRef True
                 forEachST root.params (\pid => do
                   u <- testBitST usedBs pid; unlessST u (writeSTRef allK False); _ <- pushSTVec kVec u; pure ())
                 ak <- readSTRef allK
                 ifST ak (do _ <- pushSTVec outFns fg; pure ()) $ do
                   keep <- toListSTVec kVec
                   let newParams = filterByMask keep fg.params; newRootPs = filterByMask keep root.params
                   slotTbl <- newSTTable nCap; idxRef <- newSTRef (the Nat 0)
                   forEachST newRootPs (\p => do i <- readSTRef idxRef; writeSTRef idxRef (S i); insertST slotTbl p i)
                   nVec <- newSTVec (length fg.nodes)
                   forEachST fg.nodes (\nd => do
                     nd' <- case (nd.op, nd.arg) of
                       (OpParam, ArgParamSlot _ m) => map (maybe nd (\ni => { arg := ArgParamSlot ni m } nd)) (lookupST slotTbl nd.nodeId)
                       _ => pure nd
                     _ <- pushSTVec nVec nd'; pure ())
                   nodes' <- toListSTVec nVec
                   let fg' = { params := newParams, nodes := nodes'
                             , regions := updateRegionInList ({ params := newRootPs } root) fg.regions } fg
                   _ <- pushSTVec outFns fg'
                   modifySTRef strippedRef (smInsert fg.fnName (length keep, keep))
                   writeSTRef changedRef True))
      ch <- readSTRef changedRef
      ifST (not ch) (pure False) $ do
        sm <- readSTRef strippedRef; fns1 <- toListSTVec outFns
        writeSTRef fnsRef (map (\fg => { nodes := map (stripNode sm) fg.nodes } fg) fns1)
        pure True
    fns' <- readSTRef fnsRef
    pure ({ fns := fns' } mod))
  where
    addCall : StrMap () -> UOpNode -> StrMap ()
    addCall acc nd = case (nd.op, nd.arg) of
      (OpCall, ArgCall _ cnm) => smInsert cnm () acc; (OpTailCall, ArgCall _ cnm) => smInsert cnm () acc; _ => acc

    stripNode : StrMap (Nat, List Bool) -> UOpNode -> UOpNode
    stripNode sm nd = case (nd.op, nd.arg) of
      (OpCall,     ArgCall _ nm) => case smLookup nm sm of Just (kLen, keep) => if length nd.src == kLen then { src := filterByMask keep nd.src } nd else nd; Nothing => nd
      (OpTailCall, ArgCall _ nm) => case smLookup nm sm of Just (kLen, keep) => if length nd.src == kLen then { src := filterByMask keep nd.src } nd else nd; Nothing => nd
      _ => nd

-- 4. Uniqueness promise verification (`in_place` / `Unique` parameter checks)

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

peelFieldsST : Nat -> STTable s UOpNode -> UOpId -> ST s UOpId
peelFieldsST Z _ u = pure u
peelFieldsST (S k) nodeTbl u = do
  mNd <- lookupST nodeTbl u
  case mNd of Just nd => (case (nd.op, nd.src) of (OpField, s :: _) => peelFieldsST k nodeTbl s; _ => pure u); Nothing => pure u

listAtU : Nat -> List a -> Maybe a
listAtU _ [] = Nothing
listAtU Z (x :: _) = Just x
listAtU (S k) (_ :: xs) = listAtU k xs

||| Total interprocedural uniqueness-promise verifier (exact mirror of C++
||| `Reuse.cpp` `checkUniquenessPromises`). Refuses any call or suspension
||| capture that passes a shared value to an in-place rebuilding parameter.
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
          resets <- newSTBitSet (maxNodeCap fg.nodes 1)
          forEachST fg.nodes (\nd => case (nd.op, nd.src) of (OpReset, x :: _) => setBitST resets x; _ => pure ())
          seedParams reqUniq resets pOff fg.params root.params))
    empty0 <- isEmptyST reqUniq
    ifST empty0 (pure (Right ())) $ do
      ufns <- newSTVec (length mod.fns); writeSTRef offRef 0
      forEachST mod.fns (\fg => do
        pOff <- readSTRef offRef
        let pLen = length fg.params
        writeSTRef offRef (pOff + pLen)
        let nCap = maxNodeCap fg.nodes 1
        nTbl <- newSTTable nCap; rTbl <- newSTTable (maxRgnCap fg.regions 1)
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
                    rootSrc <- peelFieldsST 8 ufn.nodeTbl arg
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
          isExclUnpacked ufn rgnId startCur = go 32 startCur
            where
              go : Nat -> UOpId -> ST s Bool
              go Z _ = pure False
              go (S step) cur = do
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
                           ifST (maybe False (\p => (p.op == OpCall || p.op == OpCon || uniqP) && not anyDup) mPnd) (pure True) $ do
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

    hasUniqueSumParam : List (Ty, OwnershipMode) -> Bool
    hasUniqueSumParam [] = False
    hasUniqueSumParam ((TSum _, Unique) :: _) = True
    hasUniqueSumParam (_ :: rest) = hasUniqueSumParam rest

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

runPerceusOnFnST : StrMap (List (Ty, OwnershipMode)) -> STTable s SumLayoutInfo -> Nat ->
                   STTable s (SumReuseInfoST s) -> MemCounters s -> FnGraph -> ST s FnGraph
runPerceusOnFnST fnParamsMap sumTbl sumCap reuseTbl counters fg0 =
  ifST (isNil fg0.nodes || isNil fg0.regions) (pure fg0) $ do
    fg1 <- anchorFloatingHeapReadsST sumTbl fg0
    idx <- buildFnIndexST sumTbl sumCap fg1
    nxtRef <- newSTRef idx.nodeCap; newVec <- newSTVec 32
    let env = MkFnMutEnv fg1.retTy idx.nodeTbl idx.rgnTbl nxtRef newVec idx.rgnCount idx.rgnCap counters
    let isoRoots = map (.rgnId) (filter (\rn => rn.rgnId /= fg1.root && isIsolatedMemRegion rn.kind) fg1.regions)
    forEachST (fg1.root :: isoRoots) (runPerceusForScopeST fnParamsMap idx env)
    runReusePairingOnEnvST env reuseTbl (map (.rgnId) fg1.regions)
    materializeFnST fg1 idx.nodeTbl idx.rgnTbl newVec

runMemoryModule : UIRModule -> LayoutTable -> Nat -> (UIRModule, MemoryStats)
runMemoryModule mod layouts borrowCnt =
  if isNil mod.fns then (mod, { borrowParams := borrowCnt } zeroMemoryStats)
  else runST (\s => do
    (sumTbl, sumCap) <- buildSumLayoutTblST {s} layouts
    reuseTbl <- buildReuseTableST sumTbl sumCap layouts
    counters <- newMemCounters zeroMemoryStats
    let fnParamsMap = buildFnParamsMap mod
    outFns <- newSTVec (length mod.fns)
    forEachST mod.fns (\fg => do
      fg' <- runPerceusOnFnST fnParamsMap sumTbl sumCap reuseTbl counters fg
      _ <- pushSTVec outFns fg'; pure ())
    fns' <- toListSTVec outFns; st <- readMemStats borrowCnt counters
    pure ({ fns := fns' } mod, st))

||| Run Perceus RC insertion + FBIP Reset/Reuse pairing WITHOUT borrow inference
||| (preserves caller-specified parameter ownership modes).
public export
runMemoryPassNoBorrow : UIRModule -> LayoutTable -> (UIRModule, MemoryStats)
runMemoryPassNoBorrow mod layouts = runMemoryModule mod layouts 0

||| Full memory pass: dead-parameter stripping -> interprocedural borrow inference
||| -> floating heap-read anchoring -> Perceus DUP/DROP insertion -> FBIP Reset/Reuse pairing.
public export
runMemoryPassWithStats : UIRModule -> LayoutTable -> (UIRModule, MemoryStats)
runMemoryPassWithStats mod layouts =
  let mod0 = eliminateDeadParams mod
      (mod1, bCount) = runBorrowInference mod0 layouts
  in runMemoryModule mod1 layouts bCount

public export
runMemoryPass : UIRModule -> LayoutTable -> UIRModule
runMemoryPass mod layouts = Builtin.fst (runMemoryPassWithStats mod layouts)
