-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Contiguous LIFO frame-stack IR builder helpers and flat O(N + R + E)
||| `Linear.ST` (`STTables`) per-call-site CPS continuation splitting for
||| non-tail recursive call cycles.
module UOp.Pass.FrameTransform

import Data.Bits
import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types
import UOp.Wire
import UOp.Pass.Layout
import UOp.Pass.STTables
import UOp.Pass.TailLoop

%hide Prelude.(>>)
%default total

-- Canonical frame-stack flags & constants

public export
nfFrameStack : Bits16
nfFrameStack = 256

public export
kWordBytes : Nat
kWordBytes = 8

mutual
  public export
  layoutTySizeAlign : LayoutTable -> Ty -> SizeAlign
  layoutTySizeAlign layouts (TSum sid) =
    case findSum sid layouts of
      Just si => case si.repr of
        -- A singleton can be reconstructed. An empty sum has no atom, so
        -- its original SSA byte must travel through the frame unchanged.
        SLZeroWord   => MkSizeAlign (if isNil si.ctors then 1 else 0) A1
        SLPureEnum c => if c <= 256 then MkSizeAlign 1 A1 else MkSizeAlign 2 A2
        _            => MkSizeAlign wordBytes A8
      Nothing => MkSizeAlign wordBytes A8
  layoutTySizeAlign layouts (TProd elems) = prodLayoutSizeAlign layouts elems 0 A1
  layoutTySizeAlign _ t = scalarSizeAlign t

  prodLayoutSizeAlign : LayoutTable -> List Ty -> Nat -> Align -> SizeAlign
  prodLayoutSizeAlign _ [] off maxAl = MkSizeAlign (alignUp off maxAl) maxAl
  prodLayoutSizeAlign layouts (t :: ts) off maxAl =
    let sa   = layoutTySizeAlign layouts t
        off' = alignUp off sa.align + sa.byteSize
    in prodLayoutSizeAlign layouts ts off' (maxAlign maxAl sa.align)

public export
layoutTySize : LayoutTable -> Ty -> Nat
layoutTySize layouts t = (layoutTySizeAlign layouts t).byteSize

public export
alignUpWord : Nat -> Nat
alignUpWord n = alignUp n A8

-- Frame-cycle SCC metadata & continuation records

public export
record SccMember where
  constructor MkSccMember
  fnIdx      : Nat
  origName   : String
  frName     : String
  origParams : List (Ty, OwnershipMode)
  origRetTy  : Ty
  loopInit   : Maybe (Ty, ConstVal)

public export
record ContRec where
  constructor MkContRec
  tag        : Nat
  retTy      : Ty
  frameBytes : Nat
  fields     : List (Nat, Ty)
  contName   : String
  contFnIdx  : Nat

-- Frame-stack IR builder helpers (O(1) STFnArena)

public export
addFrameFnParamST : STFnArena s -> Ty -> OwnershipMode -> ST s UOpId
addFrameFnParamST arena ty mode = do
  ps <- readSTRef arena.paramsRef
  let slot = length ps
  writeSTRef arena.paramsRef (ps ++ [(ty, mode)])
  pid <- appendFreshNodeST arena 0 ty 0 [] (InstParam slot mode)
  mR0 <- lookupRegionST arena 0
  whenJustST mR0 (\r0 => putRegionST arena ({ params := r0.params ++ [pid] } r0))
  pure pid

public export
emitConstI64ST : STFnArena s -> RegionId -> Integer -> ST s UOpId
emitConstI64ST arena r val =
  appendFreshNodeST arena 0 (TInt W64 Signed) r [] (InstConst (CBits W64 Signed (maskBits W64 val)))

public export
emitConstUnitST : STFnArena s -> RegionId -> ST s UOpId
emitConstUnitST arena r =
  appendFreshNodeST arena 0 TUnit r [] (InstConst CUnit)

public export
emitFrameOpST : STFnArena s -> RegionId -> Ty -> FrameKind -> Nat -> List UOpId -> Bool -> ST s UOpId
emitFrameOpST arena r ty fk bytesOrOff srcs addStmt = do
  nid <- appendFreshNodeST arena nfFrameStack ty r srcs (InstFrameOp fk bytesOrOff)
  whenST addStmt $ do
    mRn <- lookupRegionST arena r
    whenJustST mRn (\rn => putRegionST arena ({ stmts := rn.stmts ++ [nid] } rn))
  pure nid

public export
emitSubI64ST : STFnArena s -> RegionId -> UOpId -> Nat -> ST s UOpId
emitSubI64ST arena r lhs imm = do
  cId <- emitConstI64ST arena r (cast imm)
  appendFreshNodeST arena 0 (TInt W64 Signed) r [lhs, cId] (InstAlu AluSub)

public export
emitFrameTailCallST : STFnArena s -> RegionId -> List UOpId -> String -> ST s UOpId
emitFrameTailCallST arena r args callee =
  appendFreshNodeST arena (nfMustTail .|. nfFrameStack) TUnit r args (InstTailCall 0 callee)

-- Cheap pure rematerialization predicate (avoids spilling trivial integer/select ops)

isCheapRematOp : UOpNode -> Bool
isCheapRematOp nd =
  if nd.ty == TBig then False
  else case (nd.op, nd.arg) of
    (OpWhere, _) => True
    (OpCast, ArgCast cop) =>
      cop == CastZExt || cop == CastSExt || cop == CastTrunc || cop == CastBitcast
    (OpAlu, ArgAlu aop) =>
      case aop of
        AluNeg    => True; AluBitNot => True; AluNot    => True
        AluAdd    => True; AluSub    => True; AluAnd    => True
        AluOr     => True; AluXor    => True; AluShlU   => True
        AluShrU   => True; AluEq     => True; AluNe     => True
        AluSLt    => True; AluSLe    => True; AluULt    => True
        AluULe    => True; AluMin    => True; AluMax    => True
        _         => False
    _ => False

-- Region / arg-payload helpers

public export
argRegions : ArgPayload -> List RegionId
argRegions (ArgRegion r)       = [r]
argRegions (ArgJump r)         = [r]
argRegions (ArgSwitch arms d)  = d :: map Builtin.snd arms
argRegions (ArgWait r c)       = [r, c]
argRegions (ArgLambda _ r)     = [r]
argRegions (ArgMemoDelay _ r)  = [r]
argRegions (ArgArrayBuild _ r) = [r]
argRegions (ArgRange _ r)      = [r]
argRegions (ArgReduce _ r)     = [r]
argRegions (ArgArrayUpdate r)  = [r]
argRegions _                   = []

-- Capture alignment descending sort & layout packing (layout computed once per capture)

record CapMeta where
  constructor MkCapMeta
  capUid : UOpId
  capTy  : Ty
  capSA  : SizeAlign

insertCapMetaDesc : CapMeta -> List CapMeta -> List CapMeta
insertCapMetaDesc c [] = [c]
insertCapMetaDesc c (x :: xs) =
  if alignBytes c.capSA.align >= alignBytes x.capSA.align
    then c :: x :: xs
    else x :: insertCapMetaDesc c xs

sortCapMetasDesc : List CapMeta -> List CapMeta
sortCapMetasDesc [] = []
sortCapMetasDesc (c :: cs) = insertCapMetaDesc c (sortCapMetasDesc cs)

packCapMetas : List CapMeta -> Nat -> (List (UOpId, Nat, Ty), List UOpId, Nat)
packCapMetas [] off = ([], [], off)
packCapMetas (c :: cs) off =
  let sz = c.capSA.byteSize
  in if sz == 0
       then let (st, uc, finOff) = packCapMetas cs off
            in (st, c.capUid :: uc, finOff)
       else let off1 = alignUp off c.capSA.align
                (st, uc, finOff) = packCapMetas cs (off1 + sz)
            in ((c.capUid, off1, c.capTy) :: st, uc, finOff)

-- Split ONE cyclic non-tail `OpCall` in `fg0` into a frame-stack push + tailcall + continuation fn

public export
record SplitResult where
  constructor MkSplitResult
  updatedCaller : FnGraph
  newContFn     : FnGraph
  newContRec    : ContRec
  callRetTy     : Ty

public export
splitOneCyclicCallSiteST : Nat -> Nat -> Nat -> StrMap SccMember -> LayoutTable -> FnGraph ->
                           ST s (Maybe SplitResult)
splitOneCyclicCallSiteST sccId nextTag newContFnIdx memMap layouts fg0 = do
  callerArena <- loadFnArenaST fg0
  nCap0 <- readSTRef callerArena.nextNode
  rCap0 <- readSTRef callerArena.nextRgn
  let nCap = max 1 nCap0
  let rCap = max 1 rCap0
  fnRetBS  <- computeFnRetRgnsST callerArena.rgnMap fg0.regions rCap
  inLoopBS <- computeInLoopRgnsST callerArena.rgnMap fg0.regions rCap

  -- 0. Locate first cyclic non-tail OpCall to an SCC member in a non-loop fn-returning region
  hitRef <- newSTRef (the (Maybe (RegionNode, Nat, UOpNode, SccMember)) Nothing)
  forEachST fg0.regions (\rn => do
    curHit <- readSTRef hitRef
    whenST (isNothing curHit) $ do
      isFr <- testBitST fnRetBS rn.rgnId
      isLp <- testBitST inLoopBS rn.rgnId
      whenST (isFr && not isLp) $ do
        siRef <- newSTRef (the Nat 0)
        forEachST rn.stmts (\sid => do
          h2 <- readSTRef hitRef
          si <- readSTRef siRef
          writeSTRef siRef (S si)
          whenST (isNothing h2) $ do
            mNd <- lookupNodeST callerArena sid
            whenJustST mNd (\nd =>
              case (nd.op, nd.arg) of
                (OpCall, ArgCall _ nm) =>
                  whenJustST (smLookup nm memMap) (\mem =>
                    writeSTRef hitRef (Just (rn, si, nd, mem)))
                _ => pure ())))
  mHit <- readSTRef hitRef
  case mHit of
    Nothing => pure Nothing
    Just (rn, foundSi, callNd, calleeMem) => do
      let rgnId       = rn.rgnId
      let callId      = callNd.nodeId
      let callArgs    = callNd.src
      let callRetTy   = callNd.ty
      let afterStmts  = dropPrefixN (S foundSi) rn.stmts
      let beforeStmts = take foundSi rn.stmts

      -- 1. Discover all tail regions reachable from statements/term after `callId`
      tailRgnWL      <- newVisitWorklist rCap
      tailRgnsVec    <- newSTVec 8
      let enqRgn : RegionId -> ST s ()
          enqRgn tgt =
            whenST (tgt /= rgnId) $ do
              mTrn <- lookupRegionST callerArena tgt
              whenJustST mTrn (\_ => do
                added <- pushWorklist tailRgnWL tgt
                whenST added $ do
                  _ <- pushSTVec tailRgnsVec tgt
                  pure ())
      let visit : UOpId -> ST s ()
          visit uid = do
            mNd <- lookupNodeST callerArena uid
            whenJustST mNd (\nd => forEachST (argRegions nd.arg) enqRgn)
      forEachST (rn.term :: afterStmts) visit
      drainVisitOnce tailRgnWL (\tgt => do
        mTrn <- lookupRegionST callerArena tgt
        whenJustST mTrn (\trn => forEachST (trn.term :: trn.stmts) visit))
      let tailRgnBS = visitedSet tailRgnWL

      -- 2. Pre-call defined nodes (`preBS`) & O(N + E) tail-defined pure DAG closure (`tailDefBS`)
      preBS <- newSTBitSet nCap
      forEachST beforeStmts (setBitST preBS)
      forEachST rn.params   (setBitST preBS)
      outerSpines <- newSTRef [beforeStmts]
      ancRef <- newSTRef rn.parent
      whileFuelST (S (length fg0.regions)) $ do
        mP <- readSTRef ancRef
        case mP of
          Nothing => pure False
          Just p  => do
            mArn <- lookupRegionST callerArena p
            case mArn of
              Nothing  => do writeSTRef ancRef Nothing; pure False
              Just arn => do
                forEachST arn.params (setBitST preBS)
                forEachST arn.stmts  (setBitST preBS)
                modifySTRef outerSpines (arn.stmts ::)
                writeSTRef ancRef arn.parent
                pure True

      pureUsers <- newSTNatMap nCap
      forEachST fg0.nodes (\nd =>
        whenST (opRole nd.op == RolePure && nd.op /= OpParam && nd.op /= OpConst) $ do
          isPre <- testBitST preBS nd.nodeId
          unlessST isPre (forEachST nd.src (\s => consNatMap pureUsers s nd.nodeId)))

      tailDefWL <- newVisitWorklist nCap
      _ <- pushWorklist tailDefWL callId
      _ <- pushWorklist tailDefWL rn.term
      pushAllWorklist tailDefWL afterStmts
      forEachST fg0.nodes (\nd => do
        inTr <- testBitST tailRgnBS nd.home
        whenST inTr (do _ <- pushWorklist tailDefWL nd.nodeId; pure ()))
      drainVisitOnce tailDefWL (\u => do
        us <- lookupNatMapOr pureUsers u []
        pushAllWorklist tailDefWL us)
      let tailDefBS = visitedSet tailDefWL

      -- 3. Collect captures & constants, rematerialize cheap floating ops, sort & pack
      capBS   <- newSTBitSet nCap
      capsVec <- newSTVec 8
      constBS <- newSTBitSet nCap
      forEachST fg0.nodes (\nd => do
        inTd <- testBitST tailDefBS nd.nodeId
        whenST (inTd && nd.nodeId /= callId) $
          forEachST nd.src (\u => do
            sInTd <- testBitST tailDefBS u
            unlessST sInTd $ do
              mSn <- lookupNodeST callerArena u
              whenJustST mSn (\sn =>
                ifST (sn.op == OpConst)
                  (setBitST constBS u)
                  (do seen <- testBitST capBS u
                      unlessST seen $ do
                        setBitST capBS u
                        _ <- pushSTVec capsVec u
                        pure ()))))

      -- `tailDef U caps U remat` is invariant as captures move to `remat`, so one pass is exact.
      rematBS <- newSTBitSet nCap
      capsLen <- lenSTVec capsVec
      forRangeST 0 capsLen (\i => do
        mU <- readSTVec capsVec i
        whenJustST mU (\u => do
          isPre <- testBitST preBS u
          unlessST isPre $ do
            mUn <- lookupNodeST callerArena u
            whenJustST mUn (\un =>
              whenST (layoutTySize layouts un.ty > 0 && isCheapRematOp un) $ do
                allOkRef <- newSTRef True
                forEachST un.src (\srcU => do
                  ok0 <- readSTRef allOkRef
                  whenST ok0 $ do
                    inTd <- testBitST tailDefBS srcU
                    inCp <- testBitST capBS srcU
                    inRm <- testBitST rematBS srcU
                    unlessST (inTd || inCp || inRm) $ do
                      mSn <- lookupNodeST callerArena srcU
                      let isC = case mSn of Just sn => sn.op == OpConst; Nothing => False
                      unlessST isC (writeSTRef allOkRef False))
                allOk <- readSTRef allOkRef
                whenST allOk $ do
                  clearBitST capBS u
                  setBitST rematBS u
                  forEachST un.src (\srcU => do
                    mSn <- lookupNodeST callerArena srcU
                    whenJustST mSn (\sn => whenST (sn.op == OpConst) (setBitST constBS srcU))))))

      capMetaRev <- newSTRef (the (List CapMeta) [])
      forRangeST 0 capsLen (\i => do
        mU <- readSTVec capsVec i
        whenJustST mU (\u => do
          stillCap <- testBitST capBS u
          whenST stillCap $ do
            mUn <- lookupNodeST callerArena u
            whenJustST mUn (\un =>
              modifySTRef capMetaRev (MkCapMeta u un.ty (layoutTySizeAlign layouts un.ty) ::))))
      rawMetas <- readSTRef capMetaRev
      let sortedMetas = sortCapMetasDesc (reverse rawMetas)
      let (storedCaps, unitCaps, endOff) = packCapMetas sortedMetas 0
      let tagOff     = alignUpWord endOff
      let frameBytes = tagOff + kWordBytes
      let contName   = "__idr_cont_s" ++ show sccId ++ "_k" ++ show nextTag

      -- 4. Build continuation `FnGraph` (`contArena`) in O(N + R + E)
      contArena <- newEmptyFnArenaST contName TUnit (nCap + 8) (rCap + 2)
      nodeRemap <- newSTNatMap nCap
      rgnRemap  <- newSTNatMap rCap
      insertNatMap rgnRemap rgnId 0
      forEachST storedCaps (\(origU, _, fTy) => do
        p <- addFrameFnParamST contArena fTy Owned
        insertNatMap nodeRemap origU p)
      callParam <- addFrameFnParamST contArena callRetTy Owned
      insertNatMap nodeRemap callId callParam
      forEachST unitCaps (\u => do
        mUn <- lookupNodeST callerArena u
        cNew <- case mUn of
                  Just un => case un.ty of
                    TSum sid => appendFreshNodeST contArena 0 un.ty 0 [] (InstConst (CAtom sid 0))
                    _        => emitConstUnitST contArena 0
                  Nothing => emitConstUnitST contArena 0
        insertNatMap nodeRemap u cNew)

      tRgnLen <- lenSTVec tailRgnsVec
      forRangeST 0 tRgnLen (\i => do
        mCr <- readSTVec tailRgnsVec i
        whenJustST mCr (\cr => do
          mOr <- lookupRegionST callerArena cr
          let kind = case mOr of Just r => r.kind; Nothing => RgnSwitchArm
          newR <- appendFreshRegionST contArena Nothing kind [] [] 0
          insertNatMap rgnRemap cr newR))

      forRangeST 0 tRgnLen (\i => do
        mCr <- readSTVec tailRgnsVec i
        whenJustST mCr (\cr => do
          mOr   <- lookupRegionST callerArena cr
          mNewR <- lookupNatMap rgnRemap cr
          case (mOr, mNewR) of
            (Just oR, Just newR) => do
              parR <- case oR.parent of
                        Nothing => pure (the RegionId 0)
                        Just p  => lookupNatMapOr rgnRemap p 0
              mDst <- lookupRegionST contArena newR
              whenJustST mDst (\dstR => putRegionST contArena ({ parent := Just parR } dstR))
            _ => pure ()))

      clonedIds <- newSTVec 16
      forEachST fg0.nodes (\nd =>
        whenST (nd.nodeId /= callId) $ do
          inTd <- testBitST tailDefBS nd.nodeId
          inCs <- testBitST constBS   nd.nodeId
          inRm <- testBitST rematBS   nd.nodeId
          whenST (inTd || inCs || inRm) $ do
            h   <- lookupNatMapOr rgnRemap nd.home 0
            nid <- appendFreshNodeST contArena nd.flags nd.ty h nd.src nd.instr
            insertNatMap nodeRemap nd.nodeId nid
            _ <- pushSTVec clonedIds nid
            pure ())

      cIdLen <- lenSTVec clonedIds
      forRangeST 0 cIdLen (\i => do
        mNid <- readSTVec clonedIds i
        whenJustST mNid (\nid => do
          mNd <- lookupNodeST contArena nid
          whenJustST mNd (\nd => do
            src' <- mapListST (\u => lookupNatMapOr nodeRemap u u) nd.src
            ins <- traverseInstrRegions (\r => lookupNatMapOr rgnRemap r r) nd.instr
            putNodeST contArena ({ src := src', instr := ins } nd))))

      -- Import declarations in lexical order. A join can jump to an
      -- earlier join, and nested declarations already travel with their
      -- parent region. A jump discovers a target but never owns it.
      spines <- readSTRef outerSpines
      joinStmtsVec <- newSTVec 4
      forEachST spines (\ss => forEachST ss (\u => do
        mNd <- lookupNodeST callerArena u
        whenJustST mNd (\nd => case nd.instr of
          InstJoin jr => do
            needed <- testBitST tailRgnBS jr
            whenST needed $ do
              mapped <- lookupNatMapOr rgnRemap jr 0
              jid <- appendFreshNodeST contArena 0 TUnit 0 [] (InstJoin mapped)
              _ <- pushSTVec joinStmtsVec jid
              pure ()
          _ => pure ())))
      joinStmts <- toListSTVec joinStmtsVec
      afterMapped <- mapListST (\u => lookupNatMapOr nodeRemap u u) afterStmts
      termMapped  <- lookupNatMapOr nodeRemap rn.term rn.term
      mContR0 <- lookupRegionST contArena 0
      whenJustST mContR0 (\r0 =>
        putRegionST contArena ({ stmts := joinStmts ++ afterMapped, term := termMapped } r0))

      forRangeST 0 tRgnLen (\i => do
        mCr <- readSTVec tailRgnsVec i
        whenJustST mCr (\cr => do
          mOr   <- lookupRegionST callerArena cr
          mNewR <- lookupNatMap rgnRemap cr
          case (mOr, mNewR) of
            (Just oR, Just newR) => do
              mDst <- lookupRegionST contArena newR
              whenJustST mDst (\dstR => do
                ps' <- mapListST (\u => lookupNatMapOr nodeRemap u u) oR.params
                ss' <- mapListST (\u => lookupNatMapOr nodeRemap u u) oR.stmts
                t'  <- lookupNatMapOr nodeRemap oR.term oR.term
                putRegionST contArena ({ params := ps', stmts := ss', term := t' } dstR))
            _ => pure ()))
      contFg <- freezeFnArenaST contArena
      let contRec = MkContRec nextTag callRetTy frameBytes
                      (map (\(_, o, t) => (o, t)) storedCaps) contName newContFnIdx

      -- 5. Rewrite caller (`callerArena`): push frame, store captures + tag, tail-call `__fr`, prune dead joins & tail
      -- The caller loses the suffix and every join declared in this
      -- region, including unused siblings. Follow ownership edges only.
      -- An outer join reached by a jump remains in the caller.
      removed <- newVisitWorklist rCap
      let removeOwned : UOpId -> ST s ()
          removeOwned u = do
            mNd <- lookupNodeST callerArena u
            whenJustST mNd (\nd => case nd.instr of
              InstJump _ => pure ()
              _ => pushAllWorklist removed (argRegions nd.arg))
      forEachST (rn.term :: afterStmts) removeOwned
      kept0 <- filterListST (\sid => do
        mSn <- lookupNodeST callerArena sid
        case mSn of
          Just sn => case sn.instr of
            InstJoin jr => do
              _ <- pushWorklist removed jr
              deleteNodeST callerArena sid
              pure False
            _ => pure True
          Nothing => pure True) beforeStmts
      drainVisitOnce removed (\rid => do
        mR <- lookupRegionST callerArena rid
        whenJustST mR (\r => forEachST (r.term :: r.stmts) removeOwned)
        deleteRegionST callerArena rid)
      fpId <- emitFrameOpST callerArena rgnId (TInt W64 Signed) FramePush frameBytes [] False
      storeIdsVec <- newSTVec (max 4 (length storedCaps))
      forEachST storedCaps (\(origU, fOff, _) => do
        stId <- emitFrameOpST callerArena rgnId TUnit FrameFieldStore fOff [fpId, origU] False
        _ <- pushSTVec storeIdsVec stId
        pure ())
      storeIds <- toListSTVec storeIdsVec
      tagC  <- emitConstI64ST callerArena rgnId (cast nextTag)
      tagSt <- emitFrameOpST callerArena rgnId TUnit FrameFieldStore tagOff [fpId, tagC] False
      let keptFinal = kept0 ++ (fpId :: storeIds ++ [tagSt])
      tailArgs <- case calleeMem.loopInit of
        Nothing => pure callArgs
        Just (iTy, iCv) => do
          ic <- appendFreshNodeST callerArena 0 iTy rgnId [] (InstConst iCv)
          pure (ic :: callArgs)
      tcId <- emitFrameTailCallST callerArena rgnId tailArgs calleeMem.frName
      putRegionST callerArena ({ stmts := keptFinal, term := tcId } rn)
      forEachST fg0.nodes (\nd => do
        gone <- testBitST (visitedSet removed) nd.home
        inTd <- testBitST tailDefBS nd.nodeId
        inTr <- testBitST tailRgnBS nd.home
        whenST (gone || (inTd && not inTr)) (deleteNodeST callerArena nd.nodeId))
      callerUpdated <- freezeFnArenaST callerArena
      pure (Just (MkSplitResult callerUpdated contFg contRec callRetTy))
