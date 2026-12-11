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

-- Canonical frame-stack flags & constants matching `core/UOp/Types.h`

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
        SLZeroWord   => MkSizeAlign 0 A1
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
layoutTyAlign : LayoutTable -> Ty -> Align
layoutTyAlign layouts t = (layoutTySizeAlign layouts t).align

public export
alignUpWord : Nat -> Nat
alignUpWord n = alignUp n A8

||| Machine-checked invariant: every frame stack size `alignUpWord off + 8` is
||| always 8-byte aligned and strictly positive (>= 8 bytes for the tag word).
public export
frameSizeAtLeast8 : (off : Nat) -> LTE 8 (alignUpWord off + 8)
frameSizeAtLeast8 off = go (alignUpWord off)
  where
    go : (m : Nat) -> LTE 8 (m + 8)
    go Z     = LTESucc (LTESucc (LTESucc (LTESucc (LTESucc (LTESucc (LTESucc (LTESucc LTEZero)))))))
    go (S k) = lteSuccRight (go k)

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

-- Frame-stack IR builder helpers (pure + O(1) STFnArena variants)

public export
makeFrameFn : String -> Ty -> FnGraph
makeFrameFn name retTy =
  MkFnGraph name [] retTy 0 [] [MkRegionNode 0 Nothing RgnFnBody [] [] 0]

public export
addFrameFnParam : Ty -> OwnershipMode -> FnGraph -> (UOpId, FnGraph)
addFrameFnParam ty mode fg =
  let slot = length fg.params
      fg1  = { params := fg.params ++ [(ty, mode)] } fg
      (pid, fg2) = appendFreshNode OpParam 0 ty 0 [] (ArgParamSlot slot mode) fg1
      fg3  = case lookupRegion 0 fg2.regions of
               Just r0 => updateRegionT ({ params := r0.params ++ [pid] } r0) fg2
               Nothing => fg2
  in (pid, fg3)

public export
emitConstI64 : RegionId -> Integer -> FnGraph -> (UOpId, FnGraph)
emitConstI64 r val fg =
  appendFreshNode OpConst 0 (TInt W64 Signed) r [] (ArgConst (CBits W64 Signed (maskBits W64 val))) fg

public export
emitConstUnit : RegionId -> FnGraph -> (UOpId, FnGraph)
emitConstUnit r fg =
  appendFreshNode OpConst 0 TUnit r [] (ArgConst CUnit) fg

public export
emitFrameOp : RegionId -> Ty -> FrameKind -> Nat -> List UOpId -> Bool -> FnGraph -> (UOpId, FnGraph)
emitFrameOp r ty fk bytesOrOff srcs addStmt fg =
  let (nid, fg1) = appendFreshNode OpFrameOp nfFrameStack ty r srcs (ArgFrame fk bytesOrOff) fg
      fg2 = if not addStmt then fg1
            else case lookupRegion r fg1.regions of
              Just rn => updateRegionT ({ stmts := rn.stmts ++ [nid] } rn) fg1
              Nothing => fg1
  in (nid, fg2)

public export
emitSubI64 : RegionId -> UOpId -> Nat -> FnGraph -> (UOpId, FnGraph)
emitSubI64 r lhs imm fg =
  let (cId, fg1) = emitConstI64 r (cast imm) fg
  in appendFreshNode OpAlu 0 (TInt W64 Signed) r [lhs, cId] (ArgAlu AluSub) fg1

public export
emitFrameTailCall : RegionId -> List UOpId -> String -> FnGraph -> (UOpId, FnGraph)
emitFrameTailCall r args callee fg =
  appendFreshNode OpTailCall (nfMustTail .|. nfFrameStack) TUnit r args (ArgCall 0 callee) fg

public export
addFrameFnParamST : STFnArena s -> Ty -> OwnershipMode -> ST s UOpId
addFrameFnParamST arena ty mode = do
  ps <- readSTRef arena.paramsRef
  let slot = length ps
  writeSTRef arena.paramsRef (ps ++ [(ty, mode)])
  pid <- appendFreshNodeST arena OpParam 0 ty 0 [] (ArgParamSlot slot mode)
  mR0 <- lookupRegionST arena 0
  whenJustST mR0 (\r0 => putRegionST arena ({ params := r0.params ++ [pid] } r0))
  pure pid

public export
emitConstI64ST : STFnArena s -> RegionId -> Integer -> ST s UOpId
emitConstI64ST arena r val =
  appendFreshNodeST arena OpConst 0 (TInt W64 Signed) r [] (ArgConst (CBits W64 Signed (maskBits W64 val)))

public export
emitConstUnitST : STFnArena s -> RegionId -> ST s UOpId
emitConstUnitST arena r =
  appendFreshNodeST arena OpConst 0 TUnit r [] (ArgConst CUnit)

public export
emitFrameOpST : STFnArena s -> RegionId -> Ty -> FrameKind -> Nat -> List UOpId -> Bool -> ST s UOpId
emitFrameOpST arena r ty fk bytesOrOff srcs addStmt = do
  nid <- appendFreshNodeST arena OpFrameOp nfFrameStack ty r srcs (ArgFrame fk bytesOrOff)
  whenST addStmt $ do
    mRn <- lookupRegionST arena r
    whenJustST mRn (\rn => putRegionST arena ({ stmts := rn.stmts ++ [nid] } rn))
  pure nid

public export
emitSubI64ST : STFnArena s -> RegionId -> UOpId -> Nat -> ST s UOpId
emitSubI64ST arena r lhs imm = do
  cId <- emitConstI64ST arena r (cast imm)
  appendFreshNodeST arena OpAlu 0 (TInt W64 Signed) r [lhs, cId] (ArgAlu AluSub)

public export
emitFrameTailCallST : STFnArena s -> RegionId -> List UOpId -> String -> ST s UOpId
emitFrameTailCallST arena r args callee =
  appendFreshNodeST arena OpTailCall (nfMustTail .|. nfFrameStack) TUnit r args (ArgCall 0 callee)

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

public export
remapArgRgnST : STNatMap s RegionId -> ArgPayload -> ST s ArgPayload
remapArgRgnST rm (ArgRegion r)       = do r' <- lookupNatMapOr rm r r; pure (ArgRegion r')
remapArgRgnST rm (ArgJump r)         = do r' <- lookupNatMapOr rm r r; pure (ArgJump r')
remapArgRgnST rm (ArgSwitch arms d)  = do
  arms' <- mapListST (\(k, r) => do r' <- lookupNatMapOr rm r r; pure (k, r')) arms
  d'    <- lookupNatMapOr rm d d
  pure (ArgSwitch arms' d')
remapArgRgnST rm (ArgWait r c)       = do r' <- lookupNatMapOr rm r r; c' <- lookupNatMapOr rm c c; pure (ArgWait r' c')
remapArgRgnST rm (ArgLambda cid r)   = do r' <- lookupNatMapOr rm r r; pure (ArgLambda cid r')
remapArgRgnST rm (ArgMemoDelay f r)  = do r' <- lookupNatMapOr rm r r; pure (ArgMemoDelay f r')
remapArgRgnST rm (ArgArrayBuild k r) = do r' <- lookupNatMapOr rm r r; pure (ArgArrayBuild k r')
remapArgRgnST rm (ArgRange ax r)     = do r' <- lookupNatMapOr rm r r; pure (ArgRange ax r')
remapArgRgnST rm (ArgReduce op r)    = do r' <- lookupNatMapOr rm r r; pure (ArgReduce op r')
remapArgRgnST rm (ArgArrayUpdate r)  = do r' <- lookupNatMapOr rm r r; pure (ArgArrayUpdate r')
remapArgRgnST _  other               = pure other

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

buildMemberMap : List SccMember -> StrMap SccMember -> StrMap SccMember
buildMemberMap [] acc = acc
buildMemberMap (m :: ms) acc = buildMemberMap ms (smInsert m.origName m acc)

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
      descOfCurBS    <- computeDescRgnsST callerArena.rgnMap fg0.regions rCap rgnId
      tailRgnWL      <- newVisitWorklist rCap
      tailRgnsVec    <- newSTVec 8
      strictDescBS   <- newSTBitSet rCap
      clonedJoinBS   <- newSTBitSet rCap
      clonedJoinsVec <- newSTVec 4
      let enqRgn : RegionId -> ST s ()
          enqRgn tgt =
            whenST (tgt /= rgnId) $ do
              mTrn <- lookupRegionST callerArena tgt
              whenJustST mTrn (\trn => do
                added <- pushWorklist tailRgnWL tgt
                whenST added $ do
                  _ <- pushSTVec tailRgnsVec tgt
                  isD <- testBitST descOfCurBS tgt
                  ifST isD
                    (setBitST strictDescBS tgt)
                    (whenST (trn.kind == RgnJoin) $ do
                      setBitST clonedJoinBS tgt
                      _ <- pushSTVec clonedJoinsVec tgt
                      pure ()))
      forEachST (rn.term :: afterStmts) (\uid => do
        mNd <- lookupNodeST callerArena uid
        whenJustST mNd (\nd => forEachST (argRegions nd.arg) enqRgn))
      drainVisitOnce tailRgnWL (\tgt => do
        mTrn <- lookupRegionST callerArena tgt
        whenJustST mTrn (\trn =>
          forEachST (trn.term :: trn.stmts) (\uid => do
            mNd <- lookupNodeST callerArena uid
            whenJustST mNd (\nd => forEachST (argRegions nd.arg) enqRgn))))
      let tailRgnBS = visitedSet tailRgnWL

      -- 2. Pre-call defined nodes (`preBS`) & O(N + E) tail-defined pure DAG closure (`tailDefBS`)
      preBS <- newSTBitSet nCap
      forEachST beforeStmts (setBitST preBS)
      forEachST rn.params   (setBitST preBS)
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
                    TSum sid => appendFreshNodeST contArena OpConst 0 un.ty 0 [] (ArgConst (CAtom sid 0))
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
              isCj <- testBitST clonedJoinBS cr
              parR <- ifST isCj (pure (the RegionId 0)) $
                        case oR.parent of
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
            nid <- appendFreshNodeST contArena nd.op nd.flags nd.ty h nd.src nd.arg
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
            arg' <- remapArgRgnST rgnRemap nd.arg
            putNodeST contArena ({ src := src', arg := arg' } nd))))

      cjLen <- lenSTVec clonedJoinsVec
      joinStmtsVec <- newSTVec (max 4 cjLen)
      forRangeST 0 cjLen (\i => do
        mCr <- readSTVec clonedJoinsVec i
        whenJustST mCr (\cr => do
          mappedR <- lookupNatMapOr rgnRemap cr 0
          jid <- appendFreshNodeST contArena OpJoin 0 TUnit 0 [] (ArgRegion mappedR)
          _ <- pushSTVec joinStmtsVec jid
          pure ()))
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
      let isDeadJoinST : UOpNode -> ST s Bool
          isDeadJoinST sn = case (sn.op, sn.arg) of
            (OpJoin, ArgRegion jr) => testBitST strictDescBS jr
            _                      => pure False
      kept0 <- filterListST (\sid => do
        mSn <- lookupNodeST callerArena sid
        case mSn of
          Just sn => do dj <- isDeadJoinST sn; pure (not dj)
          Nothing => pure True) beforeStmts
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
          ic <- appendFreshNodeST callerArena OpConst 0 iTy rgnId [] (ArgConst iCv)
          pure (ic :: callArgs)
      tcId <- emitFrameTailCallST callerArena rgnId tailArgs calleeMem.frName
      putRegionST callerArena ({ stmts := keptFinal, term := tcId } rn)
      forEachBitST strictDescBS (deleteRegionST callerArena)
      forEachST fg0.nodes (\nd => do
        dj <- isDeadJoinST nd
        ifST dj
          (deleteNodeST callerArena nd.nodeId)
          (do inTd <- testBitST tailDefBS nd.nodeId
              whenST inTd $ do
                inTr <- testBitST tailRgnBS nd.home
                inSd <- testBitST strictDescBS nd.home
                unlessST (inTr && not inSd) (deleteNodeST callerArena nd.nodeId)))
      callerUpdated <- freezeFnArenaST callerArena
      pure (Just (MkSplitResult callerUpdated contFg contRec callRetTy))

public export
splitOneCyclicCallSite : Nat -> Nat -> Nat -> List SccMember -> LayoutTable -> FnGraph ->
                         Maybe SplitResult
splitOneCyclicCallSite sccId nextTag newContFnIdx members layouts fg0 =
  let memMap = buildMemberMap members smEmpty
  in runST (\s => splitOneCyclicCallSiteST {s} sccId nextTag newContFnIdx memMap layouts fg0)
