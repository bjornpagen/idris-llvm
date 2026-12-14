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
import UOp.Pass.InlineGraph
import UOp.Pass.Layout
import UOp.Pass.STTables
import UOp.Pass.StaticPromote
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

-- A singleton is reconstructible. An empty sum has no atom, so preserve
-- its SSA byte when spilling and restoring a continuation.
frameSizeAlign : LayoutTable -> Ty -> SizeAlign
frameSizeAlign layouts = sizeAlignUsing (\sid => case findSum sid layouts of
  Just si => if isNil si.ctors then MkSizeAlign 1 A1 else sumReprSizeAlign si.repr
  Nothing => MkSizeAlign wordBytes A8)

public export
frameSize : LayoutTable -> Ty -> Nat
frameSize layouts t = (frameSizeAlign layouts t).byteSize

-- The source identifies the captured SSA value, or the result position
-- in a sentinel. Storage width and alignment are needed only for the proof.
record Spill (0 table : LayoutTable) where
  constructor Save
  source : UOpId
  offset : Nat
  ty : Ty
  0 aligned : MultipleOf (alignBytes (frameSizeAlign table ty).align) offset

0 physical : {0 table : LayoutTable} -> Spill table -> FieldSlot
physical (Save u off t aligned) =
  MkFieldSlot u off (frameSize table t) (frameSizeAlign table t).align
              (isHeapDmpPtrWithReprs (\sid => map (.repr) (findSum sid table)) t) t aligned

-- Only the packer can build a frame. The tag starts after every slot
-- and occupies exactly the last word.
export
record FrameLayout (0 table : LayoutTable) (0 cursor : Nat) where
  constructor PackedFrame
  tagOff : Nat
  saved : List (Spill table)
  0 tagAligned : Aligned8 tagOff
  0 valid : SlotsValid cursor tagOff (map (UOp.Pass.FrameTransform.physical {table}) saved)

export
frameBytes : FrameLayout table 0 -> Nat
frameBytes f = f.tagOff + kWordBytes

export
tagOffset : FrameLayout table 0 -> Nat
tagOffset f = f.tagOff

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
  0 originLayouts : LayoutTable
  frame      : FrameLayout originLayouts 0
  contName   : String
  contFnIdx  : Nat

-- Frame-stack IR builder helpers (O(1) STFnArena)

public export
addFrameFnParamST : STFnArena s -> Ty -> OwnershipMode -> ST s UOpId
addFrameFnParamST arena ty mode = do
  ps <- readSTRef arena.paramsRef
  let slot = length ps
  writeSTRef arena.paramsRef (ps ++ [(ty, mode)])
  pid <- appendFreshParamST arena ty 0 slot mode
  mR0 <- lookupRegionST arena 0
  whenJustST mR0 (\r0 => putRegionST arena ({ params := r0.params ++ [pid] } r0))
  pure pid

public export
emitConstI64ST : STFnArena s -> RegionId -> Integer -> ST s UOpId
emitConstI64ST arena r val =
  appendFreshPureST arena 0 (TInt W64 Signed) r [] (InstConst (CBits W64 Signed (maskBits W64 val)))

public export
emitConstUnitST : STFnArena s -> RegionId -> ST s UOpId
emitConstUnitST arena r =
  appendFreshPureST arena 0 TUnit r [] (InstConst CUnit)

public export
emitFrameOpST : STFnArena s -> RegionId -> Ty -> FrameKind -> Nat -> List UOpId -> Bool -> ST s UOpId
emitFrameOpST arena r ty fk bytesOrOff srcs addStmt = do
  nid <- appendFreshStmtST arena nfFrameStack ty r srcs (InstFrameOp fk bytesOrOff)
  whenST addStmt $ do
    mRn <- lookupRegionST arena r
    whenJustST mRn (\rn => putRegionST arena ({ stmts := rn.stmts ++ [nid] } rn))
  pure nid

public export
emitSubI64ST : STFnArena s -> RegionId -> UOpId -> Nat -> ST s UOpId
emitSubI64ST arena r lhs imm = do
  cId <- emitConstI64ST arena r (cast imm)
  appendFreshPureST arena 0 (TInt W64 Signed) r [lhs, cId] (InstAlu AluSub)

public export
emitFrameTailCallST : STFnArena s -> RegionId -> List UOpId -> String -> ST s UOpId
emitFrameTailCallST arena r args callee =
  appendFreshTermST arena (nfMustTail .|. nfFrameStack) TUnit r args (InstTailCall 0 callee)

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

record CapMeta (0 table : LayoutTable) where
  constructor MkCapMeta
  capUid : UOpId
  capTy  : Ty
  capSA  : SizeAlign
  0 exact : capSA = frameSizeAlign table capTy

insertCapMetaDesc : CapMeta table -> List (CapMeta table) -> List (CapMeta table)
insertCapMetaDesc c [] = [c]
insertCapMetaDesc c (x :: xs) =
  if alignBytes c.capSA.align >= alignBytes x.capSA.align
    then c :: x :: xs
    else x :: insertCapMetaDesc c xs

sortCapMetasDesc : List (CapMeta table) -> List (CapMeta table)
sortCapMetasDesc [] = []
sortCapMetasDesc (c :: cs) = insertCapMetaDesc c (sortCapMetasDesc cs)

prepend : {0 table : LayoutTable} -> (0 cur : Nat) -> (m : CapMeta table) ->
          (off : Nat) -> (0 after : LTE cur off) ->
          (0 aligned : MultipleOf (alignBytes m.capSA.align) off) ->
          FrameLayout table (off + m.capSA.byteSize) -> FrameLayout table cur
prepend cur (MkCapMeta u t _ Refl) off after aligned (PackedFrame end fields tagAligned valid) =
  PackedFrame end (Save u off t aligned :: fields) tagAligned (SVCons after valid)

packCapMetas : List (CapMeta table) -> (cur : Nat) ->
               (FrameLayout table cur, List (UOpId, Ty))
packCapMetas [] cur =
  (PackedFrame (alignUp cur A8) [] (alignUpAligned cur A8) (SVNil (alignUpGe cur A8)), [])
packCapMetas (c :: cs) cur =
  if c.capSA.byteSize == 0
    then let (frame, empty) = packCapMetas cs cur in (frame, (c.capUid, c.capTy) :: empty)
    else add (alignUp cur c.capSA.align) (alignUpGe cur c.capSA.align) (alignUpAligned cur c.capSA.align)
  where
    add : (off : Nat) -> (0 after : LTE cur off) ->
          (0 aligned : MultipleOf (alignBytes c.capSA.align) off) ->
          (FrameLayout table cur, List (UOpId, Ty))
    add off after aligned =
      let (frame, empty) = packCapMetas cs (off + c.capSA.byteSize)
      in (prepend cur c off after aligned frame, empty)

export
sentinel : (table : LayoutTable) -> Ty -> FrameLayout table 0
sentinel table t = fst (packCapMetas [MkCapMeta 0 t (frameSizeAlign table t) Refl] 0)

export
emitEmptyST : STFnArena s -> Ty -> ST s UOpId
emitEmptyST arena (TSum sid) = appendFreshPureST arena 0 (TSum sid) 0 [] (InstConst (CAtom sid 0))
emitEmptyST arena _ = emitConstUnitST arena 0

export
restoreCapturesST : STFnArena s -> RegionId -> UOpId -> FrameLayout table 0 -> ST s (List UOpId)
restoreCapturesST arena arm base frame = do
  args <- newSTVec (length frame.saved)
  forEachST frame.saved (\slot => do
    v <- emitFrameOpST arena arm slot.ty FrameFieldLoad slot.offset [base] True
    _ <- pushSTVec args v
    pure ())
  toListSTVec args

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
                           ST s (Either String (Maybe SplitResult))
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
    Nothing => pure (Right Nothing)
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
            whenJustST mNd (\nd => forEachST (nodeRefRegions nd) enqRgn)
      forEachST (rn.term :: afterStmts) visit
      drainVisitOnce tailRgnWL (\tgt => do
        mTrn <- lookupRegionST callerArena tgt
        whenJustST mTrn (\trn => forEachST (trn.term :: trn.stmts) visit))
      let tailRgnBS = visitedSet tailRgnWL

      -- 2. Pre-call defined nodes (`preBS`) & O(N + E) tail-defined pure DAG closure (`tailDefBS`)
      preBS <- newSTBitSet nCap
      forEachST beforeStmts (setBitST preBS)
      forEachST rn.params   (setBitST preBS)
      -- The enclosing lexical scopes become the continuation root.
      rgnRemap <- newSTNatMap rCap
      insertNatMap rgnRemap rgnId 0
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
                insertNatMap rgnRemap p 0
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
                ifST (isImmortalVal sn)
                  (setBitST constBS u)
                  (do seen <- testBitST capBS u
                      unlessST seen $ do
                        setBitST capBS u
                        _ <- pushSTVec capsVec u
                        pure ()))))

      -- A suspended caller can only pass dynamic values in frame slots.
      -- Rebuild the entire closed constant expression at the continuation root.
      spines <- readSTRef outerSpines
      statics <- staticDependencies (lookupNodeST callerArena) constBS (concat spines)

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
              whenST (frameSize layouts un.ty > 0 && isCheapRematOp un) $ do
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

      capMetaRev <- newSTRef (the (List (CapMeta layouts)) [])
      forRangeST 0 capsLen (\i => do
        mU <- readSTVec capsVec i
        whenJustST mU (\u => do
          stillCap <- testBitST capBS u
          whenST stillCap $ do
            mUn <- lookupNodeST callerArena u
            whenJustST mUn (\un =>
              modifySTRef capMetaRev (MkCapMeta u un.ty (frameSizeAlign layouts un.ty) Refl ::))))
      rawMetas <- readSTRef capMetaRev
      let sortedMetas = sortCapMetasDesc (reverse rawMetas)
      let (frame, unitCaps) = packCapMetas sortedMetas 0
      let contName   = "__idr_cont_s" ++ show sccId ++ "_k" ++ show nextTag

      -- 4. Build continuation `FnGraph` (`contArena`) in O(N + R + E)
      contArena <- newEmptyFnArenaST contName TUnit (nCap + 8) (rCap + 2)
      nodeRemap <- newSTNatMap nCap
      forEachST frame.saved (\slot => do
        p <- addFrameFnParamST contArena slot.ty Owned
        insertNatMap nodeRemap slot.source p)
      callParam <- addFrameFnParamST contArena callRetTy Owned
      insertNatMap nodeRemap callId callParam
      forEachST unitCaps (\(u, t) => do
        cNew <- emitEmptyST contArena t
        insertNatMap nodeRemap u cNew)

      -- Reserve the entire destination namespace before resolving forward
      -- edges. No partially relocated node or region enters the new graph.
      let failed : String -> ST s (Either String (Maybe SplitResult))
          failed why = pure (Left (fg0.fnName ++ " at v" ++ show callId ++ " -> " ++ contName ++ ": " ++ why))
      regionIds <- toListSTVec tailRgnsVec
      Just regions <- mapStrictST (lookupRegionST callerArena) regionIds
        | Nothing => failed "missing reachable region"
      baseR <- readSTRef contArena.nextRgn
      forEachST (zip regionIds [baseR .. baseR + length regionIds])
        (\(old, new) => insertNatMap rgnRemap old new)

      -- Join declarations travel in lexical order. A jump reaches its
      -- target without acquiring ownership of the declaration.
      joins <- newSTVec 4
      forEachST spines (\ss => forEachST ss (\u => do
        Just nd <- lookupNodeST callerArena u | Nothing => pure ()
        let InstJoin jr = nd.instr | _ => pure ()
        needed <- testBitST tailRgnBS jr
        whenST needed $ do
          _ <- pushSTVec joins nd
          pure ()))
      imported <- toListSTVec joins
      tail <- filterListST (\nd => do
        inTd <- testBitST tailDefBS nd.nodeId
        inCs <- testBitST constBS nd.nodeId
        inRm <- testBitST rematBS nd.nodeId
        pure (nd.nodeId /= callId && (inTd || (inCs && nd.op == OpConst) || inRm))) fg0.nodes
      let body = statics ++ tail ++ imported
      forEachST body (\nd => do
        nid <- allocFreshNodeIdST contArena
        insertNatMap nodeRemap nd.nodeId nid)
      Just code <- mapStrictST (relocateNodeST nodeRemap rgnRemap) body
        | Nothing => failed "incomplete node, source or instruction relocation"
      Just children <- mapStrictST (relocateRegionST nodeRemap rgnRemap) regions
        | Nothing => failed "incomplete region, parent or statement relocation"
      let spine = map (.nodeId) (statics ++ imported) ++ afterStmts
      Just stmts <- mapStrictST (lookupNatMap nodeRemap) spine
        | Nothing => failed "unmapped root statement"
      Just term <- lookupNatMap nodeRemap rn.term | Nothing => failed "unmapped root terminator"
      Just root <- lookupRegionST contArena 0 | Nothing => failed "missing continuation root"
      forEachST code (putNodeST contArena)
      forEachST children (putRegionST contArena)
      putRegionST contArena ({ stmts := stmts, term := term } root)
      contFg <- freezeFnArenaST contArena
      let contRec = MkContRec nextTag callRetTy layouts frame contName newContFnIdx

      -- 5. Rewrite caller (`callerArena`): push frame, store captures + tag, tail-call `__fr`, prune dead joins & tail
      -- The caller loses the suffix and every join declared in this
      -- region, including unused siblings. Follow ownership edges only.
      -- An outer join reached by a jump remains in the caller.
      removed <- newVisitWorklist rCap
      let removeOwned : UOpId -> ST s ()
          removeOwned u = do
            mNd <- lookupNodeST callerArena u
            whenJustST mNd (\nd => pushAllWorklist removed (childRegionsOfNode nd))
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
      fpId <- emitFrameOpST callerArena rgnId (TInt W64 Signed) FramePush (frameBytes frame) [] False
      storeIdsVec <- newSTVec (max 4 (length frame.saved))
      forEachST frame.saved (\slot => do
        stId <- emitFrameOpST callerArena rgnId TUnit FrameFieldStore slot.offset [fpId, slot.source] False
        _ <- pushSTVec storeIdsVec stId
        pure ())
      storeIds <- toListSTVec storeIdsVec
      tagC  <- emitConstI64ST callerArena rgnId (cast nextTag)
      tagSt <- emitFrameOpST callerArena rgnId TUnit FrameFieldStore frame.tagOff [fpId, tagC] False
      let keptFinal = kept0 ++ (fpId :: storeIds ++ [tagSt])
      tailArgs <- case calleeMem.loopInit of
        Nothing => pure callArgs
        Just (iTy, iCv) => do
          ic <- appendFreshPureST callerArena 0 iTy rgnId [] (InstConst iCv)
          pure (ic :: callArgs)
      tcId <- emitFrameTailCallST callerArena rgnId tailArgs calleeMem.frName
      putRegionST callerArena ({ stmts := keptFinal, term := tcId } rn)
      forEachST fg0.nodes (\nd => do
        gone <- testBitST (visitedSet removed) nd.home
        inTd <- testBitST tailDefBS nd.nodeId
        inTr <- testBitST tailRgnBS nd.home
        whenST (gone || (inTd && not inTr)) (deleteNodeST callerArena nd.nodeId))
      callerUpdated <- freezeFnArenaST callerArena
      pure (Right (Just (MkSplitResult callerUpdated contFg contRec callRetTy)))
