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
import UOp.Pass.Borrow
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
  mode : OwnershipMode
  0 aligned : MultipleOf (alignBytes (frameSizeAlign table ty).align) offset

0 physical : {0 table : LayoutTable} -> Spill table -> FieldSlot
physical (Save u off t _ aligned) =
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

frameBytes : FrameLayout table 0 -> Nat
frameBytes f = f.tagOff + kWordBytes

-- Intern one sentinel layout per return type. The wrapper and its
-- dispatcher's sentinel arm receive the very same packed frame.
export
record ResultFrame where
  constructor ResultSlot
  resultTy : Ty
  0 resultTable : LayoutTable
  retLayout : FrameLayout resultTable 0

export
resultType : ResultFrame -> Ty
resultType = resultTy

-- Frame-cycle SCC metadata & continuation records

public export
record SccMember where
  constructor MkSccMember
  fnIdx      : Nat
  origName   : String
  frName     : String
  origParams : List (Ty, OwnershipMode)
  result     : ResultFrame
  index      : Nat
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

-- A fresh root receives its complete binder once. Operand ordinals and
-- the function signature both follow from this same ordered vector.
export
bindFrameArgsST : STFnArena s -> List (Ty, OwnershipMode) -> ST s (List UOpId)
bindFrameArgsST arena specs = do
  args <- mapListST (uncurry (freshArgST arena)) specs
  putRegionST arena (MkRegionNode 0 Nothing RgnFnBody args [] [] 0)
  pure (map argId args)

emitConstI64ST : STFnArena s -> RegionId -> Integer -> ST s UOpId
emitConstI64ST arena r val =
  appendFreshPureST arena 0 (TInt W64 Signed) r [] (InstConst (CBits W64 Signed (maskBits W64 val)))

public export
emitConstUnitST : STFnArena s -> RegionId -> ST s UOpId
emitConstUnitST arena r =
  appendFreshPureST arena 0 TUnit r [] (InstConst CUnit)

emitFrameOpST : STFnArena s -> RegionId -> Ty -> FrameKind -> Nat -> List UOpId -> ST s UOpId
emitFrameOpST arena r ty fk bytesOrOff srcs =
  appendFreshStmtST arena nfFrameStack ty r srcs (InstFrameOp fk bytesOrOff)

setSpineST : STFnArena s -> RegionId -> List UOpId -> ST s ()
setSpineST arena r ids = do
  Just rn <- lookupRegionST arena r | Nothing => pure ()
  putRegionST arena ({ stmts := ids } rn)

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
  else case nd.instr of
    InstWhere => True
    InstCast cop =>
      cop == CastZExt || cop == CastSExt || cop == CastTrunc || cop == CastBitcast
    InstAlu aop =>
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
  capMode : OwnershipMode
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
prepend cur (MkCapMeta u t mode _ Refl) off after aligned (PackedFrame end fields tagAligned valid) =
  PackedFrame end (Save u off t mode aligned :: fields) tagAligned (SVCons after valid)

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
sentinel : LayoutTable -> Ty -> ResultFrame
sentinel table t =
  ResultSlot t table (fst (packCapMetas [MkCapMeta 0 t Owned (frameSizeAlign table t) Refl] 0))

emitEmptyST : STFnArena s -> Ty -> ST s UOpId
emitEmptyST arena (TSum sid) = appendFreshPureST arena 0 (TSum sid) 0 [] (InstConst (CAtom sid 0))
emitEmptyST arena _ = emitConstUnitST arena 0

-- The sentinel belongs to the entry wrapper until its callee returns.
-- A zero-sized result has neither a physical read nor a physical store.
export
callWorkerST : STFnArena s -> SccMember -> List UOpId -> ST s UOpId
callWorkerST arena m args = do
  let sent = m.result.retLayout
  let bytes = frameBytes sent
  base <- emitFrameOpST arena 0 (TInt W64 Signed) FramePush bytes []
  zero <- emitConstI64ST arena 0 0
  mark <- emitFrameOpST arena 0 TUnit FrameFieldStore sent.tagOff [base,zero]
  call <- appendFreshStmtST arena nfFrameStack TUnit 0 args (InstCall 0 m.frName)
  (result, loads) <- case sent.saved of
    [] => do v <- emitEmptyST arena m.result.resultTy; pure (v, [])
    slot :: _ => do
      v <- emitFrameOpST arena 0 slot.ty FrameFieldLoad slot.offset [base]
      pure (v, [v])
  pop <- emitFrameOpST arena 0 TUnit FramePop bytes []
  setSpineST arena 0 (base :: mark :: call :: loads ++ [pop])
  pure result

-- No numeric cursor crosses a call, push or pop. Each dispatch starts at
-- the fresh one-past-top and chooses a single layout by its last word.
export
record DispatchTop where
  constructor AtTop
  cursor : UOpId
  tag : UOpId

export
dispatchTag : DispatchTop -> UOpId
dispatchTag = tag

export
beginDispatchST : STFnArena s -> ST s DispatchTop
beginDispatchST arena = do
  top <- emitFrameOpST arena 0 (TInt W64 Signed) FrameTop 0 []
  ptr <- emitSubI64ST arena 0 top kWordBytes
  tag <- emitFrameOpST arena 0 (TInt W64 Signed) FrameFieldLoad 0 [ptr]
  setSpineST arena 0 [top,tag]
  pure (AtTop top tag)

export
storeResultST : STFnArena s -> RegionId -> DispatchTop -> ResultFrame -> UOpId -> ST s ()
storeResultST arena arm top sent value = case sent.retLayout.saved of
  [] => pure ()
  slot :: _ => do
    base <- emitSubI64ST arena arm top.cursor (frameBytes sent.retLayout)
    store <- emitFrameOpST arena arm TUnit FrameFieldStore slot.offset [base,value]
    setSpineST arena arm [store]

-- A pinned actual must be read from a borrowed spill of this activation.
-- Only the dispatcher owning that arm may use this witness.
export
data Restored : Type where
  FromSlot : (load : UOpId) -> (0 field : Spill layout) ->
             (0 loan : field.mode = Borrow) -> Restored

restoredId : Restored -> UOpId
restoredId (FromSlot load _ _) = load

restorePin : (slot : Spill layout) -> UOpId -> Maybe Restored
restorePin (Save src off ty Borrow aligned) load =
  Just (FromSlot load (Save src off ty Borrow aligned) Refl)
restorePin _ _ = Nothing

export
restoreCapturesST : STFnArena s -> RegionId -> DispatchTop -> ContRec -> ST s (List UOpId, List Restored)
restoreCapturesST arena arm top cont = do
  let frame = cont.frame
  let bytes = frameBytes frame
  base <- emitSubI64ST arena arm top.cursor bytes
  loans <- newSTRef []
  args <- mapListST (\slot => do
    v <- emitFrameOpST arena arm slot.ty FrameFieldLoad slot.offset [base]
    whenJustST (restorePin slot v) (\pin => modifySTRef loans (pin ::))
    pure v) frame.saved
  pop <- emitFrameOpST arena arm TUnit FramePop bytes []
  setSpineST arena arm (args ++ [pop])
  pure (args, !(readSTRef loans))

-- A suspension pins its saved values only across the tail entering the
-- child. After the pop, only externally backed slots remain loans. Neither
-- grant is an ownership credit and neither extends to any other transfer.
export
record FrameGrant where
  constructor HeldAt
  terminal : UOpId
  roots : List UOpId

export
resumeAt : UOpId -> List Restored -> List FrameGrant -> List FrameGrant
resumeAt _ [] grants = grants
resumeAt u pins grants = HeldAt u (map restoredId pins) :: grants

export
heldAt : List FrameGrant -> UOpNode -> UOpId -> Bool
heldAt [] = \_, _ => False
heldAt grants =
  let index = denseFromKeyed terminal grants
  in \n => case denseLookup n.nodeId index of
    Just grant => \u => elem u grant.roots
    Nothing => const False

-- A shared join can be retained in the caller and copied into the
-- continuation. Relocate the grant with exactly the same substitution as
-- its frame stores and tail. A partial substitution cannot create a right.
copyGrantST : STNatMap s UOpId -> FrameGrant -> ST s (Maybe FrameGrant)
copyGrantST names grant = do
  Just term <- lookupNatMap names grant.terminal | Nothing => pure Nothing
  Just roots <- mapStrictST (lookupNatMap names) grant.roots | Nothing => pure Nothing
  pure (Just (HeldAt term roots))

public export
record Fragment where
  constructor Built
  graph : FnGraph
  loans : List FrameGrant

-- Split ONE cyclic non-tail `OpCall` in `fg0` into a frame-stack push + tailcall + continuation fn

public export
record SplitResult where
  constructor MkSplitResult
  updatedCaller : Fragment
  newContFn     : Fragment
  newContRec    : ContRec

public export
splitOneCyclicCallSiteST : Nat -> Nat -> Nat -> StrMap SccMember -> LayoutTable -> Fragment -> (UOpId -> Bool) ->
                           ST s (Either String (Maybe SplitResult))
splitOneCyclicCallSiteST sccId nextTag newContFnIdx memMap layouts (Built fg0 grants) pinned = do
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
              case nd.instr of
                InstCall _ nm =>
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
      let (before, after) = splitAtStatement foundSi rn
      let afterStmts = after.stmts
      let beforeStmts = before.stmts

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
      forEachST after.decls (enqRgn . snd)
      forEachST (rn.term :: afterStmts) visit
      drainVisitOnce tailRgnWL (\tgt => do
        mTrn <- lookupRegionST callerArena tgt
        whenJustST mTrn (\trn => do
          forEachST trn.decls (enqRgn . snd)
          forEachST (trn.term :: trn.stmts) visit))
      let tailRgnBS = visitedSet tailRgnWL

      -- 2. Pre-call defined nodes (`preBS`) & O(N + E) tail-defined pure DAG closure (`tailDefBS`)
      preBS <- newSTBitSet nCap
      forEachST beforeStmts (setBitST preBS)
      forEachST rn.params   (setBitST preBS)
      -- The enclosing lexical scopes become the continuation root.
      rgnRemap <- newSTNatMap rCap
      insertNatMap rgnRemap rgnId (the RegionId 0)
      outerSpines <- newSTRef [before]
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
                modifySTRef outerSpines (arn ::)
                writeSTRef ancRef arn.parent
                pure True

      pureUsers <- newSTNatMap nCap
      forEachST fg0.nodes (\nd =>
        whenST (opRole nd.op == RolePure && nd.op /= OpConst) $ do
          isPre <- testBitST preBS nd.nodeId
          unlessST isPre (forEachST nd.src (\s => consNatMap pureUsers s nd.nodeId)))

      tailDefWL <- newVisitWorklist nCap
      _ <- pushWorklist tailDefWL callId
      _ <- pushWorklist tailDefWL rn.term
      pushAllWorklist tailDefWL afterStmts
      regionIds <- toListSTVec tailRgnsVec
      Just regions <- mapStrictST (lookupRegionST callerArena) regionIds
        | Nothing => pure (Left (fg0.fnName ++ ": missing reachable region"))
      forEachST regions (\r => pushAllWorklist tailDefWL r.params)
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
              ifST (maybe False isImmortalVal mSn)
                (setBitST constBS u)
                (do seen <- testBitST capBS u
                    unlessST seen $ do
                      setBitST capBS u
                      _ <- pushSTVec capsVec u
                      pure ())))

      -- A suspended caller can only pass dynamic values in frame slots.
      -- Rebuild the entire closed constant expression at the continuation root.
      spines <- readSTRef outerSpines
      statics <- staticDependencies (lookupNodeST callerArena) constBS (concatMap (.stmts) spines)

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
                      let isC = case mSn of Just sn => sn.op == OpConst && isImmortalVal sn; Nothing => False
                      unlessST isC (writeSTRef allOkRef False))
                allOk <- readSTRef allOkRef
                whenST allOk $ do
                  clearBitST capBS u
                  setBitST rematBS u
                  forEachST un.src (\srcU => do
                    mSn <- lookupNodeST callerArena srcU
                    whenJustST mSn (\sn => whenST (sn.op == OpConst && isImmortalVal sn) (setBitST constBS srcU))))))

      capMetaRev <- newSTRef (the (List (CapMeta layouts)) [])
      forRangeST 0 capsLen (\i => do
        mU <- readSTVec capsVec i
        whenJustST mU (\u => do
          stillCap <- testBitST capBS u
          whenST stillCap $ do
            ty <- lookupValueTyST callerArena.nodeMap callerArena.argMap u
            whenJustST ty (\t => do
              let mode = if isTrackedLayoutTy t layouts && pinned u then Borrow else Owned
              modifySTRef capMetaRev (MkCapMeta u t mode (frameSizeAlign layouts t) Refl ::))))
      rawMetas <- readSTRef capMetaRev
      let sortedMetas = sortCapMetasDesc (reverse rawMetas)
      let (frame, unitCaps) = packCapMetas sortedMetas 0
      let contName   = "__idr_cont_s" ++ show sccId ++ "_k" ++ show nextTag

      -- 4. Build continuation `FnGraph` (`contArena`) in O(N + R + E)
      contArena <- newEmptyFnArenaST contName TUnit (nCap + 8) (rCap + 2)
      nodeRemap <- newSTNatMap nCap
      let captured = map (\slot => (slot.ty, slot.mode)) frame.saved
      actuals <- bindFrameArgsST contArena (captured ++ [(callRetTy, Owned)])
      forEachST (zip (map (.source) frame.saved ++ [callId]) actuals)
        (uncurry (insertNatMap nodeRemap))
      forEachST unitCaps (\(u, t) => do
        cNew <- emitEmptyST contArena t
        insertNatMap nodeRemap u cNew)

      -- Reserve the entire destination namespace before resolving forward
      -- edges. No partially relocated node or region enters the new graph.
      let failed : String -> ST s (Either String (Maybe SplitResult))
          failed why = pure (Left (fg0.fnName ++ " at v" ++ show callId ++ " -> " ++ contName ++ ": " ++ why))
      baseR <- readSTRef contArena.nextRgn
      forEachST (zip regionIds [baseR .. baseR + length regionIds])
        (\(old, new) => insertNatMap rgnRemap old new)
      forEachST regions (\r => forEachST r.args (\a => do
        fresh <- allocFreshNodeIdST contArena
        insertNatMap nodeRemap a.argId fresh))

      -- Join declarations travel in lexical order. A jump reaches its
      -- target without acquiring ownership of the declaration.
      imports <- filterListST (testBitST tailRgnBS . snd) (concatMap (.decls) spines)
      Just imported <- mapStrictST (lookupNatMap rgnRemap . snd) imports
        | Nothing => failed "missing lexical binding"
      tail <- filterListST (\nd => do
        inTd <- testBitST tailDefBS nd.nodeId
        inCs <- testBitST constBS nd.nodeId
        inRm <- testBitST rematBS nd.nodeId
        pure (nd.nodeId /= callId && (inTd || (inCs && nd.op == OpConst) || inRm))) fg0.nodes
      let body = statics ++ tail
      forEachST body (\nd => do
        nid <- allocFreshNodeIdST contArena
        insertNatMap nodeRemap nd.nodeId nid)
      Just code <- mapStrictST (relocateNodeST nodeRemap rgnRemap) body
        | Nothing => failed "incomplete node, source or instruction relocation"
      Just children <- mapStrictST (relocateRegionST nodeRemap rgnRemap) regions
        | Nothing => failed "incomplete region, parent or statement relocation"
      Just stmts <- mapStrictST (lookupNatMap nodeRemap . (.nodeId)) statics
        | Nothing => failed "unmapped root statement"
      Just suffix <- relocateRegionST nodeRemap rgnRemap ({ args := [], parent := Nothing } after)
        | Nothing => failed "incomplete continuation spine"
      moved <- filterListST (containsNatMap nodeRemap . terminal) grants
      Just copied <- mapStrictST (copyGrantST nodeRemap) moved
        | Nothing => failed "incomplete frame loan relocation"
      Just root <- lookupRegionST contArena 0 | Nothing => failed "missing continuation root"
      forEachST code (putNodeST contArena)
      forEachST children (putRegionST contArena)
      let start = { stmts := stmts, decls := map (\label => (length stmts, label)) imported } root
      putRegionST contArena (appendRegion start suffix)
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
      pushAllWorklist removed (map snd rn.decls)
      drainVisitOnce removed (\rid => do
        mR <- lookupRegionST callerArena rid
        whenJustST mR (\r => do
          pushAllWorklist removed (map snd r.decls)
          forEachST (r.term :: r.stmts) removeOwned)
        deleteRegionST callerArena rid)
      fpId <- emitFrameOpST callerArena rgnId (TInt W64 Signed) FramePush (frameBytes frame) []
      storeIds <- mapListST (\slot =>
        emitFrameOpST callerArena rgnId TUnit FrameFieldStore slot.offset [fpId, slot.source]) frame.saved
      tagC  <- emitConstI64ST callerArena rgnId (cast nextTag)
      tagSt <- emitFrameOpST callerArena rgnId TUnit FrameFieldStore frame.tagOff [fpId, tagC]
      let keptFinal = beforeStmts ++ (fpId :: storeIds ++ [tagSt])
      tailArgs <- case calleeMem.loopInit of
        Nothing => pure callArgs
        Just (iTy, iCv) => do
          ic <- appendFreshPureST callerArena 0 iTy rgnId [] (InstConst iCv)
          pure (ic :: callArgs)
      tcId <- emitFrameTailCallST callerArena rgnId tailArgs calleeMem.frName
      putRegionST callerArena ({ decls := [], stmts := keptFinal, term := tcId } rn)
      forEachST fg0.nodes (\nd => do
        gone <- testBitST (visitedSet removed) nd.home
        inTd <- testBitST tailDefBS nd.nodeId
        inTr <- testBitST tailRgnBS nd.home
        whenST (gone || (inTd && not inTr)) (deleteNodeST callerArena nd.nodeId))
      callerUpdated <- freezeFnArenaST callerArena
      kept <- filterListST (containsNatMap callerArena.nodeMap . terminal) grants
      let suspended = if any ((== UOp.ExtSym.Borrow) . snd) calleeMem.origParams && not (null frame.saved)
                         then HeldAt tcId (map (.source) frame.saved) :: kept
                         else kept
      pure (Right (Just (MkSplitResult (Built callerUpdated suspended) (Built contFg copied) contRec)))
