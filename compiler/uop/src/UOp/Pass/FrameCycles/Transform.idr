-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Contiguous LIFO frame layout, capture binding and IR builders.
module UOp.Pass.FrameCycles.Transform

import Data.List
import Data.Maybe
import Data.Nat
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types
import UOp.Pass.Inline.Graph
import UOp.Pass.Layout
import UOp.Pass.Destination
import UOp.Pass.ExpandReuse
import UOp.Pass.STTables
import UOp.Pass.Tail.Loop

%hide Prelude.(>>)
%default total

||| A static cell is a closed constant expression. Traverse a cut's lexical
||| prefix backwards to close the needed set over its fields. The returned
||| cells run in definition order, with their literals marked in needed.
export
staticDependencies : (UOpId -> ST s (Maybe UOpNode)) -> STSet UOpId s -> List UOpId -> ST s (List UOpNode)
staticDependencies nodeAt needed spine = do
  cells <- newSTRef []
  forEachST (reverse spine) (\u => do
    True <- testBitST needed u | False => pure ()
    Just n <- nodeAt u | Nothing => pure ()
    whenST (n.op == OpCon && isImmortalVal n) $ do
      forEachST n.src (setBitST needed)
      modifySTRef cells (n ::))
  readSTRef cells

-- Only a nullary singleton can be reconstructed by CAtom. The empty
-- type and products of Unit keep their SSA byte across a suspension.
frameSizeAlign : LayoutTable -> Ty -> SizeAlign
frameSizeAlign layouts = sizeAlignUsing (\sid => case findSum sid layouts of
  Just si => case (si.repr, si.ctors) of
    (SLZeroWord, [MkCtorLayout _ (CRAtomZero [])]) => MkSizeAlign 0 A1
    (SLZeroWord, _) => MkSizeAlign 1 A1
    _ => sumReprSizeAlign si.repr
  Nothing => MkSizeAlign wordBytes A8)

frameSize : LayoutTable -> Ty -> Nat
frameSize layouts t = (frameSizeAlign layouts t).byteSize

-- Via names the backing sources in this activation's original namespace.
-- Held is the exact residual multiplicity, not a count of storage slots.
public export
data SpillRole = Plain | Held Nat | Pinned | Via UOpId (List UOpId)

-- Sentinel names the framed worker. The original member owns the credits
-- even when a separate overflow wrapper issues the call.
public export
data Continuation = Sentinel FnId | Inlined | Continue FnId

public export
slotMode : SpillRole -> OwnershipMode
slotMode Pinned = Borrow
slotMode (Via _ _) = Borrow
slotMode _ = Owned

-- The source identifies the captured SSA value, or the result position
-- in a sentinel. Storage width and alignment are needed only for the proof.
public export
record Spill (0 table : LayoutTable) where
  constructor Save
  source : UOpId
  offset : Nat
  ty : Ty
  role : SpillRole
  0 aligned : MultipleOf (alignBytes (frameSizeAlign table ty).align) offset

0 physical : {0 table : LayoutTable} -> Spill table -> FieldSlot
physical (Save u off t _ aligned) =
  MkFieldSlot u.ordinal off (frameSize table t) (frameSizeAlign table t).align
              (isHeapDmpPtrWithReprs (\sid => map (.repr) (findSum sid table)) t) t aligned

-- Only the packer can build a frame. The tag starts after every slot
-- and occupies exactly the last word.
export
record FrameLayout (0 table : LayoutTable) (0 cursor : Nat) where
  constructor PackedFrame
  tagOff : Nat
  saved : List (Spill table)
  0 tagAligned : Aligned8 tagOff
  0 valid : SlotsValid cursor tagOff (map (UOp.Pass.FrameCycles.Transform.physical {table}) saved)

frameBytes : FrameLayout table 0 -> Nat
frameBytes f = f.tagOff + wordBytes

-- The runtime takes positive signed i64 byte counts. SlotsValid bounds
-- every field by the tag offset, so one extent check covers all offsets.
-- The dispatcher compares signed tags, before any masking by the emitter.
representable : FrameLayout table 0 -> Nat -> Bool
representable f k =
  let limit = widthSignBit W64 in cast (frameBytes f) < limit && cast k < limit

export
data Encoded : (0 f : FrameLayout table 0) -> (0 k : Nat) -> Type where
  Fits : (0 ok : representable f k = True) -> Encoded f k

encodeFrame : (f : FrameLayout table 0) -> (k : Nat) -> Maybe (Encoded f k)
encodeFrame f k with (representable f k) proof ok
  _ | False = Nothing
  _ | True = Just (Fits ok)

-- A copied save site changes its operand identities but shares its
-- dispatch arm's packed slots, exact tag offset and bounded extent under `table`.
public export
record Activation (0 table : LayoutTable) where
  constructor Activated
  caller : FnId
  site : UOpId
  original : FnId
  callId : UOpId
  tag : Nat
  packet : FrameLayout table 0
  0 fits : Encoded packet tag
  dispatch : FnId
  arm : RegionId
  continuation : Continuation
  stores : List UOpId
  loads : List UOpId
  actuals : List UOpId
  destinations : List (UOpId,UOpId)

namespace Activation
  export
  (.fields) : {0 table : LayoutTable} -> Activation table -> List (Spill table)
  (.fields) a = a.packet.saved

  export
  (.bytes) : {0 table : LayoutTable} -> Activation table -> Nat
  (.bytes) a = frameBytes a.packet

  export
  (.tagOffset) : {0 table : LayoutTable} -> Activation table -> Nat
  (.tagOffset) a = a.packet.tagOff

-- Intern one sentinel layout per return type indexed by the exact `table`.
export
record ResultFrame (0 table : LayoutTable) where
  constructor ResultSlot
  resultTy : Ty
  retLayout : FrameLayout table 0
  0 resultFits : Encoded retLayout 0

export
resultType : {0 table : LayoutTable} -> ResultFrame table -> Ty
resultType = resultTy

-- Members with the same group call each other's native workers.
public export
record NativeEntry where
  constructor InGroup
  worker : FnId
  group  : Nat

-- Frame-cycle SCC metadata & continuation records

public export
record SccMember (0 table : LayoutTable) where
  constructor MkSccMember
  self       : FnId
  name       : String
  framed     : FnId
  overflow   : FnId
  fast       : Maybe NativeEntry
  origParams : List (Ty, OwnershipMode)
  result     : ResultFrame table
  dispatcher : FnId
  loopInit   : Maybe ConstVal

savedDestination : Maybe (UOpId,UOpId) -> FrameLayout table 0 -> Maybe (List (UOpId,UOpId))
savedDestination Nothing _ = Just []
savedDestination (Just (root, current)) row =
  case (lookup root slots, lookup current slots) of
    (Nothing, Nothing) => Just []
    (Just (Held 1), Just (Held 1)) => Just [(root, current)]
    _ => Nothing
  where
    slots : List (UOpId, SpillRole)
    slots = map (\f => (f.source, f.role)) row.saved

export
data SavedAt : (0 row : FrameLayout table 0) -> (0 tag : Nat) ->
               (0 original : FnId) -> (0 pairs : List (UOpId,UOpId)) -> Type where
  Across : {0 table : LayoutTable} -> {0 sigs : Callees} -> {0 row : FrameLayout table 0} ->
           {0 g : FnGraph} -> (0 cs : CallCredits table sigs g) -> (0 fits : Encoded row (S k)) ->
           (0 exact : savedDestination (workerPair g) row = Just pairs) ->
           SavedAt row (S k) g.fnId pairs

0 savedExtent : {0 row : FrameLayout table 0} -> {0 number : Nat} -> {0 caller : FnId} ->
                SavedAt row number caller pairs -> Encoded row number
savedExtent (Across _ fits _) = fits

checkSaved : {0 sigs : Callees} -> {g : FnGraph} -> (cs : CallCredits table sigs g) -> (row : FrameLayout table 0) ->
             (0 fits : Encoded row (S k)) ->
             Maybe (ps : List (UOpId,UOpId) ** SavedAt row (S k) g.fnId ps)
checkSaved {g} cs row fits with (savedDestination (workerPair g) row) proof exact
  _ | Nothing = Nothing
  _ | Just ps = Just (ps ** Across cs fits exact)

public export
record ContRec (0 table : LayoutTable) where
  constructor MkContRec
  tag        : Nat
  retTy      : Ty
  frame      : FrameLayout table 0
  contName   : String
  resume     : FnId
  original   : FnId
  callId     : UOpId
  destinations : List (UOpId,UOpId)
  0 rights : SavedAt frame tag original destinations

export
canInline : {0 table : LayoutTable} -> ContRec table -> Bool
canInline c = allList (\slot => case slot.role of Plain => True; _ => False) c.frame.saved

-- Frame-stack IR builder helpers (O(1) STFnArena)

export
frameArgsST : STFnArena s -> List (Ty, OwnershipMode) -> ST s (List BlockArg)
frameArgsST arena = mapListST (uncurry (freshArgST arena))

emitConstI64ST : STFnArena s -> RegionId -> Integer -> ST s UOpId
emitConstI64ST arena r val =
  appendFreshPureST arena (TInt W64 Signed) r [] (InstConst (CBits W64 Signed (maskBits W64 val)))

public export
emitConstUnitST : STFnArena s -> RegionId -> ST s UOpId
emitConstUnitST arena r =
  appendFreshPureST arena TUnit r [] (InstConst CUnit)

emitFrameOpST : STFnArena s -> RegionId -> (ty : Ty) -> (fk : FrameKind) -> (field : Nat) ->
                (xs : List UOpId) -> {auto 0 arity : frameArity fk = length xs} ->
                {auto 0 result : Concludes (InstFrameOp fk field) ty} -> ST s UOpId
emitFrameOpST arena r ty fk bytesOrOff srcs {arity} =
  appendFreshStmtST arena ty r srcs (InstFrameOp fk bytesOrOff) {arity}

emitSubI64ST : STFnArena s -> RegionId -> UOpId -> Nat -> ST s UOpId
emitSubI64ST arena r lhs imm = do
  cId <- emitConstI64ST arena r (cast imm)
  appendFreshPureST arena (TInt W64 Signed) r [lhs, cId] (InstAlu AluSub)

public export
emitFrameTailCallST : STFnArena s -> RegionId -> List UOpId -> FnId -> ST s UOpId
emitFrameTailCallST arena r args callee =
  appendFreshTermST arena r args (InstTailCall callee)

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
  capMode : SpillRole
  capSA  : SizeAlign
  0 exact : capSA = frameSizeAlign table capTy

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
sentinel : (table : LayoutTable) -> Ty -> Maybe (ResultFrame table)
sentinel table t = do
  let res = if requiresCredit table t then Held 1 else Plain
  let row = fst (packCapMetas [MkCapMeta (fst (allot emptyBound)) t res (frameSizeAlign table t) Refl] 0)
  ok <- encodeFrame row 0
  Just (ResultSlot t row ok)

-- Only proven nullary singleton sums or TUnit can be reconstructed as zero-byte empty values.
emitEmptyST : LayoutTable -> STFnArena s -> Ty -> ST s (Maybe UOpId)
emitEmptyST table arena TUnit = Just <$> emitConstUnitST arena rootId
emitEmptyST table arena (TSum sid) = case findSum sid table of
  Just si => case (si.repr, si.ctors) of
    (SLZeroWord, [MkCtorLayout cid (CRAtomZero [])]) =>
      Just <$> appendFreshPureST arena (TSum sid) rootId [] (InstConst (CAtom sid cid))
    _ => pure Nothing
  Nothing => pure Nothing
emitEmptyST _ _ _ = pure Nothing

-- The sentinel belongs to the entry wrapper until its callee returns.
-- A zero-sized result has neither a physical read nor a physical store.
export
callWorkerST : (table : LayoutTable) -> STFnArena s -> SccMember table -> List UOpId -> ST s (Maybe (UOpId, List UOpId))
callWorkerST table arena m initial = do
  params <- frameArgsST arena m.origParams
  let args = initial ++ map argId params
  let sent = m.result.retLayout
  let bytes = frameBytes sent
  base <- emitFrameOpST arena rootId (TInt W64 Signed) FramePush bytes []
  zero <- emitConstI64ST arena rootId 0
  mark <- emitFrameOpST arena rootId TUnit FrameFieldStore sent.tagOff [base,zero]
  call <- appendFreshStmtST arena TUnit rootId args (InstCall m.framed)
  mRes <- case sent.saved of
    [] => do mv <- emitEmptyST table arena m.result.resultTy; pure (map (\v => (v, [])) mv)
    slot :: _ => do
      v <- emitFrameOpST arena rootId slot.ty FrameFieldLoad slot.offset [base] {result = Refl}
      pure (Just (v, [v]))
  case mRes of
    Nothing => pure Nothing
    Just (result, loads) => do
      pop <- emitFrameOpST arena rootId TUnit FramePop bytes []
      exit <- appendFreshTermST arena rootId [result] InstReturn
      putRegionST arena (MkRegionNode rootId Nothing RgnFnBody params [] (base :: mark :: call :: loads ++ [pop]) exit)
      pure (Just (call, loads))

-- No numeric cursor crosses a call, push or pop. Each dispatch starts at
-- the fresh one-past-top and chooses a single layout by its last word.
export
record DispatchTop where
  constructor AtTop
  cursor : UOpId
  tag : UOpId

export
finishDispatchST : STFnArena s -> DispatchTop -> BlockArg -> List (Integer, RegionId) -> RegionId -> ST s ()
finishDispatchST arena top value arms other = do
  sw <- appendFreshTermST arena rootId [top.tag] (InstSwitch arms other)
  putRegionST arena (MkRegionNode rootId Nothing RgnFnBody [value] [] [top.cursor, top.tag] sw)

export
beginDispatchST : STFnArena s -> ST s DispatchTop
beginDispatchST arena = do
  top <- emitFrameOpST arena rootId (TInt W64 Signed) FrameTop 0 []
  ptr <- emitSubI64ST arena rootId top wordBytes
  tag <- emitFrameOpST arena rootId (TInt W64 Signed) FrameFieldLoad 0 [ptr]
  pure (AtTop top tag)

export
storeResultST : {0 table : LayoutTable} -> STFnArena s -> RegionId -> DispatchTop -> ResultFrame table -> UOpId -> ST s (List UOpId)
storeResultST arena arm top sent value = case sent.retLayout.saved of
  [] => pure []
  slot :: _ => do
    base <- emitSubI64ST arena arm top.cursor (frameBytes sent.retLayout)
    store <- emitFrameOpST arena arm TUnit FrameFieldStore slot.offset [base,value]
    pure [store]

export
initialActivation : {0 table : LayoutTable} -> SccMember table -> RegionId -> UOpId -> List UOpId ->
                    UOpId -> List UOpId -> Activation table
initialActivation m arm value stores site loads =
  Activated m.overflow site m.self site 0 m.result.retLayout m.result.resultFits
            m.dispatcher arm (Sentinel m.framed) stores loads (map (const value) stores) []

-- A pinned actual must be read from a borrowed spill of this activation.
-- Only the dispatcher owning that arm may use this witness.
export
data Restored : (0 table : LayoutTable) -> Type where
  FromSlot : {0 table : LayoutTable} -> (load : UOpId) -> (0 field : Spill table) ->
             (0 loan : slotMode field.role = Borrow) -> Restored table

restorePin : {0 table : LayoutTable} -> (slot : Spill table) -> UOpId -> Maybe (Restored table)
restorePin (Save src off ty Pinned aligned) load =
  Just (FromSlot load (Save src off ty Pinned aligned) Refl)
restorePin (Save src off ty (Via x xs) aligned) load =
  Just (FromSlot load (Save src off ty (Via x xs) aligned) Refl)
restorePin _ _ = Nothing

export
restoreCapturesST : {0 table : LayoutTable} -> STFnArena s -> RegionId -> DispatchTop -> ContRec table -> ST s (List UOpId, UOpId, List (Restored table))
restoreCapturesST arena arm top cont = do
  let frame = cont.frame
  let bytes = frameBytes frame
  base <- emitSubI64ST arena arm top.cursor bytes
  loans <- newSTRef []
  args <- mapListST (\slot => do
    v <- emitFrameOpST arena arm slot.ty FrameFieldLoad slot.offset [base] {result = Refl}
    whenJustST (restorePin slot v) (\pin => modifySTRef loans (pin ::))
    pure v) frame.saved
  pop <- emitFrameOpST arena arm TUnit FramePop bytes []
  pure (args, pop, !(readSTRef loans))

export
record FrameGrant (0 table : LayoutTable) where
  constructor HeldAt
  terminal : UOpId
  roots : List UOpId
  suspended : Maybe (ContRec table, List UOpId)

export
resumeAt : {0 table : LayoutTable} -> UOpId -> List (Restored table) -> List (FrameGrant table) -> List (FrameGrant table)
resumeAt _ [] grants = grants
resumeAt u pins grants = HeldAt u (map (\(FromSlot load _ _) => load) pins) Nothing :: grants

export
terminalGrant : {0 table : LayoutTable} -> FrameGrant table -> (UOpId, List UOpId)
terminalGrant grant = (grant.terminal, grant.roots)

export
copyGrantST : {0 table : LayoutTable} -> STMap UOpId s UOpId -> FrameGrant table -> ST s (Either OwnershipError (FrameGrant table))
copyGrantST names grant = do
  let copied = orMissing (`ErrUnverifiedCredit` CFMissingSuspensionSource) (lookupST names)
  Right term <- copied grant.terminal | Left err => pure (Left err)
  Right roots <- mapCheckedST copied grant.roots | Left err => pure (Left err)
  let Just (cont, stores) = grant.suspended
    | Nothing => pure (Left (ErrUnverifiedCredit grant.terminal CFMissingSuspension))
  map (map (\writes => HeldAt term roots (Just (cont, writes)))) (mapCheckedST copied stores)

public export
record ReturnPoint where
  constructor Arm
  dispatcher : FnId
  region : RegionId
  action : Continuation
  reads : List UOpId

export
activationST : {0 table : LayoutTable} -> STNatMap s ReturnPoint -> FnId -> FrameGrant table -> ST s (Either OwnershipError (Activation table))
activationST returns caller (HeldAt site actuals (Just (cr, stores))) = do
  Just point <- lookupST returns cr.tag | Nothing => pure (Left (ErrUnverifiedCredit site CFInvalidFrameRoute))
  pure (Right (Activated caller site cr.original cr.callId cr.tag cr.frame (savedExtent cr.rights)
              point.dispatcher point.region point.action stores point.reads
              actuals cr.destinations))
activationST _ _ (HeldAt site _ Nothing) = pure (Left (ErrUnverifiedCredit site CFMissingSuspension))

public export
record Fragment (0 table : LayoutTable) where
  constructor Built
  graph : FnGraph
  loans : List (FrameGrant table)
  via   : List (UOpId, (UOpId, List UOpId))

||| A split meets a broken graph, an unpaid loan, or a frame that has no
||| layout. The name is the function that was being split.
public export
data FrameError
  = BrokenFrame String VerifyError
  | UnpaidFrame String OwnershipError
  | FrameTooWide String
  | MissingMember FnId

export
Show FrameError where
  show (BrokenFrame fn err) = "@" ++ fn ++ ": " ++ show err
  show (UnpaidFrame fn err) = "@" ++ fn ++ ": " ++ show err
  show (FrameTooWide fn) = fn ++ ": frame size or tag exceeds signed i64"
  show (MissingMember i) = "missing SCC member #" ++ show i

-- A captured projection can be retained independently or can still live
-- off an enclosing owner. Stop each path at its first credited value or
-- external pin. Any credited root must itself have a continuation binder.
roleST : {0 sigs : Callees} -> STFnArena s -> Bound Definitions -> SplitReads table g -> CallCredits table sigs g ->
         UOpId -> UOpId -> ST s (Either OwnershipError SpillRole)
roleST arena cap reads ledger site u = do
  let Right k = remainingCredit ledger site u | Left e => pure (Left e)
  ifST (k > 0) (pure (Right (Held k))) $
    ifST (readableAtSplit reads u) (pure (Right Pinned)) $ do
      roots <- newSTRef []
      err <- newSTRef (the (Maybe OwnershipError) Nothing)
      let unbacked : UOpId -> OwnershipError
          unbacked v = ErrUnverifiedCredit v CFMissingSuspensionSource
          parents : UOpId -> ST s (Either OwnershipError (List UOpId))
          parents v = do
            def <- lookupNodeST arena v
            pure $ case maybe [] loanParents def of
              [] => Left (unbacked v)
              ps => Right ps
      Right ps0 <- parents u | Left e => pure (Left e)
      res <- visitOnceCheckedST cap ps0 (\v => do
        Nothing <- readSTRef err | Just _ => pure []
        let Right amount = remainingCredit ledger site v | Left e => writeSTRef err (Just e) >> pure []
        ifST (amount > 0) (modifySTRef roots (v ::) >> pure []) $
          ifST (readableAtSplit reads v) (pure []) $ do
            Right ps <- parents v | Left e => writeSTRef err (Just e) >> pure []
            pure ps)
      case res of
        Left bad => pure (Left (unbacked bad))
        Right _ => do
          Nothing <- readSTRef err | Just e => pure (Left e)
          x :: xs <- readSTRef roots | [] => pure (Left (unbacked u))
          pure (Right (Via x xs))

rebindLoansST : STMap UOpId s UOpId -> FrameLayout table 0 ->
                ST s (Either VerifyError (List (UOpId, (UOpId, List UOpId))))
rebindLoansST names row = mapCheckedST bind (mapMaybe (\f => case f.role of Via x xs => Just (f.source, x, xs); _ => Nothing) row.saved)
  where
    bind : (UOpId, UOpId, List UOpId) -> ST s (Either VerifyError (UOpId, (UOpId, List UOpId)))
    bind (v, x, xs) = do
      let known = orMissing ErrMissingNode (lookupST names)
      Right v' <- known v | Left e => pure (Left e)
      Right x' <- known x | Left e => pure (Left e)
      map (map (\xs' => (v', (x', xs')))) (mapCheckedST known xs)

-- Layout and parameter numbering share the very same spill order. The
-- component owner alone relocates the suffix and rewrites the caller.
public export
data CaptureInputs : (0 table : LayoutTable) -> (0 s : Type) -> Type where
  BoundCaptures : {0 table : LayoutTable} -> ContRec table -> STFnArena s -> STMap UOpId s UOpId -> List BlockArg ->
                  List (UOpId, (UOpId, List UOpId)) -> List UOpNode -> List UOpNode -> CaptureInputs table s

export
bindCapturesST : {0 sigs : Callees} -> Nat -> Nat -> STRef s (Bound Functions) -> (layouts : LayoutTable) ->
                 (g : FnGraph) -> CallCredits layouts sigs g -> SplitReads layouts g ->
                 STFnArena s -> UOpNode -> STSet UOpId s -> VisitedView UOpId s ->
                 List RegionNode -> List UOpNode -> ST s (Either FrameError (CaptureInputs layouts s))
bindCapturesST sccId next supply layouts g ledger reads callerArena call preBS tailDefBS spines nodes = do
  let original = g.fnName
  let nextTag = S next
  let site = call.nodeId
  nCap <- readSTRef callerArena.nextNode
  capBS   <- newSTBitSet nCap
  captures <- newSTRef []
  constBS <- newSTBitSet nCap
  needsViews <- newSTRef False
  let capture : UOpId -> ST s ()
      capture u = do
        False <- memberVisited tailDefBS u | True => pure ()
        False <- testBitST capBS u | True => pure ()
        sn <- lookupNodeST callerArena u
        ifST (maybe False isImmortalVal sn) (setBitST constBS u) $ do
          setBitST capBS u
          ifST (maybe False (\n => n.op == OpArrayView) sn)
            (writeSTRef needsViews True)
            (modifySTRef captures (u ::))
  forEachST nodes (\nd => do
    inTd <- memberVisited tailDefBS nd.nodeId
    whenST (inTd && nd.nodeId /= site) (forEachST nd.src capture))

  -- A lexical view has no runtime value. Demand its base and coordinates
  -- through the same capture set, then replay only the descriptor. A
  -- backwards walk reaches each parent view before passing its binding.
  let spine = concatMap (.stmts) spines
  views <- ifST !(readSTRef needsViews) (do
    needed <- newSTRef []
    forEachST (reverse spine) (\u => do
      True <- testBitST capBS u | False => pure ()
      Just n <- lookupNodeST callerArena u | Nothing => pure ()
      let InstArrayView _ = n.instr | _ => pure ()
      forEachST n.src capture
      modifySTRef needed (n ::))
    readSTRef needed) (pure [])
  statics <- staticDependencies (lookupNodeST callerArena) constBS spine
  let prelude = statics ++ views

  -- Keep the captured set immutable. A rematerialized source stays
  -- available to every later candidate without a second membership test.
  rematBS <- newSTBitSet nCap
  let constant : UOpId -> ST s Bool
      constant u = map (maybe False (\sn => sn.op == OpConst && isImmortalVal sn)) (lookupNodeST callerArena u)
      available : UOpId -> ST s Bool
      available u = do
        False <- memberVisited tailDefBS u | True => pure True
        False <- testBitST capBS u | True => pure True
        constant u
  kept <- foldListST (\us, u => do
    False <- testBitST preBS u | True => pure (u :: us)
    Just n <- lookupNodeST callerArena u | Nothing => pure (u :: us)
    let True = isCheapRematOp n && not (requiresCredit layouts n.ty) && frameSize layouts n.ty > 0
      | False => pure (u :: us)
    True <- allListST available n.src | False => pure (u :: us)
    setBitST rematBS u
    forEachST n.src (\v => whenST !(constant v) (setBitST constBS v))
    pure us) [] !(readSTRef captures)
  -- Charge in capture order, then stably bucket by alignment via Layout.partitionByAlign.
  Right rawMetas <- mapCheckedST (\u => do
    Just t <- lookupValueTyST callerArena.nodeMap callerArena.argMap u
      | Nothing => pure (Left (BrokenFrame original (ErrMissingNode u)))
    Right role <- ifST (requiresCredit layouts t)
                    (roleST callerArena nCap reads ledger site u) (pure (Right Plain))
      | Left err => pure (Left (UnpaidFrame original err))
    pure (Right (MkCapMeta u t role (frameSizeAlign layouts t) Refl))) !(pure kept)
    | Left err => pure (Left err)
  let metas = partitionByAlign (\m => m.capSA.align) rawMetas
  let (frame, unitCaps) = packCapMetas metas 0
  let Just fits = encodeFrame frame (S next)
    | Nothing => pure (Left (FrameTooWide callerArena.fnName))
  let contName   = "__idr_cont_s" ++ show sccId ++ "_k" ++ show nextTag

  -- Allocate all parameters before rebinding captured projections.
  resume <- allotST supply
  contArena <- newEmptyFnArenaST resume contName TUnit
  nodeRemap <- newSTNatMap nCap
  let param : UOpId -> Ty -> OwnershipMode -> ST s BlockArg
      param u t mode = do
        arg <- freshArgST contArena t mode
        insertST nodeRemap u arg.argId
        pure arg
  captured <- mapListST (\slot => param slot.source slot.ty (slotMode slot.role)) frame.saved
  result <- param site call.ty Owned
  Right aliases <- rebindLoansST nodeRemap frame | Left err => pure (Left (BrokenFrame callerArena.fnName err))
  let Just (pairs ** rights) = checkSaved ledger frame fits
    | Nothing => pure (Left (UnpaidFrame original (ErrUnverifiedCredit site CFBrokenFrameDestination)))
  Right _ <- mapCheckedST (\(u, t) => do
    Just cNew <- emitEmptyST layouts contArena t
      | Nothing => pure (Left (FrameTooWide original))
    insertST nodeRemap u cNew
    pure (Right ())) unitCaps | Left err => pure (Left err)

  tail <- filterListST (\nd => do
    False <- memberVisited tailDefBS nd.nodeId | True => pure (nd.nodeId /= site)
    ifST (nd.op == OpConst) (testBitST constBS nd.nodeId) (testBitST rematBS nd.nodeId)) nodes
  let cont = MkContRec (S next) call.ty frame contName resume g.fnId site pairs rights
  pure (Right (BoundCaptures cont contArena nodeRemap (captured ++ [result]) aliases prelude (prelude ++ tail)))

export
saveCapturesST : {0 table : LayoutTable} -> STFnArena s -> RegionId -> ContRec table -> SccMember table -> List UOpId ->
                 ST s (List UOpId, FrameGrant table)
saveCapturesST callerArena rgnId contRec calleeMem callArgs = do
  let frame = contRec.frame
  fpId <- emitFrameOpST callerArena rgnId (TInt W64 Signed) FramePush (frameBytes frame) []
  storeIds <- mapListST (\slot =>
    emitFrameOpST callerArena rgnId TUnit FrameFieldStore slot.offset [fpId, slot.source]) frame.saved
  tagC  <- emitConstI64ST callerArena rgnId (cast contRec.tag)
  tagSt <- emitFrameOpST callerArena rgnId TUnit FrameFieldStore frame.tagOff [fpId, tagC]
  tailArgs <- case calleeMem.loopInit of
    Nothing => pure callArgs
    Just iCv => do
      ic <- appendFreshPureST callerArena (constTy iCv) rgnId [] (InstConst iCv)
      pure (ic :: callArgs)
  tcId <- emitFrameTailCallST callerArena rgnId tailArgs calleeMem.framed
  let saved = HeldAt tcId (map (.source) frame.saved) (Just (contRec, storeIds))
  pure (fpId :: storeIds ++ [tagSt], saved)
