-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Contiguous LIFO frame-stack IR builder helpers and flat O(N + R + E)
||| `Linear.ST` (`STTables`) per-call-site CPS continuation splitting for
||| non-tail recursive call cycles.
module UOp.Pass.FrameTransform

import Data.Bits
import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types
import UOp.Pass.InlineGraph
import UOp.Pass.Layout
import UOp.Pass.Borrow
import UOp.Pass.Destination
import UOp.Pass.ExpandReuse
import UOp.Pass.STTables
import UOp.Pass.StaticPromote
import UOp.Pass.TailLoop

%hide Prelude.(>>)
%default total

-- Only a nullary singleton can be reconstructed by CAtom. The empty
-- type and products of Unit keep their SSA byte across a suspension.
frameSizeAlign : LayoutTable -> Ty -> SizeAlign
frameSizeAlign layouts = sizeAlignUsing (\sid => case findSum sid layouts of
  Just si => case (si.repr, si.ctors) of
    (SLZeroWord, [MkCtorLayout _ (CRAtomZero [])]) => MkSizeAlign 0 A1
    (SLZeroWord, _) => MkSizeAlign 1 A1
    _ => sumReprSizeAlign si.repr
  Nothing => MkSizeAlign wordBytes A8)

public export
frameSize : LayoutTable -> Ty -> Nat
frameSize layouts t = (frameSizeAlign layouts t).byteSize

-- Via names the backing sources in this activation's original namespace.
-- Held is the exact residual multiplicity, not a count of storage slots.
public export
data SpillRole = Plain | Held Nat | Pinned | Via UOpId (List UOpId)

public export
data Continuation = Sentinel | Inlined | Continue FnId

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
  0 valid : SlotsValid cursor tagOff (map (UOp.Pass.FrameTransform.physical {table}) saved)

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
-- dispatch arm's packed slots, exact tag offset and bounded extent.
public export
record Activation where
  constructor Activated
  caller : FnId
  site : UOpId
  original : FnId
  callId : UOpId
  tag : Nat
  0 packing : LayoutTable
  packet : FrameLayout packing 0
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
  (.fields) : (a : Activation) -> List (Spill a.packing)
  (.fields) a = a.packet.saved

  export
  (.bytes) : Activation -> Nat
  (.bytes) a = frameBytes a.packet

  export
  (.tagOffset) : Activation -> Nat
  (.tagOffset) a = a.packet.tagOff

-- Intern one sentinel layout per return type. The wrapper and its
-- dispatcher's sentinel arm receive the very same packed frame.
export
record ResultFrame where
  constructor ResultSlot
  resultTy : Ty
  0 resultTable : LayoutTable
  retLayout : FrameLayout resultTable 0
  0 resultFits : Encoded retLayout 0

export
resultType : ResultFrame -> Ty
resultType = resultTy

-- Members with the same group call each other's native workers.
public export
record NativeEntry where
  constructor InGroup
  worker : FnId
  group  : Nat

-- Frame-cycle SCC metadata & continuation records

public export
record SccMember where
  constructor MkSccMember
  self       : FnId
  name       : String
  framed     : FnId
  overflow   : FnId
  fast       : Maybe NativeEntry
  origParams : List (Ty, OwnershipMode)
  result     : ResultFrame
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

-- The root and its hole still name the same destination when suspended.
-- This witness ties the two saved unit credits to the original worker and
-- to a nonzero arm in the precise layout. Only the slot IDs survive.
export
data SavedAt : (0 row : FrameLayout table 0) -> (0 tag : Nat) ->
               (0 original : FnId) -> (0 pairs : List (UOpId,UOpId)) -> Type where
  Across : {0 table : LayoutTable} -> {0 row : FrameLayout table 0} ->
           {0 g : FnGraph} -> (0 cs : CallCredits table g) -> (0 fits : Encoded row (S k)) ->
           (0 exact : savedDestination (workerPair g) row = Just pairs) ->
           SavedAt row (S k) g.fnId pairs

0 savedExtent : {0 row : FrameLayout table 0} -> {0 number : Nat} -> {0 caller : FnId} ->
                SavedAt row number caller pairs -> Encoded row number
savedExtent (Across _ fits _) = fits

checkSaved : {g : FnGraph} -> (cs : CallCredits table g) -> (row : FrameLayout table 0) ->
             (0 fits : Encoded row (S k)) ->
             Maybe (ps : List (UOpId,UOpId) ** SavedAt row (S k) g.fnId ps)
checkSaved {g} cs row fits with (savedDestination (workerPair g) row) proof exact
  _ | Nothing = Nothing
  _ | Just ps = Just (ps ** Across cs fits exact)

public export
record ContRec where
  constructor MkContRec
  tag        : Nat
  retTy      : Ty
  0 originLayouts : LayoutTable
  frame      : FrameLayout originLayouts 0
  contName   : String
  resume     : FnId
  original   : FnId
  callId     : UOpId
  destinations : List (UOpId,UOpId)
  0 rights : SavedAt frame tag original destinations

export
canInline : ContRec -> Bool
canInline c = all (\slot => case slot.role of Plain => True; _ => False) c.frame.saved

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
sentinel : LayoutTable -> Ty -> Maybe ResultFrame
sentinel table t = do
  let res = if requiresCredit table t then Held 1 else Plain
  -- The slot holds the value given to the dispatcher, its first definition.
  let row = fst (packCapMetas [MkCapMeta (fst (allot emptyBound)) t res (frameSizeAlign table t) Refl] 0)
  ok <- encodeFrame row 0
  Just (ResultSlot t table row ok)

emitEmptyST : STFnArena s -> Ty -> ST s UOpId
emitEmptyST arena (TSum sid) = appendFreshPureST arena (TSum sid) rootId [] (InstConst (CAtom sid 0))
emitEmptyST arena _ = emitConstUnitST arena rootId

-- The sentinel belongs to the entry wrapper until its callee returns.
-- A zero-sized result has neither a physical read nor a physical store.
export
callWorkerST : STFnArena s -> SccMember -> List UOpId -> ST s (UOpId, List UOpId)
callWorkerST arena m initial = do
  params <- frameArgsST arena m.origParams
  let args = initial ++ map argId params
  let sent = m.result.retLayout
  let bytes = frameBytes sent
  base <- emitFrameOpST arena rootId (TInt W64 Signed) FramePush bytes []
  zero <- emitConstI64ST arena rootId 0
  mark <- emitFrameOpST arena rootId TUnit FrameFieldStore sent.tagOff [base,zero]
  call <- appendFreshStmtST arena TUnit rootId args (InstCall m.framed)
  (result, loads) <- case sent.saved of
    [] => do v <- emitEmptyST arena m.result.resultTy; pure (v, [])
    slot :: _ => do
      v <- emitFrameOpST arena rootId slot.ty FrameFieldLoad slot.offset [base] {result = Refl}
      pure (v, [v])
  pop <- emitFrameOpST arena rootId TUnit FramePop bytes []
  exit <- appendFreshTermST arena rootId [result] InstReturn
  putRegionST arena (MkRegionNode rootId Nothing RgnFnBody params [] (base :: mark :: call :: loads ++ [pop]) exit)
  pure (call, loads)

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
storeResultST : STFnArena s -> RegionId -> DispatchTop -> ResultFrame -> UOpId -> ST s (List UOpId)
storeResultST arena arm top sent value = case sent.retLayout.saved of
  [] => pure []
  slot :: _ => do
    base <- emitSubI64ST arena arm top.cursor (frameBytes sent.retLayout)
    store <- emitFrameOpST arena arm TUnit FrameFieldStore slot.offset [base,value]
    pure [store]

export
initialActivation : FnId -> RegionId -> ResultFrame -> UOpId -> List UOpId ->
                    FnId -> FnId -> UOpId -> List UOpId -> Activation
initialActivation disp arm sent value stores caller original site loads =
  Activated caller site original site 0 sent.resultTable sent.retLayout sent.resultFits
            disp arm Sentinel stores loads (map (const value) stores) []

-- A pinned actual must be read from a borrowed spill of this activation.
-- Only the dispatcher owning that arm may use this witness.
export
data Restored : Type where
  FromSlot : (load : UOpId) -> (0 field : Spill layout) ->
             (0 loan : slotMode field.role = Borrow) -> Restored

restoredId : Restored -> UOpId
restoredId (FromSlot load _ _) = load

restorePin : (slot : Spill layout) -> UOpId -> Maybe Restored
restorePin (Save src off ty Pinned aligned) load =
  Just (FromSlot load (Save src off ty Pinned aligned) Refl)
restorePin (Save src off ty (Via x xs) aligned) load =
  Just (FromSlot load (Save src off ty (Via x xs) aligned) Refl)
restorePin _ _ = Nothing

export
restoreCapturesST : STFnArena s -> RegionId -> DispatchTop -> ContRec -> ST s (List UOpId, UOpId, List Restored)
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

-- A suspension pins its saved values only across the tail entering the
-- child. After the pop a local loan travels with its sibling roots into
-- the continuation. Neither grant extends to any other transfer.
export
record FrameGrant where
  constructor HeldAt
  terminal : UOpId
  roots : List UOpId
  suspended : Maybe (ContRec, List UOpId)

export
resumeAt : UOpId -> List Restored -> List FrameGrant -> List FrameGrant
resumeAt _ [] grants = grants
resumeAt u pins grants = HeldAt u (map restoredId pins) Nothing :: grants

export
terminalGrant : FrameGrant -> (UOpId, List UOpId)
terminalGrant grant = (grant.terminal, grant.roots)

-- A shared join can be retained in the caller and copied into the
-- continuation. Relocate the grant with exactly the same substitution as
-- its frame stores and tail. A partial substitution cannot create a right.
copyGrantST : STMap UOpId s UOpId -> FrameGrant -> ST s (Either OwnershipError FrameGrant)
copyGrantST names grant = do
  let copied = orMissing (`ErrUnverifiedCredit` CFMissingSuspensionSource) (lookupNatMap names)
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
activationST : STNatMap s ReturnPoint -> FnId -> FrameGrant -> ST s (Either OwnershipError Activation)
activationST returns caller (HeldAt site actuals (Just (cr, stores))) = do
  Just point <- lookupNatMap returns cr.tag | Nothing => pure (Left (ErrUnverifiedCredit site CFInvalidFrameRoute))
  pure (Right (Activated caller site cr.original cr.callId cr.tag cr.originLayouts cr.frame (savedExtent cr.rights)
              point.dispatcher point.region point.action stores point.reads
              actuals cr.destinations))
activationST _ _ (HeldAt site _ Nothing) = pure (Left (ErrUnverifiedCredit site CFMissingSuspension))

public export
record Fragment where
  constructor Built
  graph : FnGraph
  loans : List FrameGrant
  via   : List (UOpId, (UOpId, List UOpId))

-- Split ONE cyclic non-tail `OpCall` in `fg0` into a frame-stack push + tailcall + continuation fn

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

public export
record SplitResult where
  constructor MkSplitResult
  updatedCaller : Fragment
  newContFn     : Fragment
  newContRec    : ContRec

-- A captured projection can be retained independently or can still live
-- off an enclosing owner. Stop each path at its first credited value or
-- external pin. Any credited root must itself have a continuation binder.
roleST : STFnArena s -> Bound Definitions -> SplitReads table g -> CallCredits table g ->
         UOpId -> UOpId -> ST s (Either OwnershipError SpillRole)
roleST arena cap reads ledger site u = do
  let Right k = remainingCredit ledger site u | Left e => pure (Left e)
  ifST (k > 0) (pure (Right (Held k))) $
    ifST (readableAtSplit reads u) (pure (Right Pinned)) $ do
      pending <- newVisitWorklist cap
      roots <- newSTRef []
      err <- newSTRef (the (Maybe OwnershipError) Nothing)
      let unbacked : UOpId -> OwnershipError
          unbacked v = ErrUnverifiedCredit v CFMissingSuspensionSource
          parents : UOpId -> ST s ()
          parents v = do
            def <- lookupNodeST arena v
            case maybe [] loanParents def of
              [] => writeSTRef err (Just (unbacked v))
              ps => pushAllWorklist pending ps
      parents u
      drainVisitOnce pending (\v => do
        Nothing <- readSTRef err | Just _ => pure ()
        let Right amount = remainingCredit ledger site v | Left e => writeSTRef err (Just e)
        ifST (amount > 0) (modifySTRef roots (v ::)) $
          unlessST (readableAtSplit reads v) (parents v))
      Nothing <- readSTRef err | Just e => pure (Left e)
      x :: xs <- readSTRef roots | [] => pure (Left (unbacked u))
      pure (Right (Via x xs))

rebindLoansST : STMap UOpId s UOpId -> FrameLayout table 0 ->
                ST s (Either VerifyError (List (UOpId, (UOpId, List UOpId))))
rebindLoansST names row =
  mapCheckedST bind (mapMaybe loan row.saved)
  where
    loan : Spill table -> Maybe (UOpId, UOpId, List UOpId)
    loan f = case f.role of
      Via x xs => Just (f.source, x, xs)
      Plain => Nothing
      Pinned => Nothing
      Held _ => Nothing
    bind : (UOpId, UOpId, List UOpId) -> ST s (Either VerifyError (UOpId, (UOpId, List UOpId)))
    bind (v, x, xs) = do
      let known = orMissing ErrMissingNode (lookupNatMap names)
      Right v' <- known v | Left err => pure (Left err)
      Right x' <- known x | Left err => pure (Left err)
      map (map (\xs' => (v', (x', xs')))) (mapCheckedST known xs)

export
splitOneCyclicCallSiteST : Nat -> Nat -> STRef s (Bound Functions) -> SM.SortedMap FnId SccMember -> (layouts : LayoutTable) -> Fragment ->
                           (g : FnGraph) -> CallCredits layouts g -> SplitReads layouts g ->
                           UOpId -> ST s (Either FrameError SplitResult)
splitOneCyclicCallSiteST sccId next supply memMap layouts (Built fg0 grants via)
                         g ledger reads site = do
  let original = g.fnName
  let nextTag = S next
  callerArena <- loadFnArenaST fg0
  nCap <- readSTRef callerArena.nextNode
  rCap <- readSTRef callerArena.nextRgn
  let broken : VerifyError -> ST s (Either FrameError SplitResult)
      broken = pure . Left . BrokenFrame fg0.fnName
      unpaid : OwnershipError -> ST s (Either FrameError SplitResult)
      unpaid = pure . Left . UnpaidFrame original
      stale = broken (ErrMissingNode site)
  Just callNd <- lookupNodeST callerArena site | Nothing => stale
  let InstCall fn = callNd.instr | _ => stale
  let Just calleeMem = SM.lookup fn memMap | Nothing => stale
  Just rn <- lookupRegionST callerArena callNd.home | Nothing => stale
  let Just foundSi = findStmtIdx site rn.stmts | Nothing => stale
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
  insertNatMap rgnRemap rgnId rootId
  outerSpines <- newSTRef [before]
  ancRef <- newSTRef rn.parent
  whileFuelST (S (length fg0.regions)) $ do
    mP <- readSTRef ancRef
    case mP of
      Nothing => pure False
      Just p  => do
        mArn <- lookupRegionST callerArena p
        case mArn of
          Nothing  => pure False
          Just arn => do
            forEachST arn.params (setBitST preBS)
            forEachST arn.stmts  (setBitST preBS)
            insertNatMap rgnRemap p rootId
            modifySTRef outerSpines (arn ::)
            writeSTRef ancRef arn.parent
            pure True
  Nothing <- readSTRef ancRef | Just lost => broken (ErrMissingRegion lost)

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
  Right regions <- mapCheckedST (orMissing ErrMissingRegion (lookupRegionST callerArena)) regionIds
    | Left err => broken err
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
  needsViews <- newSTRef False
  let capture : UOpId -> ST s ()
      capture u = do
        False <- testBitST tailDefBS u | True => pure ()
        False <- testBitST capBS u | True => pure ()
        sn <- lookupNodeST callerArena u
        ifST (maybe False isImmortalVal sn) (setBitST constBS u) $ do
          setBitST capBS u
          ifST (maybe False (\n => n.op == OpArrayView) sn)
            (writeSTRef needsViews True)
            (do _ <- pushSTVec capsVec u; pure ())
  forEachST fg0.nodes (\nd => do
    inTd <- testBitST tailDefBS nd.nodeId
    whenST (inTd && nd.nodeId /= callId) (forEachST nd.src capture))

  -- A lexical view has no runtime value. Demand its base and coordinates
  -- through the same capture set, then replay only the descriptor. A
  -- backwards walk reaches each parent view before passing its binding.
  spines <- readSTRef outerSpines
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
          whenST (not (requiresCredit layouts un.ty)
               && frameSize layouts un.ty > 0 && isCheapRematOp un) $ do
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

  kept <- toListSTVec capsVec >>= filterListST (testBitST capBS)
  Right metas <- mapCheckedST (\u => do
    Just t <- lookupValueTyST callerArena.nodeMap callerArena.argMap u
      | Nothing => pure (Left (BrokenFrame original (ErrMissingNode u)))
    Right role <- ifST (requiresCredit layouts t)
                    (roleST callerArena nCap reads ledger site u) (pure (Right Plain))
      | Left err => pure (Left (UnpaidFrame original err))
    pure (Right (MkCapMeta u t role (frameSizeAlign layouts t) Refl))) kept
    | Left err => pure (Left err)
  let sortedMetas = sortCapMetasDesc metas
  let (frame, unitCaps) = packCapMetas sortedMetas 0
  let Just fits = encodeFrame frame (S next)
    | Nothing => pure (Left (FrameTooWide fg0.fnName))
  let contName   = "__idr_cont_s" ++ show sccId ++ "_k" ++ show nextTag

  -- 4. Build continuation `FnGraph` (`contArena`) in O(N + R + E)
  resume <- allotST supply
  contArena <- newEmptyFnArenaST resume contName TUnit
  nodeRemap <- newSTNatMap nCap
  let captured = map (\slot => (slot.ty, slotMode slot.role)) frame.saved
  params <- frameArgsST contArena (captured ++ [(callRetTy, Owned)])
  let actuals = map argId params
  forEachST (zip (map (.source) frame.saved ++ [callId]) actuals)
    (uncurry (insertNatMap nodeRemap))
  Right aliases <- rebindLoansST nodeRemap frame | Left err => broken err
  let Just (pairs ** rights) = checkSaved ledger frame fits
    | Nothing => unpaid (ErrUnverifiedCredit site CFBrokenFrameDestination)
  forEachST unitCaps (\(u, t) => do
    cNew <- emitEmptyST contArena t
    insertNatMap nodeRemap u cNew)

  -- Reserve the entire destination namespace before resolving forward
  -- edges. No partially relocated node or region enters the new graph.
  forEachST regionIds (numberValueST contArena.nextRgn rgnRemap)
  forEachST regions (\r => forEachST r.args (numberValueST contArena.nextNode nodeRemap . argId))

  -- Join declarations travel in lexical order. A jump reaches its
  -- target without acquiring ownership of the declaration.
  imports <- filterListST (testBitST tailRgnBS . snd) (concatMap (.decls) spines)
  Right imported <- mapCheckedST (orMissing ErrMissingRegion (lookupNatMap rgnRemap) . snd) imports
    | Left err => broken err
  tail <- filterListST (\nd => do
    inTd <- testBitST tailDefBS nd.nodeId
    inCs <- testBitST constBS nd.nodeId
    inRm <- testBitST rematBS nd.nodeId
    pure (nd.nodeId /= callId && (inTd || (inCs && nd.op == OpConst) || inRm))) fg0.nodes
  let body = prelude ++ tail
  forEachST body (numberValueST contArena.nextNode nodeRemap . (.nodeId))
  Right code <- mapCheckedST (relocateNodeST nodeRemap rgnRemap) body | Left err => broken err
  Right children <- mapCheckedST (relocateRegionST nodeRemap rgnRemap) regions | Left err => broken err
  Right stmts <- mapCheckedST (orMissing ErrMissingNode (lookupNatMap nodeRemap) . (.nodeId)) prelude
    | Left err => broken err
  Right suffix <- relocateRegionST nodeRemap rgnRemap ({ args := [], parent := Nothing } after)
    | Left err => broken err
  moved <- filterListST (containsNatMap nodeRemap . terminal) grants
  Right copied <- mapCheckedST (copyGrantST nodeRemap) moved | Left err => unpaid err
  forEachST code (putNodeST contArena)
  let start = MkRegionNode rootId Nothing RgnFnBody params (map (\label => (length stmts, label)) imported) stmts suffix.term
  putRegionST contArena (appendRegion start suffix)
  forEachST children (putRegionST contArena)
  contFg <- freezeFnArenaST contArena
  let contRec = MkContRec (S next) callRetTy layouts frame contName resume g.fnId callId pairs rights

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
    Just iCv => do
      ic <- appendFreshPureST callerArena (constTy iCv) rgnId [] (InstConst iCv)
      pure (ic :: callArgs)
  tcId <- emitFrameTailCallST callerArena rgnId tailArgs calleeMem.framed
  putRegionST callerArena ({ decls := [], stmts := keptFinal, term := tcId } rn)
  forEachST fg0.nodes (\nd => do
    gone <- testBitST (visitedSet removed) nd.home
    inTd <- testBitST tailDefBS nd.nodeId
    inTr <- testBitST tailRgnBS nd.home
    whenST (gone || (inTd && not inTr)) (deleteNodeST callerArena nd.nodeId))
  callerUpdated <- freezeFnArenaST callerArena
  kept <- filterListST (containsNatMap callerArena.nodeMap . terminal) grants
  let saved = HeldAt tcId (map (.source) frame.saved) (Just (contRec, storeIds))
  pure (Right (MkSplitResult (Built callerUpdated (saved :: kept) via) (Built contFg copied aliases) contRec))
