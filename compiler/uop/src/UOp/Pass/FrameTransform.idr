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
import UOp.Pass.ExpandReuse
import UOp.Pass.STTables
import UOp.Pass.StaticPromote
import UOp.Pass.TailLoop

%hide Prelude.(>>)
%default total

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

-- Via names the backing sources in this activation's original namespace.
-- Held is the exact residual multiplicity, not a count of storage slots.
public export
data SpillRole = Plain | Held Nat | Pinned | Via UOpId (List UOpId)

public export
record Capture where
  constructor Captured
  source : UOpId
  ty : Ty
  offset : Nat
  role : SpillRole

public export
data Continuation = Sentinel | Inlined | Continue String

public export
record Activation where
  constructor Activated
  caller : String
  site : UOpId
  original : String
  callId : UOpId
  tag : Nat
  bytes : Nat
  dispatch : String
  arm : RegionId
  continuation : Continuation
  stores : List UOpId
  loads : List UOpId
  fields : List Capture
  actuals : List UOpId
  destinations : List (UOpId,UOpId)

public export
slotMode : SpillRole -> OwnershipMode
slotMode Pinned = Borrow
slotMode (Via _ _) = Borrow
slotMode _ = Owned

-- The source identifies the captured SSA value, or the result position
-- in a sentinel. Storage width and alignment are needed only for the proof.
record Spill (0 table : LayoutTable) where
  constructor Save
  source : UOpId
  offset : Nat
  ty : Ty
  role : SpillRole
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

describe : FrameLayout table 0 -> List Capture
describe row = map (\f => Captured f.source f.ty f.offset f.role) row.saved

-- The runtime takes positive signed i64 byte counts. SlotsValid bounds
-- every field by the tag offset, so one extent check covers all offsets.
-- The dispatcher compares signed tags, before any masking by the emitter.
representable : FrameLayout table 0 -> Nat -> Bool
representable f k = cast (frameBytes f) < widthSignBit W64 && cast k < widthSignBit W64

export
data Encoded : (0 f : FrameLayout table 0) -> (0 k : Nat) -> Type where
  Fits : (0 ok : representable f k = True) -> Encoded f k

encodeFrame : (f : FrameLayout table 0) -> (k : Nat) -> Maybe (Encoded f k)
encodeFrame f k with (representable f k) proof ok
  _ | False = Nothing
  _ | True = Just (Fits ok)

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
               (0 original : String) -> (0 pairs : List (UOpId,UOpId)) -> Type where
  Across : {0 g : FnGraph} -> (0 cs : CallCredits g) -> (0 fits : Encoded row (S k)) ->
           (0 exact : savedDestination (destinationPair cs) row = Just pairs) ->
           SavedAt row (S k) g.fnName pairs

checkSaved : {g : FnGraph} -> (cs : CallCredits g) -> (row : FrameLayout table 0) ->
             (0 fits : Encoded row (S k)) ->
             Maybe (ps : List (UOpId,UOpId) ** SavedAt row (S k) g.fnName ps)
checkSaved cs row fits with (savedDestination (destinationPair cs) row) proof exact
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
  contFnIdx  : Nat
  original   : String
  callId     : UOpId
  destinations : List (UOpId,UOpId)
  0 rights : SavedAt frame tag original destinations

export
canInline : ContRec -> Bool
canInline c = all (\slot => case slot.role of Plain => True; _ => False) c.frame.saved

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

setSpineST : STFnArena s -> RegionId -> List UOpId -> ST s ()
setSpineST arena r ids = do
  Just rn <- lookupRegionST arena r | Nothing => pure ()
  putRegionST arena ({ stmts := ids } rn)

emitSubI64ST : STFnArena s -> RegionId -> UOpId -> Nat -> ST s UOpId
emitSubI64ST arena r lhs imm = do
  cId <- emitConstI64ST arena r (cast imm)
  appendFreshPureST arena (TInt W64 Signed) r [lhs, cId] (InstAlu AluSub)

public export
emitFrameTailCallST : STFnArena s -> RegionId -> List UOpId -> String -> ST s UOpId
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
  let res = if requiresCredit (\ty => isTrackedLayoutTy ty table) t then Held 1 else Plain
  let row = fst (packCapMetas [MkCapMeta 0 t res (frameSizeAlign table t) Refl] 0)
  ok <- encodeFrame row 0
  Just (ResultSlot t table row ok)

emitEmptyST : STFnArena s -> Ty -> ST s UOpId
emitEmptyST arena (TSum sid) = appendFreshPureST arena (TSum sid) 0 [] (InstConst (CAtom sid 0))
emitEmptyST arena _ = emitConstUnitST arena 0

-- The sentinel belongs to the entry wrapper until its callee returns.
-- A zero-sized result has neither a physical read nor a physical store.
export
callWorkerST : STFnArena s -> SccMember -> List UOpId -> ST s (UOpId, UOpId, List UOpId)
callWorkerST arena m args = do
  let sent = m.result.retLayout
  let bytes = frameBytes sent
  base <- emitFrameOpST arena 0 (TInt W64 Signed) FramePush bytes []
  zero <- emitConstI64ST arena 0 0
  mark <- emitFrameOpST arena 0 TUnit FrameFieldStore sent.tagOff [base,zero]
  call <- appendFreshStmtST arena TUnit 0 args (InstCall m.frName)
  (result, loads) <- case sent.saved of
    [] => do v <- emitEmptyST arena m.result.resultTy; pure (v, [])
    slot :: _ => do
      v <- emitFrameOpST arena 0 slot.ty FrameFieldLoad slot.offset [base] {result = Refl}
      pure (v, [v])
  pop <- emitFrameOpST arena 0 TUnit FramePop bytes []
  setSpineST arena 0 (base :: mark :: call :: loads ++ [pop])
  pure (result, call, loads)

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
storeResultST : STFnArena s -> RegionId -> DispatchTop -> ResultFrame -> UOpId -> ST s (List UOpId)
storeResultST arena arm top sent value = case sent.retLayout.saved of
  [] => pure []
  slot :: _ => do
    base <- emitSubI64ST arena arm top.cursor (frameBytes sent.retLayout)
    store <- emitFrameOpST arena arm TUnit FrameFieldStore slot.offset [base,value]
    setSpineST arena arm [store]
    pure [store]

export
initialActivation : String -> RegionId -> ResultFrame -> UOpId -> List UOpId ->
                    String -> UOpId -> List UOpId -> Activation
initialActivation disp arm sent value stores caller site loads =
  Activated caller site caller site 0 (frameBytes sent.retLayout) disp arm Sentinel
            stores loads (describe sent.retLayout) (map (const value) stores) []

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
restoreCapturesST : STFnArena s -> RegionId -> DispatchTop -> ContRec -> ST s (List UOpId, List Restored)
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
  setSpineST arena arm (args ++ [pop])
  pure (args, !(readSTRef loans))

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

grantAt : DenseIndex FrameGrant -> UOpNode -> UOpId -> Bool
grantAt ix n u = case denseLookup n.nodeId ix of
  Just grant => elem u grant.roots
  Nothing => False

export
heldAt : List FrameGrant -> UOpNode -> UOpId -> Bool
heldAt [] = \_, _ => False
heldAt grants = grantAt (denseFromKeyed terminal grants)

-- A shared join can be retained in the caller and copied into the
-- continuation. Relocate the grant with exactly the same substitution as
-- its frame stores and tail. A partial substitution cannot create a right.
copyGrantST : STNatMap s UOpId -> FrameGrant -> ST s (Maybe FrameGrant)
copyGrantST names grant = do
  Just term <- lookupNatMap names grant.terminal | Nothing => pure Nothing
  Just roots <- mapStrictST (lookupNatMap names) grant.roots | Nothing => pure Nothing
  Just (cont, stores) <- pure grant.suspended | Nothing => pure Nothing
  Just writes <- mapStrictST (lookupNatMap names) stores | Nothing => pure Nothing
  pure (Just (HeldAt term roots (Just (cont, writes))))

public export
record ReturnPoint where
  constructor Arm
  dispatcher : String
  region : RegionId
  action : Continuation
  reads : List UOpId

export
activationST : STNatMap s ReturnPoint -> String -> FrameGrant -> ST s (Maybe Activation)
activationST returns caller (HeldAt site actuals (Just (cr, stores))) = do
  Just point <- lookupNatMap returns cr.tag | Nothing => pure Nothing
  pure (Just (Activated caller site cr.original cr.callId cr.tag (frameBytes cr.frame)
              point.dispatcher point.region point.action stores point.reads
              (describe cr.frame) actuals cr.destinations))
activationST _ _ _ = pure Nothing

public export
record Fragment where
  constructor Built
  graph : FnGraph
  loans : List FrameGrant
  via   : List (UOpId, (UOpId, List UOpId))

-- Split ONE cyclic non-tail `OpCall` in `fg0` into a frame-stack push + tailcall + continuation fn

public export
record SplitResult where
  constructor MkSplitResult
  updatedCaller : Fragment
  newContFn     : Fragment
  newContRec    : ContRec

-- A captured projection can be retained independently or can still live
-- off an enclosing owner. Stop each path at its first credited value or
-- external pin. Any credited root must itself have a continuation binder.
roleST : STFnArena s -> Nat -> (UOpId -> Bool) -> (UOpId -> Either String Nat) ->
         UOpId -> ST s (Either String SpillRole)
roleST arena cap pinned credits u = do
  let Right k = credits u | Left e => pure (Left e)
  ifST (k > 0) (pure (Right (Held k))) $
    ifST (pinned u) (pure (Right Pinned)) $ do
      pending <- newVisitWorklist cap
      _ <- pushWorklist pending u
      roots <- newSTRef []
      err <- newSTRef (the (Maybe String) Nothing)
      drainVisitOnce pending (\v => do
        Nothing <- readSTRef err | Just _ => pure ()
        let Right amount = credits v | Left e => writeSTRef err (Just e)
        ifST (amount > 0) (modifySTRef roots (v ::)) $
          unlessST (pinned v) $ do
            def <- lookupNodeST arena v
            case maybe [] loanParents def of
              [] => writeSTRef err (Just ("no live root for v" ++ show v))
              ps => pushAllWorklist pending ps)
      Nothing <- readSTRef err | Just e => pure (Left e)
      x :: xs <- readSTRef roots | [] => pure (Left ("unbacked suspension of v" ++ show u))
      pure (Right (Via x xs))

rebindLoansST : STNatMap s UOpId -> FrameLayout table 0 ->
                ST s (Maybe (List (UOpId, (UOpId, List UOpId))))
rebindLoansST names row =
  mapStrictST bind (mapMaybe loan row.saved)
  where
    loan : Spill table -> Maybe (UOpId, UOpId, List UOpId)
    loan f = case f.role of
      Via x xs => Just (f.source, x, xs)
      _ => Nothing
    bind : (UOpId, UOpId, List UOpId) -> ST s (Maybe (UOpId, (UOpId, List UOpId)))
    bind (v, x, xs) = do
      Just v' <- lookupNatMap names v | Nothing => pure Nothing
      Just x' <- lookupNatMap names x | Nothing => pure Nothing
      Just xs' <- mapStrictST (lookupNatMap names) xs | Nothing => pure Nothing
      pure (Just (v', (x', xs')))

export
splitOneCyclicCallSiteST : Nat -> Nat -> Nat -> StrMap SccMember -> LayoutTable -> Fragment ->
                           (UOpId -> Bool) -> (g : FnGraph) -> CallCredits g ->
                           UOpId -> ST s (Either String SplitResult)
splitOneCyclicCallSiteST sccId next newContFnIdx memMap layouts (Built fg0 grants via)
                         pinned g ledger site = do
  let original = g.fnName
  let credits = \v => either (Left . show) Right (remainingCredit ledger site v)
  let nextTag = S next
  callerArena <- loadFnArenaST fg0
  nCap <- readSTRef callerArena.nextNode
  rCap <- readSTRef callerArena.nextRgn
  let stale = pure (Left (fg0.fnName ++ ": missing recursive call v" ++ show site))
  Just callNd <- lookupNodeST callerArena site | Nothing => stale
  let InstCall name = callNd.instr | _ => stale
  let Just calleeMem = smLookup name memMap | Nothing => stale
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
          whenST (not (requiresCredit (\ty => isTrackedLayoutTy ty layouts) un.ty)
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

  capMetaRev <- newSTRef (the (List (CapMeta layouts)) [])
  missing <- newSTRef (the (Maybe String) Nothing)
  forRangeST 0 capsLen (\i => do
    Nothing <- readSTRef missing | Just _ => pure ()
    mU <- readSTVec capsVec i
    whenJustST mU (\u => do
      stillCap <- testBitST capBS u
      whenST stillCap $ do
        Just t <- lookupValueTyST callerArena.nodeMap callerArena.argMap u
          | Nothing => writeSTRef missing (Just ("missing capture v" ++ show u))
        Right role <- ifST (requiresCredit (\ty => isTrackedLayoutTy ty layouts) t)
                        (roleST callerArena nCap pinned credits u) (pure (Right Plain))
          | Left e => writeSTRef missing (Just e)
        modifySTRef capMetaRev (MkCapMeta u t role (frameSizeAlign layouts t) Refl ::)))
  Nothing <- readSTRef missing
    | Just e => pure (Left (original ++ " at v" ++ show callId ++ ": " ++ e))
  rawMetas <- readSTRef capMetaRev
  let sortedMetas = sortCapMetasDesc (reverse rawMetas)
  let (frame, unitCaps) = packCapMetas sortedMetas 0
  let Just fits = encodeFrame frame (S next)
    | Nothing => pure (Left (fg0.fnName ++ ": frame size or tag exceeds signed i64"))
  let contName   = "__idr_cont_s" ++ show sccId ++ "_k" ++ show nextTag

  -- 4. Build continuation `FnGraph` (`contArena`) in O(N + R + E)
  contArena <- newEmptyFnArenaST contName TUnit (nCap + 8) (rCap + 2)
  nodeRemap <- newSTNatMap nCap
  let captured = map (\slot => (slot.ty, slotMode slot.role)) frame.saved
  actuals <- bindFrameArgsST contArena (captured ++ [(callRetTy, Owned)])
  forEachST (zip (map (.source) frame.saved ++ [callId]) actuals)
    (uncurry (insertNatMap nodeRemap))
  Just aliases <- rebindLoansST nodeRemap frame
    | Nothing => pure (Left (original ++ ": missing backing slot for local loan"))
  let Just (pairs ** rights) = checkSaved ledger frame fits
    | Nothing => pure (Left (original ++ ": partial or duplicated destination"))
  forEachST unitCaps (\(u, t) => do
    cNew <- emitEmptyST contArena t
    insertNatMap nodeRemap u cNew)

  -- Reserve the entire destination namespace before resolving forward
  -- edges. No partially relocated node or region enters the new graph.
  let failed : String -> ST s (Either String SplitResult)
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
  let body = prelude ++ tail
  forEachST body (\nd => do
    nid <- allocFreshNodeIdST contArena
    insertNatMap nodeRemap nd.nodeId nid)
  Just code <- mapStrictST (relocateNodeST nodeRemap rgnRemap) body
    | Nothing => failed "incomplete node, source or instruction relocation"
  Just children <- mapStrictST (relocateRegionST nodeRemap rgnRemap) regions
    | Nothing => failed "incomplete region, parent or statement relocation"
  Just stmts <- mapStrictST (lookupNatMap nodeRemap . (.nodeId)) prelude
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
  let contRec = MkContRec (S next) callRetTy layouts frame contName newContFnIdx g.fnName callId pairs rights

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
  tcId <- emitFrameTailCallST callerArena rgnId tailArgs calleeMem.frName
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
