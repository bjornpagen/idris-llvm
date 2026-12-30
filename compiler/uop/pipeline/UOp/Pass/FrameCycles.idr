-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Interprocedural call-graph Tarjan SCC detection for non-tail recursive call
||| cycles, contiguous LIFO frame layout, capture binding, return dispatchers
||| with pure-continuation inlining, and cyclic SCC lowering in `Linear.ST`.
module UOp.Pass.FrameCycles

import Data.Vect
import Data.DPair
import Data.List
import Data.Maybe
import Data.Nat
import Data.SortedMap as SM
import Data.SortedSet as SS
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Id.Numbered
import UOp.Module
import UOp.Op
import UOp.Typed
import UOp.Types
import UOp.Pass.Destination
import UOp.Pass.ExpandReuse
import UOp.Pass.Graph
import UOp.Pass.Layout
import UOp.Pass.STTables
import public UOp.Pass.Tail.Loop
import UOp.TargetProofs

%hide Prelude.(>>)
%hide UOp.Id.Numbered.fromInteger
%default total

-- Frame-cycle planning statistics, roles, and public spill/activation types

public export
record FrameStats where
  constructor MkFrameStats
  frameCyclesFound, frameOpsMarked : Nat

public export
Eq FrameStats where
  a == b = a.frameCyclesFound == b.frameCyclesFound && a.frameOpsMarked == b.frameOpsMarked

public export
Show FrameStats where
  show s = "FrameStats{cycles=" ++ show s.frameCyclesFound ++ ", frameOps=" ++ show s.frameOpsMarked ++ "}"

public export
data FrameRole = Direct | Overflow | Shadowed | Shared

public export
data SpillRole = Plain | Held Nat | Pinned | Via UOpId (List UOpId)

public export
data Continuation = Sentinel FnId | Inlined | Continue FnId

public export slotMode : SpillRole -> OwnershipMode
slotMode Pinned = Borrow; slotMode (Via _ _) = Borrow; slotMode _ = Owned

frameSizeAlign : LayoutTable -> Ty -> SizeAlign
frameSizeAlign layouts = sizeAlignUsing (\sid => case findSum sid layouts of
  Just si => case (si.repr, si.ctors) of
    (SLZeroWord, [MkCtorLayout _ (CRAtomZero [])]) => MkSizeAlign 0 A1
    (SLZeroWord, _) => MkSizeAlign 1 A1
    _ => sumReprSizeAlign si.repr
  Nothing => MkSizeAlign wordBytes A8)

frameSize : LayoutTable -> Ty -> Nat
frameSize layouts t = (frameSizeAlign layouts t).byteSize

public export
record Spill (0 table : LayoutTable) where
  constructor Save
  source : UOpId
  offset : Nat
  ty     : Ty
  role   : SpillRole
  origin : SlotOrigin
  0 aligned : MultipleOf (alignBytes (frameSizeAlign table ty).align) offset

0 physical : {0 table : LayoutTable} -> Spill table -> FieldSlot
physical (Save u off t _ _ aligned) =
  MkFieldSlot u.ordinal off (frameSize table t) (frameSizeAlign table t).align
              (isHeapDmpPtrWithReprs (\sid => map (.repr) (findSum sid table)) t) t aligned

export
record FrameLayout (0 table : LayoutTable) (0 cursor : Nat) where
  constructor PackedFrame
  tagOff : Nat
  saved  : List (Spill table)
  0 tagAligned : Aligned8 tagOff
  0 valid : SlotsValid cursor tagOff (map (UOp.Pass.FrameCycles.physical {table}) saved)

frameBytes : FrameLayout table 0 -> Nat
frameBytes f = f.tagOff + wordBytes

representable : FrameLayout table 0 -> Nat -> Bool
representable f k =
  let limit = widthSignBit W64 in cast (frameBytes f) < limit && cast k < limit

export
data Encoded : (0 f : FrameLayout table 0) -> (0 k : Nat) -> Type where
  Fits : (0 ok : representable f k = True) -> Encoded f k

encodeFrame : (f : FrameLayout table 0) -> (k : Nat) -> Maybe (Encoded f k)
encodeFrame f k with (representable f k) proof ok
  _ | False = Nothing
  _ | True  = Just (Fits ok)

public export
record Activation (0 table : LayoutTable) where
  constructor Activated
  caller       : FnId
  site         : UOpId
  original     : FnId
  callId       : UOpId
  tag          : Nat
  packet       : FrameLayout table 0
  0 fits       : Encoded packet tag
  dispatch     : FnId
  arm          : RegionId
  continuation : Continuation
  stores, loads, actuals : List UOpId
  destinations : List (UOpId, UOpId)

namespace Activation
  export (.fields) : {0 table : LayoutTable} -> Activation table -> List (Spill table)
  (.fields) a = a.packet.saved
  export (.bytes) : {0 table : LayoutTable} -> Activation table -> Nat
  (.bytes) a = frameBytes a.packet
  export (.tagOffset) : {0 table : LayoutTable} -> Activation table -> Nat
  (.tagOffset) a = a.packet.tagOff

public export
record Fragment (0 table : LayoutTable) where
  constructor Built
  graph : FnGraph
  pins  : List (UOpId, List UOpId)
  via   : List (UOpId, (UOpId, List UOpId))

plain : {0 table : LayoutTable} -> FnGraph -> Fragment table
plain f = Built f [] []

public export
data FrameError = BrokenFrame String VerifyError | UnpaidFrame String OwnershipError
                | FrameTooWide String | MissingMember FnId

export
Show FrameError where
  show (BrokenFrame fn err) = "@" ++ fn ++ ": " ++ show err
  show (UnpaidFrame fn err) = "@" ++ fn ++ ": " ++ show err
  show (FrameTooWide fn)    = fn ++ ": frame size or tag exceeds signed i64"
  show (MissingMember i)    = "missing SCC member #" ++ show i

export
data FrameLoans : (0 table : LayoutTable) -> (0 sigs : Callees) -> (0 originalGraph : UIRModule) ->
                  (0 credits : Counted table sigs originalGraph) -> (0 m : UIRModule) -> Type where
  Delivered : List (Activation table) -> FnFacts FrameRole -> (rows : List (Fragment table)) ->
              (0 exact : map Fragment.graph rows = m.fns) ->
              (0 roots : m.roots = originalGraph.roots) ->
              (0 sums : m.sums = originalGraph.sums) ->
              (0 closures : m.closures = originalGraph.closures) ->
              (delta : DeltaRow originalGraph.fns m.fns) ->
              FrameLoans table sigs originalGraph credits m

export activations : {0 table : LayoutTable} -> {0 sigs : Callees} -> {0 originalGraph : UIRModule} ->
  {0 credits : Counted table sigs originalGraph} -> FrameLoans table sigs originalGraph credits m -> List (Activation table)
activations (Delivered xs _ _ _ _ _ _ _) = xs
export frameRoles : {0 table : LayoutTable} -> {0 sigs : Callees} -> {0 originalGraph : UIRModule} ->
  {0 credits : Counted table sigs originalGraph} -> FrameLoans table sigs originalGraph credits m -> FnFacts FrameRole
frameRoles (Delivered _ roles _ _ _ _ _ _) = roles
export fragments : {0 table : LayoutTable} -> {0 sigs : Callees} -> {0 originalGraph : UIRModule} ->
  {0 credits : Counted table sigs originalGraph} -> FrameLoans table sigs originalGraph credits m -> List (Fragment table)
fragments (Delivered _ _ rows _ _ _ _ _) = rows
export 0 frameGraphsExact : {0 table : LayoutTable} -> {0 sigs : Callees} -> {0 originalGraph : UIRModule} ->
  {0 credits : Counted table sigs originalGraph} -> (loans : FrameLoans table sigs originalGraph credits m) ->
  map Fragment.graph (fragments loans) = m.fns
frameGraphsExact (Delivered _ _ _ exact _ _ _ _) = exact
export 0 frameRoots : {0 table : LayoutTable} -> {0 sigs : Callees} -> {0 originalGraph : UIRModule} ->
  {0 credits : Counted table sigs originalGraph} -> FrameLoans table sigs originalGraph credits m -> m.roots = originalGraph.roots
frameRoots (Delivered _ _ _ _ roots _ _ _) = roots
export frameDelta : {0 table : LayoutTable} -> {0 sigs : Callees} -> {0 originalGraph : UIRModule} ->
  {0 credits : Counted table sigs originalGraph} -> {0 m : UIRModule} ->
  FrameLoans table sigs originalGraph credits m -> DeltaRow originalGraph.fns m.fns
frameDelta (Delivered _ _ _ _ _ _ _ d) = d
export 0 frameModuleShape : {0 table : LayoutTable} -> {0 sigs : Callees} -> {0 originalGraph : UIRModule} ->
  {0 credits : Counted table sigs originalGraph} -> {0 m : UIRModule} ->
  FrameLoans table sigs originalGraph credits m ->
  MkUIRModule m.roots m.nextFn originalGraph.sums originalGraph.closures m.fns = m
frameModuleShape {m = MkUIRModule _ _ _ _ _} (Delivered _ _ _ _ _ Refl Refl _) = Refl

public export nativeFastBudget : Nat
nativeFastBudget = 192

-- Private frame-lowering state, packer, and IR helpers

visitST : (a -> ST s (Either e ())) -> List a -> ST s (Either e ())
visitST _ [] = pure (Right ())
visitST step (x :: xs) = step x >>= \case Left err => pure (Left err); Right () => visitST step xs

emitConstI64ST : STFnArena s -> RegionId -> Integer -> ST s UOpId
emitConstI64ST arena r val =
  appendFreshPureST arena (TInt W64 Signed) r [] (InstConst (CBits W64 Signed (maskBits W64 val)))

emitFrameOpST : STFnArena s -> RegionId -> (ty : Ty) -> (fk : FrameKind) -> (field : Nat) ->
                (xs : List UOpId) -> {auto 0 arity : frameArity fk = length xs} ->
                {auto 0 result : Concludes (InstFrameOp fk field) ty} -> ST s UOpId
emitFrameOpST arena r ty fk bytesOrOff srcs {arity} =
  appendFreshStmtST arena ty r srcs (InstFrameOp fk bytesOrOff) {arity}

emitSubI64ST : STFnArena s -> RegionId -> UOpId -> Nat -> ST s UOpId
emitSubI64ST arena r lhs imm = do
  cId <- emitConstI64ST arena r (cast imm)
  appendFreshPureST arena (TInt W64 Signed) r [lhs, cId] (InstAlu AluSub)

emitEmptyST : LayoutTable -> STFnArena s -> Ty -> ST s (Maybe UOpId)
emitEmptyST _ arena TUnit = Just <$> appendFreshPureST arena TUnit rootId [] (InstConst CUnit)
emitEmptyST table arena (TSum sid) = case findSum sid table of
  Just si => case (si.repr, si.ctors) of
    (SLZeroWord, [MkCtorLayout cid (CRAtomZero [])]) => Just <$> appendFreshPureST arena (TSum sid) rootId [] (InstConst (CAtom sid cid))
    _ => pure Nothing
  Nothing => pure Nothing
emitEmptyST _ _ _ = pure Nothing

withLoopInitST : STFnArena s -> RegionId -> Maybe ConstVal -> List UOpId -> ST s (List UOpId)
withLoopInitST _ _ Nothing args = pure args
withLoopInitST arena r (Just iCv) args = do
  ic <- appendFreshPureST arena (constTy iCv) r [] (InstConst iCv)
  pure (ic :: args)

isCheapRematOp : UOpNode -> Bool
isCheapRematOp nd = nd.ty /= TBig && case nd.instr of
  InstWhere => True
  InstCast cop => not (castNeedsFinGuard cop nd.ty) && elem cop (the (List CastOp) [CastZExt, CastSExt, CastTrunc, CastBitcast])
  InstAlu aop  => elem aop (the (List AluOp) [AluNeg, AluBitNot, AluNot, AluAdd, AluSub, AluAnd, AluOr, AluXor,
                            AluShlU, AluShrU, AluEq, AluNe, AluSLt, AluSLe, AluULt, AluULe, AluMin, AluMax])
  _ => False

record CapMeta (0 table : LayoutTable) where
  constructor MkCapMeta
  capUid    : UOpId
  capTy     : Ty
  capMode   : SpillRole
  capOrigin : SlotOrigin
  capSA     : SizeAlign
  0 exact   : capSA = frameSizeAlign table capTy

prependCap : {0 table : LayoutTable} -> (0 cur : Nat) -> (m : CapMeta table) ->
             (off : Nat) -> (0 after : LTE cur off) ->
             (0 aligned : MultipleOf (alignBytes m.capSA.align) off) ->
             FrameLayout table (off + m.capSA.byteSize) -> FrameLayout table cur
prependCap cur (MkCapMeta u t mode orig _ Refl) off after aligned (PackedFrame end fields tagAligned valid) =
  PackedFrame end (Save u off t mode orig aligned :: fields) tagAligned (SVCons after valid)

packCapMetas : List (CapMeta table) -> (cur : Nat) -> (FrameLayout table cur, List (UOpId, Ty))
packCapMetas [] cur =
  (PackedFrame (alignUp cur A8) [] (alignUpAligned cur A8) (SVNil (alignUpGe cur A8)), [])
packCapMetas (c :: cs) cur =
  if c.capSA.byteSize == 0
    then let (frame, empty) = packCapMetas cs cur in (frame, (c.capUid, c.capTy) :: empty)
    else let (frame, empty) = packCapMetas cs (alignUp cur c.capSA.align + c.capSA.byteSize)
         in (prependCap cur c (alignUp cur c.capSA.align) (alignUpGe cur c.capSA.align) (alignUpAligned cur c.capSA.align) frame, empty)

savedDestination : Maybe (UOpId, UOpId) -> FrameLayout table 0 -> Maybe (List (UOpId, UOpId))
savedDestination Nothing _ = Just []
savedDestination (Just (root, current)) row =
  let slots = map (\f => (f.source, f.role)) row.saved
  in case (lookup root slots, lookup current slots) of
    (Nothing, Nothing) => Just []
    (Just (Held 1), Just (Held 1)) => Just [(root, current)]
    _ => Nothing

record SccMember (0 table : LayoutTable) where
  constructor MkSccMember
  self, framed, overflow, dispatcher : FnId
  name                               : String
  fast                               : Maybe (FnId, Nat)
  origParams                         : List (Ty, OwnershipMode)
  retTy                              : Ty
  retLayout                          : FrameLayout table 0
  0 retFits                          : Encoded retLayout 0
  loopInit                           : Maybe ConstVal

record ContRec (0 table : LayoutTable) where
  constructor MkContRec
  tag          : Nat
  retTy        : Ty
  frame        : FrameLayout table 0
  0 fits       : Encoded frame tag
  contName     : String
  resume       : FnId
  original     : FnId
  callId       : UOpId
  destinations : List (UOpId, UOpId)

canInline : ContRec table -> Bool
canInline c = allList (\slot => case slot.role of Plain => True; _ => False) c.frame.saved

record SaveSite (0 table : LayoutTable) where
  constructor MkSaveSite
  terminal : UOpId
  actuals  : List UOpId
  cont     : ContRec table
  stores   : List UOpId

savePin : SaveSite table -> (UOpId, List UOpId)
savePin sv = (sv.terminal, sv.actuals)

copySaveST : {0 table : LayoutTable} -> STMap UOpId s UOpId -> SaveSite table -> ST s (Either OwnershipError (SaveSite table))
copySaveST names (MkSaveSite term actuals cont stores) = do
  let copied = orMissing (`ErrUnverifiedCredit` CFMissingSuspensionSource) (lookupST names)
  Right term' <- copied term | Left err => pure (Left err)
  Right actuals' <- mapCheckedST copied actuals | Left err => pure (Left err)
  map (map (MkSaveSite term' actuals' cont)) (mapCheckedST copied stores)

record ReturnGroup (0 table : LayoutTable) (0 s : Type) where
  constructor Returns
  dispatcher : FnId; name : String; retTy : Ty
  retLayout : FrameLayout table 0
  0 retFits : Encoded retLayout 0
  callers : STRef s (List (SccMember table))
  resumes : STRef s (List (ContRec table, FnGraph))

data FrameSlot : (0 table : LayoutTable) -> (0 sigs : Callees) -> Type where
  Original  : (g : FnGraph ** CallCredits table sigs g) -> FrameSlot table sigs
  Generated : Fragment table -> FrameSlot table sigs

install : {0 table : LayoutTable} -> {0 sigs : Callees} -> STMap FnId s (FrameSlot table sigs) -> Fragment table -> ST s ()
install fns row = insertST fns row.graph.fnId (Generated row)

inCycle : SM.SortedMap FnId (SccMember table) -> UOpNode -> Bool
inCycle members n = case directCall n of
  Just ct => isJust (SM.lookup ct.callee members)
  Nothing => False

checkNoCycleCalls : SM.SortedMap FnId (SccMember table) -> FnGraph -> Either FrameError ()
checkNoCycleCalls members fg = case find (inCycle members) fg.nodes of
  Just n  => Left (BrokenFrame fg.fnName (ErrPhaseViolation PhPostFrames n.op n.nodeId))
  Nothing => Right ()

allocLabelST : STRef s (SS.SortedSet String) -> String -> ST s String
allocLabelST labels stem = do
  used <- readSTRef labels
  let nm = freshLabel used stem
  writeSTRef labels (SS.insert nm used)
  pure nm

ensureResultST : Nat -> STRef s (Bound Functions) -> STRef s (SS.SortedSet String) -> (layouts : LayoutTable) ->
                 STVec s (ReturnGroup layouts s) -> Ty -> ST s (Maybe (ReturnGroup layouts s))
ensureResultST sccId next labels layouts vec ty = do
  rows <- toListSTVec vec
  case find (\r => r.retTy == ty) rows of
    Just r => pure (Just r)
    Nothing => do
      let layout = fst (packCapMetas [MkCapMeta (fst (allot emptyBound)) ty (if requiresCredit layouts ty then Held 1 else Plain) noSlotOrigin (frameSizeAlign layouts ty) Refl] 0)
      Just ok <- pure (encodeFrame layout 0) | Nothing => pure Nothing
      nm <- allocLabelST labels ("__idr_ret_s" ++ show sccId ++ "_r" ++ show (length rows))
      let row = Returns !(allotST next) nm ty layout ok !(newSTRef []) !(newSTRef [])
      ignore (pushSTVec vec row); pure (Just row)

-- 1. Entry wrapper, bounded native trampoline, and bounded native worker

canRunNativeFast : FnGraph -> Bool
canRunNativeFast fg = isJust (fastRootRegion fg)
  && not (anyList (\nd => nd.instr == InstHole HoleRoot || nd.op == OpFrameOp) fg.nodes)
  && not (anyList (isValueSubRgnKind . (.kind)) fg.regions)

buildEntryWrapperST : (table : LayoutTable) -> STRef s (SS.SortedSet String) -> SccMember table ->
                      ST s (Either FrameError (FnGraph, UOpId, List UOpId))
buildEntryWrapperST table labels m = do
  entryName <- case m.fast of
    Nothing => pure m.name
    Just _  => allocLabelST labels (m.name ++ "__slow")
  arena <- newEmptyFnArenaST m.overflow entryName m.retTy
  params <- mapListST (uncurry (freshArgST arena)) m.origParams
  args <- withLoopInitST arena rootId m.loopInit (map argId params)
  let bytes = frameBytes m.retLayout
  base <- emitFrameOpST arena rootId (TInt W64 Signed) FramePush bytes []
  zero <- emitConstI64ST arena rootId 0
  mark <- emitFrameOpST arena rootId TUnit FrameFieldStore m.retLayout.tagOff [base, zero]
  call <- appendFreshStmtST arena TUnit rootId args (InstCall m.framed)
  mRes <- case m.retLayout.saved of
    [] => map (map (\v => (v, the (List UOpId) []))) (emitEmptyST table arena m.retTy)
    slot :: _ => emitFrameOpST arena rootId slot.ty FrameFieldLoad slot.offset [base] {result = Refl} >>= \v => pure (Just (v, [v]))
  case mRes of
    Nothing => pure (Left (FrameTooWide m.name))
    Just (result, loads) => do
      pop <- emitFrameOpST arena rootId TUnit FramePop bytes []
      exit <- appendFreshTermST arena rootId [result] InstReturn
      putRegionST arena (MkRegionNode rootId Nothing RgnFnBody params [] (base :: mark :: call :: loads ++ [pop]) exit)
      pure (Right (!(freezeFnArenaST arena), call, loads))

buildFastTrampolineST : SccMember table -> FnId -> ST s FnGraph
buildFastTrampolineST m fast = do
  arena <- newEmptyFnArenaST m.self m.name m.retTy
  params <- mapListST (uncurry (freshArgST arena)) m.origParams
  cId <- appendFreshPureST arena (TInt W32 Unsigned) rootId [] (InstConst (CBits W32 Unsigned (maskBits W32 (cast nativeFastBudget))))
  tcId <- appendFreshTermST arena rootId (map argId params ++ [cId]) (InstTailCall fast)
  putRegionST arena (MkRegionNode rootId Nothing RgnFnBody params [] [] tcId)
  freezeFnArenaST arena

-- Mirror `PieceLayout.canMustTailRet` without creating a Pass -> Emit cycle:
-- returns that may use `sret` (`RetainFrame`) must decrement the fast budget.
canReplaceFastTail : LayoutTable -> Ty -> Bool
canReplaceFastTail lays ty =
  maybe False (<= hwResultLeaves lays.target) (go (S lays.sumCount) [] ty)
  where
    mutual
      sumLeaves : Nat -> List Nat -> List Ty -> Maybe Nat
      sumLeaves _ _ [] = Just 0
      sumLeaves k seen (t :: ts) = do
        a <- go k seen t
        b <- sumLeaves k seen ts
        pure (a + b)

      go : Nat -> List Nat -> Ty -> Maybe Nat
      go _ _ TBuilder = Just 4
      go _ _ (TProd []) = Just 1
      go k seen (TProd ts) = sumLeaves k seen ts
      go Z _ (TSum _) = Nothing
      go (S k) seen (TSum sid) =
        if elem sid seen then Nothing
        else do
          si <- findSum sid lays
          case si.repr of
            SLInlineProd fields _ => sumLeaves k (sid :: seen) (map Builtin.snd fields)
            SLInlineOption _ _ fields _ => map S (sumLeaves k (sid :: seen) (map Builtin.snd fields))
            SLInlineEither a _ b _ _ => [| S ([| max (go k (sid :: seen) a) (go k (sid :: seen) b) |]) |]
            _ => Just 1
      go _ _ (TVec n _) = Just (max 1 n)
      go _ _ _ = Just 1

buildFastWorker : (layouts : LayoutTable) -> String -> FnGraph -> SccMember layouts -> (FnId, Nat) ->
                  SM.SortedMap FnId (SccMember layouts) -> Maybe FnGraph
buildFastWorker layouts fastName source m (ownWorker, ownGroup) members = do
  oldRoot <- fastRootRegion source
  let ([bId, swId, slowCallId, slowRetId, oneId, decId], capN) = allotAll 6 (definitionCapacity source)
      ([rEntry, rSlow], _) = allotAll 2 (regionCapacity source)
      isTrmcWorker = anyList (\nd => nd.op == OpHole) source.nodes
      avoidMustTail = not isTrmcWorker &&
                      (canAccumulateOnTarget layouts.target layouts source.retTy ||
                       not (canReplaceFastTail layouts source.retTy))
      rBody = source.root
      origArgs = oldRoot.args
      budgetArg = MkBlockArg bId (TInt W32 Unsigned) Owned
      entryRgn = MkRegionNode rEntry Nothing RgnFnBody (origArgs ++ [budgetArg]) [] [] swId
      swNode = (mkTermNode swId rEntry [bId] (InstSwitch [(0, rSlow)] rBody)).node
      emitTransfer : RegionId -> UOpId -> UOpId -> FnId -> List UOpId -> (List UOpNode, Maybe UOpId)
      emitTransfer r callId retId tgt args =
        if avoidMustTail
          then ([(mkStmtNode callId source.retTy r args (InstCall tgt) {result = Refl}).node,
                 (mkTermNode retId r [callId] InstReturn).node], Just callId)
          else ([(mkTermNode callId r args (InstTailCall tgt)).node], Nothing)
  let (slowNodes, slowStmt) = emitTransfer rSlow slowCallId slowRetId m.overflow (map argId origArgs)
      slowRgn = MkRegionNode rSlow (Just rEntry) RgnSwitchArm [] [] (maybe [] pure slowStmt) (if avoidMustTail then slowRetId else slowCallId)
      oneNode = (mkPureNode oneId (TInt W32 Unsigned) rBody [] (InstConst (CBits W32 Unsigned 1))).node
      decNode = (mkPureNode decId (TInt W32 Unsigned) rBody [bId, oneId] (InstAlu AluSub)).node
      callee : UOpId -> FnId -> List UOpId -> (FnId, List UOpId)
      callee budget fn args = case SM.lookup fn members >>= (.fast) of
        Just (peerWorker, peerGroup) => if peerGroup == ownGroup then (peerWorker, args ++ [budget]) else (fn, args)
        Nothing => (fn, args)
  let (_, revBody, termCalls) = foldl (\(nxt, acc, terms), nd => case nd.instr of
        InstCall fn => (nxt, uncurry (retargetCall nd) (callee decId fn nd.src) :: acc, terms)
        InstTailCall fn =>
          let (target, args) = callee (if avoidMustTail then decId else bId) fn nd.src in
          if avoidMustTail then
            let (call, next) = allot nxt
                (ns, _) = emitTransfer nd.home call nd.nodeId target args
            in (next, reverseOnto acc ns, SM.insert nd.nodeId call terms)
          else (nxt, uncurry (retargetCall nd) (target, args) :: acc, terms)
        _ => (nxt, nd :: acc, terms)) (capN, the (List UOpNode) [], SM.empty) source.nodes
      bodyNodes = reverse revBody
      usesDec = anyList (elem decId . (.src)) bodyNodes
      rewriteRgn : RegionNode -> RegionNode
      rewriteRgn rn =
        let rn1 = maybe rn (\cid => { stmts $= (++ [cid]) } rn) (SM.lookup rn.term termCalls)
        in if rn1.rgnId == rBody
             then { parent := Just rEntry, kind := RgnSwitchArm, args := [] } rn1
             else rn1
      extra = if usesDec then (swNode :: slowNodes) ++ [oneNode, decNode] else swNode :: slowNodes
  Just (MkFnGraph ownWorker fastName source.retTy rEntry (extra ++ bodyNodes)
                  (entryRgn :: slowRgn :: map rewriteRgn source.regions))

-- 2. Pure single-region continuation inlining & return dispatcher

tryInlinePureContST : RegionId -> List UOpId -> FnGraph -> STFnArena s ->
                       ST s (Either VerifyError (Maybe UOpId))
tryInlinePureContST rArm contArgs cfg dfgArena = do
  let kept = pureST {s} (the (Either VerifyError (Maybe UOpId)) (Right Nothing))
  let [root] = cfg.regions | _ => kept
  let True = null root.stmts && null root.decls && length root.args == length contArgs | False => kept
  let body = cfg.nodes
  let Just exit = lookupNode root.term body | Nothing => pure (Left (ErrMissingNode root.term))
  let True = exit.op == OpTailCall && allList (\n => n.nodeId == root.term || floatingRecipe n) body
    | False => kept
  subσ <- fromListNatMap (definitionCapacity cfg) (zip root.params contArgs)
  forEachST body (numberValueST dfgArena.nextNode subσ . (.nodeId))
  scopes <- fromListNatMap (regionCapacity cfg) [(root.rgnId, rArm)]
  Right code <- mapCheckedST (relocateNodeST subσ scopes) body | Left err => pure (Left err)
  forEachST code (putNodeST dfgArena)
  map (map Just) (orMissing ErrMissingNode (lookupST subσ) root.term)

buildRetDispatcherST : {0 sigs : Callees} -> (table : LayoutTable) -> STRef s (SS.SortedSet String) -> ReturnGroup table s ->
                       STMap FnId s (FrameSlot table sigs) -> STNatMap s (FnId, RegionId, Continuation, List UOpId) ->
                       STVec s (Activation table) -> ST s (Either FrameError (Fragment table))
buildRetDispatcherST tbl labels group fns arms evidence = do
  let retTy = group.retTy
  conts <- map reverse (readSTRef group.resumes)
  dfgArena <- newEmptyFnArenaST group.dispatcher group.name TUnit
  arg <- freshArgST dfgArena retTy Owned
  let vVal = arg.argId
  top <- emitFrameOpST dfgArena rootId (TInt W64 Signed) FrameTop 0 []
  ptr <- emitSubI64ST dfgArena rootId top wordBytes
  selTag <- emitFrameOpST dfgArena rootId (TInt W64 Signed) FrameFieldLoad 0 [ptr]

  -- Arm 0: external caller sentinel frame
  rSent <- allotST dfgArena.nextRgn
  stores <- case group.retLayout.saved of
    [] => pure []
    slot :: _ => do
      base <- emitSubI64ST dfgArena rSent top (frameBytes group.retLayout)
      store <- emitFrameOpST dfgArena rSent TUnit FrameFieldStore slot.offset [base, vVal]
      pure [store]
  entries <- map reverse (readSTRef group.callers)
  Right _ <- visitST (\m => do
    Right (wrapper, call, loads) <- buildEntryWrapperST tbl labels m | Left err => pure (Left err)
    whenJustST m.fast (\(fw, _) => install fns (plain !(buildFastTrampolineST m fw)))
    install fns (plain wrapper)
    ignore (pushSTVec evidence (Activated m.overflow call m.self call 0 m.retLayout m.retFits
                                          m.dispatcher rSent (Sentinel m.framed) stores loads
                                          (map (const vVal) stores) []))
    pure (Right ())) entries | Left err => pure (Left err)
  uConst <- appendFreshPureST dfgArena TUnit rSent [] (InstConst CUnit)
  sentRet <- appendFreshTermST dfgArena rSent [uConst] InstReturn
  putRegionST dfgArena (MkRegionNode rSent (Just rootId) RgnSwitchArm [] [] stores sentRet)

  -- Continuation arms
  restored <- newSTRef (the (List (UOpId, List UOpId)) [])
  Right contArms <- mapCheckedST (\(cr, body) => do
    rArm <- allotST dfgArena.nextRgn
    let bytes = frameBytes cr.frame
    base <- emitSubI64ST dfgArena rArm top bytes
    pins <- newSTRef (the (List UOpId) [])
    loaded <- mapListST (\slot => do
      v <- emitFrameOpST dfgArena rArm slot.ty FrameFieldLoad slot.offset [base] {result = Refl}
      whenST (slotMode slot.role == Borrow) (modifySTRef pins (v ::))
      pure v) cr.frame.saved
    pop <- emitFrameOpST dfgArena rArm TUnit FramePop bytes []
    let contArgs = loaded ++ [vVal]
    Right target <- ifST (canInline cr) (tryInlinePureContST rArm contArgs body dfgArena) (pure (Right Nothing))
      | Left err => pure (Left (BrokenFrame cr.contName err))
    (exit, action) <- case target of
      Just t => deleteST fns cr.resume >> pure (t, Inlined)
      Nothing => map (\t => (t, Continue cr.resume)) (appendFreshTermST dfgArena rArm contArgs (InstTailCall cr.resume))
    putRegionST dfgArena (MkRegionNode rArm (Just rootId) RgnSwitchArm [] [] (loaded ++ [pop]) exit)
    pinList <- readSTRef pins
    unlessST (null pinList) (modifySTRef restored ((exit, pinList) ::))
    insertST arms cr.tag (group.dispatcher, rArm, action, loaded)
    pure (Right (cast cr.tag, rArm))) conts | Left err => pure (Left err)

  rDef <- allotST dfgArena.nextRgn
  drops <- ifST (requiresCredit tbl retTy)
    (map (\u => [u]) (appendFreshStmtST dfgArena TUnit rDef [vVal] (InstDrop (dropKindForTy retTy))))
    (pure [])
  failure <- appendFreshTermST dfgArena rDef []
               (InstCrash CrashNoClauseMatched (MkLoc dfgArena.fnName 0 0))
  putRegionST dfgArena (MkRegionNode rDef (Just rootId) RgnSwitchArm [] [] drops failure)
  sw <- appendFreshTermST dfgArena rootId [selTag] (InstSwitch ((0, rSent) :: contArms) rDef)
  putRegionST dfgArena (MkRegionNode rootId Nothing RgnFnBody [arg] [] [top, selTag] sw)
  pure (Right (Built !(freezeFnArenaST dfgArena) !(readSTRef restored) []))

-- 3. Closed accumulator-loop peeling (keeps original UOpIds for CallCredits)

peelAccumLoopInPlaceST : FnGraph -> ST s (FnGraph, Maybe ConstVal)
peelAccumLoopInPlaceST fg = do
  let keep = pureST {s} (fg, the (Maybe ConstVal) Nothing)
  let Just root = fastRootRegion fg | Nothing => keep
  let ([], [(0, body)]) = (root.stmts, root.decls) | _ => keep
  let Just loop = lookupRegion body fg.regions | Nothing => keep
  let Just EnterLoop = transferClass fg.root [] loop | _ => keep
  let acc :: args = loop.args | _ => keep
  let Just jump = lookupNode root.term fg.nodes | Nothing => keep
  let (InstJump target, ini :: rest) = (jump.instr, jump.src) | _ => keep
  let True = target == body && rest == root.params && sameArgumentSpecs args root.args | False => keep
  let Just value = lookupNode ini fg.nodes | Nothing => keep
  let InstConst literal = value.instr | _ => keep
  let True = value.ty == acc.argTy && isImmortalVal value && not (anyList (\n => n.op == OpHole) fg.nodes)
    | False => keep
  regions <- loadRgnTblST fg.regions
  inside <- computeDescRgnsST regions fg.regions (regionCapacity fg) body
  defined <- newSTBitSet (definitionCapacity fg)
  forEachST fg.regions (\r => whenST !(testBitST inside r.rgnId) (forEachST r.params (setBitST defined)))
  forEachST fg.nodes (\n => whenST !(testBitST inside n.home) (setBitST defined n.nodeId))
  True <- allListST (\n => do
    True <- testBitST defined n.nodeId | False => pure True
    True <- allListST (testBitST defined) n.src | False => pure False
    allListST (testBitST inside) (nodeRefRegions n)) fg.nodes | False => keep
  nodes <- filterListST (testBitST defined . (.nodeId)) fg.nodes
  kept <- filterListST (testBitST inside . (.rgnId)) fg.regions
  let retarget : UOpNode -> UOpNode
      retarget n = case n.instr of
        InstJump dest => if dest == body then (mkTermNode n.nodeId n.home n.src (InstTailCall fg.fnId)).node else n
        _ => n
      promote : RegionNode -> RegionNode
      promote r = if r.rgnId == body then {parent := Nothing, kind := RgnFnBody} r else r
  pure ({ root := body, nodes := map retarget nodes, regions := map promote kept } fg, Just literal)

-- 4. Capture classification, packing, and continuation splitting

clearDirtyST : STSet (Id space) s -> STVec s (Id space) -> ST s ()
clearDirtyST bs dirty = do
  n <- lenSTVec dirty
  forRangeST 0 n (\i => do mu <- readSTVec dirty i; whenJustST mu (clearBitST bs))
  clearSTVec dirty

markDirtyST : STSet (Id space) s -> STVec s (Id space) -> Id space -> ST s Bool
markDirtyST bs dirty x = do
  False <- testBitST bs x | True => pure False
  setBitST bs x
  ignore (pushSTVec dirty x)
  pure True

record NodeScratch (0 s : Type) where
  constructor MkNodeScratch
  nCap       : Bound Definitions
  prior      : STSet UOpId s
  priorDirty : STVec s UOpId
  localDefs  : STSet UOpId s
  localDirty : STVec s UOpId
  localWork  : STVec s UOpId
  capBS      : STSet UOpId s
  capDirty   : STVec s UOpId
  constBS    : STSet UOpId s
  constDirty : STVec s UOpId
  rematBS    : STSet UOpId s
  rematDirty : STVec s UOpId
  roleVis    : STSet UOpId s
  roleDirty  : STVec s UOpId
  roleWork   : STVec s UOpId
  users      : STMap UOpId s (List UOpId)
  usersDirty : STVec s UOpId

newNodeScratchST : Bound Definitions -> ST s (NodeScratch s)
newNodeScratchST cap =
  MkNodeScratch cap
    <$> newSTBitSet cap <*> newSTVec 32
    <*> newSTBitSet cap <*> newSTVec 32 <*> newSTVec 32
    <*> newSTBitSet cap <*> newSTVec 32
    <*> newSTBitSet cap <*> newSTVec 32
    <*> newSTBitSet cap <*> newSTVec 16
    <*> newSTBitSet cap <*> newSTVec 16 <*> newSTVec 16
    <*> newSTTable cap <*> newSTVec 32

record SplitScratch (0 s : Type) where
  constructor MkSplitScratch
  rCap        : Bound Regions
  nodesByRgn  : STMap RegionId s (List UOpId)
  inside      : STSet RegionId s
  insideDirty : STVec s RegionId
  outerSeen   : STSet RegionId s
  outerDirty  : STVec s RegionId
  scopes      : STMap RegionId s RegionId
  scopesDirty : STVec s RegionId
  reachSeen   : STSet RegionId s
  reachDirty  : STVec s RegionId
  reachWork   : STVec s RegionId
  remSeen     : STSet RegionId s
  remDirty    : STVec s RegionId
  remWork     : STVec s RegionId
  nodeRef     : STRef s (NodeScratch s)

newSplitScratchST : STFnArena s -> List UOpNode -> Nat -> ST s (SplitScratch s)
newSplitScratchST arena nodes splitCount = do
  rCap <- readSTRef arena.nextRgn
  nCur <- readSTRef arena.nextNode
  nodesByRgn <- newSTTable rCap
  forEachST nodes (\n => consNatMap nodesByRgn n.home n.nodeId)
  ns <- newNodeScratchST (boundAt (nCur.size + 16 * splitCount + 64))
  nodeRef <- newSTRef ns
  MkSplitScratch rCap nodesByRgn
    <$> newSTBitSet rCap <*> newSTVec 16
    <*> newSTBitSet rCap <*> newSTVec 16
    <*> newSTTable rCap <*> newSTVec 16
    <*> newSTBitSet rCap <*> newSTVec 16 <*> newSTVec 16
    <*> newSTBitSet rCap <*> newSTVec 16 <*> newSTVec 16
    <*> pure nodeRef

ensureNodeScratchST : SplitScratch s -> Bound Definitions -> ST s (NodeScratch s)
ensureNodeScratchST sc curSize = do
  ns <- readSTRef sc.nodeRef
  ifST (curSize.size <= ns.nCap.size) (pure ns) $ do
    ns' <- newNodeScratchST (boundAt (max (curSize.size * 2) (curSize.size + 256)))
    writeSTRef sc.nodeRef ns'
    pure ns'

resetSplitScratchST : SplitScratch s -> NodeScratch s -> ST s ()
resetSplitScratchST sc ns = do
  clearDirtyST sc.inside sc.insideDirty
  clearDirtyST sc.outerSeen sc.outerDirty
  nSc <- lenSTVec sc.scopesDirty
  forRangeST 0 nSc (\idx => whenJustST !(readSTVec sc.scopesDirty idx) (deleteST sc.scopes))
  clearSTVec sc.scopesDirty
  clearDirtyST sc.reachSeen sc.reachDirty
  clearSTVec sc.reachWork
  clearDirtyST sc.remSeen sc.remDirty
  clearSTVec sc.remWork
  clearDirtyST ns.prior ns.priorDirty
  clearDirtyST ns.localDefs ns.localDirty
  clearSTVec ns.localWork
  clearDirtyST ns.capBS ns.capDirty
  clearDirtyST ns.constBS ns.constDirty
  clearDirtyST ns.rematBS ns.rematDirty
  nU <- lenSTVec ns.usersDirty
  forRangeST 0 nU (\idx => whenJustST !(readSTVec ns.usersDirty idx) (deleteST ns.users))
  clearSTVec ns.usersDirty

roleST : {0 sigs : Callees} -> STFnArena s -> NodeScratch s -> Bound Definitions -> SplitReads table g -> CallCredits table sigs g ->
         UOpId -> UOpId -> ST s (Either OwnershipError SpillRole)
roleST arena ns cap reads ledger site u = do
  let Right k = remainingCredit ledger site u | Left e => pure (Left e)
  ifST (k > 0) (pure (Right (Held k))) $
    ifST (readableAtSplit reads u) (pure (Right Pinned)) $ do
      let unbacked : UOpId -> OwnershipError
          unbacked v = ErrUnverifiedCredit v CFMissingSuspensionSource
          parents : UOpId -> ST s (Either OwnershipError (List UOpId))
          parents v = map (maybe (Left (unbacked v)) (\ps => if null ps then Left (unbacked v) else Right ps))
                          (map (map loanParents) (lookupNodeST arena v))
          finish : Either OwnershipError SpillRole -> ST s (Either OwnershipError SpillRole)
          finish res = clearDirtyST ns.roleVis ns.roleDirty >> clearSTVec ns.roleWork >> pure res
      Right ps0 <- parents u | Left e => pure (Left e)
      roots <- newSTRef (the (List UOpId) [])
      err <- newSTRef (the (Maybe OwnershipError) Nothing)
      clearSTVec ns.roleWork
      let pushSeed : UOpId -> ST s ()
          pushSeed v =
            ifST (v.ordinal >= cap.size)
              (writeSTRef err (Just (unbacked v)))
              (whenST !(markDirtyST ns.roleVis ns.roleDirty v) (ignore (pushSTVec ns.roleWork v)))
      forEachST ps0 pushSeed
      _ <- whileFuelST (S cap.size) $ do
        Nothing <- readSTRef err | Just _ => pure False
        Just v <- popSTVec ns.roleWork | Nothing => pure False
        case remainingCredit ledger site v of
          Left e => writeSTRef err (Just e) >> pure False
          Right amount =>
            ifST (amount > 0) (modifySTRef roots (v ::) >> pure True) $
              ifST (readableAtSplit reads v) (pure True) $ do
                Right ps <- parents v | Left e => writeSTRef err (Just e) >> pure False
                forEachST ps pushSeed
                pure True
      case !(readSTRef err) of
        Just e => finish (Left e)
        Nothing =>
          ifST (!(lenSTVec ns.roleWork) > 0) (finish (Left (unbacked u))) $ do
            x :: xs <- readSTRef roots | [] => finish (Left (unbacked u))
            finish (Right (Via x xs))

rebindLoansST : STMap UOpId s UOpId -> FrameLayout table 0 ->
                ST s (Either VerifyError (List (UOpId, (UOpId, List UOpId))))
rebindLoansST subσ row = mapCheckedST bind (mapMaybe (\f => case f.role of Via x xs => Just (f.source, x, xs); _ => Nothing) row.saved)
  where
    bind : (UOpId, UOpId, List UOpId) -> ST s (Either VerifyError (UOpId, (UOpId, List UOpId)))
    bind (v, x, xs) = do
      let known = orMissing ErrMissingNode (lookupST subσ)
      Right v' <- known v | Left e => pure (Left e)
      Right x' <- known x | Left e => pure (Left e)
      map (map (\xs' => (v', (x', xs')))) (mapCheckedST known xs)

rewriteFrReturnsST : {0 table : LayoutTable} -> SccMember table -> SM.SortedMap FnId (SccMember table) -> FnGraph ->
                     ST s (Either FrameError (STFnArena s, STSet RegionId s))
rewriteFrReturnsST selfMem memMap frFg0 = do
  arena <- loadFnArenaST frFg0
  rCap <- readSTRef arena.nextRgn
  fnRetBS <- computeFnRetRgnsST arena.rgnMap frFg0.regions rCap
  Right _ <- visitST (\rn => do
    let rid = rn.rgnId
    True <- testBitST fnRetBS rid | False => pure (Right ())
    Just tn <- lookupNodeST arena rn.term | Nothing => pure (Right ())
    case tn.instr of
      InstReturn => case tn.src of
        v :: _ => putNodeST arena (mkTermNode rn.term rid [v] (InstTailCall selfMem.dispatcher)).node >> pure (Right ())
        [] => ifST (selfMem.retTy == TUnit)
          (do retArg <- appendFreshPureST arena TUnit rid [] (InstConst CUnit)
              putNodeST arena (mkTermNode rn.term rid [retArg] (InstTailCall selfMem.dispatcher)).node
              pure (Right ()))
          (pure (Left (BrokenFrame frFg0.fnName (ErrMissingNode rn.term))))
      InstTailCall fn => case SM.lookup fn memMap of
        Just callee => do
          newSrc <- withLoopInitST arena rid callee.loopInit tn.src
          putNodeST arena (mkTermNode tn.nodeId rid newSrc (InstTailCall callee.framed)).node
          pure (Right ())
        Nothing => ifST (fn == selfMem.framed) (pure (Right ())) $ do
          putNodeST arena (mkStmtNode tn.nodeId selfMem.retTy rid tn.src (InstCall fn) {result = Refl}).node
          tcId <- appendFreshTermST arena rid [rn.term] (InstTailCall selfMem.dispatcher)
          putRegionST arena ({ stmts := rn.stmts ++ [rn.term], term := tcId } rn)
          pure (Right ())
      _ => pure (Right ())) frFg0.regions | Left err => pure (Left err)
  pure (Right (arena, fnRetBS))

splitOrderST : {0 table : LayoutTable} -> SM.SortedMap FnId (SccMember table) -> STFnArena s ->
               STSet RegionId s -> List RegionNode -> ST s (Either VerifyError (List UOpId))
splitOrderST members arena fnRet regions = do
  cap <- readSTRef arena.nextRgn
  loops <- computeInLoopRgnsST arena.rgnMap regions cap
  let regionAt = orMissing ErrMissingRegion (lookupRegionST arena)
  adj <- newSTIdTable cap (the (List RegionId) [])
  calls <- newSTNatMap cap
  live <- newSTBitSet cap
  selfErr <- newSTRef (the (Maybe RegionId) Nothing)
  Right _ <- visitST (\r => do
    setBitST live r.rgnId
    Right nodes <- mapCheckedST (orMissing ErrMissingNode (lookupNodeST arena)) (r.term :: r.stmts)
      | Left err => pure (Left err)
    Right entered <- mapCheckedST regionAt (concatMap (\n => case n.instr of InstJump to => [to]; _ => []) nodes)
      | Left err => pure (Left err)
    Right owned <- mapCheckedST regionAt (map snd r.decls ++ concatMap childRegionsOfNode nodes)
      | Left err => pure (Left err)
    let needs = map (.rgnId) (filter ((/= RgnLoop) . (.kind)) entered ++ owned)
    whenST (elem r.rgnId needs) (writeSTRef selfErr (Just r.rgnId))
    writeIdTable adj r.rgnId needs
    stage <- testBitST fnRet r.rgnId
    loop <- testBitST loops r.rgnId
    let cyclicCalls = if stage then filter (inCycle members) (drop 1 nodes) else []
    case (loop, cyclicCalls) of
      (True, n :: _) => pure (Left (ErrPhaseViolation PhPostFrames n.op n.nodeId))
      _ => do
        insertST calls r.rgnId (foldl (\us, n => n.nodeId :: us) [] cyclicCalls)
        pure (Right ())) regions | Left err => pure (Left err)
  Nothing <- readSTRef selfErr | Just bad => pure (Left (ErrCyclicRegionTree bad))
  -- Split successors first and each spine from the end, so moving a suffix
  -- into a continuation cannot copy a recursive call still awaiting a split.
  sccs <- idComponentsST adj
  collect live calls sccs []
  where
    collect : STSet RegionId s -> STMap RegionId s (List UOpId) -> List (List RegionId) -> List UOpId -> ST s (Either VerifyError (List UOpId))
    collect _ _ [] acc = pure (Right (reverse acc))
    collect live calls ([] :: rest) acc = collect live calls rest acc
    collect live calls ([r] :: rest) acc = do
      ifST !(testBitST live r)
        (lookupNatMapOr calls r [] >>= \cs => collect live calls rest (reverseOnto acc cs))
        (collect live calls rest acc)
    collect _ _ ((r :: _ :: _) :: _) _ = pure (Left (ErrCyclicRegionTree r))

slotOriginST : LayoutTable -> STFnArena s -> RegionId -> UOpId -> Ty -> ST s SlotOrigin
slotOriginST layouts arena region v ty = do
  mNode <- lookupNodeST arena v
  rCap <- readSTRef arena.nextRgn
  tagVal <- case ty of
    TSum sid => case findSum sid layouts of
      Nothing => pure Nothing
      Just si => do
        cid <- knownCtorIdST si (lookupNodeST arena) (lookupRegionST arena) rCap.size region v
        pure $ do
          k <- cid >>= mkKnownTag layouts sid
          pure $ case mNode of
            Just n => if n.op == OpCon || n.op == OpReuse then KnownProducer k else KnownArm k
            Nothing => KnownArm k
    _ => pure Nothing
  let proj = mNode >>= (projection . Result)
      tagOfVal = mNode >>= \n => case viewNode n of
        (_, [x], InstTag) => Just x
        _ => Nothing
      savedNd = mNode >>= \n => if n.op == OpReset || n.op == OpField then Just n else Nothing
  pure (MkSlotOrigin tagVal proj tagOfVal savedNd)

splitAllST : {0 sigs : Callees} -> Nat -> STRef s Nat -> STRef s (Bound Functions) -> STRef s (SS.SortedSet String) -> (layouts : LayoutTable) ->
             (members : SM.SortedMap FnId (SccMember layouts)) ->
             (source : FnGraph) -> CallCredits layouts sigs source -> SplitReads layouts source ->
             STFnArena s -> SplitScratch s -> STVec s (ReturnGroup layouts s) -> STMap FnId s (FrameSlot layouts sigs) ->
             STRef s (List (FnId, FrameRole)) -> FrameRole -> FnId -> STVec s (FnId, SaveSite layouts) ->
             List (UOpId, (UOpId, List UOpId)) -> List (SaveSite layouts) ->
             (sites : List UOpId) -> ST s (Either FrameError (Fragment layouts))
splitAllST _ _ _ _ _ members _ _ _ arena _ _ _ _ _ framedId made via saves [] = do
  workerFg <- freezeFnArenaST arena
  case checkNoCycleCalls members workerFg of
    Left e   => pure (Left e)
    Right () => do
      forEachST saves (\sv => ignore (pushSTVec made (framedId, sv)))
      pure (Right (Built workerFg (map savePin saves) via))
splitAllST scc counter next labels layouts members source credit reads arena sc groups fns roles common framedId made via saves (u :: us) = do
  let broken : VerifyError -> ST s (Either FrameError (Fragment layouts))
      broken = pure . Left . BrokenFrame arena.fnName
      stale = broken (ErrMissingNode u)
  Just call <- lookupNodeST arena u | Nothing => stale
  let InstCall fn = call.instr | _ => stale
  let Just callee = SM.lookup fn members | Nothing => stale
  Just rn <- lookupRegionST arena call.home | Nothing => stale
  let Just i = findStmtIdx u rn.stmts | Nothing => stale
  let (before, after) = splitAtStatement i rn
  cap <- readSTRef arena.nextRgn
  size <- readSTRef arena.nextNode
  ns <- ensureNodeScratchST sc size

  -- Number reachable suffix including outer joins reached by jumps using reusable scratch.
  putRegionST arena after
  clearSTVec sc.reachWork
  foundVec <- newSTVec 16
  whenST (within sc.rCap rn.rgnId) $
    whenST !(markDirtyST sc.reachSeen sc.reachDirty rn.rgnId) (ignore (pushSTVec sc.reachWork rn.rgnId))
  _ <- whileFuelST (S sc.rCap.size) $ do
    Just rid <- popSTVec sc.reachWork | Nothing => pure False
    whenJustST !(lookupRegionST arena rid) (\cur => do
      whenST (rid /= rn.rgnId) $ do
        ignore (pushSTVec foundVec rid)
        ignore (markDirtyST sc.inside sc.insideDirty rid)
      forEachST (reverse (map snd cur.decls)) (\k =>
        whenST (within sc.rCap k) $
          whenST !(markDirtyST sc.reachSeen sc.reachDirty k) (ignore (pushSTVec sc.reachWork k)))
      forEachST (cur.term :: reverse cur.stmts) (\nid =>
        whenJustST !(lookupNodeST arena nid) (\nd =>
          forEachST (reverse (nodeRefRegions nd)) (\k =>
            whenST (within sc.rCap k) $
              whenST !(markDirtyST sc.reachSeen sc.reachDirty k) (ignore (pushSTVec sc.reachWork k))))))
    pure True
  putRegionST arena rn
  foundIds <- toListSTVec foundVec
  regions <- map reverse (foldListST (\acc, rid => map (maybe acc (:: acc)) (lookupRegionST arena rid)) [] foundIds)

  parents <- newSTRef (the (List RegionNode) [])
  let setScope : RegionId -> RegionId -> ST s ()
      setScope k v = do
        False <- containsST sc.scopes k | True => insertST sc.scopes k v
        ignore (pushSTVec sc.scopesDirty k)
        insertST sc.scopes k v
      enter : RegionNode -> ST s ()
      enter r = do
        forEachST r.params (\v => whenST (within ns.nCap v) (ignore (markDirtyST ns.prior ns.priorDirty v)))
        forEachST r.stmts (\v => whenST (within ns.nCap v) (ignore (markDirtyST ns.prior ns.priorDirty v)))
        setScope r.rgnId rootId
        modifySTRef parents (r ::)
  enter before
  outer <- newSTRef rn.parent
  whenST (within sc.rCap rn.rgnId) (ignore (markDirtyST sc.outerSeen sc.outerDirty rn.rgnId))
  whileFuelST (S cap.size) $ do
    Just p <- readSTRef outer | Nothing => pure False
    ifST (p.ordinal >= cap.size) (pure False) $ do
      dup <- testBitST sc.outerSeen p
      ifST dup (pure False) $ do
        ignore (markDirtyST sc.outerSeen sc.outerDirty p)
        Just r <- lookupRegionST arena p | Nothing => pure False
        enter r
        writeSTRef outer r.parent
        pure True
  Nothing <- readSTRef outer | Just lost => broken (ErrMissingRegion lost)
  spines <- readSTRef parents

  -- Scan only `{rn} ∪ inside` via `nodesByRgn` instead of folding all `arena.nodeMap`.
  clearSTVec ns.localWork
  badLocalRef <- newSTRef (the (Maybe UOpId) Nothing)
  let addLocal : UOpId -> ST s ()
      addLocal v =
        ifST (v.ordinal >= size.size)
          (writeSTRef badLocalRef (Just v))
          (whenST !(markDirtyST ns.localDefs ns.localDirty v) (ignore (pushSTVec ns.localWork v)))
      addUser : UOpNode -> ST s ()
      addUser nd = forEachST nd.src (\v => do
        prev <- lookupST ns.users v
        whenST (isNothing prev) (ignore (pushSTVec ns.usersDirty v))
        insertST ns.users v (nd.nodeId :: fromMaybe [] prev))
  forEachST (u :: after.term :: after.stmts) addLocal
  forEachST regions (\r => forEachST r.params addLocal)
  forEachST (rn.rgnId :: foundIds) (\rid => do
    inSub <- testBitST sc.inside rid
    uids <- lookupNatMapOr sc.nodesByRgn rid []
    forEachST uids (\nid => whenJustST !(lookupNodeST arena nid) (\n =>
      whenST (n.home == rid) $ do
        whenST inSub (addLocal n.nodeId)
        whenST (floatingRecipe n && n.op /= OpConst) $
          unlessST !(testBitST ns.prior n.nodeId) (addUser n))))
  localNodesVec <- newSTVec 32
  _ <- whileFuelST (S size.size) $ do
    Nothing <- readSTRef badLocalRef | Just _ => pure False
    Just v <- popSTVec ns.localWork | Nothing => pure False
    whenJustST !(lookupNodeST arena v) (\nd => ignore (pushSTVec localNodesVec nd))
    forEachST !(lookupNatMapOr ns.users v []) addLocal
    pure True
  Nothing <- readSTRef badLocalRef | Just bad => broken (ErrMissingNode bad)
  whenST (!(lenSTVec ns.localWork) > 0) (writeSTRef badLocalRef (Just u))
  Nothing <- readSTRef badLocalRef | Just bad => broken (ErrMissingNode bad)
  localDefsNodes <- toListSTVec localNodesVec

  -- Capture classification & packing (scans only `localDefsNodes`, not full arena)
  let original = source.fnName
      site = call.nodeId
  captures <- newSTRef (the (List UOpId) [])
  needsViews <- newSTRef False
  let capture : UOpId -> ST s ()
      capture v = do
        False <- (ifST (within ns.nCap v) (testBitST ns.localDefs v) (pure False)) | True => pure ()
        False <- (ifST (within ns.nCap v) (testBitST ns.capBS v) (pure False)) | True => pure ()
        sn <- lookupNodeST arena v
        ifST (maybe False isImmortalVal sn)
          (whenST (within ns.nCap v) (ignore (markDirtyST ns.constBS ns.constDirty v))) $ do
          whenST (within ns.nCap v) (ignore (markDirtyST ns.capBS ns.capDirty v))
          ifST (maybe False (\n => n.op == OpArrayView) sn)
            (writeSTRef needsViews True)
            (modifySTRef captures (v ::))
  forEachST localDefsNodes (\nd => whenST (nd.nodeId /= site) (forEachST nd.src capture))
  let spine = concatMap (.stmts) spines
  views <- ifST !(readSTRef needsViews) (do
    needed <- newSTRef (the (List UOpNode) [])
    forEachST (reverse spine) (\v => do
      True <- (ifST (within ns.nCap v) (testBitST ns.capBS v) (pure False)) | False => pure ()
      Just n <- lookupNodeST arena v | Nothing => pure ()
      let InstArrayView _ = n.instr | _ => pure ()
      forEachST n.src capture
      modifySTRef needed (n ::))
    readSTRef needed) (pure [])
  statics <- staticDependencies (lookupNodeST arena) ns.constBS spine
  forEachST statics (\sn => forEachST sn.src (\w =>
    whenST (within ns.nCap w) $
      whenST !(testBitST ns.constBS w) (ignore (pushSTVec ns.constDirty w))))
  let prelude = statics ++ views

  let constant : UOpId -> ST s Bool
      constant v = map (maybe False (\sn => sn.op == OpConst && isImmortalVal sn)) (lookupNodeST arena v)
      available : UOpId -> ST s Bool
      available v = do
        False <- (ifST (within ns.nCap v) (testBitST ns.localDefs v) (pure False)) | True => pure True
        False <- (ifST (within ns.nCap v) (testBitST ns.capBS v) (pure False)) | True => pure True
        constant v
  kept <- foldListST (\ks, v => do
    False <- (ifST (within ns.nCap v) (testBitST ns.prior v) (pure False)) | True => pure (v :: ks)
    Just n <- lookupNodeST arena v | Nothing => pure (v :: ks)
    let True = isCheapRematOp n && not (requiresCredit layouts n.ty) && frameSize layouts n.ty > 0
      | False => pure (v :: ks)
    True <- allListST available n.src | False => pure (v :: ks)
    whenST (within ns.nCap v) (ignore (markDirtyST ns.rematBS ns.rematDirty v))
    forEachST n.src (\w => whenST !(constant w) $
      whenST (within ns.nCap w) (ignore (markDirtyST ns.constBS ns.constDirty w)))
    pure ks) [] !(readSTRef captures)
  let needOrig = anyList (\nd => case nd.instr of
        InstReset (TakeFields _ _) => True
        InstReuse _ _ plan => reuseMask plan /= 0
        _ => False) localDefsNodes
  Right rawMetas <- mapCheckedST (\v => do
    Just t <- lookupValueTyST arena.nodeMap arena.argMap v
      | Nothing => pure (Left (BrokenFrame original (ErrMissingNode v)))
    Right role <- ifST (requiresCredit layouts t)
                    (roleST arena ns size reads credit site v) (pure (Right Plain))
      | Left err => pure (Left (UnpaidFrame original err))
    orig <- ifST needOrig (slotOriginST layouts arena rn.rgnId v t) (pure noSlotOrigin)
    pure (Right (MkCapMeta v t role orig (frameSizeAlign layouts t) Refl))) kept
    | Left err => pure (Left err)
  let (frame, unitCaps) = packCapMetas (partitionByAlign (\m => m.capSA.align) rawMetas) 0
  tag <- readSTRef counter
  let nextTag = S tag
  let Just fits = encodeFrame frame nextTag
    | Nothing => pure (Left (FrameTooWide arena.fnName))
  contName <- allocLabelST labels ("__idr_cont_s" ++ show scc ++ "_k" ++ show nextTag)
  resume <- allotST next
  dest <- newEmptyFnArenaST resume contName TUnit
  names <- newSTNatMap size
  let param : UOpId -> Ty -> OwnershipMode -> ST s BlockArg
      param v t mode = do
        arg <- freshArgST dest t mode
        insertST names v arg.argId
        pure arg
  captured <- mapListST (\slot => param slot.source slot.ty (slotMode slot.role)) frame.saved
  result <- param site call.ty Owned
  Right aliases <- rebindLoansST names frame | Left err => broken err
  let Just destPairs = savedDestination (workerPair source) frame
    | Nothing => pure (Left (UnpaidFrame original (ErrUnverifiedCredit site CFBrokenFrameDestination)))
  Right _ <- mapCheckedST (\(v, t) => do
    Just cNew <- emitEmptyST layouts dest t | Nothing => pure (Left (FrameTooWide original))
    insertST names v cNew
    pure (Right ())) unitCaps | Left err => pure (Left err)
  tailVec <- newSTVec 32
  forEachST localDefsNodes (\nd => whenST (nd.nodeId /= site) (ignore (pushSTVec tailVec nd)))
  nConst <- lenSTVec ns.constDirty
  forRangeST 0 nConst (\idx => whenJustST !(readSTVec ns.constDirty idx) (\v =>
    whenST !(testBitST ns.constBS v) $ do
      clearBitST ns.constBS v
      unlessST !(testBitST ns.localDefs v) $
        whenJustST !(lookupNodeST arena v) (\nd => whenST (nd.op == OpConst) (ignore (pushSTVec tailVec nd)))))
  nRemat <- lenSTVec ns.rematDirty
  forRangeST 0 nRemat (\idx => whenJustST !(readSTVec ns.rematDirty idx) (\v =>
    whenST !(testBitST ns.rematBS v) $ do
      clearBitST ns.rematBS v
      unlessST !(testBitST ns.localDefs v) $
        whenJustST !(lookupNodeST arena v) (\nd => whenST (nd.op /= OpConst) (ignore (pushSTVec tailVec nd)))))
  tailNodes <- toListSTVec tailVec
  let body = prelude ++ tailNodes
      recordAt = MkContRec nextTag call.ty frame fits contName resume source.fnId site destPairs

  -- Relocate suffix and clone outer multi-pred RgnJoins + their save sites.
  forEachST regions (\r => do
    nr <- allotST dest.nextRgn
    setScope r.rgnId nr)
  forEachST regions (\r => forEachST r.args (numberValueST dest.nextNode names . argId))
  imports <- filterListST (testBitST sc.inside . snd) (concatMap (.decls) spines)
  Right imported <- mapCheckedST (orMissing ErrMissingRegion (lookupST sc.scopes) . snd) imports
    | Left err => broken err
  forEachST body (numberValueST dest.nextNode names . (.nodeId))
  Right code <- mapCheckedST (relocateNodeST names sc.scopes) body | Left err => broken err
  Right children <- mapCheckedST (relocateRegionST names sc.scopes) regions | Left err => broken err
  Right stmts <- mapCheckedST (orMissing ErrMissingNode (lookupST names) . (.nodeId)) prelude
    | Left err => broken err
  Right suffix <- relocateRegionST names sc.scopes ({ args := [], parent := Nothing } after)
    | Left err => broken err
  moved <- filterListST (containsST names . (.terminal)) saves
  Right copied <- mapCheckedST (copySaveST names) moved | Left err => pure (Left (UnpaidFrame source.fnName err))
  forEachST code (putNodeST dest)
  let start = MkRegionNode rootId Nothing RgnFnBody (captured ++ [result]) (map (length stmts,) imported) stmts suffix.term
  putRegionST dest (appendRegion start suffix)
  forEachST children (putRegionST dest)
  resumed <- freezeFnArenaST dest
  case checkNoCycleCalls members resumed of
    Left e => pure (Left e)
    Right () => do
      let contFrag = Built resumed (map savePin copied) aliases
      allGroups <- toListSTVec groups
      let Just target = find (\g => g.retTy == recordAt.retTy) allGroups
        | Nothing => pure (Left (UnpaidFrame recordAt.contName (ErrUnverifiedCredit recordAt.callId CFInvalidFrameRoute)))
      modifySTRef target.resumes ((recordAt, resumed) ::)
      install fns contFrag
      forEachST copied (\sv => ignore (pushSTVec made (resume, sv)))
      unlessST (resume == framedId) (modifySTRef roles ((resume, common) ::))
      writeSTRef counter nextTag

      -- Remove only owned regions; outer joins reached by jumps stay in the caller.
      clearSTVec sc.remWork
      badRemRef <- newSTRef (the (Maybe RegionId) Nothing)
      let addRem : RegionId -> ST s ()
          addRem cr =
            ifST (cr.ordinal >= sc.rCap.size)
              (writeSTRef badRemRef (Just cr))
              (whenST !(markDirtyST sc.remSeen sc.remDirty cr) (ignore (pushSTVec sc.remWork cr)))
          pushOwned : List (Nat, RegionId) -> List UOpId -> ST s ()
          pushOwned ds qs = do
            forEachST ds (\(_, cr) => addRem cr)
            forEachST qs (\v =>
              whenJustST !(lookupNodeST arena v) (\nd =>
                forEachST (childRegionsOfNode nd) addRem))
      pushOwned rn.decls (after.term :: after.stmts)
      _ <- whileFuelST (S sc.rCap.size) $ do
        Nothing <- readSTRef badRemRef | Just _ => pure False
        Just rid <- popSTVec sc.remWork | Nothing => pure False
        whenJustST !(lookupRegionST arena rid) (\r => pushOwned r.decls (r.term :: r.stmts))
        deleteRegionST arena rid
        uids <- lookupNatMapOr sc.nodesByRgn rid []
        forEachST uids (\nid => whenJustST !(lookupNodeST arena nid) (\n =>
          whenST (n.home == rid) (deleteNodeST arena nid)))
        deleteST sc.nodesByRgn rid
        pure True
      Nothing <- readSTRef badRemRef | Just bad => broken (ErrMissingRegion bad)
      whenST (!(lenSTVec sc.remWork) > 0) (writeSTRef badRemRef (Just rn.rgnId))
      Nothing <- readSTRef badRemRef | Just bad => broken (ErrMissingRegion bad)
      fpId <- emitFrameOpST arena rn.rgnId (TInt W64 Signed) FramePush (frameBytes frame) []
      storeIds <- mapListST (\slot =>
        emitFrameOpST arena rn.rgnId TUnit FrameFieldStore slot.offset [fpId, slot.source]) frame.saved
      tagC <- emitConstI64ST arena rn.rgnId (cast nextTag)
      tagSt <- emitFrameOpST arena rn.rgnId TUnit FrameFieldStore frame.tagOff [fpId, tagC]
      tailArgs <- withLoopInitST arena rn.rgnId callee.loopInit call.src
      tcId <- appendFreshTermST arena rn.rgnId tailArgs (InstTailCall callee.framed)
      let saved = MkSaveSite tcId (map (.source) frame.saved) recordAt storeIds
      putRegionST arena ({ decls := [], stmts := before.stmts ++ (fpId :: storeIds ++ [tagSt]), term := tcId } rn)
      forEachST localDefsNodes (\n =>
        unlessST !(testBitST sc.inside n.home) (deleteNodeST arena n.nodeId))
      let addedIds = fpId :: tagC :: tagSt :: tcId :: storeIds ++ (if isJust callee.loopInit then take 1 tailArgs else [])
      forEachST addedIds (\nid => consNatMap sc.nodesByRgn rn.rgnId nid)
      keptSaves <- filterListST (containsST arena.nodeMap . (.terminal)) saves
      resetSplitScratchST sc ns
      splitAllST scc counter next labels layouts members source credit reads arena sc groups fns roles common framedId made via (saved :: keptSaves) us

nativeEntriesST : {0 sigs : Callees} -> STRef s (Bound Functions) -> List (g : FnGraph ** CallCredits table sigs g) ->
                  ST s (SM.SortedMap FnId (FnId, Nat))
nativeEntriesST next cycle = do
  let eligible = indexFrom 0 (mapMaybe (\(g ** _) => if canRunNativeFast g then Just g else Nothing) cycle)
      count = length eligible
      place = SM.fromList (map (\(i, g) => (g.fnId, i)) eligible)
  adj <- newSTIdTable count (the (List Nat) [])
  groups <- newSTIdTable count (the (Maybe Nat) Nothing)
  forEachST eligible (\(i, g) =>
    writeIdTable adj i (mapMaybe (\n => directCall n >>= \ct => SM.lookup ct.callee place) g.nodes))
  forEachST (indexFrom 0 !(strongComponentsST adj)) (\(k, comp) => case comp of
    [i] => whenST (elem i !(readIdTableOr adj i [])) (writeIdTable groups i (Just k))
    _   => forEachST comp (\i => writeIdTable groups i (Just k)))
  foldListST (\entries, (i, g) => do
    Just (Just k) <- readIdTable groups i | _ => pure entries
    pure (SM.insert g.fnId (!(allotST next), k) entries)) SM.empty eligible

lowerCyclicSccST : {0 sigs : Callees} -> Nat -> (layouts : LayoutTable) ->
                   List (g : FnGraph ** CallCredits layouts sigs g) ->
                   STRef s (Bound Functions) -> STRef s (SS.SortedSet String) -> STMap FnId s (FrameSlot layouts sigs) ->
                   STRef s (List (FnId, FrameRole)) -> STVec s (Activation layouts) ->
                   ST s (Either FrameError Nat)
lowerCyclicSccST sccId layouts cycle next labels fns roles evidence = do
  results <- newSTVec 4
  native <- nativeEntriesST next cycle
  Right members <- mapCheckedST (\paid@(fg ** _) => do
    framed <- allotST next
    frName <- allocLabelST labels (fg.fnName ++ "__fr")
    (frPeeled, mInit) <- peelAccumLoopInPlaceST ({ fnId := framed, fnName := frName, retTy := TUnit } fg)
    Just group <- ensureResultST sccId next labels layouts results fg.retTy
      | Nothing => pure (Left (FrameTooWide fg.fnName))
    let fast = SM.lookup fg.fnId native
    overflow <- maybe (pure fg.fnId) (const (allotST next)) fast
    let mem = MkSccMember fg.fnId framed overflow group.dispatcher fg.fnName fast fg.params group.retTy group.retLayout group.retFits mInit
    modifySTRef group.callers (mem ::)
    whenJustST fast (\_ => modifySTRef roles ((framed, Shadowed) ::) >> modifySTRef roles ((overflow, Overflow) ::))
    pure (Right (mem, frPeeled, paid))) cycle | Left err => pure (Left err)
  let memMap = SM.fromList (map (\(mem, _, _) => (mem.self, mem)) members)
      common = if allList (\(mem, _, _) => isJust mem.fast) members then Shadowed else Shared
  made <- newSTVec 4
  counter <- newSTRef (the Nat 0)
  Right _ <- visitST (\(mem, fr, (source ** credit)) => do
    Right (arena, returns) <- rewriteFrReturnsST mem memMap fr | Left err => pure (Left err)
    worker <- freezeFnArenaST arena
    Right order <- splitOrderST memMap arena returns worker.regions
      | Left err => pure (Left (BrokenFrame worker.fnName err))
    Right wFrag <- case order of
      [] => pure (map (const (plain worker)) (checkNoCycleCalls memMap worker))
      sites => do
        sc <- newSplitScratchST arena worker.nodes (length sites)
        splitAllST sccId counter next labels layouts memMap source credit (prepareSplit layouts source)
                   arena sc results fns roles common mem.framed made [] [] sites
      | Left err => pure (Left err)
    install fns wFrag
    pure (Right ())) members | Left err => pure (Left err)
  count <- readSTRef counter
  arms <- newSTNatMap (S count)
  rows <- toListSTVec results
  Right _ <- visitST (\group => do
    Right disp <- buildRetDispatcherST layouts labels group fns arms evidence | Left err => pure (Left err)
    modifySTRef roles ((group.dispatcher, common) ::)
    map Right (install fns disp)) rows | Left err => pure (Left err)
  Right _ <- visitST (\(mem, _, (source ** _)) => do
    let Just own = mem.fast | Nothing => pure (Right ())
    fastName <- allocLabelST labels (mem.name ++ "__fast")
    let Just fw = buildFastWorker layouts fastName source mem own memMap
      | Nothing => pure (Left (BrokenFrame mem.name (ErrMissingRegion source.root)))
    map Right (install fns (plain fw))) members | Left err => pure (Left err)
  Right _ <- visitST (\(ownerFn, sv) => do
    Just (disp, armRgn, action, reads) <- lookupST arms sv.cont.tag
      | Nothing => pure (Left (UnpaidFrame (show ownerFn) (ErrUnverifiedCredit sv.terminal CFInvalidFrameRoute)))
    ignore (pushSTVec evidence (Activated ownerFn sv.terminal sv.cont.original sv.cont.callId sv.cont.tag
                                          sv.cont.frame sv.cont.fits disp armRgn action sv.stores reads
                                          sv.actuals sv.cont.destinations))
    pure (Right ())) !(toListSTVec made) | Left err => pure (Left err)
  pure (Right count)

0 mapPlainGraph : {0 table : LayoutTable} -> (gs : List FnGraph) ->
                  map Fragment.graph (map (FrameCycles.plain {table}) gs) = gs
mapPlainGraph [] = Refl
mapPlainGraph {table} (g :: gs) = cong (g ::) (mapPlainGraph {table} gs)

public export
runFrameCyclePlanningWithStats : {0 sigs : Callees} -> (source : UIRModule) ->
  (layouts : LayoutTable) -> (counted : Counted layouts sigs source) ->
  Either FrameError (m : UIRModule ** (FrameStats, FrameLoans layouts sigs source counted m))
runFrameCyclePlanningWithStats mod0 layouts counted = case frameGroups counted of
  [] => Right (mod0 ** (MkFrameStats 0 0,
                Delivered [] (factsFrom Direct mod0.nextFn []) (map plain mod0.fns)
                          (mapPlainGraph {table = layouts} mod0.fns) Refl Refl Refl (identityDelta mod0.fns)))
  groups => runST (\s => do
    let end = mod0.nextFn
    fns <- newSTNatMap {s, a = FrameSlot layouts sigs} end
    forCountedST counted (\g, paid => insertST fns g.fnId (Original (g ** paid)))
    next <- newSTRef end
    labels <- newSTRef (moduleLabels mod0)
    roles <- newSTRef []
    evidence <- newSTVec 4
    let resolve : FnId -> ST s (Either FrameError (g : FnGraph ** CallCredits layouts sigs g))
        resolve fn = do
          Just (Original row) <- lookupST fns fn | _ => pure (Left (MissingMember fn))
          pure (Right row)
        lower : Nat -> Nat -> List (List FnId) -> ST s (Either FrameError FrameStats)
        lower k ops [] = pure (Right (MkFrameStats k ops))
        lower k ops (group :: rest) = do
          Right cycle <- mapCheckedST resolve group | Left err => pure (Left err)
          Right added <- lowerCyclicSccST k layouts cycle next labels fns roles evidence | Left err => pure (Left err)
          lower (S k) (ops + added) rest
    Right stats <- lower 0 0 groups | Left err => pure (Left err)
    added <- map reverse (foldIdMap (\acc, fid, slot => case slot of
      Generated row => if fid.ordinal >= end.size then row :: acc else acc
      Original _    => acc) [] fns)
    let buildOrig : (fs : List FnGraph) ->
                    (resume : (xs : List (Fragment layouts)) -> DeltaRow fs (map Fragment.graph xs) ->
                      (rows : List (Fragment layouts) ** DeltaRow mod0.fns (map Fragment.graph rows))) ->
                    ST s (rows : List (Fragment layouts) ** DeltaRow mod0.fns (map Fragment.graph rows))
        buildOrig [] resume = pure (resume added DeltaAdd)
        buildOrig (g :: gs) resume = do
          mSlot <- lookupST fns g.fnId
          case mSlot of
            Nothing => buildOrig gs (\xs, tl => resume xs (DeltaDrop tl))
            Just (Original _) => buildOrig gs (\xs, tl => resume (plain g :: xs) (DeltaKeep tl))
            Just (Generated frag) => buildOrig gs (\xs, tl => resume (frag :: xs) (DeltaReplace tl))
    (rows ** delta) <- buildOrig mod0.fns (\xs, d => (xs ** d))
    acts <- toListSTVec evidence
    last <- readSTRef next
    parts <- readSTRef roles
    pure (Right (MkUIRModule mod0.roots last mod0.sums mod0.closures (map Fragment.graph rows) **
                 (stats, Delivered acts (factsFrom Direct last parts) rows Refl Refl Refl Refl delta))))
