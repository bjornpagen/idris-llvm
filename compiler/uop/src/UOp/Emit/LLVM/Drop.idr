-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Typed releases follow the component graph. Acyclic calls descend the graph.
||| Every cycle uses tail calls and keeps pending siblings on the frame stack.
module UOp.Emit.LLVM.Drop

import Concurrent.Parallel
import Control.WellFounded
import Array
import UOp.Emit.LLVM.PieceLayout
import Data.List
import Data.Maybe
import Data.Nat
import Data.SortedMap as SM
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.Op
import UOp.Types
import UOp.Pass.Layout
import UOp.Pass.Inline.Graph
import UOp.Emit.LLVM.Release
import UOp.Pass.STTables
import UOp.Pass.Tail.Loop
import UOp.Emit.LLVM.Types
import UOp.Emit.LLVM.Constants
import UOp.Emit.LLVM.RcFast
import UOp.Emit.LLVM.Shard

%hide Prelude.(>>)
%default total

-- 1. Generic merge-block pool & helper symbol naming

record MergePool (0 s : Type) k v where
  constructor MkMergePool
  table : STRef s (SM.SortedMap k v)
  items : STVec s (k, v)

newMergePool : Ord k => ST s (MergePool s k v)
newMergePool = do
  ref <- newSTRef SM.empty
  vec <- newSTVec 4
  pure (MkMergePool ref vec)

internMerge : Ord k => MergePool s k v -> k -> ST s v -> ST s v
internMerge (MkMergePool ref vec) key mk = do
  m <- readSTRef ref
  case SM.lookup key m of
    Just v => pure v
    Nothing => do
      v <- mk
      writeSTRef ref (SM.insert key v m)
      ignore (pushSTVec vec (key, v))
      pure v

-- A local definition and a hidden import claim the same symbol slot.
claimSymbol : ModCtx s -> STBitSet s -> Nat -> ST s Bool
claimSymbol mod seen sid = do
  Just slot <- pure (sumSlot sid mod.layouts)
    | Nothing => do recordError mod (ErrOpenType (TSum sid)); pure False
  taken <- testBitST seen slot
  unlessST taken (setBitST seen slot)
  pure (not taken)

callRelease : EmitCtx s -> Nat -> ReleaseKind -> LlvmVal -> ST s ()
callRelease ctx sid kind val = do
  whenST (ctx.mod.shardRole /= ShardSingle) $ do
    fresh <- claimSymbol ctx.mod ctx.mod.sumReleaseKnown sid
    whenST fresh $ do
      let (cc, args) = releaseABI kind
      ignore (declareHiddenExtern ctx.mod (MkExternDecl (sumReleaseName sid) (plainAbi lVoid) args "cold nounwind optsize noinline" True cc))
  emitReleaseCall ctx (FullRelease sid kind) val

callSumRelease : EmitCtx s -> Nat -> LlvmVal -> ST s ()
callSumRelease ctx sid val = do
  Just kind <- releaseKindAt ctx.mod sid | Nothing => recordError ctx.mod (ErrOpenType (TSum sid))
  callRelease ctx sid kind val

-- A null-niched list whose only managed field is its self-link can walk the
-- entire chain in a single runtime loop with the sole-shard bin hoisted.
pureScalarSpine : LayoutTable -> SumLayoutInfo -> Maybe (CtorLayout, FieldSlot)
pureScalarSpine tbl si = case si.repr of
  SLPtrNiche u n =>
    if atomLimit u n /= 1 then Nothing
    else case filter (not . ctorIsAtom) si.ctors of
      [cl] => case filter (managedSlot tbl) (ctorFields cl) of
        [s] => if s.ty == TSum si.sumId then Just (cl, s) else Nothing
        _ => Nothing
      _ => Nothing
  _ => Nothing

-- 2. Cell free modes, release arm grouping & container drops

data CellFreeMode = FreeUnsized | FreeSized Nat

freeTag : CellFreeMode -> String
freeTag FreeUnsized    = "tok"
freeTag (FreeSized sz) = show sz

compareFree : CellFreeMode -> CellFreeMode -> Ordering
compareFree FreeUnsized   FreeUnsized   = EQ
compareFree FreeUnsized   (FreeSized _) = LT
compareFree (FreeSized _) FreeUnsized   = GT
compareFree (FreeSized a) (FreeSized b) = compare a b

Eq CellFreeMode where a == b = compareFree a b == EQ
Ord CellFreeMode where compare = compareFree

cellFreeMode : Maybe (UnsizedCells s) -> CtorLayout -> ST s CellFreeMode
cellFreeMode Nothing cl = pure (FreeSized (ctorTotalBytes cl))
cellFreeMode (Just RawSum) _ = pure FreeUnsized
cellFreeMode (Just (ReusedCtors cs)) cl = do
  reused <- containsST cs cl.ctorId
  pure (if reused then FreeUnsized else FreeSized (ctorTotalBytes cl))

leafFreeMode : ModCtx s -> SumLayoutInfo -> ST s CellFreeMode
leafFreeMode mod si = case si.uniformCellBytes of
  Nothing => pure FreeUnsized
  Just sz => maybe (FreeSized sz) (const FreeUnsized) <$> lookupSumEntry mod.unsizedCells si.sumId

emitCellFree : EmitCtx s -> LlvmVal -> CellFreeMode -> ST s ()
emitCellFree ctx val FreeUnsized    = freeCell ctx val FreeToken
emitCellFree ctx val (FreeSized sz) = freeCell ctx val (FreeBytes sz)

getFreeBlock : EmitCtx s -> MergePool s CellFreeMode (STBlock s) -> STBlock s -> String -> CellFreeMode -> ST s (STBlock s)
getFreeBlock _   _    defBB _   FreeUnsized    = pure defBB
getFreeBlock ctx pool _     pfx (FreeSized sz) =
  internMerge pool (FreeSized sz) (mkBB ctx (pfx ++ show sz))

public export
freeSumCell : EmitCtx s -> LlvmVal -> Nat -> CtorLayout -> ST s ()
freeSumCell ctx val sid cl = do
  entry <- lookupSumEntry ctx.mod.unsizedCells sid
  cellFreeMode entry cl >>= emitCellFree ctx val

data DropTargetKey
  = KeyLeafSum Bool Nat Nat CellFreeMode
  | KeyLeafMaybeCell Nat
  | KeyLeafRef Nat
  | KeyExact Ty

compareTarget : DropTargetKey -> DropTargetKey -> Ordering
compareTarget (KeyLeafSum n1 a1 l1 f1) (KeyLeafSum n2 a2 l2 f2) = compare (n1, a1, l1, f1) (n2, a2, l2, f2)
compareTarget (KeyLeafMaybeCell a1) (KeyLeafMaybeCell a2)       = compare a1 a2
compareTarget (KeyLeafRef b1) (KeyLeafRef b2)                   = compare b1 b2
compareTarget (KeyExact t1) (KeyExact t2)                       = cmpTy t1 t2
compareTarget a b                                               = compare (tag a) (tag b)
    where
      tag : DropTargetKey -> Nat
      tag (KeyLeafSum _ _ _ _) = 0; tag (KeyLeafMaybeCell _) = 1; tag (KeyLeafRef _) = 2; tag (KeyExact _) = 3

Eq DropTargetKey where a == b = compareTarget a b == EQ
Ord DropTargetKey where compare = compareTarget

SlotReleaseKey : Type
SlotReleaseKey = (Nat, Nat, DropTargetKey)

CtorReleaseKey : Type
CtorReleaseKey = (Maybe CellFreeMode, List SlotReleaseKey)

record ReleaseArm where
  constructor MkReleaseArm
  rep        : CtorLayout
  freeMode   : CellFreeMode
  hasManaged : Bool
  ctorIds    : List Nat

slotDropTargetKey : ModCtx s -> Ty -> ST s DropTargetKey
slotDropTargetKey mod ty = case ty of
  TSum sid => case findSum sid mod.layouts of
    Just si =>
      if sumHasHeapCell si.repr && not si.releasesFields
        then case ptrFactsChecked mod ty of
          Left err => recordError mod err >> pure (KeyExact ty)
          Right pf => KeyLeafSum pf.nonNull pf.align (immediateLimit si.repr) <$> leafFreeMode mod si
        else pure (KeyExact ty)
    Nothing => do recordError mod (ErrOpenType ty); pure (KeyExact ty)
  TBuffer      => pure (KeyLeafMaybeCell wordBytes)
  TIOArray el  => arrayKey el
  TArray _ el  => arrayKey el
  TLArray _ el => arrayKey el
  TIORef el    => pure (if isTrackedLayoutTy el mod.layouts then KeyExact ty else KeyLeafRef (refBytes (slotLayout mod.layouts el)))
  _            => pure (KeyExact ty)
  where
    arrayKey : Ty -> ST s DropTargetKey
    arrayKey el =
      if isTrackedLayoutTy el mod.layouts then pure (KeyExact ty)
      else case ptrFactsChecked mod ty of
        Left err => recordError mod err >> pure (KeyExact ty)
        Right pf => pure (KeyLeafMaybeCell pf.align)

ctorManagedKeys : ModCtx s -> CtorLayout -> ST s (List SlotReleaseKey)
ctorManagedKeys mod cl = go (ctorFields cl) []
  where
    go : List FieldSlot -> List SlotReleaseKey -> ST s (List SlotReleaseKey)
    go [] acc = pure (reverse acc)
    go (s :: ss) acc =
      ifST (managedSlot mod.layouts s)
        (do k <- slotDropTargetKey mod s.ty; go ss ((s.byteOffset, alignBytes s.align, k) :: acc))
        (go ss acc)

groupReleaseArms : ModCtx s -> SumLayoutInfo -> Bool -> ST s (List ReleaseArm)
groupReleaseArms mod si includeFree = do
  unsized <- ifST includeFree (lookupSumEntry mod.unsizedCells si.sumId) (pure Nothing)
  case filter (not . ctorIsAtom) si.ctors of
    [] => pure []
    [cl] => do
      fm <- ifST includeFree (cellFreeMode unsized cl) (pure FreeUnsized)
      pure [MkReleaseArm cl fm (any (managedSlot mod.layouts) (ctorFields cl)) [cl.ctorId]]
    pCtors => do
      keyMapRef <- newSTRef (the (SM.SortedMap CtorReleaseKey Nat) SM.empty)
      armIds    <- newSTNatMap (the Nat 8)
      armReps   <- newSTVec 8
      forEachST pCtors (\cl => do
        fm <- ifST includeFree (cellFreeMode unsized cl) (pure FreeUnsized)
        skeys <- ctorManagedKeys mod cl
        let key = (if includeFree then Just fm else Nothing, skeys)
        km <- readSTRef keyMapRef
        case SM.lookup key km of
          Just idx => consNatMap armIds idx cl.ctorId
          Nothing => do
            idx <- pushSTVec armReps (cl, fm, not (isNil skeys))
            insertST armIds idx [cl.ctorId]
            writeSTRef keyMapRef (SM.insert key idx km))
      n <- lenSTVec armReps
      foldListST (\acc, i => case (!(readSTVec armReps i), !(lookupST armIds i)) of
        (Just (cl, fm, hasM), Just ids) => pure (MkReleaseArm cl fm hasM (reverse ids) :: acc)
        _ => pure acc) [] (reverse [0 .. minus n 1])

emitGroupedCtorSwitch : EmitCtx s -> LlvmVal -> SumLayoutInfo -> String -> STBlock s ->
                        List ReleaseArm -> (ReleaseArm -> ST s (Maybe (STBlock s))) ->
                        (ReleaseArm -> ST s ()) -> ST s ()
emitGroupedCtorSwitch ctx cell si armPfx defBB arms directTarget onArm = case arms of
  [] => emitBr ctx defBB
  [arm] => do
    mbb <- directTarget arm
    maybe (onArm arm) (emitBr ctx) mbb
  _ => do
    tag <- loadCtorTag ctx cell si
    switchPairs <- newSTVec 8
    emittedArms <- newSTVec 8
    forEachST arms (\arm => do
      mbb <- directTarget arm
      bb <- case mbb of
        Just targetBB => pure targetBB
        Nothing => do
          armBB <- mkBB ctx (armPfx ++ show arm.rep.ctorId)
          ignore (pushSTVec emittedArms (arm, armBB))
          pure armBB
      whenST (bb /= defBB) $
        forEachST arm.ctorIds (\cid => ignore (pushSTVec switchPairs (ci32 cid, bb))))
    toListSTVec switchPairs >>= emitSwitch ctx tag defBB
    forEachVecST emittedArms (\(arm, bb) => do setInsertPoint ctx bb; onArm arm)

Sink : Type -> Type
Sink s = Nat -> LlvmVal -> ST s ()

data DropMode = DropSlot | DropVal DropKind

dropIfNonZero : EmitCtx s -> DropMode -> LlvmVal -> ST s () -> ST s ()
dropIfNonZero ctx DropSlot v act = case v.ty of
  LPtr    => do nn <- emitICmp ctx "ne" v nullPtr; emitIfTrue ctx nn "drop.nn" act
  LInt bw => do nz <- emitICmp ctx "ne" v (mkConstInt bw 0); emitIfTrue ctx nz "drop.nz" act
  _       => act
dropIfNonZero _ (DropVal _) _ act = act

dropManagedCell : EmitCtx s -> DropMode -> LlvmVal -> ST s () -> ST s ()
dropManagedCell ctx (DropVal DropUnshare) val _   = emitUnshareFast ctx val
dropManagedCell ctx _                     val act = do
  nn <- emitICmp ctx "ne" val nullPtr
  emitIfTrue ctx nn "drop.nn" (emitOnLast ctx val "drop.cell" act)

walkArraySlots : EmitCtx s -> String -> LlvmVal -> Ty -> Ty -> (LlvmVal -> Nat -> LlvmVal -> ST s ()) -> ST s ()
walkArraySlots ctx tag val arrTy elTy visit = withLlvmTy ctx elTy $ \elLt => do
  let lays = ctx.mod.layouts; slot = slotLayout lays elTy; al = slotAlign slot
  len <- loadAt ctx lI64 val cellHeaderBytes wordBytes; preBB <- getInsertBlock ctx
  condBB <- mkBB ctx (tag ++ ".cond"); bodyBB <- mkBB ctx (tag ++ ".body"); doneBB <- mkBB ctx (tag ++ ".done")
  emitBr ctx condBB; setInsertPoint ctx condBB
  (ivPhi, iv) <- createPhi ctx lI64 (tag ++ ".i"); addPhiIncoming ivPhi (ci64 0) preBB
  lt <- emitICmp ctx "slt" iv len; emitCondBr ctx lt bodyBB doneBB; setInsertPoint ctx bodyBB
  ep <- emitElemPtr ctx val iv slot (arrayHeaderBytes arrTy)
  el <- loadAt ctx elLt ep 0 al
  visit ep al el
  nxt <- emitBinOpFlags ctx "add" "nuw nsw" iv (ci64 1); bEnd <- getInsertBlock ctx
  addPhiIncoming ivPhi nxt bEnd; emitBr ctx condBB; setInsertPoint ctx doneBB

dropObjArrayLoop : EmitCtx s -> LlvmVal -> Ty -> Ty -> (LlvmVal -> ST s ()) -> ST s ()
dropObjArrayLoop ctx val arrTy elTy onElem = do
  whenST (isTrackedLayoutTy elTy ctx.mod.layouts) $
    walkArraySlots ctx "drop.oarr" val arrTy elTy (\_, _, el => onElem el)
  freeCell ctx val FreeToken

dropHeapSum : Sink s -> EmitCtx s -> LlvmVal -> DropMode -> SumLayoutInfo -> ST s ()
dropHeapSum sink ctx val mode si = dropIfNonZero ctx mode val $ case mode of
  DropVal DropUnshare => emitOnSumHeap ctx val si "unsh" (emitUnshareFast ctx val)
  _ => emitOnSumHeap ctx val si "niche" $ emitOnLast ctx val "drop.sum" $
      ifST si.releasesFields (sink si.sumId val) (leafFreeMode ctx.mod si >>= emitCellFree ctx val)

inGroup : Nat -> ReleaseKind -> Bool
inGroup target (RelStepped group) = target == group
inGroup _ _ = False

-- O(1) `rankOfSum` + erased `SizeAccessible` rank descent (no bound counter, no list scan).
dropTyAt : (bound : Nat) -> (0 acc : SizeAccessible bound) -> Sink s -> EmitCtx s -> LlvmVal -> DropMode -> Ty -> ST s ()
dropTyAt bound acc sink ctx val mode (TProd els) = dropProdAt bound acc sink ctx val 0 mode els
  where
    dropProdAt : (b : Nat) -> (0 a : SizeAccessible b) -> Sink s -> EmitCtx s -> LlvmVal -> Nat -> DropMode -> List Ty -> ST s ()
    dropProdAt _ _ _ _ _ _ _ [] = pure ()
    dropProdAt b a sink ctx agg i mode (t :: ts) = do
      whenST (isTrackedLayoutTy t ctx.mod.layouts) (withLlvmTy ctx t (\lt => emitExtractValue ctx agg i lt >>= \fv => dropTyAt b a sink ctx fv mode t))
      dropProdAt b a sink ctx agg (S i) mode ts
dropTyAt bound (Access rec) sink ctx val mode (TSum sid) = case rankOfSum ctx.mod.sumOrder sid of
  Nothing => recordError ctx.mod (ErrOpenType (TSum sid))
  Just (si, rk) => whenST si.needsRC $
    let stepChild = \m, ty, v => case decLTE (S rk) bound of
          EYes lt => dropTyAt rk (rec rk lt) sink ctx v m ty
          ENo _   => recordError ctx.mod (ErrOpenType (TSum sid))
        optMode = case mode of DropSlot => DropVal DropFull; m => m
    in emitInlineSum ctx "drop" si val (\t => pure (isTrackedLayoutTy t ctx.mod.layouts)) (stepChild optMode) (stepChild mode)
         (dropHeapSum sink ctx val mode si)
dropTyAt bound acc sink ctx val mode (TIORef el) =
  dropManagedCell ctx mode val $ do
    let lays = ctx.mod.layouts; slot = slotLayout lays el
    whenST (isTrackedLayoutTy el lays) (withLlvmTy ctx el (\lt => loadAt ctx lt val cellHeaderBytes (slotAlign slot) >>= \v => dropTyAt bound acc sink ctx v DropSlot el))
    freeCell ctx val (FreeBytes (refBytes slot))
dropTyAt _ _ _ ctx val mode TBuilder = dropIfNonZero ctx mode val $ do
  cell <- emitExtractValue ctx val 0 lPtr
  lfn <- declRtSym ctx.mod RtLastMaybeCell
  isL <- emitRuntime ctx lfn [cell]
  emitIfTrue ctx isL "drop.bld" (freeCell ctx cell FreeStr)
-- Fixnum TBig values have bit 0 set; only heap bigints reach `emitUnshareFast`.
dropTyAt _ _ _ ctx val (DropVal DropUnshare) TBig = emitOnHeapBig ctx val "unsh.big" (emitUnshareFast ctx)
dropTyAt _ _ _ ctx val mode TBig = dropIfNonZero ctx mode val $
  emitOnHeapBig ctx val "drop.heap" (\p => emitOnLast ctx p "drop.big" (freeCell ctx p FreeToken))
dropTyAt _ _ _ ctx val mode TStr      = dropManagedCell ctx mode val (freeCell ctx val FreeStr)
dropTyAt _ _ _ _   _   DropSlot TReuseTok = pure ()
dropTyAt _ _ _ ctx val mode TReuseTok = dropManagedCell ctx mode val (freeCell ctx val FreeToken)
dropTyAt bound acc sink ctx val mode ty@(TIOArray el) =
  dropManagedCell ctx mode val (dropObjArrayLoop ctx val ty el (\x => dropTyAt bound acc sink ctx x DropSlot el))
dropTyAt bound acc sink ctx val mode ty@(TArray _ el) =
  dropManagedCell ctx mode val (dropObjArrayLoop ctx val ty el (\x => dropTyAt bound acc sink ctx x DropSlot el))
dropTyAt bound acc sink ctx val mode ty@(TLArray _ el) =
  dropManagedCell ctx mode val (dropObjArrayLoop ctx val ty el (\x => dropTyAt bound acc sink ctx x DropSlot el))
dropTyAt _ _ _ ctx val mode ty = whenST (isTrackedLayoutTy ty ctx.mod.layouts) (dropManagedCell ctx mode val (freeCell ctx val FreeToken))

dropValue : Sink s -> EmitCtx s -> LlvmVal -> Ty -> DropKind -> ST s ()
dropValue _ ctx val ty DropToken      = whenST (isTrackedLayoutTy ty ctx.mod.layouts || ty == TReuseTok) (freeCell ctx val FreeToken)
dropValue _ ctx val ty DropMaybeToken = whenST (isTrackedLayoutTy ty ctx.mod.layouts || ty == TReuseTok) (freeCell ctx val FreeMaybeToken)
dropValue sink ctx val ty dk =
  let b = sumCount ctx.mod.layouts
  in dropTyAt b (sizeAccessible b) sink ctx val (DropVal dk) ty

public export
emitDropIfNonNull : EmitCtx s -> LlvmVal -> Ty -> ST s ()
emitDropIfNonNull ctx elem elTy =
  let b = sumCount ctx.mod.layouts
  in dropTyAt b (sizeAccessible b) (callSumRelease ctx) ctx elem DropSlot elTy

public export
emitDropOfTy : EmitCtx s -> LlvmVal -> Ty -> DropKind -> ST s ()
emitDropOfTy ctx = dropValue (callSumRelease ctx) ctx

-- 3. Sum child release and recursive components

ensureSumReleaseChildrenHelper : ModCtx s -> SumLayoutInfo -> ST s ()
ensureSumReleaseChildrenHelper mod si = do
  let nm = sumReleaseChildName si.sumId
  fresh <- claimSymbol mod mod.sumReleaseChildDone si.sumId
  whenST fresh $ do
    let tier = if length si.ctors >= 8 then OptColdSize else OptCold
    ignore $ emitHelperFn mod nm lVoid "" [MkAbiSlot lPtr ExtNone (cellArgAttrs 8)] CCC tier True (\ctx, args => case args of
      [cur] => do
        exitBB <- mkBB ctx "exit"
        arms <- groupReleaseArms ctx.mod si False
        emitGroupedCtorSwitch ctx cur si "relc.c" exitBB arms
          (\arm => pure (if arm.hasManaged then Nothing else Just exitBB))
          (\arm => do
            forEachManagedField ctx cur arm.rep (\s, fv => emitDropOfTy ctx fv s.ty DropFull)
            emitBr ctx exitBB)
        setInsertPoint ctx exitBB; emitRetVoid ctx
      _ => recordHelperError mod nm)

mapStored : Step a -> (a -> ST s b) -> ST s (Step b)
mapStored (Fixed sid) _ = pure (Fixed sid)
mapStored (Stored x) f  = Stored <$> f x

frameBytes : Step a -> Nat
frameBytes (Fixed _)  = 8
frameBytes (Stored _) = 16

resume : EmitCtx s -> Step LlvmVal -> List LlvmVal -> ST s ()
resume ctx (Fixed sid) = emitMustTailVoid ctx (ResumeRelease sid)
resume ctx (Stored fp) = emitMustTailIndirectVoid ctx fp

pushRelease : EmitCtx s -> LlvmVal -> Step LlvmVal -> ST s ()
pushRelease ctx cell step = do
  frame <- emitFramePush ctx (frameBytes step)
  storeAt ctx cell frame 0 8
  ignore (mapStored step (\fp => storeAt ctx fp frame 8 8))

popRelease : EmitCtx s -> Step () -> LlvmVal -> ST s ()
popRelease ctx shape cnt = do
  let bytes = frameBytes shape
  top <- emitFrameTop ctx
  frame <- gep8Signed ctx top (negate (cast bytes))
  cell <- loadAt ctx lPtr frame 0 8
  step <- mapStored shape (\_ => loadAt ctx lPtr frame 8 8)
  emitFramePop ctx bytes
  rem <- emitBinOpFlags ctx "sub" "nsw" cnt (ci64 1)
  resume ctx step [cell, rem]

popParams : List ParamAbi
popParams = [plainAbi lPtr, plainAbi lI64]

emitSccPop : ModCtx s -> ST s ()
emitSccPop mod = ignore $
  emitHelperFn mod sccPopName lVoid "" popParams CCTail OptHot True (\ctx, args => case args of
    [_, cnt] => popRelease ctx (Stored ()) cnt
    _ => recordHelperError mod sccPopName)

record Cursor where
  constructor MkCursor
  nextCell : LlvmVal
  nextStep : Step LlvmVal
  depth    : LlvmVal

cursorFor : EmitCtx s -> Step () -> STRef s (Maybe Cursor) -> ST s Cursor
cursorFor ctx shape cache = do
  Just cursor <- readSTRef cache
    | Nothing => do
        c <- emitEntryAlloca ctx "nc" lPtr 0
        f <- mapStored shape (\_ => emitEntryAlloca ctx "ns" lPtr 0)
        n <- emitEntryAlloca ctx "np" lI64 0
        let cursor = MkCursor c f n
        writeSTRef cache (Just cursor)
        pure cursor
  pure cursor

stepOf : Step () -> Nat -> Step LlvmVal
stepOf (Fixed _)  sid = Fixed sid
stepOf (Stored _) sid = Stored (mkConst lPtr (llvmGlobalRef (sumReleaseName sid)))

emitFreePoolBlocks : EmitCtx s -> MergePool s CellFreeMode (STBlock s) -> LlvmVal -> (STBlock s -> ST s ()) -> ST s ()
emitFreePoolBlocks ctx pool cell finish =
  forEachVecST pool.items (\(fm, bb) => setInsertPoint ctx bb >> emitCellFree ctx cell fm >> finish bb)

-- Shared constructor-release switch setup reused by `emitSumSccStep`,
-- `emitSumSpineRelease`, and `emitSumRelease`.
emitReleaseSwitch : EmitCtx s -> LlvmVal -> SumLayoutInfo -> (armPfx, freePfx : String) ->
                    STBlock s -> (STBlock s -> ST s ()) ->
                    (Bool -> MergePool s CellFreeMode (STBlock s) -> ReleaseArm -> ST s ()) -> ST s ()
emitReleaseSwitch ctx cell si armPfx freePfx defBB finishFree onArm = do
  arms <- groupReleaseArms ctx.mod si True
  let multiArm = case arms of (_ :: _ :: _) => True; _ => False
  freePool <- newMergePool {k = CellFreeMode} {v = STBlock s}
  emitGroupedCtorSwitch ctx cell si armPfx defBB arms
    (\arm => ifST (not arm.hasManaged && multiArm) (Just <$> getFreeBlock ctx freePool defBB freePfx arm.freeMode) (pure Nothing))
    (onArm multiArm freePool)
  emitFreePoolBlocks ctx freePool cell finishFree

emitSumSccStep : ModCtx s -> Nat -> Step () -> SumLayoutInfo -> EmitCtx s -> LlvmVal -> LlvmVal -> ST s ()
emitSumSccStep mod myGrp shape si ctx argCell argPushed = do
  entryBB <- getInsertBlock ctx
  loopBB <- mkBB ctx "loop"; defBB <- mkBB ctx "def"
  popOrRetBB <- mkBB ctx "pop.ret"; retBB <- mkBB ctx "ret"; popBB <- mkBB ctx "pop"
  emitBr ctx loopBB; setInsertPoint ctx loopBB
  (cellPhi, curCell) <- createPhi ctx lPtr "cur"
  (pushedPhi, initPushed) <- createPhi ctx lI64 "cur.p"
  addPhiIncoming cellPhi argCell entryBB; addPhiIncoming pushedPhi argPushed entryBB
  setInsertPoint ctx popOrRetBB; (popPushedPhi, popPushed) <- createPhi ctx lI64 "pushed"
  isZ <- emitICmp ctx "eq" popPushed (ci64 0); emitCondBr ctx isZ retBB popBB
  setInsertPoint ctx retBB; emitRetVoid ctx; setInsertPoint ctx popBB
  case shape of
    Fixed _  => popRelease ctx shape popPushed
    Stored _ => emitMustTailVoid ctx ResumePop [nullPtr, popPushed]
  setInsertPoint ctx defBB; freeCell ctx curCell FreeToken; addPhiIncoming popPushedPhi initPushed defBB; emitBr ctx popOrRetBB
  setInsertPoint ctx loopBB
  let selfRef = mkConst lPtr (llvmGlobalRef (sumReleaseName si.sumId))
  cache <- newSTRef (the (Maybe Cursor) Nothing)
  let enqueue : Cursor -> Nat -> LlvmVal -> ST s ()
      enqueue (MkCursor ncS nsS npS) sid cell = do
        Just kind <- releaseKindAt mod sid | Nothing => recordError mod (ErrOpenType (TSum sid))
        ifST (inGroup myGrp kind)
          (do prev <- loadAt ctx lPtr ncS 0 0
              has <- emitICmp ctx "ne" prev nullPtr
              emitIfTrue ctx has "scc.sp" $ do
                ps <- mapStored nsS (\slot => loadAt ctx lPtr slot 0 0)
                pushRelease ctx prev ps
                old <- loadAt ctx lI64 npS 0 0
                emitBinOpFlags ctx "add" "nuw" old (ci64 1) >>= \m => storeAt ctx m npS 0 0
              storeAt ctx cell ncS 0 0
              ignore (mapStored nsS (\slot => storeAt ctx (mkConst lPtr (llvmGlobalRef (sumReleaseName sid))) slot 0 0)))
          (callRelease ctx sid kind cell)
  let tailOrPop : LlvmVal -> Step LlvmVal -> LlvmVal -> LlvmVal -> ST s ()
      tailOrPop cond fp cell pushed = do
        goBB <- mkBB ctx "scc.go"; curBB <- getInsertBlock ctx
        addPhiIncoming popPushedPhi pushed curBB
        emitCondBr ctx cond goBB popOrRetBB; setInsertPoint ctx goBB
        case fp of
          Fixed target =>
            if target == si.sumId
              then addPhiIncoming cellPhi cell goBB >> addPhiIncoming pushedPhi pushed goBB >> emitBr ctx loopBB
              else resume ctx (Fixed target) [cell, pushed]
          Stored fnVal => do
            otherBB <- mkBB ctx "scc.other"
            isSelf <- emitICmp ctx "eq" fnVal selfRef
            addPhiIncoming cellPhi cell goBB; addPhiIncoming pushedPhi pushed goBB
            emitCondBr ctx isSelf loopBB otherBB; setInsertPoint ctx otherBB
            resume ctx (Stored fnVal) [cell, pushed]
  let stepDirect : Nat -> LlvmVal -> LlvmVal -> ST s ()
      stepDirect target cell pushed =
        if target == si.sumId then do
          bb <- getInsertBlock ctx
          addPhiIncoming cellPhi cell bb; addPhiIncoming pushedPhi pushed bb; emitBr ctx loopBB
        else resume ctx (Fixed target) [cell, pushed]
  let finishCursor : Cursor -> ST s ()
      finishCursor (MkCursor ncS nsS npS) = do
        nc <- loadAt ctx lPtr ncS 0 0; ns <- mapStored nsS (\slot => loadAt ctx lPtr slot 0 0)
        np <- loadAt ctx lI64 npS 0 0; has <- emitICmp ctx "ne" nc nullPtr
        tailOrPop has ns nc np
  cursorFreePool <- newMergePool {k = CellFreeMode} {v = STBlock s}
  singleTailPool <- newMergePool {k = (CellFreeMode, Nat)} {v = (STBlock s, STPhi s, STPhi s, STPhi s, LlvmVal, LlvmVal, LlvmVal)}
  pairTailPool   <- newMergePool {k = (CellFreeMode, Nat, Nat)} {v = (STBlock s, STPhi s, STPhi s, STPhi s, STPhi s, LlvmVal, LlvmVal, LlvmVal, LlvmVal)}
  cursorFinishRef <- newSTRef (the (Maybe (STBlock s, Cursor)) Nothing)
  let getCursorFree : Cursor -> CellFreeMode -> ST s (STBlock s)
      getCursorFree cursor fm = do
        mf <- readSTRef cursorFinishRef
        whenST (isNothing mf) $ mkBB ctx "cur.fin" >>= \fbb => writeSTRef cursorFinishRef (Just (fbb, cursor))
        internMerge cursorFreePool fm (mkBB ctx ("cur.free." ++ freeTag fm))
  let branchSingleTail : CellFreeMode -> Nat -> LlvmVal -> LlvmVal -> LlvmVal -> ST s ()
      branchSingleTail fm targetSid cond cellVal pushedVal = do
        (bb, dP, cP, pP, _, _, _) <- internMerge singleTailPool (fm, targetSid) $ do
          bb <- mkBB ctx ("free.tail." ++ freeTag fm ++ ".s" ++ show targetSid)
          (dP, dV) <- createPhiIn ctx bb lI1 "ft.d"
          (cP, cV) <- createPhiIn ctx bb lPtr "ft.c"
          (pP, pV) <- createPhiIn ctx bb lI64 "ft.p"
          pure (bb, dP, cP, pP, dV, cV, pV)
        curBB <- getInsertBlock ctx
        addPhiIncoming dP cond curBB; addPhiIncoming cP cellVal curBB; addPhiIncoming pP pushedVal curBB
        emitBr ctx bb
  let branchPairTail : CellFreeMode -> Nat -> Nat -> LlvmVal -> LlvmVal -> LlvmVal -> LlvmVal -> ST s ()
      branchPairTail fm s1 s2 d1 fv1 d2 fv2 = do
        (bb, d1P, v1P, d2P, v2P, _, _, _, _) <- internMerge pairTailPool (fm, s1, s2) $ do
          bb <- mkBB ctx ("free.pair." ++ freeTag fm ++ ".s" ++ show s1 ++ "_" ++ show s2)
          (d1P, d1V) <- createPhiIn ctx bb lI1 "fp.d1"; (v1P, v1V) <- createPhiIn ctx bb lPtr "fp.v1"
          (d2P, d2V) <- createPhiIn ctx bb lI1 "fp.d2"; (v2P, v2V) <- createPhiIn ctx bb lPtr "fp.v2"
          pure (bb, d1P, v1P, d2P, v2P, d1V, v1V, d2V, v2V)
        curBB <- getInsertBlock ctx
        addPhiIncoming d1P d1 curBB; addPhiIncoming v1P fv1 curBB
        addPhiIncoming d2P d2 curBB; addPhiIncoming v2P fv2 curBB
        emitBr ctx bb
  let emitPairBody : Bool -> CellFreeMode -> Nat -> Nat -> LlvmVal -> LlvmVal -> LlvmVal -> LlvmVal -> ST s ()
      emitPairBody multiArm fm s1 s2 d1 fv1 d2 fv2 =
        ifST (s1 == s2)
          (do c1 <- emitSelect ctx d1 fv1 nullPtr
              d2BB <- mkBB ctx "scc.d2"; spBB <- mkBB ctx "scc.sp"; doneBB <- mkBB ctx "scc.done"
              curBB <- getInsertBlock ctx; emitCondBr ctx d2 d2BB doneBB; setInsertPoint ctx d2BB
              has1 <- emitICmp ctx "ne" c1 nullPtr; emitCondBr ctx has1 spBB doneBB; setInsertPoint ctx spBB
              pushRelease ctx c1 (stepOf shape s1); more <- emitBinOpFlags ctx "add" "nuw" initPushed (ci64 1)
              spEndBB <- getInsertBlock ctx; emitBr ctx doneBB; setInsertPoint ctx doneBB
              (nextPhi, nextCell) <- createPhi ctx lPtr "scc.nx"; (pushPhi, nextPushed) <- createPhi ctx lI64 "scc.np"
              addPhiIncoming nextPhi c1 curBB; addPhiIncoming pushPhi initPushed curBB
              addPhiIncoming nextPhi fv2 d2BB; addPhiIncoming pushPhi initPushed d2BB
              addPhiIncoming nextPhi fv2 spEndBB; addPhiIncoming pushPhi more spEndBB
              hasNext <- emitICmp ctx "ne" nextCell nullPtr
              ifST multiArm (branchSingleTail fm s2 hasNext nextCell nextPushed)
                (emitCellFree ctx curCell fm >> tailOrPop hasNext (Fixed s2) nextCell nextPushed))
          (do emitCellFree ctx curCell fm
              d2BB <- mkBB ctx "scc.d2"; not2BB <- mkBB ctx "scc.nd2"; bothBB <- mkBB ctx "scc.both"
              only2BB <- mkBB ctx "scc.o2"; only1BB <- mkBB ctx "scc.o1"; noneBB <- mkBB ctx "scc.none"
              emitCondBr ctx d2 d2BB not2BB; setInsertPoint ctx d2BB; emitCondBr ctx d1 bothBB only2BB
              setInsertPoint ctx bothBB; pushRelease ctx fv1 (stepOf shape s1)
              stepDirect s2 fv2 !(emitBinOpFlags ctx "add" "nuw" initPushed (ci64 1))
              setInsertPoint ctx only2BB; stepDirect s2 fv2 initPushed
              setInsertPoint ctx not2BB; emitCondBr ctx d1 only1BB noneBB
              setInsertPoint ctx only1BB; stepDirect s1 fv1 initPushed
              setInsertPoint ctx noneBB; addPhiIncoming popPushedPhi initPushed noneBB; emitBr ctx popOrRetBB)
  let runCursor : Bool -> CellFreeMode -> List (Ty, LlvmVal) -> ST s ()
      runCursor multiArm fm fs = do
        cursor@(MkCursor ncS nsS npS) <- cursorFor ctx shape cache
        storeAt ctx nullPtr ncS 0 0
        ignore (mapStored nsS (\slot => storeAt ctx nullPtr slot 0 0))
        storeAt ctx initPushed npS 0 0
        forEachST (reverse fs) (\(ty, fv) => dropValue (\sid, c => enqueue cursor sid c) ctx fv ty DropFull)
        ifST multiArm
          (getCursorFree cursor fm >>= emitBr ctx)
          (emitCellFree ctx curCell fm >> finishCursor cursor)
  emitReleaseSwitch ctx curCell si "c" "free.pop." defBB
    (\bb => addPhiIncoming popPushedPhi initPushed bb >> emitBr ctx popOrRetBB)
    (\multiArm, freePopPool, arm => do
      children <- newSTRef (the (List (Ty, LlvmVal)) [])
      forEachManagedField ctx curCell arm.rep (\slot, fv => do
        crossing <- case releaseTargetSlotsOf mod.sumOrder slot.ty of
          Left err => recordError mod err >> pure False
          Right slots => anyListST (\fi => (maybe False (inGroup myGrp)) <$> releaseKindAt mod (index1 mod.layouts.bySlot fi).sumId) slots
        ifST crossing (modifySTRef children ((slot.ty, fv) ::)) (emitDropOfTy ctx fv slot.ty DropFull))
      rev <- readSTRef children
      case rev of
        [] =>
          ifST multiArm
            (getFreeBlock ctx freePopPool defBB "free.pop." arm.freeMode >>= emitBr ctx)
            (do emitCellFree ctx curCell arm.freeMode
                bb <- getInsertBlock ctx; addPhiIncoming popPushedPhi initPushed bb; emitBr ctx popOrRetBB)
        [(TSum cSid, fv)] => case findSum cSid mod.layouts of
          Just csi => ifST (sumHasHeapCell csi.repr)
            (do dying <- emitIsDyingSum ctx fv csi
                ifST multiArm
                  (branchSingleTail arm.freeMode cSid dying fv initPushed)
                  (emitCellFree ctx curCell arm.freeMode >> tailOrPop dying (Fixed cSid) fv initPushed))
            (runCursor multiArm arm.freeMode rev)
          Nothing => recordError mod (ErrOpenType (TSum cSid))
        [(TSum sB, fvB), (TSum sA, fvA)] => case (findSum sA mod.layouts, findSum sB mod.layouts) of
          (Just csiA, Just csiB) =>
            ifST (sumHasHeapCell csiA.repr && sumHasHeapCell csiB.repr)
              (do -- Prefer a self-link as the tail-looped second child.
                  let ((s1, csi1, fv1), (s2, csi2, fv2)) =
                        if sA == si.sumId && sB /= si.sumId
                          then ((sB, csiB, fvB), (sA, csiA, fvA))
                          else ((sA, csiA, fvA), (sB, csiB, fvB))
                  d1 <- emitIsDyingSum ctx fv1 csi1; d2 <- emitIsDyingSum ctx fv2 csi2
                  ifST multiArm
                    (branchPairTail arm.freeMode s1 s2 d1 fv1 d2 fv2)
                    (emitPairBody multiArm arm.freeMode s1 s2 d1 fv1 d2 fv2))
              (runCursor multiArm arm.freeMode rev)
          (Nothing, _) => recordError mod (ErrOpenType (TSum sA))
          (_, Nothing) => recordError mod (ErrOpenType (TSum sB))
        fs => runCursor multiArm arm.freeMode fs)
  forEachVecST pairTailPool.items (\((fm, s1, s2), (bb, _, _, _, _, d1, v1, d2, v2)) =>
    setInsertPoint ctx bb >> emitPairBody True fm s1 s2 d1 v1 d2 v2)
  forEachVecST singleTailPool.items (\((fm, tid), (bb, _, _, _, dV, cV, pV)) =>
    setInsertPoint ctx bb >> emitCellFree ctx curCell fm >> tailOrPop dV (Fixed tid) cV pV)
  mFin <- readSTRef cursorFinishRef
  whenJustST mFin (\(finishBB, cursor) => do
    forEachVecST cursorFreePool.items (\(fm, bb) =>
      setInsertPoint ctx bb >> emitCellFree ctx curCell fm >> emitBr ctx finishBB)
    setInsertPoint ctx finishBB
    finishCursor cursor)

emitSumSpineRelease : ModCtx s -> SumLayoutInfo -> EmitCtx s -> LlvmVal -> ST s ()
emitSumSpineRelease mod si ctx argCell = do
  unknown <- isJust <$> lookupSumEntry mod.unsizedCells si.sumId
  case (unknown, pureScalarSpine mod.layouts si) of
    (False, Just (cl, selfSlot)) => do
      fn <- declRtSym ctx.mod RtFreeSpine
      ignore (emitRuntime ctx fn [argCell, ci64 selfSlot.byteOffset, ci64 (ctorTotalBytes cl)])
      emitRetVoid ctx
    _ => do
      entryBB <- getInsertBlock ctx
      loopBB <- mkBB ctx "loop"; defBB <- mkBB ctx "def"; retBB <- mkBB ctx "ret"
      emitBr ctx loopBB; setInsertPoint ctx loopBB
      (cellPhi, curCell) <- createPhi ctx lPtr "cur"; addPhiIncoming cellPhi argCell entryBB
      setInsertPoint ctx retBB; emitRetVoid ctx
      setInsertPoint ctx defBB; freeCell ctx curCell FreeToken; emitBr ctx retBB
      setInsertPoint ctx loopBB
      freeContPool <- newMergePool {k = CellFreeMode} {v = (STBlock s, STPhi s, STPhi s, LlvmVal, LlvmVal)}
      let branchFreeCont : CellFreeMode -> LlvmVal -> LlvmVal -> ST s ()
          branchFreeCont fm dying nextCell = do
            (bb, dP, nP, _, _) <- internMerge freeContPool fm $ do
              bb <- mkBB ctx ("free.cont." ++ freeTag fm)
              (dP, dV) <- createPhiIn ctx bb lI1 "sp.d"; (nP, nV) <- createPhiIn ctx bb lPtr "sp.nx"
              pure (bb, dP, nP, dV, nV)
            curBB <- getInsertBlock ctx
            addPhiIncoming dP dying curBB; addPhiIncoming nP nextCell curBB; emitBr ctx bb
      emitReleaseSwitch ctx curCell si "c" "free.ret." defBB (\_ => emitBr ctx retBB) (\multiArm, freeRetPool, arm => do
        selfRef <- newSTRef (the (Maybe LlvmVal) Nothing)
        forEachManagedField ctx curCell arm.rep (\slot, fv =>
          ifST (slot.ty == TSum si.sumId) (writeSTRef selfRef (Just fv)) (emitDropOfTy ctx fv slot.ty DropFull))
        case !(readSTRef selfRef) of
          Nothing =>
            ifST multiArm
              (getFreeBlock ctx freeRetPool defBB "free.ret." arm.freeMode >>= emitBr ctx)
              (emitCellFree ctx curCell arm.freeMode >> emitBr ctx retBB)
          Just nextCell => do
            dying <- emitIsDyingSum ctx nextCell si
            ifST multiArm
              (branchFreeCont arm.freeMode dying nextCell)
              (do emitCellFree ctx curCell arm.freeMode
                  curBB <- getInsertBlock ctx; addPhiIncoming cellPhi nextCell curBB
                  emitCondBr ctx dying loopBB retBB))
      forEachVecST freeContPool.items (\(fm, (bb, _, _, dV, nV)) => do
        setInsertPoint ctx bb; emitCellFree ctx curCell fm
        curBB <- getInsertBlock ctx; addPhiIncoming cellPhi nV curBB; emitCondBr ctx dV loopBB retBB)

emitSumRelease : SumLayoutInfo -> EmitCtx s -> LlvmVal -> ST s ()
emitSumRelease si ctx cell = do
  defBB <- mkBB ctx "def"
  emitReleaseSwitch ctx cell si "rel.c" "free.sz." defBB (\_ => emitRetVoid ctx) (\multiArm, freeSzPool, arm => do
    forEachManagedField ctx cell arm.rep (\slot, fv => emitDropOfTy ctx fv slot.ty DropFull)
    ifST multiArm
      (getFreeBlock ctx freeSzPool defBB "free.sz." arm.freeMode >>= emitBr ctx)
      (emitCellFree ctx cell arm.freeMode >> emitRetVoid ctx))
  setInsertPoint ctx defBB; freeCell ctx cell FreeToken; emitRetVoid ctx

export
emitSumReleases : ModCtx s -> ST s ()
emitSumReleases mod = do
  let groups = mod.shard.releases
  forEachST groups (\g => forEachST g.members (\si => ignore (claimSymbol mod mod.sumReleaseKnown si.sumId)))
  let defs = case mod.shardRole of ShardSingle => mod; _ => hiddenHelpers mod
  case mod.shardRole of
    ShardMultiLeaf => whenST (any needsSharedPop groups) $
      ignore (declareHiddenExtern mod (MkExternDecl sccPopName (plainAbi lVoid) popParams "cold nounwind optsize noinline" True CCTail))
    _ => whenST mod.sharedPop (emitSccPop defs)
  forEachST groups (\g => forEachST g.members (\si => do
    let (cc, params) = releaseABI g.releaseKind
        large = length si.ctors >= 8
        tier = case g.releaseKind of
          RelAcyclic => if large then OptColdSize else OptCold
          _          => if large then OptSize else OptHot
    ignore $ emitHelperFn defs (sumReleaseName si.sumId) lVoid "" params cc tier True (\ctx, args =>
      case (g.releaseKind, args) of
        (RelAcyclic, [cell])       => emitSumRelease si ctx cell
        (RelSpine _, [cell])       => emitSumSpineRelease defs si ctx cell
        (RelStepped c, [cell, dp]) => emitSumSccStep defs c (stepShape g) si ctx cell dp
        _ => recordHelperError mod (sumReleaseName si.sumId))))

public export emitReset : EmitCtx s -> LlvmVal -> Ty -> ST s LlvmVal
emitReset ctx cell (TSum sid) = do
  Just si <- pure (findSum sid ctx.mod.layouts) | Nothing => failEmitVal ctx (ErrOpenType (TSum sid))
  ifST (si.maxCellBytes == 0) (pure nullPtr) $ emitOnSumHeapValue ctx cell si nullPtr "reset.heap" $ do
    uniq <- emitIsUniqueFast ctx cell
    emitIfElseValue ctx uniq "reset"
      (do whenST si.releasesFields $ do
            ensureSumReleaseChildrenHelper ctx.mod si
            emitReleaseCall ctx (ChildRelease si.sumId) cell
          pure cell)
      (emitUnshareFast ctx cell >> pure nullPtr)
emitReset ctx _ ty = failEmitVal ctx (ErrOpenType ty)

-- 4. Checked-runtime CAF teardown across co-recursive suspension cycles

data CafOwnership = CafOwned | CafBorrowed
data CafArrAction = ArrClearDetach | ArrDupDetach | ArrWalk

record CafTeardown (0 s : Type) where
  constructor MkCafTeardown
  idxTable  : SumTable s Nat
  depthSlot : LlvmVal

emitIsClearHeapCell : EmitCtx s -> LlvmVal -> SumLayoutInfo -> ST s LlvmVal
emitIsClearHeapCell ctx val si = case si.repr of
  SLPtrNiche _ _ => emitIsHeapCell ctx val si
  _              => emitICmp ctx "ne" val nullPtr

reachesClear : ModCtx s -> SumTable s Nat -> Ty -> ST s Bool
reachesClear mod idxTable t = case releaseTargetSlotsOf mod.sumOrder t of
  Left err => recordError mod err >> pure False
  Right slots => anyListST (\fi => isJust <$> lookupSumEntry idxTable (index1 mod.layouts.bySlot fi).sumId) slots

pushCafFrame : EmitCtx s -> CafTeardown s -> LlvmVal -> Nat -> ST s ()
pushCafFrame ctx td val code = do
  frame <- emitFramePush ctx 16
  storeAt ctx val frame 0 8; storeAt ctx (ci64 code) frame 8 8
  old <- loadAt ctx lI64 td.depthSlot 0 8
  emitBinOpFlags ctx "add" "nuw" old (ci64 1) >>= \m => storeAt ctx m td.depthSlot 0 8

-- Derive CAF clearing plan directly from `SumOrder`'s single managed helper
-- SCC graph and fail-closed `mutTargetSlotsOf` (zero Tarjan rebuild, zero silent `False`).
cafClearPlan : ModCtx s -> List (LlvmVal, Nat) -> ST s (List (Nat, SumLayoutInfo), SumTable s Nat)
cafClearPlan mod roots = do
  let lays  = mod.layouts
      order = mod.sumOrder
      cap   = sumCount lays
  idxTable <- newSumTable lays
  ifST (cap == 0 || isNil roots) (pure ([], idxTable)) $ do
    revAdj <- newSTIdTable {s} cap (the (List Nat) [])
    forRangeST 0 cap (\slot => whenJustST (checkIndex mod.layouts.sumCount slot) (\fi =>
      forEachST (index1 order.helperAdj fi) (\target => modifyIdTable revAdj (finToNat target) (slot ::))))
    inComp <- newSTBitSet cap
    backSeeds <- newSTVec 16
    forEachST order.helperSccs (\comp => case comp of
      [] => pure ()
      fi :: rest => do
        let isCyclic = not (isNil rest) || elem fi (index1 order.helperAdj fi)
        whenST isCyclic $ do
          forEachST comp (\m => setBitST inComp (finToNat m))
          hasMut <- anyListST (\m => anyListST (\cl => anyListST (\sl =>
            ifST (not (managedSlot lays sl)) (pure False) $
              case mutTargetSlotsOf order sl.ty of
                Left err => recordError mod err >> pure False
                Right ts => anyListST (\t => testBitST inComp (finToNat t)) ts) (ctorFields cl))
            (index1 mod.layouts.bySlot m).ctors) comp
          whenST hasMut (forEachST comp (\m => ignore (pushSTVec backSeeds (finToNat m))))
          forEachST comp (\m => clearBitST inComp (finToNat m)))
    bSeeds <- toListSTVec backSeeds
    Right backView <- visitOnceCheckedST cap bSeeds (\u => readIdTableOr revAdj u [])
      | Left bad => recordError mod (ErrOpenType (TSum bad)) >> pure ([], idxTable)
    fwdSeeds <- newSTVec 16
    forEachST roots (\(_, sid) => case releaseTargetSlotsOf order (TSum sid) of
      Left err => recordError mod err
      Right ts => forEachST ts (\t => ignore (pushSTVec fwdSeeds (finToNat t))))
    fSeeds <- toListSTVec fwdSeeds
    Right fwdView <- visitOnceCheckedST cap fSeeds (\u =>
      pure (maybe [] (map finToNat . index1 order.helperAdj) (checkIndex mod.layouts.sumCount u)))
      | Left bad => recordError mod (ErrOpenType (TSum bad)) >> pure ([], idxTable)
    out <- newSTVec cap
    forRangeST 0 cap (\slot => do
      a <- memberVisited backView slot; b <- memberVisited fwdView slot
      whenST (a && b) $ whenJustST (checkIndex mod.layouts.sumCount slot) (\fi => do
        let si = index1 mod.layouts.bySlot fi
        idx <- lenSTVec out
        ignore (putSumEntryChecked idxTable si.sumId idx)
        ignore (pushSTVec out (idx, si))))
    (, idxTable) <$> toListSTVec out

dropCafUnused : EmitCtx s -> CafOwnership -> LlvmVal -> Ty -> ST s ()
dropCafUnused ctx CafOwned    val ty = emitDropIfNonNull ctx val ty
dropCafUnused _   CafBorrowed _   _  = pure ()

withCafContainer : CafTeardown s -> EmitCtx s -> CafOwnership -> String -> LlvmVal -> Ty -> Ty -> ST s () -> ST s ()
withCafContainer td ctx own label val ty el visit = do
  True <- reachesClear ctx.mod td.idxTable el | False => dropCafUnused ctx own val ty
  nn <- emitICmp ctx "ne" val nullPtr
  emitIfTrue ctx nn label $ do
    visit
    whenST (case own of CafOwned => True; CafBorrowed => False) (emitDropOfTy ctx val ty DropFull)

emitCafArrayLoop : EmitCtx s -> CafArrAction -> LlvmVal -> Ty -> Ty -> (LlvmVal -> ST s ()) -> ST s ()
emitCafArrayLoop ctx act arr arrTy elTy onElem =
  walkArraySlots ctx "caf.arr" arr arrTy elTy $ \ep, al, el => do
    case act of
      ArrClearDetach => storeAt ctx (zeroVal el.ty) ep 0 al
      ArrDupDetach   => emitDup ctx el elTy
      ArrWalk        => pure ()
    onElem el

emitDetachRefSlot : EmitCtx s -> LlvmVal -> Ty -> (LlvmVal -> ST s ()) -> ST s ()
emitDetachRefSlot ctx ref elTy onOld = withLlvmTy ctx elTy $ \elLlvm => do
  let lays = ctx.mod.layouts; slot = slotLayout lays elTy; al = slotAlign slot
  old <- loadAt ctx elLlvm ref cellHeaderBytes al
  let detach = storeAt ctx (zeroVal elLlvm) ref cellHeaderBytes al >> onOld old
  case (elLlvm, elTy) of
    (LPtr, TSum sid) => do
      Just si <- pure (findSum sid lays) | Nothing => recordError ctx.mod (ErrOpenType elTy)
      live <- emitIsClearHeapCell ctx old si
      emitIfTrue ctx live "caf.ref" detach
    (LPtr, _) => do live <- emitICmp ctx "ne" old nullPtr; emitIfTrue ctx live "caf.ref" detach
    _ => detach

visitCafAt : (bound : Nat) -> (0 acc : SizeAccessible bound) ->
             CafTeardown s -> EmitCtx s -> CafOwnership -> LlvmVal -> Ty -> ST s ()
visitCafAt bound (Access rec) td ctx own val (TSum sid) =
  let ty = TSum sid
  in case rankOfSum ctx.mod.sumOrder sid of
    Nothing => recordError ctx.mod (ErrOpenType ty)
    Just (si, rk) => do
      mIdx <- lookupSumEntry td.idxTable sid
      case mIdx of
        Just idx => do
          ok <- emitIsClearHeapCell ctx val si
          emitIfTrue ctx ok (case own of CafOwned => "caf.det"; CafBorrowed => "caf.wk") $ do
            whenST (case own of CafOwned => True; CafBorrowed => False) (pushCafFrame ctx td val (S (2 * idx)))
            enter <- declRtSym ctx.mod RtCafEnter
            fresh <- emitRuntime ctx enter [val]
            emitIfTrue ctx fresh "caf.ent" (pushCafFrame ctx td val (2 * idx))
        Nothing => whenST si.needsRC $ do
          active <- case own of CafOwned => pure True; CafBorrowed => reachesClear ctx.mod td.idxTable ty
          whenST active $ case decLTE (S rk) bound of
            ENo _   => recordError ctx.mod (ErrOpenType ty)
            EYes lt =>
              let step = flip (visitCafAt rk (rec rk lt) td ctx own)
                  want = \t => case own of CafOwned => pure (isTrackedLayoutTy t ctx.mod.layouts); CafBorrowed => reachesClear ctx.mod td.idxTable t
              in emitInlineSum ctx "caf" si val want step step (dropCafUnused ctx own val ty)
visitCafAt bound acc td ctx own val (TProd els) = go 0 els
  where
    go : Nat -> List Ty -> ST s ()
    go _ [] = pure ()
    go i (t :: ts) = do
      goF <- case own of CafOwned => pure (isTrackedLayoutTy t ctx.mod.layouts); CafBorrowed => reachesClear ctx.mod td.idxTable t
      whenST goF (withLlvmTy ctx t (\lt => emitExtractValue ctx val i lt >>= \fv => visitCafAt bound acc td ctx own fv t))
      go (S i) ts
visitCafAt bound acc td ctx own val (TIORef el) =
  withCafContainer td ctx own "caf.iref" val (TIORef el) el (emitDetachRefSlot ctx val el (\old => visitCafAt bound acc td ctx CafOwned old el))
visitCafAt bound acc td ctx own val ty@(TIOArray el) =
  withCafContainer td ctx own "caf.ioa" val ty el
    (emitCafArrayLoop ctx ArrClearDetach val ty el (\e => visitCafAt bound acc td ctx CafOwned e el))
visitCafAt bound acc td ctx own val ty@(TArray _ el) =
  let act = case own of CafOwned => ArrDupDetach; CafBorrowed => ArrWalk
  in withCafContainer td ctx own "caf.arr" val ty el
    (emitCafArrayLoop ctx act val ty el (\e => visitCafAt bound acc td ctx own e el))
visitCafAt bound acc td ctx own val ty@(TLArray _ el) =
  let act = case own of CafOwned => ArrDupDetach; CafBorrowed => ArrWalk
  in withCafContainer td ctx own "caf.larr" val ty el
    (emitCafArrayLoop ctx act val ty el (\e => visitCafAt bound acc td ctx own e el))
visitCafAt _ _ _ ctx own val ty = whenST (isTrackedLayoutTy ty ctx.mod.layouts) (dropCafUnused ctx own val ty)

walkCafSumCell : CafTeardown s -> EmitCtx s -> SumLayoutInfo -> LlvmVal -> STBlock s -> ST s ()
walkCafSumCell td ctx si cell loopBB = do
  let lays = ctx.mod.layouts; bound = sumCount lays
  relVec <- newSTVec (length si.ctors)
  forEachST si.ctors (\cl => unlessST (ctorIsAtom cl) $ do
    hit <- anyListST (\sl => ifST (managedSlot lays sl) (reachesClear ctx.mod td.idxTable sl.ty) (pure False)) (ctorFields cl)
    whenST hit (ignore (pushSTVec relVec cl)))
  relCtors <- toListSTVec relVec
  let walkFields : CtorLayout -> ST s ()
      walkFields cl = do
        forEachST (ctorFields cl) (\sl => whenST (managedSlot lays sl) $ whenST !(reachesClear ctx.mod td.idxTable sl.ty) $
          loadDecorated ctx sl.ty cell sl.byteOffset (max (alignBytes sl.align) 1) False True >>=
            \fv => visitCafAt bound (sizeAccessible bound) td ctx CafBorrowed fv sl.ty)
        emitBr ctx loopBB
  let direct = case si.repr of
        SLSingle => True; SLPtrNiche _ _ => length (filter (not . ctorIsAtom) si.ctors) == 1; _ => False
  case (direct, relCtors) of
    (_, []) => emitBr ctx loopBB
    (True, [cl]) => walkFields cl
    _ => do
      tag <- loadCtorTag ctx cell si
      arms <- mapListST (\cl => map (cl,) (mkBB ctx ("caf.w" ++ show si.sumId ++ ".c" ++ show cl.ctorId))) relCtors
      emitSwitch ctx tag loopBB (map (\(cl, bb) => (ci32 cl.ctorId, bb)) arms)
      forEachST arms (\(cl, bb) => setInsertPoint ctx bb >> walkFields cl)

public export
emitReleaseCafRoots : EmitCtx s -> List (LlvmVal, Nat) -> ST s ()
emitReleaseCafRoots ctx roots = do
  let lays = ctx.mod.layouts; order = ctx.mod.sumOrder; bound = sumCount lays
  (items, idxTable) <- cafClearPlan ctx.mod roots
  case items of
    [] => forEachST roots (\(cell, sid) => let ty = TSum sid in
      withLlvmTy ctx ty (\lt => loadAt ctx lt cell cellHeaderBytes wordBytes >>= \v => emitDropOfTy ctx v ty DropFull))
    _ => do
      depthSlot <- emitEntryAlloca ctx "caf.n" lI64 8; storeAt ctx (ci64 0) depthSlot 0 8
      let td = MkCafTeardown idxTable depthSlot
      -- Push DROP before WALK onto the LIFO frame stack so borrowed cells
      -- walked by WALK remain owned until nested slot detachments finish.
      forEachST roots (\(cell, sid) => let ty = TSum sid in
        ifST !(reachesClear ctx.mod idxTable ty)
          (emitDetachRefSlot ctx cell ty (\old => visitCafAt bound (sizeAccessible bound) td ctx CafOwned old ty))
          (withLlvmTy ctx ty (\lt => loadAt ctx lt cell cellHeaderBytes wordBytes >>= \v => emitDropOfTy ctx v ty DropFull)))
      loopBB <- mkBB ctx "caf.loop"; popBB <- mkBB ctx "caf.pop"; doneBB <- mkBB ctx "caf.done"
      emitBr ctx loopBB; setInsertPoint ctx loopBB
      curN <- loadAt ctx lI64 depthSlot 0 8; more <- emitICmp ctx "ne" curN (ci64 0)
      emitCondBr ctx more popBB doneBB; setInsertPoint ctx popBB
      top <- emitFrameTop ctx; frame <- gep8Signed ctx top (-16)
      val <- loadAt ctx lPtr frame 0 8; code <- loadAt ctx lI64 frame 8 8
      emitFramePop ctx 16
      rem <- emitBinOpFlags ctx "sub" "nsw" curN (ci64 1); storeAt ctx rem depthSlot 0 8
      arms <- mapListST (\(idx, si) => do
        wBB <- mkBB ctx ("caf.walk." ++ show si.sumId); dBB <- mkBB ctx ("caf.drop." ++ show si.sumId)
        pure (idx, si, wBB, dBB)) items
      emitSwitch ctx code loopBB (concatMap (\(idx, _, wBB, dBB) => [(ci64 (2 * idx), wBB), (ci64 (S (2 * idx)), dBB)]) arms)
      forEachST arms (\(_, si, wBB, dBB) => do
        setInsertPoint ctx wBB; walkCafSumCell td ctx si val loopBB
        setInsertPoint ctx dBB; emitDropOfTy ctx val (TSum si.sumId) DropFull; emitBr ctx loopBB)
      setInsertPoint ctx doneBB
