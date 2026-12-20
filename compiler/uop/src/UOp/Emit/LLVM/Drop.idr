-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Typed releases follow the component graph. Acyclic calls descend the graph.
||| Every cycle uses tail calls and keeps pending siblings on the frame stack.
module UOp.Emit.LLVM.Drop

import Data.List
import Data.Maybe
import Data.Nat
import Data.SortedMap as SM
import Linear.ST
import UOp.Bits
import UOp.Op
import UOp.Types
import UOp.Pass.Layout
import UOp.Pass.InlineGraph
import UOp.Emit.LLVM.Release
import UOp.Pass.STTables
import UOp.Pass.TailLoop
import UOp.Emit.LLVM.Types
import UOp.Emit.LLVM.Constants
import UOp.Emit.LLVM.RcFast
import UOp.Emit.LLVM.Shard

%hide Prelude.(>>)
%default total

-- 1. Helper Symbol Naming & Release Component Planning

-- A local definition and a hidden import claim the same symbol slot.
-- A helper must always refer to a sum of this module.
claimSymbol : ModCtx s -> STBitSet s -> Nat -> ST s Bool
claimSymbol mod seen sid = do
  Just slot <- pure (sumSlot sid mod.layouts)
    | Nothing => do recordError mod "missing release layout"; pure False
  taken <- testBitST seen slot
  unlessST taken (setBitST seen slot)
  pure (not taken)

-- Register all local definitions before emitting any body. The remaining
-- first uses need one hidden import, including calls inside generated helpers.
callSumRelease : EmitCtx s -> Nat -> LlvmVal -> ST s ()
callSumRelease ctx sid val = do
  stepped <- isJust <$> lookupSumEntry ctx.mod.sumSccGroup sid
  let nm = sumReleaseName sid
      cc = if stepped then CCTail else CCC
  whenST (ctx.mod.shardRole /= ShardSingle) $ do
    fresh <- claimSymbol ctx.mod ctx.mod.sumReleaseKnown sid
    whenST fresh $ do
      let args = (lPtr, cellArgAttrs 8) :: (if stepped then [(lI64, "")] else [])
      _ <- declareHiddenExtern ctx.mod (MkExternDecl nm "" "nounwind" lVoid args True cc)
      pure ()
  _ <- emitCall ctx cc lVoid nm (if stepped then [val, ci64 0] else [val])
  pure ()

-- Charge the same region weight as fnWeight for each constructor arm and
-- for the two conditional blocks surrounding a managed field's last use.
releaseWeight : LayoutTable -> SumLayoutInfo -> Nat
releaseWeight tbl si = foldl cost 1 si.ctors
  where
    cost : Nat -> CtorLayout -> Nat
    cost w cl = if ctorIsAtom cl then w
                else w + 4 + 8 * length (filter (managedSlot tbl) (ctorFields cl))

-- A singleton recursive sum whose constructors each have at most one direct
-- self-link (and no indirect self-links through nested containers/products)
-- never pushes pending siblings onto the frame stack.
isLinearSpine : LayoutTable -> SumLayoutInfo -> Bool
isLinearSpine tbl si = all ctorSpine si.ctors
  where
    ctorSpine : CtorLayout -> Bool
    ctorSpine cl =
      let selfSlots = filter (\s => managedSlot tbl s && elem si.sumId (releaseTargets tbl s.ty)) (ctorFields cl)
      in case selfSlots of
           [] => True
           [s] => s.ty == TSum si.sumId
           _ => False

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

public export
releaseGroups : LayoutTable -> LlvmEmitOptions -> List ReleaseGroup
releaseGroups tbl opts =
  if opts.emitNvptxIr then [] else runST (\s => do
    let cap = sumCount tbl
    adj <- newSTIdTable {s} cap (the (List Nat) [])
    forRangeST 0 cap (\slot =>
      whenJustST (sumAtSlot slot tbl) (\si =>
        eachReleaseTarget tbl si (\tid =>
          whenJustST (sumSlot tid tbl) (\target => modifyIdTable adj slot (target ::)))))
    groups <- strongComponentsST adj
    out <- newSTVec {s} cap
    forEachST groups (\ids => case ids of
      [] => pure ()
      slot :: rest => do
        let Just first = sumAtSlot slot tbl | Nothing => pure ()
        let members = first :: mapMaybe (flip sumAtSlot tbl) rest
        whenST (any (sumNeedsReleaseHelper tbl) members) $ do
          edges <- readIdTableOr adj slot []
          let kind = if not (isNil rest) then RelStepped first.sumId
                     else if elem slot edges then
                       if isLinearSpine tbl first then RelSpine first.sumId else RelStepped first.sumId
                     else RelAcyclic
              weight = foldl (\w, si => w + releaseWeight tbl si) 0 members
          _ <- pushSTVec out (MkReleaseGroup kind members weight)
          pure ())
    toListSTVec out)

-- 2. Container and value drops

freeStrCall : EmitCtx s -> LlvmVal -> ST s ()
freeStrCall ctx v = do fn <- declFreeRt ctx.mod "idris_rt_free_str" [lPtr] True; _ <- emitCall ctx CCC lVoid fn [v]; pure ()

freeTokCall : EmitCtx s -> LlvmVal -> ST s ()
freeTokCall ctx v = do ft <- rtFreeToken ctx.mod; _ <- emitCall ctx CCC lVoid ft [v]; pure ()

thenCmp : Ordering -> Ordering -> Ordering
thenCmp EQ y = y
thenCmp x  _ = x

-- Exact release free action for one heap cell, parsed once from `unsizedCells`
-- and layout rather than re-tested at each free site.
data CellFreeMode = FreeUnsized | FreeSized Nat

Eq CellFreeMode where
  FreeUnsized == FreeUnsized = True
  FreeSized a == FreeSized b = a == b
  _           == _           = False

Ord CellFreeMode where
  compare FreeUnsized   FreeUnsized   = EQ
  compare FreeUnsized   (FreeSized _) = LT
  compare (FreeSized _) FreeUnsized   = GT
  compare (FreeSized a) (FreeSized b) = compare a b

cellFreeMode : Maybe (UnsizedCells s) -> CtorLayout -> ST s CellFreeMode
cellFreeMode Nothing cl = pure (FreeSized (ctorTotalBytes cl))
cellFreeMode (Just RawSum) _ = pure FreeUnsized
cellFreeMode (Just (ReusedCtors cs)) cl = do
  reused <- containsNatMap cs cl.ctorId
  pure (if reused then FreeUnsized else FreeSized (ctorTotalBytes cl))

emitCellFree : EmitCtx s -> LlvmVal -> CellFreeMode -> ST s ()
emitCellFree ctx val FreeUnsized = freeTokCall ctx val
emitCellFree ctx val (FreeSized sz) = emitFreeSized ctx val sz

-- Only use a sized release when the layout fixes the allocation class.
public export
freeSumCell : EmitCtx s -> LlvmVal -> Nat -> CtorLayout -> ST s ()
freeSumCell ctx val sid cl = do
  entry <- lookupSumEntry ctx.mod.unsizedCells sid
  fm <- cellFreeMode entry cl
  emitCellFree ctx val fm

mutual
  cmpTy : Ty -> Ty -> Ordering
  cmpTy (TInt w1 s1) (TInt w2 s2) =
    thenCmp (compare (widthBits w1) (widthBits w2)) (compare (signedCode s1) (signedCode s2))
  cmpTy (TSum a) (TSum b) = compare a b
  cmpTy (TProd xs) (TProd ys) = cmpTyList xs ys
  cmpTy (TArray r1 a) (TArray r2 b) = thenCmp (compare r1 r2) (cmpTy a b)
  cmpTy (TLArray r1 a) (TLArray r2 b) = thenCmp (compare r1 r2) (cmpTy a b)
  cmpTy (TIORef a) (TIORef b) = cmpTy a b
  cmpTy (TIOArray a) (TIOArray b) = cmpTy a b
  cmpTy (TClosure a) (TClosure b) = compare a b
  cmpTy (TMemo a) (TMemo b) = cmpTy a b
  cmpTy (THolePtr a) (THolePtr b) = cmpTy a b
  cmpTy (TPacked4 a) (TPacked4 b) = compare (packed4Code a) (packed4Code b)
  cmpTy (TVec n1 a) (TVec n2 b) = thenCmp (compare n1 n2) (cmpTy a b)
  cmpTy (TFin a) (TFin b) = compare a b
  cmpTy a b = compare (tyTag a) (tyTag b)

  cmpTyList : List Ty -> List Ty -> Ordering
  cmpTyList [] [] = EQ
  cmpTyList [] (_ :: _) = LT
  cmpTyList (_ :: _) [] = GT
  cmpTyList (x :: xs) (y :: ys) = thenCmp (cmpTy x y) (cmpTyList xs ys)

-- Canonical physical drop behavior of one managed slot. Leaf heap sums (no
-- managed fields, hence never cyclic or SCC-crossing), unmanaged arrays/buffers,
-- and unmanaged IORefs collapse whenever their load metadata and free action match.
data DropTargetKey
  = KeyLeafSum Bool Nat Nat CellFreeMode
  | KeyLeafMaybeCell Nat
  | KeyLeafRef Nat
  | KeyExact Ty

dropTargetTag : DropTargetKey -> Nat
dropTargetTag (KeyLeafSum _ _ _ _) = 0
dropTargetTag (KeyLeafMaybeCell _) = 1
dropTargetTag (KeyLeafRef _)       = 2
dropTargetTag (KeyExact _)         = 3

Eq DropTargetKey where
  KeyLeafSum n1 a1 l1 f1 == KeyLeafSum n2 a2 l2 f2 = n1 == n2 && a1 == a2 && l1 == l2 && f1 == f2
  KeyLeafMaybeCell a1    == KeyLeafMaybeCell a2    = a1 == a2
  KeyLeafRef b1          == KeyLeafRef b2          = b1 == b2
  KeyExact t1            == KeyExact t2            = t1 == t2
  _                      == _                      = False

Ord DropTargetKey where
  compare (KeyLeafSum n1 a1 l1 f1) (KeyLeafSum n2 a2 l2 f2) =
    thenCmp (compare n1 n2) (thenCmp (compare a1 a2) (thenCmp (compare l1 l2) (compare f1 f2)))
  compare (KeyLeafMaybeCell a1) (KeyLeafMaybeCell a2) = compare a1 a2
  compare (KeyLeafRef b1) (KeyLeafRef b2) = compare b1 b2
  compare (KeyExact t1) (KeyExact t2) = cmpTy t1 t2
  compare a b = compare (dropTargetTag a) (dropTargetTag b)

record SlotReleaseKey where
  constructor MkSlotReleaseKey
  byteOffset : Nat
  slotAlign  : Nat
  target     : DropTargetKey

Eq SlotReleaseKey where
  a == b = a.byteOffset == b.byteOffset && a.slotAlign == b.slotAlign && a.target == b.target

Ord SlotReleaseKey where
  compare a b =
    thenCmp (compare a.byteOffset b.byteOffset)
      (thenCmp (compare a.slotAlign b.slotAlign) (compare a.target b.target))

record CtorReleaseKey where
  constructor MkCtorReleaseKey
  freeKey : Maybe CellFreeMode
  slots   : List SlotReleaseKey

Eq CtorReleaseKey where
  a == b = a.freeKey == b.freeKey && a.slots == b.slots

Ord CtorReleaseKey where
  compare a b = thenCmp (compare a.freeKey b.freeKey) (compare a.slots b.slots)

record ReleaseArm where
  constructor MkReleaseArm
  rep        : CtorLayout
  freeMode   : CellFreeMode
  hasManaged : Bool
  ctorIds    : List Nat

record SpineContEntry where
  constructor MkSpineContEntry
  freeMode : CellFreeMode
  block    : BlockId
  dyingPhi : PhiId
  nextPhi  : PhiId
  dyingVal : LlvmVal
  nextVal  : LlvmVal

record SingleTailKey where
  constructor MkSingleTailKey
  freeMode  : CellFreeMode
  targetSid : Nat

Eq SingleTailKey where
  a == b = a.freeMode == b.freeMode && a.targetSid == b.targetSid

Ord SingleTailKey where
  compare a b = thenCmp (compare a.freeMode b.freeMode) (compare a.targetSid b.targetSid)

record SingleTailEntry where
  constructor MkSingleTailEntry
  key       : SingleTailKey
  block     : BlockId
  dyingPhi  : PhiId
  cellPhi   : PhiId
  pushedPhi : PhiId
  dyingVal  : LlvmVal
  cellVal   : LlvmVal
  pushedVal : LlvmVal

record PairTailKey where
  constructor MkPairTailKey
  freeMode : CellFreeMode
  firstSid : Nat
  secondSid : Nat

Eq PairTailKey where
  a == b = a.freeMode == b.freeMode && a.firstSid == b.firstSid && a.secondSid == b.secondSid

Ord PairTailKey where
  compare a b =
    thenCmp (compare a.freeMode b.freeMode)
      (thenCmp (compare a.firstSid b.firstSid) (compare a.secondSid b.secondSid))

record PairTailEntry where
  constructor MkPairTailEntry
  key    : PairTailKey
  block  : BlockId
  d1Phi  : PhiId
  v1Phi  : PhiId
  d2Phi  : PhiId
  v2Phi  : PhiId
  d1Val  : LlvmVal
  v1Val  : LlvmVal
  d2Val  : LlvmVal
  v2Val  : LlvmVal

slotDropTargetKey : ModCtx s -> Ty -> ST s DropTargetKey
slotDropTargetKey mod ty = case ty of
  TSum sid => case findSum sid mod.layouts of
    Just si =>
      if sumHasHeapCell si.repr && not (sumNeedsReleaseHelper mod.layouts si)
        then do
          let pf = ptrFactsFor mod.layouts ty
              nicheLim = case si.repr of
                           SLPtrNiche u n => atomLimit u n
                           _ => 0
          fm <- case si.uniformCellBytes of
                  Just sz => do
                    unknown <- isJust <$> lookupSumEntry mod.unsizedCells sid
                    pure (if unknown then FreeUnsized else FreeSized sz)
                  Nothing => pure FreeUnsized
          pure (KeyLeafSum pf.nonNull pf.align nicheLim fm)
        else pure (KeyExact ty)
    Nothing => pure (KeyExact ty)
  TBuffer => pure (KeyLeafMaybeCell wordBytes)
  TIOArray el => if isManagedTy el then pure (KeyExact ty) else pure (KeyLeafMaybeCell wordBytes)
  TArray _ el => if isManagedTy el then pure (KeyExact ty) else pure (KeyLeafMaybeCell (slotAlign (slotLayout mod.layouts el)))
  TLArray _ el => if isManagedTy el then pure (KeyExact ty) else pure (KeyLeafMaybeCell (slotAlign (slotLayout mod.layouts el)))
  TIORef el => if isManagedTy el then pure (KeyExact ty) else pure (KeyLeafRef (refBytes (slotLayout mod.layouts el)))
  _ => pure (KeyExact ty)

ctorManagedKeys : ModCtx s -> CtorLayout -> ST s (List SlotReleaseKey)
ctorManagedKeys mod cl = go (ctorFields cl) []
  where
    go : List FieldSlot -> List SlotReleaseKey -> ST s (List SlotReleaseKey)
    go [] acc = pure (reverse acc)
    go (s :: ss) acc =
      ifST (managedSlot mod.layouts s)
        (do k <- slotDropTargetKey mod s.ty
            go ss (MkSlotReleaseKey s.byteOffset (alignBytes s.align) k :: acc))
        (go ss acc)

-- Group payload constructors with identical physical release behavior so every
-- matching tag in the switch branches to one shared arm block.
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
      armReps   <- newSTVec 8
      armIds    <- newSTNatMap 8
      forEachST pCtors (\cl => do
        fm <- ifST includeFree (cellFreeMode unsized cl) (pure FreeUnsized)
        skeys <- ctorManagedKeys mod cl
        let key = MkCtorReleaseKey (if includeFree then Just fm else Nothing) skeys
        km <- readSTRef keyMapRef
        case SM.lookup key km of
          Just idx => consNatMap armIds idx cl.ctorId
          Nothing => do
            idx <- pushSTVec armReps (cl, fm, not (isNil skeys))
            insertNatMap armIds idx [cl.ctorId]
            writeSTRef keyMapRef (SM.insert key idx km))
      n <- lenSTVec armReps
      out <- newSTVec n
      forRangeST 0 n (\i => do
        mrep <- readSTVec armReps i
        mids <- lookupNatMap armIds i
        case (mrep, mids) of
          (Just (cl, fm, hasM), Just ids) => do
            _ <- pushSTVec out (MkReleaseArm cl fm hasM (reverse ids))
            pure ()
          _ => pure ())
      toListSTVec out

emitGroupedCtorSwitch : EmitCtx s -> LlvmVal -> SumLayoutInfo -> String -> BlockId ->
                        List ReleaseArm ->
                        (ReleaseArm -> ST s (Maybe BlockId)) ->
                        (ReleaseArm -> ST s ()) -> ST s ()
emitGroupedCtorSwitch ctx cell si armPfx defBB arms directTarget onArm = case arms of
  [] => emitBr ctx defBB
  [arm] => do
    mbb <- directTarget arm
    case mbb of
      Just bb => emitBr ctx bb
      Nothing => onArm arm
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
          _ <- pushSTVec emittedArms (arm, armBB)
          pure armBB
      whenST (bb /= defBB) $
        forEachST arm.ctorIds (\cid => do
          _ <- pushSTVec switchPairs (ci32 cid, bb)
          pure ()))
    pairs <- toListSTVec switchPairs
    emitSwitch ctx tag defBB pairs
    forEachVecST emittedArms (\(arm, bb) => do setInsertPoint ctx bb; onArm arm)

-- Only the last owner crosses a sum boundary. A component can defer
-- just that action without duplicating the container traversal or RC.
Sink : Type -> Type
Sink s = Nat -> LlvmVal -> ST s ()

mutual
  dropSlotFuel : Nat -> Sink s -> EmitCtx s -> LlvmVal -> Ty -> ST s ()
  dropSlotFuel Z _ _ _ _ = pure ()
  dropSlotFuel (S fuel) sink ctx elem elTy = whenST (isManagedTy elTy) $ case elTy of
    TSum sid => do
      case findSum sid ctx.mod.layouts of
        Just si => whenST si.needsRC $ case si.repr of
          SLNullPtrOption _ _ _ pty => do
            nn <- emitICmp ctx "ne" elem (nullOptionVal pty)
            emitIfTrue ctx nn "drop.opt" (dropValueFuel fuel sink ctx elem pty DropFull)
          SLInlineProd slots _ => dropProdFuel fuel sink ctx elem 0 (map snd slots) Nothing
          SLInlineOption _ _ slots _ => do
            tag8 <- emitExtractValue ctx elem 0 lI8
            isP <- emitICmp ctx "ne" tag8 (mkConstInt 8 0)
            emitIfTrue ctx isP "drop.iopt" (dropProdFuel fuel sink ctx elem 1 (map snd slots) Nothing)
          SLInlineEither t0 _ t1 _ _ => do
            fv <- emitExtractValue ctx elem 1 (llvmTy ctx.mod.layouts t0)
            ifST (t0 == t1)
              (dropSlotFuel fuel sink ctx fv t0)
              (do tag8 <- emitExtractValue ctx elem 0 lI8
                  is0 <- emitICmp ctx "eq" tag8 (mkConstInt 8 0)
                  emitIfElse ctx is0 "drop.eith"
                    (dropSlotFuel fuel sink ctx fv t0)
                    (dropSlotFuel fuel sink ctx fv t1))
          _ => dropNZ fuel elem elTy
        Nothing => dropNZ fuel elem elTy
    TProd els => dropProdFuel fuel sink ctx elem 0 els Nothing
    _ => dropNZ fuel elem elTy
    where
      dropNZ : Nat -> LlvmVal -> Ty -> ST s ()
      dropNZ f v t = case v.ty of
        LPtr    => do nn <- emitICmp ctx "ne" v nullPtr; emitIfTrue ctx nn "drop.nn" (dropValueFuel f sink ctx v t DropFull)
        LInt bw => do nz <- emitICmp ctx "ne" v (mkConstInt bw 0); emitIfTrue ctx nz "drop.nz" (dropValueFuel f sink ctx v t DropFull)
        _       => dropValueFuel f sink ctx v t DropFull

  dropProdFuel : Nat -> Sink s -> EmitCtx s -> LlvmVal -> Nat -> List Ty -> Maybe DropKind -> ST s ()
  dropProdFuel _ _ _ _ _ [] _ = pure ()
  dropProdFuel fuel sink ctx agg i (t :: ts) mDk = do
    whenST (isManagedTy t) $ do
      fv <- emitExtractValue ctx agg i (llvmTy ctx.mod.layouts t)
      case mDk of
        Nothing => dropSlotFuel fuel sink ctx fv t
        Just dk => dropValueFuel fuel sink ctx fv t dk
    dropProdFuel fuel sink ctx agg (S i) ts mDk

  dropObjArrayFuel : Nat -> Sink s -> EmitCtx s -> LlvmVal -> Ty -> Ty -> ST s ()
  dropObjArrayFuel fuel sink ctx val arrTy elTy = do
    whenST (isManagedTy elTy) $ do
      let lays = ctx.mod.layouts
          slot = slotLayout lays elTy
      len <- loadAt ctx lI64 val cellHeaderBytes wordBytes; preBB <- getInsertBlock ctx
      condBB <- mkBB ctx "drop.oarr.cond"; bodyBB <- mkBB ctx "drop.oarr.body"; doneBB <- mkBB ctx "drop.oarr.done"
      emitBr ctx condBB; setInsertPoint ctx condBB
      (ivPhi, iv) <- createPhi ctx lI64 "drop.oarr.i"; addPhiIncoming ctx ivPhi (ci64 0) preBB
      lt <- emitICmp ctx "slt" iv len; emitCondBr ctx lt bodyBB doneBB; setInsertPoint ctx bodyBB
      ep <- emitElemPtr ctx val iv slot (arrayHeaderBytes arrTy)
      el <- loadAt ctx (llvmTy lays elTy) ep 0 (slotAlign slot)
      dropSlotFuel fuel sink ctx el elTy
      nxt <- emitBinOpFlags ctx "add" "nuw nsw" iv (ci64 1); bEnd <- getInsertBlock ctx
      addPhiIncoming ctx ivPhi nxt bEnd; emitBr ctx condBB
      setInsertPoint ctx doneBB
    freeTokCall ctx val

  dropValueFuel : Nat -> Sink s -> EmitCtx s -> LlvmVal -> Ty -> DropKind -> ST s ()
  dropValueFuel Z _ _ _ _ _ = pure ()
  dropValueFuel (S fuel) sink ctx val ty dk = whenST (isManagedTy ty || ty == TReuseTok) $ case dk of
    DropToken      => freeTokCall ctx val
    DropMaybeToken => do fn <- declFreeRt ctx.mod "idris_rt_free_maybe_token" [lPtr] False; _ <- emitCall ctx CCC lVoid fn [val]; pure ()
    _ => case ty of
      TProd els => dropProdFuel fuel sink ctx val 0 els (Just dk)
      TBuilder => do
        cell <- emitExtractValue ctx val 0 lPtr
        lfn <- declRt ctx.mod "idris_rt_last_maybe_cell" lI1 [lPtr] EffDefault False False False
        isL <- emitCall ctx CCC lI1 lfn [cell]
        emitIfTrue ctx isL "drop.bld" (freeStrCall ctx cell)
      TSum sid => do
        whenJustST (findSum sid ctx.mod.layouts) (\si =>
          whenST si.needsRC $ case si.repr of
            SLNullPtrOption _ _ _ pty => do
              nn <- emitICmp ctx "ne" val (nullOptionVal pty)
              emitIfTrue ctx nn "drop.opt" (dropValueFuel fuel sink ctx val pty dk)
            SLInlineProd slots _ => dropProdFuel fuel sink ctx val 0 (map snd slots) (Just dk)
            SLInlineOption _ _ slots _ => do
              tag8 <- emitExtractValue ctx val 0 lI8
              isP <- emitICmp ctx "ne" tag8 (mkConstInt 8 0)
              emitIfTrue ctx isP "drop.iopt" (dropProdFuel fuel sink ctx val 1 (map snd slots) (Just dk))
            SLInlineEither t0 _ t1 _ _ => do
              fv <- emitExtractValue ctx val 1 (llvmTy ctx.mod.layouts t0)
              ifST (t0 == t1)
                (dropValueFuel fuel sink ctx fv t0 dk)
                (do tag8 <- emitExtractValue ctx val 0 lI8
                    is0 <- emitICmp ctx "eq" tag8 (mkConstInt 8 0)
                    emitIfElse ctx is0 "drop.eith"
                      (dropValueFuel fuel sink ctx fv t0 dk)
                      (dropValueFuel fuel sink ctx fv t1 dk))
            _ => case dk of
              DropUnshare => emitOnSumHeap ctx val (Just si) "unsh" (emitUnshareFast ctx val)
              _ => emitOnSumHeap ctx val (Just si) "niche" $ do
                isL <- emitLastCellFast ctx val
                emitIfTrue ctx isL "drop.sum" $
                  ifST (sumNeedsReleaseHelper ctx.mod.layouts si)
                    (sink sid val)
                    (case si.uniformCellBytes of
                       Just sz => do
                         unknown <- isJust <$> lookupSumEntry ctx.mod.unsizedCells sid
                         ifST unknown (freeTokCall ctx val) (emitFreeSized ctx val sz)
                       Nothing => freeTokCall ctx val))
      _ => case dk of
        DropUnshare => emitUnshareFast ctx val
        _ => case ty of
          TBig => do
            isL <- emitLastBigFast ctx val
            emitIfTrue ctx isL "drop.big" (do p <- emitCastInst ctx "inttoptr" val lPtr; freeTokCall ctx p)
          _ => do
            let lays = ctx.mod.layouts
            isL <- emitLastMaybeCellFast ctx val
            emitIfTrue ctx isL "drop.cell" $ case ty of
              TIORef el    => do
                let slot = slotLayout lays el
                whenST (isManagedTy el) $ do
                  v <- loadAt ctx (llvmTy lays el) val cellHeaderBytes (slotAlign slot)
                  dropSlotFuel fuel sink ctx v el
                emitFreeSized ctx val (refBytes slot)
              TIOArray el  => dropObjArrayFuel fuel sink ctx val ty el
              TArray _ el  => dropObjArrayFuel fuel sink ctx val ty el
              TLArray _ el => dropObjArrayFuel fuel sink ctx val ty el
              TStr         => freeStrCall ctx val
              _            => freeTokCall ctx val

dropValue : Sink s -> EmitCtx s -> LlvmVal -> Ty -> DropKind -> ST s ()
dropValue sink ctx val ty dk = dropValueFuel (S (sumCount ctx.mod.layouts)) sink ctx val ty dk

public export
emitDropIfNonNull : EmitCtx s -> LlvmVal -> Ty -> ST s ()
emitDropIfNonNull ctx = dropSlotFuel (S (sumCount ctx.mod.layouts)) (callSumRelease ctx) ctx

public export
emitDropOfTy : EmitCtx s -> LlvmVal -> Ty -> DropKind -> ST s ()
emitDropOfTy ctx = dropValue (callSumRelease ctx) ctx

-- 3. Sum child release and recursive components

public export ensureSumReleaseChildrenHelper : ModCtx s -> SumLayoutInfo -> ST s String
ensureSumReleaseChildrenHelper mod si = do
  let nm = sumReleaseChildName si.sumId
  fresh <- claimSymbol mod mod.sumReleaseChildDone si.sumId
  whenST fresh $ do
    let tier = if length si.ctors >= 8 then OptColdSize else OptCold
    _ <- emitHelperFn mod nm lVoid "" [(lPtr, cellArgAttrs 8)] CCC tier True (\ctx, args => case args of
      [cur] => do
        exitBB <- mkBB ctx "exit"
        arms <- groupReleaseArms ctx.mod si False
        emitGroupedCtorSwitch ctx cur si "relc.c" exitBB arms
          (\arm => pure (if arm.hasManaged then Nothing else Just exitBB))
          (\arm => do
            forEachManagedField ctx cur arm.rep (\s, fv => emitDropOfTy ctx fv s.ty DropFull)
            emitBr ctx exitBB)
        setInsertPoint ctx exitBB; emitRetVoid ctx
      _ => emitRetVoid ctx)
    pure ()
  pure nm

mapStored : Step a -> (a -> ST s b) -> ST s (Step b)
mapStored (Fixed sid) _ = pure (Fixed sid)
mapStored (Stored x) f = do y <- f x; pure (Stored y)

frameBytes : Step a -> Nat
frameBytes (Fixed _) = 8
frameBytes (Stored _) = 16

record PendingRelease where
  constructor Pending
  cell : LlvmVal
  step : Step LlvmVal

resume : EmitCtx s -> Step LlvmVal -> List LlvmVal -> ST s ()
resume ctx (Fixed sid) = emitMustTailVoid ctx (sumReleaseName sid)
resume ctx (Stored fp) = emitMustTailIndirectVoid ctx fp

pushRelease : EmitCtx s -> PendingRelease -> ST s ()
pushRelease ctx item = do
  push <- declRt ctx.mod "idris_rt_frame_push" lPtr [lI64] EffDefault False False False
  frame <- emitCall ctx CCC lPtr push [ci64 (frameBytes item.step)]
  storeAt ctx item.cell frame 0 8
  _ <- mapStored item.step (\fp => storeAt ctx fp frame 8 8)
  pure ()

popRelease : EmitCtx s -> Step () -> LlvmVal -> ST s ()
popRelease ctx shape cnt = do
  let bytes = frameBytes shape
  topFn <- declRt ctx.mod "idris_rt_frame_top" lPtr [] EffDefault False False False
  popFn <- declRt ctx.mod "idris_rt_frame_pop" lVoid [lI64] EffDefault False False False
  top <- emitCall ctx CCC lPtr topFn []
  frame <- gep8Signed ctx top (negate (cast bytes))
  cell <- loadAt ctx lPtr frame 0 8
  step <- mapStored shape (\_ => loadAt ctx lPtr frame 8 8)
  _ <- emitCall ctx CCC lVoid popFn [ci64 bytes]
  rem <- emitBinOpFlags ctx "sub" "nsw" cnt (ci64 1)
  resume ctx step [cell, rem]

emitSccPop : ModCtx s -> ST s ()
emitSccPop mod = do
  _ <- emitHelperFn mod sccPopName lVoid "" [(lPtr, ""), (lI64, "")] CCTail OptHot True (\ctx, args => case args of
    [_, cnt] => popRelease ctx (Stored ()) cnt
    _ => emitRetVoid ctx)
  pure ()

-- Allocate the cursor once, on the first arm that actually needs it.
-- A spine has no cursor and never pushes a sibling.
record Cursor where
  constructor MkCursor
  nextCell : LlvmVal
  nextStep : Step LlvmVal
  depth : LlvmVal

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

emitSumSccStep : ModCtx s -> Nat -> Step () -> SumLayoutInfo -> ST s ()
emitSumSccStep mod myGrp shape si = do
  let tier = if length si.ctors >= 8 then OptSize else OptHot
  _ <- emitHelperFn mod (sumReleaseName si.sumId) lVoid "" [(lPtr, cellArgAttrs 8), (lI64, "")] CCTail tier True (\ctx, args =>
    case args of [c, p] => emitStepBody ctx c p; _ => emitRetVoid ctx)
  pure ()
  where
    -- A field may contain several owners, even on its first visit.
    -- Only a cell that passed its last-owner gate can occupy the cursor.
    enqueue : EmitCtx s -> Cursor -> Nat -> LlvmVal -> ST s ()
    enqueue ctx (MkCursor ncS nsS npS) sid cell = do
      group <- lookupSumEntry mod.sumSccGroup sid
      ifST (resumesIn (Just myGrp) group)
        (do prev <- loadAt ctx lPtr ncS 0 0
            has <- emitICmp ctx "ne" prev nullPtr
            emitIfTrue ctx has "scc.sp" $ do
              ps <- mapStored nsS (\slot => loadAt ctx lPtr slot 0 0)
              pushRelease ctx (Pending prev ps)
              old <- loadAt ctx lI64 npS 0 0
              more <- emitBinOpFlags ctx "add" "nuw" old (ci64 1)
              storeAt ctx more npS 0 0
            storeAt ctx cell ncS 0 0
            _ <- mapStored nsS (\slot => storeAt ctx (mkConst lPtr (llvmGlobalRef (sumReleaseName sid))) slot 0 0)
            pure ())
        (callSumRelease ctx sid cell)

    emitStepBody : EmitCtx s -> LlvmVal -> LlvmVal -> ST s ()
    emitStepBody ctx argCell argPushed = do
      entryBB <- getInsertBlock ctx
      loopBB <- mkBB ctx "loop"
      defBB <- mkBB ctx "def"; popOrRetBB <- mkBB ctx "pop.ret"; retBB <- mkBB ctx "ret"; popBB <- mkBB ctx "pop"
      emitBr ctx loopBB
      setInsertPoint ctx loopBB
      (cellPhi, curCell) <- createPhi ctx lPtr "cur"
      (pushedPhi, initPushed) <- createPhi ctx lI64 "cur.p"
      addPhiIncoming ctx cellPhi argCell entryBB
      addPhiIncoming ctx pushedPhi argPushed entryBB
      setInsertPoint ctx popOrRetBB; (popPushedPhi, popPushed) <- createPhi ctx lI64 "pushed"
      isZ <- emitICmp ctx "eq" popPushed (ci64 0); emitCondBr ctx isZ retBB popBB
      setInsertPoint ctx retBB; emitRetVoid ctx; setInsertPoint ctx popBB
      case shape of
        Fixed _ => popRelease ctx shape popPushed
        Stored _ => emitMustTailVoid ctx sccPopName [nullPtr, popPushed]
      setInsertPoint ctx defBB; freeTokCall ctx curCell; addPhiIncoming ctx popPushedPhi initPushed defBB; emitBr ctx popOrRetBB
      setInsertPoint ctx loopBB
      let selfRef = mkConst lPtr (llvmGlobalRef (sumReleaseName si.sumId))
      cache <- newSTRef (the (Maybe Cursor) Nothing)
      let tailOrPop : LlvmVal -> Step LlvmVal -> LlvmVal -> LlvmVal -> ST s ()
          tailOrPop cond fp cell pushed = do
            goBB <- mkBB ctx "scc.go"; curBB <- getInsertBlock ctx
            addPhiIncoming ctx popPushedPhi pushed curBB
            emitCondBr ctx cond goBB popOrRetBB; setInsertPoint ctx goBB
            case fp of
              Fixed target =>
                if target == si.sumId
                  then do addPhiIncoming ctx cellPhi cell goBB
                          addPhiIncoming ctx pushedPhi pushed goBB
                          emitBr ctx loopBB
                  else resume ctx (Fixed target) [cell, pushed]
              Stored fnVal => do
                otherBB <- mkBB ctx "scc.other"
                isSelf <- emitICmp ctx "eq" fnVal selfRef
                addPhiIncoming ctx cellPhi cell goBB
                addPhiIncoming ctx pushedPhi pushed goBB
                emitCondBr ctx isSelf loopBB otherBB
                setInsertPoint ctx otherBB
                resume ctx (Stored fnVal) [cell, pushed]
      let stepDirect : Nat -> LlvmVal -> LlvmVal -> ST s ()
          stepDirect target cell pushed =
            if target == si.sumId then do
              bb <- getInsertBlock ctx
              addPhiIncoming ctx cellPhi cell bb
              addPhiIncoming ctx pushedPhi pushed bb
              emitBr ctx loopBB
            else resume ctx (Fixed target) [cell, pushed]
      arms <- groupReleaseArms ctx.mod si True
      let multiArm = case arms of (_ :: _ :: _) => True; _ => False
      freePopMap <- newSTNatMap 4
      freePopList <- newSTVec 4
      let getFreePopBlock : CellFreeMode -> ST s BlockId
          getFreePopBlock FreeUnsized = pure defBB
          getFreePopBlock (FreeSized sz) = do
            mbb <- lookupNatMap freePopMap sz
            case mbb of
              Just bb => pure bb
              Nothing => do
                bb <- mkBB ctx ("free.pop." ++ show sz)
                insertNatMap freePopMap sz bb
                _ <- pushSTVec freePopList (sz, bb)
                pure bb
      cursorFinishRef <- newSTRef (the (Maybe (BlockId, Cursor)) Nothing)
      cursorFreeMap <- newSTRef (the (SM.SortedMap CellFreeMode BlockId) SM.empty)
      cursorFreeList <- newSTVec 4
      let getCursorFreeBlock : Cursor -> CellFreeMode -> ST s BlockId
          getCursorFreeBlock cursor fm = do
            mf <- readSTRef cursorFinishRef
            whenST (isNothing mf) $ do
              fbb <- mkBB ctx "cur.fin"
              writeSTRef cursorFinishRef (Just (fbb, cursor))
            cm <- readSTRef cursorFreeMap
            case SM.lookup fm cm of
              Just bb => pure bb
              Nothing => do
                let nm = case fm of FreeUnsized => "cur.free.tok"; FreeSized sz => "cur.free." ++ show sz
                bb <- mkBB ctx nm
                writeSTRef cursorFreeMap (SM.insert fm bb cm)
                _ <- pushSTVec cursorFreeList (fm, bb)
                pure bb
      singleTailMap <- newSTRef (the (SM.SortedMap SingleTailKey SingleTailEntry) SM.empty)
      singleTailList <- newSTVec 4
      let branchSingleTail : CellFreeMode -> Nat -> LlvmVal -> LlvmVal -> LlvmVal -> ST s ()
          branchSingleTail fm targetSid cond cellVal pushedVal = do
            let key = MkSingleTailKey fm targetSid
            sm <- readSTRef singleTailMap
            entry <- case SM.lookup key sm of
              Just e => pure e
              Nothing => do
                let szTag = case fm of FreeUnsized => "tok"; FreeSized sz => show sz
                bb <- mkBB ctx ("free.tail." ++ szTag ++ ".s" ++ show targetSid)
                (dPhi, dVal) <- createPhiIn ctx bb lI1 "ft.d"
                (cPhi, cVal) <- createPhiIn ctx bb lPtr "ft.c"
                (pPhi, pVal) <- createPhiIn ctx bb lI64 "ft.p"
                let e = MkSingleTailEntry key bb dPhi cPhi pPhi dVal cVal pVal
                writeSTRef singleTailMap (SM.insert key e sm)
                _ <- pushSTVec singleTailList e
                pure e
            curBB <- getInsertBlock ctx
            addPhiIncoming ctx entry.dyingPhi cond curBB
            addPhiIncoming ctx entry.cellPhi cellVal curBB
            addPhiIncoming ctx entry.pushedPhi pushedVal curBB
            emitBr ctx entry.block
      pairTailMap <- newSTRef (the (SM.SortedMap PairTailKey PairTailEntry) SM.empty)
      pairTailList <- newSTVec 4
      let branchPairTail : CellFreeMode -> Nat -> Nat -> LlvmVal -> LlvmVal -> LlvmVal -> LlvmVal -> ST s ()
          branchPairTail fm s1 s2 d1 fv1 d2 fv2 = do
            let key = MkPairTailKey fm s1 s2
            pm <- readSTRef pairTailMap
            entry <- case SM.lookup key pm of
              Just e => pure e
              Nothing => do
                let szTag = case fm of FreeUnsized => "tok"; FreeSized sz => show sz
                bb <- mkBB ctx ("free.pair." ++ szTag ++ ".s" ++ show s1 ++ "_" ++ show s2)
                (d1Phi, d1Val) <- createPhiIn ctx bb lI1 "fp.d1"
                (v1Phi, v1Val) <- createPhiIn ctx bb lPtr "fp.v1"
                (d2Phi, d2Val) <- createPhiIn ctx bb lI1 "fp.d2"
                (v2Phi, v2Val) <- createPhiIn ctx bb lPtr "fp.v2"
                let e = MkPairTailEntry key bb d1Phi v1Phi d2Phi v2Phi d1Val v1Val d2Val v2Val
                writeSTRef pairTailMap (SM.insert key e pm)
                _ <- pushSTVec pairTailList e
                pure e
            curBB <- getInsertBlock ctx
            addPhiIncoming ctx entry.d1Phi d1 curBB
            addPhiIncoming ctx entry.v1Phi fv1 curBB
            addPhiIncoming ctx entry.d2Phi d2 curBB
            addPhiIncoming ctx entry.v2Phi fv2 curBB
            emitBr ctx entry.block
      let emitPairBody : CellFreeMode -> Nat -> Nat -> LlvmVal -> LlvmVal -> LlvmVal -> LlvmVal -> ST s ()
          emitPairBody fm s1 s2 d1 fv1 d2 fv2 =
            ifST (s1 == s2)
              (do c1 <- emitSelect ctx d1 fv1 nullPtr
                  d2BB <- mkBB ctx "scc.d2"
                  spBB <- mkBB ctx "scc.sp"
                  doneBB <- mkBB ctx "scc.done"
                  curBB <- getInsertBlock ctx
                  emitCondBr ctx d2 d2BB doneBB
                  setInsertPoint ctx d2BB
                  has1 <- emitICmp ctx "ne" c1 nullPtr
                  emitCondBr ctx has1 spBB doneBB
                  setInsertPoint ctx spBB
                  let sp1 : Step LlvmVal = case shape of
                        Fixed _ => Fixed s1
                        Stored _ => Stored (mkConst lPtr (llvmGlobalRef (sumReleaseName s1)))
                  pushRelease ctx (Pending c1 sp1)
                  more <- emitBinOpFlags ctx "add" "nuw" initPushed (ci64 1)
                  spEndBB <- getInsertBlock ctx
                  emitBr ctx doneBB
                  setInsertPoint ctx doneBB
                  (nextPhi, nextCell) <- createPhi ctx lPtr "scc.nx"
                  (pushPhi, nextPushed) <- createPhi ctx lI64 "scc.np"
                  addPhiIncoming ctx nextPhi c1 curBB
                  addPhiIncoming ctx pushPhi initPushed curBB
                  addPhiIncoming ctx nextPhi fv2 d2BB
                  addPhiIncoming ctx pushPhi initPushed d2BB
                  addPhiIncoming ctx nextPhi fv2 spEndBB
                  addPhiIncoming ctx pushPhi more spEndBB
                  hasNext <- emitICmp ctx "ne" nextCell nullPtr
                  ifST multiArm
                    (branchSingleTail fm s2 hasNext nextCell nextPushed)
                    (do emitCellFree ctx curCell fm
                        tailOrPop hasNext (Fixed s2) nextCell nextPushed))
              (do emitCellFree ctx curCell fm
                  d2BB <- mkBB ctx "scc.d2"; not2BB <- mkBB ctx "scc.nd2"
                  bothBB <- mkBB ctx "scc.both"; only2BB <- mkBB ctx "scc.o2"
                  only1BB <- mkBB ctx "scc.o1"; noneBB <- mkBB ctx "scc.none"
                  emitCondBr ctx d2 d2BB not2BB
                  setInsertPoint ctx d2BB
                  emitCondBr ctx d1 bothBB only2BB
                  setInsertPoint ctx bothBB
                  let sp1 : Step LlvmVal = case shape of
                        Fixed _ => Fixed s1
                        Stored _ => Stored (mkConst lPtr (llvmGlobalRef (sumReleaseName s1)))
                  pushRelease ctx (Pending fv1 sp1)
                  more <- emitBinOpFlags ctx "add" "nuw" initPushed (ci64 1)
                  stepDirect s2 fv2 more
                  setInsertPoint ctx only2BB
                  stepDirect s2 fv2 initPushed
                  setInsertPoint ctx not2BB
                  emitCondBr ctx d1 only1BB noneBB
                  setInsertPoint ctx only1BB
                  stepDirect s1 fv1 initPushed
                  setInsertPoint ctx noneBB
                  addPhiIncoming ctx popPushedPhi initPushed noneBB
                  emitBr ctx popOrRetBB)
      let runCursor : CellFreeMode -> List (Ty, LlvmVal) -> ST s ()
          runCursor fm fs = do
            cursor@(MkCursor ncS nsS npS) <- cursorFor ctx shape cache
            storeAt ctx nullPtr ncS 0 0
            _ <- mapStored nsS (\slot => storeAt ctx nullPtr slot 0 0)
            storeAt ctx initPushed npS 0 0
            forEachST (reverse fs) (\(ty, fv) => dropValue (enqueue ctx cursor) ctx fv ty DropFull)
            ifST multiArm
              (do bb <- getCursorFreeBlock cursor fm; emitBr ctx bb)
              (do emitCellFree ctx curCell fm
                  nc <- loadAt ctx lPtr ncS 0 0
                  ns <- mapStored nsS (\slot => loadAt ctx lPtr slot 0 0)
                  np <- loadAt ctx lI64 npS 0 0
                  has <- emitICmp ctx "ne" nc nullPtr
                  tailOrPop has ns nc np)
      emitGroupedCtorSwitch ctx curCell si "c" defBB arms
        (\arm => ifST (not arm.hasManaged && multiArm) (map Just (getFreePopBlock arm.freeMode)) (pure Nothing))
        (\arm => do
          children <- newSTRef (the (List (Ty, LlvmVal)) [])
          forEachManagedField ctx curCell arm.rep (\slot, fv => do
            crossing <- anyListST (\sid => resumesIn (Just myGrp) <$> lookupSumEntry mod.sumSccGroup sid)
                                  (releaseTargets mod.layouts slot.ty)
            ifST crossing (modifySTRef children ((slot.ty, fv) ::)) (emitDropOfTy ctx fv slot.ty DropFull))
          rev <- readSTRef children
          case rev of
            [] =>
              ifST multiArm
                (do bb <- getFreePopBlock arm.freeMode; emitBr ctx bb)
                (do emitCellFree ctx curCell arm.freeMode
                    bb <- getInsertBlock ctx; addPhiIncoming ctx popPushedPhi initPushed bb; emitBr ctx popOrRetBB)
            [(TSum cSid, fv)] => case findSum cSid mod.layouts of
              Just csi => ifST (sumHasHeapCell csi.repr)
                (do dying <- emitIsDyingSum ctx fv (Just csi)
                    ifST multiArm
                      (branchSingleTail arm.freeMode cSid dying fv initPushed)
                      (do emitCellFree ctx curCell arm.freeMode
                          tailOrPop dying (Fixed cSid) fv initPushed))
                (runCursor arm.freeMode rev)
              Nothing => do
                dying <- emitIsDyingSum ctx fv Nothing
                ifST multiArm
                  (branchSingleTail arm.freeMode cSid dying fv initPushed)
                  (do emitCellFree ctx curCell arm.freeMode
                      tailOrPop dying (Fixed cSid) fv initPushed)
            [(TSum sB, fvB), (TSum sA, fvA)] =>
              case (findSum sA mod.layouts, findSum sB mod.layouts) of
                (Just csiA, Just csiB) =>
                  ifST (sumHasHeapCell csiA.repr && sumHasHeapCell csiB.repr)
                    (do -- Prefer a self-link as the tail-looped second child so
                        -- spine traversal (`List Plan`, `Tree` right-spine) loops
                        -- directly without stack allocas or indirect branches.
                        let ((s1, csi1, fv1), (s2, csi2, fv2)) =
                              if sA == si.sumId && sB /= si.sumId
                                then ((sB, csiB, fvB), (sA, csiA, fvA))
                                else ((sA, csiA, fvA), (sB, csiB, fvB))
                        d1 <- emitIsDyingSum ctx fv1 (Just csi1)
                        d2 <- emitIsDyingSum ctx fv2 (Just csi2)
                        ifST multiArm
                          (branchPairTail arm.freeMode s1 s2 d1 fv1 d2 fv2)
                          (emitPairBody arm.freeMode s1 s2 d1 fv1 d2 fv2))
                    (runCursor arm.freeMode rev)
                _ => runCursor arm.freeMode rev
            fs => runCursor arm.freeMode fs)
      forEachVecST pairTailList (\e => do
        setInsertPoint ctx e.block
        emitPairBody e.key.freeMode e.key.firstSid e.key.secondSid e.d1Val e.v1Val e.d2Val e.v2Val)
      forEachVecST singleTailList (\e => do
        setInsertPoint ctx e.block
        emitCellFree ctx curCell e.key.freeMode
        tailOrPop e.dyingVal (Fixed e.key.targetSid) e.cellVal e.pushedVal)
      mFin <- readSTRef cursorFinishRef
      whenJustST mFin (\(finishBB, MkCursor ncS nsS npS) => do
        forEachVecST cursorFreeList (\(fm, bb) => do
          setInsertPoint ctx bb
          emitCellFree ctx curCell fm
          emitBr ctx finishBB)
        setInsertPoint ctx finishBB
        nc <- loadAt ctx lPtr ncS 0 0
        ns <- mapStored nsS (\slot => loadAt ctx lPtr slot 0 0)
        np <- loadAt ctx lI64 npS 0 0
        has <- emitICmp ctx "ne" nc nullPtr
        tailOrPop has ns nc np)
      forEachVecST freePopList (\(sz, bb) => do
        setInsertPoint ctx bb
        emitFreeSized ctx curCell sz
        addPhiIncoming ctx popPushedPhi initPushed bb
        emitBr ctx popOrRetBB)

emitSumSpineRelease : ModCtx s -> SumLayoutInfo -> ST s ()
emitSumSpineRelease mod si = do
  let tier = if length si.ctors >= 8 then OptSize else OptHot
  _ <- emitHelperFn mod (sumReleaseName si.sumId) lVoid "" [(lPtr, cellArgAttrs 8)] CCC tier True (\ctx, args => case args of
    [argCell] => do
      unknown <- isJust <$> lookupSumEntry mod.unsizedCells si.sumId
      case (unknown, pureScalarSpine mod.layouts si) of
        (False, Just (cl, selfSlot)) => do
          fn <- declRt ctx.mod "idris_rt_free_spine" lVoid [lPtr, lI64, lI64] EffDefault False False False
          _ <- emitCall ctx CCC lVoid fn [argCell, ci64 selfSlot.byteOffset, ci64 (ctorTotalBytes cl)]
          emitRetVoid ctx
        _ => do
          entryBB <- getInsertBlock ctx
          loopBB <- mkBB ctx "loop"
          defBB <- mkBB ctx "def"
          retBB <- mkBB ctx "ret"
          emitBr ctx loopBB
          setInsertPoint ctx loopBB
          (cellPhi, curCell) <- createPhi ctx lPtr "cur"
          addPhiIncoming ctx cellPhi argCell entryBB
          setInsertPoint ctx retBB; emitRetVoid ctx
          setInsertPoint ctx defBB; freeTokCall ctx curCell; emitBr ctx retBB
          setInsertPoint ctx loopBB
          arms <- groupReleaseArms ctx.mod si True
          let multiArm = case arms of (_ :: _ :: _) => True; _ => False
          freeRetMap <- newSTNatMap 4
          freeRetList <- newSTVec 4
          let getFreeRetBlock : CellFreeMode -> ST s BlockId
              getFreeRetBlock FreeUnsized = pure defBB
              getFreeRetBlock (FreeSized sz) = do
                mbb <- lookupNatMap freeRetMap sz
                case mbb of
                  Just bb => pure bb
                  Nothing => do
                    bb <- mkBB ctx ("free.ret." ++ show sz)
                    insertNatMap freeRetMap sz bb
                    _ <- pushSTVec freeRetList (sz, bb)
                    pure bb
          freeContMap <- newSTRef (the (SM.SortedMap CellFreeMode SpineContEntry) SM.empty)
          freeContList <- newSTVec 4
          let branchFreeCont : CellFreeMode -> LlvmVal -> LlvmVal -> ST s ()
              branchFreeCont fm dying nextCell = do
                cm <- readSTRef freeContMap
                entry <- case SM.lookup fm cm of
                  Just e => pure e
                  Nothing => do
                    let nm = case fm of FreeUnsized => "free.cont.tok"; FreeSized sz => "free.cont." ++ show sz
                    bb <- mkBB ctx nm
                    (dPhi, dVal) <- createPhiIn ctx bb lI1 "sp.d"
                    (nPhi, nVal) <- createPhiIn ctx bb lPtr "sp.nx"
                    let e = MkSpineContEntry fm bb dPhi nPhi dVal nVal
                    writeSTRef freeContMap (SM.insert fm e cm)
                    _ <- pushSTVec freeContList e
                    pure e
                curBB <- getInsertBlock ctx
                addPhiIncoming ctx entry.dyingPhi dying curBB
                addPhiIncoming ctx entry.nextPhi nextCell curBB
                emitBr ctx entry.block
          emitGroupedCtorSwitch ctx curCell si "c" defBB arms
            (\arm => ifST (not arm.hasManaged && multiArm) (map Just (getFreeRetBlock arm.freeMode)) (pure Nothing))
            (\arm => do
              selfRef <- newSTRef (the (Maybe LlvmVal) Nothing)
              forEachManagedField ctx curCell arm.rep (\slot, fv =>
                ifST (slot.ty == TSum si.sumId)
                  (writeSTRef selfRef (Just fv))
                  (emitDropOfTy ctx fv slot.ty DropFull))
              mNext <- readSTRef selfRef
              case mNext of
                Nothing =>
                  ifST multiArm
                    (do bb <- getFreeRetBlock arm.freeMode; emitBr ctx bb)
                    (do emitCellFree ctx curCell arm.freeMode; emitBr ctx retBB)
                Just nextCell => do
                  dying <- emitIsDyingSum ctx nextCell (Just si)
                  ifST multiArm
                    (branchFreeCont arm.freeMode dying nextCell)
                    (do emitCellFree ctx curCell arm.freeMode
                        curBB <- getInsertBlock ctx
                        addPhiIncoming ctx cellPhi nextCell curBB
                        emitCondBr ctx dying loopBB retBB))
          forEachVecST freeContList (\e => do
            setInsertPoint ctx e.block
            emitCellFree ctx curCell e.freeMode
            curBB <- getInsertBlock ctx
            addPhiIncoming ctx cellPhi e.nextVal curBB
            emitCondBr ctx e.dyingVal loopBB retBB)
          forEachVecST freeRetList (\(sz, bb) => do
            setInsertPoint ctx bb
            emitFreeSized ctx curCell sz
            emitBr ctx retBB)
    _ => emitRetVoid ctx)
  pure ()

emitSumRelease : ModCtx s -> SumLayoutInfo -> ST s ()
emitSumRelease mod si = do
  let tier = if length si.ctors >= 8 then OptColdSize else OptCold
  _ <- emitHelperFn mod (sumReleaseName si.sumId) lVoid "" [(lPtr, cellArgAttrs 8)] CCC tier True (\ctx, args => case args of
    [cell] => do
      defBB <- mkBB ctx "def"
      arms <- groupReleaseArms ctx.mod si True
      let multiArm = case arms of (_ :: _ :: _) => True; _ => False
      freeSzMap <- newSTNatMap 4
      freeSzList <- newSTVec 4
      let getFreeBlock : CellFreeMode -> ST s BlockId
          getFreeBlock FreeUnsized = pure defBB
          getFreeBlock (FreeSized sz) = do
            mbb <- lookupNatMap freeSzMap sz
            case mbb of
              Just bb => pure bb
              Nothing => do
                bb <- mkBB ctx ("free.sz." ++ show sz)
                insertNatMap freeSzMap sz bb
                _ <- pushSTVec freeSzList (sz, bb)
                pure bb
      emitGroupedCtorSwitch ctx cell si "rel.c" defBB arms
        (\arm => ifST (not arm.hasManaged && multiArm) (map Just (getFreeBlock arm.freeMode)) (pure Nothing))
        (\arm => do
          forEachManagedField ctx cell arm.rep (\slot, fv => emitDropOfTy ctx fv slot.ty DropFull)
          ifST multiArm
            (do bb <- getFreeBlock arm.freeMode; emitBr ctx bb)
            (do emitCellFree ctx cell arm.freeMode; emitRetVoid ctx))
      forEachVecST freeSzList (\(sz, bb) => do
        setInsertPoint ctx bb
        emitFreeSized ctx cell sz
        emitRetVoid ctx)
      setInsertPoint ctx defBB; freeTokCall ctx cell; emitRetVoid ctx
    _ => emitRetVoid ctx)
  pure ()

public export
emitSumReleases : ModCtx s -> Bool -> List ReleaseGroup -> ST s ()
emitSumReleases mod hasSharedPop groups = do
  forEachST groups (\g => forEachST g.members (\si => do
    _ <- claimSymbol mod mod.sumReleaseKnown si.sumId
    pure ()))
  let defs = case mod.shardRole of
               ShardSingle => mod
               _ => { helperVis := VisHidden } mod
  case mod.shardRole of
    ShardMultiLeaf => whenST (any needsSharedPop groups) $ do
      _ <- declareHiddenExtern mod (MkExternDecl sccPopName "" "nounwind" lVoid [(lPtr, ""), (lI64, "")] True CCTail)
      pure ()
    _ => whenST hasSharedPop (emitSccPop defs)
  forEachST groups (\g => case g.releaseKind of
    RelAcyclic   => forEachST g.members (emitSumRelease defs)
    RelSpine _   => forEachST g.members (emitSumSpineRelease defs)
    RelStepped c => forEachST g.members (emitSumSccStep defs c (stepShape g)))

public export emitReset : EmitCtx s -> LlvmVal -> Ty -> ST s LlvmVal
emitReset = emitResetWith ensureSumReleaseChildrenHelper

-- 4. Checked-runtime CAF teardown across co-recursive suspension cycles

zeroLlvmVal : LlvmTy -> LlvmVal
zeroLlvmVal LPtr = nullPtr
zeroLlvmVal (LInt bw) = mkConstInt bw 0
zeroLlvmVal t = mkConst t "zeroinitializer"

emitIsClearHeapCell : EmitCtx s -> LlvmVal -> SumLayoutInfo -> ST s LlvmVal
emitIsClearHeapCell ctx val si = case si.repr of
  SLPtrNiche _ _ => emitIsHeapCell ctx val si
  _              => emitICmp ctx "ne" val nullPtr

tyHasMutableTargetFuel : Nat -> LayoutTable -> STBitSet s -> Ty -> ST s Bool
tyHasMutableTargetFuel Z _ _ _ = pure False
tyHasMutableTargetFuel (S k) lays inComp ty = case ty of
  TIORef el    => anyListST (\tid => maybe (pure False) (testBitST inComp) (sumSlot tid lays)) (releaseTargets lays el)
  TIOArray el  => anyListST (\tid => maybe (pure False) (testBitST inComp) (sumSlot tid lays)) (releaseTargets lays el)
  TArray _ el  => tyHasMutableTargetFuel k lays inComp el
  TLArray _ el => tyHasMutableTargetFuel k lays inComp el
  TProd ts     => anyListST (tyHasMutableTargetFuel k lays inComp) ts
  TSum sid     => case findSum sid lays of
    Just si => case si.repr of
      SLNullPtrOption _ _ _ pty  => tyHasMutableTargetFuel k lays inComp pty
      SLInlineProd slots _       => anyListST (tyHasMutableTargetFuel k lays inComp . snd) slots
      SLInlineOption _ _ slots _ => anyListST (tyHasMutableTargetFuel k lays inComp . snd) slots
      SLInlineEither t0 _ t1 _ _ =>
        ifST !(tyHasMutableTargetFuel k lays inComp t0) (pure True) (tyHasMutableTargetFuel k lays inComp t1)
      _ => pure False
    Nothing => pure False
  _ => pure False

-- Identify heap-backed sums reachable from CAF roots that can reach a cyclic
-- SCC containing a mutable reference slot. Non-cyclic CAFs keep the direct
-- drop path; cyclic co-recursive suspensions must detach mutable slots before
-- releasing the detached payloads so reference-counted cycles do not strand
-- live frontier cells at exit.
cafClearPlan : LayoutTable -> List (LlvmVal, Nat) -> ST s (List (Nat, SumLayoutInfo), SumTable s Nat)
cafClearPlan lays roots = do
  let cap = sumCount lays
  idxTable <- newSumTable lays
  ifST (cap == 0 || isNil roots) (pure ([], idxTable)) $ do
    adj    <- newSTIdTable {s} cap (the (List Nat) [])
    revAdj <- newSTIdTable {s} cap (the (List Nat) [])
    forRangeST 0 cap (\slot =>
      whenJustST (sumAtSlot slot lays) (\si =>
        eachReleaseTarget lays si (\tid =>
          whenJustST (sumSlot tid lays) (\target => do
            modifyIdTable adj slot (target ::)
            modifyIdTable revAdj target (slot ::)))))
    sccs   <- strongComponentsST adj
    inComp <- newSTBitSet cap
    backWl <- newVisitWorklist cap
    forEachST sccs (\comp => case comp of
      [] => pure ()
      slot :: rest => do
        isCyclic <- ifST (not (isNil rest)) (pure True)
                      (do es <- readIdTableOr adj slot []
                          pure (elem slot es))
        whenST isCyclic $ do
          forEachST comp (setBitST inComp)
          hasMut <- anyListST (\u => case sumAtSlot u lays of
                      Nothing => pure False
                      Just si => anyListST (\cl =>
                        anyListST (\sl =>
                          ifST (managedSlot lays sl)
                            (tyHasMutableTargetFuel (S cap) lays inComp sl.ty)
                            (pure False)) (ctorFields cl)) si.ctors) comp
          whenST hasMut (forEachST comp (\u => do _ <- pushWorklist backWl u; pure ()))
          forEachST comp (clearBitST inComp))
    drainVisitOnce backWl (\u => do
      preds <- readIdTableOr revAdj u []
      forEachST preds (\p => do _ <- pushWorklist backWl p; pure ()))
    let canReachCycle = visitedSet backWl
    fwdWl <- newVisitWorklist cap
    forEachST roots (\(_, sid) =>
      forEachST (releaseTargets lays (TSum sid)) (\tid =>
        whenJustST (sumSlot tid lays) (\slot => do _ <- pushWorklist fwdWl slot; pure ())))
    drainVisitOnce fwdWl (\u => do
      succs <- readIdTableOr adj u []
      forEachST succs (\v => do _ <- pushWorklist fwdWl v; pure ()))
    let fromCaf = visitedSet fwdWl
    out <- newSTVec cap
    nextIdx <- newSTRef (the Nat 0)
    forRangeST 0 cap (\slot => do
      a <- testBitST canReachCycle slot
      b <- testBitST fromCaf slot
      whenST (a && b) $ whenJustST (sumAtSlot slot lays) (\si => do
        idx <- readSTRef nextIdx
        writeSTRef nextIdx (S idx)
        putSumEntry idxTable si.sumId idx
        _ <- pushSTVec out (idx, si)
        pure ()))
    items <- toListSTVec out
    pure (items, idxTable)

public export
emitReleaseCafRoots : EmitCtx s -> List (LlvmVal, Nat) -> ST s ()
emitReleaseCafRoots ctx roots = do
  let lays = ctx.mod.layouts
  (items, idxTable) <- cafClearPlan lays roots
  case items of
    [] =>
      forEachST roots (\(cell, sid) => do
        let ty = TSum sid
        value <- loadAt ctx (llvmTy lays ty) cell cellHeaderBytes wordBytes
        emitDropOfTy ctx value ty DropFull)
    _ => do
      pushFn    <- declRt ctx.mod "idris_rt_frame_push" lPtr [lI64] EffDefault False False False
      topFn     <- declRt ctx.mod "idris_rt_frame_top" lPtr [] EffDefault False False False
      popFn     <- declRt ctx.mod "idris_rt_frame_pop" lVoid [lI64] EffDefault False False False
      depthSlot <- emitEntryAlloca ctx "caf.n" lI64 8
      storeAt ctx (ci64 0) depthSlot 0 8
      let tyReachesClear : Ty -> ST s Bool
          tyReachesClear t = anyListST (\tid => isJust <$> lookupSumEntry idxTable tid) (releaseTargets lays t)
      let pushFrame : LlvmVal -> Nat -> ST s ()
          pushFrame val code = do
            frame <- emitCall ctx CCC lPtr pushFn [ci64 16]
            storeAt ctx val frame 0 8
            storeAt ctx (ci64 code) frame 8 8
            old <- loadAt ctx lI64 depthSlot 0 8
            more <- emitBinOpFlags ctx "add" "nuw" old (ci64 1)
            storeAt ctx more depthSlot 0 8
      let forEachArrElem : LlvmVal -> Ty -> Ty -> (LlvmVal -> LlvmVal -> ST s ()) -> ST s ()
          forEachArrElem arr arrTy elTy body = do
            let slot = slotLayout lays elTy
            len <- loadAt ctx lI64 arr cellHeaderBytes wordBytes
            preBB  <- getInsertBlock ctx
            condBB <- mkBB ctx "caf.arr.cond"
            bodyBB <- mkBB ctx "caf.arr.body"
            doneBB <- mkBB ctx "caf.arr.done"
            emitBr ctx condBB
            setInsertPoint ctx condBB
            (ivPhi, iv) <- createPhi ctx lI64 "caf.arr.i"
            addPhiIncoming ctx ivPhi (ci64 0) preBB
            lt <- emitICmp ctx "slt" iv len
            emitCondBr ctx lt bodyBB doneBB
            setInsertPoint ctx bodyBB
            ep <- emitElemPtr ctx arr iv slot (arrayHeaderBytes arrTy)
            el <- loadAt ctx (llvmTy lays elTy) ep 0 (slotAlign slot)
            body ep el
            nxt <- emitBinOpFlags ctx "add" "nuw nsw" iv (ci64 1)
            bEnd <- getInsertBlock ctx
            addPhiIncoming ctx ivPhi nxt bEnd
            emitBr ctx condBB
            setInsertPoint ctx doneBB
      let fuel0 = S (sumCount lays)
      -- Each detached payload pushes DROP before WALK onto the LIFO frame stack,
      -- so every borrowed cell walked by WALK remains owned by an underlying DROP
      -- until all nested slot detachments finish.
      forEachST roots (\(cell, sid) => do
        let ty = TSum sid
        ifST !(tyReachesClear ty)
          (detachRefSlotFuel fuel0 idxTable pushFrame forEachArrElem ctx cell ty)
          (do value <- loadAt ctx (llvmTy lays ty) cell cellHeaderBytes wordBytes
              emitDropOfTy ctx value ty DropFull))
      loopBB <- mkBB ctx "caf.loop"
      popBB  <- mkBB ctx "caf.pop"
      doneBB <- mkBB ctx "caf.done"
      emitBr ctx loopBB
      setInsertPoint ctx loopBB
      curN <- loadAt ctx lI64 depthSlot 0 8
      more <- emitICmp ctx "ne" curN (ci64 0)
      emitCondBr ctx more popBB doneBB
      setInsertPoint ctx popBB
      top   <- emitCall ctx CCC lPtr topFn []
      frame <- gep8Signed ctx top (-16)
      val   <- loadAt ctx lPtr frame 0 8
      code  <- loadAt ctx lI64 frame 8 8
      _     <- emitCall ctx CCC lVoid popFn [ci64 16]
      rem   <- emitBinOpFlags ctx "sub" "nsw" curN (ci64 1)
      storeAt ctx rem depthSlot 0 8
      arms <- mapListST (\(idx, si) => do
        wBB <- mkBB ctx ("caf.walk." ++ show si.sumId)
        dBB <- mkBB ctx ("caf.drop." ++ show si.sumId)
        pure (idx, si, wBB, dBB)) items
      let swPairs = concatMap (\(idx, _, wBB, dBB) =>
                      [(ci64 (2 * idx), wBB), (ci64 (S (2 * idx)), dBB)]) arms
      emitSwitch ctx code loopBB swPairs
      forEachST arms (\(_, si, wBB, dBB) => do
        setInsertPoint ctx wBB
        walkSumCell fuel0 idxTable pushFrame forEachArrElem ctx si val loopBB
        setInsertPoint ctx dBB
        emitDropOfTy ctx val (TSum si.sumId) DropFull
        emitBr ctx loopBB)
      setInsertPoint ctx doneBB
  where
    reachesClear : SumTable s Nat -> LayoutTable -> Ty -> ST s Bool
    reachesClear idxTable lays t =
      anyListST (\tid => isJust <$> lookupSumEntry idxTable tid) (releaseTargets lays t)

    mutual
      detachOwnedFuel : Nat -> SumTable s Nat -> (LlvmVal -> Nat -> ST s ()) ->
                        (LlvmVal -> Ty -> Ty -> (LlvmVal -> LlvmVal -> ST s ()) -> ST s ()) ->
                        EmitCtx s -> LlvmVal -> Ty -> ST s ()
      detachOwnedFuel Z _ _ _ _ _ _ = pure ()
      detachOwnedFuel (S fuel) idxTable pushF eachArr ctx val ty =
        whenST (isManagedTy ty) $
          let lays = ctx.mod.layouts in case ty of
            TSum sid => case findSum sid lays of
              Just si => do
                mIdx <- lookupSumEntry idxTable sid
                case mIdx of
                  Just idx => do
                    ok <- emitIsClearHeapCell ctx val si
                    emitIfTrue ctx ok "caf.det" $ do
                      pushF val (S (2 * idx))
                      pushF val (2 * idx)
                  Nothing => whenST si.needsRC $ case si.repr of
                    SLNullPtrOption _ _ _ pty => do
                      nn <- emitICmp ctx "ne" val (nullOptionVal pty)
                      emitIfTrue ctx nn "caf.dopt" (detachOwnedFuel fuel idxTable pushF eachArr ctx val pty)
                    SLInlineProd slots _ =>
                      detachProdFuel fuel idxTable pushF eachArr ctx val 0 (map snd slots)
                    SLInlineOption _ _ slots _ => do
                      tag8 <- emitExtractValue ctx val 0 lI8
                      isP <- emitICmp ctx "ne" tag8 (mkConstInt 8 0)
                      emitIfTrue ctx isP "caf.diopt" (detachProdFuel fuel idxTable pushF eachArr ctx val 1 (map snd slots))
                    SLInlineEither t0 _ t1 _ _ => do
                      fv <- emitExtractValue ctx val 1 (llvmTy lays t0)
                      ifST (t0 == t1)
                        (detachOwnedFuel fuel idxTable pushF eachArr ctx fv t0)
                        (do tag8 <- emitExtractValue ctx val 0 lI8
                            is0 <- emitICmp ctx "eq" tag8 (mkConstInt 8 0)
                            emitIfElse ctx is0 "caf.deith"
                              (detachOwnedFuel fuel idxTable pushF eachArr ctx fv t0)
                              (detachOwnedFuel fuel idxTable pushF eachArr ctx fv t1))
                    _ => emitDropIfNonNull ctx val ty
              Nothing => emitDropIfNonNull ctx val ty
            TProd els => detachProdFuel fuel idxTable pushF eachArr ctx val 0 els
            TIORef el =>
              ifST !(reachesClear idxTable lays el)
                (do nn <- emitICmp ctx "ne" val nullPtr
                    emitIfTrue ctx nn "caf.dref" $ do
                      detachRefSlotFuel fuel idxTable pushF eachArr ctx val el
                      emitDropOfTy ctx val ty DropFull)
                (emitDropIfNonNull ctx val ty)
            TIOArray el =>
              ifST !(reachesClear idxTable lays el)
                (do nn <- emitICmp ctx "ne" val nullPtr
                    emitIfTrue ctx nn "caf.dioa" $ do
                      let slot = slotLayout lays el
                          zVal = zeroLlvmVal (llvmTy lays el)
                      eachArr val ty el (\ep, ev => do
                        storeAt ctx zVal ep 0 (slotAlign slot)
                        detachOwnedFuel fuel idxTable pushF eachArr ctx ev el)
                      emitDropOfTy ctx val ty DropFull)
                (emitDropIfNonNull ctx val ty)
            TArray _ el =>
              ifST !(reachesClear idxTable lays el)
                (do nn <- emitICmp ctx "ne" val nullPtr
                    emitIfTrue ctx nn "caf.darr" $ do
                      eachArr val ty el (\_, ev => do
                        emitDup ctx ev el
                        detachOwnedFuel fuel idxTable pushF eachArr ctx ev el)
                      emitDropOfTy ctx val ty DropFull)
                (emitDropIfNonNull ctx val ty)
            TLArray _ el =>
              ifST !(reachesClear idxTable lays el)
                (do nn <- emitICmp ctx "ne" val nullPtr
                    emitIfTrue ctx nn "caf.dlarr" $ do
                      eachArr val ty el (\_, ev => do
                        emitDup ctx ev el
                        detachOwnedFuel fuel idxTable pushF eachArr ctx ev el)
                      emitDropOfTy ctx val ty DropFull)
                (emitDropIfNonNull ctx val ty)
            _ => emitDropIfNonNull ctx val ty

      detachProdFuel : Nat -> SumTable s Nat -> (LlvmVal -> Nat -> ST s ()) ->
                       (LlvmVal -> Ty -> Ty -> (LlvmVal -> LlvmVal -> ST s ()) -> ST s ()) ->
                       EmitCtx s -> LlvmVal -> Nat -> List Ty -> ST s ()
      detachProdFuel _ _ _ _ _ _ _ [] = pure ()
      detachProdFuel fuel idxTable pushF eachArr ctx agg i (t :: ts) = do
        whenST (isManagedTy t) $ do
          fv <- emitExtractValue ctx agg i (llvmTy ctx.mod.layouts t)
          detachOwnedFuel fuel idxTable pushF eachArr ctx fv t
        detachProdFuel fuel idxTable pushF eachArr ctx agg (S i) ts

      detachRefSlotFuel : Nat -> SumTable s Nat -> (LlvmVal -> Nat -> ST s ()) ->
                          (LlvmVal -> Ty -> Ty -> (LlvmVal -> LlvmVal -> ST s ()) -> ST s ()) ->
                          EmitCtx s -> LlvmVal -> Ty -> ST s ()
      detachRefSlotFuel Z _ _ _ _ _ _ = pure ()
      detachRefSlotFuel (S fuel) idxTable pushF eachArr ctx ref elTy = do
        let lays   = ctx.mod.layouts
            slot   = slotLayout lays elTy
            elLlvm = llvmTy lays elTy
            al     = slotAlign slot
        old <- loadAt ctx elLlvm ref cellHeaderBytes al
        case (elLlvm, elTy) of
          (LPtr, TSum sid) => do
            live <- case findSum sid lays of
              Just si => emitIsClearHeapCell ctx old si
              Nothing => emitICmp ctx "ne" old nullPtr
            emitIfTrue ctx live "caf.ref" $ do
              storeAt ctx nullPtr ref cellHeaderBytes al
              detachOwnedFuel fuel idxTable pushF eachArr ctx old elTy
          (LPtr, _) => do
            live <- emitICmp ctx "ne" old nullPtr
            emitIfTrue ctx live "caf.ref" $ do
              storeAt ctx nullPtr ref cellHeaderBytes al
              detachOwnedFuel fuel idxTable pushF eachArr ctx old elTy
          _ => do
            storeAt ctx (zeroLlvmVal elLlvm) ref cellHeaderBytes al
            detachOwnedFuel fuel idxTable pushF eachArr ctx old elTy

      walkBorrowedFuel : Nat -> SumTable s Nat -> (LlvmVal -> Nat -> ST s ()) ->
                         (LlvmVal -> Ty -> Ty -> (LlvmVal -> LlvmVal -> ST s ()) -> ST s ()) ->
                         EmitCtx s -> LlvmVal -> Ty -> ST s ()
      walkBorrowedFuel Z _ _ _ _ _ _ = pure ()
      walkBorrowedFuel (S fuel) idxTable pushF eachArr ctx val ty =
        let lays = ctx.mod.layouts in
        whenST !(reachesClear idxTable lays ty) $ case ty of
          TSum sid => case findSum sid lays of
            Just si => do
              mIdx <- lookupSumEntry idxTable sid
              case mIdx of
                Just idx => do
                  ok <- emitIsClearHeapCell ctx val si
                  emitIfTrue ctx ok "caf.wk" (pushF val (2 * idx))
                Nothing => case si.repr of
                  SLNullPtrOption _ _ _ pty => do
                    nn <- emitICmp ctx "ne" val (nullOptionVal pty)
                    emitIfTrue ctx nn "caf.wopt" (walkBorrowedFuel fuel idxTable pushF eachArr ctx val pty)
                  SLInlineProd slots _ =>
                    walkProdFuel fuel idxTable pushF eachArr ctx val 0 (map snd slots)
                  SLInlineOption _ _ slots _ => do
                    tag8 <- emitExtractValue ctx val 0 lI8
                    isP <- emitICmp ctx "ne" tag8 (mkConstInt 8 0)
                    emitIfTrue ctx isP "caf.wiopt" (walkProdFuel fuel idxTable pushF eachArr ctx val 1 (map snd slots))
                  SLInlineEither t0 _ t1 _ _ => do
                    fv <- emitExtractValue ctx val 1 (llvmTy lays t0)
                    ifST (t0 == t1)
                      (walkBorrowedFuel fuel idxTable pushF eachArr ctx fv t0)
                      (do tag8 <- emitExtractValue ctx val 0 lI8
                          is0 <- emitICmp ctx "eq" tag8 (mkConstInt 8 0)
                          emitIfElse ctx is0 "caf.weith"
                            (walkBorrowedFuel fuel idxTable pushF eachArr ctx fv t0)
                            (walkBorrowedFuel fuel idxTable pushF eachArr ctx fv t1))
                  _ => pure ()
            Nothing => pure ()
          TProd els => walkProdFuel fuel idxTable pushF eachArr ctx val 0 els
          TIORef el => do
            nn <- emitICmp ctx "ne" val nullPtr
            emitIfTrue ctx nn "caf.wref" (detachRefSlotFuel fuel idxTable pushF eachArr ctx val el)
          TIOArray el => do
            nn <- emitICmp ctx "ne" val nullPtr
            emitIfTrue ctx nn "caf.wioa" $ do
              let slot = slotLayout lays el
                  zVal = zeroLlvmVal (llvmTy lays el)
              eachArr val ty el (\ep, ev => do
                storeAt ctx zVal ep 0 (slotAlign slot)
                detachOwnedFuel fuel idxTable pushF eachArr ctx ev el)
          TArray _ el => do
            nn <- emitICmp ctx "ne" val nullPtr
            emitIfTrue ctx nn "caf.warr" (eachArr val ty el (\_, ev => walkBorrowedFuel fuel idxTable pushF eachArr ctx ev el))
          TLArray _ el => do
            nn <- emitICmp ctx "ne" val nullPtr
            emitIfTrue ctx nn "caf.wlarr" (eachArr val ty el (\_, ev => walkBorrowedFuel fuel idxTable pushF eachArr ctx ev el))
          _ => pure ()

      walkProdFuel : Nat -> SumTable s Nat -> (LlvmVal -> Nat -> ST s ()) ->
                     (LlvmVal -> Ty -> Ty -> (LlvmVal -> LlvmVal -> ST s ()) -> ST s ()) ->
                     EmitCtx s -> LlvmVal -> Nat -> List Ty -> ST s ()
      walkProdFuel _ _ _ _ _ _ _ [] = pure ()
      walkProdFuel fuel idxTable pushF eachArr ctx agg i (t :: ts) = do
        whenST !(reachesClear idxTable ctx.mod.layouts t) $ do
          fv <- emitExtractValue ctx agg i (llvmTy ctx.mod.layouts t)
          walkBorrowedFuel fuel idxTable pushF eachArr ctx fv t
        walkProdFuel fuel idxTable pushF eachArr ctx agg (S i) ts

    walkSumCell : Nat -> SumTable s Nat -> (LlvmVal -> Nat -> ST s ()) ->
                  (LlvmVal -> Ty -> Ty -> (LlvmVal -> LlvmVal -> ST s ()) -> ST s ()) ->
                  EmitCtx s -> SumLayoutInfo -> LlvmVal -> BlockId -> ST s ()
    walkSumCell fuel idxTable pushF eachArr ctx si cell loopBB = do
      let lays = ctx.mod.layouts
      relCtors <- filterM (\cl =>
        ifST (ctorIsAtom cl) (pure False)
          (anyListST (\sl => ifST (managedSlot lays sl) (reachesClear idxTable lays sl.ty) (pure False)) (ctorFields cl))) si.ctors
      let walkFields : CtorLayout -> ST s ()
          walkFields cl = do
            forEachST (ctorFields cl) (\sl =>
              whenST (managedSlot lays sl) $
                whenST !(reachesClear idxTable lays sl.ty) $ do
                  fv <- loadDecorated ctx (llvmTy lays sl.ty) sl.ty cell sl.byteOffset (max (alignBytes sl.align) 1) False True
                  walkBorrowedFuel fuel idxTable pushF eachArr ctx fv sl.ty)
            emitBr ctx loopBB
      case relCtors of
        [] => emitBr ctx loopBB
        [cl] => case si.repr of
          SLSingle => walkFields cl
          SLPtrNiche _ _ =>
            if length (filter (not . ctorIsAtom) si.ctors) == 1
              then walkFields cl
              else do
                tag <- loadCtorTag ctx cell si
                armBB <- mkBB ctx ("caf.w" ++ show si.sumId ++ ".c" ++ show cl.ctorId)
                emitSwitch ctx tag loopBB [(ci32 cl.ctorId, armBB)]
                setInsertPoint ctx armBB
                walkFields cl
          _ => do
            -- Tagged sums can hold static 8-byte atoms alongside payload constructors.
            tag <- loadCtorTag ctx cell si
            armBB <- mkBB ctx ("caf.w" ++ show si.sumId ++ ".c" ++ show cl.ctorId)
            emitSwitch ctx tag loopBB [(ci32 cl.ctorId, armBB)]
            setInsertPoint ctx armBB
            walkFields cl
        _ => do
          tag <- loadCtorTag ctx cell si
          arms <- mapListST (\cl => do bb <- mkBB ctx ("caf.w" ++ show si.sumId ++ ".c" ++ show cl.ctorId); pure (cl, bb)) relCtors
          emitSwitch ctx tag loopBB (map (\(cl, bb) => (ci32 cl.ctorId, bb)) arms)
          forEachST arms (\(cl, bb) => do setInsertPoint ctx bb; walkFields cl)
      where
        filterM : (a -> ST s Bool) -> List a -> ST s (List a)
        filterM _ [] = pure []
        filterM p (x :: xs) = do
          keep <- p x
          rest <- filterM p xs
          pure (if keep then x :: rest else rest)
