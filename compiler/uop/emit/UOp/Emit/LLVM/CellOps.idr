-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Heap cell, constructor, FBIP reuse, TRMC hole, LIFO frame, and buffer/array
||| memory op lowering in flat `Linear.ST` (Con, Reuse, Hole, FrameOp, Alloc, Load, Store, Exchange, Swap).
module UOp.Emit.LLVM.CellOps

import Data.Bits
import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.Op
import UOp.Types
import UOp.Pass.Layout
import UOp.Pass.STTables
import UOp.TargetProofs
import UOp.Emit.LLVM.Shard
import UOp.Emit.LLVM.Types
import UOp.Emit.LLVM.Constants
import UOp.Emit.LLVM.RcFast
import UOp.Emit.LLVM.Drop

%hide Prelude.(>>)
%default total

storeCtorFieldsWithHoles : EmitCtx s -> UOpNode -> LlvmVal -> CtorLayout -> List LlvmVal -> Bits64 -> Bits64 -> ST s ()
storeCtorFieldsWithHoles ctx nd cell cl vals keepMask holesMask = go 0 (ctorFields cl) vals
  where
    hasBit : Bits64 -> Nat -> Bool
    hasBit m i = i < 64 && prim__and_Bits64 (prim__shr_Bits64 m (cast i)) 1 /= 0

    go : Nat -> List FieldSlot -> List LlvmVal -> ST s ()
    go _ [] [] = pure ()
    go _ [] (_ :: _) = recordError ctx.mod (malformed nd)
    go i (_ :: slots) vs =
      if hasBit holesMask i then go (S i) slots vs
      else if hasBit keepMask i then go (S i) slots (drop 1 vs)
      else case (findLogicalField i cl, vs) of
        (Just slot, fv :: rest) => do
          whenST (slot.byteSize /= 0) (storeInv ctx fv cell slot.byteOffset (alignBytes slot.align))
          go (S i) slots rest
        _ => recordError ctx.mod (malformed nd)

storeBufferHeader : EmitCtx s -> LlvmVal -> ST s ()
storeBufferHeader ctx cell = do
  storeAt ctx (ci32 1) cell 0 4
  storeAt ctx (ci32 0) cell 4 4

initCtorHeader : EmitCtx s -> LlvmVal -> CtorLayout -> ST s ()
initCtorHeader ctx cell cl = do
  storeAt ctx (ci32 1) cell 0 4
  storeCtorTag ctx cell cl

buildInlineStruct : EmitCtx s -> LlvmTy -> List LlvmVal -> ST s LlvmVal
buildInlineStruct ctx stTy vals =
  if all isConstVal vals
    then pure (mkConst stTy ("{ " ++ fastJoinBy ", " (map showTypedVal vals) ++ " }"))
    else go (zeroVal stTy) 0 vals
  where
    go : LlvmVal -> Nat -> List LlvmVal -> ST s LlvmVal
    go acc _ [] = pure acc
    go acc i (v :: vs) = do
      acc' <- emitInsertValue ctx acc v i
      go acc' (S i) vs

buildBitPacked : EmitCtx s -> Nat -> List (Nat, LlvmVal) -> ST s LlvmVal
buildBitPacked ctx bw items =
  case traverse (\(off, v) => map (off,) (asConstInt v)) items of
    Just consts =>
      let packed = foldl (\acc, (off, n) => acc + n * pow2Nat off) 0 consts
      in pure (mkConstInt bw packed)
    Nothing => go Nothing items
  where
    dstTy : LlvmTy
    dstTy = LInt bw

    go : Maybe LlvmVal -> List (Nat, LlvmVal) -> ST s LlvmVal
    go Nothing    []           = pure (mkConstInt bw 0)
    go (Just acc) []           = pure acc
    go mAcc ((off, v) :: rest) = do
      piece <- case asConstInt v of
                 Just n  => pure (mkConstInt bw (n * pow2Nat off))
                 Nothing => do
                   e <- emitCastInst ctx "zext" v dstTy
                   if off == 0 then pure e else emitBinOp ctx "shl" e (mkConstInt bw (cast off))
      next <- case mAcc of
                Nothing  => pure piece
                Just acc => emitBinOp ctx "or" acc piece
      go (Just next) rest

public export emitCon : EmitCtx s -> UOpNode -> (sid, cid : Nat) -> Formation -> List LlvmVal -> ST s LlvmVal
emitCon ctx nd sid cid formation srcs = do
  let Just (si, cl) = sumCtor ctx.mod.layouts sid cid
    | Nothing => failEmitVal ctx (ErrTypeMismatch nd.nodeId (TCRUnknownCtor (TSum sid) (cast cid)))
  let static = isStaticCell nd
  case si.repr of
    NullablePtr atomCid _ (PPDirect _ pIdx pty) =>
      if cid == atomCid then pure (nullOptionVal pty) else field pIdx pure
    ScalarBits nw (SDNiche atomCid _ pIdx _ hi) =>
      if cid == atomCid then pure (mkConstInt (widthBits nw) hi) else field pIdx (widen (widthBits nw) 0)
    ScalarBits pw (SDEither _ idx0 hi0 _ idx1 _) =>
      if cid == 0 then field idx0 (widen (widthBits pw) 0) else field idx1 (widen (widthBits pw) hi0)
    ScalarBits pw (SDBitPacked slots _) =>
      given (traverse (\(i, _, off, _) => map (off,) (listNth i srcs)) slots) (buildBitPacked ctx (widthBits pw))
    InlineUnion UTNone [(onlyIdx, _)] _ =>
      field onlyIdx pure
    InlineUnion UTNone slots _ => given (fields slots) struct
    InlineUnion (UTOption atomCid _) slots _ =>
      if cid /= atomCid then given (fields slots) (\vs => struct (mkConstInt 8 1 :: vs))
      else withLlvmTyVal ctx (TSum sid) (pure . zeroVal)
    InlineUnion (UTEither True) [(idx0, _), (idx1, _)] _ =>
      field (if cid == 0 then idx0 else idx1) (\v => struct [mkConstInt 8 (cast cid), v])
    InlineUnion (UTEither False) [(idx0, t0), (idx1, t1)] _ =>
      if cid == 0
        then withLlvmTyVal ctx t1 (\lt1 => field idx0 (\v => struct [mkConstInt 8 0, v, zeroVal lt1]))
        else withLlvmTyVal ctx t0 (\lt0 => field idx1 (\v => struct [mkConstInt 8 1, zeroVal lt0, v]))
    _ => do
      -- Ownership has already excluded immortal cells from reference counting.
      let True = not static || (length srcs == length (ctorFields cl) && all isConstVal srcs)
        | False => bad
      ifST (ctorIsAtom cl)
        (atomConstant ctx nd.nodeId si cl)
        (ifST static
           (emitStaticCellConstant ctx.mod cl srcs)
           (do cell <- emitAllocCell ctx (FixedBytes (ctorTotalBytes cl))
               initCtorHeader ctx cell cl
               storeCtorFieldsWithHoles ctx nd cell cl srcs 0 (holeMask formation)
               pure cell))
  where
    bad : ST s LlvmVal
    bad = failEmitVal ctx (malformed nd)

    struct : List LlvmVal -> ST s LlvmVal
    struct vs = withLlvmTyVal ctx (TSum sid) (\st => buildInlineStruct ctx st vs)

    given : Maybe a -> (a -> ST s LlvmVal) -> ST s LlvmVal
    given picked k = maybe bad k picked

    fields : List (Nat, Ty) -> Maybe (List LlvmVal)
    fields = traverse (\(i, _) => listNth i srcs)

    field : Nat -> (LlvmVal -> ST s LlvmVal) -> ST s LlvmVal
    field i = given (listNth i srcs)

    widen : Nat -> Integer -> LlvmVal -> ST s LlvmVal
    widen bw base v = case asConstInt v of
      Just n  => pure (mkConstInt bw (n + base))
      Nothing => do
        ext <- emitCastInst ctx "zext" v (LInt bw)
        if base == 0 then pure ext else emitBinOpFlags ctx "add" "nuw" ext (mkConstInt bw base)

public export emitReuse : EmitCtx s -> UOpNode -> (sid, cid : Nat) -> ReusePlan -> List LlvmVal -> ST s LlvmVal
emitReuse ctx nd sid cid plan srcs = do
  let tok :: fieldVals = srcs | [] => failEmitVal ctx (malformed nd)
  let Just (si, cl) = sumCtor ctx.mod.layouts sid cid
    | Nothing => failEmitVal ctx (ErrTypeMismatch nd.nodeId (TCRUnknownCtor (TSum sid) (cast cid)))
  let recycle = do
        cell <- emitLaunderInvGroup ctx tok
        unlessST (keepsTag plan) (storeCtorTag ctx cell cl)
        storeCtorFieldsWithHoles ctx nd cell cl fieldVals (reuseMask plan) (reuseHoleMask plan)
        pure cell
  ifST (ctorIsAtom cl)
    (freeCell ctx tok FreeMaybeToken >> atomConstant ctx nd.nodeId si cl)
    (ifST (needsToken plan) recycle $ do
       hasTok <- emitICmp ctx "ne" tok nullPtr
       emitIfElseValue ctx hasTok "reuse" recycle $ do
         -- A missing token preserves no fields. Reuse operands include
         -- every logical field, even those unchanged on the hot path.
         fresh <- emitAllocCell ctx (FixedBytes (ctorTotalBytes cl))
         initCtorHeader ctx fresh cl
         storeCtorFieldsWithHoles ctx nd fresh cl fieldVals 0 (reuseHoleMask plan)
         pure fresh)

public export emitHole : FnCtx s -> UOpNode -> HoleKind -> List LlvmVal -> ST s LlvmVal
emitHole fc nd kind srcs = let ctx = fc.emit in case kind of
  HoleRoot => do
    THolePtr el <- pure nd.ty | _ => bad
    withLlvmTyVal ctx el $ \elTy => do
      slot <- emitEntryAlloca ctx "trmc.root" elTy 0
      storeAt ctx (mkConst elTy "zeroinitializer") slot 0 1
      pure slot
  HoleField fIdx => case (nd.src, srcs) of
    (sId :: _, s0 :: _) => do
      Just src <- lookupST fc.nodeMap sId | Nothing => failEmitVal ctx (ErrMissingNode sId)
      let Just slot = holeSlot ctx.mod.layouts src fIdx | Nothing => bad
      gep8 ctx s0 slot.byteOffset
    _ => bad
  HoleFill => case srcs of
    [hp, val] => do
      al <- holeAlign fc nd.src
      storeAt ctx val hp 0 al
      pure unitVal
    _ => bad
  HoleTake => case srcs of
    [hp] => do
      al <- holeAlign fc nd.src
      withLlvmTyVal ctx nd.ty (\lt => loadAt ctx lt hp 0 al)
    _ => bad
  where
    bad : ST s LlvmVal
    bad = failEmitVal fc.emit (malformed nd)

    -- A hole belongs to the allocating constructor. Another variant can
    -- put a field with the same logical index at a different offset.
    holeSlot : LayoutTable -> UOpNode -> Nat -> Maybe FieldSlot
    holeSlot layouts src fi = do
      (sid, cid) <- case src.instr of
        InstCon s c _ => Just (s, c)
        InstReuse s c _ => Just (s, c)
        _ => Nothing
      sumCtor layouts sid cid >>= findLogicalField fi . snd

    holeAlign : FnCtx s -> List UOpId -> ST s Nat
    holeAlign fc' (hpId :: _) = do
      Just hpNd <- lookupST fc'.nodeMap hpId | Nothing => pure 1
      case hpNd.instr of
        InstHole (HoleField fIdx) => case hpNd.src of
          (sId :: _) => do
            Just src <- lookupST fc'.nodeMap sId | Nothing => pure 1
            pure (maybe 1 (\slot => max (alignBytes slot.align) 1) (holeSlot fc'.emit.mod.layouts src fIdx))
          _ => pure 1
        _ => pure 1
    holeAlign _ _ = pure 1

-- Frame bases have word alignment. Omitting align would promise the
-- native ABI alignment of a wide vector or product, even after an odd
-- number of words has been pushed.
frameAlignment : Nat -> Nat
frameAlignment off = case prim__and_Bits64 (cast off) 7 of
  0 => 8
  4 => 4
  2 => 2
  6 => 2
  _ => 1

public export emitFrameOp : EmitCtx s -> UOpNode -> FrameKind -> Nat -> List LlvmVal -> ST s LlvmVal
emitFrameOp ctx nd fk n srcs = do
  let addr = \v => if v.ty == lI64 then Just v else Nothing
  let Just op = frameAccess addr fk n nd.ty srcs | _ => failEmitVal ctx (malformed nd)
  case op of
    FrameEnter bytes => emitFramePush ctx bytes >>= pointer
    FrameCursor => emitFrameTop ctx >>= pointer
    FrameLeave bytes => emitFramePop ctx bytes >> pure unitVal
    FrameRead base off => do
      p <- emitCastInst ctx "inttoptr" base lPtr
      withLlvmTyVal ctx nd.ty (\lt => loadAt ctx lt p off (frameAlignment off))
    FrameWrite base off v => do
      p <- emitCastInst ctx "inttoptr" base lPtr
      storeAt ctx v p off (frameAlignment off)
      pure unitVal
  where
    pointer : LlvmVal -> ST s LlvmVal
    pointer p = emitCastInst ctx "ptrtoint" p lI64

export
emitSequence : EmitCtx s -> UOpNode -> SlotLayout -> LlvmVal ->
               (LlvmVal -> ST s ()) -> ST s LlvmVal
emitSequence ctx nd slot countVal require = do
  let hdrBytes = arrayHeaderBytes nd.ty
      storesLen = hdrBytes > cellHeaderBytes
      eb = slot.slotStride
  safeCount <- ifST (hasStoredExtent nd.ty) (clampNonNeg countVal) (pure countVal)
  -- Check the count before forming either the byte product or the total.
  let limit = allocationLimit hdrBytes eb
  valid <- emitICmp ctx "ule" safeCount (ci64Signed limit)
  require valid
  -- CPU array handles may escape or be retained. Device placement does
  -- not change their counted representation on the host.
  payload <- emitBinOp ctx "mul" safeCount (ci64 eb)
  totBytes <- emitBinOp ctx "add" (ci64 hdrBytes) payload
  cell <- emitAllocCell ctx (RuntimeBytes totBytes)
  storeBufferHeader ctx cell
  whenST storesLen (storeInv ctx safeCount cell cellHeaderBytes wordBytes)
  -- A build publishes only after its latch has written every ordinal.
  -- Mutable sequences begin zeroed even without a stored extent.
  unlessST (nd.op == OpArrayBuild) $ do
    p <- gep8 ctx cell hdrBytes
    emitMemSetZero ctx p payload wordBytes
  pure cell
  where
    clampNonNeg : LlvmVal -> ST s LlvmVal
    clampNonNeg v = case asConstInt v of
      Just n  => pure (ci64Signed (if n < 0 then 0 else n))
      Nothing => do neg <- emitICmp ctx "slt" v (ci64 0); emitSelect ctx neg (ci64 0) v

-- The operand has already been lowered by emitAtomConstant. A mutable
-- global keeps its address, even when two atoms share a representation.
emitCaf : FnCtx s -> UOpNode -> LlvmVal -> ST s LlvmVal
emitCaf fc nd input = do
  let ctx = fc.emit
      mdl = ctx.mod
      invalid = failEmitVal ctx (ErrTypeMismatch nd.nodeId TCRInvalidCafInit)
  let True = mdl.shardRole /= ShardMultiLeaf && hwBackend mdl.opts.target.hw == BackendCpu
    | False => failEmitVal ctx (ErrPhaseViolation PhPostFrames nd.op nd.nodeId)
  let [u] = nd.src | _ => invalid
  seed <- lookupST fc.nodeMap u
  let Just (sid, cid) = cafIdentity (const seed) nd
    | Nothing => invalid
  let ty = TSum sid
      stride = (slotLayout mdl.layouts ty).slotStride
  Right expectTy <- pure (llvmTyChecked mdl ty)
    | Left err => failEmitVal ctx err
  let True = isConstVal input && input.ty == expectTy && stride <= wordBytes
    | False => invalid
  let name = "__idris_caf_s" ++ show sid ++ "_c" ++ show cid
      cell = mkConst lPtr (llvmGlobalRef name)
  (seen, roots) <- readSTRef mdl.cafGlobals
  unlessST (isJust (smLookup name seen)) $ do
    let pad = "[" ++ show (minus wordBytes stride) ++ " x i8]"
    addGlobal mdl (cell.repr ++ " = private global { { i32, i32 }, " ++ showLlvmTy input.ty
                   ++ ", " ++ pad ++ " } { " ++ staticHeaderConst 0 ++ ", " ++ showTypedVal input
                   ++ ", " ++ pad ++ " zeroinitializer }, align 8")
    writeSTRef mdl.cafGlobals (smInsert name () seen, (cell, sid) :: roots)
  pure cell

public export
emitAlloc : FnCtx s -> UOpNode -> LlvmVal ->
            (LlvmVal -> ST s ()) -> ST s LlvmVal
emitAlloc fc nd input require =
  let ctx = fc.emit
      lays = ctx.mod.layouts
      sequenceOf = \slot => emitSequence ctx nd slot input require
  in case (nd.instr, nd.ty) of
    (InstAlloc AllocCaf, _) => emitCaf fc nd input
    (_, TIORef el) => do
      let slot = slotLayout lays el
      cell <- emitAllocCell ctx (FixedBytes (refBytes slot))
      storeBufferHeader ctx cell
      emitDup ctx input el
      storeAt ctx input cell cellHeaderBytes (slotAlign slot)
      pure cell
    (_, TBuffer)      => sequenceOf byteSlot
    (_, TLArray _ el) => sequenceOf (slotLayout lays el)
    _            => failEmitVal ctx (malformed nd)

-- Keep the typed operand and LLVM value paired until the access has
-- determined which one is the address, index and replacement value.
bufferOperands : FnCtx s -> List UOpId -> List LlvmVal -> ST s (Maybe (List (Ty, LlvmVal)))
bufferOperands _ [] [] = pure (Just [])
bufferOperands fc (u :: us) (v :: vs) = do
  Just ty <- lookupValueTy fc u | Nothing => pure Nothing
  rest <- bufferOperands fc us vs
  pure (map ((ty, v) ::) rest)
bufferOperands _ _ _ = pure Nothing

slotAddress : EmitCtx s -> BufferAccess LlvmVal -> ST s (LlvmVal, Nat)
slotAddress ctx access = do
  let t = access.elementTy
      lays = ctx.mod.layouts
      slot = slotLayout lays t
      align = slotAlign slot
  case access.address of
    ExtentOf obj => do p <- gep8 ctx obj cellHeaderBytes; pure (p, wordBytes)
    RefCell ref => do p <- gep8 ctx ref cellHeaderBytes; pure (p, align)
    LinearSlot buf i => do p <- emitElemPtr ctx buf i slot (arrayHeaderBytes (TLArray 1 t)); pure (p, align)
    IOSlot buf i => do p <- emitElemPtr ctx buf i slot (arrayHeaderBytes (TIOArray t)); pure (p, align)
    ByteOffset buf i => do p <- emitElemPtr ctx buf i byteSlot (arrayHeaderBytes TBuffer); pure (p, 1)

public export
emitBufferAccess : FnCtx s -> UOpNode -> List LlvmVal -> ST s LlvmVal
emitBufferAccess fc nd srcs = do
  let ctx = fc.emit
  Just operands <- bufferOperands fc nd.src srcs
    | Nothing => failEmitVal ctx (malformed nd)
  Just access <- pure (viewBufferAccess nd.instr nd.ty operands)
    | Nothing => failEmitVal ctx (malformed nd)
  (ptr, al) <- slotAddress ctx access
  let t = access.elementTy
  case access.action of
    ReadCell => case access.address of
      ExtentOf _ => loadWithRange ctx lI64 ptr 0 al True 64 0 9223372036854775808
      _ => loadDecorated ctx t ptr 0 al False False
    WriteCell val =>
      ifST (isTrackedLayoutTy t ctx.mod.layouts)
        (withLlvmTyVal ctx t $ \lt => do
           emitDup ctx val t
           old <- loadAt ctx lt ptr 0 al
           storeAt ctx val ptr 0 al
           emitDropIfNonNull ctx old t
           pure unitVal)
        (storeAt ctx val ptr 0 al >> pure unitVal)
    ExchangeCell _ _ val => do
      old <- loadDecorated ctx t ptr 0 al False False
      storeAt ctx val ptr 0 al
      pure old
