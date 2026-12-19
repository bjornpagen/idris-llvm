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
import UOp.Emit.Driver
import UOp.Emit.LLVM.Shard
import UOp.Emit.LLVM.Types
import UOp.Emit.LLVM.Constants
import UOp.Emit.LLVM.RcFast
import UOp.Emit.LLVM.Drop

%hide Prelude.(>>)
%default total

storeCtorFieldsWithHoles : EmitCtx s -> LlvmVal -> CtorLayout -> List LlvmVal -> Bits64 -> Bits64 -> ST s ()
storeCtorFieldsWithHoles ctx cell cl vals keepMask holesMask = go 0 (length (ctorFields cl)) 0
  where
    hasBit : Bits64 -> Nat -> Bool
    hasBit m i = i < 64 && prim__and_Bits64 (prim__shr_Bits64 m (cast i)) 1 /= 0

    go : Nat -> Nat -> Nat -> ST s ()
    go _ Z _ = pure ()
    go i (S rem) srcPos =
      if hasBit holesMask i then go (S i) rem srcPos
      else if hasBit keepMask i then go (S i) rem (S srcPos)
      else case (findLogicalField i cl, listNth srcPos vals) of
        (Just slot, Just fv) => do
          whenST (slot.byteSize /= 0) (storeInv ctx fv cell slot.byteOffset (max (alignBytes slot.align) 1))
          go (S i) rem (S srcPos)
        _ => recordError ctx.mod "constructor field slot/operand mismatch"

storeBufferHeader : EmitCtx s -> LlvmVal -> ST s ()
storeBufferHeader ctx cell = do
  storeAt ctx (ci32 1) cell 0 4
  storeAt ctx (ci32 0) cell 4 4

initCtorHeader : EmitCtx s -> LlvmVal -> CtorLayout -> ST s ()
initCtorHeader ctx cell cl = do
  storeAt ctx (ci32 1) cell 0 4
  storeCtorTag ctx cell cl

pickInlineSrcs : List (Nat, Ty) -> List LlvmVal -> Maybe (List LlvmVal)
pickInlineSrcs [] _ = Just []
pickInlineSrcs ((idx, _) :: rest) srcs = do
  v <- listNth idx srcs
  vs <- pickInlineSrcs rest srcs
  pure (v :: vs)

buildInlineStruct : EmitCtx s -> LlvmTy -> List LlvmVal -> ST s LlvmVal
buildInlineStruct ctx stTy vals =
  if all isConstVal vals
    then pure (mkConst stTy ("{ " ++ fastJoinBy ", " (map showTypedVal vals) ++ " }"))
    else go (poisonVal stTy) 0 vals
  where
    go : LlvmVal -> Nat -> List LlvmVal -> ST s LlvmVal
    go acc _ [] = pure acc
    go acc i (v :: vs) = do
      acc' <- emitInsertValue ctx acc v i
      go acc' (S i) vs

pickBitSrcs : List (Nat, Ty, Nat, Nat) -> List LlvmVal -> Maybe (List (Nat, LlvmVal))
pickBitSrcs [] _ = Just []
pickBitSrcs ((li, _, off, _) :: rest) srcs = do
  v  <- listNth li srcs
  vs <- pickBitSrcs rest srcs
  Just ((off, v) :: vs)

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

public export emitCon : EmitCtx s -> CellSource g -> UOpNode -> List LlvmVal -> ST s LlvmVal
emitCon ctx cells nd srcs = case nd.instr of
  InstCon sid cid formation => do
    let msi = findSum sid ctx.mod.layouts
    case msi >>= (\si => map (\cl => (si, cl)) (findCtor cid si)) of
      Nothing => failEmitVal ctx "Op::Con unknown sum/ctor layout"
      Just (si, cl) => do
        let static = isStaticCell nd
        case si.repr of
          SLNullPtrOption atomCid _ pIdx pty =>
            if cid == atomCid then pure (nullOptionVal pty)
            else case listNth pIdx srcs of
              Just fv => pure fv
              Nothing => failEmitVal ctx "SLNullPtrOption missing payload operand"
          SLScalarNiche atomCid _ pIdx _ nw hi =>
            let bw = widthBits nw in
            if cid == atomCid then pure (mkConstInt bw hi)
            else case listNth pIdx srcs of
              Just fv => case asConstInt fv of
                Just n  => pure (mkConstInt bw n)
                Nothing => emitCastInst ctx "zext" fv (LInt bw)
              Nothing => failEmitVal ctx "SLScalarNiche missing payload operand"
          SLScalarEither _ idx0 hi0 _ idx1 pw _ =>
            let bw    = widthBits pw
                dstTy = LInt bw
            in if cid == 0 then
                 case listNth idx0 srcs of
                   Just fv => case asConstInt fv of
                     Just n  => pure (mkConstInt bw n)
                     Nothing => emitCastInst ctx "zext" fv dstTy
                   Nothing => failEmitVal ctx "SLScalarEither missing left operand"
               else
                 case listNth idx1 srcs of
                   Just fv => case asConstInt fv of
                     Just n  => pure (mkConstInt bw (n + hi0))
                     Nothing => do
                       ext <- emitCastInst ctx "zext" fv dstTy
                       emitBinOpFlags ctx "add" "nuw" ext (mkConstInt bw hi0)
                   Nothing => failEmitVal ctx "SLScalarEither missing right operand"
          SLBitPacked slots pw _ =>
            case pickBitSrcs slots srcs of
              Just picked => buildBitPacked ctx (widthBits pw) picked
              Nothing     => failEmitVal ctx "SLBitPacked field operand mismatch"
          SLInlineProd slots _ =>
            case pickInlineSrcs slots srcs of
              Just picked => buildInlineStruct ctx (llvmTy ctx.mod.layouts (TSum sid)) picked
              Nothing => failEmitVal ctx "SLInlineProd field operand mismatch"
          SLInlineOption atomCid _ slots _ =>
            let stTy = llvmTy ctx.mod.layouts (TSum sid) in
            if cid == atomCid then
              if static then pure (mkConst stTy "zeroinitializer")
              else emitInsertValue ctx (poisonVal stTy) (mkConstInt 8 0) 0
            else case pickInlineSrcs slots srcs of
              Just picked => buildInlineStruct ctx stTy (mkConstInt 8 1 :: picked)
              Nothing => failEmitVal ctx "SLInlineOption field operand mismatch"
          SLInlineEither _ idx0 _ idx1 _ =>
            let stTy = llvmTy ctx.mod.layouts (TSum sid)
                idx = if cid == 0 then idx0 else idx1
            in case listNth idx srcs of
              Just fv => buildInlineStruct ctx stTy [mkConstInt 8 (cast cid), fv]
              Nothing => failEmitVal ctx "SLInlineEither field operand mismatch"
          _ => do
            -- Ownership has already excluded immortal cells from reference counting.
            let True = not static || (length srcs == length (ctorFields cl) && all isConstVal srcs)
              | False => failEmitVal ctx ("static constructor lost its constant fields at v" ++ show nd.nodeId)
            ifST (ctorIsAtom cl)
              (atomConstant ctx si cl)
              (ifST static
                 (emitStaticCellConstant ctx.mod cl srcs)
                 (do cell <- case cells of
                       FreshCells => emitAllocCell ctx (ci64 (ctorTotalBytes cl))
                       ReservedCell make _ raw => if make == nd.nodeId then emitLaunderInvGroup ctx raw
                         else failEmitVal ctx "unexpected allocation in reserved scan"
                     initCtorHeader ctx cell cl
                     storeCtorFieldsWithHoles ctx cell cl srcs 0 (holeMask formation)
                     pure cell))
  _ => failEmitVal ctx ("expected constructor at v" ++ show nd.nodeId)

public export emitReuse : EmitCtx s -> UOpNode -> List LlvmVal -> ST s LlvmVal
emitReuse ctx nd srcs = case (nd.instr, srcs) of
  (InstReuse sid cid plan, tok :: fieldVals) => do
    let msi = findSum sid ctx.mod.layouts
    case msi >>= (\si => map (\cl => (si, cl)) (findCtor cid si)) of
      Nothing => failEmitVal ctx "Op::Reuse unknown sum/ctor layout"
      Just (si, cl) => do
        let recycle = do
              cell <- emitLaunderInvGroup ctx tok
              unlessST (keepsTag plan) (storeCtorTag ctx cell cl)
              storeCtorFieldsWithHoles ctx cell cl fieldVals (reuseMask plan) (reuseHoleMask plan)
              pure cell
        ifST (ctorIsAtom cl)
          (do fn <- declFreeRt ctx.mod "idris_rt_free_maybe_token" [lPtr] False
              _ <- emitCall ctx CCC lVoid fn [tok]
              atomConstant ctx si cl)
          (ifST (needsToken plan) recycle $ do
             hasTok <- emitICmp ctx "ne" tok nullPtr
             emitIfElseValue ctx hasTok "reuse" recycle $ do
               -- A missing token preserves no fields. Reuse operands include
               -- every logical field, even those unchanged on the hot path.
               fresh <- emitAllocCell ctx (ci64 (ctorTotalBytes cl))
               initCtorHeader ctx fresh cl
               storeCtorFieldsWithHoles ctx fresh cl fieldVals 0 (reuseHoleMask plan)
               pure fresh)
  _ => failEmitVal ctx ("Op::Reuse malformed operands at v" ++ show nd.nodeId)

public export emitHole : FnCtx s -> UOpNode -> List LlvmVal -> ST s LlvmVal
emitHole fc nd srcs = let ctx = fc.emit in case nd.instr of
  InstHole HoleRoot => do
    THolePtr el <- pure nd.ty | _ => failEmitVal ctx "missing TRMC destination type"
    let elTy = llvmTy ctx.mod.layouts el
    slot <- emitEntryAlloca ctx "trmc.root" elTy 0
    storeAt ctx (mkConst elTy "zeroinitializer") slot 0 0
    pure slot
  InstHole (HoleField fIdx) => case (nd.src, srcs) of
    (sId :: _, s0 :: _) => do
      Just src <- lookupNatMap fc.nodeMap sId
        | Nothing => failEmitVal ctx "missing TRMC destination constructor"
      let Just slot = holeSlot ctx.mod.layouts src fIdx
        | Nothing => failEmitVal ctx "missing TRMC destination slot"
      gep8 ctx s0 slot.byteOffset
    _ => failEmitVal ctx "Op::Hole Field missing cell operand"
  InstHole HoleFill => case srcs of
    (hp :: val :: _) => do storeAt ctx val hp 0 0; pure unitVal
    _ => failEmitVal ctx "Op::Hole Fill missing operands"
  InstHole HoleTake => case srcs of
    (hp :: _) => loadAt ctx (llvmTy ctx.mod.layouts nd.ty) hp 0 0
    _ => failEmitVal ctx "Op::Hole Take missing operand"
  _ => failEmitVal ctx ("expected hole instruction at v" ++ show nd.nodeId)
  where
    -- A hole belongs to the allocating constructor. Another variant can
    -- put a field with the same logical index at a different offset.
    holeSlot : LayoutTable -> UOpNode -> Nat -> Maybe FieldSlot
    holeSlot layouts src fi = do
      (sid, cid) <- case src.instr of
        InstCon s c _ => Just (s, c)
        InstReuse s c _ => Just (s, c)
        _ => Nothing
      info <- findSum sid layouts
      ctor <- findCtor cid info
      findLogicalField fi ctor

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

public export emitFrameOp : EmitCtx s -> UOpNode -> List LlvmVal -> ST s LlvmVal
emitFrameOp ctx nd srcs = do
  let InstFrameOp fk n = nd.instr | _ => failEmitVal ctx "expected frame operation"
  let addr = \v => if v.ty == lI64 then Just v else Nothing
  let Just op = frameAccess addr fk n nd.ty srcs | _ => failEmitVal ctx "invalid frame operation"
  case op of
    FrameEnter bytes => pointer "idris_rt_frame_push" [lI64] [ci64 bytes]
    FrameCursor => pointer "idris_rt_frame_top" [] []
    FrameLeave bytes => do
      fn <- declRt ctx.mod "idris_rt_frame_pop" lVoid [lI64] EffDefault False False False
      _ <- emitCall ctx CCC lVoid fn [ci64 bytes]
      pure unitVal
    FrameRead base off => do
      p <- emitCastInst ctx "inttoptr" base lPtr
      loadAt ctx (llvmTy ctx.mod.layouts nd.ty) p off (frameAlignment off)
    FrameWrite base off v => do
      p <- emitCastInst ctx "inttoptr" base lPtr
      storeAt ctx v p off (frameAlignment off)
      pure unitVal
  where
    pointer : String -> List LlvmTy -> List LlvmVal -> ST s LlvmVal
    pointer name tys args = do
      fn <- declRt ctx.mod name lPtr tys EffDefault False False False
      p <- emitCall ctx CCC lPtr fn args
      emitCastInst ctx "ptrtoint" p lI64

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
  cell <- emitAllocCell ctx totBytes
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
  let True = mdl.shardRole /= ShardMultiLeaf && not mdl.opts.emitNvptxIr && hwBackend mdl.opts.target.hw /= BackendWasm64
    | False => failEmitVal ctx "CAF outside the native root compilation unit"
  let [u] = nd.src | _ => failEmitVal ctx "missing CAF initializer"
  seed <- lookupNatMap fc.nodeMap u
  let Just (sid, cid) = cafIdentity (const seed) nd
    | Nothing => failEmitVal ctx "invalid CAF initializer"
  let ty = TSum sid
      stride = (slotLayout mdl.layouts ty).slotStride
  let True = isConstVal input && input.ty == llvmTy mdl.layouts ty && stride <= wordBytes
    | False => failEmitVal ctx "CAF requires a constant sum slot"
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
      cell <- emitAllocCell ctx (ci64 (refBytes slot))
      storeBufferHeader ctx cell
      emitDup ctx input el
      storeAt ctx input cell cellHeaderBytes (slotAlign slot)
      pure cell
    (_, TBuffer)      => sequenceOf byteSlot
    (_, TLArray _ el) => sequenceOf (slotLayout lays el)
    _            => failEmitVal ctx "invalid allocation type"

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
    | Nothing => failEmitVal ctx ("missing buffer operands for v" ++ show nd.nodeId)
  Just access <- pure (viewBufferAccess nd.instr nd.ty operands)
    | Nothing => failEmitVal ctx ("invalid buffer access at v" ++ show nd.nodeId)
  (ptr, al) <- slotAddress ctx access
  let t = access.elementTy
      lt = llvmTy ctx.mod.layouts t
  case access.action of
    ReadCell => case access.address of
      ExtentOf _ => loadWithRange ctx lI64 ptr 0 al True 64 0 9223372036854775808
      _ => loadDecorated ctx lt t ptr 0 al False False
    WriteCell val => do
      ifST (isManagedTy t)
        (do emitDup ctx val t
            old <- loadAt ctx lt ptr 0 al
            storeAt ctx val ptr 0 al
            emitDropIfNonNull ctx old t)
        (storeAt ctx val ptr 0 al)
      pure unitVal
    ExchangeCell _ _ val => do
      old <- loadDecorated ctx lt t ptr 0 al False False
      storeAt ctx val ptr 0 al
      pure old
