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
import UOp.Pass.DropSpec
import UOp.Pass.STTables
import UOp.Emit.LLVM.Types
import UOp.Emit.LLVM.Constants
import UOp.Emit.LLVM.RcFast
import UOp.Emit.LLVM.Drop

%hide Prelude.(>>)
%default total

storeCtorFields : EmitCtx s -> LlvmVal -> CtorLayout -> List LlvmVal -> Bits64 -> Bool -> ST s ()
storeCtorFields ctx cell cl vals skipMask compact = go 0 (length (ctorFields cl)) 0
  where
    go : Nat -> Nat -> Nat -> ST s ()
    go _ Z _ = pure ()
    go i (S rem) srcPos =
      let skipped = i < 64 && prim__and_Bits64 (prim__shr_Bits64 skipMask (cast i)) 1 /= 0
      in if skipped then go (S i) rem srcPos
         else let idx = if compact then srcPos else i
                  nextPos = if compact then S srcPos else srcPos
              in case (findLogicalField i cl, listNth idx vals) of
                (Just slot, Just fv) => do
                  whenST (slot.byteSize /= 0) (storeInv ctx fv cell slot.byteOffset (max (alignBytes slot.align) 1))
                  go (S i) rem nextPos
                _ => recordError ctx.mod "constructor field slot/operand mismatch"

public export
storeBufferHeader : EmitCtx s -> LlvmVal -> Nat -> ST s ()
storeBufferHeader ctx cell count = do
  storeAt ctx (ci32 count) cell 0 4
  storeAt ctx (ci32 0) cell 4 4

initCtorHeader : EmitCtx s -> LlvmVal -> CtorLayout -> ST s ()
initCtorHeader ctx cell cl = do
  storeAt ctx (ci32 1) cell 0 4
  storeCtorTag ctx cell cl

public export emitCon : EmitCtx s -> CellSource -> UOpNode -> List LlvmVal -> ST s LlvmVal
emitCon ctx cells nd srcs = case nd.instr of
  InstCon sid cid hmask => do
    msi <- lookupSum ctx.mod sid
    case msi >>= (\si => map (\cl => (si, cl)) (findCtor cid si)) of
      Nothing => failEmitVal ctx "Op::Con unknown sum/ctor layout"
      Just (si, cl) => do
        -- Ownership has already excluded immortal cells from reference counting.
        let static = isStaticCellFlag nd.flags
        let True = not static || (hmask == 0 && length srcs == length (ctorFields cl) && all isConstVal srcs)
          | False => failEmitVal ctx ("static constructor lost its constant fields at v" ++ show nd.nodeId)
        ifST (ctorIsAtom cl || sumKind si == ZeroWord)
          (emitAtomConstant ctx.mod sid cid)
          (ifST static
             (emitStaticCellConstant ctx.mod cl srcs)
             (do cell <- case cells of
                   FreshCells => emitAllocCell ctx (ci64 (ctorTotalBytes cl))
                   ReservedCell make raw => if make == nd.nodeId then emitLaunderInvGroup ctx raw
                     else failEmitVal ctx "unexpected allocation in reserved scan"
                 initCtorHeader ctx cell cl
                 storeCtorFields ctx cell cl srcs hmask True
                 pure cell))
  _ => failEmitVal ctx ("expected constructor at v" ++ show nd.nodeId)

public export emitReuse : EmitCtx s -> UOpNode -> List LlvmVal -> ST s LlvmVal
emitReuse ctx nd srcs = case (nd.instr, srcs) of
  (InstReuse sid cid mask, tok :: fieldVals) => do
    msi <- lookupSum ctx.mod sid
    case msi >>= (\si => map (\cl => (si, cl)) (findCtor cid si)) of
      Nothing => failEmitVal ctx "Op::Reuse unknown sum/ctor layout"
      Just (si, cl) =>
        ifST (ctorIsAtom cl || sumKind si == ZeroWord)
          (do fn <- declFreeRt ctx.mod "idris_rt_free_maybe_token" [lPtr] False
              _ <- emitCall ctx CCC lVoid fn [tok]
              emitAtomConstant ctx.mod sid cid)
          (ifST (hasFlag nd.flags nfReuseKnownNonNull)
             (do recycled <- emitLaunderInvGroup ctx tok
                 unlessST (hasFlag nd.flags nfReuseSameCtor) (storeCtorTag ctx recycled cl)
                 storeCtorFields ctx recycled cl fieldVals mask False
                 pure recycled)
             (do hasTok <- emitICmp ctx "ne" tok nullPtr
                 emitIfElseValue ctx hasTok "reuse"
                   (do recycled <- emitLaunderInvGroup ctx tok
                       unlessST (hasFlag nd.flags nfReuseSameCtor) (storeCtorTag ctx recycled cl)
                       storeCtorFields ctx recycled cl fieldVals mask False
                       pure recycled)
                   (do fresh <- emitAllocCell ctx (ci64 (ctorTotalBytes cl))
                       initCtorHeader ctx fresh cl
                       storeCtorFields ctx fresh cl fieldVals 0 False
                       pure fresh)))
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
emitSequence : EmitCtx s -> UOpNode -> AllocKind -> SlotLayout -> LlvmVal ->
               (LlvmVal -> ST s ()) -> ST s LlvmVal
emitSequence ctx nd ak slot countVal require = do
  let hdrBytes = arrayHeaderBytes nd.ty
      storesLen = hdrBytes > cellHeaderBytes
      eb = slot.slotStride
  safeCount <- ifST (hasStoredExtent nd.ty) (clampNonNeg countVal) (pure countVal)
  -- Check the count before forming either the byte product or the total.
  let limit = allocationLimit hdrBytes eb
  valid <- emitICmp ctx "ule" safeCount (ci64Signed limit)
  require valid
  case (ak == AllocLocal && not storesLen, asConstInt safeCount) of
    (True, Just n) =>
      ifST (n >= 0 && n <= limit)
        (emitEntryAlloca ctx "local.buf" (LArray (hdrBytes + the Nat (cast n) * eb) lI8) wordBytes)
        (emitHeapAlloc ak hdrBytes storesLen eb safeCount)
    _ => emitHeapAlloc ak hdrBytes storesLen eb safeCount
  where
    clampNonNeg : LlvmVal -> ST s LlvmVal
    clampNonNeg v = case asConstInt v of
      Just n  => pure (ci64Signed (if n < 0 then 0 else n))
      Nothing => do neg <- emitICmp ctx "slt" v (ci64 0); emitSelect ctx neg (ci64 0) v
    emitHeapAlloc : AllocKind -> Nat -> Bool -> Nat -> LlvmVal -> ST s LlvmVal
    emitHeapAlloc ak hdrBytes storesLen eb safeCount = do
      payload <- emitBinOp ctx "mul" safeCount (ci64 eb)
      totBytes <- emitBinOp ctx "add" (ci64 hdrBytes) payload
      cell <- emitAllocCell ctx totBytes
      let rc = the Nat (if ak == AllocHeapUncounted || ak == AllocArena then 0 else 1)
      storeBufferHeader ctx cell rc
      whenST storesLen $ do
        storeInv ctx safeCount cell cellHeaderBytes wordBytes
        unlessST (nd.op == OpArrayBuild) $ do
          p <- gep8 ctx cell hdrBytes
          emitMemSetZero ctx p payload wordBytes
      pure cell

public export
emitAlloc : EmitCtx s -> UOpNode -> AllocKind -> LlvmVal ->
            (LlvmVal -> ST s ()) -> ST s LlvmVal
emitAlloc ctx nd ak input require =
  let lays = ctx.mod.layouts
      sequenceOf = \slot => emitSequence ctx nd ak slot input require
  in case nd.ty of
    TIORef el => do
      let slot = slotLayout lays el
      cell <- emitAllocCell ctx (ci64 (refBytes slot))
      storeBufferHeader ctx cell 1
      emitDup ctx input el
      storeAt ctx input cell cellHeaderBytes (slotAlign slot)
      pure cell
    TBuffer      => sequenceOf byteSlot
    TIOArray el  => sequenceOf (slotLayout lays el)
    TLArray _ el => sequenceOf (slotLayout lays el)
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
