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

public export emitCon : EmitCtx s -> UOpNode -> List LlvmVal -> ST s LlvmVal
emitCon ctx nd srcs = case nd.arg of
  ArgCon sid cid hmask => do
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
             (do cell <- emitAllocCell ctx (ci64 (ctorTotalBytes cl))
                 initCtorHeader ctx cell cl
                 storeCtorFields ctx cell cl srcs hmask True
                 pure cell))
  _ => failEmitVal ctx ("Op::Con missing ArgCon at v" ++ show nd.nodeId)

public export emitReuse : EmitCtx s -> UOpNode -> List LlvmVal -> ST s LlvmVal
emitReuse ctx nd srcs = case (nd.arg, srcs) of
  (ArgReuse sid cid mask, tok :: fieldVals) => do
    msi <- lookupSum ctx.mod sid
    case msi >>= (\si => map (\cl => (si, cl)) (findCtor cid si)) of
      Nothing => failEmitVal ctx "Op::Reuse unknown sum/ctor layout"
      Just (si, cl) =>
        ifST (ctorIsAtom cl || sumKind si == ZeroWord)
          (do fn <- declFreeRt ctx.mod "idris_rt_free_maybe_token" [lPtr] False
              _ <- emitCall ctx CCC lVoid fn [tok]
              emitAtomConstant ctx.mod sid cid)
          (ifST (hasNodeFlag nd.flags nfReuseKnownNonNull)
             (do recycled <- emitLaunderInvGroup ctx tok
                 unlessST (hasNodeFlag nd.flags nfReuseSameCtor) (storeCtorTag ctx recycled cl)
                 storeCtorFields ctx recycled cl fieldVals mask False
                 pure recycled)
             (do hasTok <- emitICmp ctx "ne" tok nullPtr
                 emitIfElseValue ctx hasTok "reuse"
                   (do recycled <- emitLaunderInvGroup ctx tok
                       unlessST (hasNodeFlag nd.flags nfReuseSameCtor) (storeCtorTag ctx recycled cl)
                       storeCtorFields ctx recycled cl fieldVals mask False
                       pure recycled)
                   (do fresh <- emitAllocCell ctx (ci64 (ctorTotalBytes cl))
                       initCtorHeader ctx fresh cl
                       storeCtorFields ctx fresh cl fieldVals 0 False
                       pure fresh)))
  _ => failEmitVal ctx ("Op::Reuse malformed operands at v" ++ show nd.nodeId)

public export emitHole : FnCtx s -> UOpNode -> List LlvmVal -> ST s LlvmVal
emitHole fc nd srcs = let ctx = fc.emit in case nd.arg of
  ArgHole HoleRoot => do
    let elTy = case nd.ty of THolePtr el => llvmTy ctx.mod.layouts el; _ => lPtr
    slot <- emitEntryAlloca ctx "trmc.root" elTy 0
    storeAt ctx (mkConst elTy "zeroinitializer") slot 0 0
    pure slot
  ArgHole (HoleField fIdx) => case (nd.src, srcs) of
    (sId :: _, s0 :: _) => do
      mSrcNd <- lookupNatMap fc.nodeMap sId
      off <- findHoleOffset ctx.mod mSrcNd fIdx
      gep8 ctx s0 off
    _ => failEmitVal ctx "Op::Hole Field missing cell operand"
  ArgHole HoleFill => case srcs of
    (hp :: val :: _) => do storeAt ctx val hp 0 0; pure unitVal
    _ => failEmitVal ctx "Op::Hole Fill missing operands"
  ArgHole HoleTake => case srcs of
    (hp :: _) => loadAt ctx (llvmTy ctx.mod.layouts nd.ty) hp 0 0
    _ => failEmitVal ctx "Op::Hole Take missing operand"
  _ => failEmitVal ctx ("Op::Hole missing ArgHole at v" ++ show nd.nodeId)
  where
    findFirstField : List CtorLayout -> Nat -> Maybe FieldSlot
    findFirstField [] _ = Nothing
    findFirstField (c :: cs) fi =
      if ctorIsAtom c then findFirstField cs fi
      else case findLogicalField fi c of Just sl => Just sl; Nothing => findFirstField cs fi

    findHoleOffset : ModCtx s -> Maybe UOpNode -> Nat -> ST s Nat
    findHoleOffset mod (Just srcNd) fi = case srcNd.ty of
      TSum sid => do
        msi <- lookupSum mod sid
        pure $ case msi of
          Nothing => 8 + fi * 8
          Just si =>
            let specific = case (srcNd.op, srcNd.arg) of
                  (OpCon, ArgCon _ cid _)     => findCtor cid si >>= (\c => if ctorIsAtom c then Nothing else findLogicalField fi c)
                  (OpReuse, ArgReuse _ cid _) => findCtor cid si >>= (\c => if ctorIsAtom c then Nothing else findLogicalField fi c)
                  _ => Nothing
            in case specific of
              Just sl => sl.byteOffset
              Nothing => maybe (8 + fi * 8) (.byteOffset) (findFirstField si.ctors fi)
      _ => pure (8 + fi * 8)
    findHoleOffset _ Nothing fi = pure (8 + fi * 8)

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
emitFrameOp ctx nd srcs =
  let asPtr : LlvmVal -> ST s LlvmVal
      asPtr v = if v.ty == lPtr then pure v else emitCastInst ctx "inttoptr" v lPtr
      maybeInt : LlvmVal -> ST s LlvmVal
      maybeInt p = case nd.ty of
        THandle  => emitCastInst ctx "ptrtoint" p lI64
        TInt _ _ => emitCastInst ctx "ptrtoint" p lI64
        _        => pure p
  in case nd.arg of
    ArgFrame FramePush off => do fn <- declRt ctx.mod "idris_rt_frame_push" lPtr [lI64] EffDefault False False False; p <- emitCall ctx CCC lPtr fn [ci64 off]; maybeInt p
    ArgFrame FrameTop _    => do fn <- declRt ctx.mod "idris_rt_frame_top" lPtr [] EffDefault False False False; p <- emitCall ctx CCC lPtr fn []; maybeInt p
    ArgFrame FramePop off  => do fn <- declRt ctx.mod "idris_rt_frame_pop" lVoid [lI64] EffDefault False False False; _ <- emitCall ctx CCC lVoid fn [ci64 off]; pure unitVal
    ArgFrame FrameFieldLoad off => case srcs of
      (s0 :: _) => do p <- asPtr s0; loadAt ctx (llvmTy ctx.mod.layouts nd.ty) p off (frameAlignment off)
      _ => failEmitVal ctx "FrameFieldLoad missing frame ptr"
    ArgFrame FrameFieldStore off => case srcs of
      (s0 :: s1 :: _) => do p <- asPtr s0; storeAt ctx s1 p off (frameAlignment off); pure unitVal
      _ => failEmitVal ctx "FrameFieldStore missing operands"
    _ => pure unitVal

elemBytesForAlloc : LayoutTable -> Ty -> Nat
elemBytesForAlloc _    TBuffer        = 1
elemBytesForAlloc lays (TArray _ el)  = max (tyLayoutSize lays el) 1
elemBytesForAlloc lays (TLArray _ el) = max (tyLayoutSize lays el) 1
elemBytesForAlloc lays (TIORef el)    = max (tyLayoutSize lays el) 1
elemBytesForAlloc lays (TIOArray el)  = max (tyLayoutSize lays el) 1
elemBytesForAlloc _    _              = 1

needsZeroInit : Ty -> Bool
needsZeroInit TBuffer      = True
needsZeroInit (TIORef _)   = True
needsZeroInit (TIOArray _) = True
needsZeroInit t            = isObjectArrayTy t

public export emitAlloc : EmitCtx s -> UOpNode -> LlvmVal -> ST s LlvmVal
emitAlloc ctx nd countVal = do
  let ak = case nd.arg of ArgAlloc k => k; _ => AllocHeapObject
      hdrBytes = arrayHeaderBytes nd.ty
      storesLen = hdrBytes == 16
      eb = elemBytesForAlloc ctx.mod.layouts nd.ty
  safeCount <- case nd.ty of
    TIOArray _ => clampNonNeg countVal
    TBuffer    => clampNonNeg countVal
    _          => pure countVal
  case (ak == AllocLocal && not storesLen, asConstInt safeCount) of
    (True, Just n) =>
      ifST (n >= 0)
        (do let paySz = the Nat (cast n) * eb
            localBuf <- emitEntryAlloca ctx "local.buf" (LArray (8 + paySz) lI8) 8
            whenST (nd.ty == TBuffer) (do p8 <- gep8 ctx localBuf 8; emitMemSetZero ctx p8 (ci64 paySz) 8)
            pure localBuf)
        (emitHeapAlloc ak hdrBytes storesLen eb safeCount)
    _ => emitHeapAlloc ak hdrBytes storesLen eb safeCount
  where
    clampNonNeg : LlvmVal -> ST s LlvmVal
    clampNonNeg v = case asConstInt v of
      Just n  => pure (ci64Signed (if n < 0 then 0 else n))
      Nothing => do neg <- emitICmp ctx "slt" v (ci64 0); emitSelect ctx neg (ci64 0) v
    emitHeapAlloc : AllocKind -> Nat -> Bool -> Nat -> LlvmVal -> ST s LlvmVal
    emitHeapAlloc ak hdrBytes storesLen eb safeCount = do
      payload <- case nd.ty of TIORef _ => pure (ci64 eb); _ => emitBinOp ctx "mul" safeCount (ci64 eb)
      totBytes <- emitBinOp ctx "add" (ci64 hdrBytes) payload
      cell <- emitAllocCell ctx totBytes
      let rc = the Nat (if ak == AllocHeapUncounted || ak == AllocArena then 0 else 1)
      storeBufferHeader ctx cell rc
      whenST storesLen (storeInv ctx safeCount cell 8 8)
      whenST (needsZeroInit nd.ty) (do p <- gep8 ctx cell hdrBytes; emitMemSetZero ctx p payload 8)
      pure cell

-- Keep the typed operand and LLVM value paired until the access has
-- determined which one is the address, index and replacement value.
bufferOperands : FnCtx s -> List UOpId -> List LlvmVal -> ST s (Maybe (List (Ty, LlvmVal)))
bufferOperands _ [] [] = pure (Just [])
bufferOperands fc (u :: us) (v :: vs) = do
  Just n <- lookupNatMap fc.nodeMap u | Nothing => pure Nothing
  rest <- bufferOperands fc us vs
  pure (map ((n.ty, v) ::) rest)
bufferOperands _ _ _ = pure Nothing

slotAddress : EmitCtx s -> BufferAccess LlvmVal -> ST s (LlvmVal, Nat)
slotAddress ctx access = do
  let t = access.elementTy
      lays = ctx.mod.layouts
      stride = max (tyLayoutSize lays t) 1
      align = case access.action of
                ReadCell LoadUnalignedBytes => 1
                WriteCell StoreUnalignedBytes _ => 1
                _ => alignBytes (tyLayoutAlign lays t)
  case access.address of
    RefCell ref => do p <- gep8 ctx ref 8; pure (p, align)
    LinearSlot buf i => do p <- emitElemPtr ctx buf i stride (arrayHeaderBytes (TLArray 1 t)); pure (p, align)
    IOSlot buf i => do p <- emitElemPtr ctx buf i stride (arrayHeaderBytes (TIOArray t)); pure (p, align)
    ByteOffset buf i => do p <- emitElemPtr ctx buf i 1 (arrayHeaderBytes TBuffer); pure (p, 1)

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
    ReadCell _ => loadDecorated ctx lt t ptr 0 al False False
    WriteCell _ val => do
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
