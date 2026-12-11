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

emitBufSlotPtr : EmitCtx s -> Ty -> LlvmVal -> Maybe LlvmVal -> Ty -> ST s LlvmVal
emitBufSlotPtr ctx _     buf Nothing    _    = gep8 ctx buf 8
emitBufSlotPtr ctx bufTy buf (Just idx) elTy =
  let eb = case bufTy of TBuffer => 1; _ => tyLayoutSize ctx.mod.layouts elTy
  in emitElemPtr ctx buf idx eb (arrayHeaderBytes bufTy)

lookupNodeTy : FnCtx s -> List UOpId -> ST s Ty
lookupNodeTy fc (u :: _) = do mn <- lookupNatMap fc.nodeMap u; pure (maybe TUnit (.ty) mn)
lookupNodeTy _  []       = pure TUnit

lastVal : List a -> Maybe a
lastVal []        = Nothing
lastVal [x]       = Just x
lastVal (_ :: xs) = lastVal xs

public export storeHeader : EmitCtx s -> LlvmVal -> Nat -> Nat -> Bool -> ST s ()
storeHeader ctx cell count info invInfo = do
  storeAt ctx (ci32 count) cell 0 4
  ifST invInfo (storeInv ctx (ci32 info) cell 4 4) (storeAt ctx (ci32 info) cell 4 4)

public export emitCon : EmitCtx s -> UOpNode -> List LlvmVal -> ST s LlvmVal
emitCon ctx nd srcs = case nd.arg of
  ArgCon sid cid hmask => do
    msi <- lookupSum ctx.mod sid
    case msi >>= (\si => map (\cl => (si, cl)) (findCtor cid si)) of
      Nothing => failEmitVal ctx "Op::Con unknown sum/ctor layout"
      Just (si, cl) =>
        ifST (ctorIsAtom cl || sumKind si == ZeroWord)
          (emitAtomConstant ctx.mod sid cid)
          (ifST (hasNodeFlag nd.flags nfStaticCell && hmask == 0 && length srcs == length (ctorFields cl) && all isConstVal srcs)
             (emitStaticCellConstant ctx.mod cl srcs)
             (do cell <- emitAllocCell ctx (ci64 (ctorTotalBytes cl))
                 storeHeader ctx cell 1 cid True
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
                 unlessST (hasNodeFlag nd.flags nfReuseSameCtor) (storeInv ctx (ci32 cid) recycled 4 4)
                 storeCtorFields ctx recycled cl fieldVals mask False
                 pure recycled)
             (do hasTok <- emitICmp ctx "ne" tok nullPtr
                 emitIfElseValue ctx hasTok "reuse"
                   (do recycled <- emitLaunderInvGroup ctx tok
                       unlessST (hasNodeFlag nd.flags nfReuseSameCtor) (storeInv ctx (ci32 cid) recycled 4 4)
                       storeCtorFields ctx recycled cl fieldVals mask False
                       pure recycled)
                   (do fresh <- emitAllocCell ctx (ci64 (ctorTotalBytes cl))
                       storeHeader ctx fresh 1 cid True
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
      (s0 :: _) => do p <- asPtr s0; loadAt ctx (llvmTy ctx.mod.layouts nd.ty) p off 0
      _ => failEmitVal ctx "FrameFieldLoad missing frame ptr"
    ArgFrame FrameFieldStore off => case srcs of
      (s0 :: s1 :: _) => do p <- asPtr s0; storeAt ctx s1 p off 0; pure unitVal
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
      storeHeader ctx cell rc 0 False
      whenST storesLen (storeInv ctx safeCount cell 8 8)
      whenST (needsZeroInit nd.ty) (do p <- gep8 ctx cell hdrBytes; emitMemSetZero ctx p payload 8)
      pure cell

public export emitLoad : FnCtx s -> UOpNode -> List LlvmVal -> ST s LlvmVal
emitLoad fc nd srcs = let ctx = fc.emit in case srcs of
  (s0 :: rest) => do
    bufTy <- lookupNodeTy fc nd.src
    let lays = ctx.mod.layouts
        mIdx = case rest of (i :: _) => Just i; [] => Nothing
        al   = case nd.arg of ArgLoad LoadUnalignedBytes => 1; _ => max (alignBytes (tyLayoutAlign lays nd.ty)) 1
    ptr <- emitBufSlotPtr ctx bufTy s0 mIdx nd.ty
    loadDecorated ctx (llvmTy lays nd.ty) nd.ty ptr 0 al False False
  [] => failEmitVal ctx "Op::Load missing buffer operand"

isManagedSlotBuf : Ty -> Bool
isManagedSlotBuf (TIORef _)    = True
isManagedSlotBuf (TIOArray _)  = True
isManagedSlotBuf (TArray _ _)  = True
isManagedSlotBuf (TLArray _ _) = True
isManagedSlotBuf _             = False

public export emitStore : FnCtx s -> UOpNode -> List LlvmVal -> ST s ()
emitStore fc nd srcs = do
  let ctx = fc.emit
      lays = ctx.mod.layouts
  bufTy <- lookupNodeTy fc nd.src
  valTy <- case lastVal nd.src of
             Just u  => do mn <- lookupNatMap fc.nodeMap u; pure (maybe TUnit (.ty) mn)
             Nothing => pure TUnit
  case (srcs, lastVal srcs) of
    (s0 :: rest, Just val) => do
      let mIdx = case rest of (_ :: _ :: _) => head' rest; _ => Nothing
          al   = case nd.arg of ArgStore StoreUnalignedBytes => 1; _ => max (alignBytes (tyLayoutAlign lays valTy)) 1
      ptr <- emitBufSlotPtr ctx bufTy s0 mIdx valTy
      ifST (isManagedTy valTy && isManagedSlotBuf bufTy)
        (do emitDup ctx val valTy
            old <- loadAt ctx (llvmTy lays valTy) ptr 0 al
            storeAt ctx val ptr 0 al
            emitDropIfNonNull ctx old valTy)
        (storeAt ctx val ptr 0 al)
    _ => recordError ctx.mod "Op::Store missing operands"

public export emitExchange : FnCtx s -> UOpNode -> List LlvmVal -> ST s LlvmVal
emitExchange fc nd srcs = do
  let ctx = fc.emit
      lays = ctx.mod.layouts
  bufTy <- lookupNodeTy fc nd.src
  case (srcs, lastVal srcs) of
    (s0 :: rest, Just val) => do
      let mIdx = case rest of (_ :: _ :: _) => head' rest; _ => Nothing
          al   = max (alignBytes (tyLayoutAlign lays nd.ty)) 1
      ptr <- emitBufSlotPtr ctx bufTy s0 mIdx nd.ty
      old <- loadDecorated ctx (llvmTy lays nd.ty) nd.ty ptr 0 al False False
      storeAt ctx val ptr 0 al
      pure old
    _ => failEmitVal ctx "Op::Exchange missing operands"

public export emitSwap : FnCtx s -> UOpNode -> List LlvmVal -> ST s ()
emitSwap fc nd srcs = do
  let ctx = fc.emit
      lays = ctx.mod.layouts
  bufTy <- lookupNodeTy fc nd.src
  let elTy = case bufTy of TArray _ e => e; TLArray _ e => e; TIOArray e => e; TIORef e => e; _ => TInt W64 Signed
      eb   = tyLayoutSize lays elTy
      al   = max (alignBytes (tyLayoutAlign lays elTy)) 1
      hdr  = arrayHeaderBytes bufTy
  case srcs of
    (s0 :: s1 :: s2 :: _) => do
      pi <- emitElemPtr ctx s0 s1 eb hdr; pj <- emitElemPtr ctx s0 s2 eb hdr
      vi <- loadAt ctx (llvmTy lays elTy) pi 0 al; vj <- loadAt ctx (llvmTy lays elTy) pj 0 al
      storeAt ctx vj pi 0 al; storeAt ctx vi pj 0 al
    _ => recordError ctx.mod "Op::Swap missing operands"
