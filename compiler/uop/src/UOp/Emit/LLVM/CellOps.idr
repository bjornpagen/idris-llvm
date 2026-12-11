-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Heap cell, constructor, FBIP reuse, TRMC hole, LIFO frame, and buffer/array
||| memory op lowering (Con, Reuse, Hole, FrameOp, Alloc, Load, Store, Exchange, Swap).
module UOp.Emit.LLVM.CellOps

import Data.Bits
import Data.List
import Data.Maybe
import UOp.Arena
import UOp.Bits
import UOp.Op
import UOp.Types
import UOp.Pass.Layout
import UOp.Pass.DropSpec
import UOp.Emit.LLVM.Types
import UOp.Emit.LLVM.Constants
import UOp.Emit.LLVM.RcFast
import UOp.Emit.LLVM.Drop

%default total

storeCtorFields : LlvmVal -> CtorLayout -> List LlvmVal -> Bits64 -> Bool -> EmitM ()
storeCtorFields cell cl vals skipMask compact = go 0 (length (ctorFields cl)) 0
  where
    go : Nat -> Nat -> Nat -> EmitM ()
    go _ Z _ = pure ()
    go i (S rem) srcPos =
      let skipped = i < 64 && prim__and_Bits64 (prim__shr_Bits64 skipMask (cast i)) 1 /= 0
      in if skipped then go (S i) rem srcPos
         else let idx = if compact then srcPos else i
                  nextPos = if compact then S srcPos else srcPos
              in case (findLogicalField i cl, listNth idx vals) of
                (Just slot, Just fv) => do
                  if slot.byteSize /= 0 then storeInv fv cell slot.byteOffset (max (alignBytes slot.align) 1) else pure ()
                  go (S i) rem nextPos
                _ => failEmit "constructor field slot/operand mismatch"

emitBufSlotPtr : Ty -> LlvmVal -> Maybe LlvmVal -> Ty -> EmitM LlvmVal
emitBufSlotPtr bufTy buf Nothing _ = gep8 buf 8
emitBufSlotPtr bufTy buf (Just idx) elTy = do
  st <- getState
  let eb = case bufTy of TBuffer => 1; _ => tyLayoutSize st.layouts elTy
  emitElemPtr buf idx eb (arrayHeaderBytes bufTy)

lookupNodeTy : FnState -> List UOpId -> Ty
lookupNodeTy fs (u :: _) = maybe TUnit (.ty) (nmLookup u fs.nodeMap)
lookupNodeTy _  []       = TUnit

lastVal : List a -> Maybe a
lastVal []        = Nothing
lastVal [x]       = Just x
lastVal (_ :: xs) = lastVal xs

public export storeHeader : LlvmVal -> Nat -> Nat -> Bool -> EmitM ()
storeHeader cell count info invInfo = do
  storeAt (ci32 count) cell 0 4
  if invInfo then storeInv (ci32 info) cell 4 4 else storeAt (ci32 info) cell 4 4

public export emitCon : UOpNode -> List LlvmVal -> EmitM LlvmVal
emitCon nd srcs = do
  st <- getState
  case nd.arg of
    ArgCon sid cid hmask => case findSum sid st.layouts >>= (\si => map (\cl => (si, cl)) (findCtor cid si)) of
      Nothing => failEmit "Op::Con unknown sum/ctor layout"
      Just (si, cl) =>
        if ctorIsAtom cl || sumKind si == ZeroWord then emitAtomConstant sid cid
        else if hasNodeFlag nd.flags nfStaticCell && hmask == 0 && length srcs == length (ctorFields cl) && all isConstVal srcs
          then emitStaticCellConstant cl srcs
          else do
            cell <- emitAllocCell (ci64 (ctorTotalBytes cl))
            storeHeader cell 1 cid True
            storeCtorFields cell cl srcs hmask True
            pure cell
    _ => failEmit ("Op::Con missing ArgCon at v" ++ show nd.nodeId)

public export emitReuse : UOpNode -> List LlvmVal -> EmitM LlvmVal
emitReuse nd srcs = do
  st <- getState
  case (nd.arg, srcs) of
    (ArgReuse sid cid mask, tok :: fieldVals) =>
      case findSum sid st.layouts >>= (\si => map (\cl => (si, cl)) (findCtor cid si)) of
        Nothing => failEmit "Op::Reuse unknown sum/ctor layout"
        Just (si, cl) =>
          if ctorIsAtom cl || sumKind si == ZeroWord then do
            fn <- declFreeRt "idris_rt_free_maybe_token" [lPtr] False
            _ <- emitCall CCC lVoid fn [tok]
            emitAtomConstant sid cid
          else if hasNodeFlag nd.flags nfReuseKnownNonNull then do
            recycled <- emitLaunderInvGroup tok
            if not (hasNodeFlag nd.flags nfReuseSameCtor)
              then storeInv (ci32 cid) recycled 4 4
              else pure ()
            storeCtorFields recycled cl fieldVals mask False
            pure recycled
          else do
            hasTok <- emitICmp "ne" tok nullPtr
            emitIfElseValue hasTok "reuse"
              (do recycled <- emitLaunderInvGroup tok
                  if not (hasNodeFlag nd.flags nfReuseSameCtor)
                    then storeInv (ci32 cid) recycled 4 4
                    else pure ()
                  storeCtorFields recycled cl fieldVals mask False
                  pure recycled)
              (do fresh <- emitAllocCell (ci64 (ctorTotalBytes cl))
                  storeHeader fresh 1 cid True
                  storeCtorFields fresh cl fieldVals 0 False
                  pure fresh)
    _ => failEmit ("Op::Reuse malformed operands at v" ++ show nd.nodeId)

public export emitHole : FnState -> UOpNode -> List LlvmVal -> EmitM LlvmVal
emitHole fs nd srcs = do
  st <- getState
  case nd.arg of
    ArgHole HoleRoot => do
      let elTy = case nd.ty of THolePtr el => llvmTy st.layouts el; _ => lPtr
      slot <- emitEntryAlloca "trmc.root" elTy 0
      storeAt (mkConst elTy "zeroinitializer") slot 0 0
      pure slot
    ArgHole (HoleField fIdx) => case (nd.src, srcs) of
      (sId :: _, s0 :: _) =>
        let off = findHoleOffset st.layouts (nmLookup sId fs.nodeMap) fIdx
        in gep8 s0 off
      _ => failEmit "Op::Hole Field missing cell operand"
    ArgHole HoleFill => case srcs of
      (hp :: val :: _) => do storeAt val hp 0 0; pure unitVal
      _ => failEmit "Op::Hole Fill missing operands"
    ArgHole HoleTake => case srcs of
      (hp :: _) => loadAt (llvmTy st.layouts nd.ty) hp 0 0
      _ => failEmit "Op::Hole Take missing operand"
    _ => failEmit ("Op::Hole missing ArgHole at v" ++ show nd.nodeId)
  where
    findFirstField : List CtorLayout -> Nat -> Maybe FieldSlot
    findFirstField [] _ = Nothing
    findFirstField (c :: cs) fi =
      if ctorIsAtom c then findFirstField cs fi
      else case findLogicalField fi c of Just sl => Just sl; Nothing => findFirstField cs fi
    findHoleOffset : LayoutTable -> Maybe UOpNode -> Nat -> Nat
    findHoleOffset lays (Just srcNd) fi = case srcNd.ty of
      TSum sid => case findSum sid lays of
        Nothing => 8 + fi * 8
        Just si =>
          let specific = case (srcNd.op, srcNd.arg) of
                (OpCon, ArgCon _ cid _)     => findCtor cid si >>= (\c => if ctorIsAtom c then Nothing else findLogicalField fi c)
                (OpReuse, ArgReuse _ cid _) => findCtor cid si >>= (\c => if ctorIsAtom c then Nothing else findLogicalField fi c)
                _ => Nothing
          in case specific of
            Just sl => sl.byteOffset
            Nothing => maybe (8 + fi * 8) (.byteOffset) (findFirstField si.ctors fi)
      _ => 8 + fi * 8
    findHoleOffset _ Nothing fi = 8 + fi * 8

public export emitFrameOp : UOpNode -> List LlvmVal -> EmitM LlvmVal
emitFrameOp nd srcs = do
  st <- getState
  let asPtr : LlvmVal -> EmitM LlvmVal
      asPtr v = if v.ty == lPtr then pure v else emitCastInst "inttoptr" v lPtr
      maybeInt : LlvmVal -> EmitM LlvmVal
      maybeInt p = case nd.ty of
        THandle  => emitCastInst "ptrtoint" p lI64
        TInt _ _ => emitCastInst "ptrtoint" p lI64
        _        => pure p
  case nd.arg of
    ArgFrame FramePush off => do fn <- declRt "idris_rt_frame_push" lPtr [lI64] EffDefault False False False; p <- emitCall CCC lPtr fn [ci64 off]; maybeInt p
    ArgFrame FrameTop _    => do fn <- declRt "idris_rt_frame_top" lPtr [] EffDefault False False False; p <- emitCall CCC lPtr fn []; maybeInt p
    ArgFrame FramePop off  => do fn <- declRt "idris_rt_frame_pop" lVoid [lI64] EffDefault False False False; _ <- emitCall CCC lVoid fn [ci64 off]; pure unitVal
    ArgFrame FrameFieldLoad off => case srcs of
      (s0 :: _) => do p <- asPtr s0; loadAt (llvmTy st.layouts nd.ty) p off 0
      _ => failEmit "FrameFieldLoad missing frame ptr"
    ArgFrame FrameFieldStore off => case srcs of
      (s0 :: s1 :: _) => do p <- asPtr s0; storeAt s1 p off 0; pure unitVal
      _ => failEmit "FrameFieldStore missing operands"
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

public export emitAlloc : UOpNode -> LlvmVal -> EmitM LlvmVal
emitAlloc nd countVal = do
  st <- getState
  let ak = case nd.arg of ArgAlloc k => k; _ => AllocHeapObject
      hdrBytes = arrayHeaderBytes nd.ty
      storesLen = hdrBytes == 16
      eb = elemBytesForAlloc st.layouts nd.ty
  safeCount <- case nd.ty of
    TIOArray _ => clampNonNeg countVal
    TBuffer    => clampNonNeg countVal
    _          => pure countVal
  case (ak == AllocLocal && not storesLen, asConstInt safeCount) of
    (True, Just n) =>
      if n >= 0
        then do
          let paySz = the Nat (cast n) * eb
          localBuf <- emitEntryAlloca "local.buf" (LArray (8 + paySz) lI8) 8
          if nd.ty == TBuffer then do p8 <- gep8 localBuf 8; emitMemSetZero p8 (ci64 paySz) 8 else pure ()
          pure localBuf
        else emitHeapAlloc ak hdrBytes storesLen eb safeCount
    _ => emitHeapAlloc ak hdrBytes storesLen eb safeCount
  where
    clampNonNeg : LlvmVal -> EmitM LlvmVal
    clampNonNeg v = case asConstInt v of
      Just n  => pure (ci64Signed (if n < 0 then 0 else n))
      Nothing => do neg <- emitICmp "slt" v (ci64 0); emitSelect neg (ci64 0) v
    emitHeapAlloc : AllocKind -> Nat -> Bool -> Nat -> LlvmVal -> EmitM LlvmVal
    emitHeapAlloc ak hdrBytes storesLen eb safeCount = do
      payload <- case nd.ty of TIORef _ => pure (ci64 eb); _ => emitBinOp "mul" safeCount (ci64 eb)
      totBytes <- emitBinOp "add" (ci64 hdrBytes) payload
      cell <- emitAllocCell totBytes
      let rc = the Nat (if ak == AllocHeapUncounted || ak == AllocArena then 0 else 1)
      storeHeader cell rc 0 False
      if storesLen then storeInv safeCount cell 8 8 else pure ()
      if needsZeroInit nd.ty then do p <- gep8 cell hdrBytes; emitMemSetZero p payload 8 else pure ()
      pure cell

public export emitLoad : FnState -> UOpNode -> List LlvmVal -> EmitM LlvmVal
emitLoad fs nd srcs = do
  st <- getState
  case srcs of
    (s0 :: rest) => do
      let bufTy = lookupNodeTy fs nd.src
          mIdx  = case rest of (i :: _) => Just i; [] => Nothing
          al    = case nd.arg of ArgLoad LoadUnalignedBytes => 1; _ => max (alignBytes (tyLayoutAlign st.layouts nd.ty)) 1
      ptr <- emitBufSlotPtr bufTy s0 mIdx nd.ty
      loadDecorated (llvmTy st.layouts nd.ty) nd.ty ptr 0 al False False
    [] => failEmit "Op::Load missing buffer operand"

isManagedSlotBuf : Ty -> Bool
isManagedSlotBuf (TIORef _)    = True
isManagedSlotBuf (TIOArray _)  = True
isManagedSlotBuf (TArray _ _)  = True
isManagedSlotBuf (TLArray _ _) = True
isManagedSlotBuf _             = False

public export emitStore : FnState -> UOpNode -> List LlvmVal -> EmitM ()
emitStore fs nd srcs = do
  st <- getState
  let bufTy = lookupNodeTy fs nd.src
      valTy = maybe TUnit (.ty) (lastVal nd.src >>= (\u => nmLookup u fs.nodeMap))
  case (srcs, lastVal srcs) of
    (s0 :: rest, Just val) => do
      let mIdx = case rest of (_ :: _ :: _) => head' rest; _ => Nothing
          al   = case nd.arg of ArgStore StoreUnalignedBytes => 1; _ => max (alignBytes (tyLayoutAlign st.layouts valTy)) 1
      ptr <- emitBufSlotPtr bufTy s0 mIdx valTy
      if isManagedTy valTy && isManagedSlotBuf bufTy
        then do
          emitDup val valTy
          old <- loadAt (llvmTy st.layouts valTy) ptr 0 al
          storeAt val ptr 0 al
          emitDropIfNonNull old valTy
        else storeAt val ptr 0 al
    _ => failEmit "Op::Store missing operands"

public export emitExchange : FnState -> UOpNode -> List LlvmVal -> EmitM LlvmVal
emitExchange fs nd srcs = do
  st <- getState
  let bufTy = lookupNodeTy fs nd.src
  case (srcs, lastVal srcs) of
    (s0 :: rest, Just val) => do
      let mIdx = case rest of (_ :: _ :: _) => head' rest; _ => Nothing
          al   = max (alignBytes (tyLayoutAlign st.layouts nd.ty)) 1
      ptr <- emitBufSlotPtr bufTy s0 mIdx nd.ty
      old <- loadDecorated (llvmTy st.layouts nd.ty) nd.ty ptr 0 al False False
      storeAt val ptr 0 al
      pure old
    _ => failEmit "Op::Exchange missing operands"

public export emitSwap : FnState -> UOpNode -> List LlvmVal -> EmitM ()
emitSwap fs nd srcs = do
  st <- getState
  let bufTy = lookupNodeTy fs nd.src
      elTy  = case bufTy of TArray _ e => e; TLArray _ e => e; TIOArray e => e; TIORef e => e; _ => TInt W64 Signed
      eb    = tyLayoutSize st.layouts elTy
      al    = max (alignBytes (tyLayoutAlign st.layouts elTy)) 1
      hdr   = arrayHeaderBytes bufTy
  case srcs of
    (s0 :: s1 :: s2 :: _) => do
      pi <- emitElemPtr s0 s1 eb hdr; pj <- emitElemPtr s0 s2 eb hdr
      vi <- loadAt (llvmTy st.layouts elTy) pi 0 al; vj <- loadAt (llvmTy st.layouts elTy) pj 0 al
      storeAt vj pi 0 al; storeAt vi pj 0 al
    _ => failEmit "Op::Swap missing operands"
