-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Lazy memo thunks (CAF globals and heap suspensions with blackhole detection
||| and checked-runtime tracking), string concatenation/builders, and runtime
||| `OpExtCall` lowering to canonical LLVM 24 IR.
module UOp.Emit.LLVM.MemoStr

import Data.List
import Data.Maybe
import UOp.Arena
import UOp.Bits
import UOp.Emit.Analysis
import UOp.Emit.LLVM.EmitIR
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Layout
import UOp.Typed
import UOp.Types

%default total

-- 1. Checked-runtime live memo intrusive doubly-linked list helpers

public export
ensureLiveMemoHead : EmitM LlvmVal
ensureLiveMemoHead = do
  st <- getState
  case st.liveMemoHead of
    Just sym => pure (valGlobalPtr sym)
    Nothing  => do
      let sym = "@__idris_live_memos"
      addGlobalDef (sym ++ " = internal global ptr null, align 8")
      modifyState ({ liveMemoHead := Just sym })
      pure (valGlobalPtr sym)

ensureMemoTrackFn : EmitM String
ensureMemoTrackFn = do
  st <- getState
  case st.memoTrackFn of
    Just sym => pure sym
    Nothing  => do
      let fnName = "__idris_memo_track"
      modifyState ({ memoTrackFn := Just (llvmGlobalName fnName) })
      emitHelperFn fnName LLVoid [(LLPtr, [], "%cell")] False False $ do
        let cell = MkLlvmVal LLPtr "%cell"
        headGv  <- ensureLiveMemoHead
        oldHead <- emitLoadAt LLPtr headGv 0 0
        emitStoreAt valNullPtr cell 24 0
        emitStoreAt oldHead cell 32 0
        ne <- emitICmp "ne" oldHead valNullPtr
        emitIfTrue ne "mt" (emitStoreAt cell oldHead 24 0)
        emitStoreAt cell headGv 0 0
        emitRetVoid

public export
ensureMemoUntrackFn : EmitM String
ensureMemoUntrackFn = do
  st <- getState
  case st.memoUntrackFn of
    Just sym => pure sym
    Nothing  => do
      let fnName = "__idris_memo_untrack"
      modifyState ({ memoUntrackFn := Just (llvmGlobalName fnName) })
      emitHelperFn fnName LLVoid [(LLPtr, [], "%cell")] False False $ do
        let cell = MkLlvmVal LLPtr "%cell"
        headGv <- ensureLiveMemoHead
        prev   <- emitLoadAt LLPtr cell 24 0
        next   <- emitLoadAt LLPtr cell 32 0
        hasPrev <- emitICmp "ne" prev valNullPtr
        emitIfElse hasPrev "mu.p"
          (emitStoreAt next prev 32 0)
          (do curH <- emitLoadAt LLPtr headGv 0 0
              isH  <- emitICmp "eq" curH cell
              emitIfTrue isH "mu.h" (emitStoreAt next headGv 0 0))
        hasNext <- emitICmp "ne" next valNullPtr
        emitIfTrue hasNext "mu.n" (emitStoreAt prev next 24 0)
        emitStoreAt valNullPtr cell 24 0
        emitStoreAt valNullPtr cell 32 0
        emitRetVoid

public export
emitClearLiveMemos : EmitM ()
emitClearLiveMemos = do
  st <- getState
  case st.liveMemoHead of
    Nothing  => pure ()
    Just sym => do
      let headGv = valGlobalPtr sym
      scanStart <- freshLabel "memo.scan.start"
      scanLoop  <- freshLabel "memo.scan.loop"
      scanBody  <- freshLabel "memo.scan.body"
      scanClear <- freshLabel "memo.scan.clear"
      scanNext  <- freshLabel "memo.scan.next"
      scanDone  <- freshLabel "memo.scan.done"
      emitBr scanStart
      setCurBlock scanStart
      headVal <- emitLoadAt LLPtr headGv 0 0
      emitBr scanLoop
      setCurBlock scanLoop
      curPhi <- createPhi LLPtr "mcur"
      addPhiIncoming scanLoop curPhi headVal scanStart
      hasCur <- emitICmp "ne" curPhi valNullPtr
      emitCondBr hasCur scanBody scanDone
      setCurBlock scanBody
      stVal <- emitLoadAt llI32 curPhi 4 0
      isCached <- emitICmp "eq" stVal (valI32 2)
      emitCondBr isCached scanClear scanNext
      setCurBlock scanClear
      emitStoreAt (valI32 4) curPhi 4 0
      emitCallMemoDrop curPhi
      emitBr scanStart
      setCurBlock scanNext
      nxt <- emitLoadAt LLPtr curPhi 32 0
      addPhiIncoming scanLoop curPhi nxt scanNext
      emitBr scanLoop
      setCurBlock scanDone

-- 2. OpMemoDelay & OpMemoForce

loadCapturedParams : LayoutTable -> LlvmVal -> Nat -> Nat -> List UOpId ->
                     NatMap UOpNode -> NatMap LlvmVal -> List Ty ->
                     EmitM (NatMap LlvmVal, List Ty)
loadCapturedParams _ _ _ _ [] _ valsAcc tysAcc = pure (valsAcc, reverse tysAcc)
loadCapturedParams tbl th payOff idx (pid :: rest) nodes valsAcc tysAcc =
  case nmLookup pid nodes of
    Nothing => emitFail ("OpMemoDelay missing capture param v" ++ show pid)
    Just nd => do
      let cTy = nd.ty
      v <- emitLoadAt (lowerTy tbl cTy) th (payOff + idx * 8) 0
      loadCapturedParams tbl th payOff (S idx) rest nodes (nmInsert pid v valsAcc) (cTy :: tysAcc)

dropCapturedParams : OpsCallbacks -> LayoutTable -> LlvmVal -> Nat -> Nat -> List Ty -> EmitM ()
dropCapturedParams _ _ _ _ _ [] = pure ()
dropCapturedParams ops tbl th payOff idx (cTy :: rest) = do
  when (isManagedTy cTy) $ do
    v <- emitLoadAt (lowerTy tbl cTy) th (payOff + idx * 8) 0
    ops.emitDropOfTy v cTy DropFull
  dropCapturedParams ops tbl th payOff (S idx) rest

storeCaptures : LlvmVal -> Nat -> Nat -> List LlvmVal -> EmitM ()
storeCaptures _ _ _ [] = pure ()
storeCaptures cell payOff idx (v :: vs) = do
  emitStoreAt v cell (payOff + idx * 8) 0
  storeCaptures cell payOff (S idx) vs

public export
emitMemoDelay : OpsCallbacks -> LowerRegionFn -> FnEmitCtx -> UOpNode -> List LlvmVal -> EmitM LlvmVal
emitMemoDelay ops lowerRgn fs nd caps = do
  let (isCafFlag, memoRgn) = case nd.arg of
        ArgMemoDelay caf r => (caf, r)
        _                  => (False, 0)
  rn <- case nmLookup memoRgn fs.rgnById of
          Just r  => pure r
          Nothing => emitFail "OpMemoDelay missing body region"
  st     <- getState
  payOff <- memoPayloadOffset
  let resTy   = case nd.ty of TMemo r => r; _ => TUnit
      resLlvm = lowerTy st.layouts resTy
      cellPAttrs = ["nonnull", "align 8", "dereferenceable(24)"]
  evalUid <- freshUnique
  let evalName = "__idris_memo_" ++ show evalUid
  -- Extract capture types cleanly before emitting the drop helper.
  capTys <- traverse (\pid => case nmLookup pid fs.nodeById of
                                Just cn => pure cn.ty
                                Nothing => emitFail ("OpMemoDelay missing param node v" ++ show pid))
                     rn.params
  evalSym <- emitHelperFn evalName resLlvm [(LLPtr, cellPAttrs, "%th")] False False $ do
    let th = MkLlvmVal LLPtr "%th"
    (capVals, _) <- loadCapturedParams st.layouts th payOff 0 rn.params fs.nodeById nmEmpty []
    retLbl <- freshLabel "memo.ret"
    setCurBlock retLbl
    retPhi <- createPhi resLlvm "memo.rv"
    emitRet retPhi
    setCurBlock "entry"
    let subFs = { vals := capVals
                , rgnEntryBlk := nmInsert memoRgn "entry" nmEmpty
                , rgnPhis := nmEmpty
                , retLlvmTy := resLlvm
                , usesTailCC := False
                } fs
    ignore (lowerRgn subFs memoRgn RetInline (Just (retLbl, Just retPhi)))
  let isCaf          = isCafFlag && isNil caps
      valBytes       = maxOf (maxOf (layoutTySize st.layouts resTy) 8) (length caps * 8)
      totalMemoBytes = payOff + valBytes
  dropUid <- freshUnique
  let dropName = "__idris_memo_drop_" ++ show dropUid
  dropSym <- emitHelperFn dropName LLVoid [(LLPtr, cellPAttrs, "%th")] True True $ do
    let th = MkLlvmVal LLPtr "%th"
    dUneval <- freshLabel "memo.drop.uneval"
    dCached <- freshLabel "memo.drop.cached"
    dClear  <- freshLabel "memo.drop.clear"
    dFree   <- freshLabel "memo.drop.free"
    stLd <- emitLoadRange llI32 th 4 0 False 32 0 5
    emitSwitch stLd dFree [(valI32 0, dUneval), (valI32 2, dCached), (valI32 4, dClear)]
    setCurBlock dUneval
    dropCapturedParams ops st.layouts th payOff 0 capTys
    emitBr dFree
    let dropCached : EmitM () = do
          emitStoreAt (valI32 3) th 4 0
          when (isManagedTy resTy) $ do
            cv <- emitLoadAt resLlvm th payOff 0
            ops.emitDropOfTy cv resTy DropFull
    setCurBlock dCached
    dropCached
    emitBr dFree
    setCurBlock dClear
    dropCached
    emitRetVoid
    setCurBlock dFree
    when (not isCaf) $ do
      when st.opts.checkedRuntime $ do
        untrSym <- ensureMemoUntrackFn
        ignore (emitCall LLVoid untrSym [th])
      emitFreeSized th totalMemoBytes
    emitRetVoid
  if isCaf
    then do
      cafUid <- freshUnique
      let cafSym = "@__idris_caf_" ++ show cafUid
          padLen = minus payOff 24 + valBytes
          padTy  = "[" ++ show padLen ++ " x i8]"
          def    = cafSym ++ " = private global { { i32, i32 }, ptr, ptr, " ++ padTy
                   ++ " } { { i32, i32 } zeroinitializer, ptr " ++ evalSym ++ ", ptr " ++ dropSym
                   ++ ", " ++ padTy ++ " zeroinitializer }, align 8"
      addGlobalDef def
      modifyState (\s => { cafGlobals := (cafSym, dropSym) :: s.cafGlobals } s)
      pure (valGlobalPtr cafSym)
    else do
      cell <- emitAllocCell (valI64 totalMemoBytes)
      emitStoreHeader cell 1 0 False
      emitStoreAt (valGlobalPtr evalSym) cell 8 0
      emitStoreAt (valGlobalPtr dropSym) cell 16 0
      when st.opts.checkedRuntime $ do
        trSym <- ensureMemoTrackFn
        ignore (emitCall LLVoid trSym [cell])
      storeCaptures cell payOff 0 caps
      pure cell

public export
emitMemoForce : OpsCallbacks -> EmitCrashFn -> FnEmitCtx -> UOpNode -> LlvmVal -> EmitM LlvmVal
emitMemoForce ops emitCrash fs nd thunk = do
  let (mode, loc) = case nd.arg of
        ArgMemoForce m l => (m, l)
        _                => (MemoShared, MkLoc "" 0 0)
  st     <- getState
  payOff <- memoPayloadOffset
  let resLlvm = lowerTy st.layouts nd.ty
  cachedLbl <- freshLabel "memo.cached"
  evalLbl   <- freshLabel "memo.eval"
  bhLbl     <- freshLabel "memo.bh"
  doneLbl   <- freshLabel "memo.done"
  stLd <- emitLoadRange llI32 thunk 4 0 False 32 0 5
  emitSwitch stLd cachedLbl [(valI32 0, evalLbl), (valI32 1, bhLbl)]
  setCurBlock bhLbl
  emitCrash fs CrashSuspensionForcedItself loc []
  emitUnreachable
  setCurBlock evalLbl
  emitStoreAt (valI32 1) thunk 4 0
  fnPtr    <- emitLoadAt LLPtr thunk 8 0
  computed <- emitCall resLlvm fnPtr.ref [thunk]
  case mode of
    MemoConsume => emitStoreAt (valI32 3) thunk 4 0
    MemoShared  => do
      emitStoreAt computed thunk payOff 0
      emitStoreAt (valI32 2) thunk 4 0
      ops.emitDup computed nd.ty
  evalEnd <- getCurBlock
  emitBr doneLbl
  setCurBlock cachedLbl
  cached <- emitLoadAt resLlvm thunk payOff 0
  ops.emitDup cached nd.ty
  cachedEnd <- getCurBlock
  emitBr doneLbl
  setCurBlock doneLbl
  phi <- createPhi resLlvm "memo.v"
  addPhiIncoming doneLbl phi computed evalEnd
  addPhiIncoming doneLbl phi cached cachedEnd
  pure phi

-- 3. String Concatenation & Mutable Builder Writes

public export
emitStrConcat : List LlvmVal -> EmitM LlvmVal
emitStrConcat [] = internStrConstant ""
emitStrConcat parts = do
  lenBytesSym  <- declStrLenRt "idris_rt_str_bytes_length"
  lenScalarSym <- declStrLenRt "idris_rt_str_length"
  (totB, totS) <- sumParts lenBytesSym lenScalarSym (valI64 0) (valI64 0) parts
  allocSym     <- declRtSimple "idris_rt_str_alloc" LLPtr [llI64, llI64] Nothing False False True
  out          <- emitCall LLPtr allocSym [totB, totS]
  putSym       <- declRtSimple "idris_rt_str_put_str" llI64 [LLPtr, llI64, LLPtr] Nothing False False False
  ignore (copyParts putSym out (valI64 0) parts)
  pure out
  where
    sumParts : String -> String -> LlvmVal -> LlvmVal -> List LlvmVal -> EmitM (LlvmVal, LlvmVal)
    sumParts _ _ b s [] = pure (b, s)
    sumParts lb ls b s (p :: ps) = do
      pb <- emitCall llI64 lb [p]
      ps' <- emitCall llI64 ls [p]
      b1 <- emitBinOp "add" llI64 b pb
      s1 <- emitBinOp "add" llI64 s ps'
      sumParts lb ls b1 s1 ps

    copyParts : String -> LlvmVal -> LlvmVal -> List LlvmVal -> EmitM LlvmVal
    copyParts _ _ off [] = pure off
    copyParts putSym out off (p :: ps) = do
      off1 <- emitCall llI64 putSym [out, off, p]
      copyParts putSym out off1 ps

appendBuilderPart : LlvmVal -> LlvmVal -> LlvmVal -> LlvmVal -> Ty -> LlvmVal ->
                    EmitM (LlvmVal, LlvmVal, LlvmVal, LlvmVal)
appendBuilderPart cell bytes scalars room pTy rawArg = do
  mPrepared <- preparePart pTy rawArg
  case mPrepared of
    Nothing => pure (cell, bytes, scalars, room)
    Just (addB, addS, putName, putArg) => do
      need    <- emitBinOp "add" llI64 bytes addB
      preLbl  <- getCurBlock
      growLbl <- freshLabel "strb.grow"
      putLbl  <- freshLabel "strb.put"
      tooBig  <- emitICmp "sgt" need room
      emitCondBr tooBig growLbl putLbl
      setCurBlock growLbl
      growSym <- declRtSimple "idris_rt_str_grow" LLPtr [LLPtr, llI64] Nothing False True False
      newCell <- emitCall LLPtr growSym [cell, need]
      newRoom <- emitLoadAt llI64 newCell 8 0
      growEnd <- getCurBlock
      emitBr putLbl
      setCurBlock putLbl
      cPhi <- createPhi LLPtr "strb.c"
      rPhi <- createPhi llI64 "strb.r"
      addPhiIncoming putLbl cPhi cell preLbl
      addPhiIncoming putLbl cPhi newCell growEnd
      addPhiIncoming putLbl rPhi room preLbl
      addPhiIncoming putLbl rPhi newRoom growEnd
      putSym   <- declRtSimple putName llI64 [LLPtr, llI64, putArg.ty] Nothing False False False
      bytes'   <- emitCall llI64 putSym [cPhi, bytes, putArg]
      scalars' <- emitBinOp "add" llI64 scalars addS
      pure (cPhi, bytes', scalars', rPhi)
  where
    preparePart : Ty -> LlvmVal -> EmitM (Maybe (LlvmVal, LlvmVal, String, LlvmVal))
    preparePart TStr arg = do
      lb <- declStrLenRt "idris_rt_str_bytes_length"
      ls <- declStrLenRt "idris_rt_str_length"
      ab <- emitCall llI64 lb [arg]
      as <- emitCall llI64 ls [arg]
      pure (Just (ab, as, "idris_rt_str_put_str", arg))
    preparePart TChar arg = do
      sb <- declRtSimple "idris_rt_str_scalar_bytes" llI64 [llI32] (Just MemNone) False False False
      ab <- emitCall llI64 sb [arg]
      pure (Just (ab, valI64 1, "idris_rt_str_put_char", arg))
    preparePart (TInt _ sign) arg = do
      let isSigned = sign == Signed
      wide <- if arg.ty == llI64 then pure arg
              else emitCast (if isSigned then "sext" else "zext") arg llI64
      let bFn = if isSigned then "idris_rt_text_bytes_s" else "idris_rt_text_bytes_u"
          pFn = if isSigned then "idris_rt_str_put_s" else "idris_rt_str_put_u"
      bs <- declRtSimple bFn llI64 [llI64] (Just MemNone) False False False
      ab <- emitCall llI64 bs [wide]
      pure (Just (ab, ab, pFn, wide))
    preparePart TF64 arg = do
      bs <- declRtSimple "idris_rt_text_bytes_f64" llI64 [LLDouble] (Just MemNone) False False False
      ab <- emitCall llI64 bs [arg]
      pure (Just (ab, ab, "idris_rt_str_put_f64", arg))
    preparePart TBig arg = do
      bs <- declRtSimple "idris_rt_text_bytes_big" llI64 [llI64] (Just MemRead) False False False
      ab <- emitCall llI64 bs [arg]
      pure (Just (ab, ab, "idris_rt_str_put_big", arg))
    preparePart _ _ = pure Nothing

public export
emitStrWrite : FnEmitCtx -> UOpNode -> List LlvmVal -> EmitM LlvmVal
emitStrWrite fs nd srcs =
  case (nd.src, srcs) of
    (_ :: srcIds, bVal :: partVals) => do
      cell0    <- emitExtractValue bVal 0 LLPtr
      bytes0   <- emitExtractValue bVal 1 llI64
      scalars0 <- emitExtractValue bVal 2 llI64
      room0    <- emitExtractValue bVal 3 llI64
      (c1, b1, s1, r1) <- stepParts cell0 bytes0 scalars0 room0 srcIds partVals
      v0 <- emitInsertValue (valPoison llBuilderTy) c1 0
      v1 <- emitInsertValue v0 b1 1
      v2 <- emitInsertValue v1 s1 2
      emitInsertValue v2 r1 3
    _ => emitFail "OpStrWrite requires builder operand"
  where
    stepParts : LlvmVal -> LlvmVal -> LlvmVal -> LlvmVal -> List UOpId -> List LlvmVal ->
                EmitM (LlvmVal, LlvmVal, LlvmVal, LlvmVal)
    stepParts c b s r [] _ = pure (c, b, s, r)
    stepParts c b s r _ [] = pure (c, b, s, r)
    stepParts c b s r (sid :: sids) (pv :: pvs) =
      case nmLookup sid fs.nodeById of
        Nothing => emitFail ("OpStrWrite missing operand node v" ++ show sid)
        Just sn => do
          (c', b', s', r') <- appendBuilderPart c b s r sn.ty pv
          stepParts c' b' s' r' sids pvs

-- 4. Runtime / Foreign / Shard-Fork External Call Lowering (`OpExtCall`)

buildExtParamSpecs : LayoutTable -> Bool -> List LlvmVal -> List (Ty, OwnershipMode) ->
                     List (LlvmTy, List String)
buildExtParamSpecs _ _ [] _ = []
buildExtParamSpecs tbl roPtr (v :: vs) [] =
  let ro = if roPtr && v.ty == LLPtr then ["readonly", "captures(none)"] else []
  in (v.ty, ro) :: buildExtParamSpecs tbl roPtr vs []
buildExtParamSpecs tbl roPtr (v :: vs) ((pTy, _) :: ps) =
  let base = tyAttrSuffix tbl v.ty pTy False
      ro   = if roPtr && v.ty == LLPtr then ["readonly", "captures(none)"] else []
  in (v.ty, base ++ ro) :: buildExtParamSpecs tbl roPtr vs ps

public export
emitExtCall : UOpNode -> List LlvmVal -> EmitM LlvmVal
emitExtCall nd srcs = do
  let (sid, rawNm) = case nd.arg of
        ArgExtSym i nm => (i, nm)
        _              => (999999, "")
      mBsym   = resolveBuiltinSym sid rawNm
      mSym    = map builtinExtSym mBsym
      symName = case mSym of Just s => s.name; Nothing => rawNm
  if symName == ""
    then emitFail "OpExtCall missing symbol name"
    else case (mBsym, srcs) of
    (Just SymIoArrayLen, [arr]) =>
      emitLoadRange llI64 arr 8 8 True 64 0 9223372036854775808
    (Just SymStrLength, [s]) => do
      fnSym <- declStrLenRt symName
      emitCall llI64 fnSym [s]
    (Just SymStrBytesLength, [s]) => do
      fnSym <- declStrLenRt symName
      emitCall llI64 fnSym [s]
    (Just SymStrFreeze, [b]) => do
      c <- emitExtractValue b 0 LLPtr
      n <- emitExtractValue b 1 llI64
      s <- emitExtractValue b 2 llI64
      fnSym <- declRtSimple "idris_rt_str_freeze" LLPtr [LLPtr, llI64, llI64] Nothing False False False
      emitCall LLPtr fnSym [c, n, s]
    _ => do
      st <- getState
      let returnsUnit = nd.ty == TUnit
          cRetTy      = if returnsUnit then LLVoid else lowerTy st.layouts nd.ty
          memEff      = case mSym of
                          Nothing => Nothing
                          Just s  => case s.mem of
                                       MemWrite => Nothing
                                       m        => Just m
          noRet       = maybe False (\s => s.flags.noReturn) mSym
          isCold      = maybe False (\s => s.flags.cold) mSym
          isFresh     = maybe False (\s => s.allocates && not returnsUnit && cRetTy == LLPtr) mSym
          roPtr       = maybe False (\s => s.mem == MemRead || s.mem == MemArgMemRead) mSym
          retAttrs    = if returnsUnit then [] else tyAttrSuffix st.layouts cRetTy nd.ty False
          pSpecs      = buildExtParamSpecs st.layouts roPtr srcs (maybe [] (.params) mSym)
      fnSym <- declareRuntime (MkRtDeclSpec symName cRetTy retAttrs pSpecs memEff noRet isCold isFresh [])
      res   <- emitCall cRetTy fnSym srcs
      pure (if returnsUnit then valUnit else res)
