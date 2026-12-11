-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Lazy memo thunks (CAF globals and heap suspensions with blackhole detection
||| and checked-runtime tracking), string concatenation/builders, and runtime
||| `OpExtCall` lowering to canonical LLVM 24 IR.
module UOp.Emit.LLVM.MemoStr

import Data.List
import Data.Maybe
import Data.SnocList
import UOp.Arena
import UOp.Bits
import UOp.Emit.Analysis
import UOp.Emit.LLVM.Types
import UOp.Emit.LLVM.Constants
import UOp.Emit.LLVM.RcFast
import UOp.Emit.LLVM.Drop
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Layout
import UOp.Typed
import UOp.Types

%default total

-- 1. Checked-runtime live memo tracking & exit teardown

ensureMemoTrackFn : EmitM String
ensureMemoTrackFn = do
  st <- getState
  case st.memoTrackFn of
    Just fn => pure fn
    Nothing => do
      let fnName = "__idris_memo_track"
      modifyState (\s => { memoTrackFn := Just fnName } s)
      emitHelperFn fnName lVoid "" [(lPtr, "")] CCC False False (\args => case args of
        [cell] => do
          headNm  <- ensureLiveMemoHead
          let headGv = mkConst lPtr (llvmGlobalRef headNm)
          oldHead <- loadAt lPtr headGv 0 0
          storeAt nullPtr cell 24 0
          storeAt oldHead cell 32 0
          ne <- emitICmp "ne" oldHead nullPtr
          emitIfTrue ne "mt" (storeAt cell oldHead 24 0)
          storeAt cell headGv 0 0
          emitRetVoid
        _ => emitRetVoid)

public export
emitClearLiveMemos : EmitM ()
emitClearLiveMemos = do
  st <- getState
  case st.liveMemoHead of
    Nothing => pure ()
    Just headNm => do
      let headGv = mkConst lPtr (llvmGlobalRef headNm)
      scanStart <- mkBB "memo.scan.start"
      scanLoop  <- mkBB "memo.scan.loop"
      scanBody  <- mkBB "memo.scan.body"
      scanClear <- mkBB "memo.scan.clear"
      scanNext  <- mkBB "memo.scan.next"
      scanDone  <- mkBB "memo.scan.done"
      emitBr scanStart
      setInsertPoint scanStart
      headVal <- loadAt lPtr headGv 0 0
      emitBr scanLoop
      setInsertPoint scanLoop
      (curPhi, curVal) <- createPhi lPtr "mcur"
      addPhiIncoming curPhi headVal scanStart
      hasCur <- emitICmp "ne" curVal nullPtr
      emitCondBr hasCur scanBody scanDone
      setInsertPoint scanBody
      stVal <- loadAt lI32 curVal 4 0
      isCached <- emitICmp "eq" stVal (ci32 2)
      emitCondBr isCached scanClear scanNext
      setInsertPoint scanClear
      storeAt (ci32 4) curVal 4 0
      emitCallMemoDrop curVal
      emitBr scanStart
      setInsertPoint scanNext
      nxt <- loadAt lPtr curVal 32 0
      addPhiIncoming curPhi nxt scanNext
      emitBr scanLoop
      setInsertPoint scanDone

-- 2. OpMemoDelay & OpMemoForce

loadCapturedParams : LayoutTable -> LlvmVal -> Nat -> Nat -> List UOpId ->
                     NatMap UOpNode -> NatMap LlvmVal -> EmitM (NatMap LlvmVal)
loadCapturedParams _ _ _ _ [] _ valsAcc = pure valsAcc
loadCapturedParams tbl th payOff idx (pid :: rest) nodes valsAcc =
  case nmLookup pid nodes of
    Nothing => failEmit ("OpMemoDelay missing capture param v" ++ show pid)
    Just nd => do
      v <- loadAt (llvmTy tbl nd.ty) th (payOff + idx * 8) 0
      loadCapturedParams tbl th payOff (S idx) rest nodes (nmInsert pid v valsAcc)

dropCapturedParams : LayoutTable -> LlvmVal -> Nat -> Nat -> List Ty -> EmitM ()
dropCapturedParams _ _ _ _ [] = pure ()
dropCapturedParams tbl th payOff idx (cTy :: rest) = do
  if isManagedTy cTy
    then do
      v <- loadAt (llvmTy tbl cTy) th (payOff + idx * 8) 0
      emitDropOfTy v cTy DropFull
    else pure ()
  dropCapturedParams tbl th payOff (S idx) rest

storeCaptures : LlvmVal -> Nat -> Nat -> List LlvmVal -> EmitM ()
storeCaptures _ _ _ [] = pure ()
storeCaptures cell payOff idx (v :: vs) = do
  storeAt v cell (payOff + idx * 8) 0
  storeCaptures cell payOff (S idx) vs

collectCapTys : NatMap UOpNode -> List UOpId -> EmitM (List Ty)
collectCapTys _ [] = pure []
collectCapTys nmap (pid :: rest) =
  case nmLookup pid nmap of
    Nothing => failEmit ("OpMemoDelay missing param node v" ++ show pid)
    Just cn => do
      ts <- collectCapTys nmap rest
      pure (cn.ty :: ts)

public export
emitMemoDelay : LowerRegionFn -> FnState -> UOpNode -> List LlvmVal -> EmitM LlvmVal
emitMemoDelay lowerRgn fs nd caps = do
  let (isCafFlag, memoRgn) = case nd.arg of
        ArgMemoDelay caf r => (caf, r)
        _                  => (False, 0)
  rn <- case nmLookup memoRgn fs.rgnMap of
          Just r  => pure r
          Nothing => failEmit "OpMemoDelay missing body region"
  st <- getState
  let payOff  = memoPayloadOffset st.opts
      resTy   = case nd.ty of TMemo r => r; _ => TUnit
      resLlvm = llvmTy st.layouts resTy
      pAttrs  = cellArgAttrs 24
  evalUid <- freshUnique
  let evalName = "__idris_memo_" ++ show evalUid
  capTys <- collectCapTys fs.nodeMap rn.params
  evalSym <- emitHelperFn evalName resLlvm (retAttrsForTy st.layouts resTy) [(lPtr, pAttrs)] CCC False False (\args =>
    case args of
      [th] => do
        evalEntry <- getInsertBlock
        capVals <- loadCapturedParams st.layouts th payOff 0 rn.params fs.nodeMap nmEmpty
        retBB <- mkBB "memo.ret"
        setInsertPoint retBB
        (retPhi, retVal) <- createPhi resLlvm "memo.rv"
        emitRet retVal
        setInsertPoint evalEntry
        let subFs = { vals := capVals
                    , rgnEntryBB := nmInsert memoRgn evalEntry nmEmpty
                    , rgnPhis := nmEmpty
                    , fnRetTy := resLlvm
                    , fnCC := CCC
                    } fs
        _ <- lowerRgn subFs memoRgn RMInlineExit (Just (retBB, Just retPhi))
        pure ()
      _ => emitUnreachable)
  let isCaf          = isCafFlag && isNil caps
      valBytes       = max (max (tyLayoutSize st.layouts resTy) 8) (length caps * 8)
      totalMemoBytes = payOff + valBytes
  dropUid <- freshUnique
  let dropName = "__idris_memo_drop_" ++ show dropUid
  dropSym <- emitHelperFn dropName lVoid "" [(lPtr, pAttrs)] CCC True True (\args =>
    case args of
      [th] => do
        dUneval <- mkBB "memo.drop.uneval"
        dCached <- mkBB "memo.drop.cached"
        dClear  <- mkBB "memo.drop.clear"
        dFree   <- mkBB "memo.drop.free"
        stLd <- loadWithRange lI32 th 4 0 False 32 0 5
        emitSwitch stLd dFree [(ci32 0, dUneval), (ci32 2, dCached), (ci32 4, dClear)]
        setInsertPoint dUneval
        dropCapturedParams st.layouts th payOff 0 capTys
        emitBr dFree
        let dropCached : EmitM () = do
              storeAt (ci32 3) th 4 0
              if isManagedTy resTy
                then do
                  cv <- loadAt resLlvm th payOff 0
                  emitDropOfTy cv resTy DropFull
                else pure ()
        setInsertPoint dCached
        dropCached
        emitBr dFree
        setInsertPoint dClear
        dropCached
        emitRetVoid
        setInsertPoint dFree
        if not isCaf
          then do
            if st.opts.checkedRuntime
              then do
                untrSym <- ensureMemoUntrackFn
                _ <- emitCall CCC lVoid untrSym [th]
                pure ()
              else pure ()
            emitFreeSized th totalMemoBytes
          else pure ()
        emitRetVoid
      _ => emitRetVoid)
  if isCaf
    then do
      cafUid <- freshUnique
      let cafNm  = "__idris_caf_" ++ show cafUid
          padLen = minus payOff 24 + valBytes
          padTy  = "[" ++ show padLen ++ " x i8]"
          def    = llvmGlobalRef cafNm ++ " = private global { { i32, i32 }, ptr, ptr, " ++ padTy
                   ++ " } { { i32, i32 } zeroinitializer, ptr " ++ llvmGlobalRef evalSym
                   ++ ", ptr " ++ llvmGlobalRef dropSym
                   ++ ", " ++ padTy ++ " zeroinitializer }, align 8"
      addGlobal def
      modifyState (\s => { cafGlobals := s.cafGlobals :< (cafNm, dropSym) } s)
      pure (mkConst lPtr (llvmGlobalRef cafNm))
    else do
      cell <- emitAllocCell (ci64 totalMemoBytes)
      storeAt (ci32 1) cell 0 4
      storeAt (ci32 0) cell 4 4
      storeAt (mkConst lPtr (llvmGlobalRef evalSym)) cell 8 0
      storeAt (mkConst lPtr (llvmGlobalRef dropSym)) cell 16 0
      if st.opts.checkedRuntime
        then do
          trSym <- ensureMemoTrackFn
          _ <- emitCall CCC lVoid trSym [cell]
          pure ()
        else pure ()
      storeCaptures cell payOff 0 caps
      pure cell

public export
emitMemoForce : EmitCrashFn -> FnState -> UOpNode -> LlvmVal -> EmitM LlvmVal
emitMemoForce emitCrash fs nd thunk = do
  let (mode, loc) = case nd.arg of
        ArgMemoForce m l => (m, l)
        _                => (MemoShared, MkLoc "" 0 0)
  st <- getState
  let payOff  = memoPayloadOffset st.opts
      resLlvm = llvmTy st.layouts nd.ty
  cachedBB <- mkBB "memo.cached"
  evalBB   <- mkBB "memo.eval"
  bhBB     <- mkBB "memo.bh"
  doneBB   <- mkBB "memo.done"
  stLd <- loadWithRange lI32 thunk 4 0 False 32 0 5
  emitSwitch stLd cachedBB [(ci32 0, evalBB), (ci32 1, bhBB)]
  setInsertPoint bhBB
  emitCrash fs CrashSuspensionForcedItself loc []
  emitUnreachable
  setInsertPoint evalBB
  storeAt (ci32 1) thunk 4 0
  fnPtr    <- loadAt lPtr thunk 8 0
  computed <- emitIndirectCall CCC resLlvm fnPtr [thunk]
  case mode of
    MemoConsume => storeAt (ci32 3) thunk 4 0
    MemoShared  => do
      storeAt computed thunk payOff 0
      storeAt (ci32 2) thunk 4 0
      emitDup computed nd.ty
  evalEnd <- getInsertBlock
  emitBr doneBB
  setInsertPoint cachedBB
  cached <- loadAt resLlvm thunk payOff 0
  emitDup cached nd.ty
  cachedEnd <- getInsertBlock
  emitBr doneBB
  setInsertPoint doneBB
  (phiId, phiVal) <- createPhi resLlvm "memo.v"
  addPhiIncoming phiId computed evalEnd
  addPhiIncoming phiId cached cachedEnd
  pure phiVal

-- 3. String Concatenation & Mutable Builder Writes

public export
emitStrConcat : List LlvmVal -> EmitM LlvmVal
emitStrConcat [] = internStrConstant ""
emitStrConcat parts = do
  lenBytesSym  <- rtStrBytesLen
  lenScalarSym <- rtStrLen
  (totB, totS) <- sumParts lenBytesSym lenScalarSym (ci64 0) (ci64 0) parts
  allocSym     <- declRt "idris_rt_str_alloc" lPtr [lI64, lI64] EffDefault False False True
  out          <- emitCall CCC lPtr allocSym [totB, totS]
  putSym       <- declRt "idris_rt_str_put_str" lI64 [lPtr, lI64, lPtr] EffDefault False False False
  _            <- copyParts putSym out (ci64 0) parts
  pure out
  where
    sumParts : String -> String -> LlvmVal -> LlvmVal -> List LlvmVal -> EmitM (LlvmVal, LlvmVal)
    sumParts _ _ b s [] = pure (b, s)
    sumParts lb ls b s (p :: ps) = do
      pb  <- emitCall CCC lI64 lb [p]
      ps' <- emitCall CCC lI64 ls [p]
      b1  <- emitBinOp "add" b pb
      s1  <- emitBinOp "add" s ps'
      sumParts lb ls b1 s1 ps

    copyParts : String -> LlvmVal -> LlvmVal -> List LlvmVal -> EmitM LlvmVal
    copyParts _ _ off [] = pure off
    copyParts putSym out off (p :: ps) = do
      off1 <- emitCall CCC lI64 putSym [out, off, p]
      copyParts putSym out off1 ps

appendBuilderPart : LlvmVal -> LlvmVal -> LlvmVal -> LlvmVal -> Ty -> LlvmVal ->
                    EmitM (LlvmVal, LlvmVal, LlvmVal, LlvmVal)
appendBuilderPart cell bytes scalars room pTy rawArg = do
  mPrepared <- preparePart pTy rawArg
  case mPrepared of
    Nothing => pure (cell, bytes, scalars, room)
    Just (addB, addS, putName, putArg) => do
      need   <- emitBinOp "add" bytes addB
      preBB  <- getInsertBlock
      growBB <- mkBB "strb.grow"
      putBB  <- mkBB "strb.put"
      tooBig <- emitICmp "sgt" need room
      emitCondBr tooBig growBB putBB
      setInsertPoint growBB
      growSym <- declRt "idris_rt_str_grow" lPtr [lPtr, lI64] EffDefault False True False
      newCell <- emitCall CCC lPtr growSym [cell, need]
      newRoom <- loadAt lI64 newCell 8 0
      growEnd <- getInsertBlock
      emitBr putBB
      setInsertPoint putBB
      (cPhiId, cPhi) <- createPhi lPtr "strb.c"
      (rPhiId, rPhi) <- createPhi lI64 "strb.r"
      addPhiIncoming cPhiId cell preBB
      addPhiIncoming cPhiId newCell growEnd
      addPhiIncoming rPhiId room preBB
      addPhiIncoming rPhiId newRoom growEnd
      putSym   <- declRt putName lI64 [lPtr, lI64, putArg.ty] EffDefault False False False
      bytes'   <- emitCall CCC lI64 putSym [cPhi, bytes, putArg]
      scalars' <- emitBinOp "add" scalars addS
      pure (cPhi, bytes', scalars', rPhi)
  where
    preparePart : Ty -> LlvmVal -> EmitM (Maybe (LlvmVal, LlvmVal, String, LlvmVal))
    preparePart TStr arg = do
      lb <- rtStrBytesLen
      ls <- rtStrLen
      ab <- emitCall CCC lI64 lb [arg]
      as <- emitCall CCC lI64 ls [arg]
      pure (Just (ab, as, "idris_rt_str_put_str", arg))
    preparePart TChar arg = do
      sb <- declRt "idris_rt_str_scalar_bytes" lI64 [lI32] EffNone False False False
      ab <- emitCall CCC lI64 sb [arg]
      pure (Just (ab, ci64 1, "idris_rt_str_put_char", arg))
    preparePart (TInt _ sign) arg = do
      let isSigned = sign == Signed
      wide <- if arg.ty == lI64 then pure arg
              else emitCastInst (if isSigned then "sext" else "zext") arg lI64
      let bFn = if isSigned then "idris_rt_text_bytes_s" else "idris_rt_text_bytes_u"
          pFn = if isSigned then "idris_rt_str_put_s" else "idris_rt_str_put_u"
      bs <- declRt bFn lI64 [lI64] EffNone False False False
      ab <- emitCall CCC lI64 bs [wide]
      pure (Just (ab, ab, pFn, wide))
    preparePart TF64 arg = do
      bs <- declRt "idris_rt_text_bytes_f64" lI64 [lF64] EffNone False False False
      ab <- emitCall CCC lI64 bs [arg]
      pure (Just (ab, ab, "idris_rt_str_put_f64", arg))
    preparePart TBig arg = do
      bs <- declRt "idris_rt_text_bytes_big" lI64 [lI64] EffReadOnly False False False
      ab <- emitCall CCC lI64 bs [arg]
      pure (Just (ab, ab, "idris_rt_str_put_big", arg))
    preparePart _ _ = pure Nothing

public export
emitStrWrite : FnState -> UOpNode -> List LlvmVal -> EmitM LlvmVal
emitStrWrite fs nd srcs =
  case (nd.src, srcs) of
    (_ :: srcIds, bVal :: partVals) => do
      cell0    <- emitExtractValue bVal 0 lPtr
      bytes0   <- emitExtractValue bVal 1 lI64
      scalars0 <- emitExtractValue bVal 2 lI64
      room0    <- emitExtractValue bVal 3 lI64
      (c1, b1, s1, r1) <- stepParts cell0 bytes0 scalars0 room0 srcIds partVals
      v0 <- emitInsertValue (poisonVal lBuilderTy) c1 0
      v1 <- emitInsertValue v0 b1 1
      v2 <- emitInsertValue v1 s1 2
      emitInsertValue v2 r1 3
    _ => failEmit "OpStrWrite requires builder operand"
  where
    stepParts : LlvmVal -> LlvmVal -> LlvmVal -> LlvmVal -> List UOpId -> List LlvmVal ->
                EmitM (LlvmVal, LlvmVal, LlvmVal, LlvmVal)
    stepParts c b s r [] _ = pure (c, b, s, r)
    stepParts c b s r _ [] = pure (c, b, s, r)
    stepParts c b s r (sid :: sids) (pv :: pvs) =
      case nmLookup sid fs.nodeMap of
        Nothing => failEmit ("OpStrWrite missing operand node v" ++ show sid)
        Just sn => do
          (c', b', s', r') <- appendBuilderPart c b s r sn.ty pv
          stepParts c' b' s' r' sids pvs

-- 4. Runtime / Foreign / Shard-Fork External Call Lowering (`OpExtCall`)

extRetAttrs : LayoutTable -> LlvmTy -> Ty -> Bool -> String
extRetAttrs _    LVoid _  _       = ""
extRetAttrs lays LPtr  ty isFresh =
  let pf  = ptrFactsFor lays ty
      nn  = isFresh || pf.nonNull
      al  = if isFresh then max pf.align 8 else pf.align
  in fmtAttrs
       [ if isFresh then Just "noalias" else Nothing
       , if nn then Just "nonnull" else Nothing
       , if al > 1 then Just ("align " ++ show al) else Nothing
       , if pf.derefBytes > 0 then Just ("dereferenceable(" ++ show pf.derefBytes ++ ")") else Nothing
       ]
extRetAttrs lays _ ty _ = retAttrsForTy lays ty

buildExtParamSpecs : LayoutTable -> Bool -> List LlvmVal -> List (Ty, OwnershipMode) ->
                     List (LlvmTy, String)
buildExtParamSpecs _ _ [] _ = []
buildExtParamSpecs tbl roPtr (v :: vs) [] =
  let ro = if roPtr && v.ty == lPtr then "readonly captures(none)" else ""
  in (v.ty, ro) :: buildExtParamSpecs tbl roPtr vs []
buildExtParamSpecs tbl roPtr (v :: vs) ((pTy, _) :: ps) =
  let base = paramAttrsForTy tbl pTy False
      ro   = if roPtr && v.ty == lPtr then "readonly captures(none)" else ""
      attr = fmtAttrs [if base == "" then Nothing else Just base, if ro == "" then Nothing else Just ro]
  in (v.ty, attr) :: buildExtParamSpecs tbl roPtr vs ps

toLlvmMemEff : MemEffect -> LlvmMemEff
toLlvmMemEff MemNone       = EffNone
toLlvmMemEff MemRead       = EffReadOnly
toLlvmMemEff MemArgMemRead = EffArgMemRead
toLlvmMemEff MemWrite      = EffDefault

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
    then failEmit "OpExtCall missing symbol name"
    else case (mBsym, srcs) of
      (Just SymIoArrayLen, [arr]) =>
        loadWithRange lI64 arr 8 8 True 64 0 9223372036854775808
      (Just SymStrLength, [s]) => do
        fnSym <- declStrLenRt symName
        emitCall CCC lI64 fnSym [s]
      (Just SymStrBytesLength, [s]) => do
        fnSym <- declStrLenRt symName
        emitCall CCC lI64 fnSym [s]
      (Just SymStrFreeze, [b]) => do
        c <- emitExtractValue b 0 lPtr
        n <- emitExtractValue b 1 lI64
        s <- emitExtractValue b 2 lI64
        fnSym <- declRt "idris_rt_str_freeze" lPtr [lPtr, lI64, lI64] EffDefault False False False
        emitCall CCC lPtr fnSym [c, n, s]
      _ => do
        st <- getState
        let returnsUnit = nd.ty == TUnit
            cRetTy      = if returnsUnit then lVoid else llvmTy st.layouts nd.ty
            memEff      = maybe EffDefault (\s => toLlvmMemEff s.mem) mSym
            noRet       = maybe False (\s => s.flags.noReturn) mSym
            isCold      = maybe False (\s => s.flags.cold) mSym
            isFresh     = maybe False (\s => s.allocates && not returnsUnit && cRetTy == lPtr) mSym
            roPtr       = maybe False (\s => s.mem == MemRead || s.mem == MemArgMemRead) mSym
            retAttrs    = extRetAttrs st.layouts cRetTy nd.ty isFresh
            pSpecs      = buildExtParamSpecs st.layouts roPtr srcs (maybe [] (.params) mSym)
        fnSym <- declRtFull symName cRetTy retAttrs pSpecs memEff noRet isCold ""
        res   <- emitCall CCC cRetTy fnSym srcs
        pure (if returnsUnit then unitVal else res)
