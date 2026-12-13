-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Lazy memo thunks (CAF globals and heap suspensions with blackhole detection
||| and checked-runtime tracking), string concatenation/builders, and runtime
||| `OpExtCall` lowering to canonical LLVM 24 IR in flat `Linear.ST`.
module UOp.Emit.LLVM.MemoStr

import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.Emit.Analysis
import UOp.Emit.Driver
import UOp.Emit.LLVM.Types
import UOp.Emit.LLVM.Constants
import UOp.Emit.LLVM.RcFast
import UOp.Emit.LLVM.Drop
import UOp.ExtSym
import UOp.Op
import UOp.Rust
import UOp.Pass.Layout
import UOp.Pass.STTables
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

-- 1. Checked-runtime live memo tracking & exit teardown

ensureMemoTrackFn : ModCtx s -> ST s String
ensureMemoTrackFn mod = do
  let fnName = "__idris_memo_track"
  done <- readSTRef mod.memoTrackDoneRef
  unlessST done $ do
    writeSTRef mod.memoTrackDoneRef True
    _ <- emitHelperFn mod fnName lVoid "" [(lPtr, "")] CCC False False (\subCtx, args => case args of
      [cell] => do
        headNm  <- ensureLiveMemoHead mod
        let headGv = mkConst lPtr (llvmGlobalRef headNm)
        oldHead <- loadAt subCtx lPtr headGv 0 0
        storeAt subCtx nullPtr cell 24 0
        storeAt subCtx oldHead cell 32 0
        ne <- emitICmp subCtx "ne" oldHead nullPtr
        emitIfTrue subCtx ne "mt" (storeAt subCtx cell oldHead 24 0)
        storeAt subCtx cell headGv 0 0
        emitRetVoid subCtx
      _ => emitRetVoid subCtx)
    pure ()
  pure fnName

public export
emitClearLiveMemos : EmitCtx s -> ST s ()
emitClearLiveMemos ctx = do
  hasHead <- readSTRef ctx.mod.liveMemoHeadRef
  whenST hasHead $ do
    let headGv = mkConst lPtr (llvmGlobalRef "__idris_live_memos")
    scanStart <- mkBB ctx "memo.scan.start"
    scanLoop  <- mkBB ctx "memo.scan.loop"
    scanBody  <- mkBB ctx "memo.scan.body"
    scanClear <- mkBB ctx "memo.scan.clear"
    scanNext  <- mkBB ctx "memo.scan.next"
    scanDone  <- mkBB ctx "memo.scan.done"
    emitBr ctx scanStart
    setInsertPoint ctx scanStart
    headVal <- loadAt ctx lPtr headGv 0 0
    emitBr ctx scanLoop
    setInsertPoint ctx scanLoop
    (curPhi, curVal) <- createPhi ctx lPtr "mcur"
    addPhiIncoming ctx curPhi headVal scanStart
    hasCur <- emitICmp ctx "ne" curVal nullPtr
    emitCondBr ctx hasCur scanBody scanDone
    setInsertPoint ctx scanBody
    stVal <- loadAt ctx lI32 curVal 4 0
    isCached <- emitICmp ctx "eq" stVal (ci32 2)
    emitCondBr ctx isCached scanClear scanNext
    setInsertPoint ctx scanClear
    storeAt ctx (ci32 4) curVal 4 0
    emitCallMemoDrop ctx curVal
    emitBr ctx scanStart
    setInsertPoint ctx scanNext
    nxt <- loadAt ctx lPtr curVal 32 0
    addPhiIncoming ctx curPhi nxt scanNext
    emitBr ctx scanLoop
    setInsertPoint ctx scanDone

-- 2. OpMemoDelay & OpMemoForce

loadCapturedParams : EmitCtx s -> LayoutTable -> LlvmVal -> Nat -> Nat -> List UOpId ->
                     STNatMap s UOpNode -> STNatMap s LlvmVal -> ST s ()
loadCapturedParams _ _ _ _ _ [] _ _ = pure ()
loadCapturedParams ctx tbl th payOff idx (pid :: rest) nodes valsTbl = do
  mnd <- lookupNatMap nodes pid
  case mnd of
    Nothing => recordError ctx.mod ("OpMemoDelay missing capture param v" ++ show pid)
    Just nd => do
      v <- loadAt ctx (llvmTy tbl nd.ty) th (payOff + idx * 8) 0
      insertNatMap valsTbl pid v
      loadCapturedParams ctx tbl th payOff (S idx) rest nodes valsTbl

dropCapturedParams : EmitCtx s -> LayoutTable -> LlvmVal -> Nat -> Nat -> List Ty -> ST s ()
dropCapturedParams _ _ _ _ _ [] = pure ()
dropCapturedParams ctx tbl th payOff idx (cTy :: rest) = do
  whenST (isManagedTy cTy) $ do
    v <- loadAt ctx (llvmTy tbl cTy) th (payOff + idx * 8) 0
    emitDropOfTy ctx v cTy DropFull
  dropCapturedParams ctx tbl th payOff (S idx) rest

storeCaptures : EmitCtx s -> LlvmVal -> Nat -> Nat -> List LlvmVal -> ST s ()
storeCaptures _ _ _ _ [] = pure ()
storeCaptures ctx cell payOff idx (v :: vs) = do
  storeAt ctx v cell (payOff + idx * 8) 0
  storeCaptures ctx cell payOff (S idx) vs

collectCapTys : ModCtx s -> STNatMap s UOpNode -> List UOpId -> ST s (List Ty)
collectCapTys _ _ [] = pure []
collectCapTys mod nmap (pid :: rest) = do
  mnd <- lookupNatMap nmap pid
  case mnd of
    Nothing => do recordError mod ("OpMemoDelay missing param node v" ++ show pid); pure []
    Just cn => do
      ts <- collectCapTys mod nmap rest
      pure (cn.ty :: ts)

public export
emitMemoDelay : LowerRegionFn s -> FnCtx s -> UOpNode -> List LlvmVal -> ST s LlvmVal
emitMemoDelay lowerRgn fc nd caps = do
  let ctx = fc.emit
      mod = ctx.mod
      (isCafFlag, memoRgn) = case nd.arg of
        ArgMemoDelay caf r => (caf, r)
        _                  => (False, 0)
  mrn <- lookupNatMap fc.rgnMap memoRgn
  case mrn of
    Nothing => failEmitVal ctx "OpMemoDelay missing body region"
    Just rn => do
      let payOff  = memoPayloadOffset mod.opts
          resTy   = case nd.ty of TMemo r => r; _ => TUnit
          resLlvm = llvmTy mod.layouts resTy
          pAttrs  = cellArgAttrs 24
      evalUid <- freshUnique mod
      let evalName = "__idris_memo_" ++ show evalUid
      capTys <- collectCapTys mod fc.nodeMap rn.params
      evalSym <- emitHelperFn mod evalName resLlvm (retAttrsForTy mod.layouts resTy) [(lPtr, pAttrs)] CCC False False (\subCtx, args =>
        case args of
          [th] => do
            evalEntry <- getInsertBlock subCtx
            subFc <- newIsolatedFnCtx subCtx fc CCC resLlvm
            loadCapturedParams subCtx mod.layouts th payOff 0 rn.params fc.nodeMap subFc.vals
            retBB <- mkBB subCtx "memo.ret"
            setInsertPoint subCtx retBB
            (retPhi, retVal) <- createPhi subCtx resLlvm "memo.rv"
            emitRet subCtx retVal
            setInsertPoint subCtx evalEntry
            insertNatMap subFc.rgnEntryBB memoRgn evalEntry
            lowerRgn subFc memoRgn RMInlineExit (Just (retBB, Just retPhi))
          _ => emitUnreachable subCtx)
      -- A freestanding instance reclaims the whole region after each
      -- operation. No cached pointer may outlive the call that produced it.
      let isCaf          = isCafFlag && isNil caps && mod.opts.target.arch /= ArchWasm64
          valBytes       = max (max (tyLayoutSize mod.layouts resTy) 8) (length caps * 8)
          totalMemoBytes = payOff + valBytes
      dropUid <- freshUnique mod
      let dropName = "__idris_memo_drop_" ++ show dropUid
      dropSym <- emitHelperFn mod dropName lVoid "" [(lPtr, pAttrs)] CCC True True (\subCtx, args =>
        case args of
          [th] => do
            dUneval <- mkBB subCtx "memo.drop.uneval"
            dCached <- mkBB subCtx "memo.drop.cached"
            dClear  <- mkBB subCtx "memo.drop.clear"
            dFree   <- mkBB subCtx "memo.drop.free"
            stLd <- loadWithRange subCtx lI32 th 4 0 False 32 0 5
            emitSwitch subCtx stLd dFree [(ci32 0, dUneval), (ci32 2, dCached), (ci32 4, dClear)]
            setInsertPoint subCtx dUneval
            dropCapturedParams subCtx mod.layouts th payOff 0 capTys
            emitBr subCtx dFree
            let dropCached : ST s () = do
                  storeAt subCtx (ci32 3) th 4 0
                  whenST (isManagedTy resTy) $ do
                    cv <- loadAt subCtx resLlvm th payOff 0
                    emitDropOfTy subCtx cv resTy DropFull
            setInsertPoint subCtx dCached
            dropCached
            emitBr subCtx dFree
            setInsertPoint subCtx dClear
            dropCached
            emitRetVoid subCtx
            setInsertPoint subCtx dFree
            unlessST isCaf $ do
              whenST mod.opts.checkedRuntime $ do
                untrSym <- ensureMemoUntrackFn mod
                _ <- emitCall subCtx CCC lVoid untrSym [th]
                pure ()
              emitFreeSized subCtx th totalMemoBytes
            emitRetVoid subCtx
          _ => emitRetVoid subCtx)
      ifST isCaf
        (do cafUid <- freshUnique mod
            let cafNm  = "__idris_caf_" ++ show cafUid
                padLen = minus payOff 24 + valBytes
                padTy  = "[" ++ show padLen ++ " x i8]"
                def    = llvmGlobalRef cafNm ++ " = private global { { i32, i32 }, ptr, ptr, " ++ padTy
                         ++ " } { { i32, i32 } zeroinitializer, ptr " ++ llvmGlobalRef evalSym
                         ++ ", ptr " ++ llvmGlobalRef dropSym
                         ++ ", " ++ padTy ++ " zeroinitializer }, align 8"
            addGlobal mod def
            _ <- pushSTVec mod.cafGlobals (cafNm, dropSym)
            pure (mkConst lPtr (llvmGlobalRef cafNm)))
        (do cell <- emitAllocCell ctx (ci64 totalMemoBytes)
            storeAt ctx (ci32 1) cell 0 4
            storeAt ctx (ci32 0) cell 4 4
            storeAt ctx (mkConst lPtr (llvmGlobalRef evalSym)) cell 8 0
            storeAt ctx (mkConst lPtr (llvmGlobalRef dropSym)) cell 16 0
            whenST mod.opts.checkedRuntime $ do
              trSym <- ensureMemoTrackFn mod
              _ <- emitCall ctx CCC lVoid trSym [cell]
              pure ()
            storeCaptures ctx cell payOff 0 caps
            pure cell)

public export
emitMemoForce : EmitCrashFn s -> FnCtx s -> UOpNode -> LlvmVal -> ST s LlvmVal
emitMemoForce emitCrash fc nd thunk = do
  let ctx = fc.emit
      mod = ctx.mod
      (mode, loc) = case nd.arg of
        ArgMemoForce m l => (m, l)
        _                => (MemoShared, MkLoc "" 0 0)
      payOff  = memoPayloadOffset mod.opts
      resLlvm = llvmTy mod.layouts nd.ty
  cachedBB <- mkBB ctx "memo.cached"
  evalBB   <- mkBB ctx "memo.eval"
  bhBB     <- mkBB ctx "memo.bh"
  doneBB   <- mkBB ctx "memo.done"
  stLd <- loadWithRange ctx lI32 thunk 4 0 False 32 0 5
  emitSwitch ctx stLd cachedBB [(ci32 0, evalBB), (ci32 1, bhBB)]
  setInsertPoint ctx bhBB
  emitCrash fc CrashSuspensionForcedItself loc []
  emitUnreachable ctx
  setInsertPoint ctx evalBB
  storeAt ctx (ci32 1) thunk 4 0
  fnPtr    <- loadAt ctx lPtr thunk 8 0
  computed <- emitIndirectCall ctx CCC resLlvm fnPtr [thunk]
  case mode of
    MemoConsume => storeAt ctx (ci32 3) thunk 4 0
    MemoShared  => do
      storeAt ctx computed thunk payOff 0
      storeAt ctx (ci32 2) thunk 4 0
      emitDup ctx computed nd.ty
  evalEnd <- getInsertBlock ctx
  emitBr ctx doneBB
  setInsertPoint ctx cachedBB
  cached <- loadAt ctx resLlvm thunk payOff 0
  emitDup ctx cached nd.ty
  cachedEnd <- getInsertBlock ctx
  emitBr ctx doneBB
  setInsertPoint ctx doneBB
  (phiId, phiVal) <- createPhi ctx resLlvm "memo.v"
  addPhiIncoming ctx phiId computed evalEnd
  addPhiIncoming ctx phiId cached cachedEnd
  pure phiVal

-- 3. String Concatenation & Mutable Builder Writes

public export
emitStrConcat : EmitCtx s -> List LlvmVal -> ST s LlvmVal
emitStrConcat ctx [] = internStrConstant ctx.mod ""
emitStrConcat ctx parts = do
  lenBytesSym  <- rtStrBytesLen ctx.mod
  lenScalarSym <- rtStrLen ctx.mod
  (totB, totS) <- sumParts lenBytesSym lenScalarSym (ci64 0) (ci64 0) parts
  allocSym     <- declRt ctx.mod "idris_rt_str_alloc" lPtr [lI64, lI64] EffDefault False False True
  out          <- emitCall ctx CCC lPtr allocSym [totB, totS]
  putSym       <- declRt ctx.mod "idris_rt_str_put_str" lI64 [lPtr, lI64, lPtr] EffDefault False False False
  _            <- copyParts putSym out (ci64 0) parts
  pure out
  where
    sumParts : String -> String -> LlvmVal -> LlvmVal -> List LlvmVal -> ST s (LlvmVal, LlvmVal)
    sumParts _ _ b s [] = pure (b, s)
    sumParts lb ls b s (p :: ps) = do
      pb  <- emitCall ctx CCC lI64 lb [p]
      ps' <- emitCall ctx CCC lI64 ls [p]
      b1  <- emitBinOp ctx "add" b pb
      s1  <- emitBinOp ctx "add" s ps'
      sumParts lb ls b1 s1 ps

    copyParts : String -> LlvmVal -> LlvmVal -> List LlvmVal -> ST s LlvmVal
    copyParts _ _ off [] = pure off
    copyParts putSym out off (p :: ps) = do
      off1 <- emitCall ctx CCC lI64 putSym [out, off, p]
      copyParts putSym out off1 ps

appendBuilderPart : EmitCtx s -> LlvmVal -> LlvmVal -> LlvmVal -> LlvmVal -> Ty -> LlvmVal ->
                    ST s (LlvmVal, LlvmVal, LlvmVal, LlvmVal)
appendBuilderPart ctx cell bytes scalars room pTy rawArg = do
  mPrepared <- preparePart pTy rawArg
  case mPrepared of
    Nothing => pure (cell, bytes, scalars, room)
    Just (addB, addS, putName, putArg) => do
      need   <- emitBinOp ctx "add" bytes addB
      preBB  <- getInsertBlock ctx
      growBB <- mkBB ctx "strb.grow"
      putBB  <- mkBB ctx "strb.put"
      tooBig <- emitICmp ctx "sgt" need room
      emitCondBr ctx tooBig growBB putBB
      setInsertPoint ctx growBB
      growSym <- declRt ctx.mod "idris_rt_str_grow" lPtr [lPtr, lI64] EffDefault False True False
      newCell <- emitCall ctx CCC lPtr growSym [cell, need]
      newRoom <- loadAt ctx lI64 newCell 8 0
      growEnd <- getInsertBlock ctx
      emitBr ctx putBB
      setInsertPoint ctx putBB
      (cPhiId, cPhi) <- createPhi ctx lPtr "strb.c"
      (rPhiId, rPhi) <- createPhi ctx lI64 "strb.r"
      addPhiIncoming ctx cPhiId cell preBB
      addPhiIncoming ctx cPhiId newCell growEnd
      addPhiIncoming ctx rPhiId room preBB
      addPhiIncoming ctx rPhiId newRoom growEnd
      putSym   <- declRt ctx.mod putName lI64 [lPtr, lI64, putArg.ty] EffDefault False False False
      bytes'   <- emitCall ctx CCC lI64 putSym [cPhi, bytes, putArg]
      scalars' <- emitBinOp ctx "add" scalars addS
      pure (cPhi, bytes', scalars', rPhi)
  where
    preparePart : Ty -> LlvmVal -> ST s (Maybe (LlvmVal, LlvmVal, String, LlvmVal))
    preparePart TStr arg = do
      lb <- rtStrBytesLen ctx.mod
      ls <- rtStrLen ctx.mod
      ab <- emitCall ctx CCC lI64 lb [arg]
      as <- emitCall ctx CCC lI64 ls [arg]
      pure (Just (ab, as, "idris_rt_str_put_str", arg))
    preparePart TChar arg = do
      sb <- declRt ctx.mod "idris_rt_str_scalar_bytes" lI64 [lI32] EffNone False False False
      ab <- emitCall ctx CCC lI64 sb [arg]
      pure (Just (ab, ci64 1, "idris_rt_str_put_char", arg))
    preparePart (TInt _ sign) arg = do
      let isSigned = sign == Signed
      wide <- ifST (arg.ty == lI64) (pure arg)
                (emitCastInst ctx (if isSigned then "sext" else "zext") arg lI64)
      let bFn = if isSigned then "idris_rt_text_bytes_s" else "idris_rt_text_bytes_u"
          pFn = if isSigned then "idris_rt_str_put_s" else "idris_rt_str_put_u"
      bs <- declRt ctx.mod bFn lI64 [lI64] EffNone False False False
      ab <- emitCall ctx CCC lI64 bs [wide]
      pure (Just (ab, ab, pFn, wide))
    preparePart TF64 arg = do
      bs <- declRt ctx.mod "idris_rt_text_bytes_f64" lI64 [lF64] EffNone False False False
      ab <- emitCall ctx CCC lI64 bs [arg]
      pure (Just (ab, ab, "idris_rt_str_put_f64", arg))
    preparePart TBig arg = do
      -- The freestanding formatter uses the operation's arena for scratch limbs.
      let eff = if ctx.mod.opts.target.arch == ArchWasm64 then EffDefault else EffReadOnly
      bs <- declRt ctx.mod "idris_rt_text_bytes_big" lI64 [lI64] eff False False False
      ab <- emitCall ctx CCC lI64 bs [arg]
      pure (Just (ab, ab, "idris_rt_str_put_big", arg))
    preparePart _ _ = pure Nothing

public export
emitStrPut : EmitCtx s -> Ty -> LlvmVal -> LlvmVal -> ST s LlvmVal
emitStrPut ctx partTy bVal partVal = do
  cell0    <- emitExtractValue ctx bVal 0 lPtr
  bytes0   <- emitExtractValue ctx bVal 1 lI64
  scalars0 <- emitExtractValue ctx bVal 2 lI64
  room0    <- emitExtractValue ctx bVal 3 lI64
  (c1, b1, s1, r1) <- appendBuilderPart ctx cell0 bytes0 scalars0 room0 partTy partVal
  v0 <- emitInsertValue ctx (poisonVal lBuilderTy) c1 0
  v1 <- emitInsertValue ctx v0 b1 1
  v2 <- emitInsertValue ctx v1 s1 2
  emitInsertValue ctx v2 r1 3

-- 4. External Call Lowering (`OpExtCall`)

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

-- Narrow integer extension is part of the C ABI at both the declaration
-- and the call. Signedness has already disappeared from LLVM integer types.
rustAttr : TargetProfile -> Ty -> String
rustAttr tp (TInt width sign) =
  if (tp.isDarwin || tp.arch == ArchX86_64) && (width == W8 || width == W16)
    then if sign == Signed then "signext" else "zeroext"
    else ""
rustAttr _ _ = ""

rustOperands : FnCtx s -> List Ty -> List UOpId -> ST s Bool
rustOperands _ [] [] = pure True
rustOperands fc (t :: ts) (u :: us) = do
  nd <- lookupNatMap fc.nodeMap u
  ifST (maybe False (\n => n.ty == t) nd) (rustOperands fc ts us) (pure False)
rustOperands _ _ _ = pure False

export
emitRust : FnCtx s -> UOpNode -> String -> List LlvmVal -> ST s LlvmVal
emitRust fc nd key srcs =
  let ctx = fc.emit
      lays = ctx.mod.layouts
      attr = rustAttr ctx.mod.opts.target
      annotate : String -> String -> String
      annotate a v = if a == "" then v else a ++ " " ++ v
  in case find (\l => l.callKey == key) ctx.mod.opts.rustImports of
    Nothing => failEmitVal ctx ("missing --rust-package for " ++ key)
    Just leaf => do
      valid <- rustOperands fc leaf.operands nd.src
      let ps = map (\t => (llvmTy lays t, attr t)) leaf.operands
      ifST (valid && nd.ty == leaf.result && map fst ps == map (.ty) srcs)
        (do let rt = if nd.ty == TUnit then lVoid else llvmTy lays nd.ty
                ra = attr nd.ty
                args = zipWith (\(t, a), v => showLlvmTy t ++ " " ++ annotate a v.repr) ps srcs
            fn <- declRtFull ctx.mod leaf.symbol rt ra ps EffDefault False False ""
            emitCallText ctx "" CCC rt (annotate ra (showLlvmTy rt)) (llvmGlobalRef fn) args)
        (failEmitVal ctx ("Rust operand or result mismatch for " ++ leaf.primitive))

public export
emitExtCall : EmitCtx s -> UOpNode -> List LlvmVal -> ST s LlvmVal
emitExtCall ctx nd srcs =
  let (sid, rawNm) = case nd.arg of
        ArgExtSym i nm => (i, nm)
        _              => (999999, "")
      mBsym   = resolveBuiltinSym sid rawNm
      mSym    = map builtinExtSym mBsym
      symName = case mSym of Just s => s.name; Nothing => rawNm
  in if isNothing mSym
       then failEmitVal ctx "OpExtCall missing or invalid symbol binding"
       else case (mBsym, srcs) of
         (Just SymShardFork, _) => failEmitVal ctx
           "Cannot emit SymShardFork because the runtime has no task launch ABI"
         -- Ordinary handles are integer slot numbers. These operations
         -- carry addresses in handle words, with pointers at the C boundary.
         (Just SymArenaOpen, [size]) => do
           fn <- declRt ctx.mod symName lPtr [lI64] EffDefault False False False
           p <- emitCall ctx CCC lPtr fn [size]
           emitCastInst ctx "ptrtoint" p lI64
         (Just SymArenaClose, [handle]) => do
           p <- emitCastInst ctx "inttoptr" handle lPtr
           fn <- declRt ctx.mod symName lVoid [lPtr] EffDefault False False False
           emitCall ctx CCC lVoid fn [p]
         (Just SymMemrefCopy, [rank, stride, src, dst]) => do
           fromPtr <- emitCastInst ctx "inttoptr" src lPtr
           toPtr <- emitCastInst ctx "inttoptr" dst lPtr
           fn <- declRt ctx.mod symName lVoid [lI64, lI32, lPtr, lPtr] EffDefault False False False
           emitCall ctx CCC lVoid fn [rank, stride, fromPtr, toPtr]
         (Just SymIoArrayLen, [arr]) =>
           loadWithRange ctx lI64 arr 8 8 True 64 0 9223372036854775808
         (Just SymStrLength, [s]) => do
           fnSym <- declStrLenRt ctx.mod symName
           emitCall ctx CCC lI64 fnSym [s]
         (Just SymStrBytesLength, [s]) => do
           fnSym <- declStrLenRt ctx.mod symName
           emitCall ctx CCC lI64 fnSym [s]
         (Just SymStrFreeze, [b]) => do
           c <- emitExtractValue ctx b 0 lPtr
           n <- emitExtractValue ctx b 1 lI64
           s <- emitExtractValue ctx b 2 lI64
           fnSym <- declRt ctx.mod "idris_rt_str_freeze" lPtr [lPtr, lI64, lI64] EffDefault False False False
           emitCall ctx CCC lPtr fnSym [c, n, s]
         (Just SymStrConcat, parts) => emitStrConcat ctx parts
         (Just SymStrPutS, [b, v])  => emitStrPut ctx TStr b v
         (Just SymStrPutC, [b, v])  => emitStrPut ctx TChar b v
         (Just SymStrPutI, [b, v])  => emitStrPut ctx (TInt W64 Signed) b v
         (Just SymStrPutU, [b, v])  => emitStrPut ctx (TInt W64 Unsigned) b v
         (Just SymStrPutD, [b, v])  => emitStrPut ctx TF64 b v
         (Just SymStrPutB, [b, v])  => emitStrPut ctx TBig b v
         _ => do
           let lays        = ctx.mod.layouts
               returnsUnit = nd.ty == TUnit
               cRetTy      = if returnsUnit then lVoid else llvmTy lays nd.ty
               memEff      = maybe EffDefault (\s => toLlvmMemEff s.mem) mSym
               noRet       = maybe False (\s => s.flags.noReturn) mSym
               isCold      = maybe False (\s => s.flags.cold) mSym
               isFresh     = maybe False (\s => s.allocates && not returnsUnit && cRetTy == lPtr) mSym
               roPtr       = maybe False (\s => s.mem == MemRead || s.mem == MemArgMemRead) mSym
               retAttrs    = extRetAttrs lays cRetTy nd.ty isFresh
               pSpecs      = buildExtParamSpecs lays roPtr srcs (maybe [] (.params) mSym)
           fnSym <- declRtFull ctx.mod symName cRetTy retAttrs pSpecs memEff noRet isCold ""
           res   <- emitCall ctx CCC cRetTy fnSym srcs
           pure (if returnsUnit then unitVal else res)
