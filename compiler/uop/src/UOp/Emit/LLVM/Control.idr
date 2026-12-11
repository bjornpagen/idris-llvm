-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Function and structured region lowering, iterative pure-value materialization,
||| fused unique/shared unpack optimization, exhaustive 45-op dispatch, `tailcc`
||| + `musttail` call lowering, `OpGuard`, and demangled crash diagnostics.
module UOp.Emit.LLVM.Control

import Data.Bits
import Data.List
import Data.Maybe
import Data.String
import UOp.Arena
import UOp.Bits
import UOp.Emit.Analysis
import UOp.Emit.LLVM.EmitIR
import UOp.Emit.LLVM.Loops
import UOp.Emit.LLVM.MemoStr
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Layout
import UOp.Pass.TailLoop
import UOp.Typed
import UOp.Types

%default total

-- 1. Sub-region Classification & Crash Name/Location Formatting

public export
isInlineSubRegionKind : RegionKind -> Bool
isInlineSubRegionKind RgnRangeBody  = True
isInlineSubRegionKind RgnReduceBody = True
isInlineSubRegionKind RgnUpdateBody = True
isInlineSubRegionKind RgnArrayBody  = True
isInlineSubRegionKind RgnLambda     = True
isInlineSubRegionKind RgnMemo       = True
isInlineSubRegionKind _             = False

public export
formatCrashLoc : Loc -> String
formatCrashLoc loc =
  if loc.file == "" then ""
  else loc.file ++ ":" ++ show loc.line ++ ":" ++ show loc.col ++ ": "

isAsciiDigitC : Char -> Bool
isAsciiDigitC c = c >= '0' && c <= '9'

isAsciiUpperC : Char -> Bool
isAsciiUpperC c = c >= 'A' && c <= 'Z'

stripLastFnSuffix : List Char -> List Char
stripLastFnSuffix cs =
  case findLastTag (reverse cs) [] of
    Just prefixRev => reverse prefixRev
    Nothing        => cs
  where
    -- Look for reversed `"__f"` (`'f' :: '_' :: '_' :: rest`) after >= 1 digit.
    findLastTag : List Char -> List Char -> Maybe (List Char)
    findLastTag [] _ = Nothing
    findLastTag ('f' :: '_' :: '_' :: rest) digits =
      if not (isNil digits) && all isAsciiDigitC digits
        then Just rest
        else Nothing
    findLastTag (c :: rest) digits =
      if isAsciiDigitC c then findLastTag rest (c :: digits) else Nothing

stripModPrefixes : List Char -> (List Char, List Char)
stripModPrefixes cs = go cs cs []
  where
    splitU : List Char -> Maybe (List Char, List Char)
    splitU []            = Nothing
    splitU ('_' :: rest) = Just ([], rest)
    splitU (c :: rest)   = map (\(h, t) => (c :: h, t)) (splitU rest)

    go : List Char -> List Char -> List Char -> (List Char, List Char)
    go []          cur acc = (acc, cur)
    go (_ :: step) cur acc =
      case splitU cur of
        Nothing => (acc, cur)
        Just (seg, rest) =>
          case seg of
            (c0 :: _) => if isAsciiUpperC c0 then go step rest (acc ++ seg ++ ['.']) else (acc, cur)
            []        => (acc, cur)

stripBlockPrefixes : List Char -> (List Char, List Char)
stripBlockPrefixes cs = go cs cs []
  where
    casePfx : List Char
    casePfx = unpack "case_block_in_"

    withPfx : List Char
    withPfx = unpack "with_block_in_"

    go : List Char -> List Char -> List Char -> (List Char, List Char)
    go []          cur acc = (acc, cur)
    go (_ :: step) cur acc =
      if isPrefixOf casePfx cur
        then go step (drop 14 cur) (acc ++ unpack "case block in ")
      else if isPrefixOf withPfx cur
        then go step (drop 14 cur) (acc ++ unpack "with block in ")
      else (acc, cur)

public export
demangleCrashFnName : String -> String
demangleCrashFnName fnName =
  case unpack fnName of
    ('i' :: 'd' :: 'r' :: '_' :: body0) =>
      let body1 = stripLastFnSuffix body0
          (modOut, body2) = stripModPrefixes body1
          (blkOut, body3) = stripBlockPrefixes body2
      in pack (modOut ++ blkOut ++ body3)
    _ => fnName

public export
emitCrashCall : EmitCrashFn
emitCrashCall fs cause loc srcs = do
  fnTxt <- internTextConstant (demangleCrashFnName fs.fg.fnName)
  plTxt <- internTextConstant (formatCrashLoc loc)
  let cCode = valI32 (cast (crashCauseCode cause))
  case (cause, srcs) of
    (CrashUserMessage, s0 :: _) => do
      sym <- declRtSimple "idris_rt_crash_message_at" LLVoid [LLPtr, LLPtr, LLPtr] Nothing True True False
      ignore (emitCall LLVoid sym [s0, fnTxt, plTxt])
    (CrashExitStatusOutOfRange, s0 :: _) => do
      op64 <- if s0.ty == llI64 then pure s0 else emitCast "sext" s0 llI64
      sym  <- declRtSimple "idris_rt_crash_operand_at" LLVoid [llI32, llI64, LLPtr, LLPtr] Nothing True True False
      ignore (emitCall LLVoid sym [cCode, op64, fnTxt, plTxt])
    _ => do
      sym <- declRtSimple "idris_rt_crash_at" LLVoid [llI32, LLPtr, LLPtr] Nothing True True False
      ignore (emitCall LLVoid sym [cCode, fnTxt, plTxt])

-- 2. Fuel-Free Pure Operand Materialization (bounded structurally by fg.nodes)

materializeGo : List UOpNode -> OpsCallbacks -> FnEmitCtx -> UOpId -> EmitM (LlvmVal, FnEmitCtx)
materializeListGo : List UOpNode -> OpsCallbacks -> FnEmitCtx -> List UOpId -> EmitM (List LlvmVal, FnEmitCtx)

materializeGo bound ops fs uid =
  case nmLookup uid fs.vals of
    Just v  => pure (v, fs)
    Nothing =>
      case nmLookup uid fs.nodeById of
        Nothing => emitFail ("missing UOpId v" ++ show uid)
        Just nd =>
          case bound of
            []        => emitFail ("cyclic pure operand DAG at v" ++ show uid)
            (_ :: b') => do
              (_, fs1) <- materializeListGo b' ops fs nd.src
              val      <- ops.emitPureNode fs1 nd
              pure (val, { vals := nmInsert uid val fs1.vals } fs1)

materializeListGo _ _ fs [] = pure ([], fs)
materializeListGo bound ops fs (s :: ss) = do
  (v, fs1)  <- materializeGo bound ops fs s
  (vs, fs2) <- materializeListGo bound ops fs1 ss
  pure (v :: vs, fs2)

public export
materializeVal : OpsCallbacks -> FnEmitCtx -> UOpId -> EmitM (LlvmVal, FnEmitCtx)
materializeVal ops fs uid = materializeGo fs.fg.nodes ops fs uid

public export
materializeSrcs : OpsCallbacks -> FnEmitCtx -> UOpNode -> EmitM (List LlvmVal, FnEmitCtx)
materializeSrcs ops fs nd = materializeListGo fs.fg.nodes ops fs nd.src

-- 3. OpGuard Emission (all 8 GuardKinds returning witnessed srcs[0])

emitGuard : FnEmitCtx -> UOpNode -> List LlvmVal -> EmitM LlvmVal
emitGuard fs nd srcs = do
  let (gk, cc, loc) = case nd.arg of
        ArgGuard g c l => (g, c, l)
        _              => (GuardNonZero, CrashPremiseFalse, MkLoc "" 0 0)
  s0 <- case srcs of
          (v0 :: _) => pure v0
          []        => emitFail "OpGuard requires at least one operand"
  cond <- buildGuardCond gk srcs
  failLbl <- freshLabel "guard.fail"
  okLbl   <- freshLabel "guard.ok"
  emitCondBr cond okLbl failLbl
  setCurBlock failLbl
  emitCrashCall fs cc loc srcs
  emitUnreachable
  setCurBlock okLbl
  pure s0
  where
    buildGuardCond : GuardKind -> List LlvmVal -> EmitM LlvmVal
    buildGuardCond GuardNonZero (v0 :: _) = emitICmp "ne" v0 (valIntZero v0.ty)
    buildGuardCond GuardInBounds (v0 :: v1 :: _) = emitICmp "ult" v0 v1
    buildGuardCond GuardInRange (v0 :: v1 :: v2 :: _) = do
      let z = valI64 0
      c0 <- emitICmp "sge" v0 z
      c1 <- emitICmp "sge" v1 z
      a0 <- emitBinOp "and" llI1 c0 c1
      c2 <- emitICmp "sle" v0 v2
      rem <- emitBinOp "sub" llI64 v2 v0
      c3 <- emitICmp "sle" v1 rem
      a1 <- emitBinOp "and" llI1 c2 c3
      emitBinOp "and" llI1 a0 a1
    buildGuardCond GuardNonEmpty (v0 :: _) = do
      lenSym <- declStrLenRt "idris_rt_str_bytes_length"
      len    <- emitCall llI64 lenSym [v0]
      emitICmp "ne" len (valI64 0)
    buildGuardCond GuardFinite (v0 :: _) = do
      let inf = MkLlvmVal llI64 "9218868437227405312" -- 0x7FF0000000000000
      bits   <- emitCast "bitcast" v0 llI64
      masked <- emitBinOp "and" llI64 bits inf
      emitICmp "ne" masked inf
    buildGuardCond GuardFitsByte (v0 :: _) =
      if intLlvmBits v0.ty <= 8 then pure valTrue
      else emitICmp "ult" v0 (MkLlvmVal v0.ty "256")
    buildGuardCond GuardHoldsString (v0 :: _) =
      if v0.ty == llI64 then do
        sym <- declRtSimple "idris_rt_handle_holds_string" llI1 [llI64] (Just MemRead) False False False
        emitCall llI1 sym [v0]
      else pure valTrue
    buildGuardCond GuardDistinctBuf (v0 :: v1 :: _) = emitICmp "ne" v0 v1
    buildGuardCond _ _ = pure valTrue

-- 4. Exhaustive 45-Op Dispatch, Fused Unpack & Region-Tree Lowering

record FieldDupInfo where
  constructor MkFieldDupInfo
  dupId      : UOpId
  logicalIdx : Nat
  fieldId    : UOpId

asFieldNode : NatMap UOpNode -> UOpId -> Maybe (UOpId, Nat, Nat, Nat, Ty)
asFieldNode nmap uid =
  case nmLookup uid nmap of
    Just nd =>
      case (nd.op, nd.src, nd.arg) of
        (OpField, [xId], ArgField sid cid fidx) => Just (xId, sid, cid, fidx, nd.ty)
        _ => Nothing
    Nothing => Nothing

data UnpackPlan
  = NoUnpack
  | MkUnpackPlan (List UOpId) (List FieldDupInfo) UOpId Bool (List UOpId)

scanFusedUnpack : FnEmitCtx -> UOpId -> Nat -> Nat -> List UOpId ->
                  List UOpId -> List FieldDupInfo -> UnpackPlan
scanFusedUnpack _ _ _ _ [] _ _ = NoUnpack
scanFusedUnpack fs xId sumId ctorId (sid :: rest) preRev fdupsRev =
  case nmLookup sid fs.nodeById of
    Nothing => NoUnpack
    Just nd =>
      let isEndReset = nd.op == OpReset && nd.src == [xId]
          isEndDrop  = nd.op == OpDrop && nd.arg == ArgDrop DropFull && nd.src == [xId]
      in if isEndReset || isEndDrop then
           if isNil fdupsRev then NoUnpack
           else MkUnpackPlan (reverse preRev) (reverse fdupsRev) sid isEndReset rest
         else case (nd.op, nd.src) of
           (OpDup, [v]) =>
             if v == xId then NoUnpack
             else case asFieldNode fs.nodeById v of
               Just (vx, vs, vc, vf, vty) =>
                 if vx == xId && vs == sumId && vc == ctorId && isManagedTy vty
                   then scanFusedUnpack fs xId sumId ctorId rest preRev (MkFieldDupInfo sid vf v :: fdupsRev)
                   else scanFusedUnpack fs xId sumId ctorId rest (sid :: preRev) fdupsRev
               Nothing => scanFusedUnpack fs xId sumId ctorId rest (sid :: preRev) fdupsRev
           _ =>
             if opRole nd.op == RolePure || nd.op == OpCon
               then scanFusedUnpack fs xId sumId ctorId rest (sid :: preRev) fdupsRev
               else NoUnpack

findUnpackCandidate : LayoutTable -> FnEmitCtx -> List UOpId -> Maybe (UOpId, CtorLayout, UnpackPlan)
findUnpackCandidate _ _ [] = Nothing
findUnpackCandidate tbl fs stmts@(s0 :: _) =
  let firstField =
        case asFieldNode fs.nodeById s0 of
          Just info => Just info
          Nothing   =>
            case nmLookup s0 fs.nodeById of
              Just nd =>
                case (nd.op, nd.src) of
                  (OpDup, [v]) => asFieldNode fs.nodeById v
                  _            => Nothing
              Nothing => Nothing
  in case firstField of
       Nothing => Nothing
       Just (xId, sumId, ctorId, _, _) =>
         case findSum sumId tbl of
           Nothing => Nothing
           Just si =>
             case findCtor ctorId si of
               Nothing => Nothing
               Just cl =>
                 if ctorIsAtom cl || si.maxCellBytes == 0 || ctorTotalBytes cl < 8 then Nothing
                 else case scanFusedUnpack fs xId sumId ctorId stmts [] [] of
                   NoUnpack => Nothing
                   plan     => Just (xId, cl, plan)

repeatDup : OpsCallbacks -> Nat -> LlvmVal -> Ty -> EmitM ()
repeatDup _   Z     _ _ = pure ()
repeatDup ops (S k) v t = ops.emitDup v t >> repeatDup ops k v t

emitExitVal : ReturnMode -> Maybe (String, Maybe LlvmVal) -> LlvmVal -> EmitM ()
emitExitVal RetFn _ rv = emitRet rv
emitExitVal RetInline Nothing rv = emitRet rv
emitExitVal RetInline (Just (exitBlk, mPhi)) rv = do
  cur <- getCurBlock
  case mPhi of
    Just phi => addPhiIncoming exitBlk phi rv cur
    Nothing  => pure ()
  emitBr exitBlk

-- Build non-inline region BFS tree order bounded structurally by `fg.regions`.
bfsRegionOrder : List RegionNode -> RegionId -> List RegionId
bfsRegionOrder allRgns rootRgn =
  let childMap = foldl addChild nmEmpty allRgns
  in reverse (go allRgns childMap [rootRgn] [])
  where
    addChild : NatMap (List RegionId) -> RegionNode -> NatMap (List RegionId)
    addChild m rn =
      case rn.parent of
        Just p =>
          if isInlineSubRegionKind rn.kind then m
          else nmInsert p (fromMaybe [] (nmLookup p m) ++ [rn.rgnId]) m
        Nothing => m

    go : List RegionNode -> NatMap (List RegionId) -> List RegionId -> List RegionId -> List RegionId
    go []          _  _         acc = acc
    go (_ :: step) _  []        acc = acc
    go (_ :: step) cm (r :: qs) acc =
      go step cm (qs ++ fromMaybe [] (nmLookup r cm)) (r :: acc)

wirePhiArgs : List (LlvmVal, String) -> List LlvmVal -> String -> EmitM ()
wirePhiArgs [] [] _ = pure ()
wirePhiArgs ((phi, blk) :: ps) (v :: vs) predLbl = do
  addPhiIncoming blk phi v predLbl
  wirePhiArgs ps vs predLbl
wirePhiArgs _ _ _ = emitFail "OpJump arg count mismatch"

mutual
  emitNodeWith : List RegionNode -> OpsCallbacks -> FnEmitCtx -> UOpId ->
                 ReturnMode -> Maybe (String, Maybe LlvmVal) -> EmitM FnEmitCtx
  emitNodeWith remRgns ops fs uid retMode inlineExit = do
    nd <- case nmLookup uid fs.nodeById of
            Just n  => pure n
            Nothing => emitFail ("missing UOpNode v" ++ show uid)
    if opRole nd.op == RolePure
      then case nmLookup uid fs.vals of
        Just _  => pure fs
        Nothing => do
          (v, fs1) <- materializeVal ops fs uid
          pure ({ vals := nmInsert uid v fs1.vals } fs1)
      else do
      (srcs, fs1) <- materializeSrcs ops fs nd
      let bindVal : LlvmVal -> FnEmitCtx -> EmitM FnEmitCtx
          bindVal v ctx = pure ({ vals := nmInsert uid v ctx.vals } ctx)
          lowerSub : LowerRegionFn
          lowerSub = case remRgns of
                       []         => \_, _, _, _ => emitFail "nested inline region depth exceeded region count"
                       (_ :: r')  => lowerRegionTreeWith r' ops
      case nd.op of
        OpParam => pure fs1
        OpJoin  => bindVal valUnit fs1
        OpLoop  => bindVal valUnit fs1
        OpJump  => do
          let dstRgn = case nd.arg of ArgJump r => r; _ => 0
          dstBlk <- case nmLookup dstRgn fs1.rgnEntryBlk of
                      Just b  => pure b
                      Nothing => emitFail "OpJump targets unknown region"
          cur <- getCurBlock
          case nmLookup dstRgn fs1.rgnPhis of
            Just phis => wirePhiArgs phis srcs cur
            Nothing   => pure ()
          emitBr dstBlk
          pure fs1
        OpSwitch => do
          let (arms, defRgn) = case nd.arg of ArgSwitch as d => (as, d); _ => ([], 0)
          defBlk <- case nmLookup defRgn fs1.rgnEntryBlk of
                      Just b  => pure b
                      Nothing => emitFail "OpSwitch missing default region"
          scrut <- case srcs of
                     (s0 :: _) => pure s0
                     []        => emitFail "OpSwitch missing scrutinee"
          armPairs <- traverse (\(k, tgtR) =>
                                  case nmLookup tgtR fs1.rgnEntryBlk of
                                    Just b  => pure (maskIntConstVal scrut.ty k, b)
                                    Nothing => emitFail "OpSwitch missing arm region")
                               arms
          emitSwitch scrut defBlk armPairs
          pure fs1
        OpReturn => do
          let rv = case srcs of (s0 :: _) => s0; [] => valUnit
          emitExitVal retMode inlineExit rv
          pure fs1
        OpCall => do
          (calleeSym, calleeCC, calleeRetTy) <- resolveCallee nd.arg
          res <- emitCallWith "" calleeCC calleeRetTy calleeSym srcs
          bindVal res fs1
        OpTailCall => do
          (calleeSym, calleeCC, calleeRetTy) <- resolveCallee nd.arg
          let canMust = hasFlag nd.flags nfMustTail
                     && retMode == RetFn
                     && fs1.usesTailCC
                     && calleeCC == "tailcc"
                     && calleeRetTy == fs1.retLlvmTy
              tPrefix = if canMust then "musttail" else "tail"
          res <- emitCallWith tPrefix calleeCC calleeRetTy calleeSym srcs
          emitExitVal retMode inlineExit res
          pure fs1
        OpGuard => do
          v <- emitGuard fs1 nd srcs
          bindVal v fs1
        OpCrash => do
          let (cc, loc) = case nd.arg of ArgCrash c l => (c, l); _ => (CrashNoClauseMatched, MkLoc "" 0 0)
          emitCrashCall fs1 cc loc srcs
          emitUnreachable
          pure fs1
        OpUnreachable => emitUnreachable >> pure fs1
        OpWait => do
          let (resRgn, canRgn) = case nd.arg of ArgWait r c => (r, c); _ => (0, 0)
          resBlk <- case nmLookup resRgn fs1.rgnEntryBlk of
                      Just b  => pure b
                      Nothing => emitFail "OpWait missing resume region"
          canBlk <- case nmLookup canRgn fs1.rgnEntryBlk of
                      Just b  => pure b
                      Nothing => emitFail "OpWait missing cancel region"
          s0 <- case srcs of (v0 :: _) => pure v0; [] => emitFail "OpWait missing handle"
          awSym  <- declRtSimple "idris_rt_shard_await" LLPtr [llI64] Nothing False False False
          resPtr <- emitCall LLPtr awSym [s0]
          case nmLookup resRgn fs1.rgnPhis of
            Just ((phi, phiBlk) :: _) => do
              inV <- if phi.ty == LLPtr then pure resPtr else emitLoadAt phi.ty resPtr 0 0
              cur <- getCurBlock
              addPhiIncoming phiBlk phi inV cur
            _ => pure ()
          ne <- emitICmp "ne" resPtr valNullPtr
          emitCondBr ne resBlk canBlk
          pure fs1
        OpCon => do
          v <- ops.emitCon nd srcs
          bindVal v fs1
        OpLambda => emitFail "EmitLLVM requires Defunc pass before OpLambda/OpApply"
        OpApply  => emitFail "EmitLLVM requires Defunc pass before OpLambda/OpApply"
        OpMemoDelay => do
          v <- emitMemoDelay ops lowerSub fs1 nd srcs
          bindVal v fs1
        OpMemoForce => do
          s0 <- case srcs of (v0 :: _) => pure v0; [] => emitFail "OpMemoForce missing thunk"
          v  <- emitMemoForce ops emitCrashCall fs1 nd s0
          bindVal v fs1
        OpArrayBuild => do
          (v, fs2) <- emitArrayBuild lowerSub fs1 nd srcs
          bindVal v fs2
        OpRange => do
          s0  <- case srcs of (v0 :: _) => pure v0; [] => emitFail "OpRange missing extent"
          fs2 <- emitRange lowerSub fs1 nd s0
          bindVal valUnit fs2
        OpReduce =>
          case srcs of
            (s0 :: s1 :: _) => do
              (v, fs2) <- emitReduce ops lowerSub fs1 nd s0 s1
              bindVal v fs2
            _ => emitFail "OpReduce requires extent and init"
        OpBarrier => do
          emitRawInst "fence seq_cst"
          bindVal valUnit fs1
        OpAlloc => do
          s0 <- case srcs of (v0 :: _) => pure v0; [] => emitFail "OpAlloc missing count"
          v  <- ops.emitAlloc fs1 nd s0
          bindVal v fs1
        OpLoad => do
          v <- ops.emitLoad fs1 nd srcs
          bindVal v fs1
        OpStore => do
          ops.emitStore fs1 nd srcs
          bindVal valUnit fs1
        OpExchange => do
          v <- ops.emitExchange fs1 nd srcs
          bindVal v fs1
        OpSwap => do
          ops.emitSwap fs1 nd srcs
          bindVal valUnit fs1
        OpArrayUpdate => do
          fs2 <- emitArrayUpdate lowerSub fs1 nd srcs
          bindVal valUnit fs2
        OpStrConcat => do
          v <- emitStrConcat srcs
          bindVal v fs1
        OpStrWrite => do
          v <- emitStrWrite fs1 nd srcs
          bindVal v fs1
        OpDup => do
          (s0, t0) <- firstSrcWithTy fs1 nd srcs
          ops.emitDup s0 t0
          bindVal valUnit fs1
        OpDrop => do
          (s0, t0) <- firstSrcWithTy fs1 nd srcs
          let dk = case nd.arg of ArgDrop d => d; _ => DropFull
          ops.emitDropOfTy s0 t0 dk
          bindVal valUnit fs1
        OpIsUnique => do
          (s0, t0) <- firstSrcWithTy fs1 nd srcs
          v <- ops.emitIsUnique s0 t0
          bindVal v fs1
        OpReset => do
          (s0, t0) <- firstSrcWithTy fs1 nd srcs
          v <- ops.emitReset s0 t0
          bindVal v fs1
        OpReuse => do
          v <- ops.emitReuse nd srcs
          bindVal v fs1
        OpHole => do
          v <- ops.emitHole fs1 nd srcs
          bindVal v fs1
        OpFrameOp => do
          v <- ops.emitFrameOp nd srcs
          bindVal v fs1
        OpExtCall => do
          v <- emitExtCall nd srcs
          bindVal v fs1
        _ => emitFail ("unhandled Op in EmitLLVM: " ++ show nd.op)

  resolveCallee : ArgPayload -> EmitM (String, String, LlvmTy)
  resolveCallee (ArgCall idx nm) = do
    st <- getState
    let resolvedName = if nm /= "" then nm else fromMaybe "" (nmLookup idx st.fnNameByIdx)
    if resolvedName == ""
      then emitFail ("call unknown callee idx " ++ show idx)
      else case smLookup resolvedName st.fnRetTyByName of
      Nothing  => emitFail ("call unknown callee '" ++ resolvedName ++ "'")
      Just rty =>
        let cc = if fromMaybe False (smLookup resolvedName st.fnTailCCByName) then "tailcc" else ""
        in pure (llvmGlobalName resolvedName, cc, rty)
  resolveCallee _ = emitFail "call node missing ArgCall payload"

  firstSrcWithTy : FnEmitCtx -> UOpNode -> List LlvmVal -> EmitM (LlvmVal, Ty)
  firstSrcWithTy fs nd srcs =
    case (nd.src, srcs) of
      (id0 :: _, v0 :: _) =>
        case nmLookup id0 fs.nodeById of
          Just n0 => pure (v0, n0.ty)
          Nothing => emitFail ("missing source node v" ++ show id0)
      _ => emitFail ("op " ++ show nd.op ++ " requires source operand")

  emitStmtsList : List RegionNode -> OpsCallbacks -> FnEmitCtx -> List UOpId -> List UOpId ->
                  ReturnMode -> Maybe (String, Maybe LlvmVal) -> EmitM FnEmitCtx
  emitStmtsList _ _ fs [] _ _ _ = pure fs
  emitStmtsList _ _ fs _ [] _ _ = pure fs
  emitStmtsList remRgns ops fs (_ :: step') stmts@(sid :: rest) retMode inlineExit = do
    st <- getState
    case findUnpackCandidate st.layouts fs stmts of
      Just (xId, cl, MkUnpackPlan preStmts fdups endUid isReset tailStmts) => do
        fs1 <- emitPlainStmts remRgns ops fs preStmts retMode inlineExit
        (xVal, fs2) <- materializeVal ops fs1 xId
        (fVals, fs3) <- matFieldDups ops fs2 fdups []
        let (dupCnt, repVal) = foldl (\acc, (fd, v) => (nmAdd fd.logicalIdx 1 (fst acc), nmInsert fd.logicalIdx v (snd acc)))
                                     (nmEmpty, nmEmpty) fVals
            onUniq : EmitM ()
            onUniq = do
              traverse_ (\slot =>
                when (isManagedTy slot.ty) $ do
                  let cnt = fromMaybe 0 (nmLookup slot.logicalIdx dupCnt)
                  if cnt > 1
                    then case nmLookup slot.logicalIdx repVal of
                           Just rv => repeatDup ops (minus cnt 1) rv slot.ty
                           Nothing => pure ()
                    else if cnt == 0
                      then do
                        let skipUnboxed = case slot.ty of
                              TSum sId => maybe False (\fsi => fsi.maxCellBytes == 0) (findSum sId st.layouts)
                              _        => False
                        when (not skipUnboxed) $ do
                          fv <- emitLoadDecorated (lowerTy st.layouts slot.ty) xVal slot.byteOffset
                                  (maxOf (alignBytes slot.align) 1) slot.ty True False
                          ops.emitDropOfTy fv slot.ty DropFull
                      else pure ()) (ctorFields cl)
              when (not isReset) (emitFreeSized xVal (ctorTotalBytes cl))
            onShared : EmitM ()
            onShared = do
              traverse_ (\(fd, v) =>
                case nmLookup fd.fieldId fs3.nodeById of
                  Just fn => ops.emitDup v fn.ty
                  Nothing => pure ()) fVals
              ops.emitUnshareFast xVal
        isUniq <- ops.emitIsUniqueFast xVal
        fs4 <- if isReset
                 then do
                   tok <- emitIfElseValue isUniq "unpk" (onUniq >> pure xVal) (onShared >> pure valNullPtr)
                   pure ({ vals := nmInsert endUid tok fs3.vals } fs3)
                 else do
                   emitIfElse isUniq "unpk" onUniq onShared
                   pure ({ vals := nmInsert endUid valUnit fs3.vals } fs3)
        let fs5 = foldl (\c, fd => { vals := nmInsert fd.dupId valUnit c.vals } c) fs4 fdups
        emitStmtsList remRgns ops fs5 step' tailStmts retMode inlineExit
      _ => do
        fs1 <- emitNodeWith remRgns ops fs sid retMode inlineExit
        emitStmtsList remRgns ops fs1 step' rest retMode inlineExit

  emitPlainStmts : List RegionNode -> OpsCallbacks -> FnEmitCtx -> List UOpId ->
                   ReturnMode -> Maybe (String, Maybe LlvmVal) -> EmitM FnEmitCtx
  emitPlainStmts _ _ fs [] _ _ = pure fs
  emitPlainStmts remRgns ops fs (s :: ss) retMode inlineExit = do
    fs1 <- emitNodeWith remRgns ops fs s retMode inlineExit
    emitPlainStmts remRgns ops fs1 ss retMode inlineExit

  matFieldDups : OpsCallbacks -> FnEmitCtx -> List FieldDupInfo -> List (FieldDupInfo, LlvmVal) ->
                 EmitM (List (FieldDupInfo, LlvmVal), FnEmitCtx)
  matFieldDups _ fs [] acc = pure (reverse acc, fs)
  matFieldDups ops fs (fd :: rest) acc = do
    (v, fs1) <- materializeVal ops fs fd.fieldId
    matFieldDups ops fs1 rest ((fd, v) :: acc)

  setupRegionBlocks : LayoutTable -> FnEmitCtx -> RegionId -> ReturnMode ->
                      List RegionId -> EmitM FnEmitCtx
  setupRegionBlocks _ fs _ _ [] = pure fs
  setupRegionBlocks tbl fs treeRoot retMode (rid :: rest) = do
    rn <- case nmLookup rid fs.rgnById of
            Just r  => pure r
            Nothing => emitFail ("missing region r" ++ show rid)
    let isInlineRoot = rid == treeRoot && retMode == RetInline
    blkLbl <- case (isInlineRoot, nmLookup rid fs.rgnEntryBlk) of
                (True, Just existing) => pure existing
                _                     =>
                  if rid == fs.fg.root && retMode == RetFn
                    then pure "entry"
                    else freshLabel ("r" ++ show rid)
    let fs1 = { rgnEntryBlk := nmInsert rid blkLbl fs.rgnEntryBlk } fs
    fs2 <- if rid == fs.fg.root && retMode == RetFn
             then do
               let vals1 = bindFnParams tbl 0 rn.params fs1.vals
               pure ({ vals := vals1 } fs1)
             else if not isInlineRoot
               then do
                 setCurBlock blkLbl
                 (phis, vals1) <- createRegionPhis tbl blkLbl rn.params fs1.nodeById fs1.vals []
                 pure ({ vals := vals1, rgnPhis := nmInsert rid phis fs1.rgnPhis } fs1)
               else pure fs1
    setupRegionBlocks tbl fs2 treeRoot retMode rest
    where
      bindFnParams : LayoutTable -> Nat -> List UOpId -> NatMap LlvmVal -> NatMap LlvmVal
      bindFnParams _ _ [] vm = vm
      bindFnParams t i (pid :: ps) vm =
        case nmLookup pid fs.nodeById of
          Just pn => bindFnParams t (S i) ps (nmInsert pid (MkLlvmVal (lowerTy t pn.ty) ("%arg" ++ show i)) vm)
          Nothing => bindFnParams t (S i) ps vm

      createRegionPhis : LayoutTable -> String -> List UOpId -> NatMap UOpNode ->
                         NatMap LlvmVal -> List (LlvmVal, String) ->
                         EmitM (List (LlvmVal, String), NatMap LlvmVal)
      createRegionPhis _ _ [] _ vm acc = pure (reverse acc, vm)
      createRegionPhis t blk (pid :: ps) nmap vm acc =
        case nmLookup pid nmap of
          Nothing => emitFail ("missing region param v" ++ show pid)
          Just pn => do
            phi <- createPhiIn blk (lowerTy t pn.ty) ("v" ++ show pid)
            createRegionPhis t blk ps nmap (nmInsert pid phi vm) ((phi, blk) :: acc)

  emitRegionBodies : List RegionNode -> OpsCallbacks -> FnEmitCtx -> List RegionId ->
                     ReturnMode -> Maybe (String, Maybe LlvmVal) -> EmitM FnEmitCtx
  emitRegionBodies _ _ fs [] _ _ = pure fs
  emitRegionBodies remRgns ops fs (rid :: rest) retMode inlineExit = do
    rn  <- case nmLookup rid fs.rgnById of
             Just r  => pure r
             Nothing => emitFail ("missing region r" ++ show rid)
    blk <- case nmLookup rid fs.rgnEntryBlk of
             Just b  => pure b
             Nothing => emitFail ("missing block for region r" ++ show rid)
    setCurBlock blk
    fs1 <- emitStmtsList remRgns ops fs rn.stmts rn.stmts retMode inlineExit
    let pures = fromMaybe [] (nmLookup rid fs1.pureByRegion)
    fs2 <- matPureNodes ops fs1 pures
    fs3 <- case nmLookup rn.term fs2.nodeById of
             Just _  => emitNodeWith remRgns ops fs2 rn.term retMode inlineExit
             Nothing => do
               hasT <- curBlockHasTerm
               when (not hasT) emitUnreachable
               pure fs2
    emitRegionBodies remRgns ops fs3 rest retMode inlineExit

  matPureNodes : OpsCallbacks -> FnEmitCtx -> List UOpId -> EmitM FnEmitCtx
  matPureNodes _ fs [] = pure fs
  matPureNodes ops fs (pid :: ps) = do
    (_, fs1) <- materializeVal ops fs pid
    matPureNodes ops fs1 ps

  lowerRegionTreeWith : List RegionNode -> OpsCallbacks -> FnEmitCtx -> RegionId ->
                        ReturnMode -> Maybe (String, Maybe LlvmVal) -> EmitM FnEmitCtx
  lowerRegionTreeWith remRgns ops fs treeRoot retMode inlineExit = do
    when (isNothing (nmLookup treeRoot fs.rgnById))
      (emitFail ("missing region r" ++ show treeRoot))
    st <- getState
    let order = bfsRegionOrder fs.fg.regions treeRoot
    fs1 <- setupRegionBlocks st.layouts fs treeRoot retMode order
    emitRegionBodies remRgns ops fs1 order retMode inlineExit

public export
lowerRegionTree : OpsCallbacks -> LowerRegionFn
lowerRegionTree ops fs treeRoot retMode inlineExit =
  lowerRegionTreeWith fs.fg.regions ops fs treeRoot retMode inlineExit

||| Lower a complete `FnGraph` into the active `FnBuild` (called by `UOp.Emit.LLVM.Module`).
public export
emitFunctionBody : OpsCallbacks -> FnGraph -> Bool -> LlvmTy -> EmitM ()
emitFunctionBody ops fg usesTail retLlvmTy = do
  let nodeById = nmFromList (map (\n => (n.nodeId, n)) fg.nodes)
      rgnById  = nmFromList (map (\r => (r.rgnId, r)) fg.regions)
      stmtSet  = foldl (\s, rn => foldl (\s1, sid => nsInsert sid s1) s rn.stmts) nsEmpty fg.regions
      pureByR  = foldl (\m, nd =>
                          if opRole nd.op == RolePure && not (nsMember nd.nodeId stmtSet)
                            then nmInsert nd.home (fromMaybe [] (nmLookup nd.home m) ++ [nd.nodeId]) m
                            else m)
                       nmEmpty fg.nodes
      fs0      = MkFnEmitCtx fg fg.fnName usesTail retLlvmTy nodeById rgnById nmEmpty nmEmpty nmEmpty pureByR
  ignore (lowerRegionTreeWith fg.regions ops fs0 fg.root RetFn Nothing)
