-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Function and structured region lowering, iterative pure-value materialization,
||| fused unique/shared unpack optimization, exhaustive direct 45-op dispatch,
||| `tailcc` + `musttail` call lowering, `OpGuard`, and demangled crash diagnostics.
module UOp.Emit.LLVM.Control

import Data.Bits
import Data.List
import Data.Maybe
import Data.String
import UOp.Arena
import UOp.Bits
import UOp.Emit.Analysis
import UOp.Emit.LLVM.Types
import UOp.Emit.LLVM.Constants
import UOp.Emit.LLVM.RcFast
import UOp.Emit.LLVM.Drop
import UOp.Emit.LLVM.ScalarOps
import UOp.Emit.LLVM.CellOps
import UOp.Emit.LLVM.MemoStr
import UOp.Emit.LLVM.Loops
import UOp.ExtSym
import UOp.Op
import UOp.Pass.DropSpec
import UOp.Pass.Layout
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
    findLastTag : List Char -> List Char -> Maybe (List Char)
    findLastTag [] _ = Nothing
    findLastTag ('f' :: '_' :: '_' :: rest) digits =
      if not (isNil digits) && all isAsciiDigitC digits then Just rest else Nothing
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
  let cCode = ci32 (cast (crashCauseCode cause))
  case (cause, srcs) of
    (CrashUserMessage, s0 :: _) => do
      sym <- declRt "idris_rt_crash_message_at" lVoid [lPtr, lPtr, lPtr] EffDefault True True False
      _   <- emitCall CCC lVoid sym [s0, fnTxt, plTxt]
      pure ()
    (CrashExitStatusOutOfRange, s0 :: _) => do
      op64 <- if s0.ty == lI64 then pure s0 else emitCastInst "sext" s0 lI64
      sym  <- declRt "idris_rt_crash_operand_at" lVoid [lI32, lI64, lPtr, lPtr] EffDefault True True False
      _    <- emitCall CCC lVoid sym [cCode, op64, fnTxt, plTxt]
      pure ()
    _ => do
      sym <- declRt "idris_rt_crash_at" lVoid [lI32, lPtr, lPtr] EffDefault True True False
      _   <- emitCall CCC lVoid sym [cCode, fnTxt, plTxt]
      pure ()

-- 2. Fuel-Free Pure Operand Materialization (bounded structurally by fg.nodes)

materializeGo : List UOpNode -> FnState -> UOpId -> EmitM (LlvmVal, FnState)
materializeListGo : List UOpNode -> FnState -> List UOpId -> EmitM (List LlvmVal, FnState)

materializeGo bound fs uid =
  case nmLookup uid fs.vals of
    Just v  => pure (v, fs)
    Nothing =>
      case nmLookup uid fs.nodeMap of
        Nothing => failEmit ("missing UOpId v" ++ show uid)
        Just nd =>
          case bound of
            []        => failEmit ("cyclic pure operand DAG at v" ++ show uid)
            (_ :: b') => do
              (srcVals, fs1) <- materializeListGo b' fs nd.src
              val            <- emitPureNodeWith emitExtCall fs1 nd srcVals
              pure (val, { vals := nmInsert uid val fs1.vals } fs1)

materializeListGo _ fs [] = pure ([], fs)
materializeListGo bound fs (s :: ss) = do
  (v, fs1)  <- materializeGo bound fs s
  (vs, fs2) <- materializeListGo bound fs1 ss
  pure (v :: vs, fs2)

public export
materializeVal : FnState -> UOpId -> EmitM (LlvmVal, FnState)
materializeVal fs uid = materializeGo fs.fg.nodes fs uid

public export
materializeSrcs : FnState -> UOpNode -> EmitM (List LlvmVal, FnState)
materializeSrcs fs nd = materializeListGo fs.fg.nodes fs nd.src

-- 3. OpGuard Emission (all 8 GuardKinds returning witnessed srcs[0])

emitGuard : FnState -> UOpNode -> List LlvmVal -> EmitM LlvmVal
emitGuard fs nd srcs = do
  let (gk, cc, loc) = case nd.arg of
        ArgGuard g c l => (g, c, l)
        _              => (GuardNonZero, CrashPremiseFalse, MkLoc "" 0 0)
  s0 <- case srcs of
          (v0 :: _) => pure v0
          []        => failEmit "OpGuard requires at least one operand"
  cond   <- buildGuardCond gk srcs
  failBB <- mkBB "guard.fail"
  okBB   <- mkBB "guard.ok"
  emitCondBr cond okBB failBB
  setInsertPoint failBB
  emitCrashCall fs cc loc srcs
  emitUnreachable
  setInsertPoint okBB
  pure s0
  where
    buildGuardCond : GuardKind -> List LlvmVal -> EmitM LlvmVal
    buildGuardCond GuardNonZero (v0 :: _) =
      emitICmp "ne" v0 (mkConstInt (fromMaybe 64 (llvmIntBits v0.ty)) 0)
    buildGuardCond GuardInBounds (v0 :: v1 :: _) = emitICmp "ult" v0 v1
    buildGuardCond GuardInRange (v0 :: v1 :: v2 :: _) = do
      let z = ci64 0
      c0  <- emitICmp "sge" v0 z
      c1  <- emitICmp "sge" v1 z
      a0  <- emitBinOp "and" c0 c1
      c2  <- emitICmp "sle" v0 v2
      rem <- emitBinOp "sub" v2 v0
      c3  <- emitICmp "sle" v1 rem
      a1  <- emitBinOp "and" c2 c3
      emitBinOp "and" a0 a1
    buildGuardCond GuardNonEmpty (v0 :: _) = do
      lenSym <- rtStrBytesLen
      len    <- emitCall CCC lI64 lenSym [v0]
      emitICmp "ne" len (ci64 0)
    buildGuardCond GuardFinite (v0 :: _) = do
      let inf = mkConstInt 64 9218868437227405312 -- 0x7FF0000000000000
      bits   <- emitCastInst "bitcast" v0 lI64
      masked <- emitBinOp "and" bits inf
      emitICmp "ne" masked inf
    buildGuardCond GuardFitsByte (v0 :: _) =
      let bw = fromMaybe 64 (llvmIntBits v0.ty)
      in if bw <= 8 then pure (boolVal True)
         else emitICmp "ult" v0 (mkConstInt bw 256)
    buildGuardCond GuardHoldsString (v0 :: _) =
      if v0.ty == lI64 then do
        sym <- declRt "idris_rt_handle_holds_string" lI1 [lI64] EffReadOnly False False False
        emitCall CCC lI1 sym [v0]
      else pure (boolVal True)
    buildGuardCond GuardDistinctBuf (v0 :: v1 :: _) = emitICmp "ne" v0 v1
    buildGuardCond _ _ = pure (boolVal True)

-- 4. Exhaustive 45-Op Direct Dispatch, Fused Unpack & Region-Tree Lowering

record FieldDupInfo where
  constructor MkFieldDupInfo
  dupId      : UOpId
  logicalIdx : Nat
  fieldId    : UOpId

asFieldNode : NatMap UOpNode -> UOpId -> Maybe (UOpId, Nat, Nat, Nat, Ty)
asFieldNode nmap uid =
  case nmLookup uid nmap of
    Just nd => case (nd.op, nd.src, nd.arg) of
      (OpField, [xId], ArgField sid cid fidx) => Just (xId, sid, cid, fidx, nd.ty)
      _ => Nothing
    Nothing => Nothing

data UnpackPlan
  = NoUnpack
  | MkUnpackPlan (List UOpId) (List FieldDupInfo) UOpId Bool (List UOpId)

scanFusedUnpack : FnState -> UOpId -> Nat -> Nat -> List UOpId ->
                  List UOpId -> List FieldDupInfo -> UnpackPlan
scanFusedUnpack _ _ _ _ [] _ _ = NoUnpack
scanFusedUnpack fs xId sumId ctorId (sid :: rest) preRev fdupsRev =
  case nmLookup sid fs.nodeMap of
    Nothing => NoUnpack
    Just nd =>
      let isEndReset = nd.op == OpReset && not (hasNodeFlag nd.flags nfShallowReset) && nd.src == [xId]
          isEndDrop  = nd.op == OpDrop && nd.arg == ArgDrop DropFull && nd.src == [xId]
      in if isEndReset || isEndDrop then
           if isNil fdupsRev then NoUnpack
           else MkUnpackPlan (reverse preRev) (reverse fdupsRev) sid isEndReset rest
         else case (nd.op, nd.src) of
           (OpDup, [v]) =>
             if v == xId then NoUnpack
             else case asFieldNode fs.nodeMap v of
               Just (vx, vs, vc, vf, vty) =>
                 if vx == xId && vs == sumId && vc == ctorId && isManagedTy vty
                   then scanFusedUnpack fs xId sumId ctorId rest preRev (MkFieldDupInfo sid vf v :: fdupsRev)
                   else scanFusedUnpack fs xId sumId ctorId rest (sid :: preRev) fdupsRev
               Nothing => scanFusedUnpack fs xId sumId ctorId rest (sid :: preRev) fdupsRev
           _ =>
             if opRole nd.op == RolePure || nd.op == OpCon
               then scanFusedUnpack fs xId sumId ctorId rest (sid :: preRev) fdupsRev
               else NoUnpack

findUnpackCandidate : LayoutTable -> FnState -> List UOpId -> Maybe (UOpId, CtorLayout, UnpackPlan)
findUnpackCandidate _ _ [] = Nothing
findUnpackCandidate tbl fs stmts@(s0 :: _) =
  let firstField =
        case asFieldNode fs.nodeMap s0 of
          Just info => Just info
          Nothing   =>
            case nmLookup s0 fs.nodeMap of
              Just nd => case (nd.op, nd.src) of
                (OpDup, [v]) => asFieldNode fs.nodeMap v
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

repeatDup : Nat -> LlvmVal -> Ty -> EmitM ()
repeatDup Z     _ _ = pure ()
repeatDup (S k) v t = emitDup v t >> repeatDup k v t

emitExitVal : ReturnMode -> Maybe (BlockId, Maybe PhiId) -> LlvmVal -> EmitM ()
emitExitVal RMFnReturn   _       rv = emitRet rv
emitExitVal RMInlineExit Nothing rv = emitRet rv
emitExitVal RMInlineExit (Just (exitBB, mPhi)) rv = do
  cur <- getInsertBlock
  case mPhi of
    Just pid => addPhiIncoming pid rv cur
    Nothing  => pure ()
  emitBr exitBB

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

wirePhiArgs : List PhiId -> List LlvmVal -> BlockId -> EmitM ()
wirePhiArgs [] [] _ = pure ()
wirePhiArgs (pid :: ps) (v :: vs) predBB = do
  addPhiIncoming pid v predBB
  wirePhiArgs ps vs predBB
wirePhiArgs _ _ _ = failEmit "OpJump arg count mismatch"

resolveCallee : ArgPayload -> EmitM (String, CallConv, LlvmTy)
resolveCallee (ArgCall idx nm) = do
  st <- getState
  let resolvedName = if nm /= "" then nm else fromMaybe "" (nmLookup idx st.fnNameByIdx)
  if resolvedName == ""
    then failEmit ("call unknown callee idx " ++ show idx)
    else case smLookup resolvedName st.fnRetTyByName of
      Nothing  => failEmit ("call unknown callee '" ++ resolvedName ++ "'")
      Just rty =>
        let cc = fromMaybe CCC (smLookup resolvedName st.fnCCByName)
        in pure (resolvedName, cc, rty)
resolveCallee _ = failEmit "call node missing ArgCall payload"

firstSrcWithTy : FnState -> UOpNode -> List LlvmVal -> EmitM (LlvmVal, Ty)
firstSrcWithTy fs nd srcs =
  case (nd.src, srcs) of
    (id0 :: _, v0 :: _) =>
      case nmLookup id0 fs.nodeMap of
        Just n0 => pure (v0, n0.ty)
        Nothing => failEmit ("missing source node v" ++ show id0)
    _ => failEmit ("op " ++ show nd.op ++ " requires source operand")

mutual
  emitNodeWith : List RegionNode -> FnState -> UOpId ->
                 ReturnMode -> Maybe (BlockId, Maybe PhiId) -> EmitM FnState
  emitNodeWith remRgns fs uid retMode inlineExit = do
    nd <- case nmLookup uid fs.nodeMap of
            Just n  => pure n
            Nothing => failEmit ("missing UOpNode v" ++ show uid)
    if opRole nd.op == RolePure
      then case nmLookup uid fs.vals of
        Just _  => pure fs
        Nothing => do
          (v, fs1) <- materializeVal fs uid
          pure ({ vals := nmInsert uid v fs1.vals } fs1)
      else do
        (srcs, fs1) <- materializeSrcs fs nd
        let bindVal : LlvmVal -> FnState -> EmitM FnState
            bindVal v ctx = pure ({ vals := nmInsert uid v ctx.vals } ctx)
            lowerSub : LowerRegionFn
            lowerSub = case remRgns of
                         []        => \_, _, _, _ => failEmit "nested inline region depth exceeded region count"
                         (_ :: r') => lowerRegionTreeWith r'
        case nd.op of
          OpParam => pure fs1
          OpJoin  => bindVal unitVal fs1
          OpLoop  => bindVal unitVal fs1
          OpJump  => do
            let dstRgn = case nd.arg of ArgJump r => r; _ => 0
            dstBB <- case nmLookup dstRgn fs1.rgnEntryBB of
                       Just b  => pure b
                       Nothing => failEmit "OpJump targets unknown region"
            cur <- getInsertBlock
            case nmLookup dstRgn fs1.rgnPhis of
              Just phis => wirePhiArgs phis srcs cur
              Nothing   => pure ()
            emitBr dstBB
            pure fs1
          OpSwitch => do
            let (arms, defRgn) = case nd.arg of ArgSwitch as d => (as, d); _ => ([], 0)
            defBB <- case nmLookup defRgn fs1.rgnEntryBB of
                       Just b  => pure b
                       Nothing => failEmit "OpSwitch missing default region"
            scrut <- case srcs of
                       (s0 :: _) => pure s0
                       []        => failEmit "OpSwitch missing scrutinee"
            let bw = fromMaybe 32 (llvmIntBits scrut.ty)
            armPairs <- foldM (\acc, (k, tgtR) =>
                          case nmLookup tgtR fs1.rgnEntryBB of
                            Just b  => pure (acc ++ [(makeMaskedIntConst bw k, b)])
                            Nothing => failEmit "OpSwitch missing arm region") [] arms
            emitSwitch scrut defBB armPairs
            pure fs1
          OpReturn => do
            let rv = case srcs of (s0 :: _) => s0; [] => unitVal
            emitExitVal retMode inlineExit rv
            pure fs1
          OpCall => do
            (calleeNm, calleeCC, calleeRetTy) <- resolveCallee nd.arg
            res <- emitCall calleeCC calleeRetTy calleeNm srcs
            bindVal res fs1
          OpTailCall => do
            (calleeNm, calleeCC, calleeRetTy) <- resolveCallee nd.arg
            let canMust = hasNodeFlag nd.flags nfMustTail
                       && retMode == RMFnReturn
                       && fs1.fnCC == CCTail
                       && calleeCC == CCTail
                       && calleeRetTy == fs1.fnRetTy
                tPrefix = if canMust then "musttail " else "tail "
            res <- emitCallCore tPrefix calleeCC calleeRetTy (llvmGlobalRef calleeNm) srcs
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
            resBB <- case nmLookup resRgn fs1.rgnEntryBB of
                       Just b  => pure b
                       Nothing => failEmit "OpWait missing resume region"
            canBB <- case nmLookup canRgn fs1.rgnEntryBB of
                       Just b  => pure b
                       Nothing => failEmit "OpWait missing cancel region"
            s0     <- case srcs of (v0 :: _) => pure v0; [] => failEmit "OpWait missing handle"
            awSym  <- declRt "idris_rt_shard_await" lPtr [lI64] EffDefault False False False
            resPtr <- emitCall CCC lPtr awSym [s0]
            case nmLookup resRgn fs1.rgnPhis of
              Just (phiId :: _) => do
                pt  <- getPhiTy phiId
                inV <- if pt == lPtr then pure resPtr else loadAt pt resPtr 0 0
                cur <- getInsertBlock
                addPhiIncoming phiId inV cur
              _ => pure ()
            ne <- emitICmp "ne" resPtr nullPtr
            emitCondBr ne resBB canBB
            pure fs1
          OpCon => do
            v <- emitCon nd srcs
            bindVal v fs1
          OpLambda => failEmit "EmitLLVM requires Defunc pass before OpLambda/OpApply"
          OpApply  => failEmit "EmitLLVM requires Defunc pass before OpLambda/OpApply"
          OpMemoDelay => do
            v <- emitMemoDelay lowerSub fs1 nd srcs
            bindVal v fs1
          OpMemoForce => do
            s0 <- case srcs of (v0 :: _) => pure v0; [] => failEmit "OpMemoForce missing thunk"
            v  <- emitMemoForce emitCrashCall fs1 nd s0
            bindVal v fs1
          OpArrayBuild => do
            v <- emitArrayBuild lowerSub fs1 nd srcs
            bindVal v fs1
          OpRange => do
            s0 <- case srcs of (v0 :: _) => pure v0; [] => failEmit "OpRange missing extent"
            emitRange lowerSub fs1 nd s0
            bindVal unitVal fs1
          OpReduce =>
            case srcs of
              (s0 :: s1 :: _) => do
                v <- emitReduce lowerSub fs1 nd s0 s1
                bindVal v fs1
              _ => failEmit "OpReduce requires extent and init"
          OpBarrier => do
            emitLine "fence seq_cst"
            bindVal unitVal fs1
          OpAlloc => do
            s0 <- case srcs of (v0 :: _) => pure v0; [] => failEmit "OpAlloc missing count"
            v  <- emitAlloc nd s0
            bindVal v fs1
          OpLoad => do
            v <- emitLoad fs1 nd srcs
            bindVal v fs1
          OpStore => do
            emitStore fs1 nd srcs
            bindVal unitVal fs1
          OpExchange => do
            v <- emitExchange fs1 nd srcs
            bindVal v fs1
          OpSwap => do
            emitSwap fs1 nd srcs
            bindVal unitVal fs1
          OpArrayUpdate => do
            emitArrayUpdate lowerSub fs1 nd srcs
            bindVal unitVal fs1
          OpStrConcat => do
            v <- emitStrConcat srcs
            bindVal v fs1
          OpStrWrite => do
            v <- emitStrWrite fs1 nd srcs
            bindVal v fs1
          OpDup => do
            (s0, t0) <- firstSrcWithTy fs1 nd srcs
            emitDup s0 t0
            bindVal unitVal fs1
          OpDrop => do
            (s0, t0) <- firstSrcWithTy fs1 nd srcs
            let dk = case nd.arg of ArgDrop d => d; _ => DropFull
            emitDropOfTy s0 t0 dk
            bindVal unitVal fs1
          OpIsUnique => do
            (s0, t0) <- firstSrcWithTy fs1 nd srcs
            v <- emitIsUnique s0 t0
            bindVal v fs1
          OpReset => do
            (s0, t0) <- firstSrcWithTy fs1 nd srcs
            v <- if hasNodeFlag nd.flags nfShallowReset then pure s0 else emitReset s0 t0
            bindVal v fs1
          OpReuse => do
            v <- emitReuse nd srcs
            bindVal v fs1
          OpHole => do
            v <- emitHole fs1 nd srcs
            bindVal v fs1
          OpFrameOp => do
            v <- emitFrameOp nd srcs
            bindVal v fs1
          OpExtCall => do
            v <- emitExtCall nd srcs
            bindVal v fs1
          _ => failEmit ("unhandled Op in EmitLLVM: " ++ show nd.op)

  emitStmtsList : List RegionNode -> FnState -> List UOpId -> List UOpId ->
                  ReturnMode -> Maybe (BlockId, Maybe PhiId) -> EmitM FnState
  emitStmtsList _ fs [] _ _ _ = pure fs
  emitStmtsList _ fs _ [] _ _ = pure fs
  emitStmtsList remRgns fs (_ :: step') stmts@(sid :: rest) retMode inlineExit = do
    st <- getState
    case findUnpackCandidate st.layouts fs stmts of
      Just (xId, cl, MkUnpackPlan preStmts fdups endUid isReset tailStmts) => do
        fs1 <- emitPlainStmts remRgns fs preStmts retMode inlineExit
        (xVal, fs2) <- materializeVal fs1 xId
        (fVals, fs3) <- matFieldDups fs2 fdups []
        let (dupCnt, repVal) = foldl (\acc, (fd, v) =>
              (nmAdd fd.logicalIdx 1 (Builtin.fst acc), nmInsert fd.logicalIdx v (Builtin.snd acc)))
              (nmEmpty, nmEmpty) fVals
            onUniq : EmitM ()
            onUniq = do
              forEachM (ctorFields cl) (\slot =>
                if isManagedTy slot.ty then do
                  let cnt = fromMaybe 0 (nmLookup slot.logicalIdx dupCnt)
                  if cnt > 1
                    then case nmLookup slot.logicalIdx repVal of
                           Just rv => repeatDup (minus cnt 1) rv slot.ty
                           Nothing => pure ()
                    else if cnt == 0
                      then do
                        let skipUnboxed = case slot.ty of
                              TSum sId => maybe False (\fsi => fsi.maxCellBytes == 0) (findSum sId st.layouts)
                              _        => False
                        if not skipUnboxed
                          then do
                            fv <- loadDecorated (llvmTy st.layouts slot.ty) slot.ty xVal slot.byteOffset
                                    (max (alignBytes slot.align) 1) False True
                            emitDropOfTy fv slot.ty DropFull
                          else pure ()
                      else pure ()
                else pure ())
              if not isReset then emitFreeSized xVal (ctorTotalBytes cl) else pure ()
            onShared : EmitM ()
            onShared = do
              forEachM fVals (\(fd, v) =>
                case nmLookup fd.fieldId fs3.nodeMap of
                  Just fn => emitDup v fn.ty
                  Nothing => pure ())
              emitUnshareFast xVal
        isUniq <- emitIsUniqueFast xVal
        fs4 <- if isReset
                 then do
                   tok <- emitIfElseValue isUniq "unpk" (onUniq >> pure xVal) (onShared >> pure nullPtr)
                   pure ({ vals := nmInsert endUid tok fs3.vals } fs3)
                 else do
                   emitIfElse isUniq "unpk" onUniq onShared
                   pure ({ vals := nmInsert endUid unitVal fs3.vals } fs3)
        let fs5 = foldl (\c, fd => { vals := nmInsert fd.dupId unitVal c.vals } c) fs4 fdups
        emitStmtsList remRgns fs5 step' tailStmts retMode inlineExit
      _ => do
        fs1 <- emitNodeWith remRgns fs sid retMode inlineExit
        emitStmtsList remRgns fs1 step' rest retMode inlineExit

  emitPlainStmts : List RegionNode -> FnState -> List UOpId ->
                   ReturnMode -> Maybe (BlockId, Maybe PhiId) -> EmitM FnState
  emitPlainStmts _ fs [] _ _ = pure fs
  emitPlainStmts remRgns fs (s :: ss) retMode inlineExit = do
    fs1 <- emitNodeWith remRgns fs s retMode inlineExit
    emitPlainStmts remRgns fs1 ss retMode inlineExit

  matFieldDups : FnState -> List FieldDupInfo -> List (FieldDupInfo, LlvmVal) ->
                 EmitM (List (FieldDupInfo, LlvmVal), FnState)
  matFieldDups fs [] acc = pure (reverse acc, fs)
  matFieldDups fs (fd :: rest) acc = do
    (v, fs1) <- materializeVal fs fd.fieldId
    matFieldDups fs1 rest ((fd, v) :: acc)

  setupRegionBlocks : LayoutTable -> FnState -> RegionId -> ReturnMode ->
                      List RegionId -> EmitM FnState
  setupRegionBlocks _ fs _ _ [] = pure fs
  setupRegionBlocks tbl fs treeRoot retMode (rid :: rest) = do
    rn <- case nmLookup rid fs.rgnMap of
            Just r  => pure r
            Nothing => failEmit ("missing region r" ++ show rid)
    let isInlineRoot = rid == treeRoot && retMode == RMInlineExit
    bid <- case (isInlineRoot, nmLookup rid fs.rgnEntryBB) of
             (True, Just existing) => pure existing
             _                     =>
               if rid == fs.fg.root && retMode == RMFnReturn
                 then pure 0
                 else mkBB ("r" ++ show rid)
    let fs1 = { rgnEntryBB := nmInsert rid bid fs.rgnEntryBB } fs
    fs2 <- if rid == fs.fg.root && retMode == RMFnReturn
             then do
               let vals1 = bindFnParams tbl 0 rn.params fs1.vals
               pure ({ vals := vals1 } fs1)
             else if not isInlineRoot
               then do
                 (phis, vals1) <- createRegionPhis tbl bid rn.params fs1.nodeMap fs1.vals []
                 pure ({ vals := vals1, rgnPhis := nmInsert rid phis fs1.rgnPhis } fs1)
               else pure fs1
    setupRegionBlocks tbl fs2 treeRoot retMode rest
    where
      bindFnParams : LayoutTable -> Nat -> List UOpId -> NatMap LlvmVal -> NatMap LlvmVal
      bindFnParams _ _ [] vm = vm
      bindFnParams t i (pid :: ps) vm =
        case nmLookup pid fs.nodeMap of
          Just pn => bindFnParams t (S i) ps (nmInsert pid (mkReg (llvmTy t pn.ty) ("%arg" ++ show i)) vm)
          Nothing => bindFnParams t (S i) ps vm

      createRegionPhis : LayoutTable -> BlockId -> List UOpId -> NatMap UOpNode ->
                         NatMap LlvmVal -> List PhiId ->
                         EmitM (List PhiId, NatMap LlvmVal)
      createRegionPhis _ _ [] _ vm acc = pure (reverse acc, vm)
      createRegionPhis t b (pid :: ps) nmap vm acc =
        case nmLookup pid nmap of
          Nothing => failEmit ("missing region param v" ++ show pid)
          Just pn => do
            (phiId, phiVal) <- createPhiIn b (llvmTy t pn.ty) ("v" ++ show pid)
            createRegionPhis t b ps nmap (nmInsert pid phiVal vm) (phiId :: acc)

  emitRegionBodies : List RegionNode -> FnState -> List RegionId ->
                     ReturnMode -> Maybe (BlockId, Maybe PhiId) -> EmitM FnState
  emitRegionBodies _ fs [] _ _ = pure fs
  emitRegionBodies remRgns fs (rid :: rest) retMode inlineExit = do
    rn  <- case nmLookup rid fs.rgnMap of
             Just r  => pure r
             Nothing => failEmit ("missing region r" ++ show rid)
    bid <- case nmLookup rid fs.rgnEntryBB of
             Just b  => pure b
             Nothing => failEmit ("missing block for region r" ++ show rid)
    setInsertPoint bid
    fs1 <- emitStmtsList remRgns fs rn.stmts rn.stmts retMode inlineExit
    let pures = fromMaybe [] (nmLookup rid fs1.pureByRegion)
    fs2 <- matPureNodes fs1 pures
    fs3 <- case nmLookup rn.term fs2.nodeMap of
             Just _  => emitNodeWith remRgns fs2 rn.term retMode inlineExit
             Nothing => do
               hasT <- hasTerminator
               if not hasT then emitUnreachable else pure ()
               pure fs2
    emitRegionBodies remRgns fs3 rest retMode inlineExit

  matPureNodes : FnState -> List UOpId -> EmitM FnState
  matPureNodes fs [] = pure fs
  matPureNodes fs (pid :: ps) = do
    (_, fs1) <- materializeVal fs pid
    matPureNodes fs1 ps

  lowerRegionTreeWith : List RegionNode -> FnState -> RegionId ->
                        ReturnMode -> Maybe (BlockId, Maybe PhiId) -> EmitM FnState
  lowerRegionTreeWith remRgns fs treeRoot retMode inlineExit = do
    case nmLookup treeRoot fs.rgnMap of
      Nothing => failEmit ("missing region r" ++ show treeRoot)
      Just _  => pure ()
    st <- getState
    let order = bfsRegionOrder fs.fg.regions treeRoot
    fs1 <- setupRegionBlocks st.layouts fs treeRoot retMode order
    emitRegionBodies remRgns fs1 order retMode inlineExit

public export
lowerRegionTree : LowerRegionFn
lowerRegionTree fs treeRoot retMode inlineExit =
  lowerRegionTreeWith fs.fg.regions fs treeRoot retMode inlineExit

||| Lower a complete `FnGraph` into the active `FnBuf` (called by `UOp.Emit.LLVM.Module`).
public export
emitFunctionBody : FnGraph -> CallConv -> LlvmTy -> EmitM ()
emitFunctionBody fg fnCC retLlvmTy = do
  let nodeMap = nmFromList (map (\n => (n.nodeId, n)) fg.nodes)
      rgnMap  = nmFromList (map (\r => (r.rgnId, r)) fg.regions)
      stmtSet = foldl (\s, rn => foldl (\s1, sid => nsInsert sid s1) s rn.stmts) nsEmpty fg.regions
      pureByR = foldl (\m, nd =>
                         if opRole nd.op == RolePure && not (nsMember nd.nodeId stmtSet)
                           then nmInsert nd.home (fromMaybe [] (nmLookup nd.home m) ++ [nd.nodeId]) m
                           else m)
                      nmEmpty fg.nodes
      fs0     = MkFnState fg fg.fnName fnCC retLlvmTy nodeMap rgnMap nmEmpty nmEmpty nmEmpty pureByR stmtSet
  _ <- lowerRegionTreeWith fg.regions fs0 fg.root RMFnReturn Nothing
  pure ()
