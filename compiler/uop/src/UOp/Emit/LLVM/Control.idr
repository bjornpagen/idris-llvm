-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Function and structured region lowering in flat `Linear.ST`: O(1) pure-value
||| materialization, fused unique/shared unpack optimization, O(R) BFS region
||| ordering, exhaustive 45-op dispatch, `tailcc` + `musttail`, `OpGuard`, and
||| demangled crash diagnostics.
module UOp.Emit.LLVM.Control

import Data.Bits
import Data.List
import Data.Maybe
import Data.String
import Linear.ST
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
import UOp.Pass.Borrow
import UOp.Pass.DropSpec
import UOp.Pass.Layout
import UOp.Pass.STTables
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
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
emitCrashCall : EmitCrashFn s
emitCrashCall fc cause loc srcs = do
  let ctx = fc.emit
  fnTxt <- internTextConstant ctx.mod (demangleCrashFnName fc.fg.fnName)
  plTxt <- internTextConstant ctx.mod (formatCrashLoc loc)
  let cCode = ci32 (cast (crashCauseCode cause))
  case (cause, srcs) of
    (CrashUserMessage, s0 :: _) => do
      sym <- declRt ctx.mod "idris_rt_crash_message_at" lVoid [lPtr, lPtr, lPtr] EffDefault True True False
      _   <- emitCall ctx CCC lVoid sym [s0, fnTxt, plTxt]
      pure ()
    (CrashExitStatusOutOfRange, s0 :: _) => do
      op64 <- ifST (s0.ty == lI64) (pure s0) (emitCastInst ctx "sext" s0 lI64)
      sym  <- declRt ctx.mod "idris_rt_crash_operand_at" lVoid [lI32, lI64, lPtr, lPtr] EffDefault True True False
      _    <- emitCall ctx CCC lVoid sym [cCode, op64, fnTxt, plTxt]
      pure ()
    _ => do
      sym <- declRt ctx.mod "idris_rt_crash_at" lVoid [lI32, lPtr, lPtr] EffDefault True True False
      _   <- emitCall ctx CCC lVoid sym [cCode, fnTxt, plTxt]
      pure ()

-- 2. Fuel-Free O(1) Pure Operand Materialization (bounded structurally by fg.nodes)

materializeGo : List UOpNode -> FnCtx s -> UOpId -> ST s LlvmVal
materializeListGo : List UOpNode -> FnCtx s -> List UOpId -> ST s (List LlvmVal)

materializeGo bound fc uid = do
  mv <- lookupNatMap fc.vals uid
  case mv of
    Just v  => pure v
    Nothing => do
      mnd <- lookupNatMap fc.nodeMap uid
      case mnd of
        Nothing => failEmitVal fc.emit ("missing UOpId v" ++ show uid)
        Just nd =>
          case bound of
            []        => failEmitVal fc.emit ("cyclic pure operand DAG at v" ++ show uid)
            (_ :: b') => do
              srcVals <- materializeListGo b' fc nd.src
              val     <- emitPureNodeWith emitExtCall fc nd srcVals
              bindVal fc uid val
              pure val

materializeListGo _ _ [] = pure []
materializeListGo bound fc (s :: ss) = do
  v  <- materializeGo bound fc s
  vs <- materializeListGo bound fc ss
  pure (v :: vs)

public export
materializeVal : FnCtx s -> UOpId -> ST s LlvmVal
materializeVal fc uid = materializeGo fc.fg.nodes fc uid

public export
materializeSrcs : FnCtx s -> UOpNode -> ST s (List LlvmVal)
materializeSrcs fc nd = materializeListGo fc.fg.nodes fc nd.src

-- 3. OpGuard Emission (all 8 GuardKinds returning witnessed srcs[0])

emitGuard : FnCtx s -> UOpNode -> List LlvmVal -> ST s LlvmVal
emitGuard fc nd srcs = do
  let ctx = fc.emit
      (gk, cc, loc) = case nd.arg of
        ArgGuard g c l => (g, c, l)
        _              => (GuardNonZero, CrashPremiseFalse, MkLoc "" 0 0)
  case srcs of
    [] => failEmitVal ctx "OpGuard requires at least one operand"
    (s0 :: _) => do
      cond   <- buildGuardCond ctx gk srcs
      failBB <- mkBB ctx "guard.fail"
      okBB   <- mkBB ctx "guard.ok"
      emitCondBr ctx cond okBB failBB
      setInsertPoint ctx failBB
      emitCrashCall fc cc loc srcs
      emitUnreachable ctx
      setInsertPoint ctx okBB
      pure s0
  where
    buildGuardCond : EmitCtx s -> GuardKind -> List LlvmVal -> ST s LlvmVal
    buildGuardCond ctx GuardNonZero (v0 :: _) =
      emitICmp ctx "ne" v0 (mkConstInt (fromMaybe 64 (llvmIntBits v0.ty)) 0)
    buildGuardCond ctx GuardInBounds (v0 :: v1 :: _) = emitICmp ctx "ult" v0 v1
    buildGuardCond ctx GuardInRange (v0 :: v1 :: v2 :: _) = do
      let z = ci64 0
      c0  <- emitICmp ctx "sge" v0 z
      c1  <- emitICmp ctx "sge" v1 z
      a0  <- emitBinOp ctx "and" c0 c1
      c2  <- emitICmp ctx "sle" v0 v2
      rem <- emitBinOp ctx "sub" v2 v0
      c3  <- emitICmp ctx "sle" v1 rem
      a1  <- emitBinOp ctx "and" c2 c3
      emitBinOp ctx "and" a0 a1
    buildGuardCond ctx GuardNonEmpty (v0 :: _) = do
      lenSym <- rtStrBytesLen ctx.mod
      len    <- emitCall ctx CCC lI64 lenSym [v0]
      emitICmp ctx "ne" len (ci64 0)
    buildGuardCond ctx GuardFinite (v0 :: _) = do
      let inf = mkConstInt 64 9218868437227405312 -- 0x7FF0000000000000
      bits   <- emitCastInst ctx "bitcast" v0 lI64
      masked <- emitBinOp ctx "and" bits inf
      emitICmp ctx "ne" masked inf
    buildGuardCond ctx GuardFitsByte (v0 :: _) =
      let bw = fromMaybe 64 (llvmIntBits v0.ty)
      in if bw <= 8 then pure (boolVal True)
         else emitICmp ctx "ult" v0 (mkConstInt bw 256)
    buildGuardCond ctx GuardHoldsString (v0 :: _) =
      ifST (v0.ty == lI64)
        (do sym <- declRt ctx.mod "idris_rt_handle_holds_string" lI1 [lI64] EffReadOnly False False False
            emitCall ctx CCC lI1 sym [v0])
        (pure (boolVal True))
    buildGuardCond ctx GuardDistinctBuf (v0 :: v1 :: _) = emitICmp ctx "ne" v0 v1
    buildGuardCond _ _ _ = pure (boolVal True)

-- 4. Exhaustive 45-Op Direct Dispatch, Fused Unpack & O(R) Region-Tree Lowering

record FieldDupInfo where
  constructor MkFieldDupInfo
  dupId      : UOpId
  logicalIdx : Nat
  fieldId    : UOpId

asFieldNodeST : STNatMap s UOpNode -> UOpId -> ST s (Maybe (UOpId, Nat, Nat, Nat, Ty))
asFieldNodeST nmap uid = do
  mnd <- lookupNatMap nmap uid
  pure $ case mnd of
    Just nd => case (nd.op, nd.src, nd.arg) of
      (OpField, [xId], ArgField sid cid fidx) => Just (xId, sid, cid, fidx, nd.ty)
      _ => Nothing
    Nothing => Nothing

data UnpackPlan
  = NoUnpack
  | MkUnpackPlan (List UOpId) (List FieldDupInfo) UOpId Bool (List UOpId)

scanFusedUnpackST : STNatMap s UOpNode -> UOpId -> Nat -> Nat -> List UOpId ->
                    List UOpId -> List FieldDupInfo -> ST s UnpackPlan
scanFusedUnpackST _ _ _ _ [] _ _ = pure NoUnpack
scanFusedUnpackST nmap xId sumId ctorId (sid :: rest) preRev fdupsRev = do
  mnd <- lookupNatMap nmap sid
  case mnd of
    Nothing => pure NoUnpack
    Just nd =>
      let isEndReset = nd.op == OpReset && not (hasNodeFlag nd.flags nfShallowReset) && nd.src == [xId]
          isEndDrop  = nd.op == OpDrop && nd.arg == ArgDrop DropFull && nd.src == [xId]
      in if isEndReset || isEndDrop then
           if isNil fdupsRev then pure NoUnpack
           else pure (MkUnpackPlan (reverse preRev) (reverse fdupsRev) sid isEndReset rest)
         else case (nd.op, nd.src) of
           (OpDup, [v]) =>
             ifST (v == xId) (pure NoUnpack) $ do
               mf <- asFieldNodeST nmap v
               case mf of
                 Just (vx, vs, vc, vf, vty) =>
                   if vx == xId && vs == sumId && vc == ctorId && isManagedTy vty
                     then scanFusedUnpackST nmap xId sumId ctorId rest preRev (MkFieldDupInfo sid vf v :: fdupsRev)
                     else scanFusedUnpackST nmap xId sumId ctorId rest (sid :: preRev) fdupsRev
                 Nothing => scanFusedUnpackST nmap xId sumId ctorId rest (sid :: preRev) fdupsRev
           _ =>
             if opRole nd.op == RolePure || nd.op == OpCon
               then scanFusedUnpackST nmap xId sumId ctorId rest (sid :: preRev) fdupsRev
               else pure NoUnpack

findUnpackCandidateST : FnCtx s -> List UOpId -> ST s (Maybe (UOpId, KnownTag, UnpackPlan))
findUnpackCandidateST _ [] = pure Nothing
findUnpackCandidateST fc stmts@(s0 :: _) = do
  mf0 <- asFieldNodeST fc.nodeMap s0
  firstField <- case mf0 of
    Just info => pure (Just info)
    Nothing   => do
      mnd <- lookupNatMap fc.nodeMap s0
      case mnd of
        Just nd => case (nd.op, nd.src) of
          (OpDup, [v]) => asFieldNodeST fc.nodeMap v
          _            => pure Nothing
        Nothing => pure Nothing
  case firstField of
    Nothing => pure Nothing
    Just (xId, sumId, ctorId, _, _) => do
      Just start <- lookupNatMap fc.nodeMap s0 | Nothing => pure Nothing
      Just kt <- inferKnownTagST fc.emit.mod.layouts fc.nodeMap fc.rgnMap fc.rgnCap start.home xId
        | Nothing => pure Nothing
      let True = kt.sumId == sumId && kt.ctorId == ctorId | False => pure Nothing
      plan <- scanFusedUnpackST fc.nodeMap xId sumId ctorId stmts [] []
      pure $ case plan of
        NoUnpack => Nothing
        p        => Just (xId, kt, p)

repeatDup : EmitCtx s -> Nat -> LlvmVal -> Ty -> ST s ()
repeatDup _   Z     _ _ = pure ()
repeatDup ctx (S k) v t = do emitDup ctx v t; repeatDup ctx k v t

emitExitVal : EmitCtx s -> ReturnMode -> Maybe (BlockId, Maybe PhiId) -> LlvmVal -> ST s ()
emitExitVal ctx RMFnReturn   _       rv = emitRet ctx rv
emitExitVal ctx RMInlineExit Nothing rv = emitRet ctx rv
emitExitVal ctx RMInlineExit (Just (exitBB, mPhi)) rv = do
  cur <- getInsertBlock ctx
  whenJustST mPhi (\pid => addPhiIncoming ctx pid rv cur)
  emitBr ctx exitBB

||| O(R) BFS region traversal reusing module `FnScratch` tables (zero per-fn table alloc).
bfsRegionOrderST : FnCtx s -> RegionId -> ST s (List RegionId)
bfsRegionOrderST fc rootRgn = do
  let sc    = fc.emit.mod.scratch
      nRgns = length fc.fg.regions
  clearNatMap sc.bfsChildMap
  forEachST fc.fg.regions (\rn =>
    case rn.parent of
      Just p =>
        unlessST (isInlineSubRegionKind rn.kind) (consNatMap sc.bfsChildMap p rn.rgnId)
      Nothing => pure ())
  let q = sc.bfsQueue
  clearSTVec q
  _ <- pushSTVec q rootRgn
  headRef <- newSTRef (the Nat 0)
  whileFuelST (S nRgns) (do
    hi <- readSTRef headRef
    qLen <- lenSTVec q
    ifST (hi < qLen)
      (do writeSTRef headRef (S hi)
          mr <- readSTVec q hi
          whenJustST mr (\r => do
            mCh <- lookupNatMap sc.bfsChildMap r
            whenJustST mCh (\cs => forEachST (reverse cs) (\c => do _ <- pushSTVec q c; pure ())))
          pure True)
      (pure False))
  toListSTVec q

wirePhiArgs : EmitCtx s -> List PhiId -> List LlvmVal -> BlockId -> ST s ()
wirePhiArgs _   [] [] _ = pure ()
wirePhiArgs ctx (pid :: ps) (v :: vs) predBB = do
  addPhiIncoming ctx pid v predBB
  wirePhiArgs ctx ps vs predBB
wirePhiArgs ctx _ _ _ = recordError ctx.mod "OpJump arg count mismatch"

resolveCallee : ModCtx s -> ArgPayload -> ST s (Maybe FnEmitSig)
resolveCallee mod (ArgCall idx nm) =
  if nm /= ""
    then case smLookup nm mod.fnSigByName of
      Just sig => pure (Just sig)
      Nothing  => do recordError mod ("call unknown callee '" ++ nm ++ "'"); pure Nothing
    else do
      mSig <- readSTVec mod.fnSigsByIdx idx
      case mSig of
        Just sig => pure (Just sig)
        Nothing  => do recordError mod ("call unknown callee idx " ++ show idx); pure Nothing
resolveCallee mod _ = do recordError mod "call node missing ArgCall payload"; pure Nothing

-- The shallow reset must immediately follow a successful uniqueness check.
-- Only field projections can intervene without changing the reference count.
knownTokenCell : FnCtx s -> UOpNode -> ST s (Maybe KnownTag)
knownTokenCell fc nd = case (nd.instr, nd.src) of
  (InstDrop DropToken, [tok]) => do
    Just (MkUOpNode _ flags TReuseTok home [cell] InstReset) <- lookupNatMap fc.nodeMap tok
      | _ => pure Nothing
    let True = hasNodeFlag flags nfShallowReset | False => pure Nothing
    Just arm <- lookupNatMap fc.rgnMap home | Nothing => pure Nothing
    let Just parent = arm.parent | Nothing => pure Nothing
    Just owner <- lookupNatMap fc.rgnMap parent | Nothing => pure Nothing
    Just (MkUOpNode _ _ _ _ [sc] (InstSwitch [(k, yes)] no)) <- lookupNatMap fc.nodeMap owner.term
      | _ => pure Nothing
    let lastId :: _ = reverse owner.stmts | [] => pure Nothing
    let True = k == 1 && yes == home && no /= home && lastId == sc | False => pure Nothing
    Just (MkUOpNode _ _ TBool _ [x] InstIsUnique) <- lookupNatMap fc.nodeMap sc | _ => pure Nothing
    let True = x == cell | False => pure Nothing
    True <- fieldsBefore tok arm.stmts | False => pure Nothing
    inferKnownTagST fc.emit.mod.layouts fc.nodeMap fc.rgnMap fc.rgnCap home cell
  _ => pure Nothing
  where
    fieldsBefore : UOpId -> List UOpId -> ST s Bool
    fieldsBefore _ [] = pure False
    fieldsBefore tok (uid :: rest) = ifST (uid == tok) (pure True) $ do
      Just nd <- lookupNatMap fc.nodeMap uid | Nothing => pure False
      ifST (nd.op == OpField) (fieldsBefore tok rest) (pure False)

firstSrcWithTy : FnCtx s -> UOpNode -> List LlvmVal -> ST s (Maybe (LlvmVal, Ty))
firstSrcWithTy fc nd srcs =
  case (nd.src, srcs) of
    (id0 :: _, v0 :: _) => do
      mn0 <- lookupNatMap fc.nodeMap id0
      case mn0 of
        Just n0 => pure (Just (v0, n0.ty))
        Nothing => do recordError fc.emit.mod ("missing source node v" ++ show id0); pure Nothing
    _ => do recordError fc.emit.mod ("op " ++ show nd.op ++ " requires source operand"); pure Nothing

mutual
  emitNodeWith : List RegionNode -> FnCtx s -> UOpId ->
                 ReturnMode -> Maybe (BlockId, Maybe PhiId) -> ST s ()
  emitNodeWith remRgns fc uid retMode inlineExit = do
    let ctx = fc.emit
    mnd <- lookupNatMap fc.nodeMap uid
    case mnd of
      Nothing => recordError ctx.mod ("missing UOpNode v" ++ show uid)
      Just nd =>
        ifST (opRole nd.op == RolePure)
          (do mv <- lookupNatMap fc.vals uid
              whenST (isNothing mv) (do _ <- materializeVal fc uid; pure ()))
          (do srcs <- materializeSrcs fc nd
              let lowerSub : LowerRegionFn s
                  lowerSub = case remRgns of
                               []        => \c, _, _, _ => recordError c.emit.mod "nested inline region depth exceeded region count"
                               (_ :: r') => lowerRegionTreeWith r'
              case nd.op of
                OpParam => pure ()
                OpJoin  => bindVal fc uid unitVal
                OpLoop  => bindVal fc uid unitVal
                OpJump  => do
                  let dstRgn = case nd.arg of ArgJump r => r; _ => 0
                  mDst <- lookupNatMap fc.rgnEntryBB dstRgn
                  case mDst of
                    Nothing => recordError ctx.mod "OpJump targets unknown region"
                    Just dstBB => do
                      cur <- getInsertBlock ctx
                      mPhis <- lookupNatMap fc.rgnPhis dstRgn
                      whenJustST mPhis (\phis => wirePhiArgs ctx phis srcs cur)
                      emitBr ctx dstBB
                OpSwitch => do
                  let (arms, defRgn) = case nd.arg of ArgSwitch as d => (as, d); _ => ([], 0)
                  mDef <- lookupNatMap fc.rgnEntryBB defRgn
                  case (mDef, srcs) of
                    (Nothing, _) => recordError ctx.mod "OpSwitch missing default region"
                    (_, [])      => recordError ctx.mod "OpSwitch missing scrutinee"
                    (Just defBB, scrut :: _) => do
                      let bw = fromMaybe 32 (llvmIntBits scrut.ty)
                      armPairs <- mapListST (\(k, tgtR) => do
                                    mb <- lookupNatMap fc.rgnEntryBB tgtR
                                    case mb of
                                      Just b  => pure (makeMaskedIntConst bw k, b)
                                      Nothing => do recordError ctx.mod "OpSwitch missing arm region"; pure (makeMaskedIntConst bw k, defBB)) arms
                      emitSwitch ctx scrut defBB armPairs
                OpReturn => do
                  let rv = case srcs of (s0 :: _) => s0; [] => unitVal
                  emitExitVal ctx retMode inlineExit rv
                OpCall => do
                  mSig <- resolveCallee ctx.mod nd.arg
                  whenJustST mSig (\sig => do
                    res <- emitCallRef ctx sig.cc sig.retTy sig.globalRef srcs
                    bindVal fc uid res)
                OpTailCall => do
                  mSig <- resolveCallee ctx.mod nd.arg
                  whenJustST mSig (\sig => do
                    let canMust = hasNodeFlag nd.flags nfMustTail
                               && retMode == RMFnReturn
                               && fc.fnCC == CCTail
                               && sig.cc == CCTail
                               && sig.retTy == fc.fnRetTy
                        tPrefix = if canMust then "musttail " else "tail "
                    res <- emitCallCore ctx tPrefix sig.cc sig.retTy sig.globalRef srcs
                    emitExitVal ctx retMode inlineExit res)
                OpGuard => do
                  v <- emitGuard fc nd srcs
                  bindVal fc uid v
                OpCrash => do
                  let (cc, loc) = case nd.arg of ArgCrash c l => (c, l); _ => (CrashNoClauseMatched, MkLoc "" 0 0)
                  emitCrashCall fc cc loc srcs
                  emitUnreachable ctx
                OpUnreachable => emitUnreachable ctx
                OpWait => recordError ctx.mod (fc.fg.fnName ++
                  " cannot emit OpWait because the runtime has no task completion ABI")
                OpCon => do
                  v <- emitCon ctx nd srcs
                  bindVal fc uid v
                OpLambda => recordError ctx.mod "EmitLLVM requires Defunc pass before OpLambda/OpApply"
                OpApply  => recordError ctx.mod "EmitLLVM requires Defunc pass before OpLambda/OpApply"
                OpMemoDelay => do
                  v <- emitMemoDelay lowerSub fc nd srcs
                  bindVal fc uid v
                OpMemoForce => case srcs of
                  (v0 :: _) => do v <- emitMemoForce emitCrashCall fc nd v0; bindVal fc uid v
                  []        => recordError ctx.mod "OpMemoForce missing thunk"
                -- A scalar has one element and no index. Higher ranks need
                -- nested ranges to bind every index in the builder body.
                OpArrayBuild => case (nd.arg, nd.ty, srcs) of
                  (ArgArrayBuild 0 r, TArray 0 _, []) =>
                    emitArrayBuild lowerSub fc nd.ty r (ci64 1) >>= bindVal fc uid
                  (ArgArrayBuild 1 r, TArray 1 _, [extent]) =>
                    emitArrayBuild lowerSub fc nd.ty r extent >>= bindVal fc uid
                  _ => recordError ctx.mod "OpArrayBuild requires matching scalar or vector extents after Rangeify"
                OpRange => case srcs of
                  (v0 :: _) => do emitRange lowerSub fc nd v0; bindVal fc uid unitVal
                  []        => recordError ctx.mod "OpRange missing extent"
                OpReduce => case srcs of
                  (s0 :: s1 :: _) => do v <- emitReduce lowerSub fc nd s0 s1; bindVal fc uid v
                  _               => recordError ctx.mod "OpReduce requires extent and init"
                OpBarrier => do
                  case nd.arg of
                    ArgBarrier ScopeThread => emitLine ctx "fence syncscope(\"singlethread\") seq_cst"
                    _                      => emitLine ctx "fence seq_cst"
                  bindVal fc uid unitVal
                OpAlloc => case srcs of
                  (v0 :: _) => do v <- emitAlloc ctx nd v0; bindVal fc uid v
                  []        => recordError ctx.mod "OpAlloc missing count"
                OpLoad => do
                  v <- emitLoad fc nd srcs
                  bindVal fc uid v
                OpStore => do
                  emitStore fc nd srcs
                  bindVal fc uid unitVal
                OpExchange => do
                  v <- emitExchange fc nd srcs
                  bindVal fc uid v
                OpMma => recordError ctx.mod (fc.fg.fnName ++
                  ": unsupported MMA fragment in LLVM scalar lowering; emit a checked device tile or an ordered reduction")
                OpArrayUpdate => do
                  emitArrayUpdate lowerSub fc nd srcs
                  bindVal fc uid unitVal
                OpShuffle => case srcs of
                  (v0 :: _) => bindVal fc uid v0
                  _         => recordError ctx.mod "OpShuffle missing value operand"
                OpAsyncCopy => do
                  bindVal fc uid (ci64 0)
                OpDup => do
                  ms <- firstSrcWithTy fc nd srcs
                  whenJustST ms (\(s0, t0) => do emitDup ctx s0 t0; bindVal fc uid unitVal)
                OpDrop => do
                  ms <- firstSrcWithTy fc nd srcs
                  let dk = case nd.arg of ArgDrop d => d; _ => DropFull
                  whenJustST ms (\(s0, t0) => do
                    tag <- knownTokenCell fc nd
                    case tag of
                      Just kt => freeSumCell ctx s0 kt.sumId kt.ctor
                      Nothing => emitDropOfTy ctx s0 t0 dk
                    bindVal fc uid unitVal)
                OpIsUnique => do
                  ms <- firstSrcWithTy fc nd srcs
                  whenJustST ms (\(s0, t0) => do v <- emitIsUnique ctx s0 t0; bindVal fc uid v)
                OpReset => do
                  ms <- firstSrcWithTy fc nd srcs
                  whenJustST ms (\(s0, t0) => do
                    v <- ifST (hasNodeFlag nd.flags nfShallowReset) (pure s0) (emitReset ctx s0 t0)
                    bindVal fc uid v)
                OpReuse => do
                  v <- emitReuse ctx nd srcs
                  bindVal fc uid v
                OpHole => do
                  v <- emitHole fc nd srcs
                  bindVal fc uid v
                OpFrameOp => do
                  v <- emitFrameOp ctx nd srcs
                  bindVal fc uid v
                OpExtCall => do
                  v <- emitExtCall ctx nd srcs
                  bindVal fc uid v
                _ => recordError ctx.mod ("unhandled Op in EmitLLVM: " ++ show nd.op))

  emitStmtsList : List RegionNode -> FnCtx s -> List UOpId -> List UOpId ->
                  ReturnMode -> Maybe (BlockId, Maybe PhiId) -> ST s ()
  emitStmtsList _ _ [] _ _ _ = pure ()
  emitStmtsList _ _ _ [] _ _ = pure ()
  emitStmtsList remRgns fc (_ :: step') stmts@(sid :: rest) retMode inlineExit = do
    let ctx = fc.emit
    mCand <- findUnpackCandidateST fc stmts
    case mCand of
      Just (xId, kt, MkUnpackPlan preStmts fdups endUid isReset tailStmts) => do
        let cl = kt.ctor
        emitPlainStmts remRgns fc preStmts retMode inlineExit
        xVal  <- materializeVal fc xId
        fVals <- mapListST (\fd => do v <- materializeVal fc fd.fieldId; pure (fd, v)) fdups
        let nFields = max 4 (length (ctorFields cl))
        dupCnt <- newSTNatMap nFields
        repVal <- newSTNatMap nFields
        forEachST fVals (\(fd, v) => do
          cur <- lookupNatMapOr dupCnt fd.logicalIdx 0
          insertNatMap dupCnt fd.logicalIdx (S cur)
          insertNatMap repVal fd.logicalIdx v)
        let onUniq : ST s ()
            onUniq = do
              forEachST (ctorFields cl) (\slot =>
                whenST (managedSlot slot) $ do
                  cnt <- lookupNatMapOr dupCnt slot.logicalIdx 0
                  ifST (cnt > 1)
                    (do mrv <- lookupNatMap repVal slot.logicalIdx
                        whenJustST mrv (\rv => repeatDup ctx (minus cnt 1) rv slot.ty))
                    (whenST (cnt == 0) $ do
                      fv <- loadDecorated ctx (llvmTy ctx.mod.layouts slot.ty) slot.ty xVal slot.byteOffset
                              (max (alignBytes slot.align) 1) False True
                      emitDropOfTy ctx fv slot.ty DropFull))
              unlessST isReset (freeSumCell ctx xVal kt.sumId cl)
            onShared : ST s ()
            onShared = do
              forEachST fVals (\(fd, v) => do
                mfn <- lookupNatMap fc.nodeMap fd.fieldId
                whenJustST mfn (\fn => emitDup ctx v fn.ty))
              emitUnshareFast ctx xVal
        isUniq <- emitIsUniqueFast ctx xVal
        ifST isReset
          (do tok <- emitIfElseValue ctx isUniq "unpk" (onUniq >> pure xVal) (onShared >> pure nullPtr)
              bindVal fc endUid tok)
          (do emitIfElse ctx isUniq "unpk" onUniq onShared
              bindVal fc endUid unitVal)
        forEachST fdups (\fd => bindVal fc fd.dupId unitVal)
        emitStmtsList remRgns fc step' tailStmts retMode inlineExit
      _ => do
        emitNodeWith remRgns fc sid retMode inlineExit
        emitStmtsList remRgns fc step' rest retMode inlineExit

  emitPlainStmts : List RegionNode -> FnCtx s -> List UOpId ->
                   ReturnMode -> Maybe (BlockId, Maybe PhiId) -> ST s ()
  emitPlainStmts _ _ [] _ _ = pure ()
  emitPlainStmts remRgns fc (s :: ss) retMode inlineExit = do
    emitNodeWith remRgns fc s retMode inlineExit
    emitPlainStmts remRgns fc ss retMode inlineExit

  setupRegionBlocks : FnCtx s -> RegionId -> ReturnMode -> List RegionId -> ST s ()
  setupRegionBlocks _ _ _ [] = pure ()
  setupRegionBlocks fc treeRoot retMode (rid :: rest) = do
    let ctx  = fc.emit
        lays = ctx.mod.layouts
    mrn <- lookupNatMap fc.rgnMap rid
    case mrn of
      Nothing => recordError ctx.mod ("missing region r" ++ show rid)
      Just rn => do
        let isInlineRoot = rid == treeRoot && retMode == RMInlineExit
        mExist <- lookupNatMap fc.rgnEntryBB rid
        bid <- case (isInlineRoot, mExist) of
                 (True, Just existing) => pure existing
                 _                     =>
                   ifST (rid == fc.fg.root && retMode == RMFnReturn)
                     (pure 0)
                     (mkBB ctx ("r" ++ show rid))
        insertNatMap fc.rgnEntryBB rid bid
        ifST (rid == fc.fg.root && retMode == RMFnReturn)
          (bindFnParams lays 0 rn.params)
          (unlessST isInlineRoot $ do
             phis <- createRegionPhis ctx lays bid rn.params []
             insertNatMap fc.rgnPhis rid phis)
        setupRegionBlocks fc treeRoot retMode rest
    where
      bindFnParams : LayoutTable -> Nat -> List UOpId -> ST s ()
      bindFnParams _ _ [] = pure ()
      bindFnParams t i (pid :: ps) = do
        mpn <- lookupNatMap fc.nodeMap pid
        whenJustST mpn (\pn => bindVal fc pid (mkReg (llvmTy t pn.ty) ("%arg" ++ show i)))
        bindFnParams t (S i) ps

      createRegionPhis : EmitCtx s -> LayoutTable -> BlockId -> List UOpId -> List PhiId -> ST s (List PhiId)
      createRegionPhis _ _ _ [] acc = pure (reverse acc)
      createRegionPhis ctx t b (pid :: ps) acc = do
        mpn <- lookupNatMap fc.nodeMap pid
        case mpn of
          Nothing => do recordError ctx.mod ("missing region param v" ++ show pid); pure (reverse acc)
          Just pn => do
            (phiId, phiVal) <- createPhiIn ctx b (llvmTy t pn.ty) ("v" ++ show pid)
            bindVal fc pid phiVal
            createRegionPhis ctx t b ps (phiId :: acc)

  emitRegionBodies : List RegionNode -> FnCtx s -> List RegionId ->
                     ReturnMode -> Maybe (BlockId, Maybe PhiId) -> ST s ()
  emitRegionBodies _ _ [] _ _ = pure ()
  emitRegionBodies remRgns fc (rid :: rest) retMode inlineExit = do
    let ctx = fc.emit
    err <- hasError ctx.mod
    unlessST err $ do
      mrn  <- lookupNatMap fc.rgnMap rid
      mbid <- lookupNatMap fc.rgnEntryBB rid
      case (mrn, mbid) of
        (Nothing, _) => recordError ctx.mod ("missing region r" ++ show rid)
        (_, Nothing) => recordError ctx.mod ("missing block for region r" ++ show rid)
        (Just rn, Just bid) => do
          setInsertPoint ctx bid
          emitStmtsList remRgns fc rn.stmts rn.stmts retMode inlineExit
          mpures <- lookupNatMap fc.pureByRegion rid
          whenJustST mpures (\psRev => forEachST (reverse psRev) (\pid => do _ <- materializeVal fc pid; pure ()))
          mTerm <- lookupNatMap fc.nodeMap rn.term
          case mTerm of
            Just _  => emitNodeWith remRgns fc rn.term retMode inlineExit
            Nothing => do
              hasT <- hasTerminator ctx
              unlessST hasT (emitUnreachable ctx)
          emitRegionBodies remRgns fc rest retMode inlineExit

  lowerRegionTreeWith : List RegionNode -> FnCtx s -> RegionId ->
                        ReturnMode -> Maybe (BlockId, Maybe PhiId) -> ST s ()
  lowerRegionTreeWith remRgns fc treeRoot retMode inlineExit = do
    mr <- lookupNatMap fc.rgnMap treeRoot
    case mr of
      Nothing => recordError fc.emit.mod ("missing region r" ++ show treeRoot)
      Just _  => do
        order <- bfsRegionOrderST fc treeRoot
        setupRegionBlocks fc treeRoot retMode order
        emitRegionBodies remRgns fc order retMode inlineExit

public export
lowerRegionTree : LowerRegionFn s
lowerRegionTree fc treeRoot retMode inlineExit =
  lowerRegionTreeWith fc.fg.regions fc treeRoot retMode inlineExit

||| Lower a complete `FnGraph` into the active `EmitCtx` reusing module `FnScratch` tables.
public export
emitFunctionBody : EmitCtx s -> FnGraph -> CallConv -> LlvmTy -> ST s ()
emitFunctionBody ctx fg fnCC retLlvmTy = do
  let sc      = ctx.mod.scratch
      nodeCap = maxNodeCap fg.nodes 1
      rgnCap  = maxRgnCap fg.regions 1
  clearNatMap sc.nodeMap
  forEachST fg.nodes (\n => insertNatMap sc.nodeMap n.nodeId n)
  clearNatMap sc.rgnMap
  sb0 <- readSTRef sc.stmtBitsRef
  stmtBits <- ifST (bitSetCap sb0 >= nodeCap)
                (do clearAllST sb0; pure sb0)
                (do sb1 <- newSTBitSet (max nodeCap (bitSetCap sb0 * 2)); writeSTRef sc.stmtBitsRef sb1; pure sb1)
  forEachST fg.regions (\r => do
    insertNatMap sc.rgnMap r.rgnId r
    forEachST r.stmts (setBitST stmtBits))
  clearNatMap sc.pureByRegion
  forEachST fg.nodes (\nd =>
    whenST (opRole nd.op == RolePure) $ do
      isStmt <- testBitST stmtBits nd.nodeId
      unlessST isStmt (consNatMap sc.pureByRegion nd.home nd.nodeId))
  clearNatMap sc.vals
  clearSTVec sc.valTrail
  writeSTRef sc.scopeDepth 0
  clearNatMap sc.rgnEntryBB
  clearNatMap sc.rgnPhis
  let fc0 = MkFnCtx ctx fg fnCC retLlvmTy nodeCap rgnCap sc.nodeMap sc.rgnMap sc.pureByRegion sc.vals sc.valTrail sc.scopeDepth sc.rgnEntryBB sc.rgnPhis
  lowerRegionTreeWith fg.regions fc0 fg.root RMFnReturn Nothing
