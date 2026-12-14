-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Ordered region lowering, local scalar materialization and typed transfers.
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
import UOp.Pass.ExpandReuse
import UOp.Pass.Layout
import UOp.Pass.STTables
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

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

-- A recipe first demanded in one switch arm need not dominate another.
-- Only ordered bindings and block arguments outlive the emitting block.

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
        Just nd => if not (floatingRecipe nd)
          then failEmitVal fc.emit ("unbound ordered operand v" ++ show uid)
          else case bound of
            []        => failEmitVal fc.emit ("cyclic pure operand DAG at v" ++ show uid)
            (_ :: b') => do
              srcVals <- materializeListGo b' fc nd.src
              val     <- emitScalar fc nd srcVals
              _ <- pushSTVec fc.recipes uid
              insertNatMap fc.vals uid val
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
materializeSrcs fc nd = case nd.instr of
  InstArrayView _ => pure []
  InstArrayIndex => pure []
  _ => materializeListGo fc.fg.nodes fc nd.src

-- 3. OpGuard Emission (all 8 GuardKinds returning witnessed srcs[0])

requireCondition : FnCtx s -> CrashCause -> Loc -> List LlvmVal -> LlvmVal -> ST s ()
requireCondition fc cc loc srcs cond = do
  let ctx = fc.emit
  failBB <- mkBB ctx "guard.fail"
  okBB <- mkBB ctx "guard.ok"
  emitCondBr ctx cond okBB failBB
  setInsertPoint ctx failBB
  emitCrashCall fc cc loc srcs
  emitUnreachable ctx
  setInsertPoint ctx okBB

checkArray : FnCtx s -> LlvmVal -> ST s ()
checkArray fc = requireCondition fc CrashIndexOutOfBounds (MkLoc fc.fg.fnName 0 0) []

emitGuard : FnCtx s -> UOpNode -> List LlvmVal -> ST s LlvmVal
emitGuard fc nd srcs = do
  let ctx = fc.emit
  InstGuard kind cc loc <- pure nd.instr | _ => failEmitVal ctx "expected guard instruction"
  Just (value, check) <- pure (guardCondition kind srcs)
    | Nothing => failEmitVal ctx ("invalid operands for " ++ show kind)
  cond <- buildGuardCond ctx value check
  requireCondition fc cc loc srcs cond
  pure value
  where
    buildGuardCond : EmitCtx s -> LlvmVal -> GuardCondition LlvmVal -> ST s LlvmVal
    buildGuardCond ctx v0 NonZeroInt = case llvmIntBits v0.ty of
      Just w => emitICmp ctx "ne" v0 (mkConstInt w 0)
      Nothing => failEmitVal ctx "nonzero guard requires an integer"
    buildGuardCond ctx i (SignedIndexBelow len) = do
      lo <- emitICmp ctx "sge" i (ci64 0)
      hi <- emitICmp ctx "slt" i len
      emitBinOp ctx "and" lo hi
    buildGuardCond ctx v0 (SignedSliceWithin v1 v2) = do
      let z = ci64 0
      c0  <- emitICmp ctx "sge" v0 z
      c1  <- emitICmp ctx "sge" v1 z
      a0  <- emitBinOp ctx "and" c0 c1
      c2  <- emitICmp ctx "sle" v0 v2
      rem <- emitBinOp ctx "sub" v2 v0
      c3  <- emitICmp ctx "sle" v1 rem
      a1  <- emitBinOp ctx "and" c2 c3
      emitBinOp ctx "and" a0 a1
    buildGuardCond ctx v0 NonEmptyString = do
      lenSym <- rtStrBytesLen ctx.mod
      len    <- emitCall ctx CCC lI64 lenSym [v0]
      emitICmp ctx "ne" len (ci64 0)
    buildGuardCond ctx v0 FiniteDouble = do
      let inf = mkConstInt 64 9218868437227405312 -- 0x7FF0000000000000
      bits   <- emitCastInst ctx "bitcast" v0 lI64
      masked <- emitBinOp ctx "and" bits inf
      emitICmp ctx "ne" masked inf
    buildGuardCond ctx v0 FitsByte = emitICmp ctx "ult" v0 (ci64 256)
    buildGuardCond ctx _ (HoldsString _ _) =
      failEmitVal ctx "holds_str on a buffer slice has no LLVM implementation"
    buildGuardCond ctx v0 (DistinctFrom v1) = emitICmp ctx "ne" v0 v1

-- Fused unpack and region lowering

record FieldDupInfo where
  constructor MkFieldDupInfo
  dupId      : UOpId
  logicalIdx : Nat
  fieldId    : UOpId
  fieldTy    : Ty

asFieldNodeST : STNatMap s UOpNode -> UOpId -> ST s (Maybe (UOpId, Nat, Nat, Nat, Ty))
asFieldNodeST nmap uid = do
  mnd <- lookupNatMap nmap uid
  pure $ case mnd of
    Just (MkUOpNode _ _ ty _ [xId] (InstField sid cid fidx)) => Just (xId, sid, cid, fidx, ty)
    _ => Nothing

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
      let isEndReset = nd.op == OpReset && not (hasFlag nd.flags nfShallowReset) && nd.src == [xId]
          isEndDrop  = nd.instr == InstDrop DropFull && nd.src == [xId]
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
                     then scanFusedUnpackST nmap xId sumId ctorId rest preRev (MkFieldDupInfo sid vf v vty :: fdupsRev)
                     else scanFusedUnpackST nmap xId sumId ctorId rest (sid :: preRev) fdupsRev
                 Nothing => scanFusedUnpackST nmap xId sumId ctorId rest (sid :: preRev) fdupsRev
           _ =>
             if nd.op == OpField || floatingRecipe nd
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
      Just kt <- inferKnownTagST fc.emit.mod.layouts fc.nodeMap fc.argMap fc.rgnMap fc.rgnCap start.home xId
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

-- Each non-root region has a single parent. The queue can therefore
-- contain at most one entry per region. Inline roots traverse separately.
bfsRegionOrderST : FnCtx s -> RegionId -> ST s (List RegionId)
bfsRegionOrderST fc rootRgn = do
  let sc = fc.emit.mod.scratch
  clearSTVec sc.bfsQueue
  _ <- pushSTVec sc.bfsQueue rootRgn
  visit sc fc.fg.regions 0
  toListSTVec sc.bfsQueue
  where
    visit : FnScratch s -> List RegionNode -> Nat -> ST s ()
    visit _ [] _ = pure ()
    visit sc (_ :: rest) i = do
      Just rid <- readSTVec sc.bfsQueue i | Nothing => pure ()
      children <- lookupNatMap sc.bfsChildMap rid
      whenJustST children (\cs => forEachST (reverse cs) (\c => do _ <- pushSTVec sc.bfsQueue c; pure ()))
      visit sc rest (S i)

wirePhiArgs : EmitCtx s -> List PhiId -> List LlvmVal -> BlockId -> ST s ()
wirePhiArgs _   [] [] _ = pure ()
wirePhiArgs ctx (pid :: ps) (v :: vs) predBB = do
  addPhiIncoming ctx pid v predBB
  wirePhiArgs ctx ps vs predBB
wirePhiArgs ctx _ _ _ = recordError ctx.mod "OpJump arg count mismatch"

-- All three verified transfers send the same simultaneous tuple. Only
-- declared labels have a phi row, including the empty tuple.
emitTransfer : FnCtx s -> RegionId -> List LlvmVal -> ST s ()
emitTransfer fc dest values = do
  Just phis <- lookupNatMap fc.rgnPhis dest
    | Nothing => recordError fc.emit.mod ("undeclared transfer target r" ++ show dest)
  Just block <- lookupNatMap fc.rgnEntryBB dest
    | Nothing => recordError fc.emit.mod ("missing transfer block r" ++ show dest)
  from <- getInsertBlock fc.emit
  wirePhiArgs fc.emit phis values from
  emitBr fc.emit block

emitChoice : FnCtx s -> LlvmVal -> List (Integer, RegionId) -> RegionId -> ST s ()
emitChoice fc scrut arms defR = do
  Just bw <- pure (llvmIntBits scrut.ty)
    | Nothing => recordError fc.emit.mod "non-integer switch"
  Just dest <- lookupNatMap fc.rgnEntryBB defR
    | Nothing => recordError fc.emit.mod "missing switch default"
  resolve bw dest arms []
  where
    resolve : Nat -> BlockId -> List (Integer, RegionId) -> List (LlvmVal, BlockId) -> ST s ()
    resolve _ d [] acc = emitSwitch fc.emit scrut d (reverse acc)
    resolve w d ((k, r) :: rest) acc = do
      Just bb <- lookupNatMap fc.rgnEntryBB r
        | Nothing => recordError fc.emit.mod ("missing switch arm r" ++ show r)
      resolve w d rest ((makeMaskedIntConst w k, bb) :: acc)

resolveCallee : ModCtx s -> String -> ST s (Maybe FnEmitSig)
-- Linked calls use the verified name. A specialization ID need not equal
-- the function's position after compaction and partitioning.
resolveCallee mod nm = case smLookup nm mod.fnSigByName of
  Just sig => pure (Just sig)
  Nothing  => do recordError mod ("call unknown callee '" ++ nm ++ "'"); pure Nothing

-- The shallow reset must immediately follow a successful uniqueness check.
-- Only field projections can intervene without changing the reference count.
knownTokenCell : FnCtx s -> UOpNode -> ST s (Maybe KnownTag)
knownTokenCell fc nd = case (nd.instr, nd.src) of
  (InstDrop DropToken, [tok]) => do
    Just (MkUOpNode _ flags TReuseTok home [cell] InstReset) <- lookupNatMap fc.nodeMap tok
      | _ => pure Nothing
    let True = hasFlag flags nfShallowReset | False => pure Nothing
    Just arm <- lookupNatMap fc.rgnMap home | Nothing => pure Nothing
    let Just parent = arm.parent | Nothing => pure Nothing
    Just owner <- lookupNatMap fc.rgnMap parent | Nothing => pure Nothing
    Just (MkUOpNode _ _ _ _ [sc] (InstSwitch arms defR)) <- lookupNatMap fc.nodeMap owner.term
      | _ => pure Nothing
    let lastId :: _ = reverse owner.stmts | [] => pure Nothing
    let True = isUnpackArm arms defR home && lastId == sc | False => pure Nothing
    Just (MkUOpNode _ _ TBool _ [x] InstIsUnique) <- lookupNatMap fc.nodeMap sc | _ => pure Nothing
    let True = x == cell | False => pure Nothing
    True <- fieldsBefore tok arm.stmts | False => pure Nothing
    inferKnownTagST fc.emit.mod.layouts fc.nodeMap fc.argMap fc.rgnMap fc.rgnCap home cell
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
      Just ty <- lookupValueTy fc id0
        | Nothing => do recordError fc.emit.mod ("missing source value v" ++ show id0); pure Nothing
      pure (Just (v0, ty))
    _ => do recordError fc.emit.mod ("op " ++ show nd.op ++ " requires source operand"); pure Nothing

mutual
  emitNodeWith : List RegionNode -> FnCtx s -> UOpId ->
                 ReturnMode -> Maybe (BlockId, Maybe PhiId) -> ST s ()
  emitNodeWith remRgns fc uid retMode inlineExit = do
    let ctx = fc.emit
    Just nd <- lookupNatMap fc.nodeMap uid
      | Nothing => recordError ctx.mod ("missing instruction v" ++ show uid)
    srcs <- materializeSrcs fc nd
    let lowerSub : LowerRegionFn s
        lowerSub = case remRgns of
          [] => \c, _, _, _ => recordError c.emit.mod "nested inline region depth exceeded region count"
          _ :: rest => lowerRegionTreeWith rest
    case nd.instr of
      InstConst _ => emitScalar fc nd srcs >>= bindVal fc uid
      InstAlu _ => emitScalar fc nd srcs >>= bindVal fc uid
      InstCast _ => emitScalar fc nd srcs >>= bindVal fc uid
      InstWhere => emitScalar fc nd srcs >>= bindVal fc uid
      InstJump dest => emitTransfer fc dest srcs
      InstSwitch arms d => case srcs of
        [v] => emitChoice fc v arms d
        _ => recordError ctx.mod "invalid switch"
      InstReturn => case srcs of
        [] => emitExitVal ctx retMode inlineExit unitVal
        [rv] => emitExitVal ctx retMode inlineExit rv
        _ => recordError ctx.mod "invalid return arity"
      InstCall _ name => do
        Just sig <- resolveCallee ctx.mod name | Nothing => pure ()
        emitCallRef ctx sig.cc sig.retTy sig.globalRef srcs >>= bindVal fc uid
      InstTailCall _ name => do
        Just sig <- resolveCallee ctx.mod name | Nothing => pure ()
        let marker = case tailTransfer nd.flags retMode fc.fnCC sig.cc (fc.fnRetTy == sig.retTy) of
              ReplaceFrame => "musttail "
              RetainFrame => "tail "
        res <- emitCallCore ctx marker sig.cc sig.retTy sig.globalRef srcs
        emitExitVal ctx retMode inlineExit res
      InstGuard _ _ _ => emitGuard fc nd srcs >>= bindVal fc uid
      InstCrash cc loc => emitCrashCall fc cc loc srcs >> emitUnreachable ctx
      InstField _ _ _ => case srcs of
        [cell] => emitField ctx nd cell >>= bindVal fc uid
        _ => recordError ctx.mod "invalid field projection"
      InstTag => case srcs of
        [cell] => emitTag fc nd cell >>= bindVal fc uid
        _ => recordError ctx.mod "invalid tag projection"
      InstArrayIndex => emitArrayIndex fc nd (materializeVal fc) (checkArray fc) >>= bindVal fc uid
      InstArrayView rank => emitArrayView fc rank nd
      InstCon _ _ _ => emitCon ctx fc.cells nd srcs >>= bindVal fc uid
      InstLambda _ _ => recordError ctx.mod "lambda after defunctionalization"
      InstApply => recordError ctx.mod "apply after defunctionalization"
      InstMemoDelay _ _ => emitMemoDelay lowerSub fc nd srcs >>= bindVal fc uid
      InstMemoForce mode loc => case srcs of
        [v] => emitMemoForce emitCrashCall fc nd mode loc v >>= bindVal fc uid
        _ => recordError ctx.mod "invalid memo operand"
      InstArrayBuild _ body => emitArrayBuild lowerSub fc nd body srcs (checkArray fc) >>= bindVal fc uid
      InstRange axis body => case srcs of
        [ext] => emitRange lowerSub fc axis body ext >> bindVal fc uid unitVal
        _ => recordError ctx.mod "range requires one extent"
      InstReduce _ _ => case (viewReduction nd, srcs) of
        (Just red, [ext, seed]) => emitReduce lowerSub fc red ext seed >>= bindVal fc uid
        _ => recordError ctx.mod "invalid reduction step, extent or seed"
      InstBarrier scope => do
        case scope of
          ScopeThread => emitLine ctx "fence syncscope(\"singlethread\") seq_cst"
          _ => emitLine ctx "fence seq_cst"
        bindVal fc uid unitVal
      InstAlloc AllocBuilder => bindVal fc uid (mkConst lBuilderTy "zeroinitializer")
      InstAlloc kind => case srcs of
        [n] => emitAlloc ctx nd kind n (checkArray fc) >>= bindVal fc uid
        _ => recordError ctx.mod "invalid allocation count"
      InstLoad _ => emitBufferAccess fc nd srcs >>= bindVal fc uid
      InstStore _ => emitBufferAccess fc nd srcs >>= bindVal fc uid
      InstExchange _ _ => emitBufferAccess fc nd srcs >>= bindVal fc uid
      InstArrayUpdate _ => emitArrayUpdate lowerSub fc nd srcs >> bindVal fc uid unitVal
      InstShuffle _ => recordError ctx.mod (fc.fg.fnName ++ ": shuffle requires a device lane group")
      InstDup => do
        Just (v, ty) <- firstSrcWithTy fc nd srcs | Nothing => pure ()
        emitDup ctx v ty >> bindVal fc uid unitVal
      InstDrop dk => do
        Just (v, ty) <- firstSrcWithTy fc nd srcs | Nothing => pure ()
        tag <- knownTokenCell fc nd
        case tag of
          Just kt => freeSumCell ctx v kt.sumId kt.ctor
          Nothing => emitDropOfTy ctx v ty dk
        bindVal fc uid unitVal
      InstIsUnique => do
        Just (v, ty) <- firstSrcWithTy fc nd srcs | Nothing => pure ()
        emitIsUnique ctx v ty >>= bindVal fc uid
      InstReset => do
        Just (v, ty) <- firstSrcWithTy fc nd srcs | Nothing => pure ()
        ifST (hasFlag nd.flags nfShallowReset) (pure v) (emitReset ctx v ty) >>= bindVal fc uid
      InstReuse _ _ _ => emitReuse ctx nd srcs >>= bindVal fc uid
      InstHole _ => emitHole fc nd srcs >>= bindVal fc uid
      InstFrameOp _ _ => emitFrameOp ctx nd srcs >>= bindVal fc uid
      InstExtCall sid key => if sid == rustImportId
        then emitRust fc nd key srcs >>= bindVal fc uid
        else emitExtCall ctx nd sid key srcs >>= bindVal fc uid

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
                        case mrv of
                          Just rv => repeatDup ctx (minus cnt 1) rv slot.ty
                          Nothing => recordError ctx.mod "missing projected field")
                    (whenST (cnt == 0) $ do
                      fv <- loadDecorated ctx (llvmTy ctx.mod.layouts slot.ty) slot.ty xVal slot.byteOffset
                              (max (alignBytes slot.align) 1) False True
                      emitDropOfTy ctx fv slot.ty DropFull))
              unlessST isReset (freeSumCell ctx xVal kt.sumId cl)
            onShared : ST s ()
            onShared = do
              forEachST fVals (\(fd, v) => emitDup ctx v fd.fieldTy)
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

  -- A declaration is a lexical cut. Never move a retain across a cut
  -- while fusing an unpack, even though it emits no machine instruction.
  emitSpine : List RegionNode -> FnCtx s -> RegionNode ->
              ReturnMode -> Maybe (BlockId, Maybe PhiId) -> ST s ()
  emitSpine remRgns fc rn retMode inlineExit = case rn.decls of
    [] => flush rn.stmts
    _ => case orderedSpine rn of
      Left err => recordError fc.emit.mod err
      Right items => runs [] items
    where
      flush : List UOpId -> ST s ()
      flush us = emitStmtsList remRgns fc us us retMode inlineExit

      runs : List UOpId -> List SpineItem -> ST s ()
      runs acc [] = flush (reverse acc)
      runs acc (Execute u :: rest) = runs (u :: acc) rest
      runs acc (Declare _ :: rest) = flush (reverse acc) >> runs [] rest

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
          (bindFnParams lays 0 rn.args)
          (whenST (isLabelKind rn.kind) $ do
             phis <- createRegionPhis ctx lays bid rn.args []
             insertNatMap fc.rgnPhis rid phis)
        setupRegionBlocks fc treeRoot retMode rest
    where
      bindFnParams : LayoutTable -> Nat -> List BlockArg -> ST s ()
      bindFnParams _ _ [] = pure ()
      bindFnParams t i (a :: ps) = do
        bindVal fc a.argId (mkReg (llvmTy t a.argTy) ("%arg" ++ show i))
        bindFnParams t (S i) ps

      createRegionPhis : EmitCtx s -> LayoutTable -> BlockId -> List BlockArg -> List PhiId -> ST s (List PhiId)
      createRegionPhis _ _ _ [] acc = pure (reverse acc)
      createRegionPhis ctx t b (a :: ps) acc = do
        (phiId, phiVal) <- createPhiIn ctx b (llvmTy t a.argTy) ("v" ++ show a.argId)
        bindVal fc a.argId phiVal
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
          mark <- lenSTVec fc.recipes
          emitSpine remRgns fc rn retMode inlineExit
          emitNodeWith remRgns fc rn.term retMode inlineExit
          end <- lenSTVec fc.recipes
          forRangeST mark end (\_ => do
            u <- popSTVec fc.recipes
            whenJustST u (deleteNatMap fc.vals))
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
emitFunctionBody : EmitCtx s -> FnGraph -> CallConv -> LlvmTy -> CellSource -> ST s ()
emitFunctionBody ctx fg fnCC retLlvmTy cells = do
  let sc      = ctx.mod.scratch
      nodeCap = definitionCapacity fg
      rgnCap  = regionCapacity fg
  clearNatMap sc.nodeMap
  forEachST fg.nodes (\n => insertNatMap sc.nodeMap n.nodeId n)
  clearNatMap sc.argMap
  clearNatMap sc.rgnMap
  clearNatMap sc.bfsChildMap
  clearNatMap sc.views
  forEachST fg.regions (\r => do
    insertNatMap sc.rgnMap r.rgnId r
    forEachST r.args (\a => insertNatMap sc.argMap a.argId a)
    forEachST r.decls (\(_, id) => consNatMap sc.bfsChildMap r.rgnId id)
    whenST (r.kind == RgnSwitchArm) $
      whenJustST r.parent (\p => consNatMap sc.bfsChildMap p r.rgnId))
  clearSTVec sc.recipes
  clearNatMap sc.vals
  clearSTVec sc.valTrail
  writeSTRef sc.scopeDepth 0
  clearNatMap sc.rgnEntryBB
  clearNatMap sc.rgnPhis
  let fc0 = MkFnCtx ctx fg fnCC retLlvmTy cells nodeCap rgnCap sc.nodeMap sc.argMap sc.rgnMap sc.recipes sc.vals sc.valTrail sc.scopeDepth sc.rgnEntryBB sc.rgnPhis
  lowerRegionTreeWith fg.regions fc0 fg.root RMFnReturn Nothing
