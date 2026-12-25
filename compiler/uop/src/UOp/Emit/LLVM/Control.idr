-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Ordered region lowering, local scalar materialization and typed transfers.
module UOp.Emit.LLVM.Control

import Data.List
import Data.Maybe
import Linear.ST
import UOp.DisplayName
import UOp.Arena
import UOp.Bits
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

emitCrashCall : FnCtx s -> Loc -> CrashPayload LlvmVal -> ST s ()
emitCrashCall fc loc payload = do
  let ctx = fc.emit
  fnTxt <- internTextConstant ctx.mod (displayFnName fc.fg.fnName)
  plTxt <- internTextConstant ctx.mod (formatCrashLoc loc)
  let code = \cause => ci32 (cast (crashCauseCode cause))
      (nm, argTys, args) : (String, List LlvmTy, List LlvmVal) = case payload of
        UserMessage msg => ("idris_rt_crash_message_at", [lPtr, lPtr, lPtr], [msg, fnTxt, plTxt])
        ExitStatus n    => ("idris_rt_crash_operand_at", [lI32, lI64, lPtr, lPtr], [code CrashExitStatusOutOfRange, n, fnTxt, plTxt])
        BareCrash cause => ("idris_rt_crash_at", [lI32, lPtr, lPtr], [code cause, fnTxt, plTxt])
  sym <- declRt ctx.mod nm lVoid argTys EffDefault True True False
  ignore (emitCall ctx CCC lVoid sym args)

-- A recipe first demanded in one switch arm need not dominate another.
-- Only ordered bindings and block arguments outlive the emitting block.

materializeGo : List UOpNode -> FnCtx s -> UOpId -> ST s LlvmVal
materializeListGo : List UOpNode -> FnCtx s -> List UOpId -> ST s (List LlvmVal)

materializeGo bound fc uid = do
  let sc = fc.scratch
  mv <- lookupNatMap sc.vals uid
  case mv of
    Just v  => pure v
    Nothing => do
      mnd <- lookupNatMap sc.nodeMap uid
      case mnd of
        Nothing => failEmitVal fc.emit ("missing UOpId v" ++ show uid)
        Just nd => if not (floatingRecipe nd)
          then failEmitVal fc.emit ("unbound ordered operand v" ++ show uid)
          else case bound of
            []        => failEmitVal fc.emit ("cyclic pure operand DAG at v" ++ show uid)
            (_ :: b') => do
              srcVals <- materializeListGo b' fc nd.src
              val     <- emitScalar fc nd srcVals
              ignore (pushSTVec sc.recipes uid)
              insertNatMap sc.vals uid val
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

-- 3. OpGuard Emission (checks return their first operand)

requireCondition : FnCtx s -> Loc -> CrashPayload LlvmVal -> LlvmVal -> ST s ()
requireCondition fc loc payload cond = do
  let ctx = fc.emit
  failBB <- mkBB ctx "guard.fail"
  okBB <- mkBB ctx "guard.ok"
  emitCondBr ctx cond okBB failBB
  setInsertPoint ctx failBB
  emitCrashCall fc loc payload
  emitUnreachable ctx
  setInsertPoint ctx okBB

checkArray : FnCtx s -> LlvmVal -> ST s ()
checkArray fc = requireCondition fc (MkLoc fc.fg.fnName 0 0) (BareCrash CrashIndexOutOfBounds)

emitGuard : FnCtx s -> UOpNode -> List LlvmVal -> ST s LlvmVal
emitGuard fc nd srcs = do
  let ctx = fc.emit
  InstGuard kind cc loc <- pure nd.instr | _ => failEmitVal ctx "expected guard instruction"
  Just (Guarded value check _) <- pure (guardCondition kind srcs)
    | Nothing => failEmitVal ctx ("invalid operands for " ++ show kind)
  cond <- buildGuardCond ctx value check
  requireCondition fc loc (guardFailure cc value) cond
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
    buildGuardCond ctx v0 FiniteFloat =
      let finiteCheck : Nat -> Integer -> ST s LlvmVal
          finiteCheck bw expMask = do
            let inf = mkConstInt bw expMask
            bits   <- emitCastInst ctx "bitcast" v0 (LInt bw)
            masked <- emitBinOp ctx "and" bits inf
            emitICmp ctx "ne" masked inf
      in case v0.ty of
           LF64  => finiteCheck 64 9218868437227405312 -- 0x7FF0000000000000
           LF32  => finiteCheck 32 2139095040          -- 0x7F800000
           LF16  => finiteCheck 16 31744               -- 0x7C00
           LBF16 => finiteCheck 16 32640               -- 0x7F80
           _     => failEmitVal ctx "finite guard requires an arithmetic float"
    buildGuardCond ctx v0 FitsByte = emitICmp ctx "ult" v0 (ci64 256)
    buildGuardCond ctx actual (MatchesTag expected) = emitICmp ctx "eq" actual expected

-- Fused unpack and region lowering

record FieldDupInfo where
  constructor MkFieldDupInfo
  dupId      : UOpId
  logicalIdx : Nat
  fieldId    : UOpId
  fieldTy    : Ty

asFieldNode : UOpNode -> Maybe (UOpId, Nat, Nat, Nat, Ty)
asFieldNode n = case viewNode n of
  (ty, [xId], InstField sid cid fidx) => Just (xId, sid, cid, fidx, ty)
  _ => Nothing

asFieldNodeST : STNatMap s UOpNode -> UOpId -> ST s (Maybe (UOpId, Nat, Nat, Nat, Ty))
asFieldNodeST nmap uid = map (>>= asFieldNode) (lookupNatMap nmap uid)

record UnpackPlan where
  constructor MkUnpackPlan
  preStmts  : List UOpId
  fdups     : List FieldDupInfo
  endUid    : UOpId
  isReset   : Bool
  tailStmts : List UOpId

scanFusedUnpackST : STNatMap s UOpNode -> UOpId -> Nat -> Nat -> List UOpId ->
                    List UOpId -> List FieldDupInfo -> ST s (Maybe UnpackPlan)
scanFusedUnpackST _ _ _ _ [] _ _ = pure Nothing
scanFusedUnpackST nmap xId sumId ctorId (sid :: rest) preRev fdupsRev = do
  Just nd <- lookupNatMap nmap sid | Nothing => pure Nothing
  let isEndReset = nd.instr == InstReset ReleaseFields && nd.src == [xId]
      isEndDrop  = nd.instr == InstDrop DropFull && nd.src == [xId]
  ifST (isEndReset || isEndDrop)
    (pure (if isNil fdupsRev then Nothing
           else Just (MkUnpackPlan (reverse preRev) (reverse fdupsRev) sid isEndReset rest))) $
    case (nd.op, nd.src) of
      (OpDup, [v]) =>
        ifST (v == xId) (pure Nothing) $ do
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
          else pure Nothing

findUnpackCandidateST : FnCtx s -> List UOpId -> ST s (Maybe (UOpId, KnownTag, UnpackPlan))
findUnpackCandidateST _ [] = pure Nothing
findUnpackCandidateST fc stmts@(s0 :: _) = do
  let sc = fc.scratch
  Just start <- lookupNatMap sc.nodeMap s0 | Nothing => pure Nothing
  Just (xId, sumId, ctorId, _, _) <- (case asFieldNode start of
    Just info => pure (Just info)
    Nothing => case (start.op, start.src) of
      (OpDup, [v]) => asFieldNodeST sc.nodeMap v
      _            => pure Nothing)
    | Nothing => pure Nothing
  Just kt <- inferKnownTagST fc.emit.mod.layouts sc.nodeMap sc.argMap sc.rgnMap fc.rgnCap start.home xId
    | Nothing => pure Nothing
  let True = kt.sumId == sumId && kt.ctorId == ctorId | False => pure Nothing
  map (map (\p => (xId, kt, p))) (scanFusedUnpackST sc.nodeMap xId sumId ctorId stmts [] [])

repeatDup : EmitCtx s -> Nat -> LlvmVal -> Ty -> ST s ()
repeatDup _   Z     _ _ = pure ()
repeatDup ctx (S k) v t = do emitDup ctx v t; repeatDup ctx k v t

emitExitVal : EmitCtx s -> RegionExit s -> LlvmVal -> ST s ()
emitExitVal ctx RMFnReturn rv = emitRet ctx rv
emitExitVal ctx (RMInlineExit (exitBB, mPhi)) rv = do
  whenJustST mPhi (\phi => getInsertBlock ctx >>= addPhiIncoming phi rv)
  emitBr ctx exitBB

-- Each non-root region has a single parent. The queue can therefore
-- contain at most one entry per region. Inline roots traverse separately.
bfsRegionOrderST : FnCtx s -> RegionId -> ST s (List RegionId)
bfsRegionOrderST fc rootRgn = do
  let sc = fc.scratch
  clearSTVec sc.bfsQueue
  ignore (pushSTVec sc.bfsQueue rootRgn)
  visit sc fc.fg.regions 0
  order <- toListSTVec sc.bfsQueue
  clearSTVec sc.bfsQueue
  pure order
  where
    visit : FnScratch s -> List RegionNode -> Nat -> ST s ()
    visit _ [] _ = pure ()
    visit sc (_ :: rest) i = do
      Just rid <- readSTVec sc.bfsQueue i | Nothing => pure ()
      children <- lookupNatMap sc.bfsChildMap rid
      whenJustST children (\cs => forEachST (reverse cs) (\c => ignore (pushSTVec sc.bfsQueue c)))
      visit sc rest (S i)

wirePhiArgs : EmitCtx s -> List (STPhi s) -> List LlvmVal -> STBlock s -> ST s ()
wirePhiArgs _   [] [] _ = pure ()
wirePhiArgs ctx (phi :: ps) (v :: vs) predBB = do
  addPhiIncoming phi v predBB
  wirePhiArgs ctx ps vs predBB
wirePhiArgs ctx _ _ _ = recordError ctx.mod "OpJump arg count mismatch"

-- All three verified transfers send the same simultaneous tuple. Only
-- declared labels have a phi row, including the empty tuple.
emitTransfer : FnCtx s -> RegionId -> List LlvmVal -> ST s ()
emitTransfer fc dest values = do
  let sc = fc.scratch
  Just phis <- lookupNatMap sc.rgnPhis dest
    | Nothing => recordError fc.emit.mod ("undeclared transfer target r" ++ show dest)
  Just block <- lookupNatMap sc.rgnEntryBB dest
    | Nothing => recordError fc.emit.mod ("missing transfer block r" ++ show dest)
  from <- getInsertBlock fc.emit
  wirePhiArgs fc.emit phis values from
  emitBr fc.emit block

emitChoice : FnCtx s -> LlvmVal -> List (Integer, RegionId) -> RegionId -> ST s ()
emitChoice fc scrut arms defR = do
  let entryBB = fc.scratch.rgnEntryBB
  Just bw <- pure (llvmIntBits scrut.ty)
    | Nothing => recordError fc.emit.mod "non-integer switch"
  Just dest <- lookupNatMap entryBB defR
    | Nothing => recordError fc.emit.mod "missing switch default"
  resolve entryBB bw dest arms []
  where
    resolve : STNatMap s (STBlock s) -> Nat -> STBlock s -> List (Integer, RegionId) -> List (LlvmVal, STBlock s) -> ST s ()
    resolve _ _ d [] acc = emitSwitch fc.emit scrut d (reverse acc)
    resolve entryBB w d ((k, r) :: rest) acc = do
      Just bb <- lookupNatMap entryBB r
        | Nothing => recordError fc.emit.mod ("missing switch arm r" ++ show r)
      resolve entryBB w d rest ((makeMaskedIntConst w k, bb) :: acc)

resolveCallee : ModCtx s -> String -> ST s (Maybe FnEmitSig)
resolveCallee mod nm = case smLookup nm mod.fnSigByName of
  Just sig => pure (Just sig)
  Nothing  => do recordError mod ("call unknown callee '" ++ nm ++ "'"); pure Nothing

-- The ownership verifier already established the probe and payload.
-- A token carried through a frame may no longer name a local reset.
knownTokenCell : FnCtx s -> UOpNode -> ST s (Maybe KnownTag)
knownTokenCell fc nd = case (nd.instr, nd.src) of
  (InstDrop DropToken, [tok]) => do
    Just n <- lookupNatMap fc.scratch.nodeMap tok | Nothing => pure Nothing
    let InstReset (TakeFields s c) = n.instr | _ => pure Nothing
    pure (mkKnownTag fc.emit.mod.layouts s c)
  _ => pure Nothing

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
                 RegionExit s -> ST s ()
  emitNodeWith remRgns fc uid retMode = do
    let ctx = fc.emit
    Just nd <- lookupNatMap fc.scratch.nodeMap uid
      | Nothing => recordError ctx.mod ("missing instruction v" ++ show uid)
    srcs <- materializeSrcs fc nd
    let lowerSub : LowerRegionFn s
        lowerSub = case remRgns of
          [] => \c, _, _ => recordError c.emit.mod "nested inline region depth exceeded region count"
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
        [] => emitExitVal ctx retMode unitVal
        [rv] => emitExitVal ctx retMode rv
        _ => recordError ctx.mod "invalid return arity"
      InstCall name => do
        Just sig <- resolveCallee ctx.mod name | Nothing => pure ()
        emitCallRef ctx sig.cc sig.retTy sig.globalRef srcs >>= bindVal fc uid
      InstTailCall name => do
        Just sig <- resolveCallee ctx.mod name | Nothing => pure ()
        let transfer = tailTransfer retMode fc.fnCC sig.cc fc.fg.retTy sig.graph.retTy
        res <- emitCallCore ctx transfer sig.cc sig.retTy sig.globalRef srcs
        emitExitVal ctx retMode res
      InstGuard _ _ _ => emitGuard fc nd srcs >>= bindVal fc uid
      InstCrash cc loc => case crashPayload cc srcs of
        Nothing => recordError ctx.mod "invalid crash operands"
        Just payload => emitCrashCall fc loc payload >> emitUnreachable ctx
      InstField _ _ _ => case srcs of
        [cell] => emitField ctx nd cell >>= bindVal fc uid
        _ => recordError ctx.mod "invalid field projection"
      InstTag => case srcs of
        [cell] => emitTag fc nd cell >>= bindVal fc uid
        _ => recordError ctx.mod "invalid tag projection"
      InstArrayIndex => emitArrayIndex fc nd (materializeVal fc) (checkArray fc) >>= bindVal fc uid
      InstArrayView _ => emitArrayView fc nd
      InstCon _ _ _ => emitCon ctx nd srcs >>= bindVal fc uid
      InstLambda _ _ => recordError ctx.mod "lambda after defunctionalization"
      InstApply => recordError ctx.mod "apply after defunctionalization"
      InstMemoDelay _ _ => recordError ctx.mod "memo delay after closure conversion"
      InstMemoForce _ => recordError ctx.mod "memo force after closure conversion"
      InstArrayBuild _ body => emitArrayBuild lowerSub fc nd body srcs (checkArray fc) >>= bindVal fc uid
      InstRange axis body => case srcs of
        [ext] => emitRange lowerSub fc axis body ext >> bindVal fc uid unitVal
        _ => recordError ctx.mod "range requires one extent"
      InstReduce _ _ _ => case (viewReduction nd, srcs) of
        (Just red, [ext, seed]) => emitReduce lowerSub fc red ext seed >>= bindVal fc uid
        _ => recordError ctx.mod "invalid reduction step, extent or seed"
      InstSync scope => do
        case scope of
          FenceThread => emitLine ctx "fence syncscope(\"singlethread\") seq_cst"
          FenceSystem => emitLine ctx "fence seq_cst"
          _ => recordError ctx.mod ("unsupported device synchronization: " ++ show scope)
        bindVal fc uid unitVal
      InstAlloc AllocBuilder => bindVal fc uid (mkConst lBuilderTy "zeroinitializer")
      InstAlloc _ => case srcs of
        [input] => emitAlloc fc nd input (checkArray fc) >>= bindVal fc uid
        _ => recordError ctx.mod "invalid allocation operands"
      InstLoad => emitBufferAccess fc nd srcs >>= bindVal fc uid
      InstStore => emitBufferAccess fc nd srcs >>= bindVal fc uid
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
      InstReset mode => do
        Just (v, ty) <- firstSrcWithTy fc nd srcs | Nothing => pure ()
        case mode of
          TakeFields _ _ => bindVal fc uid v
          ReleaseFields => emitReset ctx v ty >>= bindVal fc uid
      InstReuse _ _ _ => emitReuse ctx nd srcs >>= bindVal fc uid
      InstHole _ => emitHole fc nd srcs >>= bindVal fc uid
      InstFrameOp _ _ => emitFrameOp ctx nd srcs >>= bindVal fc uid
      InstExtCall (RustCall key) => emitRust fc nd key srcs >>= bindVal fc uid
      InstExtCall (BuiltinCall sym) => case (sym, srcs) of
          (SymBigCmp, [va, vb]) => do
            eqOnly <- containsNatMap fc.scratch.bigCmpEqOnly uid
            ifST eqOnly
              (do eq1 <- emitBigEq ctx va vb
                  insertNatMap fc.scratch.bigCmpEqRes uid eq1
                  -- Placeholder must not carry `VKConstInt 0`, or `emitAlu` on `0 == cmp`
                  -- matches `(_, VKConstInt 0)` and misses `bigCmpEqRes[uid]`.
                  bindVal fc uid (poisonVal lI32))
              (emitExtCall ctx nd sym srcs >>= bindVal fc uid)
          _ => emitExtCall ctx nd sym srcs >>= bindVal fc uid

  emitStmtsList : List RegionNode -> FnCtx s -> List UOpId -> List UOpId ->
                  RegionExit s -> ST s ()
  emitStmtsList _ _ [] _ _ = pure ()
  emitStmtsList _ _ _ [] _ = pure ()
  emitStmtsList remRgns fc (_ :: step') stmts@(sid :: rest) retMode = do
    let ctx = fc.emit
    case !(findUnpackCandidateST fc stmts) of
      Just (xId, kt, MkUnpackPlan preStmts fdups endUid isReset tailStmts) => do
        let cl = kt.ctor
        emitPlainStmts remRgns fc preStmts retMode
        xVal  <- materializeVal fc xId
        fVals <- mapListST (\fd => map (fd,) (materializeVal fc fd.fieldId)) fdups
        dupsByField <- newSTNatMap {a = (Nat, LlvmVal)} (max 4 (length (ctorFields cl)))
        forEachST fVals (\(fd, v) =>
          modifyNatMap dupsByField fd.logicalIdx (\cur =>
            Just (maybe (0, v) (\(extra, _) => (S extra, v)) cur)))
        let onUniq : ST s ()
            onUniq = do
              forEachST (ctorFields cl) (\slot =>
                whenST (managedSlot ctx.mod.layouts slot) $ do
                  case !(lookupNatMap dupsByField slot.logicalIdx) of
                    Just (extra, rv) => repeatDup ctx extra rv slot.ty
                    Nothing => do
                      fv <- loadDecorated ctx (llvmTy ctx.mod.layouts slot.ty) slot.ty xVal slot.byteOffset
                              (max (alignBytes slot.align) 1) False True
                      emitDropOfTy ctx fv slot.ty DropFull)
              unlessST isReset (freeSumCell ctx xVal kt.sumId cl)
            onShared : ST s ()
            onShared = do
              forEachST fVals (\(fd, v) => emitDup ctx v fd.fieldTy)
              emitUnshareFast ctx xVal
        isUniq <- emitIsUniqueFast ctx xVal
        ifST isReset
          (emitIfElseValue ctx isUniq "unpk" (onUniq >> pure xVal) (onShared >> pure nullPtr) >>= bindVal fc endUid)
          (emitIfElse ctx isUniq "unpk" onUniq onShared >> bindVal fc endUid unitVal)
        forEachST fdups (\fd => bindVal fc fd.dupId unitVal)
        emitStmtsList remRgns fc step' tailStmts retMode
      Nothing => do
        emitNodeWith remRgns fc sid retMode
        emitStmtsList remRgns fc step' rest retMode

  emitPlainStmts : List RegionNode -> FnCtx s -> List UOpId ->
                   RegionExit s -> ST s ()
  emitPlainStmts _ _ [] _ = pure ()
  emitPlainStmts remRgns fc (s :: ss) retMode = do
    emitNodeWith remRgns fc s retMode
    emitPlainStmts remRgns fc ss retMode

  -- A declaration is a lexical cut. Never move a retain across a cut
  -- while fusing an unpack, even though it emits no machine instruction.
  emitSpine : List RegionNode -> FnCtx s -> RegionNode ->
              RegionExit s -> ST s ()
  emitSpine remRgns fc rn retMode = case rn.decls of
    [] => flush rn.stmts
    _ => case orderedSpine rn of
      Left err => recordError fc.emit.mod (show err)
      Right items => runs [] items
    where
      flush : List UOpId -> ST s ()
      flush us = emitStmtsList remRgns fc us us retMode

      runs : List UOpId -> List SpineItem -> ST s ()
      runs acc [] = flush (reverse acc)
      runs acc (Execute u :: rest) = runs (u :: acc) rest
      runs acc (Declare _ :: rest) = flush (reverse acc) >> runs [] rest

  setupRegionBlocks : FnCtx s -> RegionId -> RegionExit s -> List RegionId ->
                      List (RegionNode, STBlock s) -> ST s (List (RegionNode, STBlock s))
  setupRegionBlocks _ _ _ [] acc = pure (reverse acc)
  setupRegionBlocks fc treeRoot retMode (rid :: rest) acc = do
    let ctx  = fc.emit
        lays = ctx.mod.layouts
        sc   = fc.scratch
    Just rn <- lookupNatMap sc.rgnMap rid
      | Nothing => do recordError ctx.mod ("missing region r" ++ show rid); pure []
    block <- ifST (rid == fc.fg.root && returnsToCaller retMode)
      (do entry <- getInsertBlock ctx
          insertNatMap sc.rgnEntryBB rid entry
          bindFnParams lays 0 rn.args
          pure entry)
      (do mExist <- ifST (rid == treeRoot && not (returnsToCaller retMode))
                      (lookupNatMap sc.rgnEntryBB rid) (pure Nothing)
          b <- case mExist of
                 Just existing => pure existing
                 Nothing => do nb <- mkBB ctx ("r" ++ show rid); insertNatMap sc.rgnEntryBB rid nb; pure nb
          whenST (isLabelKind rn.kind) $ do
            phis <- createRegionPhis ctx lays b rn.args []
            insertNatMap sc.rgnPhis rid phis
          pure b)
    setupRegionBlocks fc treeRoot retMode rest ((rn, block) :: acc)
    where
      bindFnParams : LayoutTable -> Nat -> List BlockArg -> ST s ()
      bindFnParams _ _ [] = pure ()
      bindFnParams t i (a :: ps) = do
        bindVal fc a.argId (mkReg (llvmTy t a.argTy) ("%arg" ++ show i))
        bindFnParams t (S i) ps

      createRegionPhis : EmitCtx s -> LayoutTable -> STBlock s -> List BlockArg -> List (STPhi s) -> ST s (List (STPhi s))
      createRegionPhis _ _ _ [] acc = pure (reverse acc)
      createRegionPhis ctx t b (a :: ps) acc = do
        (phiId, phiVal) <- createPhiIn ctx b (llvmTy t a.argTy) ("v" ++ show a.argId)
        bindVal fc a.argId phiVal
        createRegionPhis ctx t b ps (phiId :: acc)

  emitRegionBodies : List RegionNode -> FnCtx s -> List (RegionNode, STBlock s) ->
                     RegionExit s -> ST s ()
  emitRegionBodies _ _ [] _ = pure ()
  emitRegionBodies remRgns fc ((rn, bid) :: rest) retMode = do
    let ctx = fc.emit
    unlessST !(hasError ctx.mod) $ do
      setInsertPoint ctx bid
      mark <- lenSTVec fc.scratch.recipes
      emitSpine remRgns fc rn retMode
      emitNodeWith remRgns fc rn.term retMode
      let sc = fc.scratch
      end <- lenSTVec sc.recipes
      forRangeST mark end (\_ => do u <- popSTVec sc.recipes; whenJustST u (deleteNatMap sc.vals))
      emitRegionBodies remRgns fc rest retMode

  lowerRegionTreeWith : List RegionNode -> FnCtx s -> RegionId ->
                        RegionExit s -> ST s ()
  lowerRegionTreeWith remRgns fc treeRoot retMode = do
    Just _ <- lookupNatMap fc.scratch.rgnMap treeRoot
      | Nothing => recordError fc.emit.mod ("missing region r" ++ show treeRoot)
    order <- bfsRegionOrderST fc treeRoot
    blocks <- setupRegionBlocks fc treeRoot retMode order []
    emitRegionBodies remRgns fc blocks retMode

data CmpUse = CmpUnused | CmpOne UOpId | CmpMulti

markBigCmpEqOnly : FnScratch s -> FnGraph -> List UOpId -> ST s ()
markBigCmpEqOnly _  _  [] = pure ()
markBigCmpEqOnly sc fg cmpIds@(c0 :: _) = do
  useState <- newSTNatMap (S c0)
  forEachST cmpIds (\cid => insertNatMap useState cid CmpUnused)
  forEachST fg.nodes (\n => forEachST n.src (\u =>
    whenJustST !(lookupNatMap useState u) (\st =>
      insertNatMap useState u (case st of CmpUnused => CmpOne n.nodeId; _ => CmpMulti))))
  forEachST cmpIds (\cid => do
    Just (CmpOne userId) <- lookupNatMap useState cid | _ => pure ()
    Just un <- lookupNatMap sc.nodeMap userId | Nothing => pure ()
    case (un.instr, un.src) of
      (InstAlu op, [a, b]) => whenST (op == AluEq || op == AluNe) $ do
        let other = if a == cid then Just b else if b == cid then Just a else Nothing
        whenJustST other (\o => do
          Just zn <- lookupNatMap sc.nodeMap o | Nothing => pure ()
          whenST (zn.instr == InstConst (CBits W32 Signed 0)) (insertNatMap sc.bigCmpEqOnly cid ()))
      _ => pure ())

||| Lower a complete `FnGraph` into the active `EmitCtx` reusing module `FnScratch` tables.
public export
emitFunctionBody : EmitCtx s -> FnGraph -> CallConv -> ST s ()
emitFunctionBody ctx fg fnCC = withFnCtx ctx fg fnCC $ \fc0 => do
  let sc = fc0.scratch
  cmpIds <- foldListST (\cs, n => do
    insertNatMap sc.nodeMap n.nodeId n
    pure (case n.instr of InstExtCall (BuiltinCall SymBigCmp) => n.nodeId :: cs; _ => cs)) [] fg.nodes
  forEachST fg.regions (\r => do
    insertNatMap sc.rgnMap r.rgnId r
    forEachST r.args (\a => insertNatMap sc.argMap a.argId a)
    forEachST r.decls (\(_, id) => consNatMap sc.bfsChildMap r.rgnId id)
    whenST (r.kind == RgnSwitchArm) $
      whenJustST r.parent (\p => consNatMap sc.bfsChildMap p r.rgnId))
  markBigCmpEqOnly sc fg cmpIds
  lowerRegionTreeWith fg.regions fc0 fg.root RMFnReturn
