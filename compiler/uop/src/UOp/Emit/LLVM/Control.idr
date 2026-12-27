-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Ordered region lowering, local scalar materialization and typed transfers.
module UOp.Emit.LLVM.Control

import Data.List
import Data.List1
import Data.Maybe
import Data.String
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.DisplayName
import UOp.Emit.LLVM.Shard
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
import UOp.Pass.FrameCycles
import UOp.Pass.Layout
import UOp.Pass.STTables
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

formatCrashLoc : Loc -> String
formatCrashLoc loc =
  if loc.file == "" then ""
  else loc.file ++ ":" ++ show loc.line ++ ":" ++ show loc.col ++ ": "

emitCrashCall : FnCtx s -> Loc -> CrashPayload LlvmVal -> ST s ()
emitCrashCall fc loc payload = do
  let ctx = fc.emit
  plTxt <- internTextConstant ctx.mod (formatCrashLoc loc)
  let code = \cause => ci32 (cast (crashCauseCode cause))
      (nm, argTys, args) : (String, List LlvmTy, List LlvmVal) = case payload of
        UserMessage msg => ("idris_rt_crash_message_at", [lPtr, lPtr], [msg, plTxt])
        ExitStatus n    => ("idris_rt_crash_operand_at", [lI32, lI64, lPtr], [code CrashExitStatusOutOfRange, n, plTxt])
        BareCrash cause => ("idris_rt_crash_at", [lI32, lPtr], [code cause, plTxt])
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
        Nothing => failEmitVal fc.emit (ErrMissingNode uid)
        Just nd => if not (floatingRecipe nd)
          then failEmitVal fc.emit (ErrFloatingStmt nd.op uid)
          else case bound of
            []        => failEmitVal fc.emit (ErrCyclicPureDag uid)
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

materializeVal : FnCtx s -> UOpId -> ST s LlvmVal
materializeVal fc uid = materializeGo fc.fg.nodes fc uid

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

emitGuard : FnCtx s -> UOpNode -> GuardKind -> CrashCause -> Loc -> List LlvmVal -> ST s LlvmVal
emitGuard fc nd kind cc loc srcs = do
  let ctx = fc.emit
  Just (Guarded value check _) <- pure (guardCondition kind srcs)
    | Nothing => failEmitVal ctx (malformed nd)
  cond <- buildGuardCond ctx value check
  requireCondition fc loc (guardFailure cc value) cond
  pure value
  where
    buildGuardCond : EmitCtx s -> LlvmVal -> GuardCondition LlvmVal -> ST s LlvmVal
    buildGuardCond ctx v0 NonZeroInt = case llvmIntBits v0.ty of
      Just w => (if nd.ty == TBig then emitBigIntConst ctx.mod 0 else pure (mkConstInt w 0)) >>= emitICmp ctx "ne" v0
      Nothing => failEmitVal ctx (malformed nd)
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
           _     => failEmitVal ctx (malformed nd)
    buildGuardCond ctx v0 FitsByte = emitICmp ctx "ult" v0 (ci64 256)
    buildGuardCond ctx actual (MatchesTag expected) = emitICmp ctx "eq" actual expected

-- Fused unpack and region lowering

record FieldDupInfo where
  constructor MkFieldDupInfo
  dupId      : UOpId
  logicalIdx : Nat
  fieldId    : UOpId
  fieldTy    : Ty

-- Only a retain can transfer. Keep the intervening reads with it until
-- a barrier names the cell, instead of probing every projection's suffix.
pendingUnpack : List UOpNode -> UOpNode -> Maybe UOpNode
pendingUnpack rev n = case (n.instr, n.src) of
  (InstDup, [_]) => Just n
  _ => if not (isNil rev) && (n.op == OpField || floatingRecipe n) then Just n else Nothing

plainIds : List UOpId -> List UOpNode -> List UOpId
plainIds = foldl (\ids, n => n.nodeId :: ids)

findUnpackST : FnCtx s -> List UOpNode -> Maybe UOpNode ->
               ST s (Maybe (UOpId, KnownTag, List UOpId, List FieldDupInfo, Bool))
findUnpackST _ [] _ = pure Nothing
findUnpackST _ _ Nothing = pure Nothing
findUnpackST fc pending (Just stop) = do
  let [x] = stop.src | _ => pure Nothing
  let reset = stop.instr == InstReset ReleaseFields
  True <- pure (reset || stop.instr == InstDrop DropFull) | False => pure Nothing
  let sc = fc.scratch
  Just kt <- inferKnownTagST fc.emit.mod.layouts sc.nodeMap sc.argMap sc.rgnMap fc.rgnCap.size stop.home x
    | Nothing => pure Nothing
  (pre, ds) <- split x kt pending [] []
  pure (if isNil ds then Nothing else Just (x, kt, pre, ds, reset))
  where
    -- A retain of the cell fences all earlier credits. Consing from
    -- right to left restores the original order within both lists.
    split : UOpId -> KnownTag -> List UOpNode -> List UOpId -> List FieldDupInfo ->
            ST s (List UOpId, List FieldDupInfo)
    split _ _ [] pre ds = pure (pre, ds)
    split x kt rev@(n :: ns) pre ds = do
      let keep = n.nodeId :: pre
      let (InstDup, [v]) = (n.instr, n.src) | _ => split x kt ns keep ds
      False <- pure (v == x) | True => pure (plainIds pre rev, ds)
      Just field <- lookupNatMap fc.scratch.nodeMap v | Nothing => split x kt ns keep ds
      let (ty, [p], InstField sid cid i) = viewNode field | _ => split x kt ns keep ds
      if p == x && sid == kt.sumId && cid == kt.ctorId && isManagedTy ty
        then split x kt ns pre (MkFieldDupInfo n.nodeId i v ty :: ds)
        else split x kt ns keep ds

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

-- All three verified transfers send the same simultaneous tuple. Only
-- declared labels have a phi row, including the empty tuple.
emitTransfer : FnCtx s -> UOpNode -> RegionId -> List LlvmVal -> ST s ()
emitTransfer fc nd dest values = do
  let sc = fc.scratch
  Just phis <- lookupNatMap sc.rgnPhis dest
    | Nothing => recordError fc.emit.mod (ErrBadJumpTarget nd.home dest)
  Just block <- lookupNatMap sc.rgnEntryBB dest
    | Nothing => recordError fc.emit.mod (ErrMissingRegion dest)
  from <- getInsertBlock fc.emit
  let wire : List (STPhi s) -> List LlvmVal -> ST s ()
      wire [] [] = emitBr fc.emit block
      wire (phi :: ps) (v :: vs) = addPhiIncoming phi v from >> wire ps vs
      wire _ _ = recordError fc.emit.mod (ErrJumpArgMismatch nd.home dest)
  wire phis values

emitChoice : FnCtx s -> UOpNode -> LlvmVal -> List (Integer, RegionId) -> RegionId -> ST s ()
emitChoice fc nd scrut arms defR = do
  Just bw <- pure (llvmIntBits scrut.ty)
    | Nothing => recordError fc.emit.mod (malformed nd)
  Just dest <- lookupNatMap fc.scratch.rgnEntryBB defR
    | Nothing => recordError fc.emit.mod (ErrBadJumpTarget nd.home defR)
  resolve bw dest arms []
  where
    resolve : Nat -> STBlock s -> List (Integer, RegionId) -> List (LlvmVal, STBlock s) -> ST s ()
    resolve _ d [] acc = emitSwitch fc.emit scrut d (reverse acc)
    resolve w d ((k, r) :: rest) acc = do
      Just bb <- lookupNatMap fc.scratch.rgnEntryBB r
        | Nothing => recordError fc.emit.mod (ErrBadJumpTarget nd.home r)
      resolve w d rest ((makeMaskedIntConst w k, bb) :: acc)

resolveCallee : ModCtx s -> UOpId -> FnId -> ST s (Maybe FnEmitSig)
resolveCallee mod u fn = case factAt mod.fnSigs fn of
  Just sig => pure (Just sig)
  Nothing  => do recordError mod (ErrTypeMismatch u (TCRUnknownCallee fn)); pure Nothing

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
        | Nothing => do recordError fc.emit.mod (ErrMissingNode id0); pure Nothing
      pure (Just (v0, ty))
    _ => do recordError fc.emit.mod (malformed nd); pure Nothing

invalid, misplaced : FnCtx s -> UOpNode -> ST s ()
invalid fc nd = recordError fc.emit.mod (malformed nd)
misplaced fc nd = recordError fc.emit.mod (ErrPhaseViolation PhPostFrames nd.op nd.nodeId)

-- Read both borrowed operands here, before any subsequent release. Equal
-- words settle the result, and a distinct immediate cannot equal a heap word.
emitBigCmp : FnCtx s -> UOpNode -> Maybe CmpUse -> LlvmVal -> LlvmVal -> ST s ()
emitBigCmp fc nd use a b =
  let ctx = fc.emit
      ordering = emitExtCall ctx nd SymBigCmp [a, b]
      decide : UOpId -> Bool -> ST s ()
      decide user same = do
        distinct <- emitICmp ctx "ne" a b
        result <- emitIfValue ctx distinct (boolVal same) "bigeq" $ do
          bits <- emitBinOp ctx "or" a b
          low <- emitBinOp ctx "and" bits (ci64 1)
          heaps <- emitICmp ctx "eq" low (ci64 0)
          emitIfValue ctx heaps (boolVal (not same)) "bigeq.slow" $ do
            value <- ordering
            emitICmp ctx (if same then "eq" else "ne") value (ci32 0)
        bindVal fc user result
        insertNatMap fc.scratch.comparisons user FusedCmp
  in case use of
    Just (EqualAt user) => decide user True
    Just (UnequalAt user) => decide user False
    _ => ordering >>= bindVal fc nd.nodeId

mutual
  emitNodeWith : List RegionNode -> FnCtx s -> UOpId -> RegionExit s -> ST s ()
  emitNodeWith remRgns fc uid retMode = do
    Just nd <- lookupNatMap fc.scratch.nodeMap uid
      | Nothing => recordError fc.emit.mod (ErrMissingNode uid)
    -- Floating consumers find the value in the usual scoped SSA table.
    -- A scheduled one must have been discharged by its own producer.
    case (nd.instr, !(lookupNatMap fc.scratch.comparisons uid)) of
      (InstAlu _, Just FusedCmp) => unlessST !(containsNatMap fc.scratch.vals uid) (invalid fc nd)
      (_, cmp) => emitScheduled remRgns fc nd cmp retMode

  emitScheduled : List RegionNode -> FnCtx s -> UOpNode -> Maybe CmpUse -> RegionExit s -> ST s ()
  emitScheduled remRgns fc nd cmp retMode = do
    let ctx = fc.emit
        uid = nd.nodeId
    srcs <- materializeSrcs fc nd
    let lowerSub : LowerRegionFn s
        lowerSub = case remRgns of
          [] => \c, r, _ => recordError c.emit.mod (ErrCyclicRegionTree r)
          _ :: rest => lowerRegionTreeWith rest
    case nd.instr of
      InstConst _ => emitScalar fc nd srcs >>= bindVal fc uid
      InstAlu _ => emitScalar fc nd srcs >>= bindVal fc uid
      InstCast _ => emitScalar fc nd srcs >>= bindVal fc uid
      InstWhere => emitScalar fc nd srcs >>= bindVal fc uid
      InstJump dest => emitTransfer fc nd dest srcs
      InstSwitch arms d => case srcs of
        [v] => emitChoice fc nd v arms d
        _ => invalid fc nd
      InstReturn => case srcs of
        [] => emitExitVal ctx retMode unitVal
        [rv] => emitExitVal ctx retMode rv
        _ => invalid fc nd
      InstCall fn => do
        Just sig <- resolveCallee ctx.mod uid fn | Nothing => pure ()
        emitCallRef ctx sig.cc sig.retTy sig.globalRef srcs >>= bindVal fc uid
      InstTailCall fn => do
        Just sig <- resolveCallee ctx.mod uid fn | Nothing => pure ()
        let transfer = tailTransfer retMode fc.fnCC sig.cc fc.fg.retTy sig.graph.retTy
        res <- emitCallCore ctx transfer sig.cc sig.retTy sig.globalRef srcs
        emitExitVal ctx retMode res
      InstGuard kind cc loc => emitGuard fc nd kind cc loc srcs >>= bindVal fc uid
      InstCrash cc loc => case crashPayload cc srcs of
        Nothing => invalid fc nd
        Just payload => emitCrashCall fc loc payload >> emitUnreachable ctx
      InstField sid cid fidx => case srcs of
        [cell] => emitField ctx nd sid cid fidx cell >>= bindVal fc uid
        _ => invalid fc nd
      InstTag => case srcs of
        [cell] => emitTag fc nd cell >>= bindVal fc uid
        _ => invalid fc nd
      InstArrayIndex => emitArrayIndex fc nd (materializeVal fc) (checkArray fc) >>= bindVal fc uid
      InstArrayView _ => emitArrayView fc nd
      InstCon sid cid formation => emitCon ctx nd sid cid formation srcs >>= bindVal fc uid
      InstLambda _ _ => misplaced fc nd
      InstApply => misplaced fc nd
      InstMemoDelay _ _ => misplaced fc nd
      InstMemoForce _ => misplaced fc nd
      InstArrayBuild _ body => emitArrayBuild lowerSub fc nd body srcs (checkArray fc) >>= bindVal fc uid
      InstRange axis body => case srcs of
        [ext] => emitRange lowerSub fc uid axis body ext >> bindVal fc uid unitVal
        _ => invalid fc nd
      InstReduce _ _ _ => case (viewReduction nd, srcs) of
        (Just red, [ext, seed]) => emitReduce lowerSub fc uid red ext seed >>= bindVal fc uid
        _ => invalid fc nd
      InstSync scope => do
        case scope of
          FenceThread => emitLine ctx "fence syncscope(\"singlethread\") seq_cst"
          FenceSystem => emitLine ctx "fence seq_cst"
          _ => misplaced fc nd
        bindVal fc uid unitVal
      InstAlloc AllocBuilder => bindVal fc uid (mkConst lBuilderTy "zeroinitializer")
      InstAlloc _ => case srcs of
        [input] => emitAlloc fc nd input (checkArray fc) >>= bindVal fc uid
        _ => invalid fc nd
      InstLoad => emitBufferAccess fc nd srcs >>= bindVal fc uid
      InstStore => emitBufferAccess fc nd srcs >>= bindVal fc uid
      InstExchange _ _ => emitBufferAccess fc nd srcs >>= bindVal fc uid
      InstArrayUpdate body => emitArrayUpdate lowerSub fc nd body srcs >> bindVal fc uid unitVal
      InstShuffle _ => misplaced fc nd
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
      InstReuse sid cid plan => emitReuse ctx nd sid cid plan srcs >>= bindVal fc uid
      InstHole kind => emitHole fc nd kind srcs >>= bindVal fc uid
      InstFrameOp kind n => emitFrameOp ctx nd kind n srcs >>= bindVal fc uid
      InstExtCall (RustCall key) => emitRust fc nd key srcs >>= bindVal fc uid
      InstExtCall (BuiltinCall sym) => case (sym, srcs) of
          (SymBigCmp, [va, vb]) => emitBigCmp fc nd cmp va vb
          _ => emitExtCall ctx nd sym srcs >>= bindVal fc uid

  emitStmtsList : List RegionNode -> FnCtx s -> List UOpNode -> List UOpId ->
                  RegionExit s -> ST s ()
  emitStmtsList remRgns fc rev [] retMode = emitPlainStmts remRgns fc (plainIds [] rev) retMode
  emitStmtsList remRgns fc rev (endUid :: rest) retMode = do
    let ctx = fc.emit
    current <- lookupNatMap fc.scratch.nodeMap endUid
    let Nothing = current >>= pendingUnpack rev
      | Just n => emitStmtsList remRgns fc (n :: rev) rest retMode
    case !(findUnpackST fc rev current) of
      Just (xId, kt, preStmts, fdups, isReset) => do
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
      Nothing => emitPlainStmts remRgns fc (plainIds [endUid] rev) retMode
    emitStmtsList remRgns fc [] rest retMode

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
      Left (ErrInvalidDeclOffset r) => recordError fc.emit.mod (ErrBadChildRegion rn.rgnId r)
      Right items => runs [] items
    where
      flush : List UOpId -> ST s ()
      flush us = emitStmtsList remRgns fc [] us retMode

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
      | Nothing => do recordError ctx.mod (ErrMissingRegion rid); pure []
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
      | Nothing => recordError fc.emit.mod (ErrMissingRegion treeRoot)
    order <- bfsRegionOrderST fc treeRoot
    blocks <- setupRegionBlocks fc treeRoot retMode order []
    emitRegionBodies remRgns fc blocks retMode

-- Only the first edge can license fusion. A second edge removes it for good.
observeCmp : FnScratch s -> UOpNode -> UOpId -> ST s ()
observeCmp sc user u = do
  Just use <- lookupNatMap sc.comparisons u | Nothing => pure ()
  let full = deleteNatMap sc.comparisons u
  let UnusedCmp = use | _ => full
  let [a, b] = user.src | _ => full
  Just z <- lookupNatMap sc.nodeMap (if a == u then b else a) | Nothing => full
  let InstConst (CBits W32 Signed 0) = z.instr | _ => full
  case user.instr of
    InstAlu AluEq => insertNatMap sc.comparisons u (EqualAt user.nodeId)
    InstAlu AluNe => insertNatMap sc.comparisons u (UnequalAt user.nodeId)
    _ => full

emitFunctionBody : FnCtx s -> ST s ()
emitFunctionBody fc0 = do
  let fg = fc0.fg
      sc = fc0.scratch
  hasCmp <- foldListST (\seen, n => do
    insertNatMap sc.nodeMap n.nodeId n
    case n.instr of
      InstExtCall (BuiltinCall SymBigCmp) => insertNatMap sc.comparisons n.nodeId UnusedCmp >> pure True
      _ => pure seen) False fg.nodes
  whenST hasCmp (forEachST fg.nodes (\n => forEachST n.src (observeCmp sc n)))
  forEachST fg.regions (\r => do
    insertNatMap sc.rgnMap r.rgnId r
    forEachST r.args (\a => insertNatMap sc.argMap a.argId a)
    forEachST r.decls (\(_, id) => consNatMap sc.bfsChildMap r.rgnId id)
    whenST (r.kind == RgnSwitchArm) $
      whenJustST r.parent (\p => consNatMap sc.bfsChildMap p r.rgnId))
  lowerRegionTreeWith fg.regions fc0 fg.root RMFnReturn

formatParamList : LayoutTable -> List (Ty, OwnershipMode) -> String
formatParamList tbl ps = fastJoinBy ", " (go 0 ps)
  where
    go : Nat -> List (Ty, OwnershipMode) -> List String
    go _ [] = []
    go k ((t, _) :: rest) =
      let attrs = valueAttrs tbl t
      in (showLlvmTy (llvmTy tbl t) ++ (if attrs == "" then " " else " " ++ attrs ++ " ") ++ "%arg" ++ show k)
         :: go (S k) rest

export
localFnAttrs : FnGraph -> List (Bool, String)
localFnAttrs fg =
  let (noFree, noSy) = fnIsNoFree fg
  in [(noFree, "nofree"), (noFree && noSy, "nosync"), (fnIsMustProgress fg, "mustprogress")]

firstRealLoc : List UOpNode -> Maybe Loc
firstRealLoc [] = Nothing
firstRealLoc (nd :: rest) = case nd.instr of
  InstGuard _ _ loc => if loc.file /= "" && loc.line > 0 then Just loc else firstRealLoc rest
  InstCrash _ loc   => if loc.file /= "" && loc.line > 0 then Just loc else firstRealLoc rest
  InstMemoForce loc => if loc.file /= "" && loc.line > 0 then Just loc else firstRealLoc rest
  _                 => firstRealLoc rest

moduleFileFromDispName : String -> Maybe Loc
moduleFileFromDispName disp = case takeUpperMod (forget (split (== '.') disp)) of
  [] => Nothing
  ms => Just (MkLoc (fastJoinBy "/" ms ++ ".idr") 1 1)
  where
    takeUpperMod : List String -> List String
    takeUpperMod (seg :: rs@(_ :: _)) = case unpack seg of
      (c0 :: _) => if c0 >= 'A' && c0 <= 'Z' then seg :: takeUpperMod rs else []
      []        => []
    takeUpperMod _ = []

-- Hot code calls the overflow entry, so that one also stays out of line.
roleTier : FrameRole -> (FnOptTier, Bool)
roleTier Direct   = (OptHot, False)
roleTier Overflow = (OptColdSize, True)
roleTier Shadowed = (OptColdSize, False)
roleTier Shared   = (OptSize, False)

definition : FnCtx s -> ST s String
definition fc = do
  let mod = fc.emit.mod
      fg = fc.fg
      (fnTier, fnNoInline) = roleTier (factAt mod.opts.frameRoles fg.fnId)
  define <- defineFn mod fnTier fnNoInline (localFnAttrs fg)
  let dispName = displayFnName fg.fnName
      mDbgLoc  = if isJust mod.debugCtx then firstRealLoc fg.nodes <|> moduleFileFromDispName dispName else Nothing
  (dbgHdr, dbgLoc) <- attachFnDebug mod dispName fg.fnName mDbgLoc
  let qual = case (mod.shardRole, mod.product) of
               (ShardSingle, ProgramImage) => "internal dso_local "
               (ShardSingle, LibraryImage _) => "dso_local "
               _ => "dso_local hidden "
      ra   = case valueAttrs mod.layouts fg.retTy of "" => ""; a => a ++ " "
      hdr  = "\n" ++ define (qual ++ showCC mod.opts.target.hw fc.fnCC ++ ra ++ showLlvmTy (llvmTy mod.layouts fg.retTy)
             ++ " " ++ llvmGlobalRef fg.fnName ++ "(" ++ formatParamList mod.layouts fg.params ++ ")") dbgHdr
  emitFunctionBody fc
  pure (fastConcat (hdr :: !(finishBlocks fc.emit dbgLoc)))

export
data FunctionSection : (0 mod : ModCtx s) -> Type where
  Compiled : {0 mod : ModCtx s} -> STVec s String -> FunctionSection mod

export
drainFunctions : {0 mod : ModCtx s} -> FunctionSection mod -> List String -> ST s (List String)
drainFunctions (Compiled bodies) = drainBackST bodies (\_, body, acc => pure (body :: acc))

export
emitAssignedFunctions : (mod : ModCtx s) -> ST s (FunctionSection mod)
emitAssignedFunctions mod = do
  bodies <- newSTVec (max 16 (length mod.shard.fnEntries))
  forAssigned mod (\fc => definition fc >>= ignore . pushSTVec bodies)
  pure (Compiled bodies)
