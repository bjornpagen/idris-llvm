-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Ordered region lowering, local scalar materialization and typed transfers.
module UOp.Emit.LLVM.Control

import Data.List
import Data.List1
import Data.Maybe
import Data.SortedMap as SM
import Data.SortedSet as SS
import Data.String
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.DisplayName
import UOp.Emit.LLVM.Shard
import UOp.Emit.LLVM.PieceLayout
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
import UOp.Switch
import UOp.Pass.Layout
import UOp.Pass.STTables
import UOp.TargetProofs
import UOp.Literal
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
      (rtSym, args) : (RtSym, List LlvmVal) = case payload of
        UserMessage msg => (RtCrashMsg, [msg, plTxt])
        ExitStatus n    => (RtCrashOp, [code CrashExitStatusOutOfRange, n, plTxt])
        BareCrash cause => (RtCrashAt, [code cause, plTxt])
  sym <- declRtSym ctx.mod rtSym
  ignore (emitRuntime ctx sym args)

-- A recipe first demanded in one switch arm need not dominate another.
-- Only ordered bindings and block arguments outlive the emitting block.

materializeGo : List UOpNode -> FnCtx s -> UOpId -> ST s LlvmVal
materializeListGo : List UOpNode -> FnCtx s -> List UOpId -> ST s (List LlvmVal)

materializeGo bound fc uid = do
  let sc = fc.scratch
  mv <- lookupST sc.vals uid
  case mv of
    Just v  => pure v
    Nothing => do
      mnd <- lookupST sc.nodeMap uid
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
              insertST sc.vals uid val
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
    buildGuardCond ctx i (SignedIndexBelow len) = insideAxis ctx i len
    buildGuardCond ctx v0 (SignedSliceWithin v1 v2) = do
      c0 <- emitICmp ctx "sge" v0 (ci64 0); c1 <- emitICmp ctx "sge" v1 (ci64 0); a0 <- emitBinOp ctx "and" c0 c1
      c2 <- emitICmp ctx "sle" v0 v2; remΔ <- emitBinOp ctx "sub" v2 v0; c3 <- emitICmp ctx "sle" v1 remΔ
      a1 <- emitBinOp ctx "and" c2 c3; emitBinOp ctx "and" a0 a1
    buildGuardCond ctx v0 NonEmptyString = emitRuntime ctx !(declRtSym ctx.mod RtStrBytesLen) [v0] >>= \l => emitICmp ctx "ne" l (ci64 0)
    buildGuardCond ctx v0 FiniteFloat =
      let chk : Nat -> Integer -> ST s LlvmVal
          chk bw m = emitCastInst ctx "bitcast" v0 (LInt bw) >>= \b => emitBinOp ctx "and" b (mkConstInt bw m) >>= \x => emitICmp ctx "ne" x (mkConstInt bw m)
      in case v0.ty of
           LF64 => chk 64 0x7FF0000000000000; LF32 => chk 32 0x7F800000
           LF16 => chk 16 0x7C00; LBF16 => chk 16 0x7F80; _ => failEmitVal ctx (malformed nd)
    buildGuardCond ctx v0 FitsByte = emitICmp ctx "ult" v0 (ci64 256)
    buildGuardCond ctx actual (MatchesTag expected) = emitICmp ctx "eq" actual expected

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
      children <- lookupST sc.bfsChildMap rid
      whenJustST children (\cs => forEachST (reverse cs) (\c => ignore (pushSTVec sc.bfsQueue c)))
      visit sc rest (S i)

-- All three verified transfers send the same simultaneous tuple. Only
-- declared labels have a phi row, including the empty tuple.
emitTransfer : FnCtx s -> UOpNode -> RegionId -> List LlvmVal -> ST s ()
emitTransfer fc nd dest values = do
  let sc = fc.scratch
  Just phis <- lookupST sc.rgnPhis dest
    | Nothing => recordError fc.emit.mod (ErrBadJumpTarget nd.home dest)
  Just block <- lookupST sc.rgnEntryBB dest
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
  Just dest <- lookupST fc.scratch.rgnEntryBB defR
    | Nothing => recordError fc.emit.mod (ErrBadJumpTarget nd.home defR)
  resolve bw dest arms []
  where
    resolve : Nat -> STBlock s -> List (Integer, RegionId) -> List (LlvmVal, STBlock s) -> ST s ()
    resolve _ d [] acc = emitSwitch fc.emit scrut d (reverse acc)
    resolve w d ((k, r) :: rest) acc = do
      Just bb <- lookupST fc.scratch.rgnEntryBB r
        | Nothing => recordError fc.emit.mod (ErrBadJumpTarget nd.home r)
      resolve w d rest ((makeMaskedIntConst w k, bb) :: acc)

-- The ownership verifier already established the probe and payload.
-- A token carried through a frame may no longer name a local reset.
knownTokenCell : FnCtx s -> UOpNode -> ST s (Maybe KnownTag)
knownTokenCell fc nd = case (nd.instr, nd.src) of
  (InstDrop DropToken, [tok]) => do
    Just n <- lookupST fc.scratch.nodeMap tok | Nothing => pure Nothing
    let InstReset (TakeFields s c) = n.instr | _ => pure Nothing
    pure (mkKnownTag fc.emit.mod.layouts s c)
  _ => pure Nothing

-- An inline value owns its payload directly. A proven constructor with
-- one credited slot transfers that credit to its field at the owner's
-- release. A projection alone says nothing about the active tag.
movesInline : FnCtx s -> RegionId -> UOpId -> UOpId -> ST s Bool
movesInline fc r v dropId = do
  Just release <- lookupST fc.nodeMap dropId | Nothing => pure False
  let (InstDrop DropFull, [x]) = (release.instr, release.src) | _ => pure False
  Just field <- lookupST fc.nodeMap v | Nothing => pure False
  let (InstField sid cid i, [owner]) = (field.instr, field.src) | _ => pure False
  let layouts = fc.emit.mod.layouts
  let Just si = findSum sid layouts | Nothing => pure False
  let False = x /= owner || sumHasHeapCell si.repr | True => pure False
  let Just cl = findCtor cid si | Nothing => pure False
  let [slot] = filter (requiresCredit layouts . (.ty)) (ctorFields cl) | _ => pure False
  let True = slot.logicalIdx == i | False => pure False
  case si.ctors of
    [_] => pure True
    [_, _] => do
      Just rn <- lookupST fc.rgnMap r | Nothing => pure False
      let Just pr = rn.parent | Nothing => pure False
      Just ([arm], defR) <- switchOnTagST (lookupST fc.nodeMap) (const (pure Nothing)) (lookupST fc.rgnMap) pr x
        | _ => pure False
      pure (armCtor 2 r [arm] defR == Just cid)
    _ => pure False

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
          heaps <- emitICmp ctx "ne" low (ci64 0)
          emitIfValue ctx heaps (boolVal (not same)) "bigeq.slow" $ do
            value <- ordering
            emitICmp ctx (if same then "eq" else "ne") value (ci32 0)
        bindVal fc user result
        insertST fc.scratch.comparisons user FusedCmp
  in case use of
    Just (EqualAt user) => decide user True
    Just (UnequalAt user) => decide user False
    _ => ordering >>= bindVal fc nd.nodeId

-- An application can survive inlining as a function, or as a scalar
-- expression whose only free variable must be the granted input.
data WordKernel : ModCtx s -> Type where
  ClosedWord : FnEmitSig ownerMod.uir -> WordKernel ownerMod
  InlineWord : (fc : FnCtx s) -> (0 same : fc.emit.mod = ownerMod) ->
               UOpId -> UOpId -> List UOpNode -> WordKernel ownerMod

inlineWord : (fc : FnCtx s) -> UOpId -> UOpId -> Maybe (WordKernel fc.emit.mod)
inlineWord fc input result = do
  let table = SM.fromList (map (\n => (n.nodeId, n)) fc.fg.nodes)
      ready = \(seen, _), u => u == input || SS.contains u seen
      save : UOpNode -> (SS.SortedSet UOpId, List UOpNode) -> Either () (SS.SortedSet UOpId, List UOpNode)
      save n (seen, rev) = if isManagedTy n.ty then Left () else Right (SS.insert n.nodeId seen, n :: rev)
  Right (_, rev) <- pure (foldRecipes fc.fg.nodes (\u => SM.lookup u table) ready (const ()) save [result] (SS.empty, []))
    | _ => Nothing
  Just (InlineWord fc Refl input result (reverse rev))

applyWord : (ctx : EmitCtx s) -> WordKernel ctx.mod -> LlvmVal -> ST s LlvmVal
applyWord ctx (ClosedWord sig) x = emitWorker ctx sig [x]
applyWord ctx (InlineWord fc same input result recipe) x = do
  let sub = atHelper fc ctx same
  withInlineScope sub $ do
    bindVal sub input x
    forEachST recipe (\n => emitScalar sub n !(materializeSrcs sub n) >>= bindVal sub n.nodeId)
    materializeVal sub result

-- One granted root submits exactly one non-stealable register. Workers
-- without that home sleep in next until shutdown. The second pull publishes
-- the one piece and drains the runner before it can be retired.
pullRegister : (ctx : EmitCtx s) -> WordKernel ctx.mod -> LlvmVal -> ST s ()
pullRegister ctx kernel runner = do
  next <- declRtSym ctx.mod RtOrderedNext
  piece <- emitRuntime ctx next [runner]
  present <- emitICmp ctx "ne" piece nullPtr
  emitIfTrue ctx present "home" $ do
    x <- loadAt ctx lI64 piece wordBytes wordBytes
    y <- applyWord ctx kernel x
    storeAt ctx y piece (3 * wordBytes) wordBytes
    ignore (emitRuntime ctx next [runner])

-- The ordered ABI returns a status and a payload in a caller-owned
-- structure. Read the payload only in the successful arm.
ordered : EmitCtx s -> LlvmVal -> RtSym -> List LlvmVal -> ST s LlvmVal
ordered ctx out op args = do
  ignore (emitRuntime ctx !(declRtSym ctx.mod op) (out :: args))
  status <- loadAt ctx lI32 out 0 4
  emitCastInst ctx "zext" status lI64

ifAccepted : EmitCtx s -> LlvmVal -> ST s LlvmVal -> ST s LlvmVal
ifAccepted ctx status step = do
  ok <- emitICmp ctx "eq" status (ci64 0)
  emitIfValue ctx ok status "accepted" step

addressRegister : (ctx : EmitCtx s) -> WordKernel ctx.mod -> LlvmVal ->
                  LlvmVal -> LlvmVal -> LlvmVal -> LlvmVal -> ST s LlvmVal
addressRegister ctx kernel entry width home x buf = do
  slot <- emitEntryAlloca ctx "domain" lPtr wordBytes
  out <- emitEntryAlloca ctx "outcome" orderedOutcome wordBytes
  storeAt ctx nullPtr slot 0 wordBytes
  w <- emitCastInst ctx "trunc" width lI32
  h <- emitCastInst ctx "trunc" home lI32
  opened <- ordered ctx out RtOrderedOpen [slot, entry, w, w, h]
  ifAccepted ctx opened $ do
    sent <- ordered ctx out RtOrderedAddress [slot, w, ci32 0, nullPtr, h, x]
    status <- ifAccepted ctx sent $ do
      runner <- loadAt ctx lPtr out 16 wordBytes
      pullRegister ctx kernel runner
      finished <- ordered ctx out RtOrderedFinish [runner]
      ifAccepted ctx finished $ do
        arrived <- loadAt ctx lI32 out 24 4
        rightHome <- emitICmp ctx "eq" arrived h
        emitIfValue ctx rightHome (ci64 6) "arrived" $ do
          answer <- loadAt ctx lI64 out 8 wordBytes
          storeAt ctx answer buf (arrayHeaderBytes TBuffer) 1
          pure (ci64 0)
    closed <- ordered ctx out RtOrderedClose [slot]
    ifAccepted ctx closed (pure status)

isPhysicalReplyCall : RustRegistry -> Instruction -> Bool
isPhysicalReplyCall reg (InstExtCall (RustCall key)) =
  maybe False (\l => l.symbol == "idris_rt_physical_reply") (resolveImport reg key)
isPhysicalReplyCall _ _ = False

isPhysicalInputCall : RustRegistry -> Instruction -> Bool
isPhysicalInputCall reg (InstExtCall (RustCall key)) =
  maybe False (\l => l.symbol == "idris_rt_physical_input") (resolveImport reg key)
isPhysicalInputCall _ _ = False

-- The input marker, its application and its reply form one ordered
-- transfer. No intervening owner computation may stand in for a worker.
physical : (fc : FnCtx s) -> UOpNode -> Maybe UOpNode -> UOpNode -> ST s ()
physical fc input application reply = do
  let ctx = fc.emit
      bad = rejectPhysical ctx.mod
  True <- pure (hwBackend ctx.mod.opts.target.hw == BackendCpu) | False => bad
  let [raw] = input.src | _ => bad
  True <- pure (isPhysicalReplyCall ctx.mod.opts.rustImports reply.instr) | False => bad
  let [wid, pos, arg, result, dst] = reply.src | _ => bad
  True <- pure (arg == input.nodeId) | False => bad
  Just kernel <- pure (resolve arg result application) | Nothing => bad
  entry <- emitHelperFn fc.emit.mod (physicalEntry fc.fg reply) lPtr "" [plainAbi lPtr] CCC OptHot True
    (\worker, same, args => do
      let [start] = args | _ => rejectPhysical worker.mod
      runner <- emitRuntime worker !(declRtSym worker.mod RtOrderedAttach) [start]
      pullRegister worker (replace {p = WordKernel} (sym same) kernel) runner
      ignore (emitRuntime worker !(declRtSym worker.mod RtOrderedLeave) [runner])
      emitRet worker nullPtr)
  width <- materializeVal fc wid
  home <- materializeVal fc pos
  x <- materializeVal fc raw
  buf <- materializeVal fc dst
  len <- loadAt ctx lI64 buf cellHeaderBytes wordBytes
  space <- emitICmp ctx "uge" len (ci64 wordBytes)
  fits <- emitICmp ctx "ule" width (ci64 4294967295)
  inside <- emitICmp ctx "ult" home width
  valid <- emitBinOp ctx "and" fits inside
  status <- emitIfValue ctx space (ci64 6) "reply" $
    emitIfValue ctx valid (ci64 1) "width" $
      addressRegister fc.emit kernel (mkConst lPtr (helperRef entry)) width home x buf
  bindVal fc reply.nodeId status
  where
    scalar : UOpNode -> Bool
    scalar n = case n.instr of
      InstReturn => True
      _ => floatingRecipe n && not (isManagedTy n.ty)

    resolve : UOpId -> UOpId -> Maybe UOpNode -> Maybe (WordKernel fc.emit.mod)
    resolve arg result Nothing = inlineWord fc arg result
    resolve arg result (Just call) = do
      let InstCall fid _ = call.instr | _ => Nothing
      True <- pure (call.src == [arg] && result == call.nodeId) | False => Nothing
      kernel <- factAt fc.emit.mod.fnSigs fid
      True <- pure (all scalar kernel.graph.nodes) | False => Nothing
      Just (ClosedWord kernel)

mutual
  emitNodeWith : List RegionNode -> FnCtx s -> UOpId -> RegionExit s -> ST s ()
  emitNodeWith remRgns fc uid retMode = do
    Just nd <- lookupST fc.scratch.nodeMap uid
      | Nothing => recordError fc.emit.mod (ErrMissingNode uid)
    emitKnown remRgns fc nd retMode

  emitKnown : List RegionNode -> FnCtx s -> UOpNode -> RegionExit s -> ST s ()
  emitKnown remRgns fc nd retMode = do
    let uid = nd.nodeId
    -- Floating consumers find the value in the usual scoped SSA table.
    -- A scheduled one must have been discharged by its own producer.
    case (nd.instr, !(lookupST fc.scratch.comparisons uid)) of
      (InstAlu _, Just FusedCmp) => unlessST !(containsST fc.scratch.vals uid) (invalid fc nd)
      (_, cmp) => emitScheduled remRgns fc nd cmp retMode

  emitScheduled : List RegionNode -> FnCtx s -> UOpNode -> Maybe CmpUse -> RegionExit s -> ST s ()
  emitScheduled remRgns fc nd cmp retMode = do
    let ctx = fc.emit
        uid = nd.nodeId
    srcs <- materializeSrcs fc nd
    let invoke : CallKind -> FnId -> ST s ()
        invoke kind fn = case factAt fc.emit.mod.fnSigs fn of
          Nothing => recordError fc.emit.mod (ErrTypeMismatch uid (TCRUnknownCallee fn))
          Just sig => case kind of
            DirectCall => emitWorker fc.emit sig srcs >>= bindVal fc uid
            TailCall => case retMode of
              RMFnReturn => emitTailReturn fc sig srcs
              RMInlineExit _ => emitWorker fc.emit sig srcs >>= emitExitVal fc.emit retMode
        withFirstSrc : (LlvmVal -> Ty -> ST s ()) -> ST s ()
        withFirstSrc k = do
          Just (v, ty) <- firstSrcWithTy fc nd srcs | Nothing => pure ()
          k v ty
        lowerSub : LowerRegionFn s
        lowerSub = case remRgns of
          [] => \c, r, _ => recordError c.emit.mod (ErrCyclicRegionTree r)
          _ :: rest => lowerRegionTreeWith rest
    case nd.instr of
      InstConst _ => emitScalar fc nd srcs >>= bindVal fc uid
      InstAlu _   => emitScalar fc nd srcs >>= bindVal fc uid
      InstCast _  => emitScalar fc nd srcs >>= bindVal fc uid
      InstWhere   => emitScalar fc nd srcs >>= bindVal fc uid
      InstJump dest => emitTransfer fc nd dest srcs
      InstSwitch arms d => case srcs of [v] => emitChoice fc nd v arms d; _ => invalid fc nd
      InstReturn => case srcs of [] => emitExitVal ctx retMode unitVal; [rv] => emitExitVal ctx retMode rv; _ => invalid fc nd
      InstCall fn _ => invoke DirectCall fn
      InstTailCall fn _ => invoke TailCall fn
      InstGuard kind cc loc => emitGuard fc nd kind cc loc srcs >>= bindVal fc uid
      InstCrash cc loc => maybe (invalid fc nd) (\p => emitCrashCall fc loc p >> emitUnreachable ctx) (crashPayload cc srcs)
      InstField sid cid fidx => case srcs of [cell] => emitField ctx nd sid cid fidx cell >>= bindVal fc uid; _ => invalid fc nd
      InstTag => case srcs of [cell] => emitTag fc nd cell >>= bindVal fc uid; _ => invalid fc nd
      InstArrayIndex => emitArrayIndex fc nd (materializeVal fc) (checkArray fc) >>= bindVal fc uid
      InstArrayView _ => emitArrayView fc nd
      InstCon sid cid formation => emitCon ctx nd sid cid formation srcs >>= bindVal fc uid
      InstLambda _ _ => misplaced fc nd; InstApply => misplaced fc nd
      InstMemoDelay _ _ => misplaced fc nd; InstMemoForce _ => misplaced fc nd; InstShuffle _ => misplaced fc nd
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
      InstDup => withFirstSrc (\v, ty => emitDup ctx v ty >> bindVal fc uid unitVal)
      InstDrop dk => withFirstSrc (\v, ty => do
        tag <- knownTokenCell fc nd
        case tag of
          Just kt => freeSumCell ctx v kt.sumId kt.ctor
          Nothing => emitDropOfTy ctx v ty dk
        bindVal fc uid unitVal)
      InstIsUnique => withFirstSrc (\v, ty => emitIsUnique ctx v ty >>= bindVal fc uid)
      InstReset mode => withFirstSrc (\v, ty => case mode of
        TakeFields _ _ => bindVal fc uid v
        ReleaseFields => emitReset ctx v ty >>= bindVal fc uid)
      InstReuse sid cid plan => emitReuse ctx nd sid cid plan srcs >>= bindVal fc uid
      InstHole kind => emitHole fc nd kind srcs >>= bindVal fc uid
      InstFrameOp kind n => emitFrameOp ctx nd kind n srcs >>= bindVal fc uid
      InstExtCall (RustCall key) =>
        case (maybe "" (.symbol) (resolveImport ctx.mod.opts.rustImports key), srcs) of
          ("idris_rt_physical_link", []) => bindVal fc uid (ci64 1)
          -- An input alone can also occur in a shared IO dispatcher.
          -- It is an identity and never grants admission on its own.
          ("idris_rt_physical_input", [x]) => bindVal fc uid x
          ("idris_rt_physical_reply", _) => rejectPhysical ctx.mod
          _ => emitRust fc nd key srcs >>= bindVal fc uid
      InstExtCall (BuiltinCall sym) => case (sym, srcs) of
          (SymBigCmp, [va, vb]) => emitBigCmp fc nd cmp va vb
          _ => emitExtCall ctx nd sym srcs >>= bindVal fc uid

  emitPlainStmts : List RegionNode -> FnCtx s -> List UOpId ->
                   RegionExit s -> ST s ()
  emitPlainStmts _ _ [] _ = pure ()
  emitPlainStmts remRgns fc (s :: ss) retMode = do
    Just nd <- lookupST fc.nodeMap s | Nothing => recordError fc.emit.mod (ErrMissingNode s)
    let reg = fc.emit.mod.opts.rustImports
    if isPhysicalInputCall reg nd.instr
      then case ss of
        [] => emitKnown remRgns fc nd retMode
        a :: more => do
          Just first <- lookupST fc.nodeMap a | Nothing => recordError fc.emit.mod (ErrMissingNode a)
          if isPhysicalReplyCall reg first.instr
            then physical fc nd Nothing first >> emitPlainStmts remRgns fc more retMode
            else case more of
              b :: rest => do
                Just reply <- lookupST fc.nodeMap b | Nothing => recordError fc.emit.mod (ErrMissingNode b)
                physical fc nd (Just first) reply
                emitPlainStmts remRgns fc rest retMode
              [] => rejectPhysical fc.emit.mod
      else case ss of
        [] => emitKnown remRgns fc nd retMode
        d :: rest => do
          transfer <- case (nd.instr, nd.src) of
            (InstDup, [v]) => movesInline fc nd.home v d
            _ => pure False
          if transfer
            then bindVal fc s unitVal >> bindVal fc d unitVal >> emitPlainStmts remRgns fc rest retMode
            else emitKnown remRgns fc nd retMode >> emitPlainStmts remRgns fc ss retMode

  emitSpine : List RegionNode -> FnCtx s -> RegionNode ->
              RegionExit s -> ST s ()
  emitSpine remRgns fc rn retMode = case rn.decls of
    [] => emitPlainStmts remRgns fc rn.stmts retMode
    _ => case orderedSpine rn of
      Left (ErrInvalidDeclOffset r) => recordError fc.emit.mod (ErrBadChildRegion rn.rgnId r)
      Right items => emitPlainStmts remRgns fc (mapMaybe (\case Execute u => Just u; Declare _ => Nothing) items) retMode

  setupRegionBlocks : FnCtx s -> RegionId -> RegionExit s -> List RegionId ->
                      List (RegionNode, STBlock s) -> ST s (List (RegionNode, STBlock s))
  setupRegionBlocks _ _ _ [] acc = pure (reverse acc)
  setupRegionBlocks fc treeRoot retMode (rid :: rest) acc = do
    let ctx  = fc.emit
        lays = ctx.mod.layouts
        sc   = fc.scratch
    Just rn <- lookupST sc.rgnMap rid
      | Nothing => do recordError ctx.mod (ErrMissingRegion rid); pure []
    block <- ifST (rid == fc.fg.root && returnsToCaller retMode)
      (do entry <- getInsertBlock ctx
          insertST sc.rgnEntryBB rid entry
          bindFnParams (snd (numberAbiParams (map (.abi) fc.fnSig.params))) rn.args
          pure entry)
      (do mExist <- ifST (rid == treeRoot && not (returnsToCaller retMode))
                      (lookupST sc.rgnEntryBB rid) (pure Nothing)
          b <- case mExist of
                 Just existing => pure existing
                 Nothing => do nb <- mkBB ctx ("r" ++ show rid); insertST sc.rgnEntryBB rid nb; pure nb
          whenST (isLabelKind rn.kind) $ do
            phis <- createRegionPhis ctx lays b rn.args []
            insertST sc.rgnPhis rid phis
          pure b)
    setupRegionBlocks fc treeRoot retMode rest ((rn, block) :: acc)
    where
      bindFnParams : List LlvmVal -> List BlockArg -> ST s ()
      bindFnParams (v :: vs) (a :: ps) = bindVal fc a.argId v >> bindFnParams vs ps
      bindFnParams [] [] = pure ()
      bindFnParams _ _ = recordHelperError fc.emit.mod fc.fg.fnName

      createRegionPhis : EmitCtx s -> LayoutTable -> STBlock s -> List BlockArg -> List (STPhi s) -> ST s (List (STPhi s))
      createRegionPhis _ _ _ [] acc = pure (reverse acc)
      createRegionPhis ctx t b (a :: ps) acc = case llvmTyChecked ctx.mod a.argTy of
        Left err => recordError ctx.mod err >> pure []
        Right lt => do
          (phiId, phiVal) <- createPhiIn ctx b lt ("v" ++ show a.argId)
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
      forRangeST mark end (\_ => do u <- popSTVec sc.recipes; whenJustST u (deleteST sc.vals))
      emitRegionBodies remRgns fc rest retMode

  lowerRegionTreeWith : List RegionNode -> FnCtx s -> RegionId ->
                        RegionExit s -> ST s ()
  lowerRegionTreeWith remRgns fc treeRoot retMode = do
    Just _ <- lookupST fc.scratch.rgnMap treeRoot
      | Nothing => recordError fc.emit.mod (ErrMissingRegion treeRoot)
    order <- bfsRegionOrderST fc treeRoot
    blocks <- setupRegionBlocks fc treeRoot retMode order []
    emitRegionBodies remRgns fc blocks retMode

-- Only the first edge can license fusion. A second edge removes it for good.
observeCmp : FnScratch s -> UOpNode -> UOpId -> ST s ()
observeCmp sc user u = do
  Just use <- lookupST sc.comparisons u | Nothing => pure ()
  let full = deleteST sc.comparisons u
  let UnusedCmp = use | _ => full
  let [a, b] = user.src | _ => full
  Just z <- lookupST sc.nodeMap (if a == u then b else a) | Nothing => full
  let InstConst (CBits W32 Signed 0) = z.instr | _ => full
  case user.instr of
    InstAlu AluEq => insertST sc.comparisons u (EqualAt user.nodeId)
    InstAlu AluNe => insertST sc.comparisons u (UnequalAt user.nodeId)
    _ => full

emitFunctionBody : FnCtx s -> ST s ()
emitFunctionBody fc0 = do
  let fg = fc0.fg
      sc = fc0.scratch
  hasCmp <- foldListST (\seen, n => do
    insertST sc.nodeMap n.nodeId n
    case n.instr of
      InstExtCall (BuiltinCall SymBigCmp) => insertST sc.comparisons n.nodeId UnusedCmp >> pure True
      _ => pure seen) False fg.nodes
  whenST hasCmp (forEachST fg.nodes (\n => forEachST n.src (observeCmp sc n)))
  forEachST fg.regions (\r => do
    insertST sc.rgnMap r.rgnId r
    forEachST r.args (\a => insertST sc.argMap a.argId a)
    forEachST r.decls (\(_, id) => consNatMap sc.bfsChildMap r.rgnId id)
    whenST (r.kind == RgnSwitchArm) $
      whenJustST r.parent (\p => consNatMap sc.bfsChildMap p r.rgnId))
  lowerRegionTreeWith fg.regions fc0 fg.root RMFnReturn

definition : FnCtx s -> ST s String
definition fc = do
  let mod = fc.emit.mod
      sig = fc.fnSig
      fg = fc.fg
  define <- defineFn mod fg.fnName sig.optTier sig.noInline (localFnAttrList sig.localAttrs)
  let dispName = displayFnName fg.fnName
      mDbgLoc  = if isJust mod.debugCtx then functionPlace fg else Nothing
  (dbgHdr, dbgLoc) <- attachFnDebug mod dispName fg.fnName mDbgLoc
  let hdr = "\n" ++ define (formatFnHeader mod.opts.target.hw sig.linkage sig.cc sig.ret
                                           sig.globalRef (fst (numberAbiParams (map (.abi) sig.params)))) dbgHdr
  emitFunctionBody fc
  pure (fastConcat (hdr :: !(finishBlocks fc.emit dbgLoc)))

export
data FunctionSection : (0 mod : ModCtx s) -> Type where
  Compiled : {0 mod : ModCtx s} -> STVec s String -> FunctionSection mod

export
drainFunctions : {0 mod : ModCtx s} -> FunctionSection mod -> List String -> ST s (List String)
drainFunctions (Compiled bodies) = drainBackST bodies (\_, text, acc => pure (text :: acc))

export
emitAssignedFunctions : (mod : ModCtx s) -> ST s (FunctionSection mod)
emitAssignedFunctions mod = do
  bodies <- newSTVec (max 16 (length mod.shard.fnIds))
  forAssigned mod (\fc => definition fc >>= ignore . pushSTVec bodies)
  pure (Compiled bodies)
