-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| A closed dispatch loop serves both movable intervals and home-bound
||| updates. The parent retains the environment until publication.
module UOp.Emit.LLVM.Ordered

import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.Emit.LLVM.Constants
import UOp.Emit.LLVM.Control
import UOp.Emit.LLVM.Drop
import UOp.Emit.LLVM.PieceLayout
import UOp.Emit.LLVM.RcFast
import UOp.Emit.LLVM.ScalarOps
import UOp.Emit.LLVM.Types
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Layout
import UOp.Pass.Loan
import UOp.Pass.Ordered
import UOp.Pass.Pipeline
import UOp.Pass.STTables
import UOp.Types

%hide Prelude.(>>)
%default total

export
orderedAt : (mod : ModCtx s) -> (i : Nat) ->
            Maybe (Assigned mod.uir mod.layouts (Route mod.uir mod.layouts) i)
orderedAt mod i = assignedAt i (workers mod.dispatch)

domain : LlvmVal
domain = mkConst lPtr "@__idris_domain"

callRt : EmitCtx s -> String -> LlvmTy -> List LlvmVal -> ST s LlvmVal
callRt ctx name ty args = do
  sym <- declRt ctx.mod ("idris_rt_" ++ name) ty (map (.ty) args) EffDefault False False False
  emitCall ctx CCC ty sym args

-- Only an exact linked job supplies this graph. The private entry has
-- no counter parameters, so its zero seed is independent of all callers.
emitScan : (mod : ModCtx s) -> OrderedJob mod.uir mod.layouts (Route mod.uir mod.layouts) -> ST s ()
emitScan mod job = case (workerABI job).invocation of
  OnList _ _ _ _ (IntoCell _ body make _ {counted}) => do
    let name = scanName (workerABI job).mapId
    Nothing <- pure (smLookup name mod.fnSigByName)
      | Just _ => recordError mod "ordered scan name collides with a function"
    _ <- emitHelperFn mod name lPtr "" [(lPtr, ""),(lPtr, "")] CCC OptHot False
      (\ctx, params => case params of
         [input,ptr] => emitFunctionBody ctx body CCC (ReservedCell make input ptr {counted})
         _ => recordError mod "scan lost its input or destination")
    pure ()
  _ => pure ()

-- Direct calls and claimed intervals share the original argument order.
readItem : EmitCtx s -> WorkerABI -> Spine -> LlvmVal -> ST s LlvmVal
readItem ctx abi src xs =
  loadInv ctx (llvmTy ctx.mod.layouts abi.inputTy) xs src.item.byteOffset (alignBytes src.item.align)

emitRow : EmitCtx s -> WorkerABI -> FnEmitSig -> Maybe LlvmVal -> Spine -> LlvmVal -> ST s LlvmVal
emitRow ctx abi sig env src xs = do
  x <- readItem ctx abi src xs
  let args = case env of
        Just e => [e, x]
        Nothing => [x]
  emitCallRef ctx sig.cc sig.retTy sig.globalRef args

-- Reservation creates the whole result spine before publishing any work.
-- This leaf exclusively initializes the cells paired with its input interval.
-- The links stay untouched, including the edge into the next interval.
emitInterval : EmitCtx s -> LlvmVal -> BlockId -> WorkerABI -> FnEmitSig ->
               Maybe LlvmVal -> Spine -> Spine -> Production -> ST s ()
emitInterval ctx piece done abi sig env src dst produce = do
  first <- loadAt ctx lPtr piece (pieceOffset FirstCell) 8
  stop <- loadAt ctx lPtr piece (pieceOffset StopCell) 8
  head <- loadAt ctx lPtr piece (pieceOffset HeadLink) 8
  entry <- getInsertBlock ctx
  loop <- mkBB ctx "piece"
  emitBr ctx loop
  setInsertPoint ctx loop
  (p, xs) <- createPhi ctx lPtr "xs"
  (q, raw) <- createPhi ctx lPtr "output"
  addPhiIncoming ctx p first entry
  addPhiIncoming ctx q head entry
  rest <- loadInv ctx lPtr xs src.link.byteOffset 8
  result <- emitLaunderInvGroup ctx raw
  y <- case produce of
    ByValue => emitRow ctx abi sig env src xs
    IntoCell selector _ _ _ => do
      x <- readItem ctx abi src xs
      input <- emitField ctx selector x
      ptr <- loadAt ctx lPtr result dst.item.byteOffset 8
      emitCall ctx CCC lPtr (scanName abi.mapId) [input, ptr]
  storeAt ctx (ci32 1) result 0 4
  storeCtorTag ctx result dst.cell
  storeInv ctx y result dst.item.byteOffset (alignBytes dst.item.align)
  tail <- loadAt ctx lPtr result dst.link.byteOffset 8
  addPhiIncoming ctx p rest loop
  addPhiIncoming ctx q tail loop
  more <- emitICmp ctx "ne" rest stop
  emitCondBr ctx more loop done

emitPiece : (ctx : EmitCtx s) -> LlvmVal -> BlockId -> OrderedJob ctx.mod.uir ctx.mod.layouts (Route ctx.mod.uir ctx.mod.layouts) -> ST s ()
emitPiece ctx piece done job = do
  let abi = workerABI job
  Just sig <- readSTVec ctx.mod.fnSigsByIdx abi.workerId
    | Nothing => recordError ctx.mod "missing ordered worker"
  let loadEnv = do
        saved <- loadAt ctx lPtr piece (pieceOffset CapturePtr) 8
        loadAt ctx (llvmTy ctx.mod.layouts abi.captures) saved 0 8
      readEnv : Maybe OwnershipMode -> ST s (Maybe LlvmVal)
      readEnv = maybe (pure Nothing) (\_ => Just <$> loadEnv)
  case abi.invocation of
    OnList src dst mode _ produce => do
      env <- readEnv mode
      emitInterval ctx piece done abi sig env src dst produce
    OnHome _ => do
      env <- loadEnv
      state <- loadAt ctx lI64 piece (pieceOffset FirstCell) 8
      next <- emitCallRef ctx sig.cc sig.retTy sig.globalRef [env, state]
      storeAt ctx next piece (pieceOffset HeadLink) 8
      emitBr ctx done

dispatch : EmitCtx s -> LlvmVal -> ST s ()
dispatch ctx runner = do
  again <- mkBB ctx "pull"
  branch <- mkBB ctx "dispatch"
  stop <- mkBB ctx "drained"
  bad <- mkBB ctx "bad.family"
  emitBr ctx again
  setInsertPoint ctx again
  piece <- callRt ctx "ordered_next" lPtr [runner]
  present <- emitICmp ctx "ne" piece nullPtr
  emitCondBr ctx present branch stop
  setInsertPoint ctx branch
  family <- loadAt ctx lI32 piece (pieceOffset FamilyId) 4
  labels <- mapListST (\job => do
    bb <- mkBB ctx "family"
    pure (job, bb)) (workers ctx.mod.dispatch)
  emitSwitch ctx family bad (map (\(job, bb) => (ci32 (workerABI job).mapId, bb)) labels)
  setInsertPoint ctx bad
  fail <- declRt ctx.mod "idris_rt_panic" lVoid [] EffDefault True True False
  _ <- emitCall ctx CCC lVoid fail []
  emitUnreachable ctx
  forEachST labels (\(job, bb) => do
    setInsertPoint ctx bb
    emitPiece ctx piece again job)
  setInsertPoint ctx stop
  emitRetVoid ctx

export
emitOrderedDomain : ModCtx s -> ST s ()
emitOrderedDomain mod =
 let jobs = workers mod.dispatch in
 unlessST (null jobs) $ do
  addGlobal mod "@__idris_domain = internal global ptr null, align 8"
  forEachST jobs (emitScan mod)
  drain <- emitHelperFn mod pullName lVoid "" [(lPtr, "")] CCC OptHot False
    (\ctx, args => case args of
      [runner] => dispatch ctx runner
      _ => recordError ctx.mod "invalid ordered runner")
  _ <- emitHelperFn mod workerName lPtr "" [(lPtr, "")] CCC OptHot False
    (\ctx, args => case args of
      [arg] => do
        runner <- callRt ctx "ordered_attach" lPtr [arg]
        _ <- emitCall ctx CCC lVoid drain [runner]
        _ <- callRt ctx "ordered_leave" lVoid [runner]
        emitRet ctx nullPtr
      _ => recordError ctx.mod "invalid ordered thread entry")
  pure ()

export
closeOrderedDomain : EmitCtx s -> ST s ()
closeOrderedDomain ctx = whenST (not (null (workers ctx.mod.dispatch))) $ do
  _ <- callRt ctx "ordered_close" lVoid [domain]
  pure ()

launchArgs : WorkerABI -> LlvmVal -> List LlvmVal -> List LlvmVal
launchArgs abi slot payload =
  domain :: mkConst lPtr (llvmGlobalRef workerName) :: ci32 abi.mapId :: slot :: payload

-- Both target and argument count come from the stack planner's view
-- of the worker whose family ID goes into the launch.
begin : EmitCtx s -> (abi : WorkerABI) -> (launch : Launch) ->
        (0 live : launchFor abi.invocation = launch) -> (slot : LlvmVal) ->
        (payload : List LlvmVal) ->
        (0 exact : length (launchArgs abi slot payload) = launchWords launch) ->
        ST s LlvmVal
begin ctx abi launch _ slot payload _ =
  callRt ctx (launchName launch) lPtr (launchArgs abi slot payload)

optionalArg : Nat -> LlvmTy -> Maybe OwnershipMode -> (Maybe (OwnershipMode, LlvmVal), Nat)
optionalArg i _ Nothing = (Nothing, i)
optionalArg i ty (Just mode) = (Just (mode, mkReg ty ("%arg" ++ show i)), S i)

export
emitOrderedJob : {0 i : Nat} -> (ctx : EmitCtx s) ->
                 Assigned ctx.mod.uir ctx.mod.layouts (Route ctx.mod.uir ctx.mod.layouts) i -> ST s ()
emitOrderedJob ctx job =
  let abi = assignedABI job in
  case observe abi.invocation of
    Saw (OnList src dst envMode listMode produce) selected => do
      let (env, inputAt) = optionalArg 1 (llvmTy ctx.mod.layouts abi.captures) envMode
          input = mkReg lPtr ("%arg" ++ show inputAt)
      slot <- capture env
      srcNil <- emitAtomConstant ctx src.sid 0
      dstNil <- emitAtomConstant ctx dst.sid 0
      let bytes = case produce of
            ByValue => 0
            IntoCell _ _ _ cell => ctorTotalBytes cell
      runner <- begin ctx abi BeginMap (cong launchFor selected) slot
        [input, srcNil, ci64 src.link.byteOffset, dstNil, ci64 (ctorTotalBytes dst.cell),
         ci64 dst.link.byteOffset, ci64 dst.item.byteOffset, ci64 bytes, mkReg lI32 "%arg0"] Refl
      _ <- emitCall ctx CCC lVoid pullName [runner]
      result <- callRt ctx "ordered_adopt" lPtr [runner]
      whenST (listMode /= Borrow) (emitDropOfTy ctx input (TSum src.sid) DropFull)
      finish abi env result
    Saw (OnHome envMode) selected => do
      let env = Just (envMode, mkReg (llvmTy ctx.mod.layouts abi.captures) "%arg1")
      slot <- capture env
      runner <- begin ctx abi BeginAddressed (cong launchFor selected) slot
                [mkReg lI32 "%arg0", mkReg lI64 "%arg2"] Refl
      _ <- emitCall ctx CCC lVoid pullName [runner]
      result <- callRt ctx "addressed_finish" lI64 [runner]
      finish abi env result
  where
    capture : Maybe (OwnershipMode, LlvmVal) -> ST s LlvmVal
    capture Nothing = pure nullPtr
    capture (Just (_,env)) = do
      slot <- emitEntryAlloca ctx "capture" env.ty 8
      storeAt ctx env slot 0 8
      pure slot

    finish : WorkerABI -> Maybe (OwnershipMode, LlvmVal) -> LlvmVal -> ST s ()
    finish abi env result = do
      whenJustST env (\(mode,e) => whenST (mode /= Borrow) (emitDropOfTy ctx e abi.captures DropFull))
      emitRet ctx result
