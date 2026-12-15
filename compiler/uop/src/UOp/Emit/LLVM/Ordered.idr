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
    _ <- emitHelperFn mod name lPtr "" [(lPtr, ""),(lPtr, "")] CCC False False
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
  args <- mapListST (supply x) abi.operands
  emitCallRef ctx sig.cc sig.retTy sig.globalRef args
  where
    supply : LlvmVal -> RowOperand -> ST s LlvmVal
    supply x RowItem = pure x
    supply _ RowCapture = case env of
      Just e => pure e
      Nothing => failEmitVal ctx "missing traversal capture"
    supply _ (RowConstant n) = emitConst ctx n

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

-- Direct retirement keeps the rejection word in the loop. Empty
-- input and the first rejection share the exit, distinguished by
-- the nil comparison that dominates both incoming edges.
walkSpine : EmitCtx s -> WorkerABI -> FnEmitSig -> Maybe LlvmVal ->
            Spine -> LlvmVal -> LlvmVal -> ST s LlvmVal
walkSpine ctx abi sig env src input nil = do
  entry <- getInsertBlock ctx
  loop <- mkBB ctx "walk"
  visit <- mkBB ctx "visit"
  stop <- mkBB ctx "finish"
  emitBr ctx loop
  setInsertPoint ctx loop
  (p, xs) <- createPhi ctx lPtr "xs"
  (q, word) <- createPhi ctx lI64 "hit"
  addPhiIncoming ctx p input entry
  addPhiIncoming ctx q (ci64 1) entry
  empty <- emitICmp ctx "eq" xs nil
  emitCondBr ctx empty stop visit
  setInsertPoint ctx visit
  ok <- emitRow ctx abi sig env src xs
  rest <- loadInv ctx lPtr xs src.link.byteOffset 8
  next <- emitBinOp ctx "add" word (ci64 2)
  back <- getInsertBlock ctx
  addPhiIncoming ctx p rest back
  addPhiIncoming ctx q next back
  emitCondBr ctx ok loop stop
  setInsertPoint ctx stop
  end <- emitCastInst ctx "zext" empty lI64
  emitBinOp ctx "add" word end

-- Claimed pieces are nonempty. The iterator supplies both the first
-- physical cell and its zero-based position. Publish once, either the
-- first rejected position plus one or the common end plus one.
emitOrdinal : EmitCtx s -> LlvmVal -> BlockId -> WorkerABI -> FnEmitSig ->
              Maybe LlvmVal -> Spine -> ST s ()
emitOrdinal ctx piece done abi sig env src = do
  lo <- loadAt ctx lI64 piece (pieceOffset FirstCell) 8
  hi <- loadAt ctx lI64 piece (pieceOffset StopCell) 8
  first <- loadAt ctx lPtr piece (pieceOffset OrdinalCell) 8
  success <- loadAt ctx lI64 piece (pieceOffset OrdinalSuccess) 8
  entry <- getInsertBlock ctx
  loop <- mkBB ctx "ordinal.loop"
  publish <- mkBB ctx "retire"
  emitBr ctx loop
  setInsertPoint ctx loop
  (p, xs) <- createPhi ctx lPtr "xs"
  (q, i) <- createPhi ctx lI64 "position"
  addPhiIncoming ctx p first entry
  addPhiIncoming ctx q lo entry
  rest <- loadInv ctx lPtr xs src.link.byteOffset 8
  ok <- emitRow ctx abi sig env src xs
  next <- emitBinOp ctx "add" i (ci64 1)
  addPhiIncoming ctx p rest loop
  addPhiIncoming ctx q next loop
  more <- emitICmp ctx "ult" next hi
  again <- emitBinOp ctx "and" ok more
  emitCondBr ctx again loop publish
  setInsertPoint ctx publish
  word <- emitSelect ctx ok success next
  storeAt ctx word piece (pieceOffset HeadLink) 8
  emitBr ctx done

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
    OnOrdinal _ src mode _ _ _ => do
      env <- readEnv mode
      emitOrdinal ctx piece done abi sig env src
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
    pure (job, bb)) (filter (launches . workerABI) (workers ctx.mod.dispatch))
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
 let jobs = filter (launches . workerABI) (workers mod.dispatch) in
 unlessST (null jobs) $ do
  addGlobal mod "@__idris_domain = internal global ptr null, align 8"
  forEachST jobs (emitScan mod)
  drain <- emitHelperFn mod pullName lVoid "" [(lPtr, "")] CCC False False
    (\ctx, args => case args of
      [runner] => dispatch ctx runner
      _ => recordError ctx.mod "invalid ordered runner")
  _ <- emitHelperFn mod workerName lPtr "" [(lPtr, "")] CCC False False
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
closeOrderedDomain ctx = whenST (any (launches . workerABI) (workers ctx.mod.dispatch)) $ do
  _ <- callRt ctx "ordered_close" lVoid [domain]
  pure ()

launchArgs : WorkerABI -> LlvmVal -> List LlvmVal -> List LlvmVal
launchArgs abi slot payload =
  domain :: mkConst lPtr (llvmGlobalRef workerName) :: ci32 abi.mapId :: slot :: payload

-- Both target and argument count come from the stack planner's view
-- of the worker whose family ID goes into the launch.
begin : EmitCtx s -> (abi : WorkerABI) -> (launch : Launch) ->
        (0 live : launchFor abi.invocation = Just launch) -> (slot : LlvmVal) ->
        (payload : List LlvmVal) ->
        (0 exact : length (launchArgs abi slot payload) = launchWords launch) ->
        ST s LlvmVal
begin ctx abi launch _ slot payload _ =
  callRt ctx (launchName launch) lPtr (launchArgs abi slot payload)

-- Zero displacement transfers the original value, including a heap Big.
-- A nonzero tagged displacement borrows the base through the addition.
relative : EmitCtx s -> OwnershipMode -> LlvmVal -> LlvmVal -> ST s LlvmVal
relative ctx mode lo offset = do
  same <- emitICmp ctx "eq" offset (ci64 1)
  emitIfElseValue ctx same "ordinal.base"
    (do whenST (mode == Borrow) (emitDup ctx lo TBig)
        pure lo)
    (do let add = builtinExtSym SymBigAdd
        sym <- declRt ctx.mod add.name lI64 [lI64, lI64] EffDefault False False False
        value <- emitCall ctx CCC lI64 sym [lo,offset]
        whenST (mode /= Borrow) (emitDropOfTy ctx lo TBig DropFull)
        pure value)

-- Odd replies are already tagged hit offsets. An even reply carries
-- twice the successor of the length. Only a scan without an explicit
-- limit converts both cases to a relative offset.
answer : EmitCtx s -> OwnershipMode -> LlvmVal -> Maybe (OwnershipMode, LlvmVal) ->
         LlvmVal -> ST s LlvmVal
answer ctx mode lo Nothing word = do
  raw <- emitBinOp ctx "sub" word (ci64 1)
  offset <- emitBinOp ctx "or" raw (ci64 1)
  relative ctx mode lo offset
answer ctx mode lo (Just (limitMode, limit)) word = do
  kind <- emitBinOp ctx "and" word (ci64 1)
  success <- emitICmp ctx "eq" kind (ci64 0)
  emitIfElseValue ctx success "ordinal.end"
    (do whenST (limitMode == Borrow) (emitDup ctx limit TBig)
        whenST (mode /= Borrow) (emitDropOfTy ctx lo TBig DropFull)
        pure limit)
    (do absolute <- relative ctx mode lo word
        whenST (limitMode /= Borrow) (emitDropOfTy ctx limit TBig DropFull)
        pure absolute)

-- Only surviving parameters occupy argument slots. Keep the corresponding
-- ownership mode paired with the value through its last use.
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
      let (env, inputAt) = optionalArg 0 (llvmTy ctx.mod.layouts abi.captures) envMode
          input = mkReg lPtr ("%arg" ++ show inputAt)
      slot <- capture env
      srcNil <- emitAtomConstant ctx src.sid 0
      dstNil <- emitAtomConstant ctx dst.sid 0
      let bytes = case produce of
            ByValue => 0
            IntoCell _ _ _ cell => ctorTotalBytes cell
      runner <- begin ctx abi BeginMap (cong launchFor selected) slot
        [input, srcNil, ci64 src.link.byteOffset, dstNil, ci64 (ctorTotalBytes dst.cell),
         ci64 dst.link.byteOffset, ci64 dst.item.byteOffset, ci64 bytes] Refl
      _ <- emitCall ctx CCC lVoid pullName [runner]
      result <- callRt ctx "ordered_adopt" lPtr [runner]
      whenST (listMode /= Borrow) (emitDropOfTy ctx input (TSum src.sid) DropFull)
      finish abi env result
    Saw (OnOrdinal placement src envMode loMode limitMode listMode) selected => do
      Just sig <- readSTVec ctx.mod.fnSigsByIdx abi.workerId
        | Nothing => recordError ctx.mod "missing ordinal worker"
      let (env, base) = optionalArg 0 (llvmTy ctx.mod.layouts abi.captures) envMode
          lo = mkReg lI64 ("%arg" ++ show base)
          (limit, inputAt) = optionalArg (S base) lI64 limitMode
          input = mkReg lPtr ("%arg" ++ show inputAt)
      nil <- emitAtomConstant ctx src.sid 0
      word <- case observe placement of
        Saw WalkHere _ => walkSpine ctx abi sig (map snd env) src input nil
        Saw SplitRows split => do
          empty <- emitICmp ctx "eq" input nil
          emitIfElseValue ctx empty "ordinal.empty" (pure (ci64 2)) (do
            tail <- loadInv ctx lPtr input src.link.byteOffset 8
            single <- emitICmp ctx "eq" tail nil
            emitIfElseValue ctx single "ordinal.single"
              (do ok <- emitRow ctx abi sig (map snd env) src input
                  emitSelect ctx ok (ci64 4) (ci64 1))
              (do slot <- capture env
                  runner <- begin ctx abi BeginOrdinal (rewrite selected in rewrite split in Refl)
                              slot [input, nil, ci64 src.link.byteOffset] Refl
                  _ <- emitCall ctx CCC lVoid pullName [runner]
                  callRt ctx "ordinal_collect" lI64 [runner]))
      result <- answer ctx loMode lo limit word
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
