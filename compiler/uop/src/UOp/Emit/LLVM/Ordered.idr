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
import UOp.Emit.LLVM.Drop
import UOp.Emit.LLVM.RcFast
import UOp.Emit.LLVM.Types
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Layout
import UOp.Pass.Ordered
import UOp.Pass.STTables
import UOp.Types

%hide Prelude.(>>)
%default total

export
orderedAt : ModCtx s -> Nat -> Maybe OrderedJob
orderedAt mod i = find (\job => (workerABI job).mapId == i) mod.opts.jobs

domain : LlvmVal
domain = mkConst lPtr "@__idris_domain"

callRt : EmitCtx s -> String -> LlvmTy -> List LlvmVal -> ST s LlvmVal
callRt ctx name ty args = do
  sym <- declRt ctx.mod ("idris_rt_" ++ name) ty (map (.ty) args) EffDefault False False False
  emitCall ctx CCC ty sym args

record Spine where
  constructor ConsLayout
  cell : CtorLayout
  item : FieldSlot
  link : FieldSlot

spine : ModCtx s -> Nat -> ST s (Maybe Spine)
spine mod sid = do
  Just layout <- lookupSum mod sid | Nothing => pure Nothing
  let Just cl = findCtor 1 layout | _ => pure Nothing
  let Just h = findLogicalField 0 cl | _ => pure Nothing
  let Just t = findLogicalField 1 cl | _ => pure Nothing
  pure (Just (ConsLayout cl h t))

-- The first destination points inside the descriptor. Each loop then
-- inherits the previous cell's unwritten tail. Every iteration allocates
-- exactly one constructor via the ordinary checked or native allocation.
emitInterval : EmitCtx s -> LlvmVal -> BlockId -> WorkerABI -> FnEmitSig ->
               LlvmVal -> Nat -> Nat -> ST s ()
emitInterval ctx piece done abi sig env inputList outputList = do
  Just src <- spine ctx.mod inputList
    | Nothing => recordError ctx.mod "ordered input has no cons layout"
  Just dst <- spine ctx.mod outputList
    | Nothing => recordError ctx.mod "ordered output has no cons layout"
  first <- loadAt ctx lPtr piece 8 8
  stop <- loadAt ctx lPtr piece 16 8
  head <- gep8 ctx piece 24
  entry <- getInsertBlock ctx
  loop <- mkBB ctx "piece"
  last <- mkBB ctx "publish"
  emitBr ctx loop
  setInsertPoint ctx loop
  (p, xs) <- createPhi ctx lPtr "xs"
  (q, hole) <- createPhi ctx lPtr "hole"
  addPhiIncoming ctx p first entry
  addPhiIncoming ctx q head entry
  x <- loadInv ctx (llvmTy ctx.mod.layouts abi.inputTy) xs src.item.byteOffset (alignBytes src.item.align)
  rest <- loadInv ctx lPtr xs src.link.byteOffset 8
  y <- emitCall ctx sig.cc sig.retTy abi.workerName [env, x]
  result <- emitAllocCell ctx (ci64 (ctorTotalBytes dst.cell))
  storeAt ctx (ci32 1) result 0 4
  storeCtorTag ctx result dst.cell
  storeInv ctx y result dst.item.byteOffset (alignBytes dst.item.align)
  storeAt ctx result hole 0 8
  tail <- gep8 ctx result dst.link.byteOffset
  addPhiIncoming ctx p rest loop
  addPhiIncoming ctx q tail loop
  more <- emitICmp ctx "ne" rest stop
  emitCondBr ctx more loop last
  setInsertPoint ctx last
  storeAt ctx tail piece 32 8
  emitBr ctx done

emitPiece : EmitCtx s -> LlvmVal -> BlockId -> OrderedJob -> ST s ()
emitPiece ctx piece done job = do
  let abi = workerABI job
  Just sig <- readSTVec ctx.mod.fnSigsByIdx abi.workerId
    | Nothing => recordError ctx.mod "missing ordered worker"
  saved <- loadAt ctx lPtr piece 0 8
  env <- loadAt ctx (llvmTy ctx.mod.layouts abi.captures) saved 0 8
  case abi.transport of
    OrderedLists src dst => emitInterval ctx piece done abi sig env src dst
    Addressed => do
      state <- loadAt ctx lI64 piece 8 8
      next <- emitCall ctx sig.cc sig.retTy abi.workerName [env, state]
      storeAt ctx next piece 24 8
      emitBr ctx done

dispatch : EmitCtx s -> LlvmVal -> List OrderedJob -> ST s ()
dispatch ctx runner jobs = do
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
  family <- loadAt ctx lI32 piece 40 4
  labels <- traverse (\job => do
    bb <- mkBB ctx "family"
    pure (job, bb)) jobs
  emitSwitch ctx family bad (map (\(job, bb) => (ci32 (workerABI job).mapId, bb)) labels)
  setInsertPoint ctx bad
  emitUnreachable ctx
  forEachST labels (\(job, bb) => do
    setInsertPoint ctx bb
    emitPiece ctx piece again job)
  setInsertPoint ctx stop
  emitRetVoid ctx

export
emitOrderedDomain : ModCtx s -> ST s ()
emitOrderedDomain mod = unlessST (null mod.opts.jobs) $ do
  addGlobal mod "@__idris_domain = internal global ptr null, align 8"
  drain <- emitHelperFn mod "__idris_pull" lVoid "" [(lPtr, "")] CCC False False
    (\ctx, args => case args of
      [runner] => dispatch ctx runner mod.opts.jobs
      _ => recordError ctx.mod "invalid ordered runner")
  _ <- emitHelperFn mod "__idris_worker" lPtr "" [(lPtr, "")] CCC False False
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
closeOrderedDomain ctx = unlessST (null ctx.mod.opts.jobs) $ do
  _ <- callRt ctx "ordered_close" lVoid [domain]
  pure ()

emitJob : EmitCtx s -> WorkerABI -> String -> OwnershipMode -> ST s ()
emitJob ctx abi arg envMode = do
  let env = mkReg (llvmTy ctx.mod.layouts abi.captures) arg
      entry = mkConst lPtr "@__idris_worker"
  capture <- emitEntryAlloca ctx "capture" env.ty 8
  storeAt ctx env capture 0 8
  let start = [domain, entry, ci32 abi.mapId, capture]
  case (abi.transport, abi.mapModes) of
    (OrderedLists inputList outputList, [_, listMode]) => do
      Just src <- spine ctx.mod inputList
        | Nothing => recordError ctx.mod "missing ordered input layout"
      let input = mkReg lPtr "%arg1"
      srcNil <- emitAtomConstant ctx.mod inputList 0
      dstNil <- emitAtomConstant ctx.mod outputList 0
      runner <- callRt ctx "ordered_begin" lPtr (start ++ [input, srcNil, ci64 src.link.byteOffset])
      _ <- emitCall ctx CCC lVoid "__idris_pull" [runner]
      result <- callRt ctx "ordered_finish" lPtr [runner, dstNil]
      whenST (listMode /= Borrow) (emitDropOfTy ctx input (TSum inputList) DropFull)
      finish env result
    (Addressed, [_, _, _]) => do
      runner <- callRt ctx "addressed_begin" lPtr (start ++ [mkReg lI32 "%arg0", mkReg lI64 "%arg2"])
      _ <- emitCall ctx CCC lVoid "__idris_pull" [runner]
      result <- callRt ctx "addressed_finish" lI64 [runner]
      finish env result
    _ => recordError ctx.mod "invalid scheduled parameter modes"
  where
    finish : LlvmVal -> LlvmVal -> ST s ()
    finish env result = do
      whenST (envMode /= Borrow) (emitDropOfTy ctx env abi.captures DropFull)
      emitRet ctx result

export
emitOrderedJob : EmitCtx s -> OrderedJob -> ST s ()
emitOrderedJob ctx job =
  let abi = workerABI job in
  case (abi.transport, abi.mapModes) of
    (OrderedLists _ _, [envMode, _]) => emitJob ctx abi "%arg0" envMode
    (Addressed, [_, envMode, _]) => emitJob ctx abi "%arg1" envMode
    _ => recordError ctx.mod "invalid scheduled worker arity"
