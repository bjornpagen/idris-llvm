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
orderedAt : (mod : ModCtx s) -> Nat -> Maybe (OrderedJob mod.uir mod.layouts (Route mod.uir mod.layouts))
orderedAt mod i = find (\job => (workerABI job).mapId == i) (workers mod.dispatch)

domain : LlvmVal
domain = mkConst lPtr "@__idris_domain"

callRt : EmitCtx s -> String -> LlvmTy -> List LlvmVal -> ST s LlvmVal
callRt ctx name ty args = do
  sym <- declRt ctx.mod ("idris_rt_" ++ name) ty (map (.ty) args) EffDefault False False False
  emitCall ctx CCC ty sym args

-- Reuse the normal block and phi lowering for the proved scan body. Only
-- its single constructor obtains storage from the last argument.
emitScan : ModCtx s -> WorkerABI -> ST s ()
emitScan mod abi = case abi.invocation of
  OnList _ _ _ _ (IntoCell _ body make _) => do
    let args = map (\(ty, _) => (llvmTy mod.layouts ty, "")) body.params
    _ <- emitHelperFn mod (scanName abi.mapId) lPtr "" (args ++ [(lPtr, "")]) CCC False False
      (\ctx, params => case reverse params of
         ptr :: _ => emitFunctionBody ctx body CCC lPtr (ReservedCell make ptr)
         [] => recordError mod "scan lost its destination")
    pure ()
  _ => pure ()

-- Reservation creates the whole result spine before publishing any work.
-- This leaf exclusively initializes the cells paired with its input interval.
-- The links stay untouched, including the edge into the next interval.
emitInterval : EmitCtx s -> LlvmVal -> BlockId -> WorkerABI -> FnEmitSig ->
               LlvmVal -> Spine -> Spine -> Production -> ST s ()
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
  x <- loadInv ctx (llvmTy ctx.mod.layouts abi.inputTy) xs src.item.byteOffset (alignBytes src.item.align)
  rest <- loadInv ctx lPtr xs src.link.byteOffset 8
  result <- emitLaunderInvGroup ctx raw
  y <- case produce of
    ByValue => emitCallRef ctx sig.cc sig.retTy sig.globalRef [env, x]
    IntoCell selector _ _ cell => do
      input <- emitField ctx selector x
      ptr <- loadAt ctx lPtr result dst.item.byteOffset 8
      zero <- emitBigIntConst ctx.mod 0
      emitCall ctx CCC lPtr (scanName abi.mapId) (map (const zero) (ctorFields cell) ++ [input, ptr])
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
  saved <- loadAt ctx lPtr piece (pieceOffset CapturePtr) 8
  env <- loadAt ctx (llvmTy ctx.mod.layouts abi.captures) saved 0 8
  case abi.invocation of
    OnList src dst _ _ produce => emitInterval ctx piece done abi sig env src dst produce
    OnHome _ => do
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
emitOrderedDomain mod = unlessST (null (workers mod.dispatch)) $ do
  addGlobal mod "@__idris_domain = internal global ptr null, align 8"
  forEachST (workers mod.dispatch) (emitScan mod . workerABI)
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
closeOrderedDomain ctx = unlessST (null (workers ctx.mod.dispatch)) $ do
  _ <- callRt ctx "ordered_close" lVoid [domain]
  pure ()

export
emitOrderedJob : (ctx : EmitCtx s) ->
                 OrderedJob ctx.mod.uir ctx.mod.layouts (Route ctx.mod.uir ctx.mod.layouts) -> ST s ()
emitOrderedJob ctx job =
  let abi = workerABI job in
  case abi.invocation of
    OnList src dst envMode listMode produce => do
      (env, args) <- capture abi "%arg0"
      let input = mkReg lPtr "%arg1"
      srcNil <- emitAtomConstant ctx.mod src.sid 0
      dstNil <- emitAtomConstant ctx.mod dst.sid 0
      let bytes = case produce of
            ByValue => 0
            IntoCell _ _ _ cell => ctorTotalBytes cell
      runner <- callRt ctx "ordered_prepare" lPtr
        (args ++ [input, srcNil, ci64 src.link.byteOffset,
                  dstNil, ci64 (ctorTotalBytes dst.cell), ci64 dst.link.byteOffset,
                  ci64 dst.item.byteOffset, ci64 bytes])
      _ <- emitCall ctx CCC lVoid pullName [runner]
      result <- callRt ctx "ordered_adopt" lPtr [runner]
      whenST (listMode /= Borrow) (emitDropOfTy ctx input (TSum src.sid) DropFull)
      finish abi envMode env result
    OnHome envMode => do
      (env, args) <- capture abi "%arg1"
      runner <- callRt ctx "addressed_begin" lPtr (args ++ [mkReg lI32 "%arg0", mkReg lI64 "%arg2"])
      _ <- emitCall ctx CCC lVoid pullName [runner]
      result <- callRt ctx "addressed_finish" lI64 [runner]
      finish abi envMode env result
  where
    capture : WorkerABI -> String -> ST s (LlvmVal, List LlvmVal)
    capture abi arg = do
      let env = mkReg (llvmTy ctx.mod.layouts abi.captures) arg
          entry = mkConst lPtr (llvmGlobalRef workerName)
      slot <- emitEntryAlloca ctx "capture" env.ty 8
      storeAt ctx env slot 0 8
      pure (env, [domain, entry, ci32 abi.mapId, slot])

    finish : WorkerABI -> OwnershipMode -> LlvmVal -> LlvmVal -> ST s ()
    finish abi envMode env result = do
      whenST (envMode /= Borrow) (emitDropOfTy ctx env abi.captures DropFull)
      emitRet ctx result
