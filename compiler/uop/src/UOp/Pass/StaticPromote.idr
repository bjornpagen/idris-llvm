-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Static `.rodata` promotion for pure closed constant constructor cells.
|||
||| Marks closed `OpCon` cells (zero holes, non-`in_place`-promised sum, not a
||| `Reset` target, and every operand either `OpConst` or an already-static `OpCon`)
||| with `StaticCell` using flat `Linear.ST` bitsets and an O(N + E) Kahn worklist.
module UOp.Pass.StaticPromote

import Data.Bits
import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.Types
import UOp.Wire
import UOp.Pass.Layout
import UOp.Pass.STTables
import UOp.Pass.Borrow

%hide Prelude.(>>)
%default total

||| A static cell is a closed constant expression. Traverse a cut's lexical
||| prefix backwards to close the needed set over its fields. The returned
||| cells run in definition order, with their literals marked in needed.
export
staticDependencies : (UOpId -> ST s (Maybe UOpNode)) -> STBitSet s -> List UOpId -> ST s (List UOpNode)
staticDependencies nodeAt needed spine = do
  cells <- newSTRef []
  forEachST (reverse spine) (\u => do
    True <- testBitST needed u | False => pure ()
    Just n <- nodeAt u | Nothing => pure ()
    whenST (n.op == OpCon && isImmortalVal n) $ do
      forEachST n.src (setBitST needed)
      modifySTRef cells (n ::))
  readSTRef cells

-- Mark every declared sum initially. A linear field or a Unique
-- boundary forbids promotion in every container that can reach it.
-- Only the first loss of eligibility can enqueue a sum.
buildPromFreeST : TypeEnv -> List FnGraph -> ST s (STBitSet s)
buildPromFreeST env fns = do
  let cap = foldl (\n, sm => max n (S sm.sumId)) 0 env.sums
  free <- newSTBitSet cap
  outer <- newSTNatMap cap
  blocked <- newVisitWorklist cap
  let forbid : Nat -> ST s ()
      forbid sid = do _ <- pushWorklist blocked sid; pure ()
  forEachST env.sums (\sm => setBitST free sm.sumId)
  forEachST env.sums $ \sm => case promotionDependencies sm of
    Nothing => forbid sm.sumId
    Just deps => forEachST deps $ \sid => do
      True <- testBitST free sid | False => forbid sm.sumId
      consNatMap outer sid sm.sumId
  forEachST fns $ \f => forEachST f.regions $ \r => forEachST r.args $ \a =>
    case (a.argMode, a.argTy) of
      (Unique, TSum sid) => forbid sid
      _ => pure ()
  drainVisitOnce blocked $ \sid => do
    clearBitST free sid
    pushAllWorklist blocked !(lookupNatMapOr outer sid [])
  pure free

-- O(N + E) Kahn-worklist static promotion on a single function graph
promoteFnST : STBitSet s -> FnGraph -> ST s (FnGraph, Nat)
promoteFnST pf fg =
  ifST (isNil fg.nodes) (pure (fg, 0)) $ do
    let nCap = definitionCapacity fg
    known    <- newSTBitSet nCap
    resets   <- newSTBitSet nCap
    promoted <- newSTBitSet nCap
    rawCands <- newSTVec 16
    forEachST fg.nodes (\nd =>
      case nd.op of
        OpConst => setBitST known nd.nodeId
        OpReset => case nd.src of (x :: _) => setBitST resets x; [] => pure ()
        OpCon =>
          ifST (isImmortalVal nd)
            (setBitST known nd.nodeId)
            (case nd.instr of
               InstCon sid _ FreshCell => do
                 ok <- testBitST pf sid
                 whenST ok (do _ <- pushSTVec rawCands nd; pure ())
               _ => pure ())
        _ => pure ())
    nRaw <- lenSTVec rawCands
    elig <- newSTVec nRaw
    forRangeST 0 nRaw (\i => do
      mNd <- readSTVec rawCands i
      whenJustST mNd (\nd => do
        isR <- testBitST resets nd.nodeId
        unlessST isR (do _ <- pushSTVec elig nd; pure ())))
    nElig <- lenSTVec elig
    ifST (nElig == 0) (pure (fg, 0)) $ do
      waiting <- newSTTable nCap
      remDeps <- newSTArray nElig (the Nat 0)
      ready   <- newSTVec nElig
      totRef  <- newSTRef (the Nat 0)
      unkRef  <- newSTRef (the Nat 0)
      let markReady : UOpNode -> ST s ()
          markReady nd = do
            already <- testBitST known nd.nodeId
            unlessST already $ do
              setBitST known nd.nodeId
              setBitST promoted nd.nodeId
              _ <- pushSTVec ready nd.nodeId
              modifySTRef totRef S
      forRangeST 0 nElig (\ci => do
        mNd <- readSTVec elig ci
        whenJustST mNd (\nd => do
          writeSTRef unkRef 0
          forEachST nd.src (\sId => do
            k <- testBitST known sId
            unlessST k $ do
              modifySTRef unkRef S
              modifyST waiting sId (\cur => Just (ci :: fromMaybe [] cur)))
          unk <- readSTRef unkRef
          ifST (unk == 0) (markReady nd) (writeSTArrayNat remDeps ci unk)))
      whileFuelST (S nElig) $ do
        mU <- popSTVec ready
        case mU of
          Nothing => pure False
          Just u => do
            mWaiters <- lookupST waiting u
            whenJustST mWaiters (\ws =>
              forEachST ws (\ci => do
                mRem <- readSTArrayNat remDeps ci
                case mRem of
                  Just (S k) => do
                    writeSTArrayNat remDeps ci k
                    whenST (k == 0) $ do
                      mCnd <- readSTVec elig ci
                      whenJustST mCnd markReady
                  _ => pure ()))
            pure True
      tot <- readSTRef totRef
      ifST (tot == 0) (pure (fg, 0)) $ do
        outNodes <- newSTVec (length fg.nodes)
        forEachST fg.nodes (\nd => do
          p <- testBitST promoted nd.nodeId
          let nd' = case (p, nd.instr) of
                (True, InstCon s c FreshCell) => (mkStmtNode nd.nodeId (TSum s) nd.home nd.src (InstCon s c StaticCell)).node
                _ => nd
          _ <- pushSTVec outNodes nd'
          pure ())
        nodes' <- toListSTVec outNodes
        pure ({ nodes := nodes' } fg, tot)

||| Run static `.rodata` cell promotion across every function in `mod`.
public export
runStaticPromotion : TypeEnv -> UIRModule -> (UIRModule, Nat)
runStaticPromotion tenv mod =
  if isNil mod.fns then (mod, 0)
  else runST (\s => do
    pf <- buildPromFreeST {s} tenv mod.fns
    outFns <- newSTVec (length mod.fns)
    totRef <- newSTRef (the Nat 0)
    forEachST mod.fns (\fg => do
      (fg', c) <- promoteFnST pf fg
      _ <- pushSTVec outFns fg'
      modifySTRef totRef (+ c))
    fns' <- toListSTVec outFns
    tot  <- readSTRef totRef
    pure ({ fns := fns' } mod, tot))
