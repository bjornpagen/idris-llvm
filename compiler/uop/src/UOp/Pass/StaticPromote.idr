-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Static `.rodata` promotion for pure closed constant constructor cells.
|||
||| Before ownership lowering, a worklist discovers closed constructors.
||| Only literals and other closed cells can supply a static field.
module UOp.Pass.StaticPromote

import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.Types
import UOp.Pass.Layout
import UOp.Pass.STTables

%hide Prelude.(>>)
%default total

||| A static cell is a closed constant expression. Traverse a cut's lexical
||| prefix backwards to close the needed set over its fields. The returned
||| cells run in definition order, with their literals marked in needed.
export
staticDependencies : (UOpId -> ST s (Maybe UOpNode)) -> STSet UOpId s -> List UOpId -> ST s (List UOpNode)
staticDependencies nodeAt needed spine = do
  cells <- newSTRef []
  forEachST (reverse spine) (\u => do
    True <- testBitST needed u | False => pure ()
    Just n <- nodeAt u | Nothing => pure ()
    whenST (n.op == OpCon && isImmortalVal n) $ do
      forEachST n.src (setBitST needed)
      modifySTRef cells (n ::))
  readSTRef cells

-- Propagate rejected fields back to their containers once, including
-- across cycles. Only promotion also seeds the Unique ABI boundaries.
export closedSumsST : (SumMeta -> Maybe (List Nat)) -> TypeEnv -> List FnGraph -> ST s (Nat -> ST s Bool)
closedSumsST dependencies env fns = do
  let cap = length env.sums
      keys = ranks (.sumId) env.sums
  outer <- newSTNatMap cap
  blocked <- newVisitWorklist cap
  let forbid : Nat -> ST s ()
      forbid i = do _ <- pushWorklist blocked i; pure ()
      register : Nat -> SumMeta -> ST s Nat
      register i sm = do
        case dependencies sm of
          Nothing => forbid i
          Just deps => forEachST deps $ \sid => case lookupKey sid keys of
            Nothing => forbid i
            Just j => consNatMap outer j i
        pure (S i)
  _ <- foldListST register 0 env.sums
  forEachST fns $ \f => unlessST (isUniqueIdentityFn f) $
    forEachST f.regions $ \r => forEachST r.args $ \a =>
      case (a.argMode, a.argTy) of
        (Unique, TSum sid) => whenJustST (lookupKey sid keys) forbid
        _ => pure ()
  drainVisitOnce blocked $ \i => lookupNatMapOr outer i [] >>= pushAllWorklist blocked
  let denied = visitedSet blocked
  pure (\sid => maybe (pure False) (\i => map not (testBitST denied i)) (lookupKey sid keys))

-- Literals and existing static cells are known before any dependencies
-- are recorded. Only a newly closed FreshCell needs to wake its users.
promoteFnST : (Nat -> ST s Bool) -> FnGraph -> ST s (FnGraph, Nat)
promoteFnST eligible fg =
  ifST (isNil fg.nodes) (pure (fg, 0)) $ do
    let nCap = definitionCapacity fg
    ready    <- newVisitWorklist nCap
    elig     <- newSTVec 16
    forEachST fg.nodes $ \nd => case nd.instr of
      InstCon sid _ FreshCell => whenST !(eligible sid) $ do
        _ <- pushSTVec elig nd
        pure ()
      _ => whenST (isImmortalVal nd) (setBitST (visitedSet ready) nd.nodeId)
    nElig <- lenSTVec elig
    ifST (nElig == 0) (pure (fg, 0)) $ do
      waiting <- newSTTable nCap
      remDeps <- newSTArray nElig (the Nat 0)
      let markReady : UOpNode -> ST s ()
          markReady nd = do
            _ <- pushWorklist ready nd.nodeId
            pure ()
      -- Record one edge per outstanding operand, including repeated fields.
      forRangeST 0 nElig $ \ci => do
        Just nd <- readSTVec elig ci | Nothing => pure ()
        let owe : Nat -> UOpId -> ST s Nat
            owe count u = do
              False <- isVisited ready u | True => pure count
              consNatMap waiting u ci
              pure (S count)
        unk <- foldListST owe 0 nd.src
        ifST (unk == 0) (markReady nd) (writeSTArrayNat remDeps ci unk)
      totalCells <- newSTRef (the Nat 0)
      drainVisitOnce ready $ \u => do
        modifySTRef totalCells S
        forEachST !(lookupNatMapOr waiting u []) $ \ci => do
          Just (S k) <- readSTArrayNat remDeps ci | _ => pure ()
          writeSTArrayNat remDeps ci k
          whenST (k == 0) $ do
            whenJustST !(readSTVec elig ci) markReady
      tot <- readSTRef totalCells
      ifST (tot == 0) (pure (fg, 0)) $ do
        outNodes <- newSTVec (length fg.nodes)
        forEachST fg.nodes (\nd => do
          p <- isVisited ready nd.nodeId
          let nd' = case (p, nd.instr) of
                (True, InstCon s c FreshCell) => (mkStmtNode nd.nodeId (TSum s) nd.home nd.src (InstCon s c StaticCell)).node
                _ => nd
          _ <- pushSTVec outNodes nd'
          pure ())
        nodes' <- toListSTVec outNodes
        pure ({ nodes := nodes' } fg, tot)

||| The input phase excludes resets. Reuse pairing only sees the resulting
||| allocation forms, so a promoted cell cannot be its fresh destination.
public export
runStaticPromotion : TypeEnv -> VerifiedModule PhPostArrays imports -> (UIRModule, Nat)
runStaticPromotion tenv (MkVerifiedModule mod _) =
  if isNil mod.fns then (mod, 0)
  else runST (\s => do
    pf <- closedSumsST {s} promotionDependencies tenv mod.fns
    outFns <- newSTVec (length mod.fns)
    totRef <- newSTRef (the Nat 0)
    forEachST mod.fns (\fg => do
      (fg', c) <- promoteFnST pf fg
      _ <- pushSTVec outFns fg'
      modifySTRef totRef (+ c))
    fns' <- toListSTVec outFns
    tot  <- readSTRef totRef
    pure ({ fns := fns' } mod, tot))
