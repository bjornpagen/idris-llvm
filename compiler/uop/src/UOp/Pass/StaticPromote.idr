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
import UOp.Pass
import UOp.Pass.Layout
import UOp.Pass.Rewrite
import UOp.Pass.STTables
import UOp.Pass.Sweep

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

-- Only a fresh constructor can become static. A reference to a static
-- literal by itself does not require a worklist.
canPromote : FnGraph -> Bool
canPromote fg = any (\n => case n.instr of InstCon _ _ FreshCell => True; _ => False) fg.nodes

data Candidate : (0 f : FnGraph) -> Type where
  Fresh : (0 present : canPromote f = True) -> Candidate f

inspect : (f : FnGraph) -> ST s (Verdict (canPromote f = False) (Candidate f))
inspect f = pure $ case decideBool (canPromote f) of
  IsTrue yes => Run (Fresh yes)
  IsFalse no => Reuse no

promoteFnST : (Nat -> ST s Bool) -> STRef s Nat -> (fg : FnGraph) -> Candidate fg -> ST s (Maybe (List UOpNode))
promoteFnST eligible totalCells fg (Fresh _) = do
    let nCap = definitionCapacity fg
    ready    <- newVisitWorklist nCap
    elig     <- newSTVec 16
    forEachST fg.nodes $ \nd => case nd.instr of
      InstCon sid _ FreshCell => whenST !(eligible sid) $ do
        _ <- pushSTVec elig nd
        pure ()
      _ => whenST (isImmortalVal nd) (setBitST (visitedSet ready) nd.nodeId)
    nElig <- lenSTVec elig
    ifST (nElig == 0) (pure Nothing) $ do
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
      before <- readSTRef totalCells
      drainVisitOnce ready $ \u => do
        modifySTRef totalCells S
        forEachST !(lookupNatMapOr waiting u []) $ \ci => do
          Just (S k) <- readSTArrayNat remDeps ci | _ => pure ()
          writeSTArrayNat remDeps ci k
          whenST (k == 0) $ do
            whenJustST !(readSTVec elig ci) markReady
      tot <- readSTRef totalCells
      ifST (tot == before) (pure Nothing) $ do
        ns <- mapListST (\nd => case nd.instr of
          InstCon sid c FreshCell => ifST !(isVisited ready nd.nodeId)
            (pure (mkStmtNode nd.nodeId (TSum sid) nd.home nd.src (InstCon sid c StaticCell)).node)
            (pure nd)
          _ => pure nd) fg.nodes
        pure (Just ns)

export
data Promotion : (0 imports : RustRegistry) -> (0 input : UIRModule) -> Type where
  StaticCells : (out : UIRModule) -> (0 ok : LinkedProof PhPostArrays imports out) ->
                Nat -> Promotion imports input

export (.promoted) : Promotion imports m -> UIRModule
(.promoted) (StaticCells m _ _) = m
export (.promotedCount) : Promotion imports m -> Nat
(.promotedCount) (StaticCells _ _ n) = n
export
0 promotionOk : (p : Promotion imports m) -> LinkedProof PhPostArrays imports p.promoted
promotionOk (StaticCells _ ok _) = ok

||| The input phase excludes resets. Reuse pairing only sees the resulting
||| allocation forms, so a promoted cell cannot be its fresh destination.
export
runStaticPromotion : {0 side : Side} -> {0 m : UIRModule} ->
                     (1 job : Pipeline.Start (PromoteAt side) imports m) -> LinkedProof PhPostArrays imports m ->
                     Either VerifyError (Promotion imports m)
runStaticPromotion {imports} job linked = takeInput job (\(Given input) => do
    let (revision, count) = runST (\s => do
          eligible <- closedSumsST {s} promotionDependencies (moduleTypeEnv input) input.fns
          tally <- newSTRef (the Nat 0)
          done <- reviseNodes {stable = \f => canPromote f = False} {task = \f => Candidate f}
                              input inspect (promoteFnST eligible tally)
          pure (done, !(readSTRef tally)))
    ok <- checkRevision PhPostArrays imports input linked revision
    Right (StaticCells (revisedModule input revision) ok count))
