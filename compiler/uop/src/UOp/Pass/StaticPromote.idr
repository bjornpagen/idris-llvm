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
  blockedSeeds <- newSTVec 16
  let forbid : Nat -> ST s ()
      forbid i = ignore (pushSTVec blockedSeeds i)
      register : Nat -> SumMeta -> ST s Nat
      register i sm = do
        case dependencies sm of
          Nothing => forbid i
          Just deps => forEachST deps $ \sid => case lookupKey sid keys of
            Nothing => forbid i
            Just j => consNatMap outer j i
        pure (S i)
  _ <- foldListST register 0 env.sums
  forEachST fns $ \f => forPromisedSumsST f (\sid => whenJustST (lookupKey sid keys) forbid)
  seeds <- toListSTVec blockedSeeds
  res <- visitOnceCheckedST cap seeds (\i => lookupNatMapOr outer i [])
  pure $ case res of
    Left _ => \_ => pure False
    Right denied => \sid => maybe (pure False) (\i => map not (memberVisited denied i)) (lookupKey sid keys)

-- Only a fresh constructor can become static. A reference to a static
-- literal by itself does not require a worklist.
canPromote : FnGraph -> Bool
canPromote fg = any (\n => case n.instr of InstCon _ _ FreshCell => True; _ => False) fg.nodes

promoteFnST : (Nat -> ST s Bool) -> STRef s Nat -> FnGraph -> ST s (Maybe (List UOpNode))
promoteFnST eligible totalCells fg = do
    let nCap = definitionCapacity fg
    immortals  <- newSTBitSet nCap
    readySeeds <- newSTVec 16
    elig       <- newSTVec 16
    forEachST fg.nodes $ \nd => case nd.instr of
      InstCon sid _ FreshCell => whenST !(eligible sid) $ do
        ignore (pushSTVec elig nd)
      _ => whenST (isImmortalVal nd) (setBitST immortals nd.nodeId)
    nElig <- lenSTVec elig
    ifST (nElig == 0) (pure Nothing) $ do
      waiting <- newSTTable nCap
      remDeps <- newSTArray nElig (the Nat 0)
      -- Record one edge per outstanding operand, including repeated fields.
      -- Initial satisfied `immortals` are kept strictly disjoint from `readySeeds`
      -- so an immortal can never appear in the promoted `VisitedView`.
      forRangeST 0 nElig $ \ci => do
        Just nd <- readSTVec elig ci | Nothing => pure ()
        let owe : Nat -> UOpId -> ST s Nat
            owe count u = do
              False <- testBitST immortals u | True => pure count
              consNatMap waiting u ci
              pure (S count)
        unk <- foldListST owe 0 nd.src
        ifST (unk == 0) (ignore (pushSTVec readySeeds nd.nodeId)) (writeSTArrayNat remDeps ci unk)
      before <- readSTRef totalCells
      seeds <- toListSTVec readySeeds
      Right promoted <- visitOnceCheckedST nCap seeds (\u => do
        modifySTRef totalCells S
        nexts <- newSTVec 4
        forEachST !(lookupNatMapOr waiting u []) $ \ci => do
          Just (S k) <- readSTArrayNat remDeps ci | _ => pure ()
          writeSTArrayNat remDeps ci k
          whenST (k == 0) $
            whenJustST !(readSTVec elig ci) (\nd => ignore (pushSTVec nexts nd.nodeId))
        toListSTVec nexts) | Left _ => pure Nothing
      tot <- readSTRef totalCells
      ifST (tot == before) (pure Nothing) $ do
        ns <- mapListST (\nd => case nd.instr of
          InstCon sid c FreshCell => ifST !(memberVisited promoted nd.nodeId)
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
runStaticPromotion : (0 src : SourceGraph hw imports) -> {0 m : UIRModule} ->
                     (1 job : Pipeline.Start PromoteAt imports m) -> LinkedProof PhPostArrays imports m ->
                     Either VerifyError (Change {a=Promotion imports m} src Nothing Nothing PhPostArrays PhPostArrays m (.promoted))
runStaticPromotion {imports} src job linked = takeInput job (\(Given input) => do
    let (promotedMod, count) = runST (\s => do
          eligible <- closedSumsST {s} promotionDependencies (moduleTypeEnvOf input) input.fns
          tally <- newSTRef (the Nat 0)
          anyEd <- newSTRef False
          fs <- mapListST (\fg => if not (canPromote fg) then pure fg else do
              Just ns <- promoteFnST eligible tally fg | Nothing => pure fg
              writeSTRef anyEd True
              pure ({ nodes := ns } fg)) input.fns
          ch <- readSTRef anyEd
          pure (if ch then Just ({ fns := fs } input) else Nothing, !(readSTRef tally)))
    case promotedMod of
      Nothing => Right (Revised (StaticCells input linked 0) (unchanged linked))
      Just out => do
        ok <- checkLinked PhPostArrays imports out
        -- A4 R2 boundary: StaticPromote produces real `out` and `ok`; needs A4's public
        -- Sweep constructor certifying FreshCell -> StaticCell on closed immutable constructors.
        Right (Revised (StaticCells out ok count) (unchanged ok)))
