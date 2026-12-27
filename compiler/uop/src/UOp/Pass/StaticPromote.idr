-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Static `.rodata` promotion for pure closed constant constructor cells.
|||
||| Before ownership lowering, a worklist discovers closed constructors.
||| Only literals and other closed cells can supply a static field.
||| Certification, traversal (`promoteFnsST`), and the sealed `Revision` rule
||| live in `UOp.Pass.Sweep` (A5 `#21c`, `6e8bac82`).
module UOp.Pass.StaticPromote

import Data.DPair
import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Types
import UOp.Pass
import UOp.Pass.Layout
import UOp.Pass.STTables
import UOp.Pass.Sweep
import UOp.Proofs.Eval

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

private
hasFreshCon : FnGraph -> Bool
hasFreshCon fg = any (\n => case n.instr of InstCon _ _ FreshCell => True; _ => False) fg.nodes

private
collectAllowedST : (Nat -> ST s Bool) -> List (Nat, List (List Ty)) -> ST s (NatMap ())
collectAllowedST eligible = foldListST (\tbl, (sid, _) => do
  ok <- eligible sid
  pure (if ok then nmInsert sid () tbl else tbl)) NLeaf

-- Only a fresh constructor can become static. A reference to a static
-- literal by itself does not require a worklist.
-- Returns the exact Kahn pop order of promoted node IDs.
promoteFnST : (Nat -> ST s Bool) -> FnGraph -> ST s (Maybe (List UOpId))
promoteFnST eligible fg = do
    let nCap = definitionCapacity fg
    immortals  <- newSTBitSet nCap
    readySeeds <- newSTVec 16
    elig       <- newSTVec 16
    orderVec   <- newSTVec 16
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
      seeds <- toListSTVec readySeeds
      Right _ <- visitOnceCheckedST nCap seeds (\u => do
        ignore (pushSTVec orderVec u)
        nexts <- newSTVec 4
        forEachST !(lookupNatMapOr waiting u []) $ \ci => do
          Just (S k) <- readSTArrayNat remDeps ci | _ => pure ()
          writeSTArrayNat remDeps ci k
          whenST (k == 0) $
            whenJustST !(readSTVec elig ci) (\nd => ignore (pushSTVec nexts nd.nodeId))
        toListSTVec nexts) | Left _ => pure Nothing
      ord <- toListSTVec orderVec
      pure (if isNil ord then Nothing else Just ord)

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

public export
data StaticPromoteError
  = ErrPromoSumsNotClosed
  | ErrPromoFnRejected String String
  | ErrPromoLink VerifyError

public export
Eq StaticPromoteError where
  ErrPromoSumsNotClosed == ErrPromoSumsNotClosed = True
  ErrPromoFnRejected f1 r1 == ErrPromoFnRejected f2 r2 = f1 == f2 && r1 == r2
  ErrPromoLink a == ErrPromoLink b = a == b
  _ == _ = False

public export
Show StaticPromoteError where
  show ErrPromoSumsNotClosed = "static promotion eligible sum set failed closure certification"
  show (ErrPromoFnRejected fnNm reason) = "@" ++ fnNm ++ ": static promotion rejected: " ++ reason
  show (ErrPromoLink err) = "verify failed at promotion(PostArrays): " ++ show err

private
data PromoRun : (0 input : UIRModule) -> Type where
  MkPromoRun : (0 allowed : NatMap ()) ->
               (afterFns : List FnGraph) ->
               (tally : Nat) ->
               (0 sumsOk : ClosedPromoSums input allowed) ->
               (0 fnsOk : All2 (FnPromoProof allowed) input.fns afterFns) ->
               PromoRun input

||| The input phase excludes resets. Reuse pairing only sees the resulting
||| allocation forms, so a promoted cell cannot be its fresh destination.
export
runStaticPromotion : (imports : RustRegistry) -> (0 src : SourceGraph hw imports) -> {0 m : UIRModule} ->
                     (1 job : Pipeline.Start src PromoteAt imports m m) -> LinkedProof PhPostArrays imports m ->
                     Either StaticPromoteError (Change {a=Promotion imports m} src Nothing Nothing PhPostArrays PhPostArrays m (.promoted))
runStaticPromotion imports src job linked = takeInput job (\(Given input) =>
    let env = moduleTypeEnvOf input
        res : Either StaticPromoteError (PromoRun input)
        res = runST (\s => do
          eligible <- closedSumsST {s} promotionDependencies env input.fns
          allowed <- collectAllowedST eligible input.sums
          Just (Element () sumsOk) <- pure (checkClosedPromoSums input allowed)
            | Nothing => pure (Left ErrPromoSumsNotClosed)
          Right (afterFns ** (tally, Element () fnsOk)) <-
            promoteFnsST allowed input.fns (\fg =>
              if hasFreshCon fg then promoteFnST eligible fg else pure Nothing)
            | Left (fnNm, reason) => pure (Left (ErrPromoFnRejected fnNm reason))
          pure (Right (MkPromoRun allowed afterFns tally sumsOk fnsOk)))
    in case res of
      Left err => Left err
      Right (MkPromoRun allowed afterFns tally sumsOk fnsOk) =>
        if tally == 0
          then Right (Revised (StaticCells input linked 0) (unchanged linked))
          else
            let out : UIRModule
                out = MkUIRModule input.roots input.nextFn input.sums input.closures afterFns
            in case checkLinked PhPostArrays imports out of
                 Left err => Left (ErrPromoLink err)
                 Right ok =>
                   let 0 rev = promoteStaticRevision linked ok Refl Refl Refl Refl sumsOk fnsOk
                   in Right (Revised (StaticCells out ok tally) rev))
