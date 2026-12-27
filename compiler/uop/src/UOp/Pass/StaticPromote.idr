-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Static `.rodata` promotion for pure closed constant constructor cells.
|||
||| Before ownership lowering, a worklist discovers closed constructors.
||| Only literals and other closed cells can supply a static field.
||| Certification and the sealed `Revision` rule live in `UOp.Pass.Sweep`
||| (A5 `#21`, `f8e6f539`).
module UOp.Pass.StaticPromote

import Data.DPair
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

private
0 revAll2 : {0 r : a -> b -> Type} -> {0 xs, xAcc : List a} -> {0 ys, yAcc : List b} ->
            All2 r xs ys -> All2 r xAcc yAcc ->
            All2 r (reverseOnto xAcc xs) (reverseOnto yAcc ys)
revAll2 Nil2 acc = acc
revAll2 (Cons2 p ps) acc = revAll2 ps (Cons2 p acc)

private
0 revOntoApp : (acc, xs : List a) -> reverseOnto acc xs = reverseOnto [] xs ++ acc
revOntoApp acc [] = Refl
revOntoApp acc (x :: xs) =
  trans (revOntoApp (x :: acc) xs)
        (trans (sym (appendAssociative (reverseOnto [] xs) [x] acc))
               (cong (++ acc) (sym (revOntoApp [x] xs))))

private
0 revRevAux : (xs, acc : List a) -> reverse (reverseOnto acc xs) = reverse acc ++ xs
revRevAux [] acc = sym (appendNilRightNeutral (reverse acc))
revRevAux (x :: xs) acc =
  trans (revRevAux xs (x :: acc))
        (trans (cong (++ xs) (revOntoApp [x] acc))
               (appendAssociative (reverse acc) [x] xs))

private
0 revRev : (xs : List a) -> reverse (reverse xs) = xs
revRev xs = revRevAux xs []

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

private
promoteFnsST : (Nat -> ST s Bool) -> (allowed : NatMap ()) -> (fns : List FnGraph) ->
               ST s (Either VerifyError (outFns : List FnGraph ** (Nat, 0 _ : All2 (FnPromoProof allowed) fns outFns)))
promoteFnsST eligible allowed fns = go fns [] [] 0 Nil2 Refl
  where
    go : (rest, fAcc, aAcc : List FnGraph) -> Nat ->
         (0 revOk : All2 (FnPromoProof allowed) fAcc aAcc) ->
         (0 eqFns : reverseOnto fAcc rest = reverse fns) ->
         ST s (Either VerifyError (outFns : List FnGraph ** (Nat, 0 _ : All2 (FnPromoProof allowed) fns outFns)))
    go [] fAcc aAcc count revOk eqFns =
      let outFns = reverse aAcc
          0 fnsOk : All2 (FnPromoProof allowed) fns outFns
          fnsOk = replace {p = \xs => All2 (FnPromoProof allowed) xs outFns}
                          (trans (cong reverse eqFns) (revRev fns))
                          (revAll2 revOk Nil2)
      in pure (Right (outFns ** (count, fnsOk)))
    go (fg :: rest) fAcc aAcc count revOk eqFns =
      if not (hasFreshCon fg)
        then go rest (fg :: fAcc) (fg :: aAcc) count (Cons2 (fnPromoRefl fg) revOk) eqFns
        else do
          Just ord <- promoteFnST eligible fg
            | Nothing => go rest (fg :: fAcc) (fg :: aAcc) count (Cons2 (fnPromoRefl fg) revOk) eqFns
          case promoteFnFromOrder allowed fg ord of
            Left _ =>
              let badId = case ord of
                    (u :: _) => u
                    []       => fst (allot emptyBound)
              in pure (Left (ErrInFunction fg.fnName (ErrPhaseViolation PhPostArrays OpCon badId)))
            Right (Element afterFg fnOk) =>
              go rest (fg :: fAcc) (afterFg :: aAcc) (count + length ord) (Cons2 fnOk revOk) eqFns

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
runStaticPromotion : (imports : RustRegistry) -> (0 src : SourceGraph hw imports) -> {0 m : UIRModule} ->
                     (1 job : Pipeline.Start src PromoteAt imports m m) -> LinkedProof PhPostArrays imports m ->
                     Either VerifyError (Change {a=Promotion imports m} src Nothing Nothing PhPostArrays PhPostArrays m (.promoted))
runStaticPromotion imports src job linked = takeInput job (\(Given input) => do
    let env = moduleTypeEnvOf input
        res = runST (\s => do
          eligible <- closedSumsST {s} promotionDependencies env input.fns
          allowed <- collectAllowedST eligible input.sums
          Just (Element () sumsOk) <- pure (checkClosedPromoSums input allowed)
            | Nothing => pure (Left (ErrDuplicateSum 0))
          Right (afterFns ** (tally, fnsOk)) <- promoteFnsST eligible allowed input.fns
            | Left err => pure (Left err)
          pure (Right (allowed ** afterFns ** (tally, sumsOk, fnsOk))))
    case res of
      Left err => Left err
      Right (allowed ** afterFns ** (tally, sumsOk, fnsOk)) =>
        if tally == 0
          then Right (Revised (StaticCells input linked 0) (unchanged linked))
          else do
            let out = MkUIRModule input.roots input.nextFn input.sums input.closures afterFns
            ok <- checkLinked PhPostArrays imports out
            let 0 rev = promoteStaticRevision linked ok Refl Refl Refl Refl sumsOk fnsOk
            Right (Revised (StaticCells out ok tally) rev))
