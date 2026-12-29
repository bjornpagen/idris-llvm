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
import UOp.Pass.Carrier
import UOp.Pass.STTables
import UOp.Pass.Sweep
import UOp.Proofs.Eval

%hide Prelude.(>>)
%default total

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
               (revision : BodyRevision (\_ => ()) input.fns) ->
               (tally : Nat) ->
               (0 sumsOk : ClosedPromoSums input allowed) ->
               (0 fnsOk : All2 (FnPromoProof allowed) input.fns revision.bodies) ->
               PromoRun input

||| The input phase excludes resets. Reuse pairing only sees the resulting
||| allocation forms, so a promoted cell cannot be its fresh destination.
export
runStaticPromotion : (0 src : Subject hw imports) -> {0 m : UIRModule} ->
                     (1 job : Pipeline.Start src PromoteAt imports m) ->
                     Either StaticPromoteError (Change {a=Promotion imports m} src Nothing Nothing PhPostArrays PhPostArrays m (.promoted))
runStaticPromotion src job = takeInput job $ \t =>
  let AtPromote imports = stageSpec t
      Element input Refl = stageSubject t
      linked = stageLinked t
      env = moduleTypeEnvOf input
      res : Either StaticPromoteError (PromoRun input)
      res = runST (\s => do
        eligible <- closedSumsST {s} promotionDependencies env input.fns
        allowed <- collectAllowedST eligible input.sums
        Just (Element () sumsOk) <- pure (checkClosedPromoSums input allowed)
          | Nothing => pure (Left ErrPromoSumsNotClosed)
        case allowed of
          NLeaf => pure (Right (MkPromoRun NLeaf (Arena.Revised input.fns [] (allUnedited input.fns)) 0 sumsOk (allRefl input.fns)))
          _ => do
            Right (PromotedInOrder rev tally fnsOk) <-
              promoteFnsST allowed input.fns (\fg =>
                if hasFreshCon fg then promoteFnST eligible fg else pure Nothing)
              | Left (fnNm, reason) => pure (Left (ErrPromoFnRejected fnNm (show reason)))
            pure (Right (MkPromoRun allowed rev tally sumsOk fnsOk)))
  in case res of
       Left err => Left err
       Right (MkPromoRun allowed rev tally sumsOk fnsOk) =>
         if tally == 0
           then Right (Revised (StaticCells input linked 0) (unchanged linked))
           else
             case checkRevision PhPostArrays imports input linked rev of
               Left err => Left (ErrPromoLink err)
               Right ok =>
                 case input of
                   MkUIRModule _ _ _ _ _ =>
                     let 0 pRev = promoteStaticRevision linked ok Refl Refl Refl Refl sumsOk fnsOk
                     in Right (Revised (StaticCells (revisedModule input rev) ok tally) pRev)
  where
    0 allUnedited : (fs : List FnGraph) -> BodyEdits (\_ => ()) fs fs []
    allUnedited [] = Unedited
    allUnedited (_ :: fs) = RetainedBody () (allUnedited fs)

    0 allRefl : {0 allowed : NatMap ()} -> (fs : List FnGraph) -> All2 (FnPromoProof allowed) fs fs
    allRefl [] = Nil2
    allRefl (f :: fs) = Cons2 (fnPromoRefl f) (allRefl fs)
