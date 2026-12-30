-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Declarations, lifting records, flat `Linear.ST` graph compaction, region
||| ancestry queries, and O(1) closure-type remapping for `UOp.Pass.Defunc`.
module UOp.Pass.Defunc.Graph

import Data.DPair
import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Module
import UOp.Op
import public UOp.Pass.Graph
import UOp.Pass.Graph
import public UOp.Pass.Rewrite.Pure
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

-- Public pass statistics & lifting records for functions and suspensions

public export
record DefuncStats where
  constructor MkDefuncStats
  lambdasLowered     : Nat
  appliesDispatched  : Nat
  sumsCreated        : Nat
  dispatchFnsCreated : Nat

public export
Eq DefuncStats where
  a == b = a.lambdasLowered     == b.lambdasLowered
        && a.appliesDispatched  == b.appliesDispatched
        && a.sumsCreated        == b.sumsCreated
        && a.dispatchFnsCreated == b.dispatchFnsCreated

public export
Show DefuncStats where
  show s = "DefuncStats(lambdas=" ++ show s.lambdasLowered
        ++ ", applies=" ++ show s.appliesDispatched
        ++ ", sums=" ++ show s.sumsCreated
        ++ ", dispatchFns=" ++ show s.dispatchFnsCreated ++ ")"

-- A closure may enclose a suspension. Closing the latter is the
-- stronger boundary and must also exclude every remaining closure.
public export
data CloseStage = Functions | Suspensions

mutual
  public export
  closedTy : CloseStage -> Ty -> Bool
  closedTy _ (TClosure _) = False
  closedTy k (TMemo a) = case k of Functions => closedTy Functions a; Suspensions => False
  closedTy k (TProd ts) = closedTys k ts
  closedTy k (TArray _ a) = closedTy k a
  closedTy k (TLArray _ a) = closedTy k a
  closedTy k (TIOArray a) = closedTy k a
  closedTy k (TIORef a) = closedTy k a
  closedTy k (THolePtr a) = closedTy k a
  closedTy k (TVec _ a) = closedTy k a
  closedTy _ _ = True

  public export
  closedTys : CloseStage -> List Ty -> Bool
  closedTys _ [] = True
  closedTys k (a :: ts) = closedTy k a && closedTys k ts

export
allClosed : CloseStage -> FnGraph -> Bool
allClosed k fg = closedTy k fg.retTy
              && allList (allList (closedTy k . argTy) . args) fg.regions
              && allList (closedTy k . (.ty)) fg.nodes

export
dispatchNameFor : Nat -> String
dispatchNameFor cid = "__idris_apply_clos_" ++ show cid

export
narrowDispatchNameFor : Nat -> Nat -> String
narrowDispatchNameFor cid sub = "__idris_apply_clos_" ++ show cid ++ "_" ++ show sub

public export
record LambdaSite where
  constructor MkLambdaSite
  source      : FnId
  closId      : Nat
  depth       : Nat
  ctorId      : Nat
  lamNodeId   : UOpId
  bodyRgn     : RegionId
  lifted      : FnId
  liftedName  : String
  capParams   : List (Ty, OwnershipMode)

||| The signature is the checked declaration. Sites supply only the
||| environment fields and their deterministic constructor order.
public export
record ResolvedFamily where
  constructor MkResolvedFamily
  closId        : Nat
  sumId         : Nat
  dispatcher    : FnId
  dispatchName  : String
  sig           : ClosSig
  sites         : List LambdaSite

-- Closure-type closing and graph compaction

public export
data Closing : Type -> CloseStage -> Type where
  Dispatch : STTable s ResolvedFamily -> Closing s Functions
  Suspend : (Ty -> ST s Nat) -> Closing s Suspensions

Closed : CloseStage -> Type
Closed k = Subset Ty (\t => closedTy k t = True)

mutual
  convert : Closing s k -> Ty -> ST s (Maybe (Closed k))
  convert (Dispatch families) (TClosure cid) =
    map (map (\fam => Element (TSum fam.sumId) Refl)) (lookupST families cid)
  convert (Suspend _) (TClosure _) = pure Nothing
  convert env@(Dispatch _) (TMemo t) =
    map (map (\(Element a ok) => Element (TMemo a) ok)) (convert env t)
  convert env@(Suspend family) (TMemo t) = do
    Just (Element a _) <- convert env t | _ => pure Nothing
    map (\sid => Just (Element (TIORef (TSum sid)) Refl)) (family a)
  convert env (TProd ts) = map (map (\(Element xs ok) => Element (TProd xs) ok)) (convertList env ts)
  convert env (TArray r t) = map (map (\(Element a ok) => Element (TArray r a) ok)) (convert env t)
  convert env (TLArray r t) = map (map (\(Element a ok) => Element (TLArray r a) ok)) (convert env t)
  convert env (TIORef t) = map (map (\(Element a ok) => Element (TIORef a) ok)) (convert env t)
  convert env (TIOArray t) = map (map (\(Element a ok) => Element (TIOArray a) ok)) (convert env t)
  convert env (TVec n t) = map (map (\(Element a ok) => Element (TVec n a) ok)) (convert env t)
  convert env (THolePtr t) = map (map (\(Element a ok) => Element (THolePtr a) ok)) (convert env t)
  convert _ t = pure $ case t of
    TUnit => Just (Element t Refl)
    TBool => Just (Element t Refl)
    TInt _ _ => Just (Element t Refl)
    TF64 => Just (Element t Refl)
    TChar => Just (Element t Refl)
    TBig => Just (Element t Refl)
    TStr => Just (Element t Refl)
    TBuilder => Just (Element t Refl)
    TSum _ => Just (Element t Refl)
    TBuffer => Just (Element t Refl)
    TReuseTok => Just (Element t Refl)
    TF32 => Just (Element t Refl)
    TF16 => Just (Element t Refl)
    TBF16 => Just (Element t Refl)
    TF8E4M3 => Just (Element t Refl)
    TF8E5M2 => Just (Element t Refl)
    TPacked4 _ => Just (Element t Refl)
    TFin _ => Just (Element t Refl)
    _ => Nothing

  convertList : Closing s k -> List Ty -> ST s (Maybe (Subset (List Ty) (\ts => closedTys k ts = True)))
  convertList _ [] = pure (Just (Element [] Refl))
  convertList env (t :: ts) = do
    Just (Element a ok) <- convert env t | _ => pure Nothing
    Just (Element rest good) <- convertList env ts | _ => pure Nothing
    pure (Just (Element (a :: rest) (rewrite ok in good)))

export
closeType : Closing s k -> Ty -> ST s (Either VerifyError Ty)
closeType env ty = map (maybe (Left (ErrOpenType ty)) (Right . fst)) (convert env ty)

export
closeRegions : Closing s k -> List RegionNode -> ST s (Either VerifyError (List RegionNode))
closeRegions env = mapCheckedST (\r => map (map (\args => { args := args } r))
  (mapCheckedST (\a => map (map (\t => { argTy := t } a)) (closeType env a.argTy)) r.args))

export
closeSum : Closing s k -> (Nat, List (List Ty)) -> ST s (Either VerifyError (Nat, List (List Ty)))
closeSum env (sid, cs) = map (map (sid,)) (mapCheckedST (\fields =>
  map (maybe (Left (ErrOpenType (TSum sid))) (Right . fst)) (convertList env fields)) cs)

export
regionDepthST : Nat -> STMap RegionId s RegionNode -> RegionId -> RegionId -> ST s (Either VerifyError Nat)
regionDepthST limit rm root = walk limit 0
  where
    walk : Nat -> Nat -> RegionId -> ST s (Either VerifyError Nat)
    walk Z _ r = pure (Left (ErrCyclicRegionTree r))
    walk (S fuel) depth r = do
      Just row <- lookupST rm r | Nothing => pure (Left (ErrMissingRegion r))
      case row.parent of
        Nothing => pure (if r == root && row.kind == RgnFnBody then Right depth else Left (ErrOrphanRegion r))
        Just parent => walk fuel (S depth) parent

public export
retargetLambdaToClosureCtor : Nat -> Nat -> Bool -> UOpNode -> UOpNode
retargetLambdaToClosureCtor sumId ctorId isZeroCap nd =
  if isZeroCap
    then recipeNode nd.nodeId nd.home (PKConst (CAtom sumId ctorId))
    else (mkStmtNode nd.nodeId (TSum sumId) nd.home nd.src (InstCon sumId ctorId FreshCell)).node

export
rewriteApplyToCall : FnId -> List UOpId -> UOpNode -> UOpNode
rewriteApplyToCall callee inputs nd =
  (mkStmtNode nd.nodeId nd.ty nd.home inputs (InstCall callee)).node

public export
pruneCaptureNode : List UOpId -> UOpNode -> UOpNode
pruneCaptureNode liveSrc nd = case nd.instr of
  InstMemoDelay caf r =>
    (mkStmtNode nd.nodeId nd.ty nd.home liveSrc (InstMemoDelay (caf && isNil nd.src) r)).node
  InstLambda cid r =>
    (mkStmtNode nd.nodeId (TClosure cid) nd.home liveSrc (InstLambda cid r)).node
  _ => nd

public export
compactFnGraphCheckedST : FnGraph -> STSet UOpId s -> STSet RegionId s ->
                          (UOpId -> ST s Bool) -> ST s (Either VerifyError FnGraph)
compactFnGraphCheckedST fg rmNodeBits rmRgnBits unschedule = do
  let ds = definitionsOf fg
      keepDef : Definition -> ST s Bool
      keepDef (Argument r _) = map not (testBitST rmRgnBits r)
      keepDef (Result n) = map not (testBitST rmNodeBits n.nodeId)
      retain : UOpId -> ST s (List UOpId)
      retain u = do
        False <- testBitST rmNodeBits u | _ => pure []
        skip <- unschedule u
        pure (if skip then [] else [u])
  nodes <- rankLive defId ds (idExtent defId ds emptyBound) keepDef
  regions <- rankLive (.rgnId) fg.regions (idExtent (.rgnId) fg.regions emptyBound)
                      (map not . testBitST rmRgnBits . (.rgnId))
  packGraphST fg nodes regions (expandStmtsST retain)
