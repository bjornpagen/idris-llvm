-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Signatures and closure-family resolution for lifted functions and delays.
module UOp.Pass.DefuncTypes

import Data.List
import Data.Maybe
import UOp.Arena
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Types
import UOp.Wire

%default total

-- Public pass statistics & module-level verification helpers

public export
record DefuncStats where
  constructor MkDefuncStats
  lambdasLowered     : Nat
  appliesDispatched  : Nat
  sumsCreated        : Nat
  dispatchFnsCreated : Nat

public export
emptyDefuncStats : DefuncStats
emptyDefuncStats = MkDefuncStats 0 0 0 0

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

public export
moduleFnSigs : UIRModule -> List FnSig
moduleFnSigs m = map graphSignature m.fns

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
              && all (all (closedTy k . argTy) . args) fg.regions
              && all (closedTy k . ty) fg.nodes

-- Closed closure-family contracts & ownership-mode agreement

||| Exhaustive return-type evidence across all `OpReturn` and `OpTailCall`
||| terminators within a single `RgnLambda` body (zero first-observation guesses).
public export
data LambdaRetEvidence
  = LamRetDiverges
  | LamRetAgreed Ty
  | LamRetConflict String

public export
mergeLambdaRet : LambdaRetEvidence -> Ty -> LambdaRetEvidence
mergeLambdaRet LamRetDiverges     t = LamRetAgreed t
mergeLambdaRet (LamRetAgreed t0)  t =
  if t0 == t then LamRetAgreed t0
  else LamRetConflict ("lambda body returns conflicting types " ++ show t0 ++ " vs " ++ show t)
mergeLambdaRet (LamRetConflict e) _ = LamRetConflict e

public export
mergeArgParams : List (Ty, OwnershipMode) -> List (Ty, OwnershipMode) ->
                 Either String (List (Ty, OwnershipMode))
mergeArgParams [] [] = Right []
mergeArgParams ((t1, m1) :: ps1) ((t2, m2) :: ps2) =
  if t1 /= t2
    then Left ("closure family argument type mismatch: " ++ show t1 ++ " vs " ++ show t2)
    else do
      m <- mergeArgMode m1 m2
      rest <- mergeArgParams ps1 ps2
      Right ((t1, m) :: rest)
mergeArgParams _ _ = Left "closure family argument arity mismatch"

||| Closed sum representing observed closure-family signature evidence across
||| ALL `OpLambda` and `OpApply` sites for a `closId`. Order-independent and
||| conflict-preserving (no silent first-observation guesses).
public export
data FamilyContract
  = FamUnobserved
  | FamFromApply (List Ty) Ty
  | FamFromLambdaOnly (List (Ty, OwnershipMode)) (Maybe Ty)
  | FamConflict String

public export
recordFamilyConflict : FamilyContract -> String -> FamilyContract
recordFamilyConflict (FamConflict prev) _ = FamConflict prev
recordFamilyConflict _ msg = FamConflict msg

public export
observeLambdaContract : FamilyContract -> List (Ty, OwnershipMode) -> Maybe Ty -> FamilyContract
observeLambdaContract (FamConflict e) _ _ = FamConflict e
observeLambdaContract FamUnobserved argPs mRet = FamFromLambdaOnly argPs mRet
observeLambdaContract (FamFromApply appArgs appRet) argPs mRet =
  if map Builtin.fst argPs /= appArgs
    then FamConflict ("lambda args " ++ show (map Builtin.fst argPs) ++ " disagree with apply args " ++ show appArgs)
    else case mRet of
      Nothing => FamFromLambdaOnly argPs (Just appRet)
      Just rt =>
        if rt == appRet then FamFromLambdaOnly argPs (Just appRet)
        else FamConflict ("lambda return " ++ show rt ++ " disagrees with apply return " ++ show appRet)
observeLambdaContract (FamFromLambdaOnly prevPs prevRet) argPs mRet =
  case mergeArgParams prevPs argPs of
    Left err => FamConflict err
    Right mergedPs =>
      case (prevRet, mRet) of
        (Nothing, r) => FamFromLambdaOnly mergedPs r
        (r, Nothing) => FamFromLambdaOnly mergedPs r
        (Just r0, Just r1) =>
          if r0 == r1 then FamFromLambdaOnly mergedPs (Just r0)
          else FamConflict ("lambda return " ++ show r1 ++ " disagrees with previous " ++ show r0)

public export
observeApplyContract : FamilyContract -> List Ty -> Ty -> FamilyContract
observeApplyContract (FamConflict e) _ _ = FamConflict e
observeApplyContract FamUnobserved appArgs appRet = FamFromApply appArgs appRet
observeApplyContract (FamFromApply prevArgs prevRet) appArgs appRet =
  if prevArgs == appArgs && prevRet == appRet
    then FamFromApply prevArgs prevRet
    else FamConflict ("apply signature (" ++ show appArgs ++ ") -> " ++ show appRet
                   ++ " disagrees with previous (" ++ show prevArgs ++ ") -> " ++ show prevRet)
observeApplyContract (FamFromLambdaOnly argPs prevRet) appArgs appRet =
  if map Builtin.fst argPs /= appArgs
    then FamConflict ("apply args " ++ show appArgs ++ " disagree with lambda args " ++ show (map Builtin.fst argPs))
    else case prevRet of
      Nothing => FamFromLambdaOnly argPs (Just appRet)
      Just rt =>
        if rt == appRet then FamFromLambdaOnly argPs (Just rt)
        else FamConflict ("apply return " ++ show appRet ++ " disagrees with lambda return " ++ show rt)

||| Verified, conflict-free calling signature for a closure family, minted once
||| at the collection-to-lowering boundary so `FamConflict` is unrepresentable
||| during lifting, dispatcher synthesis, and `OpApply` rewriting.
public export
record ResolvedClosSig where
  constructor MkResolvedClosSig
  argParams        : List (Ty, OwnershipMode)
  retTy            : Ty
  hasUniqueCapture : Bool

public export
resolveFamilyContract : FamilyContract -> Bool -> Either String ResolvedClosSig
resolveFamilyContract FamUnobserved _ =
  Right (MkResolvedClosSig [] TUnit False)
resolveFamilyContract (FamFromApply argTys retTy) _ =
  -- Uninhabited closure applied without any lambda definition: dispatcher takes
  -- Owned args matching the apply site and crashes with `CrashNoClauseMatched`.
  Right (MkResolvedClosSig (map (\t => (t, Owned)) argTys) retTy False)
resolveFamilyContract (FamFromLambdaOnly argParams mRet) hasUniqCap =
  Right (MkResolvedClosSig argParams (fromMaybe TUnit mRet) hasUniqCap)
resolveFamilyContract (FamConflict msg) _ = Left msg

-- Defunctionalization plan records

public export
record LambdaSite where
  constructor MkLambdaSite
  fnIdx       : Nat
  closId      : Nat
  depth       : Nat
  ctorId      : Nat
  liftedFnIdx : Nat
  lamNodeId   : UOpId
  bodyRgn     : RegionId
  liftedName  : String
  capParams   : List (Ty, OwnershipMode)

public export
record ClosFamily where
  constructor MkClosFamily
  closId           : Nat
  sumId            : Nat
  dispatchName     : String
  contract         : FamilyContract
  hasUniqueCapture : Bool
  lambdaIndices    : List Nat

public export
record ResolvedFamily where
  constructor MkResolvedFamily
  closId        : Nat
  sumId         : Nat
  dispatchFnIdx : Nat
  dispatchName  : String
  sig           : ResolvedClosSig
  lambdaIndices : List Nat

public export
record DefuncPlan where
  constructor MkDefuncPlan
  origFnCount   : Nat
  allLambdas    : List LambdaSite
  families      : List ClosFamily
  extraErrors   : List (Nat, String)

public export
defaultFamily : Nat -> ClosFamily
defaultFamily cid = MkClosFamily cid 0 ("__idris_apply_clos_" ++ show cid) FamUnobserved False []

public export
validateDefuncPlan : DefuncPlan -> Either (List (Nat, String)) (List ResolvedFamily)
validateDefuncPlan plan =
  let (errs, resolved) = go (plan.origFnCount + length plan.allLambdas) plan.families [] []
      allErrs = plan.extraErrors ++ reverse errs
  in case allErrs of
       [] => Right (reverse resolved)
       es => Left es
  where
    go : Nat -> List ClosFamily -> List (Nat, String) -> List ResolvedFamily ->
         (List (Nat, String), List ResolvedFamily)
    go _ [] errs acc = (errs, acc)
    go slot (fam :: rest) errs acc =
      case resolveFamilyContract fam.contract fam.hasUniqueCapture of
        Left msg  => go (S slot) rest ((fam.closId, msg) :: errs) acc
        Right sig => go (S slot) rest errs (MkResolvedFamily fam.closId fam.sumId slot fam.dispatchName sig fam.lambdaIndices :: acc)
