-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Core types, verification helpers, and machine-checked closure-elimination
||| theorem for `UOp.Pass.Defunc`.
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

||| Independently verify every function in a `UIRModule` at pipeline phase `ph`.
public export
verifyModule : Phase -> UIRModule -> Either (String, VerifyError) ()
verifyModule ph m = go (moduleVerifyIndex m.sums m.fns) m.fns
  where
    go : VerifyIndex -> List FnGraph -> Either (String, VerifyError) ()
    go _ [] = Right ()
    go ix (fg :: rest) =
      case verifyFnWith ph ix fg of
        Left err => Left (fg.fnName, err)
        Right _  => go ix rest

-- Closure type predicates, total rewriting, and machine-checked elimination proof

mutual
  public export
  tyHasClosure : Ty -> Bool
  tyHasClosure (TClosure _)  = True
  tyHasClosure (TProd xs)    = tyListHasClosure xs
  tyHasClosure (TArray _ a)  = tyHasClosure a
  tyHasClosure (TLArray _ a) = tyHasClosure a
  tyHasClosure (TIORef a)    = tyHasClosure a
  tyHasClosure (TIOArray a)  = tyHasClosure a
  tyHasClosure (TMemo a)     = tyHasClosure a
  tyHasClosure (THolePtr a)  = tyHasClosure a
  tyHasClosure (TVec _ a)    = tyHasClosure a
  tyHasClosure _             = False

  public export
  tyListHasClosure : List Ty -> Bool
  tyListHasClosure []        = False
  tyListHasClosure (t :: ts) = tyHasClosure t || tyListHasClosure ts

mutual
  public export
  allClosuresMapped : List (Nat, Nat) -> Ty -> Bool
  allClosuresMapped m (TClosure cid) = isJust (lookup cid m)
  allClosuresMapped m (TProd xs)     = allClosuresMappedList m xs
  allClosuresMapped m (TArray _ a)   = allClosuresMapped m a
  allClosuresMapped m (TLArray _ a)  = allClosuresMapped m a
  allClosuresMapped m (TIORef a)     = allClosuresMapped m a
  allClosuresMapped m (TIOArray a)   = allClosuresMapped m a
  allClosuresMapped m (TMemo a)      = allClosuresMapped m a
  allClosuresMapped m (THolePtr a)   = allClosuresMapped m a
  allClosuresMapped m (TVec _ a)     = allClosuresMapped m a
  allClosuresMapped _ _              = True

  public export
  allClosuresMappedList : List (Nat, Nat) -> List Ty -> Bool
  allClosuresMappedList _ []        = True
  allClosuresMappedList m (t :: ts) = allClosuresMapped m t && allClosuresMappedList m ts

mutual
  public export
  rewriteClosureTy : List (Nat, Nat) -> Ty -> Ty
  rewriteClosureTy m (TClosure cid) =
    case lookup cid m of
      Just sid => TSum sid
      Nothing  => TClosure cid
  rewriteClosureTy m (TProd xs)     = TProd (rewriteClosureTyList m xs)
  rewriteClosureTy m (TArray r a)   = TArray r (rewriteClosureTy m a)
  rewriteClosureTy m (TLArray r a)  = TLArray r (rewriteClosureTy m a)
  rewriteClosureTy m (TIORef a)     = TIORef (rewriteClosureTy m a)
  rewriteClosureTy m (TIOArray a)   = TIOArray (rewriteClosureTy m a)
  rewriteClosureTy m (TMemo a)      = TMemo (rewriteClosureTy m a)
  rewriteClosureTy m (THolePtr a)   = THolePtr (rewriteClosureTy m a)
  rewriteClosureTy m (TVec n a)     = TVec n (rewriteClosureTy m a)
  rewriteClosureTy _ t              = t

  public export
  rewriteClosureTyList : List (Nat, Nat) -> List Ty -> List Ty
  rewriteClosureTyList _ []        = []
  rewriteClosureTyList m (t :: ts) = rewriteClosureTy m t :: rewriteClosureTyList m ts

boolAndTrueL : (a, b : Bool) -> (a && b) = True -> (a = True, b = True)
boolAndTrueL True  True  _ = (Refl, Refl)
boolAndTrueL False _     p = absurd p
boolAndTrueL True  False p = absurd p

mutual
  ||| Universal theorem: whenever `closToSum` maps every `TClosure` inside `t`,
  ||| `rewriteClosureTy closToSum t` is guaranteed 100% closure-free.
  public export
  rewriteEliminatesClosures : (m : List (Nat, Nat)) -> (t : Ty) ->
                              allClosuresMapped m t = True ->
                              tyHasClosure (rewriteClosureTy m t) = False
  rewriteEliminatesClosures m (TClosure cid) ok with (lookup cid m)
    _ | Just _  = Refl
    _ | Nothing = absurd ok
  rewriteEliminatesClosures m (TProd xs)    ok = rewriteEliminatesClosuresList m xs ok
  rewriteEliminatesClosures m (TArray _ a)  ok = rewriteEliminatesClosures m a ok
  rewriteEliminatesClosures m (TLArray _ a) ok = rewriteEliminatesClosures m a ok
  rewriteEliminatesClosures m (TIORef a)    ok = rewriteEliminatesClosures m a ok
  rewriteEliminatesClosures m (TIOArray a)  ok = rewriteEliminatesClosures m a ok
  rewriteEliminatesClosures m (TMemo a)     ok = rewriteEliminatesClosures m a ok
  rewriteEliminatesClosures m (THolePtr a)  ok = rewriteEliminatesClosures m a ok
  rewriteEliminatesClosures _ TUnit         _  = Refl
  rewriteEliminatesClosures _ TBool         _  = Refl
  rewriteEliminatesClosures _ (TInt _ _)    _  = Refl
  rewriteEliminatesClosures _ TF64          _  = Refl
  rewriteEliminatesClosures _ TChar         _  = Refl
  rewriteEliminatesClosures _ TBig          _  = Refl
  rewriteEliminatesClosures _ TStr          _  = Refl
  rewriteEliminatesClosures _ TBuilder      _  = Refl
  rewriteEliminatesClosures _ THandle       _  = Refl
  rewriteEliminatesClosures _ (TSum _)      _  = Refl
  rewriteEliminatesClosures _ TBuffer       _  = Refl
  rewriteEliminatesClosures _ TReuseTok     _  = Refl
  rewriteEliminatesClosures _ (TForeign _)  _  = Refl
  rewriteEliminatesClosures _ TF32          _  = Refl
  rewriteEliminatesClosures _ TF16          _  = Refl
  rewriteEliminatesClosures _ TBF16         _  = Refl
  rewriteEliminatesClosures _ TF8E4M3       _  = Refl
  rewriteEliminatesClosures _ TF8E5M2       _  = Refl
  rewriteEliminatesClosures _ (TPacked4 _)  _  = Refl
  rewriteEliminatesClosures m (TVec _ a)    ok = rewriteEliminatesClosures m a ok

  public export
  rewriteEliminatesClosuresList : (m : List (Nat, Nat)) -> (ts : List Ty) ->
                                  allClosuresMappedList m ts = True ->
                                  tyListHasClosure (rewriteClosureTyList m ts) = False
  rewriteEliminatesClosuresList _ []        _  = Refl
  rewriteEliminatesClosuresList m (t :: ts) ok =
    let (okT, okTs) = boolAndTrueL (allClosuresMapped m t) (allClosuresMappedList m ts) ok
    in rewrite rewriteEliminatesClosures m t okT in
       rewriteEliminatesClosuresList m ts okTs

||| True iff a `UIRModule` contains zero `OpLambda`, zero `OpApply`, zero
||| `RgnLambda`, and zero `TClosure` anywhere in sums, signatures, or nodes.
public export
isClosureFree : UIRModule -> Bool
isClosureFree m =
     all (\(_, cs) => all (\fs => not (tyListHasClosure fs)) cs) m.sums
  && all fnClean m.fns
  where
    fnClean : FnGraph -> Bool
    fnClean fg =
         not (tyHasClosure fg.retTy)
      && all (\p => not (tyHasClosure (Builtin.fst p))) fg.params
      && all (\rn => rn.kind /= RgnLambda) fg.regions
      && all (\nd => nd.op /= OpLambda && nd.op /= OpApply && not (tyHasClosure nd.ty)) fg.nodes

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

||| Merge declared explicit-parameter ownership modes across alternatives of
||| the same closure family without clobbering declared `Borrow`/`Unique` or
||| fabricating exclusivity (`Unique`) on non-unique alternatives:
||| - Identical modes stay exact (`Borrow`/`Owned`/`Unique`).
||| - `Owned` + `Borrow` widens to `Owned` (caller transfers ownership once;
|||   Perceus drops on the borrowing arm; zero exclusivity fabricated).
||| - Mixing `Unique` with `Owned` or `Borrow` is rejected as a contract conflict.
public export
mergeArgMode : OwnershipMode -> OwnershipMode -> Either String OwnershipMode
mergeArgMode Borrow Borrow = Right Borrow
mergeArgMode Owned  Owned  = Right Owned
mergeArgMode Unique Unique = Right Unique
mergeArgMode Owned  Borrow = Right Owned
mergeArgMode Borrow Owned  = Right Owned
mergeArgMode Unique other  = Left ("conflicting explicit parameter ownership mode: Unique vs " ++ show other)
mergeArgMode other  Unique = Left ("conflicting explicit parameter ownership mode: " ++ show other ++ " vs Unique")

public export
0 mergeArgModeNeverFabricatesUnique :
    (m1, m2 : OwnershipMode) -> mergeArgMode m1 m2 = Right Unique -> (m1 = Unique, m2 = Unique)
mergeArgModeNeverFabricatesUnique Unique Unique Refl = (Refl, Refl)
mergeArgModeNeverFabricatesUnique Borrow Borrow Refl impossible
mergeArgModeNeverFabricatesUnique Owned  Owned  Refl impossible
mergeArgModeNeverFabricatesUnique Owned  Borrow Refl impossible
mergeArgModeNeverFabricatesUnique Borrow Owned  Refl impossible
mergeArgModeNeverFabricatesUnique Unique Borrow Refl impossible
mergeArgModeNeverFabricatesUnique Unique Owned  Refl impossible
mergeArgModeNeverFabricatesUnique Borrow Unique Refl impossible
mergeArgModeNeverFabricatesUnique Owned  Unique Refl impossible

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
  argParams   : List (Ty, OwnershipMode)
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
  hasAnyApply   : Bool
  allLambdas    : List LambdaSite
  families      : List ClosFamily
  sortedClosIds : List Nat
  closToSum     : List (Nat, Nat)
  extraErrors   : List (Nat, String)

public export
defaultFamily : Nat -> ClosFamily
defaultFamily cid = MkClosFamily cid 0 ("__idris_apply_clos_" ++ show cid) FamUnobserved False []

public export
validateDefuncPlan : DefuncPlan -> Either (List (Nat, String)) (List ResolvedFamily)
validateDefuncPlan plan =
  let (errs, resolved) = go plan.families [] []
      allErrs = plan.extraErrors ++ reverse errs
  in case allErrs of
       [] => Right (reverse resolved)
       es => Left es
  where
    go : List ClosFamily -> List (Nat, String) -> List ResolvedFamily ->
         (List (Nat, String), List ResolvedFamily)
    go [] errs acc = (errs, acc)
    go (fam :: rest) errs acc =
      case resolveFamilyContract fam.contract fam.hasUniqueCapture of
        Left msg  => go rest ((fam.closId, msg) :: errs) acc
        Right sig => go rest errs (MkResolvedFamily fam.closId fam.sumId 0 fam.dispatchName sig fam.lambdaIndices :: acc)
