-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Core types, verification helpers, and machine-checked closure-elimination
||| theorem for `UOp.Pass.Defunc`.
module UOp.Pass.DefuncTypes

import Data.List
import Data.Maybe
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Typed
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
moduleTypeEnv : UIRModule -> TypeEnv
moduleTypeEnv m = MkTypeEnv (map (\(sid, cs) => MkSumMeta sid cs False) m.sums) []

public export
moduleFnSigs : UIRModule -> List FnSig
moduleFnSigs m = map (\fg => MkFnSig fg.fnName fg.params fg.retTy) m.fns

||| Independently verify every function in a `UIRModule` at pipeline phase `ph`.
public export
verifyModule : Phase -> UIRModule -> Either (String, VerifyError) ()
verifyModule ph m = go m.fns
  where
    tenv : TypeEnv
    tenv = moduleTypeEnv m

    sigs : List FnSig
    sigs = moduleFnSigs m

    go : List FnGraph -> Either (String, VerifyError) ()
    go [] = Right ()
    go (fg :: rest) =
      case verifyFn ph tenv sigs fg of
        Left err => Left (fg.fnName, err)
        Right _  => go rest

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
  argTys      : List Ty
  capTys      : List Ty
  retTy       : Maybe Ty

public export
record ClosFamily where
  constructor MkClosFamily
  closId        : Nat
  sumId         : Nat
  dispatchFnIdx : Nat
  dispatchName  : String
  argTys        : Maybe (List Ty)
  retTy         : Maybe Ty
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

public export
defaultFamily : Nat -> ClosFamily
defaultFamily cid = MkClosFamily cid 0 0 ("__idris_apply_clos_" ++ show cid) Nothing Nothing []

public export
lookupFamily : Nat -> List ClosFamily -> Maybe ClosFamily
lookupFamily _ [] = Nothing
lookupFamily cid (f :: fs) = if f.closId == cid then Just f else lookupFamily cid fs

public export
upsertFamily : Nat -> (ClosFamily -> ClosFamily) -> List ClosFamily -> List ClosFamily
upsertFamily cid upd [] = [upd (defaultFamily cid)]
upsertFamily cid upd (f :: fs) =
  if f.closId == cid then upd f :: fs else f :: upsertFamily cid upd fs
