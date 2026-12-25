-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Static-domain checks, runtime-argument scanning, and index masking.
module Front.Lower.Types

import Algebra
import Core.Context
import Core.Core
import Core.Env
import Core.Evaluation
import Core.FC
import Core.Name
import Core.Name.Scoped
import Core.Normalise
import Core.Primitives.Names
import Core.TT
import Core.TT.Binder
import Core.TT.Term
import Core.TT.Term.Subst
import Core.Value
import Data.List
import Data.Maybe
import Data.String
import Front.Diag
import Front.Lower.Env
import Front.Lower.RelParam
import Front.Lower.State
import Front.Prims.Types
import Libraries.Data.NameMap
import Libraries.Data.NatSet
import UOp.Arena
import UOp.Types

%default covering

mutual
  ||| True for `Type`, type-level functions returning type data (e.g. `Knot -> List (List Type)`),
  ||| and polymorphic data containers whose every representation-relevant parameter is type data
  ||| (e.g. `List Type`, `List (List Type)`, `Vect n Type`, `(Type, Type)`).
  public export
  isTypeData : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
               {auto ls : Ref LSt LowerState} -> ClosedTerm -> Core Bool
  isTypeData rawTm = case !(normaliseHead rawTm) of
    TType _ _          => pure True
    Bind _ _ (Pi {}) s => isTypeData (subst (Erased EmptyFC Placeholder) s)
    tm => case unwindApp tm of
      (Ref _ (TyCon _) tn, args@(_ :: _)) => do
        fullN <- toFullNames tn
        fam <- family fullN
        if isJust fam.kind || !(isInterfaceTyCon fullN fam) then pure False else do
          relPos <- extractHoInstClosed fullN args >>= relevantParamPos fullN
          if NatSet.isEmpty relPos then pure False else allRelTypeData 0 relPos args
      _ => pure False

  allRelTypeData : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
                   {auto ls : Ref LSt LowerState} -> Nat -> NatSet -> List ClosedTerm -> Core Bool
  allRelTypeData _ _ [] = pure True
  allRelTypeData i relPos (a :: as) =
    if not (NatSet.elem i relPos) || !(isTypeData a) then allRelTypeData (S i) relPos as else pure False

||| Function-valued arguments are strict even when application specializes
||| a type parameter. Only a function returning a type stays static.
public export
isStaticDomain : ClosedTerm -> LowerM Bool
isStaticDomain rawDom = case !(normaliseHead rawDom) of
  TType _ _          => ok True
  Erased _ _         => ok True
  dom@(Bind _ _ (Pi {}) _) => ok !(isTypeData dom)
  dom => case unwindApp dom of
    (Ref _ (TyCon _) tn, args) => do
      fullN <- toFullNames tn
      existential <- if !(isInterfaceTyCon fullN !(family fullN)) || !(isTypeData dom) then pure (Just True) else hasExistentialField fullN args
      if existential == Just True then ok True
        else if isNothing existential then failE (refuse RefPolymorphism (getLoc dom) ("recursive type grows in " ++ show fullN)
                                                    "keep recursive data type parameters regular instead of growing them")
        else case (isBuiltinPair fullN, args) of
          (True, [a, b]) => bindL (isStaticDomain a) $ \sa => if sa then isStaticDomain b else ok False
          _              => ok False
    _ => ok False

mutual
  ||| True iff `tm` has a live runtime-relevant reference to any `VRuntime`/`VRefined`
  ||| binding in `lenv`, skipping erased (quantity-0) call arguments, types, and dead lets.
  public export
  hasRuntimeArg : {auto c : Ref Ctxt Defs} -> LocalEnv vars -> Term vars -> Core Bool
  hasRuntimeArg lenv (Local _ _ idx p) =
    pure $ case lookupLocal idx lenv p of
             VRuntime _ _    => True
             VRefined _ _ _    => True
             VStaticCap _ caps => not (isNil caps)
             _                 => False
  hasRuntimeArg lenv (Bind _ _ (Lam {}) sc)           = hasRuntimeArg (LCons VErased lenv) sc
  hasRuntimeArg lenv (Bind _ _ (Let _ rig val _) sc)  = checkLet lenv rig val sc
  hasRuntimeArg lenv (Bind _ _ (PLet _ rig val _) sc) = checkLet lenv rig val sc
  hasRuntimeArg lenv (As _ _ _ p)                     = hasRuntimeArg lenv p
  hasRuntimeArg lenv (TDelay _ _ _ a)                 = hasRuntimeArg lenv a
  hasRuntimeArg lenv (TForce _ _ t)                   = hasRuntimeArg lenv t
  -- `TDelayed` is a type former (`Lazy`/`Inf`), never a runtime value computation.
  hasRuntimeArg _    (TDelayed _ _ _)                 = pure False
  hasRuntimeArg lenv tm@(App {}) =
    let (h, args) = unwindApp tm in
    case h of
      Ref _ (TyCon _) _      => pure False
      Ref _ Func fn          => checkCallArgs fn args
      Ref _ (DataCon _ _) fn => checkCallArgs fn args
      _ => if !(hasRuntimeArg lenv h) then pure True else anyM (hasRuntimeArg lenv) args
    where
      walkPiArgs : ClosedTerm -> List (Term vars) -> Core Bool
      walkPiArgs _ [] = pure False
      walkPiArgs rawTy (a :: as) = case !(normaliseTypeTerm rawTy) of
        Bind _ _ (Pi _ rig _ _) cod =>
          if isErased rig then walkPiArgs (subst (substStaticEnv lenv a) cod) as
          else if !(hasRuntimeArg lenv a) then pure True else walkPiArgs (subst (Erased EmptyFC Placeholder) cod) as
        _ => anyM (hasRuntimeArg lenv) (a :: as)

      checkCallArgs : Name -> List (Term vars) -> Core Bool
      checkCallArgs fn xs = do
        defs <- get Ctxt
        Just gdef <- lookupCtxtExact !(toFullNames fn) defs.gamma | Nothing => anyM (hasRuntimeArg lenv) xs
        walkPiArgs gdef.type xs
  hasRuntimeArg _ _ = pure False

  checkLet : {auto c : Ref Ctxt Defs} -> LocalEnv vars -> RigCount -> Term vars -> Term (x :: vars) -> Core Bool
  checkLet lenv rig val sc =
    if not (isErased rig) && !(hasRuntimeArg lenv val) then pure True else hasRuntimeArg (LCons VErased lenv) sc

export
shapeRank : Term vs -> Maybe Nat
shapeRank = go 0
  where
    go : Nat -> Term vs -> Maybe Nat
    go acc tm = case unwindApp tm of
      (Ref _ (DataCon _ _) dn, [_, xs, _]) => if classifyDataCon dn == Just DCSnoc then go (S acc) xs else Nothing
      (Ref _ (DataCon _ _) dn, [xs, _])    => if classifyDataCon dn == Just DCSnoc then go (S acc) xs else Nothing
      (Ref _ (DataCon _ _) dn, _)          => if classifyDataCon dn == Just DCLin then Just acc else Nothing
      _                                    => Nothing

||| Replace each axis extent of a snoc-list array shape with a placeholder so
||| monomorphization depends on rank alone, not element extents.
public export
shapeSkeleton : {0 vs : Scope} -> Term vs -> Term vs
shapeSkeleton tm =
  case shapeRank tm of
    Just r => if r > 8 then PrimVal EmptyFC (BI (cast r)) else skel tm
    Nothing => skel tm
  where
    skel : {0 ws : Scope} -> Term ws -> Term ws
    skel t = case unwindApp t of
      (h@(Ref _ (DataCon _ _) dn), [tyA, xs, _]) =>
        if classifyDataCon dn == Just DCSnoc then App EmptyFC (App EmptyFC (App EmptyFC h tyA) (skel xs)) (Erased EmptyFC Placeholder) else t
      (h@(Ref _ (DataCon _ _) dn), [xs, _]) =>
        if classifyDataCon dn == Just DCSnoc then App EmptyFC (App EmptyFC h (skel xs)) (Erased EmptyFC Placeholder) else t
      _ => t

ctorErasedFlags : {auto c : Ref Ctxt Defs} -> Nat -> ClosedTerm -> Core (List Bool)
ctorErasedFlags Z _ = pure []
ctorErasedFlags (S k) rawTy = case !(normaliseTypeTerm rawTy) of
  Bind _ _ (Pi _ rig _ _) sc => (isErased rig ::) <$> ctorErasedFlags k (subst (Erased EmptyFC Placeholder) sc)
  _ => pure (replicate (S k) False)

mkComposeLam : {0 vs : Scope} -> FC -> Term vs -> Term vs -> Term vs
mkComposeLam afc f g =
  Bind afc (MN (known Kx) 0) (Lam afc top Explicit (Erased EmptyFC Placeholder))
    (App afc (weaken f) (App afc (weaken g) (Local afc Nothing 0 First)))

isNonRecTypeAlias : {auto c : Ref Ctxt Defs} -> Name -> Core Bool
isNonRecTypeAlias fullN = do
  defs <- get Ctxt
  Just gdef <- lookupCtxtExact fullN defs.gamma | Nothing => pure False
  PMDef {} <- pure gdef.definition | _ => pure False
  True <- returnsType gdef.type | False => pure False
  not . elem fullN <$> traverse toFullNames (keys (refersTo gdef))

containsErased : Term vs -> Bool
containsErased (Erased _ Placeholder) = True
containsErased (Erased _ (Dotted t))  = containsErased t
containsErased (App _ f a)            = containsErased f || containsErased a
containsErased (TDelayed _ _ t)       = containsErased t
containsErased (TDelay _ _ ty a)      = containsErased ty || containsErased a
containsErased (TForce _ _ t)         = containsErased t
containsErased (As _ _ _ p)           = containsErased p
containsErased _                      = False

||| Whether a closed type holds a part a run does not know, a function type's
||| parts among it. One that holds none and does not compute is undefined, or
||| waits on a match its patterns do not decide.
export
holdsUnknown : Term vs -> Bool
holdsUnknown (Bind _ _ (Pi _ _ _ d) s) = holdsUnknown d || holdsUnknown s
holdsUnknown (App _ f a) = holdsUnknown f || holdsUnknown a
holdsUnknown t = containsErased t

mentionsTType : Term vs -> Bool
mentionsTType (TType _ _)            = True
mentionsTType (App _ f a)            = mentionsTType f || mentionsTType a
mentionsTType (Bind _ _ (Pi _ _ _ d) s) = mentionsTType d || mentionsTType s
mentionsTType (TDelayed _ _ t)       = mentionsTType t
mentionsTType _                      = False

returnsConcreteData : {auto c : Ref Ctxt Defs} -> ClosedTerm -> Core Bool
returnsConcreteData rawTy = case !(normaliseHead rawTy) of
  Bind _ _ (Pi {}) sc => returnsConcreteData (subst (Erased EmptyFC Placeholder) sc)
  PrimVal _ _         => pure True
  ty                  => pure (case fst (unwindApp ty) of Ref _ (TyCon _) _ => not (mentionsTType ty); _ => False)

isStuckDataCall : {auto c : Ref Ctxt Defs} -> Name -> Term vs -> Core Bool
isStuckDataCall fullN tm = do
  True <- pure (containsErased tm) | False => pure False
  defs <- get Ctxt
  Just gd <- lookupCtxtExact fullN defs.gamma | Nothing => pure False
  returnsConcreteData gd.type

-- Only inhabited finite bounds can specialize stored elements. An empty
-- container at bound zero must also fit the open layout of a growing family.
finLayoutIndex : Maybe Integer -> Term vs
finLayoutIndex (Just n) = if n > 0 && n <= 18446744073709551616 then PrimVal EmptyFC (BI n) else Erased EmptyFC Placeholder
finLayoutIndex Nothing = Erased EmptyFC Placeholder

maskPosList : (Nat -> Bool) -> (Term vs -> Core (Term vs)) -> Nat -> List (Term vs) -> Core (List (Term vs))
maskPosList _ _ _ [] = pure []
maskPosList keep f i (x :: xs) = do
  x' <- if keep i then f x else pure (Erased EmptyFC Placeholder)
  (x' ::) <$> maskPosList keep f (S i) xs

etaDrop : {0 x : Name} -> {0 vs : Scope} -> Term (x :: vs) -> Maybe (Term vs)
etaDrop (App _ f (Local _ _ 0 _)) =
  if not (NatSet.elem 0 (freeIndicesSet 0 f)) then Just (subst (Erased EmptyFC Placeholder) f) else Nothing
etaDrop _ = Nothing

etaWrapLam : {0 vs : Scope} -> FC -> (x : Name) -> FC -> RigCount -> PiInfo (Term vs) ->
             Term (x :: vs) -> Term vs
etaWrapLam fc x bfc r info sc = fromMaybe (Bind fc x (Lam bfc r info (Erased EmptyFC Placeholder)) sc) (etaDrop sc)

maskTyConApp : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
               FC -> Term vs -> Name -> List (Term vs) ->
               (Term vs -> Core (Maybe Integer)) ->
               (Name -> List (Term vs) -> Core (List (Nat, ClosedTerm))) ->
               (Term vs -> Core (Term vs)) -> Core (Term vs)
maskTyConApp afc h tn args getFinB getHo maskElem = do
  fullN <- toFullNames tn
  case ((!(family fullN)).kind, args) of
    (Just STFin, [nTm]) => App afc h . finLayoutIndex <$> getFinB nTm
    (Just stc, _) => foldl (App afc) h <$> maskPosList (\i => NatSet.elem i (specialTyConRelPos stc)) maskElem 0 args
    (Nothing, _) => do
      relPos <- getHo fullN args >>= relevantParamPos fullN
      foldl (App afc) h <$> maskPosList (\i => NatSet.elem i relPos) maskElem 0 args

maskFnApp : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
            Bool -> FC -> Term vs -> Name -> List (Term vs) -> Term vs ->
            (Term vs -> Core (Term vs)) -> (Term vs -> Core (Term vs)) -> Core (Term vs)
maskFnApp unfoldPriv afc h fullN args tm maskElem onUnknown = do
  Just (pmLen, relPos) <- fnRelevantParamPos fullN
    | Nothing => if unfoldPriv && !(isStuckDataCall fullN tm) then pure (Erased EmptyFC Placeholder) else onUnknown tm
  foldl (App afc) h <$> maskPosList (\i => i >= pmLen || NatSet.elem i relPos) maskElem 0 args

||| Recursively replace representation-irrelevant TyCon indices/parameters anywhere
||| in a type term with `Placeholder` so equivalent types canonicalize to one `sumId`.
public export
maskIndicesDeep : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                  {vs : Scope} -> Bool -> Env Term vs -> Term vs -> Core (Term vs)
maskIndicesDeep unfoldPriv env tm@(App afc _ _) =
  let (h, args) = unwindApp tm in
  case h of
    Ref _ (TyCon _) tn =>
      let finB = \nTm => if isNil (freeIndicesTerm 0 nTm)
                           then maybe (evalClosedNat <$> normaliseIn env nTm) (pure . Just) (evalClosedNat nTm)
                           else pure Nothing
      in maskTyConApp afc h tn args finB (\n, as => extractHoInst n [] as) (maskIndicesDeep unfoldPriv env)
    Bind _ _ (Lam {}) sc => case args of
      (a :: rest) => maskIndicesDeep unfoldPriv env (foldl (App afc) (subst a sc) rest)
      []          => pure tm
    Ref rfc Func fn => do
      fullN <- toFullNames fn
      let maskFn = maskFnApp unfoldPriv afc h fullN args tm (maskIndicesDeep unfoldPriv env)
                     (\_ => foldl (App afc) h <$> traverse (maskIndicesDeep unfoldPriv env) args)
      case (isBasicsCompose fullN, args) of
        (True, [_, _, _, f, g]) => maskIndicesDeep unfoldPriv env (mkComposeLam afc f g)
        _ => if not !(isNonRecTypeAlias fullN) then maskFn else do
               tm' <- normaliseIn env tm
               if case fst (unwindApp tm') of Ref _ Func fn' => fn' /= fullN; _ => True
                 then maskIndicesDeep unfoldPriv env tm' else maskFn
    _ => foldl (App afc) !(maskIndicesDeep unfoldPriv env h) <$> traverse (maskIndicesDeep unfoldPriv env) args
maskIndicesDeep unfoldPriv env (Bind fc x b@(Pi bfc rig info dom) sc) =
  Bind fc x (Pi bfc rig info !(maskIndicesDeep unfoldPriv env dom)) <$> maskIndicesDeep unfoldPriv (b :: env) sc
maskIndicesDeep unfoldPriv env (Bind fc x b@(Lam bfc rig info _) sc) =
  let r' = if unfoldPriv then top else rig in
  maybe (etaWrapLam fc x bfc r' info <$> maskIndicesDeep unfoldPriv (b :: env) sc) (maskIndicesDeep unfoldPriv env) (etaDrop sc)
maskIndicesDeep unfoldPriv env (TDelayed fc r t)      = TDelayed fc r <$> maskIndicesDeep unfoldPriv env t
maskIndicesDeep unfoldPriv env (As fc u a p)          = As fc u a <$> maskIndicesDeep unfoldPriv env p
maskIndicesDeep unfoldPriv env (Ref rfc Func fn) = do
  fullN <- toFullNames fn
  t' <- normaliseFullTerm (Ref rfc Func fullN)
  if case fst (unwindApp t') of Ref _ Func fn' => fn' /= fullN; _ => True
    then maskIndicesDeep unfoldPriv env (Core.Name.Scoped.embed t') else pure (Ref rfc Func fn)
maskIndicesDeep unfoldPriv env tm@(Meta _ _ _ _) = do
  tm' <- readBy (evaluationOf OfNormaliseTypes) id env tm
  case tm' of Meta {} => pure tm'; _ => maskIndicesDeep unfoldPriv env tm'
maskIndicesDeep _ _ other = pure other

mutual
  ||| WHNF-reduce a closed type term and recursively mask representation-irrelevant
  ||| TyCon indices/parameters to `Placeholder` without normalizing masked arguments.
  public export
  maskIndicesClosed : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                      Bool -> ClosedTerm -> Core ClosedTerm
  maskIndicesClosed _ tm@(Erased _ _)  = pure tm
  maskIndicesClosed _ tm@(PrimVal _ _) = pure tm
  maskIndicesClosed _ tm@(TType _ _)   = pure tm
  maskIndicesClosed unfoldPriv rawTm = do
    tm <- if unfoldPriv then normaliseHead rawTm else normaliseTypeTerm rawTm
    case tm of
      App afc _ _ =>
        let (h, args) = unwindApp tm in
        case h of
          Ref _ (TyCon _) tn => maskTyConApp afc h tn args closedNatBound extractHoInstClosed (maskIndicesClosed True)
          Ref _ (DataCon _ _) dn => do
            fullD <- toFullNames dn; defs <- get Ctxt
            erFlags <- maybe (pure (replicate (length args) False)) (\d => ctorErasedFlags (length args) d.type) !(lookupCtxtExact fullD defs.gamma)
            foldl (App afc) h <$> traverse (\(isEr, x) => if isEr then pure (Erased EmptyFC Placeholder) else maskIndicesClosed unfoldPriv x) (zip erFlags args)
          Ref _ Func fn => do
            fullN <- toFullNames fn
            let maskFn = maskFnApp unfoldPriv afc h fullN args tm (maskIndicesClosed unfoldPriv) pure
            case args of
              [_, _, v] => if isBasicsConst fullN
                then (\v' => Bind afc (MN (known Kx) 0) (Lam afc top Explicit (Erased EmptyFC Placeholder)) (weaken v')) <$> maskIndicesClosed unfoldPriv v
                else maskFn
              [_, _, _, f, g] => if isBasicsCompose fullN then maskIndicesClosed unfoldPriv (mkComposeLam afc f g) else maskFn
              _ => maskFn
          _ => pure tm
      Bind fc x b@(Pi bfc rig info dom) sc =>
        Bind fc x (Pi bfc rig info !(maskIndicesClosed unfoldPriv dom)) <$> maskScoped unfoldPriv b sc
      Bind fc x b@(Lam bfc rig info _) sc =>
        let r' = if unfoldPriv then top else rig in
        maybe (etaWrapLam fc x bfc r' info <$> maskScoped unfoldPriv b sc) (maskIndicesClosed unfoldPriv) (etaDrop sc)
      TDelayed fc r t      => TDelayed fc r <$> maskIndicesClosed unfoldPriv t
      As fc u a p          => As fc u a <$> maskIndicesClosed unfoldPriv p
      other                => pure other
    where
      maskScoped : {x : Name} -> Bool -> Binder ClosedTerm -> Term [x] -> Core (Term [x])
      maskScoped up b sc =
        if NatSet.elem 0 (freeIndicesSet 0 sc) then maskIndicesDeep up (b :: Env.empty) sc
        else weaken <$> maskIndicesClosed up (subst (Erased EmptyFC Placeholder) sc)

  public export
  maskNonParams : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                  Nat -> NatSet -> List ClosedTerm -> Core (List ClosedTerm)
  maskNonParams idx ppos = maskPosList (\i => NatSet.elem i ppos) (maskIndicesClosed True) idx
