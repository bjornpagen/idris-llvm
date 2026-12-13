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

||| Decide whether a parameter domain is compile-time static (universe, interface
||| dictionary, tuple of interface dictionaries, or rank-2 function over them).
public export
isStaticDomain : ClosedTerm -> LowerM Bool
isStaticDomain rawDom = do
  dom <- normaliseHead rawDom
  case dom of
    TType _ _  => ok True
    Erased _ _ => ok True
    Bind _ _ (Pi _ rig _ d) cod => do
      -- An erased binder whose domain became `Erased` (placeholder) does not
      -- make a runtime function type into a static domain.
      dNorm <- normaliseHead d
      let erasedPh = isErased rig && (case dNorm of Erased _ _ => True; _ => False)
      if erasedPh
        then isStaticDomain (subst (Erased EmptyFC Placeholder) cod)
        else bindL (isStaticDomain dNorm) $ \sd =>
               if sd then ok True else isStaticDomain (subst (Erased EmptyFC Placeholder) cod)
    _ => case unwindApp dom of
      (Ref _ (TyCon _) tn, args) => do
        fullN <- toFullNames tn
        iface <- isInterfaceTyCon fullN
        if iface
          then ok True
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
             VRuntime _ _ _    => True
             VRefined _ _ _    => True
             VStaticCap _ caps => not (isNil caps)
             _                 => False
  hasRuntimeArg lenv (Bind _ _ (Lam {}) sc)           = hasRuntimeArg (LCons VErased lenv) sc
  hasRuntimeArg lenv (Bind _ _ (Let _ rig val _) sc)  = checkLet False lenv rig val sc
  hasRuntimeArg lenv (Bind _ _ (PLet _ rig val _) sc) = checkLet True lenv rig val sc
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
      _ => do
        hRt <- hasRuntimeArg lenv h
        if hRt then pure True else anyM (hasRuntimeArg lenv) args
    where
      anyM : (Term vars -> Core Bool) -> List (Term vars) -> Core Bool
      anyM _ []        = pure False
      anyM f (x :: xs) = do r <- f x; if r then pure True else anyM f xs

      walkPiArgs : ClosedTerm -> List (Term vars) -> Core Bool
      walkPiArgs _ [] = pure False
      walkPiArgs rawTy (a :: as) = do
        ty <- normaliseTypeTerm rawTy
        case ty of
          Bind _ _ (Pi _ rig _ _) cod =>
            if isErased rig
              then walkPiArgs (subst (substStaticEnv lenv a) cod) as
              else do r <- hasRuntimeArg lenv a
                      if r then pure True else walkPiArgs (subst (Erased EmptyFC Placeholder) cod) as
          _ => anyM (hasRuntimeArg lenv) (a :: as)

      checkCallArgs : Name -> List (Term vars) -> Core Bool
      checkCallArgs fn xs = do
        defs <- get Ctxt
        fullN <- toFullNames fn
        Just gdef <- lookupCtxtExact fullN defs.gamma | Nothing => anyM (hasRuntimeArg lenv) xs
        walkPiArgs gdef.type xs
  hasRuntimeArg _ _ = pure False

  checkLet : {auto c : Ref Ctxt Defs} -> Bool -> LocalEnv vars -> RigCount -> Term vars -> Term (x :: vars) -> Core Bool
  checkLet isPatternLet lenv rig val sc =
    if isErased rig || (isPatternLet && not (NatSet.elem 0 (liveFreeIndicesSet 0 sc)))
      then hasRuntimeArg (LCons VErased lenv) sc
      else do
        vRt <- hasRuntimeArg lenv val
        if vRt then pure True else hasRuntimeArg (LCons VErased lenv) sc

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
        if classifyDataCon dn == Just DCSnoc
          then App EmptyFC (App EmptyFC (App EmptyFC h tyA) (skel xs)) (Erased EmptyFC Placeholder)
          else t
      (h@(Ref _ (DataCon _ _) dn), [xs, _]) =>
        if classifyDataCon dn == Just DCSnoc
          then App EmptyFC (App EmptyFC h (skel xs)) (Erased EmptyFC Placeholder)
          else t
      _ => t

ctorErasedFlags : {auto c : Ref Ctxt Defs} -> Nat -> ClosedTerm -> Core (List Bool)
ctorErasedFlags Z _ = pure []
ctorErasedFlags (S k) (Bind _ _ (Pi _ rig _ _) sc) =
  (isErased rig ::) <$> ctorErasedFlags k (subst (Erased EmptyFC Placeholder) sc)
ctorErasedFlags (S k) rawTy = do
  ty <- normaliseTypeTerm rawTy
  case ty of
    Bind _ _ (Pi _ rig _ _) sc =>
      (isErased rig ::) <$> ctorErasedFlags k (subst (Erased EmptyFC Placeholder) sc)
    _ => pure (replicate (S k) False)

public export
returnsType : {auto c : Ref Ctxt Defs} -> ClosedTerm -> Core Bool
returnsType (TType _ _)                = pure True
returnsType (Bind _ _ (Pi {}) sc)      = returnsType (subst (Erased EmptyFC Placeholder) sc)
returnsType rawTm = case fst (unwindApp rawTm) of
  Ref _ Func _ => case !(normaliseTypeTerm rawTm) of
    TType _ _ => pure True; Bind _ _ (Pi {}) sc => returnsType (subst (Erased EmptyFC Placeholder) sc); _ => pure False
  _ => pure False

mkComposeLam : {0 vs : Scope} -> FC -> Term vs -> Term vs -> Term vs
mkComposeLam afc f g =
  Bind afc (MN (known Kx) 0) (Lam afc top Explicit (Erased EmptyFC Placeholder))
    (App afc (weaken f) (App afc (weaken g) (Local afc Nothing 0 First)))

isNonRecTypeAlias : {auto c : Ref Ctxt Defs} -> Name -> Core Bool
isNonRecTypeAlias fullN = do
  defs <- get Ctxt
  Just gdef <- lookupCtxtExact fullN defs.gamma | Nothing => pure False
  case gdef.definition of
    PMDef {} => do
      isTy <- returnsType gdef.type
      if not isTy then pure False
        else do
          refs <- traverse toFullNames (keys (refersTo gdef))
          pure (not (elem fullN refs))
    _ => pure False

||| Recursively replace representation-irrelevant TyCon indices/parameters anywhere
||| in a type term with `Placeholder` so equivalent types canonicalize to one `sumId`.
public export
maskIndicesDeep : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                  {vs : Scope} -> Env Term vs -> Term vs -> Core (Term vs)
maskIndicesDeep env tm@(App afc _ _) =
  let (h, args) = unwindApp tm in
  case h of
    Ref _ (TyCon _) tn => do
      fullN <- toFullNames tn
      relPos <- case classifyTyConName fullN of
                  Just stc => pure (specialTyConRelPos stc)
                  Nothing  => extractHoInst fullN [] args >>= relevantParamPos fullN
      args' <- maskArgList 0 relPos args
      pure (foldl (\acc, x => App afc acc x) h args')
    Bind _ _ (Lam {}) sc => case args of
      (a :: rest) => maskIndicesDeep env (foldl (\acc, x => App afc acc x) (subst a sc) rest)
      []          => pure tm
    Ref rfc Func fn => do
      fullN <- toFullNames fn
      case (isBasicsCompose fullN, args) of
        (True, [_, _, _, f, g]) => maskIndicesDeep env (mkComposeLam afc f g)
        _ => if !(isNonRecTypeAlias fullN)
               then do
                 defs <- get Ctxt; tmR <- toResolvedNames tm
                 tm' <- nfOpts withAll defs env tmR >>= quote (clearDefs defs) env >>= toFullNames
                 if case fst (unwindApp tm') of Ref _ Func fn' => fn' /= fullN; _ => True
                   then maskIndicesDeep env tm'
                   else foldl (\acc, x => App afc acc x) h <$> traverse (maskIndicesDeep env) args
               else foldl (\acc, x => App afc acc x) h <$> traverse (maskIndicesDeep env) args
    _ => do
      h' <- maskIndicesDeep env h
      foldl (\acc, x => App afc acc x) h' <$> traverse (maskIndicesDeep env) args
  where
    maskArgList : Nat -> NatSet -> List (Term vs) -> Core (List (Term vs))
    maskArgList _ _ [] = pure []
    maskArgList i ppos (x :: xs) = do
      x' <- if NatSet.elem i ppos then maskIndicesDeep env x else pure (Erased EmptyFC Placeholder)
      (x' ::) <$> maskArgList (S i) ppos xs
maskIndicesDeep env (Bind fc x b@(Pi bfc rig info dom) sc) = do
  dom' <- maskIndicesDeep env dom; sc' <- maskIndicesDeep (b :: env) sc
  pure (Bind fc x (Pi bfc rig info dom') sc')
maskIndicesDeep env (Bind fc x b@(Lam bfc rig info dom) sc) =
  case sc of
    App _ f (Local _ _ 0 _) =>
      if not (NatSet.elem 0 (freeIndicesSet 0 f))
        then maskIndicesDeep env (subst (Erased EmptyFC Placeholder) f)
        else do dom' <- maskIndicesDeep env dom; sc' <- maskIndicesDeep (b :: env) sc
                pure (Bind fc x (Lam bfc rig info dom') sc')
    _ => do
      dom' <- maskIndicesDeep env dom; sc' <- maskIndicesDeep (b :: env) sc
      pure (Bind fc x (Lam bfc rig info dom') sc')
maskIndicesDeep env (TDelayed fc r t)      = TDelayed fc r <$> maskIndicesDeep env t
maskIndicesDeep env (As fc u a p)          = As fc u a <$> maskIndicesDeep env p
maskIndicesDeep env (Erased fc (Dotted t)) = Erased fc . Dotted <$> maskIndicesDeep env t
maskIndicesDeep env (Ref rfc Func fn) = do
  fullN <- toFullNames fn
  t' <- normaliseFullTerm (Ref rfc Func fullN)
  let progressed = case fst (unwindApp t') of Ref _ Func fn' => fn' /= fullN; _ => True
  if progressed then maskIndicesDeep env (Core.Name.Scoped.embed t') else pure (Ref rfc Func fn)
maskIndicesDeep env tm@(Meta _ _ _ _) = do
  defs <- get Ctxt
  tmR <- toResolvedNames tm
  v <- nfOpts (evaluationOf OfNormaliseTypes) defs env tmR
  tm' <- quote (clearDefs defs) env v >>= toFullNames
  case tm' of
    Meta {} => pure tm'
    _       => maskIndicesDeep env tm'
maskIndicesDeep _ other = pure other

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
          Ref _ (TyCon _) tn => do
            fullN <- toFullNames tn
            relPos <- case classifyTyConName fullN of
                        Just stc => pure (specialTyConRelPos stc)
                        Nothing  => extractHoInstClosed fullN args >>= relevantParamPos fullN
            args' <- maskNonParams 0 relPos args
            pure (foldl (\acc, x => App afc acc x) h args')
          Ref _ (DataCon _ _) dn => do
            fullD <- toFullNames dn
            defs <- get Ctxt
            erFlags <- case !(lookupCtxtExact fullD defs.gamma) of
                         Just cdef => ctorErasedFlags (length args) cdef.type
                         Nothing   => pure (replicate (length args) False)
            args' <- traverse (\(isEr, x) => if isEr then pure (Erased EmptyFC Placeholder) else maskIndicesClosed unfoldPriv x)
                              (zip erFlags args)
            pure (foldl (\acc, x => App afc acc x) h args')
          Ref _ Func fn => do
            fullN <- toFullNames fn
            case args of
              [_, _, v] =>
                if isBasicsConst fullN
                  then (\v' => Bind afc (MN (known Kx) 0) (Lam afc top Explicit (Erased EmptyFC Placeholder)) (weaken v')) <$> maskIndicesClosed unfoldPriv v
                  else pure tm
              [_, _, _, f, g] => if isBasicsCompose fullN then maskIndicesClosed unfoldPriv (mkComposeLam afc f g) else pure tm
              _ => pure tm
          _ => pure tm
      Bind fc x b@(Pi bfc rig info dom) sc =>
        if isErased rig
          then if unfoldPriv
                 then maskIndicesClosed unfoldPriv (subst (Erased EmptyFC Placeholder) sc)
                 else do
                   dom' <- maskIndicesClosed unfoldPriv dom
                   Bind fc x (Pi bfc rig info dom') <$> maskIndicesDeep (b :: Env.empty) sc
          else do
            dom' <- maskIndicesClosed unfoldPriv dom
            sc'  <- if NatSet.elem 0 (freeIndicesSet 0 sc)
                      then maskIndicesDeep (b :: Env.empty) sc
                      else weaken <$> maskIndicesClosed unfoldPriv (subst (Erased EmptyFC Placeholder) sc)
            pure (Bind fc x (Pi bfc rig info dom') sc')
      Bind fc x b@(Lam bfc rig info _) sc =>
        let r' = if unfoldPriv then top else rig in
        case sc of
          App _ f (Local _ _ 0 _) =>
            if not (NatSet.elem 0 (freeIndicesSet 0 f))
              then maskIndicesClosed unfoldPriv (subst (Erased EmptyFC Placeholder) f)
              else Bind fc x (Lam bfc r' info (Erased EmptyFC Placeholder)) <$> maskIndicesDeep (b :: Env.empty) sc
          _ => do
            sc' <- if NatSet.elem 0 (freeIndicesSet 0 sc)
                     then maskIndicesDeep (b :: Env.empty) sc
                     else weaken <$> maskIndicesClosed unfoldPriv (subst (Erased EmptyFC Placeholder) sc)
            pure (Bind fc x (Lam bfc r' info (Erased EmptyFC Placeholder)) sc')
      TDelayed fc r t      => TDelayed fc r <$> maskIndicesClosed unfoldPriv t
      As fc u a p          => As fc u a <$> maskIndicesClosed unfoldPriv p
      Erased fc (Dotted t) => Erased fc . Dotted <$> maskIndicesClosed unfoldPriv t
      other                => pure other

  public export
  maskNonParams : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                  Nat -> NatSet -> List ClosedTerm -> Core (List ClosedTerm)
  maskNonParams _ _ [] = pure []
  maskNonParams idx ppos (a :: as) = do
    a' <- if NatSet.elem idx ppos then maskIndicesClosed True a else pure (Erased EmptyFC Placeholder)
    (a' ::) <$> maskNonParams (S idx) ppos as
