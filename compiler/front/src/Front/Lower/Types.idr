-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Static-domain checks, runtime-argument scanning, and index masking.
module Front.Lower.Types

import Algebra
import Core.Context
import Core.Core
import Core.FC
import Core.Name
import Core.Name.Scoped
import Core.Primitives.Names
import Core.TT
import Core.TT.Binder
import Core.TT.Term
import Core.TT.Term.Subst
import Data.List
import Data.Maybe
import Front.Diag
import Front.Lower.Env
import Front.Lower.RelParam
import Front.Lower.State
import Front.Prims.Types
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
    Bind _ _ (Pi _ _ _ d) cod =>
      bindL (isStaticDomain d) $ \sd =>
        if sd then ok True else isStaticDomain (subst (Erased EmptyFC Placeholder) cod)
    _ => case unwindApp dom of
      (Ref _ (TyCon _) tn, args) => do
        fullN <- toFullNames tn
        iface <- isInterfaceTyCon fullN
        if iface
          then ok True
          else case (show fullN, args) of
          ("Builtin.Pair", [a, b]) => bindL (isStaticDomain a) $ \sa => if sa then isStaticDomain b else ok False
          _                        => ok False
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
  hasRuntimeArg lenv (Bind _ _ (Let _ rig val _) sc)  = checkLet lenv rig val sc
  hasRuntimeArg lenv (Bind _ _ (PLet _ rig val _) sc) = checkLet lenv rig val sc
  hasRuntimeArg lenv (As _ _ _ p)                     = hasRuntimeArg lenv p
  hasRuntimeArg lenv (TDelay _ _ _ a)                 = hasRuntimeArg lenv a
  hasRuntimeArg lenv (TForce _ _ t)                   = hasRuntimeArg lenv t
  hasRuntimeArg lenv (TDelayed _ _ t)                 = hasRuntimeArg lenv t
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

  checkLet : {auto c : Ref Ctxt Defs} -> LocalEnv vars -> RigCount -> Term vars -> Term (x :: vars) -> Core Bool
  checkLet lenv rig val sc =
    if not (elem 0 (liveFreeIndices 0 sc)) || isErased rig
      then hasRuntimeArg (LCons VErased lenv) sc
      else do
        vRt <- hasRuntimeArg lenv val
        if vRt then pure True else hasRuntimeArg (LCons VErased lenv) sc

||| Recursively replace representation-irrelevant TyCon indices/parameters anywhere
||| in a type term with `Placeholder` so equivalent types canonicalize to one `sumId`.
public export
maskIndicesDeep : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                  {0 vs : Scope} -> Term vs -> Core (Term vs)
maskIndicesDeep tm@(App afc _ _) =
  let (h, args) = unwindApp tm in
  case h of
    Ref _ (TyCon _) tn => do
      fullN <- toFullNames tn
      relPos <- case classifyTyConName fullN of
                  Just stc => pure (specialTyConRelPos stc)
                  Nothing  => extractHoInst fullN [] args >>= relevantParamPos fullN
      args' <- maskArgList 0 relPos args
      pure (foldl (\acc, x => App afc acc x) h args')
    Ref rfc Func fn => do
      fullN <- toFullNames fn
      h' <- normaliseFullTerm (Ref rfc Func fullN)
      let progressed = case fst (unwindApp h') of Ref _ Func fn' => fn' /= fullN; _ => True
      if progressed
        then maskIndicesDeep (foldl (\acc, x => App afc acc x) (Core.Name.Scoped.embed h') args)
        else foldl (\acc, x => App afc acc x) h <$> traverse maskIndicesDeep args
    _ => do
      h' <- maskIndicesDeep h
      foldl (\acc, x => App afc acc x) h' <$> traverse maskIndicesDeep args
  where
    maskArgList : Nat -> NatSet -> List (Term vs) -> Core (List (Term vs))
    maskArgList _ _ [] = pure []
    maskArgList i ppos (x :: xs) = do
      x' <- if NatSet.elem i ppos then maskIndicesDeep x else pure (Erased EmptyFC Placeholder)
      (x' ::) <$> maskArgList (S i) ppos xs
maskIndicesDeep (Bind fc x (Pi bfc rig info dom) sc) = do
  dom' <- maskIndicesDeep dom; sc' <- maskIndicesDeep sc
  pure (Bind fc x (Pi bfc rig info dom') sc')
maskIndicesDeep (Bind fc x (Lam bfc rig info dom) sc) = do
  dom' <- maskIndicesDeep dom; sc' <- maskIndicesDeep sc
  pure (Bind fc x (Lam bfc rig info dom') sc')
maskIndicesDeep (TDelayed fc r t)      = TDelayed fc r <$> maskIndicesDeep t
maskIndicesDeep (As fc u a p)          = As fc u a <$> maskIndicesDeep p
maskIndicesDeep (Erased fc (Dotted t)) = Erased fc . Dotted <$> maskIndicesDeep t
maskIndicesDeep (Ref rfc Func fn) = do
  fullN <- toFullNames fn
  t' <- normaliseFullTerm (Ref rfc Func fullN)
  let progressed = case fst (unwindApp t') of Ref _ Func fn' => fn' /= fullN; _ => True
  if progressed then maskIndicesDeep (Core.Name.Scoped.embed t') else pure (Ref rfc Func fn)
maskIndicesDeep other = pure other

mutual
  ||| WHNF-reduce a closed type term and recursively mask representation-irrelevant
  ||| TyCon indices/parameters to `Placeholder` without normalizing masked arguments.
  public export
  maskIndicesClosed : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                      Bool -> ClosedTerm -> Core ClosedTerm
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
          Ref _ (DataCon _ _) _ =>
            foldl (\acc, x => App afc acc x) h <$> traverse (maskIndicesClosed True) args
          Ref _ Func fn => do
            fullN <- toFullNames fn
            case (show fullN, args) of
              ("Prelude.Basics.const", [_, _, v]) => do
                v' <- maskIndicesClosed unfoldPriv v
                pure (Bind afc (MN (known Kx) 0) (Lam afc top Explicit (Erased EmptyFC Placeholder)) (weaken v'))
              _ => pure tm
          _ => pure tm
      Bind fc x (Pi bfc rig info dom) sc =>
        if isErased rig
          then if unfoldPriv
                 then maskIndicesClosed unfoldPriv (subst (Erased EmptyFC Placeholder) sc)
                 else Bind fc x (Pi bfc rig info (Erased EmptyFC Placeholder)) <$> maskIndicesDeep sc
          else do
            dom' <- maskIndicesClosed unfoldPriv dom
            sc'  <- if elem 0 (freeIndicesTerm 0 sc)
                      then maskIndicesDeep sc
                      else weaken <$> maskIndicesClosed unfoldPriv (subst (Erased EmptyFC Placeholder) sc)
            pure (Bind fc x (Pi bfc rig info dom') sc')
      Bind fc x (Lam bfc _ info _) sc =>
        case sc of
          App _ f (Local _ _ 0 _) =>
            if not (elem 0 (freeIndicesTerm 0 f))
              then maskIndicesClosed unfoldPriv (subst (Erased EmptyFC Placeholder) f)
              else Bind fc x (Lam bfc top info (Erased EmptyFC Placeholder)) <$> maskIndicesDeep sc
          _ => do
            sc' <- if elem 0 (freeIndicesTerm 0 sc)
                     then maskIndicesDeep sc
                     else weaken <$> maskIndicesClosed unfoldPriv (subst (Erased EmptyFC Placeholder) sc)
            pure (Bind fc x (Lam bfc top info (Erased EmptyFC Placeholder)) sc')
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
