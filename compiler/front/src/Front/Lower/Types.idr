-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Static-domain checks, runtime-argument scanning, and index masking.
module Front.Lower.Types

import Algebra
import Core.Context
import Core.Core
import Core.Env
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
import Libraries.Data.NatSet
import UOp.Arena
import UOp.Types

%default covering

||| True for `Type`, type-level functions returning type data (e.g. `Knot -> List (List Type)`),
||| and polymorphic data containers whose every representation-relevant parameter is type data
||| (e.g. `List Type`, `List (List Type)`, `Vect n Type`, `(Type, Type)`).
||| The type comes with its head open, as `normaliseHead` leaves it.
public export
isTypeData : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
             {auto ls : Ref LSt (LowerState world)} -> ClosedTerm -> Core Bool
isTypeData (TType _ _)          = pure True
isTypeData fn@(Bind _ _ (Pi {}) _) = resultOf fn >>= isTypeData
isTypeData tm = case unwindApp tm of
  (Ref _ (TyCon _) tn, args@(_ :: _)) => do
    fullN <- toFullNames tn
    fam <- family fullN
    if isJust fam.kind || !(isInterfaceTyCon fullN fam) then pure False else do
      relPos <- extractHoInstClosed fullN args >>= relevantParamPos fullN
      if NatSet.isEmpty relPos then pure False else
        allM (\(i, a) => if NatSet.elem i relPos then normaliseHead a >>= isTypeData else pure True) (zip [0 .. length args] args)
  _ => pure False

mutual
  ||| What specialization takes from a domain that comes with its head open.
  ||| Function-valued arguments are strict even when application specializes
  ||| a type parameter. Only a function returning a type stays static.
  export
  domainKind : ClosedTerm -> LowerM (Maybe TemplateKind)
  domainKind (TType _ _)  = ok (Just TypeOnly)
  domainKind (Erased _ _) = ok (Just TypeOnly)
  domainKind dom = case unwindApp dom of
    (Ref _ (TyCon _) tn, args) => do
      fullN <- toFullNames tn
      False <- isInterfaceTyCon fullN !(family fullN) | True => ok (Just StrictData)
      False <- isTypeData dom | True => ok (Just TypeOnly)
      Just existential <- hasExistentialField fullN args
        | Nothing => failE (refuse RefPolymorphism (getLoc dom) ("recursive type grows in " ++ show fullN)
                              "keep recursive data type parameters regular instead of growing them")
      case (existential, isBuiltinPair fullN, args) of
        (False, True, [a, b]) => bindL (isStaticDomain a) $ \sa => if sa then map (map (\sb => toMaybe sb StrictData)) (isStaticDomain b) else ok Nothing
        _ => ok (toMaybe existential StrictData)
    _ => ok (toMaybe !(isTypeData dom) TypeOnly)

  export
  isStaticDomain : ClosedTerm -> LowerM Bool
  isStaticDomain dom = map (map isJust) (domainKind !(normaliseHead dom))

mutual
  ||| True iff `tm` has a live runtime-relevant reference to any `VRuntime`/`VRefined`
  ||| binding in `lenv`, skipping erased (quantity-0) call arguments, types, and dead lets.
  public export
  hasRuntimeArg : {auto c : Ref Ctxt Defs} -> LocalEnv vars -> Term vars -> Core Bool
  hasRuntimeArg lenv (Local fc _ ix) = case lookupLocal ix lenv of
    Just (VRuntime _ _)      => pure True
    Just (VRefined _ _ _)    => pure True
    Just (VStaticCap _ caps) => pure (not (isNil caps))
    Just _                   => pure False
    Nothing                  => throw (InternalError ("variable " ++ show ix ++ " at " ++ show fc ++ " has no slot"))
  hasRuntimeArg lenv (Bind _ _ (Lam {}) sc) = hasRuntimeArg (LCons VErased lenv) sc
  hasRuntimeArg lenv (Bind _ _ b sc) = case letBinder b of
    Just (_, rig, val, _) => do
      False <- (if isErased rig then pure False else hasRuntimeArg lenv val) | True => pure True
      hasRuntimeArg (LCons VErased lenv) sc
    Nothing => pure False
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
      walkPiArgs : List (Term vars) -> Past -> Core Bool
      walkPiArgs [] _ = pure False
      walkPiArgs xs@(a :: as) past = do
        Just (_ ** (rig, _, _, pass)) <- openPi past | _ => anyM (hasRuntimeArg lenv) xs
        if isErased rig then pass (substStaticEnv lenv a) >>= walkPiArgs as
          else if !(hasRuntimeArg lenv a) then pure True else pass (Erased EmptyFC Placeholder) >>= walkPiArgs as

      checkCallArgs : Name -> List (Term vars) -> Core Bool
      -- A type that writes out every binder needs no argument put into it.
      checkCallArgs fn xs = lookupCtxtExact fn (!(get Ctxt)).gamma >>= \case
        Nothing => anyM (hasRuntimeArg lenv) xs
        Just def => maybe (walkPiArgs xs (begin def.type))
                          (\erased => anyM (\(e, a) => if e then pure False else hasRuntimeArg lenv a) (zip erased xs))
                          (binderMask (length xs) def.type)
  hasRuntimeArg _ _ = pure False

export
shapeRank : Term vs -> Maybe Nat
shapeRank = go 0
  where
    go : Nat -> Term vs -> Maybe Nat
    go acc tm = case snocTail tm of
      Just xs => go (S acc) xs
      Nothing => case unwindApp tm of
        (Ref _ (DataCon _ _) dn, _) => toMaybe (classifyDataCon dn == Just DCLin) acc
        _                           => Nothing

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

isNonRecTypeAlias : {auto c : Ref Ctxt Defs} -> Name -> Core Bool
isNonRecTypeAlias fullN = do
  defs <- get Ctxt
  Just gdef <- lookupCtxtExact fullN defs.gamma | Nothing => pure False
  PMDef {} <- pure gdef.definition | _ => pure False
  True <- pure (isTrustedTotal gdef) | False => pure False
  True <- returnsType gdef.type | False => pure False
  not . elem fullN <$> traverse toFullNames (map fst (refersTo gdef))

hasErased : Bool -> Term vs -> Bool
hasErased _    (Erased _ Placeholder)      = True
hasErased inPi (Erased _ (Dotted t))       = hasErased inPi t
hasErased inPi (App _ f a)                 = hasErased inPi f || hasErased inPi a
hasErased inPi (TDelayed _ _ t)            = hasErased inPi t
hasErased inPi (TDelay _ _ ty a)           = hasErased inPi ty || hasErased inPi a
hasErased inPi (TForce _ _ t)              = hasErased inPi t
hasErased inPi (As _ _ _ p)                = hasErased inPi p
hasErased True (Bind _ _ (Pi _ _ _ d) s)   = hasErased True d || hasErased True s
hasErased _    _                           = False

||| Whether a closed type holds a part a run does not know, a function type's
||| parts among it. One that holds none and does not compute is undefined, or
||| waits on a match its patterns do not decide.
export
holdsUnknown : Term vs -> Bool
holdsUnknown = hasErased True

mentionsTType : Term vs -> Bool
mentionsTType (TType _ _)            = True
mentionsTType (App _ f a)            = mentionsTType f || mentionsTType a
mentionsTType (Bind _ _ (Pi _ _ _ d) s) = mentionsTType d || mentionsTType s
mentionsTType (TDelayed _ _ t)       = mentionsTType t
mentionsTType _                      = False

returnsConcreteData : {auto c : Ref Ctxt Defs} -> ClosedTerm -> Core Bool
returnsConcreteData rawTy = resultOf rawTy >>= \case
  PrimVal _ _ => pure True
  ty          => pure (case fst (unwindApp ty) of Ref _ (TyCon _) _ => not (mentionsTType ty); _ => False)

isStuckDataCall : {auto c : Ref Ctxt Defs} -> Name -> Term vs -> Core Bool
isStuckDataCall fullN tm = do
  True <- pure (hasErased False tm) | False => pure False
  defs <- get Ctxt
  Just gd <- lookupCtxtExact fullN defs.gamma | Nothing => pure False
  returnsConcreteData gd.type

-- Distinguish inhabited finite bounds and empty Fin 0 (distinct from Erased).
finLayoutIndex : Maybe Integer -> Term vs
finLayoutIndex (Just 0) = PrimVal EmptyFC (BI 0)
finLayoutIndex (Just n) = if n > 0 && n <= 18446744073709551616 then PrimVal EmptyFC (BI n) else Erased EmptyFC Placeholder
finLayoutIndex Nothing = Erased EmptyFC Placeholder

export
maskPosList : (Nat -> Bool) -> (Term vs -> Core (Term vs)) -> Nat -> List (Term vs) -> Core (List (Term vs))
maskPosList _ _ _ [] = pure []
maskPosList keep f i (x :: xs) = do
  x' <- if keep i then f x else pure (Erased EmptyFC Placeholder)
  (x' ::) <$> maskPosList keep f (S i) xs

etaWrapLam : {0 vs : Scope} -> FC -> (x : Name) -> FC -> RigCount -> PiInfo (Term vs) ->
             Term (x :: vs) -> Term vs
etaWrapLam fc x bfc r info sc = fromMaybe (Bind fc x (Lam bfc r info (Erased EmptyFC Placeholder)) sc) (etaDrop sc)

-- Only a closed spine can supply closed higher-order arguments. Under
-- a binder the same layout walk keeps its neutrals in their own scope.
instancesAt : Lowers (Env Term vs -> Name -> List (Term vs) -> Core (List (Nat, ClosedTerm)))
instancesAt [] n = extractHoInstClosed n
instancesAt _ n = extractHoInst n []

indexHead : {auto c : Ref Ctxt Defs} -> {vs : Scope} -> Env Term vs -> Term vs -> Core (Term vs)
indexHead [] t = normaliseHead t
indexHead env t@(Meta {}) = normaliseIn env t
indexHead env t@(Ref _ Func _) = normaliseIn env t
indexHead env t@(App {}) = case getFn t of
  Ref _ Func fn => if !(isNonRecTypeAlias !(toFullNames fn)) then normaliseIn env t else pure t
  _ => pure t
indexHead _ t = pure t

||| Mask only layout-irrelevant arguments. Every closed subterm enters
||| through the same head reader, even when found under a binder.
public export
maskIndicesClosed : Lowers (Bool -> ClosedTerm -> Core ClosedTerm)
maskIndicesClosed expand = mask expand Env.empty
  where
    mask : {vs : Scope} -> Bool -> Env Term vs -> Term vs -> Core (Term vs)
    mask _ _ t@(Erased {}) = pure t
    mask _ _ t@(PrimVal {}) = pure t
    mask _ _ t@(TType {}) = pure t
    mask up env raw = do
      tm <- indexHead env raw
      let walk = mask up env
          closed = case env of [] => True; _ => False
      case tm of
        Bind fc x b@(Pi loc r info dom) sc => case closedUses env tm of
          Just (fn, uses) => arrows [] uses fn
          Nothing => Bind fc x (Pi loc r info !(walk dom)) <$> under env x b sc
        Bind fc x b@(Lam loc r info _) sc =>
          maybe (etaWrapLam fc x loc (if up then top else r) info <$> under env x b sc) walk (etaDrop sc)
        TDelayed fc r t => TDelayed fc r <$> walk t
        As fc u a p => As fc u a <$> walk p
        App fc _ _ => do
          let (h, args) = unwindApp tm
              apply : List (Term vs) -> Term vs
              apply = foldl (App fc) h
          case h of
            Ref _ (TyCon _) tn => do
              n <- toFullNames tn
              case ((!(family n)).kind, args) of
                (Just STFin, [k]) => do
                  limit <- if closed || NatSet.isEmpty (freeIndicesSet 0 k) then natBoundIn env k else pure Nothing
                  pure (App fc h (finLayoutIndex limit))
                (kind, _) => do
                  pos <- maybe (instancesAt env n args >>= relevantParamPos n) (pure . specialTyConRelPos) kind
                  apply <$> maskPosList (flip NatSet.elem pos) (mask (closed || up) env) 0 args
            Ref _ (DataCon tag ar) dn => do
              Just bits <- constructorMask dn tag | Nothing => pure tm
              True <- pure (ar == length args && ar == length bits) | False => pure tm
              apply <$> traverse (\(er, x) => if er then pure (Erased fc Placeholder) else walk x) (zip bits args)
            Ref _ Func fn => do
              n <- toFullNames fn
              let byPosition : Core (Term vs)
                  byPosition = do
                    Just (arity, pos) <- fnRelevantParamPos n
                      | Nothing => if up && !(isStuckDataCall n tm) then pure (Erased fc Placeholder)
                                     else if closed then pure tm else apply <$> traverse walk args
                    apply <$> maskPosList (\i => i >= arity || NatSet.elem i pos) walk 0 args
              case args of
                [_, _, _, f, g] => if isBasicsCompose n then walk (mkComposeLam fc f g) else byPosition
                [_, _, v] => if isBasicsConst n
                  then pure (Bind fc (MN (known Kx) 0) (Lam fc top Explicit (Erased fc Placeholder)) (weaken !(walk v)))
                  else byPosition
                _ => byPosition
            Bind _ _ (Lam {}) sc => case args of
              a :: rest => walk (foldl (App fc) (subst a sc) rest)
              [] => pure tm
            _ => if closed then pure tm else foldl (App fc) !(walk h) <$> traverse walk args
        _ => pure tm
      where
        under : {ws : Scope} -> Env Term ws -> (x : Name) -> Binder (Term ws) ->
                Term (x :: ws) -> Core (Term (x :: ws))
        under [] x b sc = if NatSet.elem 0 (freeIndicesSet 0 sc)
                            then mask up (b :: Env.empty) sc
                            else weaken <$> mask up Env.empty (subst (Erased EmptyFC Placeholder) sc)
        under outer x b sc = mask up (b :: outer) sc

        closedUses : {0 ws : Scope} -> Env Term ws -> Term ws -> Maybe (ClosedTerm, List NatSet)
        closedUses [] t = (\(_, uses) => (t, uses)) <$> usesOf t
        closedUses _ _ = Nothing

        -- A closed function type, written at the scope of the arrows before it.
        -- An arrow nothing past it mentions leaves the rest closed, so one walk
        -- reads them all. The first that is mentioned opens a scope.
        arrows : {0 us, ws : Scope} -> SubstEnv us [] -> List NatSet -> Term us -> Core (Term ws)
        arrows env (used :: uses) (Bind fc x (Pi loc r info dom) sc) = do
          let b = map (instantiateAll env) (Pi loc r info dom)
          dom' <- mask up Env.empty (binderType b)
          Bind fc x (map embedTerm (Pi loc r (piInfo b) dom')) <$>
            if NatSet.elem 0 used
               then embedTerm <$> mask up (b :: Env.empty) (scopeTerm (FillScope WeakenTerm (the (SizeOf [x]) (suc zero)) env) sc)
               else arrows (Erased EmptyFC Placeholder :: env) uses sc
        arrows env _ t = embedTerm <$> mask up Env.empty (instantiateAll env t)
