-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Function signature classification, call-argument partitioning, and closure masks.
module Front.Lower.FnSig

import Algebra
import Core.Case.CaseTree
import Core.Context
import Core.Core
import Core.FC
import Core.Name
import Core.Name.Scoped
import Core.Normalise.Eval
import Core.Primitives.Names
import Core.TT
import Core.TT.Binder
import Core.TT.Stored
import Core.TT.Var
import Core.TT.Primitive
import Core.TT.Term
import Core.TT.Subst
import Core.TT.Term.Subst
import Data.List
import Data.Maybe
import Data.String
import Front.Builder
import Front.Diag
import Front.Lower.Audit
import Front.Lower.Env
import Front.Lower.RelParam
import Front.Lower.State
import Front.Lower.SumType
import Front.Lower.Types
import Front.Prims.Hooks
import Front.Prims.Types
import Libraries.Data.List.SizeOf
import Libraries.Data.NameMap
import UOp.Arena
import UOp.ExtSym
import UOp.Types

%default covering

public export
data RtArg : Type where
  RtExpr : LocalEnv vars -> Term vars -> RtArg
  RtVal  : UOpId -> RtArg

total
alreadyBound : RtArg -> Bool
alreadyBound (RtVal {}) = True
alreadyBound (RtExpr {}) = False

||| Evaluate arguments, each at the type its parameter was lowered to.
public export
lowerRtArgList : LowerCallbacks -> FC -> List RtArg -> List Ty -> FnBuilder -> LowerM (List UOpId, FnBuilder)
lowerRtArgList _ _ [] [] b = ok ([], b)
lowerRtArgList cb fc (arg :: args) (ty :: tys) b =
  bindL (case arg of RtVal u => ok (u, b); RtExpr env tm => cb.cbLowerExpr fc env tm ty b) $ \(u, next) =>
    map (map (mapFst (u ::))) (lowerRtArgList cb fc args tys next)
lowerRtArgList _ _ _ _ _ = failE (ErrIO "internal argument count mismatch")

-- Each source parameter consumes zero, one, or a whole environment of
-- runtime arguments. Only an explicitly erased parameter can become VErased.
public export
paramLocals : FC -> List ParamClass -> List UOpId -> LowerM (List LocalVal)
paramLocals fc ps us = case unpackArgs ps us of
  Just vs => ok vs
  Nothing => failE (refuse RefType fc "runtime arguments do not match the specialized parameters"
                      "check the number and types of captured arguments")
  where
    unpackArgs : List ParamClass -> List UOpId -> Maybe (List LocalVal)
    unpackArgs [] [] = Just []
    unpackArgs (PStatic s :: rest) ids = (VStatic s ::) <$> unpackArgs rest ids
    unpackArgs (PErased :: rest) ids = (VErased ::) <$> unpackArgs rest ids
    unpackArgs (PRuntime t _ sh :: rest) (u :: ids) =
      let v = maybe (VRuntime u t) (VRefined u t) sh
      in (v ::) <$> unpackArgs rest ids
    unpackArgs (PStaticCap tm tys :: rest) ids =
      let (captured, more) = splitAt (length tys) ids
      in if length captured == length tys
           then (VStaticCap tm (zip captured tys) ::) <$> unpackArgs rest more
           else Nothing
    unpackArgs _ _ = Nothing

public export
bindPmArgs : FC -> (args : Scope) -> List ParamClass -> List UOpId -> LowerM (LocalEnv args)
bindPmArgs fc args ps us =
  bindL (paramLocals fc ps us) $ \vs =>
    case prependLocalsExact args vs LNil of
      Just env => ok (replace {p = LocalEnv} (appendNilRightNeutral args) env)
      Nothing  => failE (refuse RefType fc "pattern arguments do not match the specialized signature"
                           "check the function's declared arity")

ctorShellFull : {auto c : Ref Ctxt Defs} -> FC -> Term vars -> Core (Maybe ClosedTerm)
ctorShellFull fc tm =
  case unwindApp tm of
    (Ref rfc (DataCon tag ar) cn, args) => do
      fullC <- toFullNames cn
      shArgs <- traverse (\a => fromMaybe (Erased fc Placeholder) <$> ctorShellFull fc a) args
      pure (Just (foldl (\acc, a => App fc acc a) (Ref rfc (DataCon tag ar) fullC) shArgs))
    (PrimVal pfc c, []) => pure (Just (PrimVal pfc c))
    (Ref rfc Func fn, [PrimVal nfc (BI n)]) =>
      (\fullF => let literal : ClosedTerm = App fc (Ref rfc Func fullF) (PrimVal nfc (BI n)) in literal <$ evalClosedNat literal) <$> toFullNames fn
    _ => pure Nothing

trimShell : FC -> Nat -> ClosedTerm -> ClosedTerm
trimShell fc Z _ = Erased fc Placeholder
trimShell fc (S d) tm =
  case unwindApp tm of
    (h@(Ref _ (DataCon _ _) _), args) =>
      foldl (\acc, a => App fc acc a) h (map (trimShell fc d) args)
    (PrimVal pfc c, []) => PrimVal pfc c
    (h@(Ref _ Func _), [p@(PrimVal _ (BI _))]) =>
      if isJust (evalClosedNat (App fc h p)) then App fc h p else Erased fc Placeholder
    _ => Erased fc Placeholder

-- What a type is told apart by, the head of each binder's domain opened.
spineKey : {auto c : Ref Ctxt Defs} -> ClosedTerm -> Core (List KeyNode)
spineKey raw = case !(normaliseHead raw) of
  Bind bfc x (Pi pfc rig info dom) sc => do
    dom' <- normaliseHead dom
    (termKey (Bind bfc x (Pi pfc rig info dom') (Erased bfc Placeholder)) ++) <$> spineKey (subst (Erased bfc Placeholder) sc)
  t => pure (termKey t)

-- The shell, with the keys of the whole value and of the codomain at either.
ctorShellForCod : {auto c : Ref Ctxt Defs} -> FC -> Term vars -> Term [x] -> Core (Maybe (List KeyNode, List KeyNode, ClosedTerm))
ctorShellForCod fc tm cod = do
  Just fullSh <- ctorShellFull fc tm | Nothing => pure Nothing
  let fullKey = termKey fullSh
  targetKey <- spineKey (subst fullSh cod)
  sh <- go 1 fullSh fullKey targetKey
  pure (Just (fullKey, targetKey, sh))
  where
    go : Nat -> ClosedTerm -> List KeyNode -> List KeyNode -> Core ClosedTerm
    go d fullSh fullKey targetKey =
      let cand = trimShell fc d fullSh in
      if termKey cand == fullKey
        then pure fullSh
        else do
          candKey <- spineKey (subst cand cod)
          if candKey == targetKey then pure cand else go (S d) fullSh fullKey targetKey

-- What types read an argument as, unless it is made already.
indexOf : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} -> LocalEnv vars -> (Term vars, Maybe ClosedTerm) -> Core ClosedTerm
indexOf lenv (a, made) = maybe (maskIndicesClosed False (substStaticEnv lenv a)) pure made

||| Check whether bound variable 0 in `cod` is representation-relevant after
||| substituting any immediately following erased static-domain call arguments.
||| Those arguments come back with the indices this made.
checkRelWithLater : FC -> Term [x] -> List (Term vars, Maybe ClosedTerm) -> LocalEnv vars -> LowerM (Bool, List (Term vars, Maybe ClosedTerm))
checkRelWithLater fc cod@(Bind _ _ (Pi _ rig _ dom) sc) (a :: as) lenv =
  if not (isErased rig) then ok (!(isRelevantInType 0 cod), a :: as) else case shrink sc (Drop Refl) of
    -- Nothing reads this argument, so the type of what may be a large proof is not looked at.
    Just rest => map (map (mapSnd (a ::))) (checkRelWithLater fc rest as lenv)
    Nothing => bindL (isStaticDomain (subst (Erased fc Placeholder) dom)) $ \sd => do
      (sArg, a) <- if sd then (\i => (i, fst a, Just i)) <$> indexOf lenv a else pure (Erased fc Placeholder, a)
      map (map (mapSnd (a ::))) (checkRelWithLater fc (subst (weaken sArg) sc) as lenv)
checkRelWithLater _ cod as _ = ok (!(isRelevantInType 0 cod), as)

templateKind : ClosedTerm -> LowerM (Maybe TemplateKind)
templateKind = terminal False
  where
    terminal : Bool -> ClosedTerm -> LowerM (Maybe TemplateKind)
    terminal underPi raw = do
      dom <- normaliseHead raw
      case dom of
        Bind fc _ (Pi _ rig _ arg) cod => do
          depCod <- if isErased rig then pure False else isRelevantInType 0 cod
          if depCod
            then ok (Just StrictData)
            else bindL (terminal True (subst (Erased fc Placeholder) cod)) $ \case
              Just kind => ok (Just kind)
              Nothing => if isErased rig then ok Nothing else
                bindL (terminal True arg) $ \case
                  Just StrictData => ok (Just StrictData)
                  _ => ok Nothing
        Erased {} => ok (if underPi then Nothing else Just TypeOnly)
        _ => domainKind dom

export
classifyPiSlot : RigCount -> ClosedTerm -> (dependent : Core Bool) -> LowerM BinderSlot
classifyPiSlot rig dom dependent =
  if isErased rig
    then ok SlotErased
    else bindL (templateKind dom) $ \case
           Just kind => ok (SlotTemplate kind)
           Nothing => ok (if !dependent then SlotDependent else SlotRuntime)

-- Ordinary runtime arguments occupy no slot in the specialization key.
-- Find the source argument of a slot when reporting a rejected key.
export
specializationArg : Nat -> List (Name, ParamStep) -> List (Term vs) -> Maybe (Name, Term vs)
specializationArg slot ((x, step) :: steps) (arg :: args) = case (stepKey step, slot) of
  (Nothing, _)  => specializationArg slot steps args
  (Just _, Z)   => Just (x, arg)
  (Just _, S i) => specializationArg i steps args
specializationArg _ _ _ = Nothing

paramClass : FC -> ParamStep -> LowerM ParamClass
paramClass _  Erase             = ok PErased
paramClass _  (Const v)         = ok (PStatic v)
paramClass _  (Inert v)         = ok (PStaticCap v [])
paramClass _  (Capture tm caps) = ok (PStaticCap tm caps)
paramClass _  Absent            = ok PUnbound
paramClass fc (Pass _ rig dom)  = map (map (\(t, mode) => PRuntime t mode Nothing)) (lowerParameter fc rig dom)
paramClass fc (Unfixed _) = failE (refuse RefType fc "dynamic type argument determines a dependent signature"
                                 "provide a statically known type for the dependent parameter")
paramClass fc (Depend rig dom cod value) = do
  PrimVal _ (PrT _) <- normaliseTypeTerm dom
    | _ => case value of
             Left v   => ok (PStatic v)
             Right sh => map (map (\(t, mode) => PRuntime t mode sh)) (lowerParameter fc rig dom)
  failE (refuse RefType fc
    ("parameter type depends on primitive runtime value: " ++ show cod)
    "index type families by inductive data such as Nat instead of primitives")

export
paramClasses : FC -> List (Name, ParamStep) -> LowerM (List ParamClass)
paramClasses _  [] = ok []
paramClasses fc ((_, s) :: ss) = bindL (paramClass fc s) $ \p => map (map (p ::)) (paramClasses fc ss)

||| The runtime parameters of a specialized signature, in argument order.
export
runtimeParams : List ParamClass -> List (Ty, OwnershipMode)
runtimeParams = concatMap (\case PRuntime t m _ => [(t, m)]; PStaticCap _ ts => map (, Owned) ts; _ => [])

||| Evaluate the live arguments of a value that stores none of them.
export
evaluateArgs : LowerCallbacks -> FC -> List (Name, ParamStep) -> List RtArg -> FnBuilder -> LowerM FnBuilder
evaluateArgs cb fc steps args b =
  bindL (types steps) $ \tys => map (map snd) (lowerRtArgList cb fc args tys b)
  where
    live : ClosedTerm -> Core (Either FrontErr (List Ty))
    live dom = map (map pure) (lowerTypeTerm fc dom)
    types : List (Name, ParamStep) -> Core (Either FrontErr (List Ty))
    types [] = ok []
    types ((_, step) :: rest) =
      bindL (case step of
               Capture _ tys => ok tys
               Pass _ _ dom => live dom; Unfixed dom => live dom
               Depend _ dom _ (Right _) => live dom
               _ => ok []) $ \tys => map (map (tys ++)) (types rest)

||| An exported function has no call site. Classify and lower each of its
||| parameters in turn, so the first one that cannot be compiled is reported.
export
entryClasses : FC -> Nat -> Past -> LowerM (List ParamClass, ClosedTerm)
entryClasses _ Z past = ok ([], restOf past)
entryClasses fc (S k) past = do
  Just (_ ** (rig, dom, cod, pass)) <- openPi past | _ => ok ([], !(normaliseHead (restOf past)))
  bindL (classifyPiSlot rig dom (isRelevantInType 0 cod)) $ \slot =>
    bindL (case slot of
             SlotErased     => ok PErased
             SlotTemplate _ => failE (refuse RefType fc "missing or runtime argument supplied to compile-time static parameter"
                                        "pass a compile-time static value or captured closure for static-domain parameters")
             SlotDependent  => paramClass fc (Depend rig dom cod (Right Nothing))
             SlotRuntime    => paramClass fc (Pass False rig dom)) $ \p =>
      map (map (mapFst (p ::))) (entryClasses fc k !(pass (Erased fc Placeholder)))

isShapeDomain : {auto c : Ref Ctxt Defs} -> ClosedTerm -> Core Bool
isShapeDomain dom0 = do
  dom' <- normaliseHead dom0
  case unwindApp dom' of
    (Ref _ (TyCon _) tn, [Ref _ (TyCon _) an]) =>
      pure (isSnocListTyCon !(toFullNames tn) && classifyTyConName !(toFullNames an) == Just STNat)
    _ => pure False

mentionsArrayCore : Term vs -> Bool
mentionsArrayCore (Ref _ (TyCon _) n)        = isArrayCoreTyCon n
mentionsArrayCore (App _ f a)                = mentionsArrayCore f || mentionsArrayCore a
mentionsArrayCore (Bind _ _ (Pi _ _ _ d) sc) = mentionsArrayCore d || mentionsArrayCore sc
mentionsArrayCore (TDelayed _ _ t)           = mentionsArrayCore t
mentionsArrayCore _                          = False

export
ctorErasedArgFlags : {auto c : Ref Ctxt Defs} -> Name -> Nat -> Core (Maybe (List Bool))
ctorErasedArgFlags cn ar = map (peel ar . (.type)) <$> lookupCtxtExact cn (!(get Ctxt)).gamma
  where
    peel : {0 vs : Scope} -> Nat -> Term vs -> List Bool
    peel Z _ = []
    peel (S k) (Bind _ _ (Pi _ rig _ _) sc) = isErased rig :: peel k sc
    peel (S k) _ = replicate (S k) False

-- A constructor field may itself be a complete constructor tree. Erased (0-quantity)
-- constructor arguments never execute at runtime and are skipped, so private type
-- synonyms or type expressions in erased slots cannot keep a dead reconstruction alive.
-- Non-erased calls and opaque captures keep the original let.
inertArgs : {auto c : Ref Ctxt Defs} -> (Term vars -> Core Bool) -> Name -> List (Term vars) -> Core Bool
inertArgs check cn args = do
  Just flags <- ctorErasedArgFlags cn (length args) | Nothing => pure False
  checkArgs flags args
  where
    checkArgs : List Bool -> List (Term vars) -> Core Bool
    checkArgs [] [] = pure True
    checkArgs (True :: fs) (_ :: as) = checkArgs fs as
    checkArgs (False :: fs) (a :: as) = do
      okA <- check a
      if okA then checkArgs fs as else pure False
    checkArgs _ _ = pure False

mutual
  lookupInertAt : {auto c : Ref Ctxt Defs} -> {0 outer : Scope} -> Nat -> LocalEnv outer -> Core Bool
  lookupInertAt _ LNil = pure False
  lookupInertAt Z (LCons v _) = case v of
    VRuntime {}   => pure True
    VRefined {}   => pure True
    VErased       => pure True
    VStatic tm    => inertField 0 LNil tm
    VStaticCap tm [] => inertField 0 LNil tm
    VStaticCap {} => pure False
  lookupInertAt (S k) (LCons _ rest) = lookupInertAt k rest
  lookupInertAt Z (LIndex _ _) = pure True
  lookupInertAt (S k) (LIndex _ rest) = lookupInertAt k rest
  lookupInertAt Z (LTerm _ _ _) = pure True
  lookupInertAt (S k) (LTerm _ _ rest) = lookupInertAt k rest
  lookupInertAt k (LWitness _ rest) = lookupInertAt k rest

  inertField : {auto c : Ref Ctxt Defs} -> {0 outer, vars : Scope} -> Nat -> LocalEnv outer ->
               Term vars -> Core Bool
  inertField depth outerEnv tm = case unwindApp tm of
    (Ref _ (DataCon _ ar) cn, args) =>
      if length args == ar then inertArgs (inertField depth outerEnv) cn args else pure False
    (Ref _ (TyCon ar) cn, args) =>
      if length args <= ar then inertArgs (inertField depth outerEnv) cn args else pure False
    (As _ _ _ p, [])           => inertField depth outerEnv p
    (Local _ _ i _, [])        => if i < depth then pure True else lookupInertAt (minus i depth) outerEnv
    (Erased _ Placeholder, []) => pure True
    (PrimVal _ _, [])          => pure True
    (TType _ _, [])            => pure True
    (TDelayed _ _ _, [])       => pure True
    (TDelay _ _ _ _, [])       => pure True
    (Bind _ _ (Lam {}) _, [])  => pure True
    (Bind _ _ (Pi {}) _, [])   => pure True
    _                          => pure False

export
inertValue : {auto c : Ref Ctxt Defs} -> {0 vars : Scope} -> LocalEnv vars -> Term vars -> Core Bool
inertValue env = inertField 0 env

letValue : Binder a -> Maybe (RigCount, a, a -> Binder a)
letValue (Let fc r v ty) = Just (r, v, \v => Let fc r v ty)
letValue (PLet fc r v ty) = Just (r, v, \v => PLet fc r v ty)
letValue _ = Nothing

-- Drop an unused inert binding (e.g. a constructor reconstruction or a
-- `Refl`-unified variable alias) or unused erased binding before closing
-- replaces its fields with placeholders. Shrinking checks uses in types as
-- well as in values.
prepareStaticGo : {auto c : Ref Ctxt Defs} -> {0 outer, vars : Scope} -> Nat -> LocalEnv outer ->
                  Term vars -> Core (Term vars)
prepareStaticGo depth outerEnv (Bind fc x b sc) = case letValue b of
  Nothing => Bind fc x b <$> prepareStaticGo (S depth) outerEnv sc
  Just (r, v, putBack) => do
    v'   <- prepareStaticGo depth outerEnv v
    body <- prepareStaticGo (S depth) outerEnv sc
    spare <- if isErased r then pure True else if isLinear r then pure False else inertField depth outerEnv v'
    let keep = Bind fc x (putBack v') body
    pure (if spare then fromMaybe keep (shrink body (Drop Refl)) else keep)
prepareStaticGo depth outerEnv (App fc f a) =
  [| App (pure fc) (prepareStaticGo depth outerEnv f) (prepareStaticGo depth outerEnv a) |]
prepareStaticGo depth outerEnv (TDelay fc r t a) = TDelay fc r t <$> prepareStaticGo depth outerEnv a
prepareStaticGo depth outerEnv (TForce fc r a) = TForce fc r <$> prepareStaticGo depth outerEnv a
prepareStaticGo depth outerEnv (As fc u a p) = As fc u a <$> prepareStaticGo depth outerEnv p
prepareStaticGo _ _ tm = pure tm

public export
prepareStatic : {auto c : Ref Ctxt Defs} -> {0 vars : Scope} -> LocalEnv vars -> Term vars -> Core (Term vars)
prepareStatic env = prepareStaticGo 0 env

export
prepareLambdaBody : {auto c : Ref Ctxt Defs} -> LocalEnv vars -> Term (x :: vars) -> Core (Term (x :: vars))
prepareLambdaBody = prepareStaticGo 1

-- Count the pattern binders consumed by a definition, not the Pis in
-- its result. Seeing a returned function does not imply it is free to
-- construct. Only follow forwarding definitions whose single leaf builds
-- a value from values. This covers dictionaries and eta-reduced aliases.
data Formation = PartialFn | ReadyData | Executes

export total
opaqueProducer : List Name -> Name -> Bool
opaqueProducer seen n =
  elem n seen || isFromEqEscape n || isJust (classifyKnownFn n) || isJust (rewriteKind n)

total
runtimeField : Nat -> Term vs -> Bool
runtimeField Z (Bind _ _ (Pi _ rig _ _) _) = not (isErased rig)
runtimeField (S n) (Bind _ _ (Pi {}) sc) = runtimeField n sc
runtimeField _ _ = False

-- An exhaustive match on an established value only binds its fields.
-- A projection additionally needs the selected field to be stored.
soleConstructor : {auto c : Ref Ctxt Defs} -> Name -> Nat -> Core (Maybe ClosedTerm)
soleConstructor cn ar = do
  defs <- get Ctxt
  full <- toFullNames cn
  Just d <- lookupCtxtExact full defs.gamma | _ => pure Nothing
  DCon _ size _ <- pure d.definition | _ => pure Nothing
  Just parent <- pure (family d.type) | Nothing => pure Nothing
  Just (TCon _ _ _ fl _ (Just [only]) _) <- lookupDefExact parent defs.gamma
    | _ => pure Nothing
  pure (if size == ar && not fl.external && full == !(toFullNames only) then Just d.type else Nothing)
  where
    family : Term vs -> Maybe Name
    family (Bind _ _ (Pi {}) sc) = family sc
    family t = case getFn t of
      Ref _ (TyCon _) n => Just n
      _ => Nothing

-- The body that a match runs for a known constructor, under its fields. The
-- first arm that takes the constructor decides: one that matches again has no
-- single body, and a default after it says nothing.
chosenBody : {auto c : Ref Ctxt Defs} -> {0 t : Scoped} -> {0 vs : Scope} -> Leaves t -> Name -> List (CaseAlt' t vs) ->
             Core (Maybe (fields : Scope ** Term (fields ++ (vs ++ Scope.empty))))
chosenBody leaf obj (ConCase cn _ fields tree :: rest) = do
  True <- (== obj) <$> toFullNames cn | False => chosenBody leaf obj rest
  let STerm _ rhs = tree | _ => pure Nothing
  body <- leafTerm leaf rhs
  pure (Just (fields ** rewrite appendAssociative fields vs Scope.empty in body))
chosenBody leaf _ (DefaultCase (STerm _ rhs) :: _) = (\body => Just ([] ** body)) <$> leafTerm leaf rhs
chosenBody _ _ _ = pure Nothing

-- Keep the actual receiver in scope. Dictionaries may inherit a field
-- through another single-constructor dictionary. Project only a direct
-- stored field, never run a method to discover what it would return.
export
formedConstructor : {auto c : Ref Ctxt Defs} -> List Name -> Term vs ->
                    Core (Maybe (List Name, Term vs))
formedConstructor seen tm = case unwindApp tm of
  (Ref _ Func n, xs) => do
    defs <- get Ctxt
    full <- toFullNames n
    False <- pure (opaqueProducer seen full) | True => pure Nothing
    Just def <- lookupCtxtExact full defs.gamma | _ => pure Nothing
    let PMDef _ ps body = def.definition | _ => pure Nothing
    let (before, extra) = splitAt (length ps) xs
    Just env <- pure (bindFields ps before []) | _ => pure Nothing
    let applyExtra : Term vs -> Term vs
        applyExtra t = foldl (App EmptyFC) t extra
    let visited = full :: seen
    walkTree body (\leaf, tree => case tree of
      STerm _ rhs => do
        body <- leafTerm leaf rhs
        formedConstructor visited (applyExtra (substs (mkSizeOf (ps ++ Scope.empty)) env (Core.Name.Scoped.embed body)))
      Case i _ _ alts => do
        True <- pure (runtimeField i def.type) | _ => pure Nothing
        let recv :: _ = drop i before | [] => pure Nothing
        Just (path, obj) <- formedConstructor visited recv | _ => pure Nothing
        let (Ref _ (DataCon _ _) name, members) = unwindApp obj | _ => pure Nothing
        Just (slots ** body) <- chosenBody leaf !(toFullNames name) alts | _ => pure Nothing
        Just env <- pure (bindFields slots (if isNil slots then [] else members) env) | _ => pure Nothing
        formedConstructor path (applyExtra (substs (mkSizeOf (slots ++ (ps ++ Scope.empty))) env (Core.Name.Scoped.embed body)))
      _ => pure Nothing)
  _ => fields seen tm
  where
    bindFields : (xs : Scope) -> List (Term vs) -> SubstEnv ys vs -> Maybe (SubstEnv (xs ++ ys) vs)
    bindFields [] [] env = Just env
    bindFields (_ :: xs) (a :: as) env = (a ::) <$> bindFields xs as env
    bindFields _ _ _ = Nothing

    fields : List Name -> Term vs -> Core (Maybe (List Name, Term vs))
    fields path value = do
      let (Ref _ (DataCon tag ar) name, args) = unwindApp value | _ => pure Nothing
      full <- toFullNames name
      True <- pure (ar == length args) | _ => pure Nothing
      defs <- get Ctxt
      Just (DCon t size _) <- lookupDefExact full defs.gamma | _ => pure Nothing
      pure (if tag == t && ar == size then Just (path, value) else Nothing)

fieldsOf : {auto c : Ref Ctxt Defs} -> List Name -> Name -> Term vs ->
           Core (Maybe (List Name, List (Term vs)))
fieldsOf seen cn tm = do
  Just (path, value) <- formedConstructor seen tm | _ => pure Nothing
  let (Ref _ (DataCon _ _) name, args) = unwindApp value | _ => pure Nothing
  pure (if !(toFullNames name) == !(toFullNames cn) then Just (path, args) else Nothing)

mutual
  -- Only the prefix has been checked to consist of values. Further
  -- applications contribute arity, never evidence for a case split.
  formation : {auto c : Ref Ctxt Defs} -> List Name -> GlobalDef ->
              List (Term vs) -> Nat -> Core Formation
  formation seen def known extra = do
    let n = length known + extra
    PMDef _ params source <- pure def.definition
      | Builtin {arity} op => pure $ case compare n arity of
          LT => PartialFn
          EQ => if extra == 0 && primIsPureTotal op && all literal known then ReadyData else Executes
          GT => Executes
      | _ => pure Executes
    let name = def.fullname
        rest = minus n (length params)
    if n < length params then pure PartialFn
      else if opaqueProducer seen name then pure Executes
        else walkTree source (\leaf, tree => case tree of
          STerm _ rhs => do
            rhsTm <- leafTerm leaf rhs
            -- What the body is applied to goes with it where it is closed.
            let past = fromMaybe [] (traverse pureDataConClosed (drop (length params) known))
            formedTerm (name :: seen) (minus rest (length past)) $
              foldl (App EmptyFC) (substPure 0 (map pureDataConClosed known) rhsTm) (map Core.Name.Scoped.embed past)
          Case i _ _ [ConCase cn _ fields (STerm _ rhs)] => do
            True <- pure (runtimeField i def.type) | False => pure Executes
            body <- leafTerm leaf rhs
            case unwindApp body of
              (Local _ _ j _, args) => do
                True <- pure (j < length fields && all localArg args) | False => pure Executes
                if isNil args && rest == 0 && maybe False (runtimeField j) !(soleConstructor cn (length fields))
                  then pure ReadyData
                  else case drop i known of
                    val :: _ => let known = passed (length params) (length fields) args in
                      project (name :: seen) cn (length fields) j (fromMaybe [] known) (maybe (length args + rest) (const extra) known) val
                    [] => pure Executes
              _ => do
                Just _ <- soleConstructor cn (length fields) | Nothing => pure Executes
                formedTerm (name :: seen) rest (substPure (length fields) (map pureDataConClosed known) body)
          Case i _ _ alts => do
            True <- pure (runtimeField i def.type) | False => pure Executes
            let val :: _ = drop i known | [] => pure Executes
            Just (path, obj) <- formedConstructor (name :: seen) val | Nothing => pure Executes
            let (Ref _ (DataCon _ _) objName, _) = unwindApp obj | _ => pure Executes
            Just (slots ** body) <- chosenBody leaf !(toFullNames objName) alts | _ => pure Executes
            formedTerm path rest (substPure (length slots) (map pureDataConClosed known) body)
          _ => pure Executes)
    where
      -- A total primitive of literals is a literal, as `7` is at `Bits8`.
      literal : Term vs -> Bool
      literal (PrimVal {}) = True
      literal _ = False

      localArg : Term xs -> Bool
      localArg (Local {}) = True
      localArg _ = False

      -- What a method is applied to here: the parameters its projection
      -- passes on, then every argument past them.
      passed : Nat -> Nat -> List (Term xs) -> Maybe (List (Term vs))
      passed arity slots args =
        if length known < arity then Nothing else (++ drop arity known) <$> traverse actual args
        where
          actual : Term xs -> Maybe (Term vs)
          actual (Local _ _ k _) = if k >= slots then getAt (minus k slots) known else Nothing
          actual _ = Nothing

      pureDataConClosed : Term xs -> Maybe ClosedTerm
      pureDataConClosed (Ref fc nt@(DataCon _ _) n) = Just (Ref fc nt n)
      pureDataConClosed (App fc f a) = [| App (pure fc) (pureDataConClosed f) (pureDataConClosed a) |]
      pureDataConClosed (PrimVal fc c) = Just (PrimVal fc c)
      pureDataConClosed (Erased fc Placeholder) = Just (Erased fc Placeholder)
      pureDataConClosed (Erased fc Impossible) = Just (Erased fc Impossible)
      pureDataConClosed _ = Nothing

      substPure : {0 xs : Scope} -> Nat -> List (Maybe ClosedTerm) -> Term xs -> Term xs
      substPure d vals tm@(Local _ _ k _) =
        if k >= d then maybe tm Core.Name.Scoped.embed (join (getAt (minus k d) vals)) else tm
      substPure d vals (App fc f a) = App fc (substPure d vals f) (substPure d vals a)
      substPure d vals (Bind fc x b sc) = Bind fc x (map (substPure d vals) b) (substPure (S d) vals sc)
      substPure d vals (TDelay fc r t a) = TDelay fc r (substPure d vals t) (substPure d vals a)
      substPure d vals (TForce fc r a) = TForce fc r (substPure d vals a)
      substPure d vals (As fc u a p) = As fc u (substPure d vals a) (substPure d vals p)
      substPure _ _ tm = tm

  -- A method projection is a value only if the exact field in this
  -- already-checked constructor still forms a value after application.
  project : {auto c : Ref Ctxt Defs} -> List Name -> Name -> Nat -> Nat -> List (Term vs) -> Nat ->
            Term vs -> Core Formation
  project seen cn ar j actuals extra val = case unwindApp val of
    -- Inspect only the result. Its strict initializer is separately
    -- evaluated as part of the receiver, never removed by this view.
    (Bind _ _ (Let {}) sc, []) => project seen cn ar j (map weaken actuals) extra sc
    (Bind _ _ (PLet {}) sc, []) => project seen cn ar j (map weaken actuals) extra sc
    _ => do
      Just (path, fields) <- fieldsOf seen cn val | _ => pure Executes
      Just ctor <- soleConstructor cn ar | _ => pure Executes
      True <- pure (runtimeField j ctor) | False => pure Executes
      f :: _ <- pure (drop j fields) | [] => pure Executes
      formedTerm path extra (foldl (App EmptyFC) f actuals)

  formedTerm : {auto c : Ref Ctxt Defs} -> List Name -> Nat -> Term vs -> Core Formation
  formedTerm seen extra t = case unwindApp t of
    (Ref _ Func n, args) => do
      defs <- get Ctxt
      full <- toFullNames n
      Just def <- lookupCtxtExact full defs.gamma | Nothing => pure Executes
      True <- inertArgs (valueField seen) full args | False => pure Executes
      -- A natural literal is an application of integerToNat, and a value.
      let Nothing = literal full args | Just _ => pure (if extra == 0 then ReadyData else Executes)
      case (def.definition, args, extra, classifyKnownFn full) of
        (ForeignDef (S _) _, [], 0, Just (FnHook HookExit)) => pure PartialFn
        _ => formation seen def args extra
    (Ref _ (DataCon _ ar) n, args) => do
      True <- inertArgs (valueField seen) n args | False => pure Executes
      pure $ case compare (length args + extra) ar of
        LT => PartialFn
        EQ => ReadyData
        GT => Executes
    (Ref _ (TyCon ar) _, args) =>
      -- A type stores nothing. Its indices describe it and never run.
      pure (if length args <= ar && extra == 0 then ReadyData else Executes)
    (Bind _ _ (Lam {}) body, []) => case extra of
      Z => pure PartialFn
      S k => formedTerm seen k body
    (Bind _ _ (Lam _ rig _ _) body, a :: rest) => do
      True <- (if isErased rig then pure True else valueField seen a) | False => pure Executes
      formedTerm seen extra (foldl (App EmptyFC) (subst a body) rest)
    (Bind _ _ (Let _ rig val _) body, []) => do
      True <- (if isErased rig then pure True else valueField seen val) | False => pure Executes
      formedTerm seen extra body
    (Bind _ _ (PLet _ rig val _) body, []) => do
      True <- (if isErased rig then pure True else valueField seen val) | False => pure Executes
      formedTerm seen extra body
    (Local {}, []) => pure (if extra == 0 then ReadyData else Executes)
    _ => do ready <- inertField 0 LNil t
            pure (if extra == 0 && ready then ReadyData else Executes)
    where
      literal : Name -> List (Term vs) -> Maybe Integer
      literal full [n] = evalClosedNat (App EmptyFC (Ref EmptyFC Func full) n)
      literal _ _ = Nothing

  valueField : {auto c : Ref Ctxt Defs} -> List Name -> Term vs -> Core Bool
  valueField seen t = do
    Executes <- formedTerm seen 0 t | _ => pure True
    pure False

-- Type readback is not an evaluator for stored data. Admit its
-- constructor shell as a value only when the original live fields
-- themselves form a complete, saturated tree of constructors.
constructorTree : {auto c : Ref Ctxt Defs} -> ClosedTerm -> Core Bool
constructorTree tm = case unwindApp tm of
  (Ref _ (DataCon _ ar) cn, args) =>
    if length args == ar then inertArgs constructorTree cn args else pure False
  _ => pure False

-- A saturated call must happen before supplying its result. Only a
-- prefix known to form a value can disappear as an execution boundary.
data Activation : (0 result : Formation) -> Type where
  Invoke : Activation Executes
  Formed : {0 result : Formation} -> (0 ready : Not (result = Executes)) -> Activation result

total
activation : (result : Formation) -> Activation result
activation Executes = Invoke
activation PartialFn = Formed (\case Refl impossible)
activation ReadyData = Formed (\case Refl impossible)

-- Lowering a full spine prepays its extra arguments. The proper prefixes
-- must already be values after consuming their inputs, including the
-- initial saturated call. Otherwise preserve ordinary application order.
export
canApplyBefore : {auto c : Ref Ctxt Defs} -> GlobalDef -> List (Term vs) -> List (Term vs) -> Core Bool
canApplyBefore _ _ [] = pure True
canApplyBefore def args (_ :: more) = do
  case activation !(formation [] def args (length more)) of
    Invoke => pure False
    Formed _ => pure True

-- A composed value need not materialise its intermediate functions. The
-- checked source must be exactly the forward application of the last two
-- parameters, with the others erased. Keep the original lambda and never
-- inspect a user callback's body.
composed : {auto c : Ref Ctxt Defs} -> ClosedTerm -> Core (Maybe ClosedTerm)
composed tm = do
  let (Ref _ Func name, args) = unwindApp tm | _ => pure Nothing
  full <- toFullNames name
  Just flags <- ctorErasedArgFlags full (length args) | _ => pure Nothing
  let False :: False :: erased = reverse flags | _ => pure Nothing
  True <- pure (all id erased) | _ => pure Nothing
  defs <- get Ctxt
  Just decl <- lookupCtxtExact full defs.gamma | _ => pure Nothing
  let PMDef _ ps src = decl.definition | _ => pure Nothing
  Just env <- pure (prependLocalsExact ps (map VStatic args) LNil) | _ => pure Nothing
  walkTree src $ \leaf, tree => case tree of
    STerm _ rhs => do
      body@(Bind _ _ (Lam {}) (App _ (Local _ _ i _) (App _ (Local _ _ j _) (Local _ _ 0 _)))) <- leafTerm leaf rhs
        | _ => pure Nothing
      pure (if i == S (length erased) && j == S i then Just (substStaticEnv env body) else Nothing)
    _ => pure Nothing

forward : {auto c : Ref Ctxt Defs} -> ClosedTerm -> Core (Maybe ClosedTerm)
forward tm = do
  Just (Bind fc x lam (App fl f (App fr _ z))) <- composed tm | _ => pure Nothing
  let (App _ _ last) = tm | _ => pure Nothing
  pure (Just (Bind fc x lam (App fl f !(chain last fr z))))
  where
    chain : ClosedTerm -> FC -> Term [x] -> Core (Term [x])
    chain part loc value = do
      Just (Bind _ _ _ (App fl _ (App fr _ _))) <- composed part
        | _ => pure (App loc (weaken part) value)
      let (App _ (App _ _ left) right) = part | _ => pure (App loc (weaken part) value)
      pure (App fl (weaken left) !(chain right fr value))

-- A composed function may escape in a stored field before application.
-- Its closed operands must already be values to enter the returned lambda.
export
formedClosure : {auto c : Ref Ctxt Defs} -> Ty -> LocalEnv vs ->
                Term vs -> Core (Maybe ClosedTerm)
formedClosure (TClosure _) env tm = do
  False <- hasRuntimeArg env tm | True => pure Nothing
  let value = substStaticEnv env tm
  case activation !(formedTerm [] 0 value) of
    Invoke => pure Nothing
    Formed _ => forward value
formedClosure _ _ _ = pure Nothing

-- Absence of runtime arguments says nothing about the work done by the
-- saturated prefix. Open only a formed value. Substitute into its source
-- without normalising inside a returned lambda or suspended computation.
export
tryUnfoldStaticApp : {auto c : Ref Ctxt Defs} -> GlobalDef -> List RtArg ->
                     List (Term vars) -> LocalEnv vars -> Core (Maybe ClosedTerm)
tryUnfoldStaticApp _ (_ :: _) _ _ = pure Nothing
tryUnfoldStaticApp def [] args env = do
  let PMDef _ ps body = def.definition | _ => pure Nothing
  let values = map (substStaticEnv env) args
  case activation !(formation [] def values 0) of
    Invoke => pure Nothing
    Formed _ => do
      Just bindings <- pure (prependLocalsExact ps (map VStatic values) LNil) | Nothing => pure Nothing
      walkTree body (\leaf, tree => case tree of
        STerm _ rhs => do
          let value = substStaticEnv bindings !(leafTerm leaf rhs)
          pure (Just (fromMaybe value !(forward value)))
        Case i _ _ [ConCase cn _ fields (STerm _ rhs)] => do
          -- Match the receiver prepared at argument formation. Only an
          -- unused, inert reconstruction (or erased let) can disappear.
          let source :: _ = drop i args | _ => pure Nothing
          receiver <- substStaticEnv env <$> prepareStatic env source
          Just (_, members) <- fieldsOf [] cn receiver | _ => pure Nothing
          Just inner <- pure (prependLocalsExact (fields ++ ps) (map VStatic (members ++ values)) LNil)
            | Nothing => pure Nothing
          pure (Just (substStaticEnv inner !(leafTerm leaf rhs)))
        _ => pure Nothing)

-- The representation of Type carries no bits. Its non-erased producer
-- must satisfy the same formation rule as any other strict input.
readyTemplate : {auto c : Ref Ctxt Defs} -> LocalEnv vars -> RigCount -> Term vars -> Core Bool
readyTemplate env rig arg =
  if isLinear rig then pure False else case unwindApp arg of
    (Local _ _ i p, xs@(_ :: _)) => do
      True <- allM (valueField []) xs | False => pure False
      case lookupLocal i env p of
        VStatic fn => readyWith fn xs
        VStaticCap fn [] => readyWith fn xs
        VStaticCap fn caps => ready fn (length caps + length xs)
        _ => pure False
    _ => valueField [] arg
  where
    ready : ClosedTerm -> Nat -> Core Bool
    ready fn n = do
      Executes <- formedTerm [] n fn | _ => pure True
      pure False
    readyWith : ClosedTerm -> List (Term vars) -> Core Bool
    readyWith fn xs = do
      hasRt <- anyM (hasRuntimeArg env) xs
      if hasRt
        then ready fn (length xs)
        else do
          let app = foldl (App EmptyFC) fn (map (substStaticEnv env) xs)
          Executes <- formedTerm [] 0 app | _ => pure True
          pure False

export
specializeArg : LocalEnv vars -> RigCount -> ClosedTerm -> Term vars -> LowerM Bool
specializeArg env rig dom arg = bindL (templateKind dom) $ \case
  Just _ => Right <$> readyTemplate env rig arg
  Nothing => ok False

-- Why an argument cannot become a value before the rest arrive.
data Unready = MissingLexical | LinearArgument | TypeDependent | StaticArgument

Show Unready where
  show MissingLexical = "incomplete lexical"
  show LinearArgument = "linear"
  show TypeDependent  = "type-dependent"
  show StaticArgument = "static"

-- Arguments of a partial application become values before the remaining
-- arguments arrive. Nest the pending computations in source order. Each
-- computation remains in the caller's scope, while the residual term sees
-- one fresh variable per result.
data Supplied : Scope -> Scope -> Type where
  Deferred : Unready -> Supplied vars vs
  Ready : Term vs -> Supplied vars vs
  Compute : (x : Name) -> Term vars -> Ty -> Supplied vars (x :: vs) -> Supplied vars vs

total
bindSupplied : FC -> LocalEnv vars -> Supplied vars vs -> Either Unready (Term vs, List (RtArg, Ty))
bindSupplied fc env (Deferred why) = Left why
bindSupplied fc env (Ready t) = Right (t, [])
bindSupplied fc env (Compute x a ty rest) = do
  (body, args) <- bindSupplied fc env rest
  pure (Bind fc x (Lam fc top Explicit (Erased fc Placeholder)) body, (RtExpr env a, ty) :: args)

-- A nullary producer has no evaluated arguments to duplicate or
-- lose. Open only its exact constructor, so the same payment rule
-- applies to each field in source order.
exposeResult : {auto c : Ref Ctxt Defs} -> Term vs -> Core (Term vs)
exposeResult tm@(Ref _ Func _) = do
  Just (_, value) <- formedConstructor [] tm | _ => pure tm
  pure value
exposeResult tm = pure tm

-- Use definition arity. Counting Pis would look through a returned function
-- and move arguments across a saturated call.
supplyView : {auto c : Ref Ctxt Defs} ->
              Term vars -> Core (Maybe (Nat, ClosedTerm, Term vars, List (Term vars)))
supplyView tm = do
  let (head@(Ref _ nt n), args) = unwindApp tm | _ => pure Nothing
  let supplied = length args
  let True = case nt of Func => True; DataCon _ ar => supplied <= ar; _ => False
    | False => pure Nothing
  defs <- get Ctxt
  Just def <- lookupCtxtExact !(toFullNames n) defs.gamma | Nothing => pure Nothing
  case (nt, def.definition) of
    (DataCon tag ar, DCon tag' ar' _) =>
      pure (if tag == tag' && ar == ar' then Just (application def head args) else Nothing)
    (Func, PMDef _ ps _) =>
      if supplied < length ps then pure (Just (application def head args))
      else do
        -- For a fully supplied producer only its strict arguments may
        -- require work. Prepay beyond the result boundary only when all
        -- the applications form data, for then each one before the last
        -- forms a value.
        False <- pure (case def.belongsTo of BlockOf _ => True; _ => False) | True => pure Nothing
        let (before, extra) = splitAt (length ps) args
        ReadyData <- formation [] def before (length extra) | _ => pure Nothing
        pure (Just (application def head args))
    _ => pure Nothing
  where
    application : GlobalDef -> Term vars -> List (Term vars) ->
                  (Nat, ClosedTerm, Term vars, List (Term vars))
    application def head args =
      -- Nested definitions abstract the whole lexical environment first.
      -- Specialization can substitute a template into one of those slots.
      -- Reopening it here would execute the original binding a second time.
      let lexical = case (def.belongsTo, dropNS def.fullname) of
            (BlockOf _, Nested {}) => length def.localVars
            _ => 0
      in if length args == lexical then (0, def.type, tm, [])
         else (lexical, def.type, head, args)

prepareInputs : FC -> LocalEnv vars -> Term vars -> LowerM (Supplied vars vars)
prepareInputs fc env tm@(App {}) = do
  Just (lexical, ty, head, args) <- supplyView tm | Nothing => ok (Ready tm)
  supply lexical ty id head args
  where
    supply : {0 vs : Scope} -> Nat -> ClosedTerm -> (Term vars -> Term vs) -> Term vs ->
             List (Term vars) -> Core (Either FrontErr (Supplied vars vs))
    feed : {0 vs : Scope} -> ClosedTerm -> (Term vars -> Term vs) -> Term vs ->
           Supplied vars vs -> List (Term vars) -> Core (Either FrontErr (Supplied vars vs))

    supply Z _ _ acc [] = ok (Ready acc)
    supply (S _) _ _ _ [] = ok (Deferred MissingLexical)
    supply inherited ty inject acc (a :: rest) = do
      Bind _ _ (Pi _ rig _ dom) cod <- normaliseHead ty
        | _ => failE (refuse RefType fc "partial application exceeds its type"
                       "check the function's declared arity")
      ready <- if inherited /= 0 || isErased rig then pure True else valueField [] a
      if ready
        then supply (minus inherited 1) (subst (substStaticEnv env a) cod) inject (App fc acc (inject a)) rest
        else if isLinear rig then ok (Deferred LinearArgument)
        else do
          False <- isRelevantInType 0 cod | True => ok (Deferred TypeDependent)
          let nextTy = subst (Erased fc Placeholder) cod
          Right kind <- templateKind dom | Left err => failE err
          child <- the (Core (Maybe (Nat, ClosedTerm, Term vars, List (Term vars)))) $ case kind of
            Just StrictData => supplyView a
            _ => pure Nothing
          case (kind, child) of
            (Just TypeOnly, _) => ok (Deferred StaticArgument)
            (_, Just (n, inner, fn, actuals)) =>
              bindL (supply n inner inject (inject fn) actuals) $ \nested =>
                feed nextTy inject acc nested rest
            _ =>
              let nm = MN (known Kx) 0
                  next = App fc (weaken acc) (Local fc Nothing 0 First)
              in bindL (lowerTypeTerm fc dom) $ \t =>
                 bindL (supply {vs=nm :: vs} 0 nextTy (weaken . inject) next rest) $ \body =>
                   ok (Compute nm a t body)

    -- Transfer the prefix of a nested partial application without ever
    -- reordering it past a strict operand of the enclosing application.
    feed ty inject acc (Deferred why) rest = ok (Deferred why)
    feed ty inject acc (Ready a) rest = supply 0 ty inject (App fc acc a) rest
    feed ty inject acc (Compute x a t more) rest =
      bindL (feed ty (weaken . inject) (weaken acc) more rest) $ \body =>
        ok (Compute x a t body)
prepareInputs _ _ tm = ok (Ready tm)

-- A residual application can prepay strict fields of ordinary data.
-- A computed type has no such representation. Demand the whole actual,
-- even if no use of its result survives.
data TemplateRoute : TemplateKind -> Bool -> Type where
  Demand : TemplateRoute TypeOnly ready
  TrySelector : TemplateRoute StrictData ready
  Residual : (0 allowed : Either (ready = True) (k = StrictData)) ->
             ClosedTerm -> List (RtArg, Ty) -> TemplateRoute k ready

total
0 strictType : (choice : TemplateRoute TypeOnly False) -> choice = Demand
strictType Demand = Refl
strictType (Residual (Left Builtin.Refl) _ _) impossible
strictType (Residual (Right Builtin.Refl) _ _) impossible

data TemplateInput : TemplateKind -> Type where
  Checked : (0 ready : Bool) -> TemplateRoute k ready -> TemplateInput k

-- A template carries a residual term and exactly the actuals needed
-- now. Only inert production or prepayment licenses reusing that term.
prepareResidual : FC -> LocalEnv vs -> RigCount -> Term vs -> Bool ->
                  LowerM (Maybe (ClosedTerm, List (RtArg, Ty)))
prepareResidual fc env rig arg inert = do
  False <- pure (not inert && isLinear rig) | True => ok Nothing
  -- Case elaboration may wrap a dictionary in reconstructions of the
  -- scrutinee. Remove only absent, inert bindings before observing the
  -- producer. Its own strict fields still require ordered payment.
  value <- prepareStatic env arg
  prepared <- if inert then pure value else exposeResult value
  bindL (prepareInputs fc env prepared) $ \pending =>
    case bindSupplied fc env pending of
      Left why => if not inert then ok Nothing else
        failE (refuse RefUnsupported fc ("unresolved " ++ show why ++ " argument in a static partial application")
                 "bind the computation to a local value before partially applying the function")
      Right (_, []) => do
        True <- pure inert | False => ok Nothing
        True <- hasRuntimeArg env prepared | False => ok (Just (substStaticEnv env prepared, []))
        ok (Just (capture prepared []))
      Right (body, actuals) => ok (Just (capture body actuals))
  where
    capture : Term vs -> List (RtArg, Ty) -> (ClosedTerm, List (RtArg, Ty))
    capture body actuals =
      let (closed, caps) = abstractRuntimeLocals fc env body
      in (closed, map (mapFst RtVal) caps ++ actuals)

inScope : FC -> LocalEnv vs -> RigCount -> (k : TemplateKind) -> Term vs ->
          LowerM (TemplateInput k)
inScope fc env rig k arg = do
  ready <- readyTemplate env rig arg
  bindL (route k ready) $ \action => ok (Checked ready action)
  where
    route : (slot : TemplateKind) -> (ready : Bool) ->
            Core (Either FrontErr (TemplateRoute slot ready))
    route TypeOnly False = ok Demand
    route TypeOnly True = bindL (prepareResidual fc env rig arg True) $ \case
      Nothing => ok Demand
      Just (tm, xs) => ok (Residual (Left Refl) tm xs)
    route StrictData ready = bindL (prepareResidual fc env rig arg ready) $ \case
      Nothing => ok TrySelector
      Just (tm, xs) => ok (Residual (Right Refl) tm xs)

-- Inspect a literal callback at its first use, with its exact lexical
-- environment. Crossing a binder cannot lose work or duplicate a
-- computation here, since every supplied input is already a value.
templateInputs : FC -> LocalEnv vs -> RigCount -> (k : TemplateKind) -> Term vs ->
                 LowerM (TemplateInput k)
templateInputs fc env rig k arg =
  case (k, isLinear rig, unwindApp arg) of
    (StrictData, False, (Local _ _ i p, xs@(_ :: _))) =>
      case lookupLocal i env p of
        VStaticCap fn caps => peelCapLams LNil fn caps [] $ \inner, body, _ => enter inner body xs
        VStatic fn => enter LNil fn xs
        _ => original
    (StrictData, False, (fn@(Bind _ _ (Lam {}) _), xs@(_ :: _))) => enter env fn xs
    (TypeOnly, _, (Local _ _ i p, xs@(_ :: _))) => case lookupLocal i env p of
      VStatic fn => do
        -- A known type function applied to values is the type it names.
        False <- anyM (map not . valueField []) xs | True => original
        inScope fc env rig k (applied (weakenClosed env fn) xs)
      _ => original
    _ => original
  where
    applied : Term vs -> List (Term vs) -> Term vs
    applied (Bind _ _ (Lam {}) sc) (x :: xs) = applied (subst x sc) xs
    applied fn xs = foldl (App fc) fn xs

    original : Core (Either FrontErr (TemplateInput k))
    original = inScope fc env rig k arg

    enter : LocalEnv ns -> Term ns -> List (Term vs) ->
            Core (Either FrontErr (TemplateInput k))
    enter inner body [] = inScope fc inner rig k body
    enter inner (Bind _ _ (Lam _ m _ _) body) (Local _ _ i p :: rest) =
      if isLinear m || isErased m then original else
        let v = lookupLocal i env p in case v of
          VRuntime {} => enter (LCons v inner) body rest
          VRefined {} => enter (LCons v inner) body rest
          _ => original
    enter _ _ _ = original

-- A static argument is inert, so a part taken of a pair it builds is that
-- part. Left in place, the pair would grow by itself at each recursive call
-- that rebuilds a tuple of constraints from its own parts.
partsTaken : Term vars -> Term vars
partsTaken (App fc f x) =
  let tm = App fc (partsTaken f) (partsTaken x) in
  case unwindApp tm of
    (Ref _ Func fn, [_, _, pair]) => case (isBuiltinFst fn, isBuiltinSnd fn, unwindApp pair) of
      (True, _, (Ref _ (DataCon _ _) _, [_, _, l, _])) => l
      (_, True, (Ref _ (DataCon _ _) _, [_, _, _, r])) => r
      _ => tm
    _ => tm
partsTaken tm = tm

-- A closed function is a value only up to its next application. Normalizing
-- its body here can erase a strict computation under a lambda.
export
closedActual : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
               {auto ls : Ref LSt LowerState} -> (index : ClosedTerm -> Core ClosedTerm) -> ClosedTerm -> ClosedTerm -> Core ClosedTerm
closedActual index dom tm = do
  domHead <- normaliseHead dom
  case domHead of
    TType _ _ => index tm >>= normaliseTypeTerm
    Bind _ _ (Pi {}) _ => toFullNames tm
    _ => if !(isTypeData domHead) then normaliseTypeTerm tm else partsTaken <$> toFullNames tm

export
bindStaticArg : LowerCallbacks -> FC -> LocalEnv vars -> RigCount -> ClosedTerm -> Term vars -> FnBuilder ->
                LowerM (Maybe (LocalVal, FnBuilder))
bindStaticArg cb fc env rig dom arg b =
  bindL (templateKind dom) $ \case
    Nothing => ok Nothing
    Just kind => bindL (templateInputs fc env rig kind arg) $ \case
      Checked _ Demand => ok Nothing
      Checked _ TrySelector => ok Nothing
      Checked _ (Residual _ tm []) => case kind of
        TypeOnly => closedActual pure dom tm >>= \closed => ok (Just (VStatic closed, b))
        StrictData => toFullNames tm >>= \closed => ok (Just (VStaticCap closed [], b))
      Checked _ (Residual _ tm caps) =>
        bindL (lowerRtArgList cb fc (map fst caps) (map snd caps) b) $ \(ids, next) => ok (Just (VStaticCap tm (zip ids (map snd caps)), next))

-- A closed type may contain a saturated index function whose case tree
-- already returns a constant constructor. Use that literal without reducing
-- arguments or looking through any run-time call or dictionary. The
-- function's own equation makes the two types one, so nothing is asked of
-- the arguments it drops.
constantIndices : {auto c : Ref Ctxt Defs} -> ClosedTerm -> Core ClosedTerm
constantIndices ty = case unwindApp ty of
  (Ref _ (TyCon _) _, _ :: _) => spine ty
  _ => pure ty
  where
    index : ClosedTerm -> Core ClosedTerm
    index tm = do
      (Ref _ Func fn, args@(_ :: _)) <- pure (unwindApp tm) | _ => pure tm
      defs <- get Ctxt
      Just gd <- lookupCtxtExact !(toFullNames fn) defs.gamma | Nothing => pure tm
      PMDef _ ps body <- pure gd.definition | _ => pure tm
      True <- pure (length ps == length args) | False => pure tm
      NoImplementation <- implementationOf defs gd | _ => pure tm
      walkTree body (\leaf, tree => case tree of
        STerm _ rhs => do
          Ref fc (DataCon tag 0) ctor <- leafTerm leaf rhs | _ => pure tm
          pure (Ref fc (DataCon tag 0) !(toFullNames ctor))
        _ => pure tm)

    spine : ClosedTerm -> Core ClosedTerm
    spine (App fc f x) = [| App (pure fc) (spine f) (index x) |]
    spine t = pure t

-- A lifted case block can inherit an entire static environment without
-- reading it. Thinning must succeed at every use, including a decision's
-- variable, its type and every branch. Keep the name attached to its proof.
total
smallerVar : Thin xs ys -> {i : Nat} -> (0 p : IsVar n i ys) -> Maybe (NVar n xs)
smallerVar Refl p = Just (MkNVar p)
smallerVar (Drop th) First = Nothing
smallerVar (Drop th) (Later p) = smallerVar th p
smallerVar (Keep th) First = Just NVar.first
smallerVar (Keep th) (Later p) = NVar.later <$> smallerVar th p

mutual
  total
  smallerTree : Thin xs ys -> CaseTree ys -> Maybe (CaseTree xs)
  smallerTree th (Case {name} i p ty alts) = do
    MkNVar slot <- smallerVar th p
    pure (Case {name} _ slot !(shrink ty th) !(smallerAlts th alts))
  smallerTree th (STerm i t) = STerm i <$> shrink t th
  smallerTree th Impossible = Just Impossible
  smallerTree th Unmatched = Just Unmatched

  total
  smallerAlts : Thin xs ys -> List (CaseAlt ys) -> Maybe (List (CaseAlt xs))
  smallerAlts _ [] = Just []
  smallerAlts th (a :: rest) = do
    head <- smallerAlt th a
    pure (head :: !(smallerAlts th rest))

  total
  smallerAlt : Thin xs ys -> CaseAlt ys -> Maybe (CaseAlt xs)
  smallerAlt th (ConCase n k args sc) = ConCase n k args <$> smallerTree (keeps args th) sc
  smallerAlt th (ConstCase c sc) = ConstCase c <$> smallerTree th sc
  smallerAlt th (DelayCase t a sc) = DelayCase t a <$> smallerTree (Keep (Keep th)) sc
  smallerAlt th (DefaultCase sc) = DefaultCase <$> smallerTree th sc

total
smallerType : Thin xs ys -> Term vs -> Maybe (Term vs)
smallerType Refl ty = Just ty
smallerType (Keep th) (Bind fc n b@(Pi {}) sc) = Bind fc n b <$> smallerType th sc
smallerType (Drop th) (Bind _ _ (Pi _ rig _ _) sc) =
  if isLinear rig || isErased rig then Nothing else shrink sc (Drop Refl) >>= smallerType th
smallerType _ _ = Nothing

total
omitSlots : (args : Scope) -> List Bool -> (kept : Scope ** Thin kept args)
omitSlots [] _ = ([] ** Refl)
omitSlots args [] = (args ** Refl)
omitSlots (x :: xs) (b :: bs) =
  let (ys ** th) = omitSlots xs bs
  in if b then (ys ** Drop th) else (x :: ys ** keep th)

-- A generated case block takes the lexical environment before a possible
-- final scrutinee. Project only a captured environment of ready SSA values.
-- The final slot and every executable argument are retained.
unusedCapture : Maybe GlobalDef -> Nat -> Core Bool
unusedCapture (Just def) remaining@(S (S _)) = do
  BlockOf _ <- pure def.belongsTo | _ => pure False
  True <- pure (caseFn def.fullname) | False => pure False
  PMDef _ args source <- pure def.definition | _ => pure False
  let (kept ** th) = omitSlots args (replicate (minus (length args) remaining) False ++ [True])
  Just _ <- pure (smallerType th def.type) | _ => pure False
  isJust . smallerTree th <$> treeOf source
unusedCapture _ _ = pure False

export
projectBody : FC -> (args : Scope) -> ClosedTerm -> Body args -> List ParamClass ->
              LowerM (ys : Scope ** (ClosedTerm, List ParamClass, Either (Body ys) (CaseTree ys)))
projectBody fc args ty body ps =
  let absent = \case PUnbound => True; _ => False
  in if not (any absent ps) then ok (args ** (ty, ps, Left body))
     else do
       let (ys ** th) = omitSlots args (map absent ps)
       Just ty' <- pure (smallerType th ty) | Nothing => mismatch
       Just tree <- pure (smallerTree th !(treeOf body)) | Nothing => mismatch
       ok (ys ** (ty', filter (not . absent) ps, Right tree))
  where
    mismatch : LowerM a
    mismatch = failE (refuse RefType fc "inconsistent scope for a lifted environment"
                         "preserve the complete scope of all lifted uses")

export
walkProjected : {0 args : Scope} -> Either (Body args) (CaseTree args) ->
                ({0 t : Scoped} -> Leaves t -> CaseTree' t args -> Core r) -> Core r
walkProjected (Left b) k = walkTree b k
walkProjected (Right tree) k = k (MkLeaves (\t => pure (ownScope t)) (\t => pure (resultHead t))) tree

-- A unary call on the only runtime field, passing the next argument.
-- Record the actual indices from the checked match. This rules out a
-- second use of the record, including beneath a lambda or a let.
export
selectsField : {auto c : Ref Ctxt Defs} -> {0 t : Scoped} ->
               Leaves t -> Nat -> List (CaseAlt' t vars) -> Core Bool
selectsField leaf idx [ConCase cn _ fields (STerm _ rhs)] = do
  (Local _ _ field _, [Local _ _ param _]) <- pure (unwindApp !(leafTerm leaf rhs)) | _ => pure False
  True <- pure (param == length fields + S idx) | False => pure False
  Just ty <- soleConstructor cn (length fields) | Nothing => pure False
  pure (soleField field (length fields) ty)
  where
    soleField : Nat -> Nat -> Term xs -> Bool
    soleField Z 1 (Bind _ _ (Pi _ m _ (Bind _ _ (Pi _ r _ _) _)) _) = not (isErased m || isErased r)
    soleField (S n) (S k) (Bind _ _ (Pi _ m _ _) sc) = isErased m && soleField n k sc
    soleField _ _ _ = False
selectsField _ _ _ = pure False

-- In select (k x) y, the selector itself can own the activation of
-- k x if y is already a value, and its entire body is one exhaustive
-- match followed by invoking the sole stored field on y. Carry a redex,
-- never a static result. No other user may see it as an inert value.
immediateSelector : {auto c : Ref Ctxt Defs} -> FC -> Maybe GlobalDef -> Nat ->
                    LocalEnv vs -> RigCount -> Term [nm] -> Term vs -> List (Term vs, Maybe ClosedTerm) ->
                    Core (Maybe (ParamStep, List RtArg))
immediateSelector fc (Just def) 1 env rig cod tm@(App _ (Local _ _ i p) x) [(y, _)] = do
  VStaticCap fn captures <- pure (lookupLocal i env p) | _ => pure Nothing
  True <- pure (not (isLinear rig) && bound x && bound y && applied (length captures) fn &&
                isJust (shrink cod (Drop Refl)) && not (opaqueProducer [] def.fullname)) | False => pure Nothing
  PMDef _ params source <- pure def.definition | _ => pure Nothing
  True <- walkTree source (\leaf, tree => case tree of
    Case idx _ _ alts => if S (S idx) == length params && runtimeField idx def.type && runtimeField (S idx) def.type
                            then selectsField leaf idx alts
                            else pure False
    _ => pure False) | False => pure Nothing
  let (body, args@(_ :: _)) = abstractRuntimeLocals fc env tm | _ => pure Nothing
  pure (Just (Capture !(toFullNames body) (map snd args), map (RtVal . fst) args))
  where
    bound : Term vs -> Bool
    bound (Local _ _ j path) = case lookupLocal j env path of
      VRuntime {} => True
      VRefined {} => True
      _ => False
    bound _ = False

    applied : Nat -> Term xs -> Bool
    applied Z (Bind _ _ (Lam _ m _ _) _) = not (isErased m || isLinear m)
    applied (S n) (Bind _ _ (Lam {}) sc) = applied n sc
    applied _ _ = False
immediateSelector _ _ _ _ _ _ _ _ = pure Nothing

nextBinder : Opening -> LowerM (Maybe (NextPi, BinderSlot, Maybe (ClosedTerm, Opening)))
nextBinder (MkOpening past Nothing) = do
  Just binder@(_ ** (rig, dom, cod, _)) <- openPi past | _ => ok Nothing
  map (map (\slot => Just (binder, slot, Nothing))) (classifyPiSlot rig (force dom) (if needsNext past then isRelevantInType 0 (force cod) else pure False))
nextBinder opening = ok opening.next

export
unopened : {auto c : Ref Ctxt Defs} -> ClosedTerm -> Core Opening
unopened ty = (`MkOpening` Nothing) . begin <$> toFullNames ty

export
classifyArgs : {default Nothing callee : Maybe GlobalDef} -> Maybe GlobalDef -> FC -> Nat -> Opening -> List (Term vars, Maybe ClosedTerm) -> LocalEnv vars -> LowerM (Opening, Params, List RtArg)
classifyArgs {callee} target fc (S k) opening (actual@(arg, _) :: restArgs) lenv = bindL (nextBinder opening) $ \case
    Just (binder@(x ** (rig, dom, cod, pass)), slot, latest) =>
      let ph = Erased fc Placeholder; dom = force dom
          pastTo : List (Term vars, Maybe ClosedTerm) -> ParamStep -> List RtArg -> ClosedTerm -> Core (Either FrontErr (Opening, Params, List RtArg))
          pastTo later step args v = do
            let known = latest >>= \(at, rest) => toMaybe (not (needsNext opening.past) || same at v) rest
            rest <- maybe ((`MkOpening` Nothing) <$> pass v) pure known
            map (map (\(rest, params, others) => ({ next := Just (binder, slot, Just (v, rest)) } opening, before (x, step) params, args ++ others)))
              (classifyArgs {callee} target fc k rest later lenv)
          more = pastTo restArgs
      in case slot of
           SlotErased => do
             isArrShape <- if mentionsArrayCore cod then isShapeDomain dom else pure False
             bindL (if isArrShape then ok (True, restArgs) else checkRelWithLater fc cod restArgs lenv) $ \(inType, later) => do
               -- The callee's own type may leave this argument out while a layout its body needs depends on it.
               rel <- if inType || not !(returnsType dom) then pure inType else maybe (pure False) (`bodyReads` S k) callee
               if rel
                 then do
                   index <- if isArrShape then shapeSkeleton <$> normaliseTypeTerm (substStaticEnv lenv arg) else indexOf lenv actual
                   pastTo later (Const index) [] index
                 else pastTo later Erase [] ph
           SlotTemplate kind => do
             Right (Checked _ (Residual _ capTm0 caps)) <- templateInputs fc lenv rig kind arg
               | Left err => failE err
               | Right (Checked _ Demand) => more (if isJust (shrink (force cod) (Drop Refl)) then Pass True rig dom else Unfixed dom) [RtExpr lenv arg] ph
               | Right (Checked _ TrySelector) => do
                   Just (step, caps) <- immediateSelector fc target k lenv rig cod arg restArgs
                     | Nothing => more (Pass True rig dom) [RtExpr lenv arg] ph
                   more step caps ph
             if isNil caps
               then do
                 -- Canonicalize and mask static arguments once here. The callee
                 -- reads this term from the step.
                 case kind of
                   TypeOnly => closedActual constantIndices dom capTm0 >>= \v => more (Const v) [] v
                   StrictData => partsTaken <$> toFullNames capTm0 >>= \v => more (Inert v) [] v
               else do
                 False <- (if all (alreadyBound . fst) caps then unusedCapture target (S k) else pure False) | True => more Absent [] ph
                 capTm <- toFullNames capTm0
                 let tys = map snd caps
                 more (Capture capTm tys) (map fst caps) (residualData capTm tys)
           SlotDependent => do
             prepArg <- prepareStatic lenv arg
             hasRt <- hasRuntimeArg lenv prepArg
             value <- if hasRt
                     then case !(ctorShellForCod fc arg cod) of
                            Just (_, _, sh) => pure (Right (Just sh))
                            Nothing => case !(ctorShellForCod fc (substStaticEnv lenv prepArg) cod) of
                              Just (_, shKey, sh) => (\phKey => Right (toMaybe (shKey /= phKey) sh)) <$> spineKey (subst ph cod)
                              Nothing => pure (Right Nothing)
                   else do
                     -- A normalized index describes the signature. It can
                     -- stand in for a value only for an inert constructor
                     -- tree with no hidden payload (including functions).
                     let source = substStaticEnv lenv prepArg
                     value <- maskIndicesClosed False source
                     let exact = Right (Just value)
                     Just (fullKey, _, sh) <- ctorShellForCod fc value cod | Nothing => pure exact
                     True <- pure (termKey value == fullKey) | False => pure exact
                     True <- pure (termKey sh == fullKey) | False => pure (Right (Just sh))
                     pure $ if !(constructorTree source) then Left value else exact
             more (Depend rig dom cod value) (either (const []) (const [RtExpr lenv arg]) value) (either id (fromMaybe ph) value)
           SlotRuntime => more (Pass False rig dom) [RtExpr lenv arg] ph
    _ => ok (opening, MkParams [] !(normaliseHead (restOf opening.past)), [])
classifyArgs _ _ _ opening _ _ = ok (opening, MkParams [] (restOf opening.past), [])

||| Classify each binder of a function type at a call site, with its argument.
public export
partitionCallArgs : {default Nothing target : Maybe GlobalDef} -> FC -> Nat -> GlobalDef -> List (Term vars) -> LocalEnv vars -> LowerM (Params, List RtArg)
partitionCallArgs {target} fc k def args lenv = do
  opening <- maybe (unopened def.type) pure (NameMap.lookup def.fullname (!(get LSt)).openings)
  bindL (classifyArgs {callee=Just def} target fc k opening (map (, Nothing) args) lenv) $ \(opening, result) =>
    Right result <$ update LSt { openings $= NameMap.insert def.fullname opening }
