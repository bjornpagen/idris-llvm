-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Function signature classification, call-argument partitioning, and closure masks.
module Front.Lower.FnSig

import Algebra
import Core.Context
import Core.Core
import Core.FC
import Core.Name
import Core.Name.Scoped
import Core.TT
import Core.TT.Binder
import Core.TT.Primitive
import Core.TT.Term
import Core.TT.Term.Subst
import Data.List
import Data.Maybe
import Data.String
import Front.Diag
import Front.Lower.Env
import Front.Lower.RelParam
import Front.Lower.State
import Front.Lower.SumType
import Front.Lower.Types
import Front.Prims.Types
import UOp.Arena
import UOp.ExtSym
import UOp.Types

%default covering

public export
data RtArg : Scope -> Type where
  RtExpr : Term vars -> Ty -> RtArg vars
  RtVal  : UOpId -> RtArg vars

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
    unpackArgs (PRuntime t _ mask sh :: rest) (u :: ids) =
      let v = maybe (VRuntime u t mask) (VRefined u t) sh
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
    _ => pure Nothing

trimShell : FC -> Nat -> ClosedTerm -> ClosedTerm
trimShell fc Z _ = Erased fc Placeholder
trimShell fc (S d) tm =
  case unwindApp tm of
    (h@(Ref _ (DataCon _ _) _), args) =>
      foldl (\acc, a => App fc acc a) h (map (trimShell fc d) args)
    _ => Erased fc Placeholder

normCodSpine : {auto c : Ref Ctxt Defs} -> ClosedTerm -> Core ClosedTerm
normCodSpine raw = do
  t <- normaliseHead raw
  case t of
    Bind bfc x (Pi pfc rig info dom) sc => do
      dom' <- normaliseHead dom
      sc'  <- normCodSpine (subst (Erased bfc Placeholder) sc)
      pure (Bind bfc x (Pi pfc rig info dom') (weaken sc'))
    _ => pure t

ctorShellForCod : {auto c : Ref Ctxt Defs} -> FC -> Term vars -> Term [x] -> Core (Maybe ClosedTerm)
ctorShellForCod fc tm cod = do
  Just fullSh <- ctorShellFull fc tm | Nothing => pure Nothing
  let fullKey = termKey fullSh
  targetKey <- termKey <$> normCodSpine (subst fullSh cod)
  go 1 fullSh fullKey targetKey
  where
    go : Nat -> ClosedTerm -> String -> String -> Core (Maybe ClosedTerm)
    go d fullSh fullKey targetKey =
      let cand = trimShell fc d fullSh in
      if termKey cand == fullKey
        then pure (Just fullSh)
        else do
          candKey <- termKey <$> normCodSpine (subst cand cod)
          if candKey == targetKey then pure (Just cand) else go (S d) fullSh fullKey targetKey

||| Check whether bound variable 0 in `cod` is representation-relevant after
||| substituting any immediately following erased static-domain call arguments.
checkRelWithLater : FC -> Term [x] -> List (Term vars) -> LocalEnv vars -> LowerM Bool
checkRelWithLater fc cod [] _ = ok !(isRelevantInType 0 cod)
checkRelWithLater fc cod (a :: as) lenv =
  case cod of
    Bind _ _ (Pi _ rig _ dom) sc =>
      if isErased rig
        then bindL (isStaticDomain (subst (Erased fc Placeholder) dom)) $ \sd =>
               if sd
                 then do
                   sArg <- maskIndicesClosed False (substStaticEnv lenv a)
                   checkRelWithLater fc (subst (weaken sArg) sc) as lenv
                 else checkRelWithLater fc (subst (Erased fc Placeholder) sc) as lenv
        else ok !(isRelevantInType 0 cod)
    _ => ok !(isRelevantInType 0 cod)

public export
closArgMask : ClosedTerm -> LowerM (List Bool)
closArgMask rawTy = do
  ty <- normaliseHead rawTy
  case ty of
    Bind _ _ (Pi _ rig _ dom) cod =>
      let cod0 = subst (Erased EmptyFC Placeholder) cod in
      if isErased rig
        then map (True ::) <$> closArgMask cod0
        else bindL (isPolyPi dom) $ \dp =>
               if dp then map (False ::) <$> closArgMask cod0
               else bindL (isStaticDomain dom) $ \sd => map (sd ::) <$> closArgMask cod0
    _ => ok []

public export
closMaskFor : Ty -> ClosedTerm -> LowerM (List Bool)
closMaskFor (TClosure _) dom = closArgMask dom
closMaskFor _ _              = ok []

||| Authoritative classification of one `Pi` binder in a function telescope.
||| Shared by caller (`partitionCallArgs`) and callee (`classifyFnParams`) so
||| both sides apply the exact same erasure, static-domain, relevance, and
||| codomain-substitution rules.
public export
data BinderSlot
  = SlotErased
  | SlotStaticOnly
  | SlotDependent
  | SlotRuntime

classifyPiSlot : RigCount -> ClosedTerm -> Term [x] -> LowerM BinderSlot
classifyPiSlot rig dom cod =
  if isErased rig
    then ok SlotErased
    else bindL (isStaticDomain dom) $ \statDom =>
           if statDom
             then ok SlotStaticOnly
             else do
               rel <- isRelevantInType 0 cod
               ok (if rel then SlotDependent else SlotRuntime)

||| Single-source codomain substitution term for one specialization argument.
public export total
staticArgCodSubst : FC -> StaticArg -> ClosedTerm
staticArgCodSubst _  (SAStatic v)          = v
staticArgCodSubst _  (SARuntime (Just sh)) = sh
staticArgCodSubst fc _                     = Erased fc Placeholder

public export
classifyFnParams : FC -> Nat -> ClosedTerm -> List StaticArg ->
                   LowerM (List ParamClass, ClosedTerm)
classifyFnParams _ Z remTy [] = ok ([], remTy)
classifyFnParams fc Z _ (_ :: _) =
  failE (refuse RefType fc "specialization arguments exceed function arity"
           "check caller and callee specialization classification")
classifyFnParams fc (S k) rawTy staticVals = do
  ty <- normaliseHead rawTy
  case ty of
    Bind _ _ (Pi _ rig _ dom) cod =>
      let ph = Erased fc Placeholder
          rtParam : Maybe ClosedTerm -> List StaticArg -> Core (Either FrontErr (List ParamClass, ClosedTerm))
          rtParam mSh nextS =
            let codSub = fromMaybe ph mSh in
            bindL (lowerTypeTerm fc dom) $ \domTy =>
            bindL (closMaskFor domTy dom) $ \mask =>
              let mode = paramOwnership rig domTy in
              bindL (classifyFnParams fc k (subst codSub cod) nextS) $ \(ps, retT) =>
                ok (PRuntime domTy mode mask mSh :: ps, retT)
          stepStatic : ParamClass -> StaticArg -> List StaticArg -> Core (Either FrontErr (List ParamClass, ClosedTerm))
          stepStatic pc sa nextS =
            bindL (classifyFnParams fc k (subst (staticArgCodSubst fc sa) cod) nextS) $ \(ps, retT) =>
              ok (pc :: ps, retT)
      in bindL (classifyPiSlot rig dom cod) $ \case
           SlotErased => case staticVals of
             (sa@(SAStatic v) :: rs) => stepStatic (PStatic v) sa rs
             (SAErased :: rs)        => stepStatic PErased SAErased rs
             []                      => stepStatic PErased SAErased []
             _ => failE (refuse RefType fc "non-erased specialization argument supplied to erased parameter"
                           "ensure caller and callee agree on quantity-0 parameter erasure")
           SlotStaticOnly => case staticVals of
             (sa@(SAStatic sVal) :: rs)      => stepStatic (PStatic sVal) sa rs
             (sa@(SACap capTm capTys) :: rs) => stepStatic (PStaticCap capTm capTys) sa rs
             _ => failE (refuse RefType fc "missing or runtime argument supplied to compile-time static parameter"
                           "pass a compile-time static value or captured closure for static-domain parameters")
           SlotDependent => do
             domNorm <- normaliseTypeTerm dom
             case domNorm of
               PrimVal _ (PrT _) =>
                 failE (refuse RefType fc
                   ("parameter type depends on primitive runtime value: " ++ show cod)
                   "index type families by inductive data such as Nat instead of primitives")
               _ => case staticVals of
                      (sa@(SAStatic sVal) :: rs) => stepStatic (PStatic sVal) sa rs
                      (SARuntime mShell :: rs)   => rtParam mShell rs
                      []                         => rtParam Nothing []
                      _ => failE (refuse RefType fc "unexpected specialization argument for dependent parameter"
                                    "pass a static value or runtime argument for dependent parameters")
           SlotRuntime => rtParam Nothing staticVals
    _ => case staticVals of
           []       => ok ([], ty)
           (_ :: _) => failE (refuse RefType fc "specialization arguments exceed function Pi binders"
                                "check function arity and type signature")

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

InertVars : Scope -> Type
InertVars vars = {0 nm : Name} -> (idx : Nat) -> (0 p : IsVar nm idx vars) -> Bool

-- A constructor field may itself be a complete constructor tree. Count
-- arguments along each spine independently. Calls and opaque captures keep
-- the original let, even when hidden inside static syntax.
total
inertField : InertVars vars -> Nat -> Term vars -> Bool
inertField localVal n (App _ f a)             = inertField localVal (S n) f && inertField localVal 0 a
inertField _        n (Ref _ (DataCon _ ar) _) = n == ar
inertField _        _ (Ref _ (TyCon _) _)     = True
inertField localVal n (Erased _ (Dotted t))   = inertField localVal n t
inertField localVal n (As _ _ _ p)            = inertField localVal n p
inertField localVal Z (Local _ _ i p)         = localVal i p
inertField _        Z (Erased _ Placeholder)  = True
inertField _        Z (PrimVal _ _)           = True
inertField _        Z (TType _ _)             = True
inertField localVal Z (TDelayed _ _ t)        = inertField localVal 0 t
inertField _        _ _                       = False

total
inertLocal : LocalEnv vars -> InertVars vars
inertLocal env i p = case lookupLocal i env p of
  VRuntime {}   => True
  VRefined {}   => True
  VErased       => True
  VStatic tm    => inertField (\_, _ => False) 0 tm
  VStaticCap {} => False

total
reconstruction : InertVars vars -> Nat -> Term vars -> Bool
reconstruction localVal n (App _ f a) = reconstruction localVal (S n) f && inertField localVal 0 a
reconstruction _ n (Ref _ (DataCon _ ar) _) = n == ar
reconstruction _ _ _ = False

total
underBinder : InertVars vars -> InertVars (x :: vars)
underBinder _ Z First = True
underBinder localVal (S i) (Later p) = localVal i p

-- Drop an unused reconstruction before closing replaces its fields with
-- placeholders. Shrinking checks uses in types as well as in values.
total
prepareStaticGo : InertVars vars -> Term vars -> Term vars
prepareStaticGo env (Bind fc x (Let lfc r v ty) sc) =
  let v'   = prepareStaticGo env v
      body = prepareStaticGo (underBinder env) sc
      keep = Bind fc x (Let lfc r v' ty) body
  in if not (isErased r) && reconstruction env 0 v'
       then fromMaybe keep (shrink body (Drop Refl)) else keep
prepareStaticGo env (Bind fc x (PLet lfc r v ty) sc) =
  let v'   = prepareStaticGo env v
      body = prepareStaticGo (underBinder env) sc
      keep = Bind fc x (PLet lfc r v' ty) body
  in if not (isErased r) && reconstruction env 0 v'
       then fromMaybe keep (shrink body (Drop Refl)) else keep
prepareStaticGo env (Bind fc x b sc) =
  Bind fc x b (prepareStaticGo (underBinder env) sc)
prepareStaticGo env (App fc f a) = App fc (prepareStaticGo env f) (prepareStaticGo env a)
prepareStaticGo env (TDelay fc r t a) = TDelay fc r t (prepareStaticGo env a)
prepareStaticGo env (TForce fc r a) = TForce fc r (prepareStaticGo env a)
prepareStaticGo env (As fc u a p) = As fc u a (prepareStaticGo env p)
prepareStaticGo env (Erased fc (Dotted t)) = Erased fc (Dotted (prepareStaticGo env t))
prepareStaticGo _ tm = tm

public export total
prepareStatic : LocalEnv vars -> Term vars -> Term vars
prepareStatic env = prepareStaticGo (inertLocal env)

||| Peel static vs runtime arguments of a function type at a call site using the
||| same `classifyPiSlot` telescope rule as `classifyFnParams`.
public export
partitionCallArgs : FC -> Nat -> ClosedTerm -> List (Term vars) -> LocalEnv vars ->
                    LowerM (List StaticArg, List (RtArg vars), ClosedTerm)
partitionCallArgs _ Z remTy _ _ = ok ([], [], remTy)
partitionCallArgs _ (S _) rawTy [] _ = ok ([], [], rawTy)
partitionCallArgs fc (S k) rawTy (arg :: restArgs) lenv = do
  ty <- normaliseHead rawTy
  case ty of
    Bind _ _ (Pi _ rig _ dom) cod =>
      let ph = Erased fc Placeholder
          -- Canonicalize and mask static arguments once here so caller and callee
          -- substitute the exact same closed term into `cod`.
          lowerStaticArg : ClosedTerm -> Term vars -> Core StaticArg
          lowerStaticArg d prepArg = do
            domHead <- normaliseHead d
            normArg0 <- normaliseTypeTerm (substStaticEnv lenv prepArg)
            normArg <- case domHead of
                         TType _ _ => pure normArg0
                         _         => maskIndicesClosed False normArg0
            pure (SAStatic normArg)
      in bindL (classifyPiSlot rig dom cod) $ \case
           SlotErased => do
             isArrShape <- if mentionsArrayCore cod then isShapeDomain dom else pure False
             bindL (if isArrShape then ok True else checkRelWithLater fc cod restArgs lenv) $ \rel =>
               if rel
                 then do
                   normArg0 <- normaliseTypeTerm (substStaticEnv lenv arg)
                   normArg <- if isArrShape
                                then pure (shapeSkeleton normArg0)
                                else maskIndicesClosed False normArg0
                   let sa = SAStatic normArg
                   bindL (partitionCallArgs fc k (subst (staticArgCodSubst fc sa) cod) restArgs lenv) $ \(sArgs, rArgs, retT) =>
                     ok (sa :: sArgs, rArgs, retT)
                 else bindL (partitionCallArgs fc k (subst ph cod) restArgs lenv) $ \(sArgs, rArgs, retT) =>
                        ok (SAErased :: sArgs, rArgs, retT)
           SlotStaticOnly => do
             let prepArg = prepareStatic lenv arg
             hasRt <- hasRuntimeArg lenv prepArg
             if not hasRt
               then do
                 sa <- lowerStaticArg dom prepArg
                 bindL (partitionCallArgs fc k (subst (staticArgCodSubst fc sa) cod) restArgs lenv) $ \(sArgs, rArgs, retT) =>
                   ok (sa :: sArgs, rArgs, retT)
               else do
                 let (capTm0, caps) = abstractRuntimeLocals fc lenv prepArg
                 capTm <- toFullNames capTm0
                 let sa = SACap capTm (map snd caps)
                 bindL (partitionCallArgs fc k (subst ph cod) restArgs lenv) $ \(sArgs, rArgs, retT) =>
                   ok (sa :: sArgs, map (RtVal . fst) caps ++ rArgs, retT)
           SlotDependent => do
             let prepArg = prepareStatic lenv arg
             hasRt <- hasRuntimeArg lenv prepArg
             if not hasRt
               then do
                 sa <- lowerStaticArg dom prepArg
                 bindL (partitionCallArgs fc k (subst (staticArgCodSubst fc sa) cod) restArgs lenv) $ \(sArgs, rArgs, retT) =>
                   ok (sa :: sArgs, rArgs, retT)
               else bindL (lowerTypeTerm fc dom) $ \domTy => do
                      mShell <- ctorShellForCod fc arg cod
                      let sa = SARuntime mShell
                      bindL (partitionCallArgs fc k (subst (staticArgCodSubst fc sa) cod) restArgs lenv) $ \(sArgs, rArgs, retT) =>
                        ok (sa :: sArgs, RtExpr arg domTy :: rArgs, retT)
           SlotRuntime =>
             bindL (lowerTypeTerm fc dom) $ \domTy =>
               bindL (partitionCallArgs fc k (subst ph cod) restArgs lenv) $ \(sArgs, rArgs, retT) =>
                 ok (sArgs, RtExpr arg domTy :: rArgs, retT)
    _ => ok ([], [], ty)

||| Peel `need` Pi binder multiplicities after skipping `skip` leading binders.
export
peelRemainingRigs : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
                    {auto ls : Ref LSt LowerState} ->
                    Nat -> Nat -> ClosedTerm -> Core (List RigCount)
peelRemainingRigs _ Z _ = pure []
peelRemainingRigs skip need rawTy = do
  ty <- normaliseHead rawTy
  case ty of
    Bind _ _ (Pi _ rig _ _) cod =>
      let nextCod = subst (Erased EmptyFC Placeholder) cod in
      case skip of
        S k => peelRemainingRigs k need nextCod
        Z   => ((if isErased rig then erased else rig) ::) <$> peelRemainingRigs 0 (minus need 1) nextCod
    _ => pure (replicate need top)
