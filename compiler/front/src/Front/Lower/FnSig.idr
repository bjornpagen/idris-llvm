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
import Core.TT
import Core.TT.Binder
import Core.TT.Primitive
import Core.TT.Term
import Core.TT.Term.Subst
import Data.List
import Data.Maybe
import Data.String
import Front.Diag
import Front.Lower.Audit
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

ctorShellForCod : {auto c : Ref Ctxt Defs} -> FC -> Term vars -> Term [x] -> Core (Maybe (List KeyNode, ClosedTerm))
ctorShellForCod fc tm cod = do
  Just fullSh <- ctorShellFull fc tm | Nothing => pure Nothing
  let fullKey = termKey fullSh
  targetKey <- termKey <$> normCodSpine (subst fullSh cod)
  sh <- go 1 fullSh fullKey targetKey
  pure (Just (fullKey, sh))
  where
    go : Nat -> ClosedTerm -> List KeyNode -> List KeyNode -> Core ClosedTerm
    go d fullSh fullKey targetKey =
      let cand = trimShell fc d fullSh in
      if termKey cand == fullKey
        then pure fullSh
        else do
          candKey <- termKey <$> normCodSpine (subst cand cod)
          if candKey == targetKey then pure cand else go (S d) fullSh fullKey targetKey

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

-- Ordinary runtime arguments occupy no slot in the specialization key.
-- Recover a source argument only when reporting a rejected key.
export
specializationArg : ClosedTerm -> List StaticArg -> Nat -> List (Term vs) ->
                    LowerM (Maybe (Name, Term vs))
specializationArg ty sas@(sa :: rest) slot (arg :: args) = do
  Bind fc x (Pi _ rig _ dom) cod <- normaliseHead ty | _ => ok Nothing
  bindL (classifyPiSlot rig dom cod) $ \case
    SlotRuntime => specializationArg (subst (Erased fc Placeholder) cod) sas slot args
    _ => case slot of
      Z   => ok (Just (x, arg))
      S i => specializationArg (subst (staticArgCodSubst fc sa) cod) rest i args
specializationArg _ _ _ _ = ok Nothing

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

ctorErasedArgFlags : {auto c : Ref Ctxt Defs} -> Name -> Nat -> Core (Maybe (List Bool))
ctorErasedArgFlags cn ar = do
  defs <- get Ctxt
  mDef <- lookupCtxtExact cn defs.gamma
  mDef' <- case mDef of
             Just d  => pure (Just d)
             Nothing => toFullNames cn >>= \fullC => lookupCtxtExact fullC defs.gamma
  pure (map (\d => peel ar d.type) mDef')
  where
    peel : {0 vs : Scope} -> Nat -> Term vs -> List Bool
    peel Z _ = []
    peel (S k) (Bind _ _ (Pi _ rig _ _) sc) = isErased rig :: peel k sc
    peel (S k) _ = replicate (S k) False

-- A constructor field may itself be a complete constructor tree. Erased (0-quantity)
-- constructor arguments never execute at runtime and are skipped, so private type
-- synonyms or type expressions in erased slots cannot keep a dead reconstruction alive.
-- Non-erased calls and opaque captures keep the original let.
mutual
  inertCtorArgs : {auto c : Ref Ctxt Defs} -> {0 outer, vars : Scope} -> Nat -> LocalEnv outer ->
                  Name -> Nat -> List (Term vars) -> Core Bool
  inertCtorArgs depth outerEnv cn ar args = do
    Just flags <- ctorErasedArgFlags cn ar | Nothing => pure False
    checkArgs flags args
    where
      checkArgs : List Bool -> List (Term vars) -> Core Bool
      checkArgs [] [] = pure True
      checkArgs (True :: fs) (_ :: as) = checkArgs fs as
      checkArgs (False :: fs) (a :: as) = do
        okA <- inertField depth outerEnv a
        if okA then checkArgs fs as else pure False
      checkArgs _ _ = pure False

  lookupInertAt : {auto c : Ref Ctxt Defs} -> {0 outer : Scope} -> Nat -> LocalEnv outer -> Core Bool
  lookupInertAt _ LNil = pure False
  lookupInertAt Z (LCons v _) = case v of
    VRuntime {}   => pure True
    VRefined {}   => pure True
    VErased       => pure True
    VStatic tm    => inertField 0 LNil tm
    VStaticCap {} => pure False
  lookupInertAt (S k) (LCons _ rest) = lookupInertAt k rest
  lookupInertAt Z (LIndex _ _) = pure True
  lookupInertAt (S k) (LIndex _ rest) = lookupInertAt k rest

  inertField : {auto c : Ref Ctxt Defs} -> {0 outer, vars : Scope} -> Nat -> LocalEnv outer ->
               Term vars -> Core Bool
  inertField depth outerEnv tm = case unwindApp tm of
    (Ref _ (DataCon _ ar) cn, args) =>
      if length args == ar then inertCtorArgs depth outerEnv cn ar args else pure False
    (Ref _ (TyCon _) _, _)     => pure True
    (Erased _ (Dotted t), [])  => inertField depth outerEnv t
    (As _ _ _ p, [])           => inertField depth outerEnv p
    (Local _ _ i _, [])        => if i < depth then pure True else lookupInertAt (minus i depth) outerEnv
    (Erased _ Placeholder, []) => pure True
    (PrimVal _ _, [])          => pure True
    (TType _ _, [])            => pure True
    (TDelayed _ _ _, [])       => pure True
    (TDelay _ _ _ _, [])       => pure True
    (Bind _ _ (Lam {}) _, [])  => pure True
    _                          => pure False

reconstruction : {auto c : Ref Ctxt Defs} -> {0 outer, vars : Scope} -> Nat -> LocalEnv outer ->
                 Term vars -> Core Bool
reconstruction depth outerEnv tm = case unwindApp tm of
  (Ref _ (DataCon _ ar) cn, args) =>
    if length args == ar then inertCtorArgs depth outerEnv cn ar args else pure False
  _ => pure False

-- Drop an unused reconstruction (or unused erased binding) before closing replaces
-- its fields with placeholders. Shrinking checks uses in types as well as in values.
prepareStaticGo : {auto c : Ref Ctxt Defs} -> {0 outer, vars : Scope} -> Nat -> LocalEnv outer ->
                  Term vars -> Core (Term vars)
prepareStaticGo depth outerEnv (Bind fc x (Let lfc r v ty) sc) = do
  v'   <- prepareStaticGo depth outerEnv v
  body <- prepareStaticGo (S depth) outerEnv sc
  let keep = Bind fc x (Let lfc r v' ty) body
  case shrink body (Drop Refl) of
    Nothing    => pure keep
    Just body' =>
      if isErased r then pure body'
      else do
        isRec <- reconstruction depth outerEnv v'
        pure (if isRec then body' else keep)
prepareStaticGo depth outerEnv (Bind fc x (PLet lfc r v ty) sc) = do
  v'   <- prepareStaticGo depth outerEnv v
  body <- prepareStaticGo (S depth) outerEnv sc
  let keep = Bind fc x (PLet lfc r v' ty) body
  case shrink body (Drop Refl) of
    Nothing    => pure keep
    Just body' =>
      if isErased r then pure body'
      else do
        isRec <- reconstruction depth outerEnv v'
        pure (if isRec then body' else keep)
prepareStaticGo depth outerEnv (Bind fc x b sc) =
  Bind fc x b <$> prepareStaticGo (S depth) outerEnv sc
prepareStaticGo depth outerEnv (App fc f a) =
  [| App (pure fc) (prepareStaticGo depth outerEnv f) (prepareStaticGo depth outerEnv a) |]
prepareStaticGo depth outerEnv (TDelay fc r t a) = TDelay fc r t <$> prepareStaticGo depth outerEnv a
prepareStaticGo depth outerEnv (TForce fc r a) = TForce fc r <$> prepareStaticGo depth outerEnv a
prepareStaticGo depth outerEnv (As fc u a p) = As fc u a <$> prepareStaticGo depth outerEnv p
prepareStaticGo depth outerEnv (Erased fc (Dotted t)) = Erased fc . Dotted <$> prepareStaticGo depth outerEnv t
prepareStaticGo _ _ tm = pure tm

public export
prepareStatic : {auto c : Ref Ctxt Defs} -> {0 vars : Scope} -> LocalEnv vars -> Term vars -> Core (Term vars)
prepareStatic env = prepareStaticGo 0 env

-- A closed type may contain a saturated index function whose case tree
-- already returns a constant constructor. Use that literal without reducing
-- arguments or looking through any run-time call or dictionary.
constantIndices : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                  ClosedTerm -> Core ClosedTerm
constantIndices ty = do
  (Ref _ (TyCon _) _, xs) <- pure (unwindApp ty) | _ => pure ty
  True <- pure (any candidate xs) | False => pure ty
  True <- isProofTermTrusted ty | False => pure ty
  spine ty
  where
    candidate : ClosedTerm -> Bool
    candidate tm@(App {}) = case getFn tm of Ref _ Func _ => True; _ => False
    candidate _ = False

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
          lowerStaticArg : ClosedTerm -> Core StaticArg
          lowerStaticArg raw = do
            domHead <- normaliseHead dom
            normArg <- case domHead of
                         TType _ _ => constantIndices raw >>= normaliseTypeTerm
                         _ => normaliseTypeTerm raw >>= maskIndicesClosed False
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
             prepArg <- prepareStatic lenv arg
             hasRt <- hasRuntimeArg lenv prepArg
             if not hasRt
               then do
                 sa <- lowerStaticArg (substStaticEnv lenv prepArg)
                 bindL (partitionCallArgs fc k (subst (staticArgCodSubst fc sa) cod) restArgs lenv) $ \(sArgs, rArgs, retT) =>
                   ok (sa :: sArgs, rArgs, retT)
               else do
                 let (capTm0, caps) = abstractRuntimeLocals fc lenv prepArg
                 if isNil caps
                   then do
                     sa <- lowerStaticArg capTm0
                     bindL (partitionCallArgs fc k (subst (staticArgCodSubst fc sa) cod) restArgs lenv) $ \(sArgs, rArgs, retT) =>
                       ok (sa :: sArgs, rArgs, retT)
                   else do
                     capTm <- toFullNames capTm0
                     let sa = SACap capTm (map snd caps)
                     bindL (partitionCallArgs fc k (subst ph cod) restArgs lenv) $ \(sArgs, rArgs, retT) =>
                       ok (sa :: sArgs, map (RtVal . fst) caps ++ rArgs, retT)
           SlotDependent => do
             prepArg <- prepareStatic lenv arg
             hasRt <- hasRuntimeArg lenv prepArg
             sa <- if hasRt then SARuntime . map snd <$> ctorShellForCod fc arg cod
                   else do
                     -- A complete constructor tree can share a signature when
                     -- a proper prefix determines its codomain. The body still
                     -- receives and evaluates the entire original argument.
                     closed <- lowerStaticArg (substStaticEnv lenv prepArg)
                     let value = staticArgCodSubst fc closed
                     Just (fullKey, sh) <- ctorShellForCod fc value cod | Nothing => pure closed
                     pure $ if termKey sh /= fullKey && termKey value == fullKey
                              then SARuntime (Just sh) else closed
             bindL (case sa of
                      SARuntime _ => bindL (lowerTypeTerm fc dom) (ok . Just)
                      _ => ok Nothing) $ \rtTy =>
               bindL (partitionCallArgs fc k (subst (staticArgCodSubst fc sa) cod) restArgs lenv) $ \(sArgs, rArgs, retT) =>
                 ok (sa :: sArgs, maybe rArgs (\t => RtExpr arg t :: rArgs) rtTy, retT)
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
