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
  if length args /= length ps
    then failE (refuse RefType fc "pattern arguments do not match the specialized signature"
                 "check the function's declared arity")
    else bindL (paramLocals fc ps us) $ \vs =>
      ok (replace {p = LocalEnv} (appendNilRightNeutral args) (prependLocals args vs LNil))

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

public export
classifyFnParams : FC -> Nat -> ClosedTerm -> List StaticArg ->
                   LowerM (List ParamClass, ClosedTerm)
classifyFnParams fc Z remTy _ = ok ([], remTy)
classifyFnParams fc (S k) rawTy staticVals = do
  ty <- normaliseHead rawTy
  case ty of
    Bind _ _ (Pi _ rig _ dom) cod =>
      let ph = Erased fc Placeholder
          rtParam = \mSh, nextS =>
            let codSub = fromMaybe ph mSh in
            bindL (lowerTypeTerm fc dom) $ \domTy =>
            bindL (closMaskFor domTy dom) $ \mask =>
              let mode = if isLinear rig then Unique else Owned in
              bindL (classifyFnParams fc k (subst codSub cod) nextS) $ \(ps, retT) =>
                ok (PRuntime domTy mode mask mSh :: ps, retT)
      in if isErased rig
           then case staticVals of
                  (SAStatic _ v :: rs) =>
                    bindL (classifyFnParams fc k (subst v cod) rs) $ \(ps, retT) => ok (PStatic v :: ps, retT)
                  (_ :: rs) =>
                    bindL (classifyFnParams fc k (subst ph cod) rs) $ \(ps, retT) => ok (PErased :: ps, retT)
                  [] =>
                    bindL (classifyFnParams fc k (subst ph cod) []) $ \(ps, retT) => ok (PErased :: ps, retT)
           else bindL (isStaticDomain dom) $ \statDom => do
                  rel <- isRelevantInType 0 cod
                  if statDom || rel
                    then do
                      domNorm <- normaliseTypeTerm dom
                      case (not statDom && rel, domNorm) of
                        (True, PrimVal _ (PrT _)) =>
                          failE (refuse RefType fc
                            ("parameter type depends on primitive runtime value: " ++ show cod)
                            "index type families by inductive data such as Nat instead of primitives")
                        _ => case staticVals of
                               (SAStatic _ sVal :: rs) =>
                                 bindL (classifyFnParams fc k (subst sVal cod) rs) $ \(ps, retT) => ok (PStatic sVal :: ps, retT)
                               (SACap capTm capTys :: rs) =>
                                 bindL (classifyFnParams fc k (subst ph cod) rs) $ \(ps, retT) => ok (PStaticCap capTm capTys :: ps, retT)
                               (SARuntime mShell :: rs) => rtParam mShell rs
                               []                       => rtParam Nothing []
                    else rtParam Nothing staticVals
    _ => ok ([], ty)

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

-- Search solutions can rebind the enclosing pattern. Only a saturated
-- constructor applied to already evaluated runtime fields qualifies.
total
reconstruction : LocalEnv vars -> Nat -> Term vars -> Bool
reconstruction env n (App _ f (Local _ _ i p)) =
  isJust (rtValOf (lookupLocal i env p)) && reconstruction env (S n) f
reconstruction _ (S n) (Ref _ (DataCon _ ar) _) = S n == ar
reconstruction _ _ _ = False

-- Drop an unused reconstruction before closing replaces its fields with
-- placeholders. Shrinking checks uses in types as well as in values.
total
prepareStatic : LocalEnv vars -> Term vars -> Term vars
prepareStatic env (Bind fc x b@(Let _ r v _) sc) =
  let body = prepareStatic (LCons VErased env) sc
      keep = Bind fc x b body
  in if not (isErased r) && reconstruction env 0 v
       then fromMaybe keep (shrink body (Drop Refl)) else keep
prepareStatic env (Bind fc x b sc) = Bind fc x b (prepareStatic (LCons VErased env) sc)
prepareStatic env (App fc f a) = App fc (prepareStatic env f) (prepareStatic env a)
prepareStatic env (TDelay fc r t a) = TDelay fc r t (prepareStatic env a)
prepareStatic env (TForce fc r a) = TForce fc r (prepareStatic env a)
prepareStatic env (As fc u a p) = As fc u a (prepareStatic env p)
prepareStatic env (Erased fc (Dotted t)) = Erased fc (Dotted (prepareStatic env t))
prepareStatic _ tm = tm

||| Peel static vs runtime arguments of a function type at a call site.
public export
partitionCallArgs : FC -> Nat -> ClosedTerm -> List (Term vars) -> LocalEnv vars ->
                    LowerM (List StaticArg, List (RtArg vars), ClosedTerm)
partitionCallArgs _ Z remTy _ _ = ok ([], [], remTy)
partitionCallArgs _ (S _) rawTy [] _ = ok ([], [], rawTy)
partitionCallArgs fc (S k) rawTy (arg :: restArgs) lenv = do
  ty <- normaliseHead rawTy
  case ty of
    Bind _ _ (Pi _ rig _ dom) cod =>
      let ph = Erased fc Placeholder in
      if isErased rig
        then do
          isArrShape <- if mentionsArrayCore cod then isShapeDomain dom else pure False
          bindL (if isArrShape then ok True else checkRelWithLater fc cod restArgs lenv) $ \rel =>
            if rel
              then do
                normArg0 <- normaliseTypeTerm (substStaticEnv lenv arg)
                let normArg = if isArrShape then shapeSkeleton normArg0 else normArg0
                bindL (partitionCallArgs fc k (subst normArg cod) restArgs lenv) $ \(sArgs, rArgs, retT) =>
                  ok (SAStatic (not isArrShape) normArg :: sArgs, rArgs, retT)
              else bindL (partitionCallArgs fc k (subst ph cod) restArgs lenv) $ \(sArgs, rArgs, retT) =>
                     ok (SARuntime Nothing :: sArgs, rArgs, retT)
        else bindL (isStaticDomain dom) $ \statDom => do
               rel <- isRelevantInType 0 cod
               if statDom || rel
                 then do
                   hasRt <- hasRuntimeArg lenv arg
                   if not hasRt
                     then do
                       domHead <- normaliseHead dom
                       let shouldMask = case domHead of TType _ _ => False; _ => True
                       normArg <- normaliseTypeTerm (substStaticEnv lenv (prepareStatic lenv arg))
                       bindL (partitionCallArgs fc k (subst normArg cod) restArgs lenv) $ \(sArgs, rArgs, retT) =>
                         ok (SAStatic shouldMask normArg :: sArgs, rArgs, retT)
                     else if statDom
                       then let (capTm, caps) = abstractRuntimeLocals fc lenv arg in
                            bindL (partitionCallArgs fc k (subst ph cod) restArgs lenv) $ \(sArgs, rArgs, retT) =>
                              ok (SACap capTm (map snd caps) :: sArgs, map (RtVal . fst) caps ++ rArgs, retT)
                       else bindL (lowerTypeTerm fc dom) $ \domTy => do
                              mShell <- ctorShellForCod fc arg cod
                              bindL (partitionCallArgs fc k (subst (fromMaybe ph mShell) cod) restArgs lenv) $ \(sArgs, rArgs, retT) =>
                                ok (SARuntime mShell :: sArgs, RtExpr arg domTy :: rArgs, retT)
                 else bindL (lowerTypeTerm fc dom) $ \domTy =>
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
