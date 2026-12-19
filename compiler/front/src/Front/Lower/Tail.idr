-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Tail-position TT expression lowering (short-circuit booleans, crash, impossible,
||| let-bindings, beta-reductions, and tail calls).
module Front.Lower.Tail

import Algebra
import Libraries.Data.NatSet
import Libraries.Data.StringMap
import Core.Case.CaseTree
import Core.Context
import Core.Core
import Core.FC
import Core.Name
import Core.Name.Namespace
import Core.Name.Scoped
import Core.TT
import Core.TT.Binder
import Core.TT.Primitive
import Core.TT.Term
import Core.TT.Term.Subst
import Data.List
import Front.Builder
import Front.Diag
import Front.Lower.Audit
import Front.Lower.Call
import Front.Lower.Env
import Front.Lower.Expr
import Front.Lower.FnSig
import Front.Lower.Hooks
import Front.Lower.Hooks.Strings
import Front.Lower.State
import Front.Lower.SumType
import Front.Prims.Hooks
import Front.Prims.Types
import Core.Normalise
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types

%default covering

isVoidTarget : LowerTarget -> LowerM Bool
isVoidTarget tgt = case targetTy tgt of
  TSum sid => bindL (lookupSumInfo sid) $ \mSi => ok (maybe False (isNil . (.ctors)) mSi)
  _        => ok False

isIOType : {auto c : Ref Ctxt Defs} -> ClosedTerm -> Core Bool
isIOType rawTy = do
  ty <- normaliseHead rawTy
  case ty of
    Bind _ _ (Pi _ _ _ dom) _ => do
      d <- normaliseHead dom
      pure $ case d of PrimVal _ (PrT WorldType) => True; _ => False
    _ => case fst (unwindApp ty) of
      Ref _ (TyCon _) tn => pure (classifyTyConName !(toFullNames tn) == Just STIO)
      _                  => pure False

-- Check the original telescope as well as the two physical operands.
-- Neither a closure hidden in a template capture nor an ordinary unary
-- function with the same representation establishes an IO action.
export
sequenceInputs : {auto c : Ref Ctxt Defs} -> ClosedTerm -> List ParamClass -> Core Bool
sequenceInputs ty [PRuntime _ Owned _, PRuntime _ Owned _] = do
  Bind _ _ (Pi _ _ _ dom) _ <- normaliseHead ty | _ => pure False
  isIOType dom
sequenceInputs ty (p :: ps) = do
  Bind loc _ (Pi {}) cod <- normaliseHead ty | _ => pure False
  case p of
    PStatic v => sequenceInputs (subst v cod) ps
    PStaticCap v [] => sequenceInputs (subst v cod) ps
    PErased => sequenceInputs (subst (Erased loc Placeholder) cod) ps
    _ => pure False
sequenceInputs _ [] = pure False

extractIOInnerTy : {auto c : Ref Ctxt Defs} -> ClosedTerm -> Core (Maybe ClosedTerm)
extractIOInnerTy rawTy = do
  ty <- normaliseHead rawTy
  case ty of
    Bind _ _ (Pi _ _ _ dom) cod => do
      d <- normaliseHead dom
      case d of
        PrimVal _ (PrT WorldType) => do
          r <- normaliseHead (subst (Erased EmptyFC Placeholder) cod)
          pure $ case snd (unwindApp r) of (a :: _) => Just a; [] => Nothing
        _ => pure Nothing
    _ => pure $ case snd (unwindApp ty) of (a :: _) => Just a; [] => Nothing

bindActArgTy : {auto c : Ref Ctxt Defs} -> GlobalDef -> List (Term vars) -> LocalEnv vars -> Core (Maybe ClosedTerm)
bindActArgTy gd args lenv = walk (length args) gd.type args
  where
    walk : Nat -> ClosedTerm -> List (Term vars) -> Core (Maybe ClosedTerm)
    walk Z curTy _ = do
      ty <- normaliseHead curTy
      case ty of
        Bind _ _ (Pi _ _ _ dom) _ => extractIOInnerTy dom
        _                         => pure Nothing
    walk (S k) curTy (a :: as) = do
      ty <- normaliseHead curTy
      case ty of
        Bind _ _ (Pi {}) cod => walk k (subst (substStaticEnv lenv a) cod) as
        _                    => pure Nothing
    walk _ _ [] = pure Nothing

varUseCount : Nat -> Term vars -> Nat
varUseCount k (Local _ _ idx _)            = if idx == k then 1 else 0
varUseCount k (App _ f a)                  = varUseCount k f + varUseCount k a
varUseCount k (Bind _ _ (Lam _ _ _ _) sc)  = varUseCount (S k) sc
varUseCount k (Bind _ _ (Let _ _ v _) sc)  = varUseCount k v + varUseCount (S k) sc
varUseCount k (Bind _ _ (PLet _ _ v _) sc) = varUseCount k v + varUseCount (S k) sc
varUseCount k (TDelay _ _ _ a)             = varUseCount k a
varUseCount k (TForce _ _ a)               = varUseCount k a
varUseCount k (As _ _ _ p)                 = varUseCount k p
varUseCount k (Erased _ (Dotted t))        = varUseCount k t
varUseCount _ _                            = 0

-- IO formation is strict. Only a literal continuation can be formed
-- after the first action, since forming it evaluates no user code.
data Literal : (0 expr : Term vs) -> Type where
  FunctionValue : Literal (Bind hereFC x (Lam bloc q p ty) lambdaScope)
  AsValue : (0 prf : Literal stripped) -> Literal (As hereFC side alias stripped)
  DottedValue : (0 prf : Literal stripped) -> Literal (Erased hereFC (Dotted stripped))

data FormationOrder : (0 expr : Term vs) -> Type where
  Fuse : (0 ready : Literal expr) -> FormationOrder expr
  FormFirst : FormationOrder expr

total
formationOrder : (expr : Term vs) -> FormationOrder expr
formationOrder (Bind _ _ (Lam {}) _) = Fuse FunctionValue
formationOrder (As _ _ _ p) = case formationOrder p of
  Fuse prf => Fuse (AsValue prf)
  FormFirst => FormFirst
formationOrder (Erased _ (Dotted t)) = case formationOrder t of
  Fuse prf => Fuse (DottedValue prf)
  FormFirst => FormFirst
formationOrder _ = FormFirst

total
0 applicationFormsFirst : (fc : FC) -> (fn, x : Term vs) ->
                          formationOrder (App fc fn x) = FormFirst
applicationFormsFirst _ _ _ = Refl

total
isLamVal : Term vars -> Bool
isLamVal tm = case formationOrder tm of
  Fuse _ => True
  FormFirst => False

-- A method can forward two erased types and two strict operands to bind.
-- Its display name does not establish that identity.
total
bindLayout : ClosedTerm -> Bool
bindLayout (Bind _ _ (Pi _ m _ _) (Bind _ _ (Pi _ n _ _)
             (Bind _ _ (Pi _ x _ _) (Bind _ _ (Pi _ y _ _) _)))) =
  isErased m && isErased n && not (isErased x || isErased y)
bindLayout _ = False

data Binding : Type where
  BoundTo : (decl : GlobalDef) -> (0 exact : bindLayout decl.type = True) -> Binding

binding : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
          Name -> Core (Maybe Binding)
binding name = do
  defs <- get Ctxt
  Just decl <- lookupCtxtExact name defs.gamma | _ => pure Nothing
  Just actual <- pure (license decl) | Nothing => pure Nothing
  True <- primitive name decl | False => forwarded decl
  pure (Just actual)
  where
    license : (decl : GlobalDef) -> Maybe Binding
    license decl with (bindLayout decl.type) proof p
      _ | True = Just (BoundTo decl p)
      _ | False = Nothing

    primitive : Name -> GlobalDef -> Core Bool
    primitive n decl = do
      let NS ns (UN (Basic _)) = n | _ => pure False
      let [_] = unsafeUnfoldNamespace ns | _ => pure False
      Just (FnControl CtrlIOBind) <- pure (classifyKnownFn n) | _ => pure False
      let MkFC (PhysicalIdrSrc source) _ _ = decl.location | _ => pure False
      st <- get LSt
      pure (nsAsModuleIdent ns == source && not (isUserFC st.userMods decl.location)
            && !(toFullNames decl.fullname) == n)

    forwarded : GlobalDef -> Core (Maybe Binding)
    forwarded decl = do
      let PMDef _ [_, _, _, _] body = decl.definition | _ => pure Nothing
      walkTree body $ \leaf, tree => case tree of
        STerm _ rhs => do
          let (Ref _ Func bind, [Local _ _ 0 _, Local _ _ 1 _, Local _ _ 2 _, Local _ _ 3 _]) =
                unwindApp !(leafTerm leaf rhs) | _ => pure Nothing
          defs <- get Ctxt
          full <- toFullNames bind
          Just target <- lookupCtxtExact full defs.gamma | _ => pure Nothing
          True <- primitive full target | False => pure Nothing
          pure (license target)
        _ => pure Nothing

-- `directIOHead` is shared from `Front.Lower.Call`.

||| Syntactic values whose evaluation to an action/closure value cannot crash,
||| diverge, or perform side effects. Non-value IO-building expressions (such as
||| `let act = buildAction x in body`) MUST evaluate eagerly before returning
||| the action value and are never deferred.
isSyntacticValue : {auto c : Ref Ctxt Defs} -> Term vars -> Core Bool
isSyntacticValue (Bind _ _ (Lam {}) _)  = pure True
isSyntacticValue (TDelay {})            = pure True
isSyntacticValue (Local {})             = pure True
isSyntacticValue (PrimVal {})           = pure True
isSyntacticValue (TType {})             = pure True
isSyntacticValue (Erased _ Placeholder) = pure True
isSyntacticValue (Erased _ (Dotted t))  = isSyntacticValue t
isSyntacticValue (As _ _ _ p)           = isSyntacticValue p
isSyntacticValue (App _ (App _ (Ref _ (DataCon _ _) dn) _) fnTm) = do
  fullD <- toFullNames dn
  if classifyDataCon fullD == Just DCMkIO then isSyntacticValue fnTm else pure False
isSyntacticValue _                      = pure False

deferBindLet : LowerCallbacks -> FC -> LocalEnv vars -> RigCount -> Term vars -> Term vars ->
               Term (x :: vars) -> FnBuilder -> LowerM (LocalVal, FnBuilder)
deferBindLet cb fc lenv rig val ty sc b0 =
  if isErased rig then ok (VStatic (substStaticEnv lenv val), b0)
  else if not (isLinear rig) && not (NatSet.elem 0 (liveFreeIndicesSet 0 sc))
    then do
      isInert <- inertValue lenv val
      if isInert
        then ok (VStatic (substStaticEnv lenv val), b0)
        else bindLocalArg cb fc lenv rig val ty b0
    else do
      synVal <- isSyntacticValue val
      if not synVal || varUseCount 0 sc > 1
        then bindLocalArg cb fc lenv rig val ty b0
        else do
          ioTy <- if isLamVal val then pure True else isIOType (substStaticEnv lenv ty)
          if ioTy
            then do
              prepVal <- prepareStatic lenv val
              let (cTm, caps) = abstractRuntimeLocals fc lenv prepVal
              ok (VStaticCap cTm caps, b0)
            else bindLocalArg cb fc lenv rig val ty b0

unwrapDelayedArg : Term vars -> Maybe (Term vars)
unwrapDelayedArg (TDelay _ _ _ inner)  = Just inner
unwrapDelayedArg (As _ _ _ p)          = unwrapDelayedArg p
unwrapDelayedArg (Erased _ (Dotted t)) = unwrapDelayedArg t
unwrapDelayedArg tm                    = unwrapDelayedLet tm

isTrivialLazy : Term vars -> Bool
isTrivialLazy (Local {})             = True
isTrivialLazy (Erased _ Placeholder) = True
isTrivialLazy (As _ _ _ p)           = isTrivialLazy p
isTrivialLazy (Erased _ (Dotted t))  = isTrivialLazy t
isTrivialLazy _                      = False

data LazyBranch : Scope -> Type where
  LBDelayed : Term vars -> LazyBranch vars
  LBEager   : UOpId -> Maybe ClosHandle -> LazyBranch vars

data ExecMode = ExecVal | ExecTail | ExecSubTail

ExecOut : ExecMode -> Type
ExecOut ExecVal     = (UOpId, FnBuilder)
ExecOut ExecTail    = RegionEnd
ExecOut ExecSubTail = RegionEnd

mutual
  finishExec : (m : ExecMode) -> (UOpId, FnBuilder) -> ExecOut m
  finishExec ExecVal     r      = r
  finishExec ExecTail    (u, b) = (YieldValue u, b)
  finishExec ExecSubTail (u, b) = (YieldValue u, b)

  finishNamedCall : (m : ExecMode) -> FC -> FnInfo -> List UOpId -> Ty -> FnBuilder -> LowerM (ExecOut m)
  finishNamedCall ExecTail callFc fnInfo aUids expRet b1 =
    if fnInfo.retTy == expRet
      then ok (TailTo fnInfo aUids, b1)
      else bindL (pure (emitCall (fcToLoc callFc) fnInfo aUids b1)) $ \(rUid, b2) =>
           map (finishExec ExecTail) <$> coerceUnionVal callFc rUid fnInfo.retTy expRet b2
  finishNamedCall ExecSubTail callFc fnInfo aUids expRet b1 =
    bindL (pure (emitCall (fcToLoc callFc) fnInfo aUids b1)) $ \(rUid, b2) =>
    map (finishExec ExecSubTail) <$> coerceUnionVal callFc rUid fnInfo.retTy expRet b2
  finishNamedCall ExecVal callFc fnInfo aUids expRet b1 =
    bindL (pure (emitCall (fcToLoc callFc) fnInfo aUids b1)) $ \(rUid, b2) =>
    coerceUnionVal callFc rUid fnInfo.retTy expRet b2

  prepLazyBranch : LowerCallbacks -> FC -> LocalEnv vars -> Term vars -> LowerTarget ->
                   FnBuilder -> LowerM (LazyBranch vars, FnBuilder)
  prepLazyBranch cb fc lenv tm tgt b0 =
    case unwrapDelayedArg tm of
      Just inner => ok (LBDelayed inner, b0)
      Nothing =>
        if isTrivialLazy tm then ok (LBDelayed (TForce fc LLazy tm), b0)
        else case tgt of
          TargetIOReturn innerTy =>
            bindL (ensureClosHandle (RuntimeBinder TUnit Owned) innerTy) $ \h =>
            bindL (cb.cbLowerExpr fc lenv tm (TMemo (TClosure h.closId)) b0) $ \(mUid, b1) =>
              ok (LBEager mUid (Just h), b1)
          TargetSubIOReturn innerTy =>
            bindL (ensureClosHandle (RuntimeBinder TUnit Owned) innerTy) $ \h =>
            bindL (cb.cbLowerExpr fc lenv tm (TMemo (TClosure h.closId)) b0) $ \(mUid, b1) =>
              ok (LBEager mUid (Just h), b1)
          _ =>
            let elemTy = targetTy tgt in
            bindL (cb.cbLowerExpr fc lenv tm (TMemo elemTy) b0) $ \(mUid, b1) =>
              ok (LBEager mUid Nothing, b1)

  runLazyBranch : LowerCallbacks -> FC -> LocalEnv vars -> LazyBranch vars -> LowerTarget ->
                  FnBuilder -> LowerM RegionEnd
  runLazyBranch cb fc lenv (LBDelayed body) tgt b0 = lowerTail cb fc lenv body tgt b0
  runLazyBranch _ fc _ (LBEager mUid mIoH) tgt b0 = do
    st <- get LSt
    Right (fUid, _, b1) <- pure (emitMemoForce (crashLoc st fc) mUid b0) | Left err => failE err
    case mIoH of
      Just h =>
        let (wU, b2) = emitConst CUnit b1
        in bindL (emitApplyHandleM fc h fUid [wU] b2) $ \(resU, b3) =>
             ok (YieldValue resU, b3)
      Nothing => ok (YieldValue fUid, b1)

  lowerExecFallback : (m : ExecMode) -> LowerCallbacks -> FC -> LocalEnv vars -> Term vars -> Ty -> FnBuilder ->
                      LowerM (ExecOut m)
  lowerExecFallback m cb fc lenv tm innerTy b0 =
    bindL (ensureClosHandle (RuntimeBinder TUnit Owned) innerTy) $ \h =>
    bindL (cb.cbLowerExpr fc lenv tm (TClosure h.closId) b0) $ \(actU, b1) =>
      let (wU, b2) = emitConst CUnit b1
      in map (finishExec m) <$> emitApplyHandleM fc h actU [wU] b2

  lowerExecPure : (m : ExecMode) -> LowerCallbacks -> FC -> LocalEnv vars -> Term vars -> Ty -> FnBuilder ->
                  LowerM (ExecOut m)
  lowerExecPure ExecVal     cb fc lenv tm ty b0 = cb.cbLowerExpr fc lenv tm ty b0
  lowerExecPure ExecTail    cb fc lenv tm ty b0 = lowerTail cb fc lenv tm (TargetReturn ty) b0
  lowerExecPure ExecSubTail cb fc lenv tm ty b0 = lowerTail cb fc lenv tm (TargetSubReturn ty) b0

  lowerCrashTail : LowerCallbacks -> FC -> LocalEnv vars -> List (Term vars) -> FnBuilder ->
                   LowerM RegionEnd
  lowerCrashTail cb callFc lenv args b0 = case reverse args of
    (msgTm :: _) => bindL (lowerExpr cb callFc lenv msgTm TStr b0) $ \(mUid, b1) =>
                      ok (CrashMessage (fcToLoc callFc) mUid, b1)
    []           => ok (CrashAt CrashUserMessage (fcToLoc callFc), b0)

  lowerExecMode : (m : ExecMode) -> LowerCallbacks -> FC -> LocalEnv vars -> Term vars -> Ty -> FnBuilder ->
                  LowerM (ExecOut m)
  lowerExecMode m cb fc lenv (Bind _ _ (Let _ rig val ty) sc) innerTy b0 =
    bindL (deferBindLet cb fc lenv rig val ty sc b0) $ \(lv, b1) => lowerExecMode m cb fc (LCons lv lenv) sc innerTy b1
  lowerExecMode m cb fc lenv (Bind _ _ (PLet _ rig val ty) sc) innerTy b0 =
    bindL (deferBindLet cb fc lenv rig val ty sc b0) $ \(lv, b1) => lowerExecMode m cb fc (LCons lv lenv) sc innerTy b1
  lowerExecMode m cb fc lenv (Bind _ _ (Lam {}) sc) innerTy b0 =
    let (wU, b1) = emitConst CUnit b0 in lowerExecPure m cb fc (LCons (VRuntime wU TUnit) lenv) sc innerTy b1
  lowerExecMode m cb fc lenv (TForce _ _ (TDelay _ _ _ inner)) innerTy b0 =
    lowerExecMode m cb fc lenv inner innerTy b0
  lowerExecMode m cb fc lenv (As _ _ _ p) innerTy b0 = lowerExecMode m cb fc lenv p innerTy b0
  lowerExecMode m cb fc lenv (Erased _ (Dotted t)) innerTy b0 = lowerExecMode m cb fc lenv t innerTy b0
  lowerExecMode ExecTail _ fc _ (Erased _ Impossible) _ b0 = do
    st <- get LSt; ok (CrashAt CrashPremiseFalse (crashLoc st fc), b0)
  lowerExecMode ExecSubTail _ fc _ (Erased _ Impossible) _ b0 = do
    st <- get LSt; ok (CrashAt CrashPremiseFalse (crashLoc st fc), b0)
  lowerExecMode m cb fc lenv tm innerTy b0 = case unwindApp tm of
    (Bind _ _ (Lam _ rig _ domTy) sc, a :: as) =>
      let restTm = foldl (\acc, x => App fc acc x) sc (map weaken as) in
      bindL (deferBindLet cb fc lenv rig a domTy restTm b0) $ \(lv, b1) => lowerExecMode m cb fc (LCons lv lenv) restTm innerTy b1
    (Local _ _ idx p, args) => case lookupLocal idx lenv p of
      VStatic sTm =>
        let (h, hArgs) = unwindApp sTm in
        lowerExecMode m cb fc lenv (foldl (\acc, a => App fc acc a) (weakenClosed lenv h) (map (weakenClosed lenv) hArgs ++ args)) innerTy b0
      VStaticCap capTm capVals =>
        peelCapLams lenv (weakenClosed lenv capTm) capVals args $ \extEnv, bodyTm, wArgs =>
          lowerExecMode m cb fc extEnv (foldl (\acc, a => App fc acc a) bodyTm wArgs) innerTy b0
      _ => lowerExecFallback m cb fc lenv tm innerTy b0
    (Ref _ (DataCon _ _) dn, [_, fnTm]) => do
      fullD <- toFullNames dn
      if classifyDataCon fullD == Just DCMkIO then lowerExecMode m cb fc lenv fnTm innerTy b0
        else lowerExecFallback m cb fc lenv tm innerTy b0
    (Ref rfc Func fn, args) => do
      st0 <- get LSt; fullN <- toFullNames fn
      let callFc = pickCallFc st0 fc rfc
      case classifyKnownFn fullN of
        Just (FnControl ctrl) => case (ctrl, args) of
          (CtrlFromPrim, [_, fnTm])      => lowerExecMode m cb callFc lenv fnTm innerTy b0
          (CtrlToPrim, [_, fnTm])        => lowerExecMode m cb callFc lenv fnTm innerTy b0
          (CtrlIOPure, [_, xTm])         => lowerExecPure m cb callFc lenv xTm innerTy b0
          (CtrlIOBind, [t0, t1, act, k]) => doBind callFc fullN [t0, t1] act k fallback
          (CtrlIOMap, [t0, t1, fTm, actTm]) => case formationOrder fTm of
            FormFirst => fallback
            Fuse ready => doMap callFc fullN [t0, t1] actTm fTm ready
          (CtrlIfThenElse, [_, c, t, f]) => execIf callFc c t f
          (CtrlIfThenElse, [c, t, f])    => execIf callFc c t f
          _ => fallback
        Just (FnHook hook) =>
          if isDirectPrimIOHook hook
            then map (finishExec m) <$> lowerExternalHook cb callFc hook fullN (args ++ [PrimVal callFc WorldVal]) lenv innerTy b0
            else fallback
        Just (FnDecEq _) => fallback
        Just FnCoercion => fallback
        Just FnAssertion => fallback
        Just FnUnsafePerformIO => fallback
        Nothing => do
          defs <- get Ctxt
          Just gdef <- lookupCtxtExact fullN defs.gamma | Nothing => fallback
          case gdef.definition of
            Builtin Crash => case m of
              ExecTail    => lowerCrashTail cb callFc lenv args b0
              ExecSubTail => lowerCrashTail cb callFc lenv args b0
              ExecVal     => fallback
            ExternDef ar => do
              -- Supply the action's World only for a bare PrimIO value.
              let actuals = if ar == S (length args) then args ++ [PrimVal callFc WorldVal] else args
              map (finishExec m) <$> lowerRust cb callFc gdef actuals lenv innerTy b0
            ForeignDef _ cs => map (finishExec m) <$> lowerForeign cb callFc fullN cs gdef.type
                                  (args ++ [PrimVal callFc WorldVal]) lenv innerTy b0
            PMDef _ pmArgs _ =>
              let ar = length pmArgs in
              if length args == ar then do
                if isJust !(checkUntrustedPremise fullN gdef args lenv) then fallback
                  else bindL (partitionCallArgs {target=Just gdef} callFc ar gdef.type args lenv) $ \(sArgs, rtTerms, retT) =>
                       if !(isIOType retT)
                         then bindL (cb.cbEnsureFnIO callFc fullN sArgs lenv args) $ \fnInfo =>
                              execute callFc fnInfo rtTerms
                         else fallback
              else if S (length args) == ar then
                lowerExecPure m cb callFc lenv (App callFc tm (PrimVal callFc WorldVal)) innerTy b0
              else if length args > ar then
                let (callArgs, extraArgs) = splitAt ar args in
                bindL (partitionCallArgs callFc ar gdef.type callArgs lenv) $ \(_, rtTerms, _) =>
                  case !(tryUnfoldStaticApp gdef rtTerms callArgs lenv) of
                    Just unfolded =>
                      let ordinary = lowerExecMode m cb callFc lenv (foldl (\acc, a => App callFc acc a) (weakenClosed lenv unfolded) extraArgs) innerTy b0 in
                      case (extraArgs, directIOHead unfolded) of
                        ([act, k], Just (n, b, a)) =>
                          doBind callFc !(toFullNames n) [weakenClosed lenv b, weakenClosed lenv a] act k ordinary
                        _ => ordinary
                    Nothing       => fallback
              else fallback
            _ => fallback
    _ => fallback
    where
      fallback : Core (Either FrontErr (ExecOut m))
      fallback = lowerExecFallback m cb fc lenv tm innerTy b0

      execIf : FC -> Term vars -> Term vars -> Term vars -> Core (Either FrontErr (ExecOut m))
      execIf ifc c t f = case m of
        ExecTail    => lowerIfThenElse cb ifc c t f lenv (TargetIOReturn innerTy) b0
        ExecSubTail => lowerIfThenElse cb ifc c t f lenv (TargetSubIOReturn innerTy) b0
        ExecVal     => fallback

      runActWithArg : FC -> GlobalDef -> List (Term vars) -> Term vars ->
                      (UOpId -> Ty -> FnBuilder -> Core (Either FrontErr (ExecOut m))) -> Core (Either FrontErr (ExecOut m))
      runActWithArg bfc gd preArgs actTm k = do
        Just aClosed <- bindActArgTy gd preArgs lenv | Nothing => fallback
        bindL (lowerTypeTerm bfc aClosed) $ \aTy =>
          bindL (lowerExecMode ExecVal cb bfc lenv actTm aTy b0) $ \(xUid, b1) => k xUid aTy b1

      -- A bare primitive action is fresh. A named or previously shared
      -- thunk still needs its ordinary application and memo protocol.
      execute : FC -> FnInfo -> List RtArg ->
                Core (Either FrontErr (ExecOut m))
      execute loc info actuals = do
        let ordinary = bindL (lowerRtArgList cb loc actuals b0) $ \(ids, b1) =>
                          finishNamedCall m loc info ids innerTy b1
        case (actuals, info.paramTys) of
          ([RtExpr env action ty], [(expected, _)]) => do
            let (Ref _ Func n, supplied) = unwindApp action | _ => ordinary
            True <- pure (ty == expected && info.retTy == innerTy) | _ => ordinary
            st <- get LSt
            Just RunAction <- pure (StringMap.lookup info.mangledName st.actionFlows) | _ => ordinary
            name <- toFullNames n
            Just (FnHook hook) <- pure (classifyKnownFn name) | _ => ordinary
            True <- pure (isDirectPrimIOHook hook) | _ => ordinary
            True <- primitiveAction name (length supplied) | _ => ordinary
            lowerExecMode m cb loc env action innerTy b0
          ([RtExpr env action a, RtExpr scope (TDelay _ _ ty next) b], [(lhs, Owned), (rhs, Owned)]) => do
            True <- pure (a == lhs && b == rhs && info.retTy == innerTy) | _ => ordinary
            st <- get LSt
            Just RunThen <- pure (StringMap.lookup info.mangledName st.actionFlows) | _ => ordinary
            True <- isIOType (substStaticEnv scope ty) | _ => ordinary
            bindL (lowerExecMode ExecVal cb loc env action TUnit b0) $ \(_,b1) =>
              lowerExecMode m cb loc scope next innerTy b1
          _ => ordinary

      doMap : FC -> Name -> List (Term vars) -> Term vars -> (fTm : Term vars) ->
              (0 ready : Literal fTm) -> Core (Either FrontErr (ExecOut m))
      doMap bfc fnN tyArgs actTm fTm _ = do
        defs <- get Ctxt
        Just gd <- lookupCtxtExact fnN defs.gamma | Nothing => fallback
        runActWithArg bfc gd (tyArgs ++ [fTm]) actTm $ \xUid, aTy, b1 =>
          let env' = LCons {x = MN (known Kx) 0} (VRuntime xUid aTy) lenv
          in lowerExecPure m cb bfc env' (App bfc (weaken fTm) (Local bfc Nothing 0 First)) innerTy b1

      doBind : FC -> Name -> List (Term vars) -> Term vars -> (kTm : Term vars) ->
               Core (Either FrontErr (ExecOut m)) -> Core (Either FrontErr (ExecOut m))
      doBind bfc fnN tyArgs actTm kTm ordinary = do
        let Fuse ready = formationOrder kTm | _ => ordinary
        Just (BoundTo gd _) <- binding fnN | _ => ordinary
        runActWithArg bfc gd tyArgs actTm $ \xUid, aTy, b1 =>
            let env' = LCons {x = MN (known Kx) 0} (VRuntime xUid aTy) lenv
            in lowerExecMode m cb bfc env' (App bfc (weaken kTm) (Local bfc Nothing 0 First)) innerTy b1

  public export
  lowerExecIO : LowerCallbacks -> FC -> LocalEnv vars -> Term vars -> Ty -> FnBuilder -> LowerM (UOpId, FnBuilder)
  lowerExecIO = lowerExecMode ExecVal

  lowerShortCircuitBool : LowerCallbacks -> FC -> Bool -> Term vars -> Term vars -> LocalEnv vars ->
                          LowerTarget -> FnBuilder -> LowerM RegionEnd
  lowerShortCircuitBool cb fc isAnd lhsTm rhsTm lenv tgt b0 =
    bindL (lowerExpr cb fc lenv lhsTm TBool b0) $ \(lUid, b1) =>
    bindL (prepLazyBranch cb fc lenv rhsTm tgt b1) $ \(rhsBr, b1a) =>
    let (shortVal, b3) = emitConst (CBool (not isAnd)) (enterArm b1a) in
    bindL (finishSubRegionM (YieldValue shortVal, b3)) $ \(shortArm, b4) =>
    bindL (runLazyBranch cb fc lenv rhsBr tgt (enterArm b4)) $ \rhsEnd =>
    bindL (finishSubRegionM rhsEnd) $ \(rhsArm, b7) =>
      let (tArm, fArm) = if isAnd then (rhsArm, shortArm) else (shortArm, rhsArm)
      in ok (BranchOn lUid [(1, tArm)] fArm, b7)

  lowerIfThenElse : LowerCallbacks -> FC -> Term vars -> Term vars -> Term vars -> LocalEnv vars ->
                    LowerTarget -> FnBuilder -> LowerM RegionEnd
  lowerIfThenElse cb fc condTm tTm fTm lenv tgt b0 =
    bindL (lowerExpr cb fc lenv condTm TBool b0) $ \(cUid, b1) =>
    bindL (prepLazyBranch cb fc lenv tTm tgt b1) $ \(tBr, b1a) =>
    bindL (prepLazyBranch cb fc lenv fTm tgt b1a) $ \(fBr, b1b) =>
    let b2 = enterArm b1b in
      bindL (runLazyBranch cb fc lenv tBr tgt b2) $ \trueEnd =>
      bindL (finishSubRegionM trueEnd) $ \(tArm, b4) =>
      let b5 = enterArm b4 in
        bindL (runLazyBranch cb fc lenv fBr tgt b5) $ \falseEnd =>
        bindL (finishSubRegionM falseEnd) $ \(fArm, b7) =>
        ok (BranchOn cUid [(1, tArm)] fArm, b7)

  public export
  lowerTail : LowerCallbacks -> FC -> LocalEnv vars -> Term vars -> LowerTarget ->
              FnBuilder -> LowerM RegionEnd
  lowerTail cb fc lenv tm (TargetIOReturn innerTy) b0 =
    lowerExecMode ExecTail cb fc lenv tm innerTy b0
  lowerTail cb fc lenv tm (TargetSubIOReturn innerTy) b0 =
    lowerExecMode ExecSubTail cb fc lenv tm innerTy b0
  lowerTail cb fc lenv (Bind _ _ (Let _ rig val ty) sc) tgt b0 =
    bindL (bindLetArg cb fc lenv rig val ty sc b0) $ \(lv, b1) =>
      lowerTail cb fc (LCons lv lenv) sc tgt b1
  lowerTail cb fc lenv (Bind _ _ (PLet _ rig val ty) sc) tgt b0 =
    bindL (bindLetArg cb fc lenv rig val ty sc b0) $ \(lv, b1) =>
      lowerTail cb fc (LCons lv lenv) sc tgt b1
  lowerTail _ fc _ (Erased _ Impossible) _ b0 = do
    st <- get LSt
    ok (CrashAt CrashPremiseFalse (crashLoc st fc), b0)
  lowerTail cb fc lenv tm tgt b0 = case unwindApp tm of
    (Bind _ _ (Lam _ rig _ domTy) sc, a :: as) =>
      let restTm = foldl (\acc, x => App fc acc x) sc (map weaken as) in
      bindL (bindLocalArg cb fc lenv rig a domTy b0) $ \(lv, b1) =>
        lowerTail cb fc (LCons lv lenv) restTm tgt b1
    (Local _ _ idx p, args) => case lookupLocal idx lenv p of
      VStaticCap capTm capVals =>
        peelCapLams lenv (weakenClosed lenv capTm) capVals args $ \extEnv, bodyTm, wArgs =>
          lowerTail cb fc extEnv (foldl (\acc, a => App fc acc a) bodyTm wArgs) tgt b0
      _ => fallbackExpr
    (Ref rfc Func fn, args) => do
      st0 <- get LSt; fullN <- toFullNames fn
      let callFc = pickCallFc st0 fc rfc
      case classifyKnownFn fullN of
        Just (FnControl CtrlAnd)        => case args of [a, b]       => lowerShortCircuitBool cb callFc True a b lenv tgt b0; _ => fallbackExpr
        Just (FnControl CtrlOr)         => case args of [a, b]       => lowerShortCircuitBool cb callFc False a b lenv tgt b0; _ => fallbackExpr
        Just (FnControl CtrlIfThenElse) => case args of [_, c, t, f] => lowerIfThenElse cb callFc c t f lenv tgt b0
                                                        [c, t, f]    => lowerIfThenElse cb callFc c t f lenv tgt b0; _ => fallbackExpr
        Just (FnControl CtrlToPrim) => case (args, tgt) of
          ([tyTm, act, wTm], TargetReturn retTy) =>
            bindL (lowerTypeTerm callFc (substStaticEnv lenv tyTm)) $ \aTy =>
              if aTy == retTy
                then bindL (lowerExpr cb callFc lenv wTm TUnit b0) $ \(_, b1) =>
                       lowerExecMode ExecTail cb callFc lenv act retTy b1
                else fallbackExpr
          ([tyTm, act, wTm], TargetSubReturn retTy) =>
            bindL (lowerTypeTerm callFc (substStaticEnv lenv tyTm)) $ \aTy =>
              if aTy == retTy
                then bindL (lowerExpr cb callFc lenv wTm TUnit b0) $ \(_, b1) =>
                       lowerExecMode ExecSubTail cb callFc lenv act retTy b1
                else fallbackExpr
          _ => fallbackExpr
        Just FnCoercion                 => checkVoidEscape callFc
        Just FnAssertion                => fallbackExpr
        Just FnUnsafePerformIO          => fallbackExpr
        Just (FnHook _)                 => fallbackExpr
        Just (FnDecEq _)                => fallbackExpr
        _ => do
          defs <- get Ctxt
          Just gdef <- lookupCtxtExact fullN defs.gamma | Nothing => fallbackExpr
          case gdef.definition of
            Builtin Crash     => lowerCrashTail cb callFc lenv args b0
            Builtin BelieveMe => checkVoidEscape callFc
            PMDef _ pmArgs _  => handlePmDef callFc fullN gdef pmArgs args
            _                 => fallbackExpr
    _ => fallbackExpr
    where
      fallbackExpr : Core (Either FrontErr RegionEnd)
      fallbackExpr =
        bindL (lowerExpr cb fc lenv tm (targetTy tgt) b0) $ \(vUid, b1) =>
          ok (YieldValue vUid, b1)

      checkVoidEscape : FC -> Core (Either FrontErr RegionEnd)
      checkVoidEscape callFc = do
        st <- get LSt
        if isUserSite st.userMods st.activeFn.inUserCode callFc
          then fallbackExpr
          else bindL (isVoidTarget tgt) $ \isVoid =>
               if isVoid then
                 bindL (lowerExpr cb callFc lenv tm TUnit b0) $ \(_, paid) =>
                   ok (CrashAt CrashPremiseFalse (fcToLoc callFc), paid)
               else fallbackExpr

      handlePmDef : FC -> Name -> GlobalDef -> Scope -> List (Term vars) ->
                    Core (Either FrontErr RegionEnd)
      handlePmDef callFc fullN gdef pmArgs args =
        let ar = length pmArgs in
        if length args > ar
          then
            let (callArgs, extraArgs) = splitAt ar args in
            bindL (partitionCallArgs callFc ar gdef.type callArgs lenv) $ \(_, rtTerms, _) =>
              case !(tryUnfoldStaticApp gdef rtTerms callArgs lenv) of
                Just unfolded => lowerTail cb callFc lenv (foldl (\acc, a => App callFc acc a) (weakenClosed lenv unfolded) extraArgs) tgt b0
                Nothing       => fallbackExpr
          else case tgt of
            TargetReturn retTy =>
              if length args == ar
                then do
                  untrustedRw <- isJust <$> checkUntrustedPremise fullN gdef args lenv
                  if untrustedRw
                    then fallbackExpr
                    else case !(formedClosure retTy lenv tm) of
                      Just value => lowerTail cb callFc LNil value tgt b0
                      Nothing => bindL (partitionCallArgs {target=Just gdef} callFc ar gdef.type args lenv) $ \(sArgs, rtTerms, _) =>
                        bindL (cb.cbEnsureFn callFc fullN sArgs lenv args) $ \fnInfo =>
                        bindL (lowerRtArgList cb callFc rtTerms b0) $ \(aUids, b1) => do
                          marked <- noteTransport gdef args lenv b1
                          finishNamedCall ExecTail callFc fnInfo aUids retTy marked
                else fallbackExpr
            _ => fallbackExpr
