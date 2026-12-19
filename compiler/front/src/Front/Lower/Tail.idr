-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Tail-position TT expression lowering (short-circuit booleans, crash, impossible,
||| let-bindings, beta-reductions, and tail calls).
module Front.Lower.Tail

import Algebra
import Libraries.Data.IntMap
import Libraries.Data.NameMap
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

isIOType : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} -> ClosedTerm -> Core Bool
isIOType rawTy = do
  ty <- normaliseHead rawTy
  case ty of
    Bind _ _ (Pi _ _ _ dom) _ => do
      d <- normaliseHead dom
      pure $ case d of PrimVal _ (PrT WorldType) => True; _ => False
    _ => case fst (unwindApp ty) of
      Ref _ (TyCon _) tn => do
        fullT <- toFullNames tn
        if classifyTyConName fullT == Just STIO
          then pure True
          else isJust <$> lookupIONewtypeTy fullT
      _ => pure False

-- Check the original telescope as well as the two physical operands.
-- Neither a closure hidden in a template capture nor an ordinary unary
-- function with the same representation establishes an IO action.
export
sequenceInputs : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} -> ClosedTerm -> List ParamClass -> Core Bool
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

extractIOInnerTy : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} -> ClosedTerm -> Core (Maybe ClosedTerm)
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
    _ => case unwindApp ty of
      (Ref _ (TyCon _) tn, args) => do
        fullT <- toFullNames tn
        case !(lookupIONewtypeTy fullT) of
          Just spec => case !(instantiateIONewtypeField spec args) of
            Just fieldTy => extractIOInnerTy fieldTy
            Nothing      => pure Nothing
          Nothing => pure $ case args of (a :: _) => Just a; [] => Nothing
      (_, args) => pure $ case args of (a :: _) => Just a; [] => Nothing

bindActArgTy : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
               GlobalDef -> List (Term vars) -> LocalEnv vars -> Core (Maybe ClosedTerm)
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
          let (Ref _ Func bind, args) = unwindApp !(leafTerm leaf rhs) | _ => pure Nothing
          True <- pure (case args of
            [Local _ _ 0 _, Local _ _ 1 _, Local _ _ 2 _, Local _ _ 3 _] => True
            [Local _ _ 1 _, Local _ _ 0 _, Local _ _ 2 _, Local _ _ 3 _] => True
            _ => False) | False => pure Nothing
          defs <- get Ctxt
          full <- toFullNames bind
          Just target <- lookupCtxtExact full defs.gamma | _ => pure Nothing
          True <- primitive full target | False => pure Nothing
          pure (license target)
        _ => pure Nothing

-- `directIOHead` is shared from `Front.Lower.Call`.

hasRuntimePi : {0 vs : Scope} -> Term vs -> Bool
hasRuntimePi (Bind _ _ (Pi _ rig _ _) cod) = not (isErased rig) || hasRuntimePi cod
hasRuntimePi _ = False

||| Syntactic values whose evaluation to an action/closure value cannot crash,
||| diverge, or perform side effects. Non-value IO-building expressions (such as
||| `let act = buildAction x in body`) MUST evaluate eagerly before returning
||| the action value and are never deferred.
isSyntacticValue : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} -> Term vars -> Core Bool
isSyntacticValue (Bind _ _ (Lam {}) _)  = pure True
isSyntacticValue (TDelay {})            = pure True
isSyntacticValue (Local {})             = pure True
isSyntacticValue (PrimVal {})           = pure True
isSyntacticValue (TType {})             = pure True
isSyntacticValue (Erased _ Placeholder) = pure True
isSyntacticValue (Erased _ (Dotted t))  = isSyntacticValue t
isSyntacticValue (As _ _ _ p)           = isSyntacticValue p
isSyntacticValue (Ref _ Func fn) = do
  defs <- get Ctxt
  Just gd <- lookupCtxtExact fn defs.gamma | Nothing => pure False
  pure $ case gd.definition of
    PMDef _ (_ :: _) _ => hasRuntimePi gd.type
    _ => False
isSyntacticValue tm@(App {}) = case unwindApp tm of
  (Ref _ (DataCon _ _) dn, args) => do
    fullD <- toFullNames dn
    case (classifyDataCon fullD, args) of
      (Just DCMkIO, [_, fnTm]) => isSyntacticValue fnTm
      _ => case !(lookupIONewtypeCon fullD) of
        Just spec =>
          if length args == S spec.numParams
            then maybe (pure False) isSyntacticValue (getAt spec.numParams args)
            else pure False
        Nothing => pure False
  (Ref _ Func fn, args) => do
    fullN <- toFullNames fn
    case classifyKnownFn fullN of
      Just (FnControl CtrlFromPrim) => case args of [_, fnTm] => isSyntacticValue fnTm; _ => pure False
      Just (FnControl CtrlToPrim)   => case args of [_, fnTm] => isSyntacticValue fnTm; _ => pure False
      _ => case !(lookupIOUnwrapFn fullN) of
        Just (uAr, argIdx) =>
          if length args == uAr
            then maybe (pure False) isSyntacticValue (getAt argIdx args)
            else pure False
        Nothing => pure False
  _ => pure False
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
          ioTy <- if isLamVal val then pure True
                  else case val of
                    TDelay _ (MkDelaying _ ByElaborator) innerTy _ => isIOType (substStaticEnv lenv innerTy)
                    _ => isIOType (substStaticEnv lenv ty)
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

trailingArgsInert : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                    Nat -> Nat -> ClosedTerm -> List (Term vars) -> Core Bool
trailingArgsInert _ _ _ [] = pure True
trailingArgsInert pos pivot fnTy (a :: as) = do
  Bind _ _ (Pi _ rig _ _) cod <- normaliseHead fnTy | _ => pure False
  okHere <- if pos <= pivot || isErased rig then pure True else isSyntacticValue a
  if not okHere then pure False
    else trailingArgsInert (S pos) pivot (subst (Erased EmptyFC Placeholder) cod) as

||| An `%inline` body whose only case splits are 1-constructor `IO`/`PrimIO`
||| newtype unwrappings (such as Idris 2's inlined record projections like `runCore`).
data InlineBody : Scope -> Type where
  IBTerm     : Term vs -> InlineBody vs
  IBUnwrapIO : Nat -> (cargs : Scope) -> InlineBody (Scope.addInner vs cargs) -> InlineBody vs

extractInlineBody : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                    {0 t : Scoped} -> {0 vs : Scope} ->
                    Leaves t -> CaseTree' t vs -> Core (Maybe (InlineBody vs))
extractInlineBody leaf (STerm _ r) = do
  tm <- leafTerm leaf r
  pure (Just (IBTerm (replace {p = Term} (appendNilRightNeutral vs) tm)))
extractInlineBody leaf (Case idx _ _ [ConCase cn _ cargs sc]) = do
  fullC <- toFullNames cn
  isIOCon <- if classifyDataCon fullC == Just DCMkIO
               then pure (length cargs >= 1 && length cargs <= 2)
               else case !(lookupIONewtypeCon fullC) of
                 Just spec => pure (length cargs >= 1 && length cargs <= S spec.numParams)
                 Nothing   => pure False
  if isIOCon
    then map (IBUnwrapIO idx cargs) <$> extractInlineBody leaf sc
    else pure Nothing
extractInlineBody _ _ = pure Nothing

inlineUseCount : Nat -> InlineBody vs -> Nat
inlineUseCount k (IBTerm rhs) = varUseCount k rhs
inlineUseCount k (IBUnwrapIO idx cargs next) =
  let n = length cargs
      fromField = if idx == k then inlineUseCount (minus n 1) next else 0
  in fromField + inlineUseCount (k + n) next

lookupLocalNat : Nat -> LocalEnv vs -> LocalVal
lookupLocalNat _ LNil = VErased
lookupLocalNat Z (LCons v _) = v
lookupLocalNat (S k) (LCons _ rest) = lookupLocalNat k rest
lookupLocalNat Z (LIndex _ _) = VErased
lookupLocalNat (S k) (LIndex _ rest) = lookupLocalNat k rest
lookupLocalNat Z (LTerm _ v _) = v
lookupLocalNat (S k) (LTerm _ _ rest) = lookupLocalNat k rest
lookupLocalNat k (LWitness _ rest) = lookupLocalNat k rest

withInlineBody : {0 vs : Scope} -> LocalEnv vs -> InlineBody vs ->
                 ({0 ws : Scope} -> LocalEnv ws -> Term ws -> r) -> Maybe r
withInlineBody env (IBTerm rhs) k = Just (k env rhs)
withInlineBody env (IBUnwrapIO idx cargs next) k =
  let lv = lookupLocalNat idx env
      vals = case cargs of
        [] => []
        _  => replicate (minus (length cargs) 1) VErased ++ [lv]
  in case prependLocalsExact cargs vals env of
       Just env' => withInlineBody env' next k
       Nothing   => Nothing

mutual
  inlineFirstExec : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                    Nat -> InlineBody vs -> Core (Maybe Nat)
  inlineFirstExec d (IBTerm rhs) = firstExecutedVar d rhs
  inlineFirstExec d (IBUnwrapIO idx cargs next) = do
    let n = length cargs
        fieldIdx = minus n 1
    Just inner <- inlineFirstExec d next | Nothing => pure Nothing
    if inner == fieldIdx then pure (Just idx)
      else if inner >= n then pure (Just (minus inner n))
      else pure Nothing

  inlineIsPureAction : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                       Nat -> InlineBody vs -> Core Bool
  inlineIsPureAction d (IBTerm rhs) = isPureActionBody d rhs
  inlineIsPureAction d (IBUnwrapIO _ _ next) = inlineIsPureAction d next

  firstExecutedVar : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                     Nat -> Term vars -> Core (Maybe Nat)
  firstExecutedVar Z _ = pure Nothing
  firstExecutedVar _ (Local _ _ idx _) = pure (Just idx)
  firstExecutedVar d (As _ _ _ p) = firstExecutedVar d p
  firstExecutedVar d (Erased _ (Dotted t)) = firstExecutedVar d t
  firstExecutedVar d (TForce _ _ (TDelay _ _ _ inner)) = firstExecutedVar d inner
  firstExecutedVar (S d) tm@(App {}) = case unwindApp tm of
    (Ref _ (DataCon _ _) dn, args) => do
      fullD <- toFullNames dn
      case (classifyDataCon fullD, args) of
        (Just DCMkIO, [_, fnTm]) => firstExecutedVar d fnTm
        _ => case !(lookupIONewtypeCon fullD) of
          Just spec =>
            if length args == S spec.numParams
              then maybe (pure Nothing) (firstExecutedVar d) (getAt spec.numParams args)
              else pure Nothing
          Nothing => pure Nothing
    (Ref _ Func fn, args) => do
      fullN <- toFullNames fn
      case classifyKnownFn fullN of
        Just (FnControl CtrlFromPrim)   => case args of [_, fnTm] => firstExecutedVar d fnTm; _ => pure Nothing
        Just (FnControl CtrlToPrim)     => case args of [_, fnTm] => firstExecutedVar d fnTm; _ => pure Nothing
        Just (FnControl CtrlIOBind)     => case args of [_, _, act, k] => if isLamVal k then firstExecutedVar d act else pure Nothing; _ => pure Nothing
        Just (FnControl CtrlIOMap)      => case args of [_, _, fTm, act] => if isLamVal fTm then firstExecutedVar d act else pure Nothing; _ => pure Nothing
        Just _ => pure Nothing
        Nothing => case !(lookupIOUnwrapFn fullN) of
          Just (uAr, argIdx) =>
            if length args == uAr
              then maybe (pure Nothing) (firstExecutedVar d) (getAt argIdx args)
              else pure Nothing
          Nothing => do
            defs <- get Ctxt
            Just gd <- lookupCtxtExact fullN defs.gamma | Nothing => pure Nothing
            if elem Inline gd.flags
              then case gd.definition of
                PMDef _ pmArgs body =>
                  if length args == length pmArgs
                    then do
                      mBody <- walkTree body extractInlineBody
                      case mBody of
                        Just ib => do
                          Just pIdx <- inlineFirstExec d ib | Nothing => pure Nothing
                          if inlineUseCount pIdx ib == 1
                            then do
                              okTail <- trailingArgsInert 0 pIdx gd.type args
                              if okTail
                                then maybe (pure Nothing) (firstExecutedVar d) (getAt pIdx args)
                                else pure Nothing
                            else pure Nothing
                        Nothing => pure Nothing
                    else pure Nothing
                _ => pure Nothing
              else pure Nothing
    _ => pure Nothing
  firstExecutedVar _ _ = pure Nothing

  isPureActionArg : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                    Nat -> Term vars -> Core Bool
  isPureActionArg Z _ = pure False
  isPureActionArg _ (Local {}) = pure True
  isPureActionArg _ (Bind _ _ (Lam {}) _) = pure True
  isPureActionArg _ (TDelay {}) = pure True
  isPureActionArg _ (PrimVal {}) = pure True
  isPureActionArg _ (Erased _ Placeholder) = pure True
  isPureActionArg d (As _ _ _ p) = isPureActionArg d p
  isPureActionArg d (Erased _ (Dotted t)) = isPureActionArg d t
  isPureActionArg (S d) tm@(App {}) = case unwindApp tm of
    (Ref _ (DataCon _ _) dn, args) => do
      fullD <- toFullNames dn
      case (classifyDataCon fullD, args) of
        (Just DCMkIO, [_, fnTm]) => isPureActionArg d fnTm
        _ => case !(lookupIONewtypeCon fullD) of
          Just spec =>
            if length args == S spec.numParams
              then maybe (pure False) (isPureActionArg d) (getAt spec.numParams args)
              else pure False
          Nothing => pure False
    (Ref _ Func fn, args) => do
      fullN <- toFullNames fn
      case classifyKnownFn fullN of
        Just (FnControl CtrlFromPrim) => case args of [_, fnTm] => isPureActionArg d fnTm; _ => pure False
        Just (FnControl CtrlToPrim)   => case args of [_, fnTm] => isPureActionArg d fnTm; _ => pure False
        _ => case !(lookupIOUnwrapFn fullN) of
          Just (uAr, argIdx) =>
            if length args == uAr
              then maybe (pure False) (isPureActionArg d) (getAt argIdx args)
              else pure False
          Nothing => pure False
    _ => pure False
  isPureActionArg _ _ = pure False

  isPureActionArgs : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                     Nat -> ClosedTerm -> List (Term vars) -> Core Bool
  isPureActionArgs _ _ [] = pure True
  isPureActionArgs d fnTy (a :: as) = do
    Bind _ _ (Pi _ rig _ _) cod <- normaliseHead fnTy | _ => pure False
    okHere <- if isErased rig then pure True else isPureActionArg d a
    if not okHere then pure False
      else isPureActionArgs d (subst (Erased EmptyFC Placeholder) cod) as

  isPureActionBody : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                     Nat -> Term vars -> Core Bool
  isPureActionBody Z _ = pure False
  isPureActionBody _ (Bind _ _ (Lam {}) _) = pure True
  isPureActionBody d (As _ _ _ p) = isPureActionBody d p
  isPureActionBody d (Erased _ (Dotted t)) = isPureActionBody d t
  isPureActionBody (S d) tm@(App {}) = case unwindApp tm of
    (Ref _ (DataCon _ _) dn, args) => do
      fullD <- toFullNames dn
      case (classifyDataCon fullD, args) of
        (Just DCMkIO, [_, fnTm]) => isPureActionBody d fnTm
        _ => case !(lookupIONewtypeCon fullD) of
          Just spec =>
            if length args == S spec.numParams
              then maybe (pure False) (isPureActionBody d) (getAt spec.numParams args)
              else pure False
          Nothing => pure False
    (Ref _ Func fn, args) => do
      fullN <- toFullNames fn
      case classifyKnownFn fullN of
        Just (FnControl CtrlFromPrim)   => case args of [_, fnTm] => isPureActionBody d fnTm; _ => pure False
        Just (FnControl CtrlToPrim)     => case args of [_, fnTm] => isPureActionBody d fnTm; _ => pure False
        Just (FnControl CtrlIOBind)     => case args of
          [_, _, act, k] => if isLamVal k then isPureActionArg d act else pure False
          _ => pure False
        Just (FnControl CtrlIOPure)     => case args of [_, x] => isPureActionArg d x; _ => pure False
        Just (FnControl CtrlIOMap)      => case args of
          [_, _, fTm, act] => if isLamVal fTm then isPureActionArg d act else pure False
          _ => pure False
        Just _ => pure False
        Nothing => do
          defs <- get Ctxt
          Just gd <- lookupCtxtExact fullN defs.gamma | Nothing => pure False
          if elem Inline gd.flags
            then case gd.definition of
              PMDef _ pmArgs body =>
                if length args == length pmArgs
                  then do
                    mBody <- walkTree body extractInlineBody
                    case mBody of
                      Just ib => do
                        okArgs <- isPureActionArgs d gd.type args
                        if okArgs then inlineIsPureAction d ib else pure False
                      Nothing => pure False
                  else pure False
              _ => pure False
            else pure False
    _ => pure False
  isPureActionBody _ _ = pure False

retTypeOfCall : {auto c : Ref Ctxt Defs} -> ClosedTerm -> List (Term vars) -> LocalEnv vars -> Core (Maybe ClosedTerm)
retTypeOfCall curTy [] _ = pure (Just curTy)
retTypeOfCall curTy (a :: as) lenv = do
  Bind _ _ (Pi _ rig _ _) cod <- normaliseHead curTy | _ => pure Nothing
  let sub = if isErased rig then substStaticEnv lenv a else Erased EmptyFC Placeholder
  retTypeOfCall (subst sub cod) as lenv

bindInlineArgs : LowerCallbacks -> FC -> LocalEnv vars -> ClosedTerm -> InlineBody pmArgs ->
                 Maybe Nat -> Nat -> List (Term vars) -> FnBuilder ->
                 LowerM (List LocalVal, FnBuilder)
bindInlineArgs _ _ _ _ _ _ _ [] b = ok ([], b)
bindInlineArgs cb fc lenv fnTy ib mFirstExec pos (a :: as) b0 = do
  Bind _ _ (Pi _ rig _ dom) cod <- normaliseHead fnTy
    | _ => failE (refuse RefType fc "inline arity mismatch" "check inline definition type")
  if isErased rig
    then do
      let aClosed = substStaticEnv lenv a
      bindL (bindInlineArgs cb fc lenv (subst aClosed cod) ib mFirstExec (S pos) as b0) $ \(rest, b1) =>
        ok (VStatic aClosed :: rest, b1)
    else do
      let uses = inlineUseCount pos ib
          isFirst = mFirstExec == Just pos && uses == 1
      deferVal <- if isLinear rig then pure False
                  else if isFirst then pure True
                  else if uses <= 1 then isSyntacticValue a
                  else pure False
      bindL (if deferVal
               then do
                 prepA <- prepareStatic lenv a
                 let (cTm, caps) = abstractRuntimeLocals fc lenv prepA
                 ok (VStaticCap cTm caps, b0)
               else bindLocalArg cb fc lenv rig a (weakenClosed lenv dom) b0) $ \(lv, b1) =>
        let sub = case lv of VStatic t => t; _ => Erased fc Placeholder in
        bindL (bindInlineArgs cb fc lenv (subst sub cod) ib mFirstExec (S pos) as b1) $ \(rest, b2) =>
          ok (lv :: rest, b2)

collectRefFuncs : {0 vs : Scope} -> Term vs -> List Name -> List Name
collectRefFuncs (Ref _ Func fn) acc = fn :: acc
collectRefFuncs (App _ f a) acc = collectRefFuncs f (collectRefFuncs a acc)
collectRefFuncs (Bind _ _ (Lam _ _ _ _) sc) acc = collectRefFuncs sc acc
collectRefFuncs (Bind _ _ (Let _ _ val _) sc) acc = collectRefFuncs val (collectRefFuncs sc acc)
collectRefFuncs (Bind _ _ (PLet _ _ val _) sc) acc = collectRefFuncs val (collectRefFuncs sc acc)
collectRefFuncs (TDelay _ _ _ inner) acc = collectRefFuncs inner acc
collectRefFuncs (TForce _ _ inner) acc = collectRefFuncs inner acc
collectRefFuncs (As _ _ _ p) acc = collectRefFuncs p acc
collectRefFuncs (Erased _ (Dotted t)) acc = collectRefFuncs t acc
collectRefFuncs _ acc = acc

inlineBodyRefFuncs : InlineBody vs -> List Name
inlineBodyRefFuncs (IBTerm tm) = collectRefFuncs tm []
inlineBodyRefFuncs (IBUnwrapIO _ _ next) = inlineBodyRefFuncs next

||| Static acyclicity check on the `%inline` call graph. Because `bindInlineArgs`
||| never duplicates any runtime argument (`uses <= 1`), unfolding an `%inline`
||| function whose transitive `%inline` call graph is a finite DAG always
||| terminates (by multiset ordering on DAG height) without blocking nested
||| caller continuations such as sequential `do`-block binds.
isAcyclicInlineVisited : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                         List Name -> Name -> Core Bool
isAcyclicInlineVisited visited rawN = do
  fullN <- toFullNames rawN
  if elem fullN visited
    then pure False
    else do
      st <- get LSt
      case NameMap.lookup fullN st.inlineAcyclicMap of
        Just cached => pure cached
        Nothing => do
          defs <- get Ctxt
          Just gd <- lookupCtxtExact fullN defs.gamma | Nothing => pure True
          res <- case gd.definition of
            PMDef _ pmArgs body =>
              if elem Inline gd.flags || isNil pmArgs
                then do
                  mBody <- walkTree body extractInlineBody
                  case mBody of
                    Nothing => pure True
                    Just ib => checkRefs (fullN :: visited) (inlineBodyRefFuncs ib)
                else pure True
            _ => pure True
          when (isNil visited) $
            update LSt ({ inlineAcyclicMap $= NameMap.insert fullN res })
          pure res
  where
    checkRefs : List Name -> List Name -> Core Bool
    checkRefs _ [] = pure True
    checkRefs seen (r :: rs) = do
      okHere <- isAcyclicInlineVisited seen r
      if okHere then checkRefs seen rs else pure False

isAcyclicInline : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} -> Name -> Core Bool
isAcyclicInline = isAcyclicInlineVisited []

withInlineCallSite : {auto ls : Ref LSt LowerState} -> FC -> GlobalDef -> Core a -> Core a
withInlineCallSite fc gdef act = do
  st <- get LSt
  let prev = st.activeFn
  if not (isUserFC st.userMods gdef.location) && isUserFC st.userMods fc
    then do
      put LSt ({ activeFn := { userCallFc := Just fc } prev } st)
      v <- act
      update LSt { activeFn := prev }
      pure v
    else act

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
    (Ref _ (DataCon _ _) dn, args) => do
      fullD <- toFullNames dn
      case (classifyDataCon fullD, args) of
        (Just DCMkIO, [_, fnTm]) => lowerExecMode m cb fc lenv fnTm innerTy b0
        _ => case !(lookupIONewtypeCon fullD) of
          Just spec =>
            if length args == S spec.numParams
              then case getAt spec.numParams args of
                     Just fnTm => lowerExecMode m cb fc lenv fnTm innerTy b0
                     Nothing   => lowerExecFallback m cb fc lenv tm innerTy b0
              else lowerExecFallback m cb fc lenv tm innerTy b0
          Nothing => lowerExecFallback m cb fc lenv tm innerTy b0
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
          (CtrlEither, [t0, t1, t2, f, g, e]) => case m of
            ExecTail    => lowerEither cb callFc fullN [t0, t1, t2, f, g] f g e lenv (TargetIOReturn innerTy) b0 fallback
            ExecSubTail => lowerEither cb callFc fullN [t0, t1, t2, f, g] f g e lenv (TargetSubIOReturn innerTy) b0 fallback
            ExecVal     => lowerEitherVal cb callFc fullN [t0, t1, t2, f, g] f g e lenv innerTy b0 fallback
          (CtrlMaybe, [t0, t1, n, j, mTm]) => case m of
            ExecTail    => lowerMaybe cb callFc fullN [t0, t1, n, j] n j mTm lenv (TargetIOReturn innerTy) b0 fallback
            ExecSubTail => lowerMaybe cb callFc fullN [t0, t1, n, j] n j mTm lenv (TargetSubIOReturn innerTy) b0 fallback
            ExecVal     => lowerMaybeVal cb callFc fullN [t0, t1, n, j] n j mTm lenv innerTy b0 fallback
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
            PMDef _ pmArgs body => do
              mUnwrap <- lookupIOUnwrapFn fullN
              case mUnwrap of
                Just (uAr, argIdx) =>
                  if length args == uAr
                    then case getAt argIdx args of
                           Just actTm => lowerExecMode m cb callFc lenv actTm innerTy b0
                           Nothing    => fallback
                    else fallback
                Nothing =>
                  let ar = length pmArgs in
                  if length args == ar then do
                    if isJust !(checkUntrustedPremise fullN gdef args lenv) then fallback
                      else do
                        let callNormal = bindL (partitionCallArgs {target=Just gdef} callFc ar gdef.type args lenv) $ \(sArgs, rtTerms, retT) =>
                                           if !(isIOType retT)
                                             then bindL (cb.cbEnsureFnIO callFc fullN sArgs lenv args) $ \fnInfo =>
                                                  execute callFc fnInfo rtTerms
                                             else fallback
                        if elem Inline gdef.flags && (not (isUserFC st0.userMods gdef.location) || st0.activeFn.inUserCode) && !(isAcyclicInline fullN)
                          then do
                            mBody <- walkTree body extractInlineBody
                            case mBody of
                              Nothing => callNormal
                              Just ib => do
                                Just retT <- retTypeOfCall gdef.type args lenv | Nothing => callNormal
                                True <- isIOType retT | False => callNormal
                                mFirst <- inlineFirstExec 8 ib
                                mFirstOk <- case mFirst of
                                  Nothing => pure Nothing
                                  Just pIdx =>
                                    if inlineUseCount pIdx ib == 1
                                      then do
                                        okTail <- trailingArgsInert 0 pIdx gdef.type args
                                        pure (if okTail then Just pIdx else Nothing)
                                      else pure Nothing
                                canUnfold <- if isJust mFirstOk then pure True else inlineIsPureAction 8 ib
                                if not canUnfold
                                  then callNormal
                                  else bindL (bindInlineArgs cb callFc lenv gdef.type ib mFirstOk 0 args b0) $ \(vals, b1) =>
                                    case prependLocalsExact pmArgs vals LNil of
                                      Nothing => callNormal
                                      Just env0 =>
                                        let initEnv : LocalEnv pmArgs = replace {p = LocalEnv} (appendNilRightNeutral pmArgs) env0 in
                                        case withInlineBody initEnv ib (\finalEnv, rhsTm => withInlineCallSite callFc gdef (lowerExecMode m cb callFc finalEnv rhsTm innerTy b1)) of
                                          Just act => act
                                          Nothing  => callNormal
                          else callNormal
                  else if S (length args) == ar then
                    lowerExecPure m cb callFc lenv (App callFc tm (PrimVal callFc WorldVal)) innerTy b0
                  else if length args > ar then
                    let (callArgs, extraArgs) = splitAt ar args in
                    bindL (partitionCallArgs callFc ar gdef.type callArgs lenv) $ \(_, rtTerms, _) =>
                      case !(tryUnfoldStaticApp gdef rtTerms callArgs lenv) of
                        Just unfolded =>
                          let ordinary = withInlineCallSite callFc gdef (lowerExecMode m cb callFc lenv (foldl (\acc, a => App callFc acc a) (weakenClosed lenv unfolded) extraArgs) innerTy b0) in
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
        ExecVal     => lowerIfThenElseVal cb ifc c t f lenv innerTy b0 fallback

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

  ||| Lower a value-position `IO`/`Core` bind or `%inline` pure-action combinator
  ||| into one outer `%World` closure whose body runs in `ExecSubTail`, keeping
  ||| strict CBV evaluation for all non-value arguments before closure creation.
  public export
  lowerInlineIOValue : LowerCallbacks -> FC -> LocalEnv vars -> Name -> List (Term vars) ->
                       Nat -> FnBuilder -> LowerM (Maybe (UOpId, FnBuilder))
  lowerInlineIOValue cb fc lenv fullN args cid b0 =
    bindL (requireClosHandle fc cid) $ \h =>
      if h.closBinder /= RuntimeBinder TUnit Owned then ok Nothing
      else do
        st0 <- get LSt
        defs <- get Ctxt
        Just gdef <- lookupCtxtExact fullN defs.gamma | Nothing => ok Nothing
        case (classifyKnownFn fullN, args) of
          (Just (FnControl CtrlIOBind), [t0, t1, act, k]) =>
            if isUserFC st0.userMods gdef.location || not (isLamVal k)
              then ok Nothing
              else do
                Just (BoundTo gd _) <- binding fullN | Nothing => ok Nothing
                Just aClosed <- bindActArgTy gd [t0, t1] lenv | Nothing => ok Nothing
                bindL (lowerTypeTerm fc aClosed) $ \aTy =>
                  bindL (ensureClosHandle (RuntimeBinder TUnit Owned) aTy) $ \actH => do
                    actSyn <- isSyntacticValue act
                    bindL (if actSyn
                             then do
                               prepA <- prepareStatic lenv act
                               let (cTm, caps) = abstractRuntimeLocals fc lenv prepA
                               ok (VStaticCap cTm caps, b0)
                             else bindL (cb.cbLowerExpr fc lenv act (TClosure actH.closId) b0) $ \(u, b1) =>
                                    ok (VRuntime u (TClosure actH.closId), b1)) $ \(actLV, b1) => do
                      prepK <- prepareStatic lenv k
                      let (kTm, kCaps) = abstractRuntimeLocals fc lenv prepK
                          bindEnv : LocalEnv [MN (known Kx) 0, MN (known Kx) 1]
                          bindEnv = LCons actLV (LCons (VStaticCap kTm kCaps) LNil)
                          capPair = prepCaptures (NatSet.insert 0 (NatSet.insert 1 NatSet.empty)) bindEnv
                          caps = fst capPair
                          captured = snd capPair
                      bindL (pure (enterLambda (fcToLoc fc) h captured b1)) $ \(pIds, b2) =>
                        case pIds of
                          (_ :: capParamUids) =>
                            let innerEnv = remapCapsEnv caps capParamUids bindEnv in
                            bindL (lowerExecMode ExecVal cb fc innerEnv (Local fc Nothing 0 First) aTy b2) $ \(xUid, b3) =>
                              let kEnv = LCons {x = MN (known Kx) 2} (VRuntime xUid aTy) innerEnv in
                              bindL (lowerExecMode ExecSubTail cb fc kEnv (App fc (Local fc Nothing 2 (Later (Later First))) (Local fc Nothing 0 First)) h.retTy b3) $ \term =>
                                map Just <$> pure (finishBody (fcToLoc fc) term)
                          _ => ok Nothing
          _ =>
            if not (elem Inline gdef.flags) || (isUserFC st0.userMods gdef.location && not st0.activeFn.inUserCode) || not !(isAcyclicInline fullN)
              then ok Nothing
              else case gdef.definition of
                PMDef _ pmArgs body =>
                  if length args /= length pmArgs
                    then ok Nothing
                    else if isJust !(checkUntrustedPremise fullN gdef args lenv)
                      then ok Nothing
                      else do
                        mBody <- walkTree body extractInlineBody
                        case mBody of
                          Nothing => ok Nothing
                          Just ib => do
                            True <- inlineIsPureAction 8 ib | False => ok Nothing
                            bindL (bindInlineArgs cb fc lenv gdef.type ib Nothing 0 args b0) $ \(vals, b1) =>
                              case prependLocalsExact pmArgs vals LNil of
                                Nothing => ok Nothing
                                Just env0 =>
                                  let initEnv : LocalEnv pmArgs = replace {p = LocalEnv} (appendNilRightNeutral pmArgs) env0
                                      runBody : {0 ws : Scope} -> LocalEnv ws -> Term ws -> Core (Either FrontErr (Maybe (UOpId, FnBuilder)))
                                      runBody finalEnv rhsTm = do
                                        source <- prepareStatic finalEnv rhsTm
                                        let (caps, captured) = prepCaptures (freeIndicesSet 0 source) finalEnv
                                        bindL (pure (enterLambda (fcToLoc fc) h captured b1)) $ \(pIds, b2) =>
                                          case pIds of
                                            (_ :: capParamUids) =>
                                              let innerEnv = remapCapsEnv caps capParamUids finalEnv in
                                              bindL (withInlineCallSite fc gdef (lowerExecMode ExecSubTail cb fc innerEnv source h.retTy b2)) $ \term =>
                                                map Just <$> pure (finishBody (fcToLoc fc) term)
                                            _ => ok Nothing
                                  in case withInlineBody initEnv ib runBody of
                                       Just act => act
                                       Nothing  => ok Nothing
                _ => ok Nothing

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

  scrutTypeAt : {auto c : Ref Ctxt Defs} -> ClosedTerm -> List (Term vars) -> LocalEnv vars -> Core (Maybe ClosedTerm)
  scrutTypeAt curTy [] _ = do
    Bind _ _ (Pi _ _ _ dom) _ <- normaliseHead curTy | _ => pure Nothing
    pure (Just dom)
  scrutTypeAt curTy (a :: as) lenv = do
    Bind _ _ (Pi _ rig _ _) cod <- normaliseHead curTy | _ => pure Nothing
    let sub = if isErased rig then substStaticEnv lenv a else Erased EmptyFC Placeholder
    scrutTypeAt (subst sub cod) as lenv

  lookupTwoCtorSum : FC -> Name -> List (Term vars) -> LocalEnv vars ->
                     LowerM (Maybe (Nat, CtorInfo, CtorInfo))
  lookupTwoCtorSum fc fullN preArgs lenv = do
    defs <- get Ctxt
    st0 <- get LSt
    Just gdef <- lookupCtxtExact fullN defs.gamma | Nothing => ok Nothing
    False <- pure (isUserFC st0.userMods gdef.location) | True => ok Nothing
    Just scrutClosed <- scrutTypeAt gdef.type preArgs lenv | Nothing => ok Nothing
    bindL (lowerTypeTerm fc scrutClosed) $ \case
      TSum sid =>
        bindL (lookupSumInfo sid) $ \case
          Just sinfo =>
            if sinfo.isUnion then ok Nothing
            else case sinfo.ctors of
              [c0, c1] =>
                if not c0.isImpossible && not c1.isImpossible && c0.ctorId == 0 && c1.ctorId == 1
                  then ok (Just (sid, c0, c1))
                  else ok Nothing
              _ => ok Nothing
          Nothing => ok Nothing
      _ => ok Nothing

  emitEitherSwitch : LowerCallbacks -> FC -> CtorInfo -> Ty -> CtorInfo -> Ty ->
                     Term vars -> Term vars -> UOpId -> LocalEnv vars -> LowerTarget ->
                     FnBuilder -> LowerM RegionEnd
  emitEitherSwitch cb fc cL lTy cR rTy fInner gInner eUid lenv tgt b0 =
    bindL (pure (emitTag (fcToLoc fc) eUid b0)) $ \(tagUid, b1) =>
    bindL (pure (emitField (fcToLoc fc) cL 0 eUid (enterArm b1))) $ \(lUid, baL) =>
    let envL = LCons {x = MN (known Kx) 0} (VRuntime lUid lTy) lenv in
    bindL (lowerTail cb fc envL (App fc (weaken fInner) (Local fc Nothing 0 First)) tgt baL) $ \endL =>
    bindL (finishSubRegionM endL) $ \(armL, b2) =>
    bindL (pure (emitField (fcToLoc fc) cR 0 eUid (enterArm b2))) $ \(rUid, baR) =>
    let envR = LCons {x = MN (known Kx) 0} (VRuntime rUid rTy) lenv in
    bindL (lowerTail cb fc envR (App fc (weaken gInner) (Local fc Nothing 0 First)) tgt baR) $ \endR =>
    bindL (finishSubRegionM endR) $ \(armR, b3) =>
      ok (BranchOn tagUid [(0, armL)] armR, b3)

  emitMaybeSwitch : LowerCallbacks -> FC -> CtorInfo -> Ty ->
                    Term vars -> Term vars -> UOpId -> LocalEnv vars -> LowerTarget ->
                    FnBuilder -> LowerM RegionEnd
  emitMaybeSwitch cb fc cJ jTy nInner jInner mUid lenv tgt b0 =
    bindL (pure (emitTag (fcToLoc fc) mUid b0)) $ \(tagUid, b1) =>
    bindL (lowerTail cb fc lenv nInner tgt (enterArm b1)) $ \endN =>
    bindL (finishSubRegionM endN) $ \(armN, b2) =>
    bindL (pure (emitField (fcToLoc fc) cJ 0 mUid (enterArm b2))) $ \(jUid, baJ) =>
    let envJ = LCons {x = MN (known Kx) 0} (VRuntime jUid jTy) lenv in
    bindL (lowerTail cb fc envJ (App fc (weaken jInner) (Local fc Nothing 0 First)) tgt baJ) $ \endJ =>
    bindL (finishSubRegionM endJ) $ \(armJ, b3) =>
      ok (BranchOn tagUid [(0, armN)] armJ, b3)

  lowerEither : LowerCallbacks -> FC -> Name -> List (Term vars) -> Term vars -> Term vars -> Term vars ->
                LocalEnv vars -> LowerTarget -> FnBuilder ->
                Core (Either FrontErr RegionEnd) -> LowerM RegionEnd
  lowerEither cb fc fullN preArgs fLazy gLazy eTm lenv tgt b0 fallbackAct =
    case (unwrapDelayedArg fLazy, unwrapDelayedArg gLazy) of
      (Just fInner, Just gInner) =>
        bindL (lookupTwoCtorSum fc fullN preArgs lenv) $ \case
          Just (sid, cL, cR) => case (cL.fieldTys, cR.fieldTys) of
            ([lTy], [rTy]) =>
              bindL (lowerExpr cb fc lenv eTm (TSum sid) b0) $ \(eUid, b1) =>
                emitEitherSwitch cb fc cL lTy cR rTy fInner gInner eUid lenv tgt b1
            _ => fallbackAct
          Nothing => fallbackAct
      _ => fallbackAct

  lowerMaybe : LowerCallbacks -> FC -> Name -> List (Term vars) -> Term vars -> Term vars -> Term vars ->
               LocalEnv vars -> LowerTarget -> FnBuilder ->
               Core (Either FrontErr RegionEnd) -> LowerM RegionEnd
  lowerMaybe cb fc fullN preArgs nLazy jLazy mTm lenv tgt b0 fallbackAct =
    case (unwrapDelayedArg nLazy, unwrapDelayedArg jLazy) of
      (Just nInner, Just jInner) =>
        bindL (lookupTwoCtorSum fc fullN preArgs lenv) $ \case
          Just (sid, cN, cJ) => case (cN.fieldTys, cJ.fieldTys) of
            ([], [jTy]) =>
              bindL (lowerExpr cb fc lenv mTm (TSum sid) b0) $ \(mUid, b1) =>
                emitMaybeSwitch cb fc cJ jTy nInner jInner mUid lenv tgt b1
            _ => fallbackAct
          Nothing => fallbackAct
      _ => fallbackAct

  ||| Emit a direct static helper function for a non-tail `ExecVal` branch
  ||| (`ifThenElse`, `either`, `maybe`) so the branch lowers via `OpSwitch`
  ||| without allocating `memo_delay` closures or duplicating the continuation.
  emitExecBranchHelper : FC -> LocalEnv vars -> NatSet -> UOpId -> Ty -> Ty ->
                         (UOpId -> LocalEnv vars -> FnBuilder -> Core (Either FrontErr RegionEnd)) ->
                         FnBuilder -> LowerM (UOpId, FnBuilder)
  emitExecBranchHelper fc lenv freeSet scrutUid scrutTy innerTy buildBranch b0 = do
    st <- get LSt
    let fnIdx = st.nextFn
        nm = "__io_br__f" ++ show fnIdx
        (caps, captured) = prepCaptures freeSet lenv
        params = (scrutTy, Owned) :: map (\(_, ty) => (ty, Owned)) captured
        fnInfo = MkFnInfo fnIdx nm params innerTy
    put LSt ({ nextFn := S fnIdx } st)
    let (pIds, hb0) = initFnBuilder nm params innerTy
    case pIds of
      (scrutP :: capParams) =>
        let hEnv = remapCapsEnv caps capParams lenv in
        bindL (buildBranch scrutP hEnv hb0) $ \end@(_, hbEnd) =>
        bindL (finishRootM end) $ \fg => do
          let key : Int = cast fnIdx
              recordSites : IntMap Sites -> IntMap Sites
              recordSites = case sitesFor hbEnd of
                []    => IntMap.delete key
                sites => IntMap.insert key sites
          update LSt ({ fnGraphs $= IntMap.insert key fg, premiseSites $= recordSites })
          pure (emitCall (fcToLoc fc) fnInfo (scrutUid :: map fst captured) b0)
      _ => failE (ErrIO "internal error: missing scrutinee parameter in __io_br helper")

  lowerIfThenElseVal : LowerCallbacks -> FC -> Term vars -> Term vars -> Term vars ->
                       LocalEnv vars -> Ty -> FnBuilder ->
                       Core (Either FrontErr (UOpId, FnBuilder)) -> LowerM (UOpId, FnBuilder)
  lowerIfThenElseVal cb fc condTm tTm fTm lenv innerTy b0 fallbackAct =
    case (unwrapDelayedArg tTm, unwrapDelayedArg fTm) of
      (Just tInner, Just fInner) =>
        bindL (lowerExpr cb fc lenv condTm TBool b0) $ \(cUid, b1) => do
          sourceT <- prepareStatic lenv tInner
          sourceF <- prepareStatic lenv fInner
          let freeSet = NatSet.union (freeIndicesSet 0 sourceT) (freeIndicesSet 0 sourceF)
          emitExecBranchHelper fc lenv freeSet cUid TBool innerTy (\cP, hEnv, hb0 =>
            bindL (lowerTail cb fc hEnv sourceT (TargetIOReturn innerTy) (enterArm hb0)) $ \tEnd =>
            bindL (finishSubRegionM tEnd) $ \(tArm, hb1) =>
            bindL (lowerTail cb fc hEnv sourceF (TargetIOReturn innerTy) (enterArm hb1)) $ \fEnd =>
            bindL (finishSubRegionM fEnd) $ \(fArm, hb2) =>
              ok (BranchOn cP [(1, tArm)] fArm, hb2)) b1
      _ => fallbackAct

  lowerEitherVal : LowerCallbacks -> FC -> Name -> List (Term vars) -> Term vars -> Term vars -> Term vars ->
                   LocalEnv vars -> Ty -> FnBuilder ->
                   Core (Either FrontErr (UOpId, FnBuilder)) -> LowerM (UOpId, FnBuilder)
  lowerEitherVal cb fc fullN preArgs fLazy gLazy eTm lenv innerTy b0 fallbackAct =
    case (unwrapDelayedArg fLazy, unwrapDelayedArg gLazy) of
      (Just fInner, Just gInner) =>
        bindL (lookupTwoCtorSum fc fullN preArgs lenv) $ \case
          Just (sid, cL, cR) => case (cL.fieldTys, cR.fieldTys) of
            ([lTy], [rTy]) =>
              bindL (lowerExpr cb fc lenv eTm (TSum sid) b0) $ \(eUid, b1) => do
                sourceF <- prepareStatic lenv fInner
                sourceG <- prepareStatic lenv gInner
                let freeSet = NatSet.union (freeIndicesSet 0 sourceF) (freeIndicesSet 0 sourceG)
                emitExecBranchHelper fc lenv freeSet eUid (TSum sid) innerTy
                  (\eP, hEnv, hb0 => emitEitherSwitch cb fc cL lTy cR rTy sourceF sourceG eP hEnv (TargetIOReturn innerTy) hb0) b1
            _ => fallbackAct
          Nothing => fallbackAct
      _ => fallbackAct

  lowerMaybeVal : LowerCallbacks -> FC -> Name -> List (Term vars) -> Term vars -> Term vars -> Term vars ->
                  LocalEnv vars -> Ty -> FnBuilder ->
                  Core (Either FrontErr (UOpId, FnBuilder)) -> LowerM (UOpId, FnBuilder)
  lowerMaybeVal cb fc fullN preArgs nLazy jLazy mTm lenv innerTy b0 fallbackAct =
    case (unwrapDelayedArg nLazy, unwrapDelayedArg jLazy) of
      (Just nInner, Just jInner) =>
        bindL (lookupTwoCtorSum fc fullN preArgs lenv) $ \case
          Just (sid, cN, cJ) => case (cN.fieldTys, cJ.fieldTys) of
            ([], [jTy]) =>
              bindL (lowerExpr cb fc lenv mTm (TSum sid) b0) $ \(mUid, b1) => do
                sourceN <- prepareStatic lenv nInner
                sourceJ <- prepareStatic lenv jInner
                let freeSet = NatSet.union (freeIndicesSet 0 sourceN) (freeIndicesSet 0 sourceJ)
                emitExecBranchHelper fc lenv freeSet mUid (TSum sid) innerTy
                  (\mP, hEnv, hb0 => emitMaybeSwitch cb fc cJ jTy sourceN sourceJ mP hEnv (TargetIOReturn innerTy) hb0) b1
            _ => fallbackAct
          Nothing => fallbackAct
      _ => fallbackAct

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
        Just (FnControl CtrlEither)     => case args of [t0, t1, t2, f, g, e] => lowerEither cb callFc fullN [t0, t1, t2, f, g] f g e lenv tgt b0 fallbackExpr
                                                        _ => fallbackExpr
        Just (FnControl CtrlMaybe)      => case args of [t0, t1, n, j, mTm] => lowerMaybe cb callFc fullN [t0, t1, n, j] n j mTm lenv tgt b0 fallbackExpr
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
                Just unfolded => withInlineCallSite callFc gdef (lowerTail cb callFc lenv (foldl (\acc, a => App callFc acc a) (weakenClosed lenv unfolded) extraArgs) tgt b0)
                Nothing       => fallbackExpr
          else case tgt of
            TargetReturn retTy =>
              if length args == ar
                then do
                  untrustedRw <- isJust <$> checkUntrustedPremise fullN gdef args lenv
                  if untrustedRw
                    then fallbackExpr
                    else
                      let doCall = case !(formedClosure retTy lenv tm) of
                            Just value => lowerTail cb callFc LNil value tgt b0
                            Nothing => bindL (partitionCallArgs {target=Just gdef} callFc ar gdef.type args lenv) $ \(sArgs, rtTerms, _) =>
                              bindL (cb.cbEnsureFn callFc fullN sArgs lenv args) $ \fnInfo =>
                              bindL (lowerRtArgList cb callFc rtTerms b0) $ \(aUids, b1) => do
                                marked <- noteTransport gdef args lenv b1
                                finishNamedCall ExecTail callFc fnInfo aUids retTy marked
                      in case retTy of
                        TClosure cid =>
                          bindL (lowerInlineIOValue cb callFc lenv fullN args cid b0) $ \case
                            Just (u, b1) => ok (YieldValue u, b1)
                            Nothing      => doCall
                        _ => doCall
                else fallbackExpr
            _ => fallbackExpr
