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

-- Check the original telescope as well as the two physical operands.
-- Neither a closure hidden in a template capture nor an ordinary unary
-- function with the same representation establishes an IO action.
export
sequenceInputs : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} -> ClosedTerm -> List ParamClass -> Core Bool
sequenceInputs ty [PRuntime _ Owned _, PRuntime _ Owned _] = do
  Bind _ _ (Pi _ _ _ dom) _ <- normaliseHead ty | _ => pure False
  isUnitStateAction dom
sequenceInputs ty (p :: ps) = do
  Bind loc _ (Pi {}) cod <- normaliseHead ty | _ => pure False
  case p of
    PStatic v => sequenceInputs (subst v cod) ps
    PStaticCap v [] => sequenceInputs (subst v cod) ps
    PErased => sequenceInputs (subst (Erased loc Placeholder) cod) ps
    _ => pure False
sequenceInputs _ [] = pure False

scrutTypeAt : {auto c : Ref Ctxt Defs} -> Bool -> ClosedTerm -> List (Term vars) -> LocalEnv vars -> Core (Maybe ClosedTerm)
scrutTypeAt _ curTy [] _ = do
  Bind _ _ (Pi _ _ _ dom) _ <- normaliseHead curTy | _ => pure Nothing
  pure (Just dom)
scrutTypeAt allSub curTy (a :: as) lenv = do
  Bind _ _ (Pi _ rig _ _) cod <- normaliseHead curTy | _ => pure Nothing
  let sub = if allSub || isErased rig then substStaticEnv lenv a else Erased EmptyFC Placeholder
  scrutTypeAt allSub (subst sub cod) as lenv

bindActArgTy : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
               GlobalDef -> List (Term vars) -> LocalEnv vars -> Core (Maybe ClosedTerm)
bindActArgTy gd args lenv = scrutTypeAt True gd.type args lenv >>= maybe (pure Nothing) extractUnitActionInnerTy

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

-- `directBindHead` is shared from `Front.Lower.Call`.

hasRuntimePi : {0 vs : Scope} -> Term vs -> Bool
hasRuntimePi (Bind _ _ (Pi _ rig _ _) cod) = not (isErased rig) || hasRuntimePi cod
hasRuntimePi _ = False

-- Single boundary peel for IO/newtype constructors, `fromPrim`/`toPrim`, and
-- (optionally) `IOUnwrap`/`IOExec` wrappers, optionally checking unit-token conditions.
peelIOWrapper : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                Bool -> Maybe (LocalEnv vars) -> Term vars -> Core (Maybe (Term vars))
peelIOWrapper includeUnwrap mEnv tm@(App {}) = case unwindApp tm of
  (Ref _ (DataCon _ _) dn, args) => case !(unwrapIOCon dn args) of
    Just (fnTm, cond) => (\okC => if okC then Just fnTm else Nothing) <$> maybe (pure True) (\e => condHoldsForDConArgs cond e args) mEnv
    Nothing => pure Nothing
  (Ref _ Func fn, args) => do
    fullN <- toFullNames fn
    case (classifyKnownFn fullN, args) of
      (Just (FnControl CtrlFromPrim), [_, fnTm]) => pure (Just fnTm)
      (Just (FnControl CtrlToPrim), [_, fnTm])   => pure (Just fnTm)
      _ => if not includeUnwrap then pure Nothing else case !(lookupIOUnwrapFn fullN) of
        Just (IOUnwrap uAr argIdx mU) =>
          if length args == uAr && !(maybe (pure True) (\e => condHoldsForFnArgs mU e args) mEnv)
            then pure (getAt argIdx args) else pure Nothing
        Just (IOExec uAr argIdx stIdx mU) =>
          if length args == minus uAr 1 && stIdx == minus uAr 1 && !(maybe (pure True) (\e => condHoldsForFnArgs mU e args) mEnv)
            then pure (getAt argIdx args) else pure Nothing
        Nothing => pure Nothing
  _ => pure Nothing
peelIOWrapper _ _ _ = pure Nothing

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
isSyntacticValue (Ref _ (DataCon _ 0) _) = pure True
isSyntacticValue (Erased _ (Dotted t))  = isSyntacticValue t
isSyntacticValue (As _ _ _ p)           = isSyntacticValue p
isSyntacticValue (Ref _ Func fn) = do
  defs <- get Ctxt
  Just gd <- lookupCtxtExact fn defs.gamma | Nothing => pure False
  pure $ case gd.definition of PMDef _ (_ :: _) _ => hasRuntimePi gd.type; _ => False
isSyntacticValue tm@(App {}) = peelIOWrapper True Nothing tm >>= maybe (pure False) isSyntacticValue
isSyntacticValue _ = pure False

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
                    TDelay _ (MkDelaying _ ByElaborator) innerTy _ => isUnitStateAction (substStaticEnv lenv innerTy)
                    _ => isUnitStateAction (substStaticEnv lenv ty)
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

allPiArgs : {auto c : Ref Ctxt Defs} -> (Nat -> Term vars -> Core Bool) -> Nat -> ClosedTerm -> List (Term vars) -> Core Bool
allPiArgs _ _ _ [] = pure True
allPiArgs check pos fnTy (a :: as) = do
  Bind _ _ (Pi _ rig _ _) cod <- normaliseHead fnTy | _ => pure False
  if isErased rig || !(check pos a)
    then allPiArgs check (S pos) (subst (Erased EmptyFC Placeholder) cod) as else pure False

trailingArgsInert : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                    Nat -> Nat -> ClosedTerm -> List (Term vars) -> Core Bool
trailingArgsInert pos pivot = allPiArgs (\p, a => if p <= pivot then pure True else isSyntacticValue a) pos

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
                 Just spec => pure (spec.fieldIdx == spec.numParams && length cargs >= 1 && length cargs <= S spec.numParams)
                 Nothing   => pure False
  if isIOCon
    then map (IBUnwrapIO idx cargs) <$> extractInlineBody leaf sc
    else pure Nothing
extractInlineBody _ _ = pure Nothing

isInlineOrForward : {auto c : Ref Ctxt Defs} -> GlobalDef -> Core Bool
isInlineOrForward gd =
  if elem Inline gd.flags then pure True
  else case gd.definition of
    PMDef _ _ body => walkTree body $ \leaf, tree => case tree of
      STerm _ rhs => case fst (unwindApp !(leafTerm leaf rhs)) of
        Ref _ Func target => do
          defs <- get Ctxt
          fullT <- toFullNames target
          pure $ case !(lookupCtxtExact fullT defs.gamma) of
            Just td => elem Inline td.flags
            Nothing => False
        _ => pure False
      _ => pure False
    _ => pure False

isExecBranchBody : {auto c : Ref Ctxt Defs} -> InlineBody vs -> Core Bool
isExecBranchBody (IBTerm tm) = case unwindApp tm of
  (Ref _ Func fn, args) => do
    fullN <- toFullNames fn
    pure $ case classifyKnownFn fullN of
      Just (FnControl CtrlIfThenElse) => case args of
        [_, _, t, f] => isJust (unwrapDelayedArg t) && isJust (unwrapDelayedArg f)
        [_, t, f]    => isJust (unwrapDelayedArg t) && isJust (unwrapDelayedArg f)
        _            => False
      Just (FnControl CtrlMaybe) => case args of
        [_, _, n, j, _] => isJust (unwrapDelayedArg n) && isJust (unwrapDelayedArg j)
        _               => False
      Just (FnControl CtrlEither) => case args of
        [_, _, _, f, g, _] => isJust (unwrapDelayedArg f) && isJust (unwrapDelayedArg g)
        _                  => False
      _ => False
  _ => pure False
isExecBranchBody (IBUnwrapIO _ _ next) = isExecBranchBody next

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

matchInlineCall : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                  Name -> List (Term vars) -> Core (Maybe (GlobalDef, (pmArgs : Scope ** InlineBody pmArgs)))
matchInlineCall fullN args = do
  defs <- get Ctxt
  Just gd <- lookupCtxtExact fullN defs.gamma | Nothing => pure Nothing
  if not !(isInlineOrForward gd) then pure Nothing else case gd.definition of
    PMDef _ pmArgs body =>
      if length args /= length pmArgs then pure Nothing
        else map (\ib => (gd, (pmArgs ** ib))) <$> walkTree body extractInlineBody
    _ => pure Nothing

matchBindLamAct : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                  Name -> List (Term vars) -> Core (Maybe (Term vars))
matchBindLamAct fullN args = case !(lookupIOBindFn fullN) of
  Just bspec => if length args == bspec.bindArity
    then case (getAt bspec.actArgIdx args, getAt bspec.contArgIdx args) of
           (Just act, Just k) => pure (if isLamVal k then Just act else Nothing)
           _ => pure Nothing
    else pure Nothing
  Nothing => pure Nothing

mutual
  inlineFirstExec : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                    Nat -> InlineBody vs -> Core (Maybe Nat)
  inlineFirstExec d (IBTerm rhs) = firstExecutedVar d rhs
  inlineFirstExec d (IBUnwrapIO idx cargs next) = do
    let n = length cargs; fieldIdx = minus n 1
    Just inner <- inlineFirstExec d next | Nothing => pure Nothing
    pure (if inner == fieldIdx then Just idx else if inner >= n then Just (minus inner n) else Nothing)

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
  firstExecutedVar (S d) tm@(App {}) = case !(peelIOWrapper True Nothing tm) of
    Just inner => firstExecutedVar d inner
    Nothing => case unwindApp tm of
      (Ref _ Func fn, args) => do
        fullN <- toFullNames fn
        case classifyKnownFn fullN of
          Just (FnControl CtrlIOBind) => case args of [_, _, act, k] => if isLamVal k then firstExecutedVar d act else pure Nothing; _ => pure Nothing
          Just (FnControl CtrlIOMap)  => case args of [_, _, fTm, act] => if isLamVal fTm then firstExecutedVar d act else pure Nothing; _ => pure Nothing
          Just _ => pure Nothing
          Nothing => case !(matchBindLamAct fullN args) of
            Just act => firstExecutedVar d act
            Nothing => case !(matchInlineCall fullN args) of
              Just (gd, (_ ** ib)) => do
                Just pIdx <- inlineFirstExec d ib | Nothing => pure Nothing
                if inlineUseCount pIdx ib == 1 && !(trailingArgsInert 0 pIdx gd.type args)
                  then maybe (pure Nothing) (firstExecutedVar d) (getAt pIdx args) else pure Nothing
              Nothing => pure Nothing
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
  isPureActionArg _ (Ref _ (DataCon _ 0) _) = pure True
  isPureActionArg d (As _ _ _ p) = isPureActionArg d p
  isPureActionArg d (Erased _ (Dotted t)) = isPureActionArg d t
  isPureActionArg (S d) tm@(App {}) = case !(peelIOWrapper True Nothing tm) of
    Just inner => isPureActionArg d inner
    Nothing => case unwindApp tm of
      (Ref _ (DataCon _ _) dn, args) => do
        fullD <- toFullNames dn; defs <- get Ctxt
        case !(lookupCtxtExact fullD defs.gamma) of
          Just cdef => case cdef.definition of
            DCon _ ar _ => if length args == ar then allPiArgs (\_, a => isPureActionArg d a) 0 cdef.type args else pure False
            _           => pure False
          Nothing => pure False
      _ => pure False
  isPureActionArg _ _ = pure False

  isPureActionArm : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                    Nat -> Term vars -> Core Bool
  isPureActionArm d arm = if !(isPureActionArg d arm) then pure True else isPureActionBody d arm

  isPureActionBody : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                     Nat -> Term vars -> Core Bool
  isPureActionBody Z _ = pure False
  isPureActionBody _ (Bind _ _ (Lam {}) _) = pure True
  isPureActionBody d (As _ _ _ p) = isPureActionBody d p
  isPureActionBody d (Erased _ (Dotted t)) = isPureActionBody d t
  isPureActionBody (S d) tm@(App {}) = case !(peelIOWrapper False Nothing tm) of
    Just inner => isPureActionBody d inner
    Nothing => case unwindApp tm of
      (Ref _ Func fn, args) => do
        fullN <- toFullNames fn
        case classifyKnownFn fullN of
          Just (FnControl CtrlIOBind) => case args of [_, _, act, k] => if isLamVal k then isPureActionArg d act else pure False; _ => pure False
          Just (FnControl CtrlIOPure) => case args of [_, x] => isPureActionArg d x; _ => pure False
          Just (FnControl CtrlIOMap)  => case args of [_, _, fTm, act] => if isLamVal fTm then isPureActionArg d act else pure False; _ => pure False
          Just (FnControl CtrlIfThenElse) =>
            let checkIf : Term vars -> Term vars -> Term vars -> Core Bool
                checkIf c t f = case (unwrapDelayedArg t, unwrapDelayedArg f) of
                  (Just ti, Just fi) => if !(isPureActionArg d c) && !(isPureActionArm d ti) then isPureActionArm d fi else pure False
                  _ => pure False
            in case args of [_, c, t, f] => checkIf c t f; [c, t, f] => checkIf c t f; _ => pure False
          Just _ => pure False
          Nothing => case !(matchBindLamAct fullN args) of
            Just act => isPureActionArg d act
            Nothing => case !(matchInlineCall fullN args) of
              Just (gd, (_ ** ib)) => if !(allPiArgs (\_, a => isPureActionArg d a) 0 gd.type args) then inlineIsPureAction d ib else pure False
              Nothing => pure False
      _ => pure False
  isPureActionBody _ _ = pure False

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
                  else if uses <= 1
                    then do
                      syn <- isSyntacticValue a
                      if syn then pure True
                        else do
                          ioDom <- isUnitStateAction dom
                          if ioDom then isPureActionBody 8 a else pure False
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
              if !(isInlineOrForward gd) || isNil pmArgs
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

matchPureReceiptReturn : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                         Maybe (LocalEnv vars) -> Term vars -> Core (Maybe (Term vars))
matchPureReceiptReturn mEnv tm = case unwindApp tm of
  (Ref _ (DataCon _ _) dn, args) => do
    fullD <- toFullNames dn
    case (classifyDataCon fullD, args) of
      (Just DCMkIORes, [_, valTm, Local _ _ 0 _]) => pure (Just valTm)
      _ => case !(lookupReceiptCon fullD) of
        Just rspec =>
          if length args == rspec.dconArity && !(maybe (pure True) (\e => condHoldsForDConArgs rspec.tokenCond e args) mEnv)
            then case (getAt rspec.valIdx args, getAt rspec.tokIdx args) of
                   (Just valTm, Just (Local _ _ 0 _)) => pure (Just valTm)
                   _ => pure Nothing
            else pure Nothing
        Nothing => pure Nothing
  _ => pure Nothing

unwrapPureAction : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                   LocalEnv vars -> Term vars -> Core (Maybe (Term vars))
unwrapPureAction lenv tm = go 3 tm
  where
    checkPureRigs : Nat -> Nat -> Nat -> ClosedTerm -> Core Bool
    checkPureRigs _ Z _ _ = pure True
    checkPureRigs pos (S rem) xIdx rawTy = do
      Bind _ _ (Pi _ rig _ _) cod <- normaliseHead rawTy | _ => pure False
      if (if pos == xIdx then not (isErased rig) && not (isLinear rig) else isErased rig)
        then checkPureRigs (S pos) rem xIdx (subst (Erased EmptyFC Placeholder) cod) else pure False

    matchPureBody : {0 ws : Scope} -> Nat -> Term ws -> Core (Maybe (Either (Nat, Maybe Nat) (Name, List Nat)))
    matchPureBody ar rhs = case unwindApp rhs of
      (Ref _ Func target, tArgs) =>
        pure (map (\idxs => Right (target, idxs)) (traverse (\case Local _ _ i _ => Just i; _ => Nothing) tArgs))
      (Ref _ (DataCon _ _) dn, dArgs) => case !(unwrapIOCon dn dArgs) of
        Just (Bind _ _ (Lam {}) lamBody, cond) => do
          let mUnitP : Maybe (Maybe Nat)
              mUnitP = case cond of
                TokAlwaysUnit => Just Nothing
                TokParamUnit _ dconP => case getAt dconP dArgs of
                  Just (Local _ _ pIdx _) => if pIdx < ar then Just (Just pIdx) else Nothing
                  _ => Nothing
          case mUnitP of
            Nothing => pure Nothing
            Just mu => do
              Just (Local _ _ vIdx _) <- matchPureReceiptReturn Nothing lamBody | _ => pure Nothing
              pure (if vIdx >= 1 && minus vIdx 1 < ar then Just (Left (minus vIdx 1, mu)) else Nothing)
        _ => pure Nothing
      _ => pure Nothing

    go : Nat -> Term vars -> Core (Maybe (Term vars))
    go Z _ = pure Nothing
    go (S fuel) cur = case unwindApp cur of
      (Ref _ Func pn, args) => do
        pfn <- toFullNames pn
        case (classifyKnownFn pfn, args) of
          (Just (FnControl CtrlIOPure), [_, xTm]) => pure (Just xTm)
          _ => do
            defs <- get Ctxt
            Just gd <- lookupCtxtExact pfn defs.gamma | Nothing => pure Nothing
            if not !(isInlineOrForward gd) then pure Nothing
              else case gd.definition of
                PMDef _ pmArgs body =>
                  if length args /= length pmArgs then pure Nothing else do
                    mHit <- walkTree body $ \leaf, tree => case tree of
                      STerm _ rhs => leafTerm leaf rhs >>= matchPureBody (length pmArgs)
                      _ => pure Nothing
                    case mHit of
                      Just (Left (xIdx, mUnitP)) =>
                        if !(condHoldsForFnArgs mUnitP lenv args) && !(checkPureRigs 0 (length pmArgs) xIdx gd.type)
                          then pure (getAt xIdx args) else pure Nothing
                      Just (Right (target, tIdxs)) =>
                        case traverse (\i => getAt i args) tIdxs of
                          Just fwdArgs => go fuel (foldl (\acc, a => App EmptyFC acc a) (Ref EmptyFC Func target) fwdArgs)
                          Nothing      => pure Nothing
                      Nothing => pure Nothing
                _ => pure Nothing
      _ => pure Nothing

matchExecBind : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                Name -> GlobalDef -> LocalEnv vars -> List (Term vars) ->
                Core (Maybe (ClosedTerm, Term vars, Term vars))
matchExecBind fullN gdef lenv args = case !(lookupIOBindFn fullN) of
  Just bspec =>
    if length args == bspec.bindArity && !(condHoldsForFnArgs bspec.mUnitParamIdx lenv args)
      then case (getAt bspec.actArgIdx args, getAt bspec.contArgIdx args) of
        (Just act, Just k) =>
          if isLamVal k
            then do
              Just aClosed <- bindActArgTy gdef (take bspec.actArgIdx args) lenv | Nothing => pure Nothing
              pure (Just (aClosed, act, k))
            else pure Nothing
        _ => pure Nothing
      else pure Nothing
  Nothing => pure Nothing

emitFusedBind : FC -> ClosHandle -> LocalEnv vars -> Term vars -> LocalVal -> FnBuilder ->
                (LocalEnv [MN (known Kx) 0, MN (known Kx) 1] -> FnBuilder -> Core (Either FrontErr RegionEnd)) ->
                LowerM (Maybe (UOpId, FnBuilder))
emitFusedBind fc h lenv k firstLV b1 runK = do
  prepK <- prepareStatic lenv k
  let kPair = abstractRuntimeLocals fc lenv prepK
      bindEnv : LocalEnv [MN (known Kx) 0, MN (known Kx) 1]
      bindEnv = LCons firstLV (LCons (VStaticCap (fst kPair) (snd kPair)) LNil)
      capPair = prepCaptures (NatSet.insert 0 (NatSet.insert 1 NatSet.empty)) bindEnv
      caps = fst capPair
      captured = snd capPair
  bindL (pure (enterLambda (fcToLoc fc) h captured b1)) $ \(pIds, b2) =>
    case pIds of
      (_ :: capParamUids) =>
        bindL (runK (remapCapsEnv caps capParamUids bindEnv) b2) $ \term =>
          map Just <$> pure (finishBody (fcToLoc fc) term)
      _ => ok Nothing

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
          TargetIOReturn innerTy => eagerIO innerTy
          TargetSubIOReturn innerTy => eagerIO innerTy
          _ => bindL (cb.cbLowerExpr fc lenv tm (TMemo (targetTy tgt)) b0) $ \(mUid, b1) => ok (LBEager mUid Nothing, b1)
    where
      eagerIO : Ty -> Core (Either FrontErr (LazyBranch vars, FnBuilder))
      eagerIO innerTy =
        bindL (ensureClosHandle (RuntimeBinder TUnit Owned) innerTy) $ \h =>
        bindL (cb.cbLowerExpr fc lenv tm (TMemo (TClosure h.closId)) b0) $ \(mUid, b1) => ok (LBEager mUid (Just h), b1)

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
    let (wU, b1) = emitConst CUnit b0
        env1 = LCons (VRuntime wU TUnit) lenv
    in case !(matchPureReceiptReturn (Just env1) sc) of
         Just valTm => lowerExecPure m cb fc env1 valTm innerTy b1
         Nothing    => lowerExecPure m cb fc env1 sc innerTy b1
  lowerExecMode m cb fc lenv (TForce _ r inner) innerTy b0 =
    case unwrapDelayedArg inner of
      Just body => lowerExecMode m cb fc lenv body innerTy b0
      Nothing => case inner of
        Local lfc _ idx p => case lookupLocal idx lenv p of
          VStatic sTm => case unwrapDelayedArg sTm of
            Just body => lowerExecMode m cb fc lenv (weakenClosed lenv body) innerTy b0
            Nothing   => lowerExecFallback m cb fc lenv (TForce fc r (Local lfc Nothing idx p)) innerTy b0
          VStaticCap capTm capVals =>
            peelCapLams lenv (weakenClosed lenv capTm) capVals [] $ \extEnv, bodyTm, _ =>
              case unwrapDelayedArg bodyTm of
                Just body => lowerExecMode m cb fc extEnv body innerTy b0
                Nothing   => lowerExecFallback m cb fc extEnv (TForce fc r bodyTm) innerTy b0
          _ => lowerExecFallback m cb fc lenv (TForce fc r (Local lfc Nothing idx p)) innerTy b0
        _ => lowerExecFallback m cb fc lenv (TForce fc r inner) innerTy b0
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
    (Ref _ (DataCon _ _) _, _) =>
      peelIOWrapper False (Just lenv) tm >>= maybe fallback (\fnTm => lowerExecMode m cb fc lenv fnTm innerTy b0)
    (Ref rfc Func fn, args) => do
      st0 <- get LSt; fullN <- toFullNames fn
      let callFc = pickCallFc st0 fc rfc
      case classifyKnownFn fullN of
        Just (FnControl ctrl) => case (ctrl, args) of
          (CtrlFromPrim, [_, fnTm])      => lowerExecMode m cb callFc lenv fnTm innerTy b0
          (CtrlToPrim, [_, fnTm])        => lowerExecMode m cb callFc lenv fnTm innerTy b0
          (CtrlIOPure, [_, xTm])         => lowerExecPure m cb callFc lenv xTm innerTy b0
          (CtrlIOBind, [t0, t1, act, k]) =>
            if isLamVal k
              then do
                defs <- get Ctxt
                Just gd <- lookupCtxtExact fullN defs.gamma | Nothing => fallback
                Just aClosed <- bindActArgTy gd [t0, t1] lenv | Nothing => fallback
                runBind callFc aClosed act k
              else fallback
          (CtrlIOMap, [t0, t1, fTm, actTm]) => case formationOrder fTm of
            FormFirst => fallback
            Fuse ready => doMap callFc fullN [t0, t1] actTm fTm ready
          (CtrlIfThenElse, [_, c, t, f]) => execIf callFc c t f
          (CtrlIfThenElse, [c, t, f])    => execIf callFc c t f
          (CtrlEither, [t0, t1, t2, f, g, e]) => lowerTwoCtorMode m True cb callFc fullN [t0, t1, t2, f, g] f g e lenv innerTy b0 fallback
          (CtrlMaybe, [t0, t1, n, j, mTm])    => lowerTwoCtorMode m False cb callFc fullN [t0, t1, n, j] n j mTm lenv innerTy b0 fallback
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
            PMDef _ pmArgs body => case !(peelIOWrapper True (Just lenv) tm) of
              Just actTm => lowerExecMode m cb callFc lenv actTm innerTy b0
              Nothing => case !(matchExecBind fullN gdef lenv args) of
                Just (aClosed, act, k) => runBind callFc aClosed act k
                Nothing =>
                  let ar = length pmArgs in
                  if length args == ar then
                    if isJust (rewriteKind fullN) then fallback
                    else
                      let callNormal = bindL (partitionCallArgs {target=Just gdef} callFc ar gdef.type args lenv) $ \(sArgs, rtTerms, retT) =>
                                         if !(isUnitStateAction retT)
                                           then bindL (cb.cbEnsureFnIO callFc fullN sArgs lenv args) $ \fnInfo => execute callFc fnInfo rtTerms
                                           else fallback
                      in tryUnfoldInlineIO cb callFc lenv fullN gdef pmArgs body args b0 callNormal
                           (\ib => do
                              Just retT <- retTypeOfCall gdef.type args lenv | Nothing => pure Nothing
                              True <- isUnitStateAction retT | False => pure Nothing
                              mFirst <- inlineFirstExec 8 ib
                              mFirstOk <- case mFirst of
                                Just pIdx => if inlineUseCount pIdx ib == 1 && !(trailingArgsInert 0 pIdx gdef.type args) then pure (Just pIdx) else pure Nothing
                                Nothing => pure Nothing
                              canUnfold <- if isJust mFirstOk || !(isExecBranchBody ib) then pure True else inlineIsPureAction 8 ib
                              pure (if canUnfold then Just mFirstOk else Nothing))
                           (\finalEnv, rhsTm, b1 => withInlineCallSite callFc gdef (lowerExecMode m cb callFc finalEnv rhsTm innerTy b1))
                  else if S (length args) == ar then
                    lowerExecPure m cb callFc lenv (App callFc tm (PrimVal callFc WorldVal)) innerTy b0
                  else if length args > ar then
                    unfoldOverApp callFc gdef ar args lenv fallback (\nextTm => lowerExecMode m cb callFc lenv nextTm innerTy b0)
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
        ExecVal     => case (unwrapDelayedArg t, unwrapDelayedArg f) of
          (Just ti, Just fi) =>
            bindL (lowerExpr cb ifc lenv c TBool b0) $ \(cUid, b1) =>
              execTwoArm ExecVal ifc lenv cUid TBool innerTy ti fi
                (\cP, hEnv, sT, sF, bTgt, hb0 =>
                  bindL (lowerTail cb ifc hEnv sT bTgt (enterArm hb0)) $ \tEnd =>
                  bindL (finishSubRegionM tEnd) $ \(tArm, hb1) =>
                  bindL (lowerTail cb ifc hEnv sF bTgt (enterArm hb1)) $ \fEnd =>
                  bindL (finishSubRegionM fEnd) $ \(fArm, hb2) =>
                    ok (BranchOn cP [(1, tArm)] fArm, hb2)) b1
          _ => lowerExecFallback ExecVal cb fc lenv tm innerTy b0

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
            True <- isUnitStateAction (substStaticEnv scope ty) | _ => ordinary
            bindL (lowerExecMode ExecVal cb loc env action TUnit b0) $ \(_,b1) =>
              lowerExecMode m cb loc scope next innerTy b1
          _ => ordinary

      doMap : FC -> Name -> List (Term vars) -> Term vars -> (fTm : Term vars) ->
              (0 ready : Literal fTm) -> Core (Either FrontErr (ExecOut m))
      doMap bfc fnN tyArgs actTm fTm _ = do
        defs <- get Ctxt
        Just gd <- lookupCtxtExact fnN defs.gamma | Nothing => fallback
        Just aClosed <- bindActArgTy gd (tyArgs ++ [fTm]) lenv | Nothing => fallback
        bindL (lowerTypeTerm bfc aClosed) $ \aTy =>
          bindL (lowerExecMode ExecVal cb bfc lenv actTm aTy b0) $ \(xUid, b1) =>
            lowerExecPure m cb bfc (LCons {x = MN (known Kx) 0} (VRuntime xUid aTy) lenv) (App bfc (weaken fTm) (Local bfc Nothing 0 First)) innerTy b1

      runBind : FC -> ClosedTerm -> Term vars -> Term vars -> Core (Either FrontErr (ExecOut m))
      runBind bfc aClosed actTm kTm =
        bindL (lowerTypeTerm bfc aClosed) $ \aTy =>
          bindL (lowerExecMode ExecVal cb bfc lenv actTm aTy b0) $ \(xUid, b1) =>
            let env' = LCons {x = MN (known Kx) 0} (VRuntime xUid aTy) lenv
            in lowerExecMode m cb bfc env' (App bfc (weaken kTm) (Local bfc Nothing 0 First)) innerTy b1

  unfoldOverApp : FC -> GlobalDef -> Nat -> List (Term vars) -> LocalEnv vars ->
                  Core (Either FrontErr r) -> (Term vars -> Core (Either FrontErr r)) -> LowerM r
  unfoldOverApp callFc gdef ar args lenv onMiss onHit =
    let (callArgs, extraArgs) = splitAt ar args in
    bindL (partitionCallArgs callFc ar gdef.type callArgs lenv) $ \(_, rtTerms, _) =>
      case !(unfoldStaticBind callFc gdef rtTerms callArgs extraArgs lenv) of
        Just (ordTm, mBind) =>
          let nextTm = maybe ordTm (\(bindN, allArgs) => foldl (\acc, a => App callFc acc a) (Ref callFc Func bindN) allArgs) mBind in
          withInlineCallSite callFc gdef (onHit nextTm)
        Nothing => onMiss

  tryUnfoldInlineIO : LowerCallbacks -> FC -> LocalEnv vars -> Name -> GlobalDef -> (pmArgs : Scope) ->
                      Body pmArgs -> List (Term vars) -> FnBuilder ->
                      Core (Either FrontErr r) ->
                      (InlineBody pmArgs -> Core (Maybe (Maybe Nat))) ->
                      ({0 ws : Scope} -> LocalEnv ws -> Term ws -> FnBuilder -> Core (Either FrontErr r)) ->
                      LowerM r
  tryUnfoldInlineIO cb fc lenv fullN gdef pmArgs body args b0 onMiss checkBody onHit = do
    st0 <- get LSt
    if length args /= length pmArgs || not !(isInlineOrForward gdef)
       || (isUserFC st0.userMods gdef.location && not st0.activeFn.inUserCode) || not !(isAcyclicInline fullN)
      then onMiss
      else case !(walkTree body extractInlineBody) of
        Nothing => onMiss
        Just ib => case !(checkBody ib) of
          Nothing => onMiss
          Just mFirstOk =>
            bindL (bindInlineArgs cb fc lenv gdef.type ib mFirstOk 0 args b0) $ \(vals, b1) =>
              case prependLocalsExact pmArgs vals LNil of
                Nothing => onMiss
                Just env0 =>
                  let initEnv : LocalEnv pmArgs = replace {p = LocalEnv} (appendNilRightNeutral pmArgs) env0 in
                  fromMaybe onMiss (withInlineBody initEnv ib (\finalEnv, rhsTm => onHit finalEnv rhsTm b1))

  public export
  lowerExecIO : LowerCallbacks -> FC -> LocalEnv vars -> Term vars -> Ty -> FnBuilder -> LowerM (UOpId, FnBuilder)
  lowerExecIO = lowerExecMode ExecVal

  ||| Single unified value-position lowering for unit-state binds (`io_bind`,
  ||| `Prelude.IO.(>>=)`, `Linear.ST.stBind`) and `%inline` pure-action combinators
  ||| into one outer unit-token closure whose body runs in `ExecSubTail`.
  ||| Preserves eager `io_pure`/`pureST` evaluation, syntactic-value `act` deferral,
  ||| and strict CBV for all non-value operands before closure creation.
  public export
  lowerInlineIOValue : LowerCallbacks -> FC -> LocalEnv vars -> Name -> List (Term vars) ->
                       Nat -> FnBuilder -> LowerM (Maybe (UOpId, FnBuilder))
  lowerInlineIOValue cb fc lenv fullN args cid b0 =
    bindL (requireClosHandle fc cid) $ \h =>
      if h.closBinder /= RuntimeBinder TUnit Owned then ok Nothing
      else do
        defs <- get Ctxt
        Just gdef <- lookupCtxtExact fullN defs.gamma | Nothing => ok Nothing
        case !(matchExecBind fullN gdef lenv args) of
          Just (aClosed, act, k) =>
            bindL (lowerTypeTerm fc aClosed) $ \aTy => do
              case !(unwrapPureAction lenv act) of
                Just xTm =>
                  bindL (cb.cbLowerExpr fc lenv xTm aTy b0) $ \(xUid, b1) =>
                    emitFusedBind fc h lenv k (VRuntime xUid aTy) b1 $ \innerEnv, b2 =>
                      lowerExecMode ExecSubTail cb fc innerEnv (App fc (Local fc Nothing 1 (Later First)) (Local fc Nothing 0 First)) h.retTy b2
                Nothing =>
                  bindL (ensureClosHandle (RuntimeBinder TUnit Owned) aTy) $ \actH => do
                    bindL (if !(isSyntacticValue act)
                             then do
                               prepA <- prepareStatic lenv act
                               let (cTm, caps) = abstractRuntimeLocals fc lenv prepA
                               ok (VStaticCap cTm caps, b0)
                             else bindL (cb.cbLowerExpr fc lenv act (TClosure actH.closId) b0) $ \(u, b1) =>
                                    ok (VRuntime u (TClosure actH.closId), b1)) $ \(actLV, b1) =>
                      emitFusedBind fc h lenv k actLV b1 $ \innerEnv, b2 =>
                        bindL (lowerExecMode ExecVal cb fc innerEnv (Local fc Nothing 0 First) aTy b2) $ \(xUid, b3) =>
                          let kEnv = LCons {x = MN (known Kx) 2} (VRuntime xUid aTy) innerEnv in
                          lowerExecMode ExecSubTail cb fc kEnv (App fc (Local fc Nothing 2 (Later (Later First))) (Local fc Nothing 0 First)) h.retTy b3
          Nothing => case gdef.definition of
            PMDef _ pmArgs body =>
              if isJust !(checkUntrustedPremise fullN gdef args lenv) then ok Nothing
              else tryUnfoldInlineIO cb fc lenv fullN gdef pmArgs body args b0 (ok Nothing)
                     (\ib => map (\okP => if okP then Just Nothing else Nothing) (inlineIsPureAction 8 ib))
                     (\finalEnv, rhsTm, b1 => do
                        source <- prepareStatic finalEnv rhsTm
                        let (caps, captured) = prepCaptures (freeIndicesSet 0 source) finalEnv
                        bindL (pure (enterLambda (fcToLoc fc) h captured b1)) $ \(pIds, b2) =>
                          case pIds of
                            (_ :: capParamUids) =>
                              let innerEnv = remapCapsEnv caps capParamUids finalEnv in
                              bindL (withInlineCallSite fc gdef (lowerExecMode ExecSubTail cb fc innerEnv source h.retTy b2)) $ \term =>
                                map Just <$> pure (finishBody (fcToLoc fc) term)
                            _ => ok Nothing)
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

  lookupTwoCtorSum : FC -> Name -> List (Term vars) -> LocalEnv vars ->
                     LowerM (Maybe (Nat, CtorInfo, CtorInfo))
  lookupTwoCtorSum fc fullN preArgs lenv = do
    defs <- get Ctxt; st0 <- get LSt
    Just gdef <- lookupCtxtExact fullN defs.gamma | Nothing => ok Nothing
    False <- pure (isUserFC st0.userMods gdef.location) | True => ok Nothing
    Just scrutClosed <- scrutTypeAt False gdef.type preArgs lenv | Nothing => ok Nothing
    bindL (lowerTypeTerm fc scrutClosed) $ \case
      TSum sid => bindL (lookupSumInfo sid) $ \case
        Just (MkSumInfo _ _ [c0, c1] False) =>
          ok (if not c0.isImpossible && not c1.isImpossible && c0.ctorId == 0 && c1.ctorId == 1 then Just (sid, c0, c1) else Nothing)
        _ => ok Nothing
      _ => ok Nothing

  emitTwoCtorSwitch : LowerCallbacks -> FC -> Maybe (CtorInfo, Ty) -> CtorInfo -> Ty ->
                      Term vars -> Term vars -> UOpId -> LocalEnv vars -> LowerTarget ->
                      FnBuilder -> LowerM RegionEnd
  emitTwoCtorSwitch cb fc mLeft c1 ty1 arm0Tm arm1Tm scrutUid lenv tgt b0 =
    let runField : CtorInfo -> Ty -> Term vars -> FnBuilder -> Core (Either FrontErr RegionEnd)
        runField ci ty fnTm ba =
          bindL (pure (emitField (fcToLoc fc) ci 0 scrutUid ba)) $ \(fUid, bb) =>
            lowerTail cb fc (LCons {x = MN (known Kx) 0} (VRuntime fUid ty) lenv) (App fc (weaken fnTm) (Local fc Nothing 0 First)) tgt bb
    in bindL (pure (emitTag (fcToLoc fc) scrutUid b0)) $ \(tagUid, b1) =>
       bindL (maybe (lowerTail cb fc lenv arm0Tm tgt (enterArm b1)) (\(c0, t0) => runField c0 t0 arm0Tm (enterArm b1)) mLeft) $ \end0 =>
       bindL (finishSubRegionM end0) $ \(arm0, b2) =>
       bindL (runField c1 ty1 arm1Tm (enterArm b2)) $ \end1 =>
       bindL (finishSubRegionM end1) $ \(arm1, b3) =>
         ok (BranchOn tagUid [(0, arm0)] arm1, b3)

  matchTwoCtorControl : Bool -> LowerCallbacks -> FC -> Name -> List (Term vars) -> Term vars -> Term vars -> Term vars ->
                        LocalEnv vars -> FnBuilder -> Core (Either FrontErr r) ->
                        (Nat -> Maybe (CtorInfo, Ty) -> CtorInfo -> Ty -> Term vars -> Term vars -> UOpId -> FnBuilder -> Core (Either FrontErr r)) ->
                        LowerM r
  matchTwoCtorControl isEither cb fc fullN preArgs aLazy bLazy scrutTm lenv b0 fallbackAct k =
    case (unwrapDelayedArg aLazy, unwrapDelayedArg bLazy) of
      (Just aInner, Just bInner) =>
        bindL (lookupTwoCtorSum fc fullN preArgs lenv) $ \case
          Just (sid, c0, c1) => case (isEither, c0.fieldTys, c1.fieldTys) of
            (True, [lTy], [rTy]) => bindL (lowerExpr cb fc lenv scrutTm (TSum sid) b0) $ \(u, b1) => k sid (Just (c0, lTy)) c1 rTy aInner bInner u b1
            (False, [], [jTy])   => bindL (lowerExpr cb fc lenv scrutTm (TSum sid) b0) $ \(u, b1) => k sid Nothing c1 jTy aInner bInner u b1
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

  execTwoArm : (m : ExecMode) -> FC -> LocalEnv vars -> UOpId -> Ty -> Ty -> Term vars -> Term vars ->
               (UOpId -> LocalEnv vars -> Term vars -> Term vars -> LowerTarget -> FnBuilder -> Core (Either FrontErr RegionEnd)) ->
               FnBuilder -> LowerM (ExecOut m)
  execTwoArm ExecTail _ lenv u _ innerTy a b build b1 = build u lenv a b (TargetIOReturn innerTy) b1
  execTwoArm ExecSubTail _ lenv u _ innerTy a b build b1 = build u lenv a b (TargetSubIOReturn innerTy) b1
  execTwoArm ExecVal fc lenv u scrutTy innerTy a b build b1 = do
    sa <- prepareStatic lenv a
    sb <- prepareStatic lenv b
    emitExecBranchHelper fc lenv (NatSet.union (freeIndicesSet 0 sa) (freeIndicesSet 0 sb)) u scrutTy innerTy
      (\p, hEnv, hb => build p hEnv sa sb (TargetIOReturn innerTy) hb) b1

  lowerTwoCtorMode : (m : ExecMode) -> Bool -> LowerCallbacks -> FC -> Name -> List (Term vars) ->
                     Term vars -> Term vars -> Term vars -> LocalEnv vars -> Ty -> FnBuilder ->
                     Core (Either FrontErr (ExecOut m)) -> LowerM (ExecOut m)
  lowerTwoCtorMode m isEither cb fc fullN preArgs aLazy bLazy scrutTm lenv innerTy b0 fallbackAct =
    matchTwoCtorControl isEither cb fc fullN preArgs aLazy bLazy scrutTm lenv b0 fallbackAct $ \sid, mLeft, c1, t1, aIn, bIn, u, b1 =>
      execTwoArm m fc lenv u (TSum sid) innerTy aIn bIn
        (\p, env, sA, sB, tgt, hb => emitTwoCtorSwitch cb fc mLeft c1 t1 sA sB p env tgt hb) b1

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
        Just (FnControl CtrlToPrim) => case (args, targetRetIO tgt) of
          ([tyTm, act, wTm], Just (ioTgt, retTy)) =>
            bindL (lowerTypeTerm callFc (substStaticEnv lenv tyTm)) $ \aTy =>
              if aTy == retTy then bindL (lowerExpr cb callFc lenv wTm TUnit b0) $ \(_, b1) => lowerTail cb callFc lenv act ioTgt b1
              else fallbackExpr
          _ => fallbackExpr
        Just (FnControl CtrlEither)     => case args of
          [t0, t1, t2, f, g, e] => matchTwoCtorControl True cb callFc fullN [t0, t1, t2, f, g] f g e lenv b0 fallbackExpr
                                     (\_, mL, c1, t1, aIn, bIn, u, b1 => emitTwoCtorSwitch cb callFc mL c1 t1 aIn bIn u lenv tgt b1)
          _ => fallbackExpr
        Just (FnControl CtrlMaybe)      => case args of
          [t0, t1, n, j, mTm] => matchTwoCtorControl False cb callFc fullN [t0, t1, n, j] n j mTm lenv b0 fallbackExpr
                                   (\_, mL, c1, t1, aIn, bIn, u, b1 => emitTwoCtorSwitch cb callFc mL c1 t1 aIn bIn u lenv tgt b1)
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
            PMDef _ pmArgs _ =>
              bindL (peelCallAction callFc fullN args lenv) $ \case
                PeelTerm unwrapped => lowerTail cb callFc lenv unwrapped tgt b0
                PeelExec uArgs actTm stTm [] => case targetRetIO tgt of
                  Just (ioTgt, retTy) => execTail callFc gdef uArgs actTm stTm retTy ioTgt
                  Nothing             => handlePmDef callFc fullN gdef pmArgs args
                _ => handlePmDef callFc fullN gdef pmArgs args
            _                 => fallbackExpr
    _ => fallbackExpr
    where
      targetRetIO : LowerTarget -> Maybe (LowerTarget, Ty)
      targetRetIO (TargetReturn t)    = Just (TargetIOReturn t, t)
      targetRetIO (TargetSubReturn t) = Just (TargetSubIOReturn t, t)
      targetRetIO _                   = Nothing

      fallbackExpr : Core (Either FrontErr RegionEnd)
      fallbackExpr =
        bindL (lowerExpr cb fc lenv tm (targetTy tgt) b0) $ \(vUid, b1) =>
          ok (YieldValue vUid, b1)

      execTail : FC -> GlobalDef -> List (Term vars) -> Term vars -> Term vars -> Ty -> LowerTarget -> Core (Either FrontErr RegionEnd)
      execTail callFc gdef callArgs actTm stTm retTy ioTgt = do
        stInert <- inertValue lenv stTm
        if not stInert then fallbackExpr
          else case !(retTypeOfCall gdef.type callArgs lenv >>= maybe (pure Nothing) extractUnitReceiptVal) of
            Nothing => fallbackExpr
            Just innerClosed =>
              bindL (lowerTypeTerm callFc innerClosed) $ \aTy =>
                if aTy == retTy
                  then bindL (lowerExpr cb callFc lenv stTm TUnit b0) $ \(_, b1) => lowerTail cb callFc lenv actTm ioTgt b1
                  else fallbackExpr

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
          then unfoldOverApp callFc gdef ar args lenv fallbackExpr (\nextTm => lowerTail cb callFc lenv nextTm tgt b0)
          else case tgt of
            TargetReturn retTy =>
              if length args == ar
                then do
                  -- Even a trusted equality can change the runtime representation of Fin.
                  if isJust (rewriteKind fullN)
                    then fallbackExpr
                    else
                      let doCall = case !(formedClosure retTy lenv tm) of
                            Just value => lowerTail cb callFc LNil value tgt b0
                            Nothing => bindL (partitionCallArgs {target=Just gdef} callFc ar gdef.type args lenv) $ \(sArgs, rtTerms, _) =>
                              bindL (cb.cbEnsureFn callFc fullN sArgs lenv args) $ \fnInfo =>
                              bindL (lowerRtArgList cb callFc rtTerms b0) $ \(aUids, b1) => do
                                marked <- noteTransport gdef args lenv b1
                                bindL (cb.cbTryRewriteTail callFc fullN args sArgs lenv aUids retTy marked) $ \case
                                  Just end => ok end
                                  Nothing  => finishNamedCall ExecTail callFc fnInfo aUids retTy marked
                      in case retTy of
                        TClosure cid =>
                          bindL (lowerInlineIOValue cb callFc lenv fullN args cid b0) $ \case
                            Just (u, b1) => ok (YieldValue u, b1)
                            Nothing      => doCall
                        _ => doCall
                else fallbackExpr
            _ => fallbackExpr
