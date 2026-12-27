-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Tail-position TT expression lowering (short-circuit booleans, crash, impossible,
||| let-bindings, beta-reductions, and tail calls).
module Front.Lower.Tail

import Algebra
import Libraries.Data.IntMap
import Libraries.Data.NameMap
import Libraries.Data.NatSet
import Core.Case.CaseTree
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
import Core.TT.Var
import Data.DPair
import Data.List
import Data.SortedMap
import Front.Builder
import Front.Diag
import Front.Lower.Audit
import Front.Lower.Call
import Front.Lower.Env
import Front.Lower.Expr
import Front.Lower.FnSig
import Front.Lower.Hooks
import Front.Lower.RelParam
import Front.Lower.State
import Front.Lower.SumType
import Front.Prims.Hooks
import Front.Prims.Types
import Core.Normalise
import UOp.Arena
import UOp.Op
import UOp.Typed
import UOp.Types

%default covering

-- Check the original telescope as well as the two physical operands.
-- Neither a closure hidden in a template capture nor an ordinary unary
-- function with the same representation establishes an IO action.
export
sequenceInputs : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} -> ClosedTerm -> List ParamClass -> Core Bool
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

bindActArgTy : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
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
-- after the first action, since forming it evaluates no user code. It is
-- its parameter and body, so the result is bound where the parameter is.
data FormationOrder : Scope -> Type where
  Fuse : RigCount -> (dom : Term vs) -> (body : Term (x :: vs)) -> FormationOrder vs
  FormFirst : FormationOrder vs

total
formationOrder : Term vs -> FormationOrder vs
formationOrder (Bind _ _ (Lam _ rig _ dom) body) = Fuse rig dom body
formationOrder (As _ _ _ p) = formationOrder p
formationOrder _ = FormFirst

total
0 applicationFormsFirst : (fc : FC) -> (fn, x : Term vs) ->
                          formationOrder (App fc fn x) = FormFirst
applicationFormsFirst _ _ _ = Refl

total
isLamVal : Term vars -> Bool
isLamVal tm = case formationOrder tm of
  Fuse {} => True
  FormFirst => False

hasRuntimePi : {0 vs : Scope} -> Term vs -> Bool
hasRuntimePi (Bind _ _ (Pi _ rig _ _) cod) = not (isErased rig) || hasRuntimePi cod
hasRuntimePi _ = False

-- Single boundary peel for IO/newtype constructors, `fromPrim`/`toPrim`, and
-- optionally including execution wrappers. Each must establish its token condition.
peelIOWrapper : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                Bool -> TokenScope vars -> Term vars -> Core (Maybe (Term vars))
peelIOWrapper includeUnwrap scope tm@(App {}) = case unwindApp tm of
  (Ref _ (DataCon _ _) dn, args) => case !(unwrapIOCon dn args) of
    Just (fnTm, cond) => (\okC => toMaybe okC fnTm) <$> condHoldsForDConArgs cond scope args
    Nothing => pure Nothing
  (Ref _ Func fn, args) => do
    fullN <- toFullNames fn
    case (classifyKnownFn fullN, args) of
      (Just (FnControl CtrlFromPrim), [_, fnTm]) => pure (Just fnTm)
      (Just (FnControl CtrlToPrim), [_, fnTm])   => pure (Just fnTm)
      _ => if not includeUnwrap then pure Nothing else peelIOUnwrapFn scope fullN args
  _ => pure Nothing
peelIOWrapper _ _ _ = pure Nothing

-- A closure can be formed without running its body. A constructor payload
-- needs this fact for every live operand before the action can be deferred.
data FormationSite = ClosureInput | ActionPayload

formedAt : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
           FormationSite -> TokenScope vs -> Term vs -> Core Bool
formedAt _ _ (Bind _ _ (Lam {}) _) = pure True
formedAt _ _ (TDelay {}) = pure True
formedAt _ (AtCall env) x@(Local {}) = inertValue env x
formedAt _ _ (Local {}) = pure True
formedAt _ _ (PrimVal {}) = pure True
formedAt ClosureInput _ (TType {}) = pure True
formedAt _ _ (Erased _ Placeholder) = pure True
formedAt _ _ (Ref _ (DataCon _ 0) _) = pure True
formedAt site scope (As _ _ _ p) = formedAt site scope p
formedAt ClosureInput _ (Ref _ Func fn) = do
  defs <- get Ctxt
  Just gd <- lookupCtxtExact fn defs.gamma | Nothing => pure False
  pure $ case gd.definition of PMDef _ (_ :: _) _ => hasRuntimePi gd.type; _ => False
formedAt site scope tm@(App {}) = case !(peelIOWrapper True scope tm) of
  Just inner => formedAt site scope inner
  Nothing => do
    ActionPayload <- pure site | _ => pure False
    let (Ref _ (DataCon tag ar) dn, args) = unwindApp tm | _ => pure False
    Just decl <- constructorDecl dn | Nothing => pure False
    True <- pure (ar == decl.ctorArity && tag == decl.ctorTag && length args == ar) | False => pure False
    allPiArgs (\_, rig, a => if isErased rig then pure True else formedAt site scope a) decl.telescope args
formedAt _ _ _ = pure False

captureStaticVal : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                   FC -> LocalEnv vars -> Term vars -> Core LocalVal
captureStaticVal fc lenv val = do
  prepVal <- prepareStatic lenv val
  let (cTm, caps) = abstractRuntimeLocals fc lenv prepVal
  pure (VStaticCap cTm caps)

deferBindLet : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> LocalEnv vars -> RigCount -> Term vars -> Term vars ->
               Term (x :: rest) -> FnBuilder -> LowerM {world} (LocalVal, FnBuilder)
deferBindLet cb fc lenv rig val ty sc b0 =
  if isErased rig || (not (isLinear rig) && not (NatSet.elem 0 (liveFreeIndicesSet 0 sc)))
    then bindLetArg cb fc lenv rig val ty sc b0
    else do
      synVal <- formedAt ClosureInput (AtCall lenv) val
      if not synVal || varUseCount 0 sc > 1
        then bindLocalArg cb fc lenv rig val ty b0
        else do
          ioTy <- if isLamVal val then pure True
                  else case val of
                    TDelay _ (MkDelaying _ ByElaborator) innerTy _ => isUnitStateAction (substStaticEnv lenv innerTy)
                    _ => isUnitStateAction (substStaticEnv lenv ty)
          if ioTy then (\lv => Right (lv, b0)) <$> captureStaticVal fc lenv val
            else bindLocalArg cb fc lenv rig val ty b0

unwrapDelayedArg : Term vars -> Maybe (Term vars)
unwrapDelayedArg (TDelay _ _ _ inner)  = Just inner
unwrapDelayedArg (As _ _ _ p)          = unwrapDelayedArg p
unwrapDelayedArg tm                    = unwrapDelayedLet tm

isTrivialLazy : Term vars -> Bool
isTrivialLazy (Local {})             = True
isTrivialLazy (Erased _ Placeholder) = True
isTrivialLazy (As _ _ _ p)           = isTrivialLazy p
isTrivialLazy _                      = False

data LazyBranch : Scope -> Type where
  LBDelayed : Term vars -> LazyBranch vars
  LBEager   : UOpId -> Maybe ClosHandle -> LazyBranch vars

||| An `%inline` body whose only case splits are 1-constructor `IO`/`PrimIO`
||| newtype unwrappings (such as Idris 2's inlined record projections like `runCore`).
data InlineBody : Scope -> Type where
  IBTerm     : Term vs -> InlineBody vs
  IBUnwrapIO : Core.TT.Var.Var vs -> Maybe (Term vs) -> (cargs : Scope) -> InlineBody (Scope.addInner vs cargs) -> InlineBody vs

extractInlineBody : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                    {0 t : Scoped} -> {0 vs : Scope} ->
                    Leaves t -> CaseTree' t vs -> Core (Maybe (InlineBody vs))
extractInlineBody leaf (STerm _ r) = do
  tm <- leafTerm leaf r
  pure (Just (IBTerm (replace {p = Term} (appendNilRightNeutral vs) tm)))
extractInlineBody {vs} leaf (Case idx p ty [ConCase cn 0 cargs sc]) = do
  fullC <- toFullNames cn
  False <- pure (isNil cargs) | True => pure Nothing
  Just unit <- (case classifyDataCon fullC of
    Just DCMkIO => pure (toMaybe (length cargs <= 2) Nothing)
    _ => do
      Just spec <- lookupIONewtypeCon fullC | Nothing => pure Nothing
      True <- pure (spec.fieldIdx == spec.numParams && length cargs <= S spec.numParams) | False => pure Nothing
      case spec.tokenCond of
        TokAlwaysUnit => pure (Just Nothing)
        TokParamUnit i _ => do
          raw <- leafTerm leaf ty
          let (Ref _ (TyCon _) n, args) = unwindApp (replace {p = Term} (appendNilRightNeutral vs) raw) | _ => pure Nothing
          True <- pure (!(toFullNames n) == spec.tyConName && length args == spec.numParams) | False => pure Nothing
          pure (Just <$> getAt i args)) | Nothing => pure Nothing
  map (IBUnwrapIO (MkVar p) unit cargs) <$> extractInlineBody leaf sc
extractInlineBody _ _ = pure Nothing

-- A projection under a case may refer to one of the original arguments.
-- A fresh field of an intervening case cannot establish a unit parameter.
admitInline : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
              TokenScope vars -> List (Term vars) -> Body vs -> Core (Maybe (InlineBody vs))
admitInline scope args body = do
  Just ib <- walkTree body extractInlineBody | Nothing => pure Nothing
  (\ok => toMaybe ok ib) <$> fits 0 ib
  where
    fits : {0 ws : Scope} -> Nat -> InlineBody ws -> Core Bool
    fits _ (IBTerm _) = pure True
    fits depth (IBUnwrapIO _ unit fields next) = do
      True <- (case unit of
        Nothing => pure True
        Just (Local _ _ i _) => if i < depth then pure False else condHoldsForFnArgs (Just (minus i depth)) scope args
        Just ty => condHoldsForFnArgs (Just 0) InBody [ty]) | False => pure False
      fits (depth + length fields) next

isInlineOrForward : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} -> GlobalDef -> Core Bool
isInlineOrForward gd = do
  False <- checksPayload !(toFullNames gd.fullname) gd | True => pure False
  if elem Inline gd.flags then pure True else case gd.definition of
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
        _            => False
      Just (FnControl CtrlMaybe) => case args of
        [_, _, n, j, _] => isJust (unwrapDelayedArg n) && isJust (unwrapDelayedArg j)
        _               => False
      Just (FnControl CtrlEither) => case args of
        [_, _, _, f, g, _] => isJust (unwrapDelayedArg f) && isJust (unwrapDelayedArg g)
        _                  => False
      _ => False
  _ => pure False
isExecBranchBody (IBUnwrapIO _ _ _ next) = isExecBranchBody next

inlineUseCount : Nat -> InlineBody vs -> Nat
inlineUseCount k (IBTerm rhs) = varUseCount k rhs
inlineUseCount k (IBUnwrapIO ref _ cargs next) =
  let n = length cargs
      fromField = if ref.varIdx == k then inlineUseCount (minus n 1) next else 0
  in fromField + inlineUseCount (k + n) next

withInlineBody : {0 vs : Scope} -> LocalEnv vs -> InlineBody vs ->
                 ({0 ws : Scope} -> LocalEnv ws -> Term ws -> r) -> Maybe r
withInlineBody env (IBTerm rhs) k = Just (k env rhs)
withInlineBody env (IBUnwrapIO ref _ cargs next) k =
  let lv = lookupLocal ref.varIdx env ref.varPrf
      vals = case cargs of
        [] => []
        _  => replicate (minus (length cargs) 1) VErased ++ [lv]
  in case prependLocalsExact cargs vals env of
       Just env' => withInlineBody env' next k
       Nothing   => Nothing

matchBindSpec : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                TokenScope vars -> Name -> List (Term vars) -> Core (Maybe (IOBindSpec, Term vars, Term vars))
matchBindSpec scope fullN args = do
  Just spec <- lookupIOBindFn fullN | Nothing => pure Nothing
  [act,k] <- pure (drop spec.actArgIdx args) | _ => pure Nothing
  True <- condHoldsForFnArgs spec.mUnitParamIdx scope args | False => pure Nothing
  pure (toMaybe (isLamVal k) (spec,act,k))

strictAction : ActionFacts
strictAction = Observed Nothing False

-- Moving the sole use to the first execution may not cross a strict operand.
firstOperand : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
               TokenScope vars -> (Nat -> Nat -> Bool) -> GlobalDef -> ActionFacts -> List (Term vars) -> Core (Maybe Nat)
firstOperand scope formed gd facts args = do
  Just p <- pure facts.firstRun | Nothing => pure Nothing
  ok <- allPiArgs (\i, rig, a => if formed i p || isErased rig then pure True else formedAt ClosureInput scope a) gd.type args
  pure (toMaybe ok p)

mutual
  -- Only the definition is shared. A back edge establishes no fact. Each
  -- occurrence still discharges its own token and argument obligations.
  inlineFacts : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                Name -> InlineBody vs -> Core ActionFacts
  inlineFacts fn ib = cachedNameMap (.inlineActions) (\f,s => { inlineActions $= f } s) fn $ do
    update LSt { inlineActions $= NameMap.insert fn strictAction }
    facts <- bodyFacts ib
    pure $ case facts.firstRun of
      Just p => if inlineUseCount p ib == 1 then facts else { firstRun := Nothing } facts
      Nothing => facts

  bodyFacts : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} -> InlineBody vs -> Core ActionFacts
  bodyFacts (IBTerm rhs) = actionFacts InBody rhs
  bodyFacts (IBUnwrapIO ref _ cargs next) = do
    facts <- bodyFacts next
    let n = length cargs
        liftSlot : Nat -> Maybe Nat
        liftSlot i = if i == minus n 1 then Just ref.varIdx else toMaybe (i >= n) (minus i n)
    pure ({ firstRun := (facts.firstRun >>= liftSlot) } facts)

  actionFacts : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                TokenScope vs -> Term vs -> Core ActionFacts
  actionFacts _ (Local _ _ i _) = pure (Observed (Just i) False)
  actionFacts _ (Bind _ _ (Lam {}) _) = pure (Observed Nothing True)
  actionFacts scope (As _ _ _ p) = actionFacts scope p
  actionFacts scope (TForce _ _ (TDelay _ _ _ inner)) = do
    facts <- actionFacts scope inner
    pure (Observed facts.firstRun False)
  actionFacts scope tm@(App {}) = do
    Nothing <- peelIOWrapper False scope tm | Just inner => actionFacts scope inner
    let (Ref _ Func fn, args) = unwindApp tm | _ => pure strictAction
    name <- toFullNames fn
    case (classifyKnownFn name, args) of
      (Just (FnControl CtrlIOPure), [_, x]) => Observed Nothing <$> formedAt ActionPayload scope x
      (Just (FnControl CtrlIOMap), [_, _, f, act]) => if isLamVal f then leading act else pure strictAction
      (Just (FnControl CtrlIfThenElse), [_, cnd, t, f]) => do
        Just ti <- pure (unwrapDelayedArg t) | Nothing => pure strictAction
        Just fi <- pure (unwrapDelayedArg f) | Nothing => pure strictAction
        True <- formedAt ActionPayload scope cnd | False => pure strictAction
        True <- arm ti | False => pure strictAction
        Observed Nothing <$> arm fi
      (Just (FnControl CtrlIOBind), _) => maybe (pure strictAction) (\(_,a,_) => leading a) !(matchBindSpec scope name args)
      (Just _, _) => pure strictAction
      (Nothing, _) => do
        Nothing <- peelIOUnwrapFn scope name args
          | Just act => do facts <- actionFacts scope act; pure (Observed facts.firstRun False)
        Nothing <- matchBindSpec scope name args | Just (_,act,_) => leading act
        Just gd <- lookupCtxtExact name (!(get Ctxt)).gamma | Nothing => pure strictAction
        let PMDef _ ps body = gd.definition | _ => pure strictAction
        True <- pure (length args == length ps && !(isInlineOrForward gd)) | False => pure strictAction
        Just ib <- admitInline scope args body | Nothing => pure strictAction
        facts <- inlineFacts name ib
        p <- firstOperand scope (==) gd facts args
        first <- case p >>= flip getAt args of
          Just act => (.firstRun) <$> actionFacts scope act
          Nothing => pure Nothing
        inert <- if facts.inertFormation then allPiArgs (\_,rig,a => if isErased rig then pure True else formedAt ActionPayload scope a) gd.type args else pure False
        pure (Observed first inert)
    where
      leading : Term vs -> Core ActionFacts
      leading act = do
        facts <- actionFacts scope act
        Observed facts.firstRun <$> formedAt ActionPayload scope act

      arm : Term vs -> Core Bool
      arm a = if !(formedAt ActionPayload scope a) then pure True else (.inertFormation) <$> actionFacts scope a
  actionFacts _ _ = pure strictAction

bindInlineArgs : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> LocalEnv vars -> Past -> InlineBody pmArgs ->
                 Maybe Nat -> Nat -> List (Term vars) -> FnBuilder ->
                 LowerM {world} (List LocalVal, FnBuilder)
bindInlineArgs _ _ _ _ _ _ _ [] b = ok ([], b)
bindInlineArgs cb fc lenv past ib mFirstExec pos (a :: as) b0 = do
  Just (_ ** (rig, dom, _, pass)) <- openPi past
    | _ => failE (refuse RefType fc "inline arity mismatch" "check inline definition type")
  if isErased rig
    then do
      let aClosed = substStaticEnv lenv a
      bindL (bindInlineArgs cb fc lenv !(pass aClosed) ib mFirstExec (S pos) as b0) $ \(rest, b1) =>
        ok (VStatic aClosed :: rest, b1)
    else do
      let uses = inlineUseCount pos ib
          isFirst = mFirstExec == Just pos && uses == 1
      deferVal <- if isLinear rig then pure False
                  else if isFirst then pure True
                  else if uses <= 1
                    then do
                      syn <- formedAt ClosureInput (AtCall lenv) a
                      if syn then pure True
                        else do
                          ioDom <- isUnitStateAction dom
                          if ioDom then (.inertFormation) <$> actionFacts (AtCall lenv) a else pure False
                    else pure False
      bindL (if deferVal
               then (\lv => Right (lv, b0)) <$> captureStaticVal fc lenv a
               else bindLocalArg cb fc lenv rig a (weakenClosed lenv dom) b0) $ \(lv, b1) =>
        bindL (bindInlineArgs cb fc lenv !(pass (case lv of VStatic t => t; _ => Erased fc Placeholder)) ib mFirstExec (S pos) as b1) $ \(rest, b2) =>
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
inlineBodyRefFuncs (IBUnwrapIO _ _ _ next) = inlineBodyRefFuncs next

||| Static acyclicity check on the `%inline` call graph. Because `bindInlineArgs`
||| never duplicates any runtime argument (`uses <= 1`), unfolding an `%inline`
||| function whose transitive `%inline` call graph is a finite DAG always
||| terminates (by multiset ordering on DAG height) without blocking nested
||| caller continuations such as sequential `do`-block binds.
isAcyclicInlineVisited : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                         List Name -> Name -> Core Bool
isAcyclicInlineVisited visited rawN = do
  fullN <- toFullNames rawN
  -- No path to a cycle is a fact of the name alone, so each answer is kept.
  if elem fullN visited then pure False else cachedNameMap (.inlineAcyclicMap) (\f, s => { inlineAcyclicMap $= f } s) fullN $ do
    defs <- get Ctxt
    Just gd <- lookupCtxtExact fullN defs.gamma | Nothing => pure True
    let PMDef _ pmArgs body = gd.definition | _ => pure True
    True <- pure (!(isInlineOrForward gd) || isNil pmArgs) | False => pure True
    Just ib <- walkTree body extractInlineBody | Nothing => pure True
    allM (isAcyclicInlineVisited (fullN :: visited)) (inlineBodyRefFuncs ib)

isAcyclicInline : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} -> Name -> Core Bool
isAcyclicInline = isAcyclicInlineVisited []

matchPureReceiptReturn : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                         TokenScope vars -> Term vars -> Core (Maybe (Term vars))
matchPureReceiptReturn scope tm = case unwindApp tm of
  (Ref _ (DataCon _ _) dn, args) => do
    fullD <- toFullNames dn
    case (classifyDataCon fullD, args) of
      (Just DCMkIORes, [_, valTm, Local _ _ 0 _]) => pure (Just valTm)
      _ => do
        Just spec <- lookupReceiptCon fullD | Nothing => pure Nothing
        True <- pure (length args == spec.dconArity) | False => pure Nothing
        Just (Local _ _ 0 _) <- pure (getAt spec.tokIdx args) | _ => pure Nothing
        if !(condHoldsForDConArgs spec.tokenCond scope args) then pure (getAt spec.valIdx args) else pure Nothing
  _ => pure Nothing

-- A call that forms a pure action: its arity, the parameter the action returns,
-- and the one that must be the unit state. Every other parameter is erased, at
-- each step, since a runtime argument the action leaves out is still evaluated.
pureOperand : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
              List Name -> Name -> Core (Maybe (Nat, Nat, Maybe Nat))
pureOperand path fn = do
  fullN <- toFullNames fn
  False <- pure (elem fullN path) | True => pure Nothing
  case classifyKnownFn fullN of
    Just (FnControl CtrlIOPure) => pure (Just (2, 1, Nothing))
    _ => do
      defs <- get Ctxt
      Just gd <- lookupCtxtExact fullN defs.gamma | Nothing => pure Nothing
      True <- isInlineOrForward gd | False => pure Nothing
      let PMDef _ pmArgs body = gd.definition | _ => pure Nothing
      Just (x, unit) <- walkTree body (\leaf, tree => case tree of
        STerm _ rhs => leafTerm leaf rhs >>= returned fullN
        _ => pure Nothing) | Nothing => pure Nothing
      (\sole => if sole then Just (length pmArgs, x, unit) else Nothing) <$> checkRigs False (length pmArgs) x x gd.type
  where
    param : List (Term ws) -> Nat -> Maybe Nat
    param args i = case getAt i args of Just (Local _ _ v _) => Just v; _ => Nothing

    returned : {0 ws : Scope} -> Name -> Term ws -> Core (Maybe (Nat, Maybe Nat))
    returned here rhs = case unwindApp rhs of
      (Ref _ Func target, args) => do
        Just (ar, x, unit) <- pureOperand (here :: path) target | Nothing => pure Nothing
        pure (if length args == ar then MkPair <$> param args x <*> traverse (param args) unit else Nothing)
      (Ref _ (DataCon _ _) dn, args) => do
        Just (Bind _ _ (Lam {}) sc, cond) <- unwrapIOCon dn args | _ => pure Nothing
        Just unit <- pure (case cond of TokAlwaysUnit => Just Nothing; TokParamUnit _ p => Just <$> param args p)
          | Nothing => pure Nothing
        Just (Local _ _ (S x) _) <- matchPureReceiptReturn (maybe InBody UnderState unit) sc | _ => pure Nothing
        pure (Just (x,unit))
      _ => pure Nothing

unwrapPureAction : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                   LocalEnv vars -> Term vars -> Core (Maybe (Term vars))
unwrapPureAction lenv tm = do
  let (Ref _ Func fn, args) = unwindApp tm | _ => pure Nothing
  Just (ar, x, unit) <- pureOperand [] fn | Nothing => pure Nothing
  pure (if length args == ar && !(condHoldsForFnArgs unit (AtCall lenv) args) then getAt x args else Nothing)

matchExecBind : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                Name -> GlobalDef -> LocalEnv vars -> List (Term vars) ->
                Core (Maybe (ClosedTerm, Term vars, Term vars))
matchExecBind fullN gdef lenv args = case !(matchBindSpec (AtCall lenv) fullN args) of
  Just (bspec, act, k) => map (\aClosed => (aClosed, act, k)) <$> bindActArgTy gdef (take bspec.actArgIdx args) lenv
  Nothing => pure Nothing

enterUnitAction : FC -> ClosHandle -> NatSet -> LocalEnv ws -> FnBuilder ->
                  (LocalEnv ws -> FnBuilder -> Core (Either FrontErr RegionEnd)) ->
                  LowerM (Maybe (UOpId, FnBuilder))
enterUnitAction fc h freeSet env b0 runBody =
  let (captured, install) = prepareCaptures freeSet env in
  bindL (pure (enterLambda (fcToLoc fc) h captured b0)) $ \case
    (_ :: capParamUids, b1) =>
      bindL (openCaptures b1 (install capParamUids)) $ \inner =>
      bindL (runBody inner b1) $ \term =>
        map Just <$> pure (finishBody (fcToLoc fc) term)
    _ => failE (ErrInternal (builderFnName b0) Misfit)

emitFusedBind : FC -> ClosHandle -> LocalEnv vars -> Term vars -> LocalVal -> FnBuilder ->
                (LocalEnv [MN (known Kx) 0, MN (known Kx) 1] -> FnBuilder -> Core (Either FrontErr RegionEnd)) ->
                LowerM (Maybe (UOpId, FnBuilder))
emitFusedBind fc h lenv k firstLV b1 runK = do
  kLV <- captureStaticVal fc lenv k
  let bindEnv : LocalEnv [MN (known Kx) 0, MN (known Kx) 1]
      bindEnv = LCons firstLV (LCons kLV LNil)
  enterUnitAction fc h (NatSet.insert 0 (NatSet.insert 1 NatSet.empty)) bindEnv b1 runK

lowerArm : FnBuilder -> (FnBuilder -> Core (Either FrontErr RegionEnd)) -> LowerM (RegionId, FnBuilder)
lowerArm b0 build = bindL (build (enterArm b0)) (\re => finishSubRegionM re)

mutual
  prepLazyBranch : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> LocalEnv vars -> Term vars -> LowerTarget ->
                   FnBuilder -> LowerM {world} (LazyBranch vars, FnBuilder)
  prepLazyBranch cb fc lenv tm tgt b0 =
    case unwrapDelayedArg tm of
      Just inner => ok (LBDelayed inner, b0)
      Nothing =>
        if isTrivialLazy tm then ok (LBDelayed (TForce fc LLazy tm), b0)
        else case tgt of
          TargetIOReturn innerTy => eagerIO innerTy
          TargetReturn _ => bindL (lowerExprU cb fc lenv tm (TMemo (targetTy tgt)) b0) $ \(mUid, b1) => ok (LBEager mUid Nothing, b1)
    where
      eagerIO : Ty -> Core (Either FrontErr (LazyBranch vars, FnBuilder))
      eagerIO innerTy =
        bindL (ensureClosHandle (RuntimeBinder TUnit Owned) innerTy) $ \h =>
        bindL (lowerExprU cb fc lenv tm (TMemo (TClosure h.closId)) b0) $ \(mUid, b1) => ok (LBEager mUid (Just h), b1)

  runLazyBranch : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> LocalEnv vars -> LazyBranch vars -> LowerTarget ->
                  FnBuilder -> LowerM {world} RegionEnd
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

  runActionClos : (m : CallDest) -> FC -> Ty -> (Ty -> Core (Either FrontErr (UOpId, FnBuilder))) ->
                  LowerM (CallOut m)
  runActionClos m loc innerTy mkAct =
    bindL (ensureClosHandle (RuntimeBinder TUnit Owned) innerTy) $ \h =>
    bindL (mkAct (TClosure h.closId)) $ \(actU, b1) =>
      let (wU, b2) = emitConst CUnit b1
      in map (liftCallOut m) <$> emitApplyHandleM loc h actU [wU] b2

  lowerExecFallback : {0 world : CheckedWorld} -> (m : CallDest) -> LowerCallbacks world -> FC -> LocalEnv vars -> Term vars -> Ty -> FnBuilder ->
                      LowerM {world} (CallOut m)
  lowerExecFallback m cb fc lenv tm innerTy b0 =
    runActionClos m fc innerTy (\ty => lowerExprU cb fc lenv tm ty b0)

  lowerExecMode : {0 world : CheckedWorld} -> (m : CallDest) -> LowerCallbacks world -> FC -> LocalEnv vars -> Term vars -> Ty -> FnBuilder ->
                  LowerM {world} (CallOut m)
  lowerExecMode m cb fc lenv (Bind _ _ (Let _ rig val ty) sc) innerTy b0 =
    bindL (deferBindLet cb fc lenv rig val ty sc b0) $ \(lv, b1) => lowerExecMode m cb fc (LCons lv lenv) sc innerTy b1
  lowerExecMode m cb fc lenv (Bind _ _ (PLet _ rig val ty) sc) innerTy b0 =
    bindL (deferBindLet cb fc lenv rig val ty sc b0) $ \(lv, b1) => lowerExecMode m cb fc (LCons lv lenv) sc innerTy b1
  lowerExecMode m cb fc lenv (Bind _ _ (Lam {}) sc) innerTy b0 =
    let (wU, b1) = emitConst CUnit b0
        env1 = LCons (VRuntime wU TUnit) lenv
    in lowerAtDest m cb fc env1 (fromMaybe sc !(matchPureReceiptReturn (AtCall env1) sc)) innerTy b1
  lowerExecMode m cb fc lenv (TForce _ r inner) innerTy b0 =
    let forceFallback = lowerExecFallback m cb fc lenv (TForce fc r inner) innerTy b0 in
    case unwrapDelayedArg inner of
      Just body => lowerExecMode m cb fc lenv body innerTy b0
      Nothing => case inner of
        Local _ _ idx p => case lookupLocal idx lenv p of
          VStatic sTm => maybe forceFallback (\body => lowerExecMode m cb fc lenv (weakenClosed lenv body) innerTy b0) (unwrapDelayedArg sTm)
          VStaticCap capTm capVals =>
            peelCapLams lenv (weakenClosed lenv capTm) capVals [] $ \extEnv, bodyTm, _ =>
              maybe (lowerExecFallback m cb fc extEnv (TForce fc r bodyTm) innerTy b0)
                    (\body => lowerExecMode m cb fc extEnv body innerTy b0) (unwrapDelayedArg bodyTm)
          _ => forceFallback
        _ => forceFallback
  lowerExecMode m cb fc lenv (As _ _ _ p) innerTy b0 = lowerExecMode m cb fc lenv p innerTy b0
  lowerExecMode DestTail _ fc _ (Erased _ Impossible) _ b0 = do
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
      peelIOWrapper False (AtCall lenv) tm >>= maybe fallback (\fnTm => lowerExecMode m cb fc lenv fnTm innerTy b0)
    (Ref rfc Func fn, args) => do
      st0 <- get LSt; fullN <- toFullNames fn
      let callFc = pickCallFc st0 fc rfc
      Just binding <- resolveCall st0 fullN | Nothing => fallback
      case binding of
        Left (_ ** Crash) => case m of
          DestTail => lowerCrashTail cb callFc lenv args b0
          DestExpr => fallback
        Left _ => fallback
        Right call => case knownCall call of
          Just (FnControl ctrl) => case (ctrl, args) of
            (CtrlFromPrim, [_, fnTm])      => lowerExecMode m cb callFc lenv fnTm innerTy b0
            (CtrlToPrim, [_, fnTm])        => lowerExecMode m cb callFc lenv fnTm innerTy b0
            (CtrlIOPure, [_, xTm])         => lowerAtDest m cb callFc lenv xTm innerTy b0
            (CtrlIOBind, [t0, t1, act, k])    => bindThen False callFc (resultOf fullN [t0, t1]) act k
            (CtrlIOMap, [t0, t1, fTm, actTm]) => bindThen True callFc (resultOf fullN [t0, t1, fTm]) actTm fTm
            (CtrlIfThenElse, [_, c, t, f]) => execIf callFc c t f
            (CtrlEither, [t0, t1, t2, f, g, e]) => lowerTwoCtorMode m True cb callFc fullN [t0, t1, t2, f, g] f g e lenv innerTy b0 fallback
            (CtrlMaybe, [t0, t1, n, j, mTm])    => lowerTwoCtorMode m False cb callFc fullN [t0, t1, n, j] n j mTm lenv innerTy b0 fallback
            _ => fallback
          Just (FnHook hook) =>
            if isDirectPrimIOHook hook
              then lowerHookAtDest m cb callFc call (args ++ [PrimVal callFc WorldVal]) lenv innerTy b0
              else fallback
          Just _ => fallback
          Nothing => do
            let gdef = call.callee
            False <- checksPayload fullN gdef | True => fallback
            case gdef.definition of
              ExternDef ar => do
                -- Supply the action's World only for a bare PrimIO value.
                let actuals = if ar == S (length args) then args ++ [PrimVal callFc WorldVal] else args
                map (liftCallOut m) <$> lowerForeign cb callFc call actuals lenv innerTy b0
              ForeignDef _ _ => map (liftCallOut m) <$> lowerForeign cb callFc call
                                    (args ++ [PrimVal callFc WorldVal]) lenv innerTy b0
              PMDef _ pmArgs body => case !(peelIOUnwrapFn (AtCall lenv) fullN args) of
                Just actTm => lowerExecMode m cb callFc lenv actTm innerTy b0
                Nothing => case !(matchExecBind fullN gdef lenv args) of
                  Just (aClosed, act, k) => bindThen False callFc (pure (Just aClosed)) act k
                  Nothing =>
                    let ar = length pmArgs in
                    if length args == ar then
                        let callNormal = bindL (partitionCallArgs {target=Just gdef} callFc ar gdef args lenv) $ \(params, rtTerms) =>
                                           if !(isUnitStateAction params.result)
                                             then bindL (cb.cbEnsureFnIO callFc call params lenv args) $ \fnInfo => execute callFc gdef args fnInfo rtTerms
                                             else execViaPartitioned callFc call args [] params rtTerms
                        in tryUnfoldInlineIO cb callFc lenv fullN gdef pmArgs body args b0 callNormal
                             (\ib => do
                                Just retT <- map restOf <$> typePast False gdef.type args lenv | Nothing => pure Nothing
                                True <- isUnitStateAction retT | False => pure Nothing
                                facts <- inlineFacts fullN ib
                                mFirstOk <- firstOperand (AtCall lenv) (<=) gdef facts args
                                canUnfold <- if isJust mFirstOk || facts.inertFormation then pure True else isExecBranchBody ib
                                pure (if canUnfold then Just mFirstOk else Nothing))
                             (\finalEnv, rhsTm, b1 => withInlineCallSite callFc gdef (lowerExecMode m cb callFc finalEnv rhsTm innerTy b1))
                    else if S (length args) == ar then
                      lowerAtDest m cb callFc lenv (App callFc tm (PrimVal callFc WorldVal)) innerTy b0
                    else if length args > ar then
                      let (callArgs, extraArgs) = splitAt ar args in
                      bindL (partitionCallArgs callFc ar gdef callArgs lenv) $ \(params, rtTerms) =>
                        case !(unfoldStaticBind callFc gdef rtTerms callArgs extraArgs lenv) of
                          Just nextTm => withInlineCallSite callFc gdef (lowerExecMode m cb callFc lenv nextTm innerTy b0)
                          Nothing => execViaPartitioned callFc call callArgs extraArgs params rtTerms
                    else fallback
              _ => fallback
    _ => fallback
    where
      fallback : Core (Either FrontErr (CallOut m))
      fallback = lowerExecFallback m cb fc lenv tm innerTy b0

      execViaPartitioned : FC -> SourceCall world -> List (Term vars) -> List (Term vars) ->
                           Params -> List RtArg -> Core (Either FrontErr (CallOut m))
      execViaPartitioned loc call callArgs extraArgs params rtTerms =
        runActionClos m loc innerTy (\ty => lowerPartitionedPm cb loc call callArgs extraArgs params rtTerms lenv ty b0)

      execIf : FC -> Term vars -> Term vars -> Term vars -> Core (Either FrontErr (CallOut m))
      execIf ifc c t f = case m of
        DestTail => lowerIfThenElse cb ifc c t f lenv (TargetIOReturn innerTy) b0
        DestExpr => case (unwrapDelayedArg t, unwrapDelayedArg f) of
          (Just ti, Just fi) =>
            bindL (lowerExpr cb ifc lenv c TBool b0) $ \(cUid, b1) =>
              execTwoArm DestExpr ifc lenv cUid TBool innerTy ti fi
                (\fnInfo, cP, capParams, initEq, hEnv, sT, sF, bTgt, hb0 =>
                  bindL (cb.cbLowerTail ifc hEnv sT bTgt (enterArm hb0)) $ \(tEnd ** tOk) =>
                  case checkE (finishSubRegion tEnd) of
                    Left err => failE (ErrInternal (builderFnName (snd tEnd)) (Misbuilt (show err)))
                    Right (Element (tArm, hb1) tClosed) =>
                      bindL (cb.cbLowerTail ifc hEnv sF bTgt (enterArm hb1)) $ \(fEnd ** fOk) =>
                      case checkE (finishSubRegion fEnd) of
                        Left err => failE (ErrInternal (builderFnName (snd fEnd)) (Misbuilt (show err)))
                        Right (Element (fArm, hb2) fClosed) =>
                          ok ((BranchOn cP [(1, tArm)] fArm, hb2) **
                              (\body, infoEq, sealed =>
                                DerivedBranchBool (rewrite infoEq in initEq) tOk tClosed fOk fClosed sealed))) b1
          _ => lowerExecFallback DestExpr cb fc lenv tm innerTy b0

      -- A bare primitive action is fresh. A named or previously shared
      -- thunk still needs its ordinary application and memo protocol.
      execute : FC -> GlobalDef -> List (Term vars) -> FnInfo -> List RtArg ->
                Core (Either FrontErr (CallOut m))
      execute loc gdef callArgs info actuals = do
        let ordinary = bindL (lowerRtArgList cb loc actuals (map fst info.paramTys) b0) $ \(ids, raw) => do
                          b1 <- noteTransport gdef callArgs lenv raw
                          finishCallDest m loc info ids innerTy b1
        case (actuals, info.paramTys) of
          ([RtExpr env action], [_]) => do
            let (Ref _ Func n, supplied) = unwindApp action | _ => ordinary
            True <- pure (info.retTy == innerTy) | _ => ordinary
            st <- get LSt
            Just RunAction <- pure (SortedMap.lookup info.fnId st.actionFlows) | _ => ordinary
            name <- toFullNames n
            Just pCall <- fileCall name | Nothing => ordinary
            Just (FnHook hook) <- pure (knownCall pCall) | _ => ordinary
            True <- pure (isDirectPrimIOHook hook) | _ => ordinary
            True <- primitiveAction pCall (length supplied) | _ => ordinary
            lowerExecMode m cb loc env action innerTy b0
          ([RtExpr env action, RtExpr scope (TDelay _ _ ty next)], [(_, Owned), (_, Owned)]) => do
            True <- pure (info.retTy == innerTy) | _ => ordinary
            st <- get LSt
            Just RunThen <- pure (SortedMap.lookup info.fnId st.actionFlows) | _ => ordinary
            True <- isUnitStateAction (substStaticEnv scope ty) | _ => ordinary
            bindL (lowerExecMode DestExpr cb loc env action TUnit b0) $ \(_,b1) =>
              lowerExecMode m cb loc scope next innerTy b1
          _ => ordinary

      resultOf : Name -> List (Term vars) -> Core (Maybe ClosedTerm)
      resultOf fnN actuals = do
        defs <- get Ctxt
        Just gd <- lookupCtxtExact fnN defs.gamma | Nothing => pure Nothing
        bindActArgTy gd actuals lenv

      -- A continuation's body stays in its own scope. Moving it under the
      -- result would copy the rest of a `do` block at each of its actions.
      bindThen : (isPure : Bool) -> FC -> Core (Maybe ClosedTerm) -> Term vars -> Term vars ->
                 Core (Either FrontErr (CallOut m))
      bindThen isPure bfc resultTy act k = do
        Fuse rig dom body <- pure (formationOrder k) | FormFirst => fallback
        Just aClosed <- resultTy | Nothing => fallback
        bindL (lowerTypeTerm bfc aClosed) $ \aTy =>
          bindL (lowerExecMode DestExpr cb bfc lenv act aTy b0) $ \(xUid, b1) =>
            let env' = LCons {x = MN (known Kx) 0} (VRuntime xUid aTy) lenv in
            if isPure then lowerAtDest m cb bfc env' (App bfc (weaken k) (Local bfc Nothing 0 First)) innerTy b1
              else bindL (deferBindLet cb bfc env' rig (Local bfc Nothing 0 First) (weaken dom) body b1) $ \(lv, b2) =>
                     lowerExecMode m cb bfc (LCons lv lenv) body innerTy b2

  tryUnfoldInlineIO : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> LocalEnv vars -> Name -> GlobalDef -> (pmArgs : Scope) ->
                      Body pmArgs -> List (Term vars) -> FnBuilder ->
                      Core (Either FrontErr r) ->
                      (InlineBody pmArgs -> Core (Maybe (Maybe Nat))) ->
                      ({0 ws : Scope} -> LocalEnv ws -> Term ws -> FnBuilder -> Core (Either FrontErr r)) ->
                      LowerM {world} r
  tryUnfoldInlineIO cb fc lenv fullN gdef pmArgs body args b0 onMiss checkBody onHit = do
    st0 <- get LSt
    if length args /= length pmArgs || not !(isInlineOrForward gdef)
       || (isUserFC st0.userMods gdef.location && not st0.activeFn.inUserCode) || not !(isAcyclicInline fullN)
      then onMiss
      else case !(admitInline (AtCall lenv) args body) of
        Nothing => onMiss
        Just ib => case !(checkBody ib) of
          Nothing => onMiss
          Just mFirstOk =>
            bindL (bindInlineArgs cb fc lenv (begin !(toFullNames gdef.type)) ib mFirstOk 0 args b0) $ \(vals, b1) =>
              case prependLocalsExact pmArgs vals LNil of
                Nothing => onMiss
                Just env0 =>
                  let initEnv : LocalEnv pmArgs = replace {p = LocalEnv} (appendNilRightNeutral pmArgs) env0 in
                  fromMaybe onMiss (withInlineBody initEnv ib (\finalEnv, rhsTm => onHit finalEnv rhsTm b1))

  public export
  lowerExecIO : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> LocalEnv vars -> Term vars -> Ty -> FnBuilder -> LowerM {world} (UOpId, FnBuilder)
  lowerExecIO = lowerExecMode DestExpr

  ||| Single unified value-position lowering for unit-state binds (`io_bind`,
  ||| `Prelude.IO.(>>=)`, `Linear.ST.stBind`) and `%inline` pure-action combinators
  ||| into one outer unit-token closure whose body runs in `DestTail`.
  ||| Preserves eager `io_pure`/`pureST` evaluation, syntactic-value `act` deferral,
  ||| and strict CBV for all non-value operands before closure creation.
  public export
  lowerInlineIOValue : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> LocalEnv vars -> SourceCall world -> List (Term vars) ->
                       Nat -> FnBuilder -> LowerM {world} (Maybe (UOpId, FnBuilder))
  lowerInlineIOValue cb fc lenv call args cid b0 =
    bindL (requireClosHandle fc cid) $ \h =>
      if h.closBinder /= RuntimeBinder TUnit Owned then ok Nothing
      else do
        let fullN = declarationName call.origin
            gdef  = call.callee
        False <- checksPayload fullN gdef | True => ok Nothing
        case !(matchExecBind fullN gdef lenv args) of
          Just (aClosed, act, k) =>
            bindL (lowerTypeTerm fc aClosed) $ \aTy => do
              case !(unwrapPureAction lenv act) of
                Just xTm =>
                  bindL (lowerExprU cb fc lenv xTm aTy b0) $ \(xUid, b1) =>
                    emitFusedBind fc h lenv k (VRuntime xUid aTy) b1 $ \innerEnv, b2 =>
                      lowerExecMode DestTail cb fc innerEnv (App fc (Local fc Nothing 1 (Later First)) (Local fc Nothing 0 First)) h.retTy b2
                Nothing =>
                  bindL (ensureClosHandle (RuntimeBinder TUnit Owned) aTy) $ \actH => do
                    bindL (if !(formedAt ClosureInput (AtCall lenv) act)
                             then (\lv => Right (lv, b0)) <$> captureStaticVal fc lenv act
                             else bindL (lowerExprU cb fc lenv act (TClosure actH.closId) b0) $ \(u, b1) =>
                                    ok (VRuntime u (TClosure actH.closId), b1)) $ \(actLV, b1) =>
                      emitFusedBind fc h lenv k actLV b1 $ \innerEnv, b2 =>
                        bindL (lowerExecMode DestExpr cb fc innerEnv (Local fc Nothing 0 First) aTy b2) $ \(xUid, b3) =>
                          let kEnv = LCons {x = MN (known Kx) 2} (VRuntime xUid aTy) innerEnv in
                          lowerExecMode DestTail cb fc kEnv (App fc (Local fc Nothing 2 (Later (Later First))) (Local fc Nothing 0 First)) h.retTy b3
          Nothing => case gdef.definition of
            PMDef _ pmArgs body =>
              tryUnfoldInlineIO cb fc lenv fullN gdef pmArgs body args b0 (ok Nothing)
                     (\ib => (\facts => toMaybe facts.inertFormation Nothing) <$> inlineFacts fullN ib)
                     (\finalEnv, rhsTm, b1 => do
                        source <- prepareStatic finalEnv rhsTm
                        enterUnitAction fc h (freeIndicesSet 0 source) finalEnv b1 $ \innerEnv, b2 =>
                          withInlineCallSite fc gdef (lowerExecMode DestTail cb fc innerEnv source h.retTy b2))
            _ => ok Nothing

  lowerShortCircuitBool : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> Bool -> Term vars -> Term vars -> LocalEnv vars ->
                          LowerTarget -> FnBuilder -> LowerM {world} RegionEnd
  lowerShortCircuitBool cb fc isAnd lhsTm rhsTm lenv tgt b0 =
    bindL (lowerExpr cb fc lenv lhsTm TBool b0) $ \(lUid, b1) =>
    bindL (prepLazyBranch cb fc lenv rhsTm tgt b1) $ \(rhsBr, b1a) =>
    bindL (lowerArm b1a (\ba => let (v, bb) = emitConst (CBool (not isAnd)) ba in ok (YieldValue v, bb))) $ \(shortArm, b4) =>
    bindL (lowerArm b4 (\ba => runLazyBranch cb fc lenv rhsBr tgt ba)) $ \(rhsArm, b7) =>
      let (tArm, fArm) = if isAnd then (rhsArm, shortArm) else (shortArm, rhsArm)
      in ok (BranchOn lUid [(1, tArm)] fArm, b7)

  lowerIfThenElse : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> Term vars -> Term vars -> Term vars -> LocalEnv vars ->
                    LowerTarget -> FnBuilder -> LowerM {world} RegionEnd
  lowerIfThenElse cb fc condTm tTm fTm lenv tgt b0 =
    bindL (lowerExpr cb fc lenv condTm TBool b0) $ \(cUid, b1) =>
    bindL (prepLazyBranch cb fc lenv tTm tgt b1) $ \(tBr, b1a) =>
    bindL (prepLazyBranch cb fc lenv fTm tgt b1a) $ \(fBr, b1b) =>
    bindL (lowerArm b1b (\ba => runLazyBranch cb fc lenv tBr tgt ba)) $ \(tArm, b4) =>
    bindL (lowerArm b4 (\ba => runLazyBranch cb fc lenv fBr tgt ba)) $ \(fArm, b7) =>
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
        Just si => case (si.ctors, si.origin) of
          ([c0, c1], Nominal _) =>
            ok (if not c0.isImpossible && not c1.isImpossible && c0.ctorId == 0 && c1.ctorId == 1 then Just (sid, c0, c1) else Nothing)
          _ => ok Nothing
        _ => ok Nothing
      _ => ok Nothing

  emitTwoCtorSwitch : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> Maybe (CtorInfo, Ty) -> CtorInfo -> Ty ->
                      Term vars -> Term vars -> UOpId -> LocalEnv vars -> LowerTarget ->
                      FnBuilder -> LowerM {world} RegionEnd
  emitTwoCtorSwitch cb fc mLeft c1 ty1 arm0Tm arm1Tm scrutUid lenv tgt b0 =
    let runField : CtorInfo -> Ty -> Term vars -> FnBuilder -> Core (Either FrontErr RegionEnd)
        runField ci ty fnTm ba =
          bindL (pure (emitField (fcToLoc fc) ci 0 scrutUid ba)) $ \(fUid, bb) =>
            lowerTail cb fc (LCons {x = MN (known Kx) 0} (VRuntime fUid ty) lenv) (App fc (weaken fnTm) (Local fc Nothing 0 First)) tgt bb
    in bindL (pure (emitTag (fcToLoc fc) scrutUid b0)) $ \(tagUid, b1) =>
       bindL (lowerArm b1 (maybe (\ba => lowerTail cb fc lenv arm0Tm tgt ba) (\(c0, t0) => runField c0 t0 arm0Tm) mLeft)) $ \(arm0, b2) =>
       bindL (lowerArm b2 (runField c1 ty1 arm1Tm)) $ \(arm1, b3) =>
         ok (BranchOn tagUid [(0, arm0)] arm1, b3)

  matchTwoCtorControl : {0 world : CheckedWorld} -> Bool -> LowerCallbacks world -> FC -> Name -> List (Term vars) -> Term vars -> Term vars -> Term vars ->
                        LocalEnv vars -> FnBuilder -> Core (Either FrontErr r) ->
                        (Nat -> Maybe (CtorInfo, Ty) -> CtorInfo -> Ty -> Term vars -> Term vars -> UOpId -> FnBuilder -> Core (Either FrontErr r)) ->
                        LowerM {world} r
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

  emitTwoCtorSwitchCertified : {0 world : CheckedWorld} -> LowerCallbacks world -> FC ->
                               Maybe (CtorInfo, Ty) -> CtorInfo -> Ty ->
                               Term vars -> Term vars -> (fnInfo : FnInfo) ->
                               (scrutP : UOpId) -> (capParams : List UOpId) ->
                               (0 initEq : initFnBuilder fnInfo = (scrutP :: capParams, b0)) ->
                               LocalEnv vars -> (innerTy : Ty) -> (b0 : FnBuilder) ->
                               LowerM {world} (end : RegionEnd **
                                 (0 mkAcc : (body : BuiltBody) -> (0 _ : bodyInfo body = fnInfo) ->
                                            (0 _ : finishRoot end = Right body) -> Accounted world body))
  emitTwoCtorSwitchCertified cb fc mLeft c1 ty1 arm0Tm arm1Tm fnInfo scrutP capParams initEq lenv innerTy b0 =
    let loc = fcToLoc fc
        tgt = TargetIOReturn innerTy
        runArm0 : (bIn : FnBuilder) -> Core (Either FrontErr (aEnd : RegionEnd ** TwoCtorBranchArm world loc scrutP innerTy bIn aEnd))
        runArm0 bIn = case mLeft of
          Nothing =>
            bindL (cb.cbLowerTail fc lenv arm0Tm tgt bIn) $ \(aEnd ** aOk) =>
              ok (aEnd ** ArmDirect aOk)
          Just (c0, t0) =>
            case checkE (emitField loc c0 0 scrutP bIn) of
              Left err => failE err
              Right (Element (fUid, bb) fieldOk) =>
                bindL (cb.cbLowerTail fc (LCons {x = MN (known Kx) 0} (VRuntime fUid t0) lenv)
                         (App fc (weaken arm0Tm) (Local fc Nothing 0 First)) tgt bb) $ \(aEnd ** aOk) =>
                  ok (aEnd ** ArmField fieldOk aOk)
        runArm1 : (bIn : FnBuilder) -> Core (Either FrontErr (bEnd : RegionEnd ** TwoCtorBranchArm world loc scrutP innerTy bIn bEnd))
        runArm1 bIn =
          case checkE (emitField loc c1 0 scrutP bIn) of
            Left err => failE err
            Right (Element (fUid, bb) fieldOk) =>
              bindL (cb.cbLowerTail fc (LCons {x = MN (known Kx) 0} (VRuntime fUid ty1) lenv)
                       (App fc (weaken arm1Tm) (Local fc Nothing 0 First)) tgt bb) $ \(bEnd ** bOk) =>
                ok (bEnd ** ArmField fieldOk bOk)
    in case checkE (emitTag loc scrutP b0) of
         Left err => failE err
         Right (Element (tagUid, b1) tagged) =>
           bindL (runArm0 (enterArm b1)) $ \(aEnd ** aArm) =>
           case checkE (finishSubRegion aEnd) of
             Left err => failE (ErrInternal (builderFnName (snd aEnd)) (Misbuilt (show err)))
             Right (Element (arm0, b2) aClosed) =>
               bindL (runArm1 (enterArm b2)) $ \(bEnd ** bArm) =>
               case checkE (finishSubRegion bEnd) of
                 Left err => failE (ErrInternal (builderFnName (snd bEnd)) (Misbuilt (show err)))
                 Right (Element (arm1, b3) bClosed) =>
                   ok ((BranchOn tagUid [(0, arm0)] arm1, b3) **
                       (\body, infoEq, sealed =>
                         DerivedBranchTwoCtor (rewrite infoEq in initEq) tagged aArm aClosed bArm bClosed sealed))

  ||| Emit a function for a non-tail `ifThenElse`, `either` or `maybe` action,
  ||| so it lowers by `OpSwitch` with no closure and one continuation.
  emitExecBranchHelper : {0 world : CheckedWorld} -> FC -> LocalEnv vars -> NatSet -> UOpId -> Ty -> Ty ->
                         ((fnInfo : FnInfo) -> (scrutP : UOpId) -> (capParams : List UOpId) ->
                          (bInit : FnBuilder) -> (0 initEq : initFnBuilder fnInfo = (scrutP :: capParams, bInit)) ->
                          LocalEnv vars ->
                          Core (Either FrontErr (end : RegionEnd **
                            (0 mkAcc : (body : BuiltBody) -> (0 _ : bodyInfo body = fnInfo) ->
                                       (0 _ : finishRoot end = Right body) -> Accounted world body)))) ->
                         FnBuilder -> LowerM {world} (UOpId, FnBuilder)
  emitExecBranchHelper fc lenv freeSet scrutUid scrutTy innerTy buildBranch b0 = do
    let (captured, install) = prepareCaptures freeSet lenv
    fnInfo <- newFn "__io_br" ((scrutTy, Owned) :: map (\(_, ty) => (ty, Owned)) captured) innerTy
    go fnInfo captured install (initFnBuilder fnInfo) Refl
    where
      go : (fnInfo : FnInfo) -> (captured : List (UOpId, Ty)) ->
           (install : List UOpId -> Maybe (LocalEnv vars)) ->
           (init : (List UOpId, FnBuilder)) -> (0 initEq : initFnBuilder fnInfo = init) ->
           Core (Either FrontErr (UOpId, FnBuilder))
      go fnInfo captured install ((scrutP :: capParams), hb0) initEq =
        bindL (openCaptures hb0 (install capParams)) $ \inner =>
        bindL (buildBranch fnInfo scrutP capParams hb0 initEq inner) $ \(end ** mkAcc) =>
        bindL (finishRootProofM end) $ \(Element body sealed) =>
          case decEqFnInfo (bodyInfo body) fnInfo of
            No _ => failE (ErrInternal fnInfo.mangledName Misfit)
            Yes infoEq => do
              let 0 acc = mkAcc body infoEq sealed
              st <- get LSt
              st.installSupport body acc
              pure (emitCall (fcToLoc fc) fnInfo (scrutUid :: map fst captured) b0)
      go fnInfo _ _ _ _ = failE (ErrInternal fnInfo.mangledName Misfit)

  execTwoArm : {0 world : CheckedWorld} -> (m : CallDest) -> FC -> LocalEnv vars -> UOpId -> Ty -> Ty -> Term vars -> Term vars ->
               ((fnInfo : FnInfo) -> (scrutP : UOpId) -> (capParams : List UOpId) ->
                (0 initEq : initFnBuilder fnInfo = (scrutP :: capParams, hb0)) ->
                LocalEnv vars -> Term vars -> Term vars -> LowerTarget -> (hb0 : FnBuilder) ->
                Core (Either FrontErr (end : RegionEnd **
                  (0 mkAcc : (body : BuiltBody) -> (0 _ : bodyInfo body = fnInfo) ->
                             (0 _ : finishRoot end = Right body) -> Accounted world body)))) ->
               FnBuilder -> LowerM {world} (CallOut m)
  execTwoArm DestExpr fc lenv u scrutTy innerTy a b build b1 = do
    sa <- prepareStatic lenv a
    sb <- prepareStatic lenv b
    emitExecBranchHelper fc lenv (NatSet.union (freeIndicesSet 0 sa) (freeIndicesSet 0 sb)) u scrutTy innerTy
      (\fnInfo, p, capParams, hb0, initEq, hEnv => build fnInfo p capParams initEq hEnv sa sb (TargetIOReturn innerTy) hb0) b1

  lowerTwoCtorMode : {0 world : CheckedWorld} -> (m : CallDest) -> Bool -> LowerCallbacks world -> FC -> Name -> List (Term vars) ->
                     Term vars -> Term vars -> Term vars -> LocalEnv vars -> Ty -> FnBuilder ->
                     Core (Either FrontErr (CallOut m)) -> LowerM {world} (CallOut m)
  lowerTwoCtorMode DestTail isEither cb fc fullN preArgs aLazy bLazy scrutTm lenv innerTy b0 fallbackAct =
    matchTwoCtorControl isEither cb fc fullN preArgs aLazy bLazy scrutTm lenv b0 fallbackAct $ \sid, mLeft, c1, t1, aIn, bIn, u, b1 =>
      emitTwoCtorSwitch cb fc mLeft c1 t1 aIn bIn u lenv (TargetIOReturn innerTy) b1
  lowerTwoCtorMode DestExpr isEither cb fc fullN preArgs aLazy bLazy scrutTm lenv innerTy b0 fallbackAct =
    matchTwoCtorControl isEither cb fc fullN preArgs aLazy bLazy scrutTm lenv b0 fallbackAct $ \sid, mLeft, c1, t1, aIn, bIn, u, b1 =>
      execTwoArm DestExpr fc lenv u (TSum sid) innerTy aIn bIn
        (\fnInfo, p, capParams, initEq, env, sA, sB, _, hb =>
          emitTwoCtorSwitchCertified cb fc mLeft c1 t1 sA sB fnInfo p capParams initEq env innerTy hb) b1

  public export
  lowerTail : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> LocalEnv vars -> Term vars -> LowerTarget ->
              FnBuilder -> LowerM {world} RegionEnd
  lowerTail cb fc lenv tm (TargetIOReturn innerTy) b0 =
    lowerExecMode DestTail cb fc lenv tm innerTy b0
  lowerTail cb fc lenv (Bind _ x (Let _ rig val ty) sc) tgt b0 =
    lowerLet cb fc lenv x rig val ty sc (targetTy tgt) b0 YieldValue (\env, b1 => lowerTail cb fc env sc tgt b1)
  lowerTail cb fc lenv (Bind _ x (PLet _ rig val ty) sc) tgt b0 =
    lowerLet cb fc lenv x rig val ty sc (targetTy tgt) b0 YieldValue (\env, b1 => lowerTail cb fc env sc tgt b1)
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
      Just binding <- resolveCall st0 fullN
        | Nothing => failE (refuse RefUnsupported callFc ("undefined symbol " ++ show fullN) "ensure symbol is defined and imported")
      case binding of
        Left (_ ** op) => case tgt of
          TargetReturn retTy => lowerPrimAppMode DestTail cb fc fullN op args lenv retTy b0
          TargetIOReturn _   => fallbackExpr
        Right call =>
          let known = knownCall call
              lowerCall : Core (Either FrontErr RegionEnd)
              lowerCall = case tgt of
                TargetReturn retTy => lowerResolvedFuncApp DestTail cb fc rfc call args lenv retTy b0
                TargetIOReturn _   => fallbackExpr
              twoCtor : Bool -> List (Term vars) -> Term vars -> Term vars -> Term vars -> Core (Either FrontErr RegionEnd)
              twoCtor isEither pre l r scrut = matchTwoCtorControl isEither cb callFc fullN pre l r scrut lenv b0 lowerCall $
                \_, mL, c1, t1, aIn, bIn, u, b1 => emitTwoCtorSwitch cb callFc mL c1 t1 aIn bIn u lenv tgt b1
          in case known of
            Just (FnControl CtrlAnd)        => case args of [a, b]       => lowerShortCircuitBool cb callFc True a b lenv tgt b0; _ => lowerCall
            Just (FnControl CtrlOr)         => case args of [a, b]       => lowerShortCircuitBool cb callFc False a b lenv tgt b0; _ => lowerCall
            Just (FnControl CtrlIfThenElse) => case args of [_, c, t, f] => lowerIfThenElse cb callFc c t f lenv tgt b0; _ => lowerCall
            Just (FnControl CtrlEither)     => case args of [t0, t1, t2, f, g, e] => twoCtor True [t0, t1, t2, f, g] f g e; _ => lowerCall
            Just (FnControl CtrlMaybe)      => case args of [t0, t1, n, j, mTm] => twoCtor False [t0, t1, n, j] n j mTm; _ => lowerCall
            _ => lowerCall
    _ => fallbackExpr
    where
      fallbackExpr : Core (Either FrontErr RegionEnd)
      fallbackExpr =
        bindL (lowerExpr cb fc lenv tm (targetTy tgt) b0) $ \(vUid, b1) =>
          ok (YieldValue vUid, b1)
