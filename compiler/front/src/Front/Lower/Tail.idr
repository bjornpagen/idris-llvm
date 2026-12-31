-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Unified value, tail, and IO-execution TT expression lowering (`EvalMode × CallDest`),
||| including short-circuit control forms, lambdas, thunks, and zero-closure IO fusion.
module Front.Lower.Tail

import Algebra
import Core.Case.CaseTree
import Core.Context
import Core.Core
import Core.FC
import Core.Name
import Core.Name.Scoped
import Core.Normalise
import Core.TT
import Core.TT.Binder
import Core.TT.Primitive
import Core.TT.Term
import Core.TT.Term.Subst
import Core.TT.Var
import Data.DPair
import Data.List
import Data.List.HasLength
import Data.Maybe
import Data.SortedMap
import Decidable.Equality
import Front.Builder
import Front.Diag
import Front.Lower.Audit
import Front.Lower.Call
import Front.Lower.Env
import Front.Lower.FnSig
import Front.Lower.Hooks
import Front.Lower.RelParam
import Front.Lower.State
import Front.Lower.SumType
import Front.Lower.Types
import Front.Prims.Hooks
import Front.Prims.Types
import Libraries.Data.IntMap
import Libraries.Data.List.SizeOf
import Libraries.Data.NameMap
import Libraries.Data.NatSet
import UOp.Arena
import UOp.Literal
import UOp.Op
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
varUseCount k (Local _ _ idx)        = if ixNat idx == k then 1 else 0
varUseCount k (App _ f a)            = varUseCount k f + varUseCount k a
varUseCount k (Bind _ _ (Lam {}) sc) = let n = varUseCount (S k) sc in n + n
varUseCount k (Bind _ _ b sc)        = maybe 0 (\(_, _, v, _) => varUseCount k v + varUseCount (S k) sc) (letBinder b)
varUseCount k (TDelay _ _ _ a)       = varUseCount k a
varUseCount k (TForce _ _ a)         = varUseCount k a
varUseCount k (As _ _ _ p)           = varUseCount k p
varUseCount k (Erased _ (Dotted t))  = varUseCount k t
varUseCount _ _                      = 0

-- IO formation is strict. Only a literal continuation can be formed
-- after the first action, since forming it evaluates no user code.
data FormationOrder : Scope -> Type where
  Fuse : RigCount -> (dom : Term vs) -> (body : Term (x :: vs)) -> FormationOrder vs
  FormFirst : FormationOrder vs

total
formationOrder : Term vs -> FormationOrder vs
formationOrder (Bind _ _ (Lam _ rig _ dom) body) = Fuse rig dom body
formationOrder (As _ _ _ p) = formationOrder p
formationOrder _ = FormFirst

hasRuntimePi : {0 vs : Scope} -> Term vs -> Bool
hasRuntimePi (Bind _ _ (Pi _ rig _ _) cod) = not (isErased rig) || hasRuntimePi cod
hasRuntimePi _ = False

-- Single boundary peel for IO/newtype constructors, `fromPrim`/`toPrim`, and
-- optionally execution wrappers. Each must establish its token condition.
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
               Term (x :: rest) -> List (Term (x :: rest)) -> FnBuilder -> LowerM {world} (LocalVal, FnBuilder)
deferBindLet cb fc lenv rig val ty sc extra b0 =
  let live = any (NatSet.elem 0 . liveFreeIndicesSet 0) (sc :: extra) in
  if isErased rig || (not (isLinear rig) && not live)
    then bindLetArg cb fc lenv rig val ty (if isNil extra then sc else foldl (App fc) sc extra) b0
    else do
      synVal <- formedAt ClosureInput (AtCall lenv) val
      if not synVal || sum (map (varUseCount 0) (sc :: extra)) > 1
        then bindLocalArg cb fc lenv rig val ty b0
        else do
          ioTy <- case formationOrder val of
            Fuse {} => pure True
            FormFirst => case val of
              TDelay _ (MkDelaying _ ByElaborator) innerTy _ => isUnitStateAction (substStaticEnv lenv innerTy)
              _ => isUnitStateAction (substStaticEnv lenv ty)
          if ioTy then (\lv => Right (lv, b0)) <$> captureStaticVal fc lenv val
            else bindLocalArg cb fc lenv rig val ty b0

||| An `%inline` body whose only case splits are 1-constructor `IO`/`PrimIO`
||| newtype unwrappings (such as Idris 2's inlined record projections like `runCore`).
data InlineBody : Scope -> Type where
  IBTerm     : Term vs -> InlineBody vs
  IBUnwrapIO : (slot : Nat) -> Maybe (Term vs) -> (cargs : Scope) -> InlineBody (Scope.addInner vs cargs) -> InlineBody vs

extractInlineBody : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                    {0 t : Scoped} -> {0 vs : Scope} ->
                    Leaves t -> CaseTree' t vs -> Core (Maybe (InlineBody vs))
extractInlineBody leaf (STerm _ r) = do
  tm <- leafTerm leaf r
  pure (Just (IBTerm (replace {p = Term} (appendNilRightNeutral vs) tm)))
extractInlineBody {vs} leaf (Case idx _ ty [ConCase cn 0 cargs sc]) = do
  False <- pure (isNil cargs) | True => pure Nothing
  Just ws <- lookupWrapperCon cn | Nothing => pure Nothing
  Nothing <- pure ws.wsTokIdx | _ => pure Nothing
  True <- pure (ws.wsValIdx == ws.wsNumParams && length cargs <= ws.wsDConArity) | False => pure Nothing
  Just unit <- (case ws.wsTokenCond of
    TokAlwaysUnit => pure (Just Nothing)
    TokParamUnit i _ => do
      raw <- leafTerm leaf ty
      let (Ref _ (TyCon _) n, args) = unwindApp (replace {p = Term} (appendNilRightNeutral vs) raw) | _ => pure Nothing
      True <- pure (wrapperMatches ws !(toFullNames n) && length args == ws.wsNumParams) | False => pure Nothing
      pure (Just <$> getAt i args)) | Nothing => pure Nothing
  map (IBUnwrapIO idx unit cargs) <$> extractInlineBody leaf sc
extractInlineBody _ _ = pure Nothing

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
        Just (Local _ _ ix) => let i = ixNat ix in
          if i < depth then pure False else condHoldsForFnArgs (Just (minus i depth)) scope args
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
          maybe False (elem Inline . (.flags)) <$> (toFullNames target >>= flip lookupCtxtExact defs.gamma)
        _ => pure False
      _ => pure False
    _ => pure False

isExecBranchBody : {auto c : Ref Ctxt Defs} -> InlineBody vs -> Core Bool
isExecBranchBody (IBTerm tm) = case unwindApp tm of
  (Ref _ Func fn, args) => do
    let delayed2 : Term vs -> Term vs -> Bool
        delayed2 a b = isJust (unwrapDelayedArg a) && isJust (unwrapDelayedArg b)
    pure $ case (classifyKnownFn !(toFullNames fn), args) of
      (Just (FnControl CtrlIfThenElse), [_, _, t, f])       => delayed2 t f
      (Just (FnControl CtrlMaybe),      [_, _, n, j, _])    => delayed2 n j
      (Just (FnControl CtrlEither),     [_, _, _, f, g, _]) => delayed2 f g
      _ => False
  _ => pure False
isExecBranchBody (IBUnwrapIO _ _ _ next) = isExecBranchBody next

inlineUseCount : Nat -> InlineBody vs -> Nat
inlineUseCount k (IBTerm rhs) = varUseCount k rhs
inlineUseCount k (IBUnwrapIO slot _ cargs next) =
  let n = length cargs
      fromField = if slot == k then inlineUseCount (minus n 1) next else 0
  in fromField + inlineUseCount (k + n) next

withInlineBody : {0 vs : Scope} -> LocalEnv vs -> InlineBody vs ->
                 ({0 ws : Scope} -> LocalEnv ws -> Term ws -> r) -> Maybe r
withInlineBody env (IBTerm rhs) k = Just (k env rhs)
withInlineBody env (IBUnwrapIO slot _ cargs next) k =
  do lv <- valueAt slot env
     let vals = case cargs of [] => []; _ => replicate (minus (length cargs) 1) VErased ++ [lv]
     env' <- prependLocalsExact cargs vals env
     withInlineBody env' next k

matchBindSpec : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                TokenScope vars -> Name -> List (Term vars) -> Core (Maybe (IOBindSpec, Term vars, Term vars))
matchBindSpec scope fullN args = do
  Just spec <- lookupIOBindFn fullN | Nothing => pure Nothing
  [act, k] <- pure (drop spec.actArgIdx args) | _ => pure Nothing
  True <- condHoldsForFnArgs spec.mUnitParamIdx scope args | False => pure Nothing
  pure $ case formationOrder k of Fuse {} => Just (spec, act, k); FormFirst => Nothing

strictAction : ActionFacts
strictAction = Observed Nothing False

firstOperand : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
               TokenScope vars -> (Nat -> Nat -> Bool) -> GlobalDef -> ActionFacts -> List (Term vars) -> Core (Maybe Nat)
firstOperand scope formed gd facts args = do
  Just p <- pure facts.firstRun | Nothing => pure Nothing
  ok <- allPiArgs (\i, rig, a => if formed i p || isErased rig then pure True else formedAt ClosureInput scope a) gd.type args
  pure (toMaybe ok p)

mutual
  inlineFacts : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                Name -> InlineBody vs -> Core ActionFacts
  inlineFacts fn ib = cachedNameMap (.inlineActions) (\f, s => { inlineActions $= f } s) fn $ do
    update LSt { inlineActions $= NameMap.insert fn strictAction }
    facts <- bodyFacts ib
    pure $ case facts.firstRun of
      Just p  => if inlineUseCount p ib == 1 then facts else { firstRun := Nothing } facts
      Nothing => facts

  bodyFacts : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} -> InlineBody vs -> Core ActionFacts
  bodyFacts (IBTerm rhs) = actionFacts InBody rhs
  bodyFacts (IBUnwrapIO slot _ cargs next) = do
    facts <- bodyFacts next
    let n = length cargs
        liftSlot : Nat -> Maybe Nat
        liftSlot i = if i == minus n 1 then Just slot else toMaybe (i >= n) (minus i n)
    pure ({ firstRun := (facts.firstRun >>= liftSlot) } facts)

  actionFacts : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                TokenScope vs -> Term vs -> Core ActionFacts
  actionFacts _ (Local _ _ i) = pure (Observed (Just (ixNat i)) False)
  actionFacts _ (Bind _ _ (Lam {}) _) = pure (Observed Nothing True)
  actionFacts scope (As _ _ _ p) = actionFacts scope p
  actionFacts scope (TForce _ _ (TDelay _ _ _ inner)) = (\f => Observed f.firstRun False) <$> actionFacts scope inner
  actionFacts scope tm@(App {}) = do
    Nothing <- peelIOWrapper False scope tm | Just inner => actionFacts scope inner
    let (Ref _ Func fn, args) = unwindApp tm | _ => pure strictAction
    name <- toFullNames fn
    case (classifyKnownFn name, args) of
      (Just (FnControl CtrlIOPure), [_, x]) => Observed Nothing <$> formedAt ActionPayload scope x
      (Just (FnControl CtrlIOMap), [_, _, f, act]) => case formationOrder f of Fuse {} => leading act; FormFirst => pure strictAction
      (Just (FnControl CtrlIfThenElse), [_, cnd, t, f]) => do
        (Just ti, Just fi) <- pure (unwrapDelayedArg t, unwrapDelayedArg f) | _ => pure strictAction
        True <- formedAt ActionPayload scope cnd | False => pure strictAction
        True <- arm ti | False => pure strictAction
        Observed Nothing <$> arm fi
      (Just (FnControl CtrlIOBind), _) => maybe (pure strictAction) (\(_, a, _) => leading a) !(matchBindSpec scope name args)
      (Just _, _) => pure strictAction
      (Nothing, _) => do
        Nothing <- peelIOUnwrapFn scope name args
          | Just act => (\f => Observed f.firstRun False) <$> actionFacts scope act
        Nothing <- matchBindSpec scope name args | Just (_, act, _) => leading act
        Just gd <- lookupCtxtExact name (!(get Ctxt)).gamma | Nothing => pure strictAction
        let PMDef _ ps body = gd.definition | _ => pure strictAction
        True <- pure (length args == length ps && !(isInlineOrForward gd)) | False => pure strictAction
        Just ib <- admitInline scope args body | Nothing => pure strictAction
        facts <- inlineFacts name ib
        p <- firstOperand scope (==) gd facts args
        first <- maybe (pure Nothing) (map (.firstRun) . actionFacts scope) (p >>= flip getAt args)
        inert <- if facts.inertFormation then allPiArgs (\_, rig, a => if isErased rig then pure True else formedAt ActionPayload scope a) gd.type args else pure False
        pure (Observed first inert)
    where
      leading : Term vs -> Core ActionFacts
      leading act = do
        facts <- actionFacts scope act
        Observed facts.firstRun <$> formedAt ActionPayload scope act

      arm : Term vs -> Core Bool
      arm a = if !(formedAt ActionPayload scope a) then pure True else (.inertFormation) <$> actionFacts scope a
  actionFacts _ _ = pure strictAction

bindInlineArgs : {0 world : CheckedWorld} -> {0 pmArgs : Scope} -> LowerCallbacks world -> FC -> LocalEnv vars -> Past -> InlineBody pmArgs ->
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
                    then if !(formedAt ClosureInput (AtCall lenv) a) then pure True
                         else if !(isUnitStateAction dom) then (.inertFormation) <$> actionFacts (AtCall lenv) a else pure False
                    else pure False
      bindL (if deferVal
               then (\lv => Right (lv, b0)) <$> captureStaticVal fc lenv a
               else bindLocalArg cb fc lenv rig a (weakenClosed lenv dom) b0) $ \(lv, b1) =>
        bindL (bindInlineArgs cb fc lenv !(pass (case lv of VStatic t => t; _ => Erased fc Placeholder)) ib mFirstExec (S pos) as b1) $ \(rest, b2) =>
          ok (lv :: rest, b2)

collectRefFuncs : {0 vs : Scope} -> Term vs -> List Name -> List Name
collectRefFuncs (Ref _ Func fn) acc        = fn :: acc
collectRefFuncs (App _ f a) acc            = collectRefFuncs f (collectRefFuncs a acc)
collectRefFuncs (Bind _ _ (Lam {}) sc) acc = collectRefFuncs sc acc
collectRefFuncs (Bind _ _ b sc) acc        = maybe acc (\(_, _, val, _) => collectRefFuncs val (collectRefFuncs sc acc)) (letBinder b)
collectRefFuncs (TDelay _ _ _ inner) acc   = collectRefFuncs inner acc
collectRefFuncs (TForce _ _ inner) acc     = collectRefFuncs inner acc
collectRefFuncs (As _ _ _ p) acc           = collectRefFuncs p acc
collectRefFuncs (Erased _ (Dotted t)) acc  = collectRefFuncs t acc
collectRefFuncs _ acc                      = acc

inlineBodyRefFuncs : InlineBody vs -> List Name
inlineBodyRefFuncs (IBTerm tm) = collectRefFuncs tm []
inlineBodyRefFuncs (IBUnwrapIO _ _ _ next) = inlineBodyRefFuncs next

isAcyclicInlineVisited : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                         List Name -> Name -> Core Bool
isAcyclicInlineVisited visited rawN = do
  fullN <- toFullNames rawN
  if elem fullN visited then pure False else cachedNameMap (.inlineAcyclicMap) (\f, s => { inlineAcyclicMap $= f } s) fullN $ do
    defs <- get Ctxt
    Just gd <- lookupCtxtExact fullN defs.gamma | Nothing => pure True
    let PMDef _ pmArgs body = gd.definition | _ => pure True
    True <- pure (!(isInlineOrForward gd) || isNil pmArgs) | False => pure True
    Just ib <- walkTree body extractInlineBody | Nothing => pure True
    allM (isAcyclicInlineVisited (fullN :: visited)) (inlineBodyRefFuncs ib)

matchPureReceiptReturn : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                         TokenScope vars -> Term vars -> Core (Maybe (Term vars))
matchPureReceiptReturn scope tm = case unwindApp tm of
  (Ref _ (DataCon _ _) dn, args) => do
    Just ws <- lookupWrapperCon dn | Nothing => pure Nothing
    Just tokIdx <- pure ws.wsTokIdx | Nothing => pure Nothing
    True <- pure (length args == ws.wsDConArity) | False => pure Nothing
    Just (Local _ _ (MkIx 0)) <- pure (getAt tokIdx args) | _ => pure Nothing
    if !(condHoldsForDConArgs ws.wsTokenCond scope args) then pure (getAt ws.wsValIdx args) else pure Nothing
  _ => pure Nothing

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
      (\sole => toMaybe sole (length pmArgs, x, unit)) <$> checkRigs False (length pmArgs) x x gd.type
  where
    param : List (Term ws) -> Nat -> Maybe Nat
    param args i = case getAt i args of Just (Local _ _ v) => Just (ixNat v); _ => Nothing

    returned : {0 ws : Scope} -> Name -> Term ws -> Core (Maybe (Nat, Maybe Nat))
    returned here rhs = case unwindApp rhs of
      (Ref _ Func target, args) => do
        Just (ar, x, unit) <- pureOperand (here :: path) target | Nothing => pure Nothing
        pure (if length args == ar then MkPair <$> param args x <*> traverse (param args) unit else Nothing)
      (Ref _ (DataCon _ _) dn, args) => do
        Just (Bind _ _ (Lam {}) sc, cond) <- unwrapIOCon dn args | _ => pure Nothing
        Just unit <- pure (case cond of TokAlwaysUnit => Just Nothing; TokParamUnit _ p => Just <$> param args p)
          | Nothing => pure Nothing
        Just (Local _ _ ix) <- matchPureReceiptReturn (maybe InBody UnderState unit) sc | _ => pure Nothing
        S x <- pure (ixNat ix) | Z => pure Nothing
        pure (Just (x, unit))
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

peelAppRetTys : FC -> Ty -> List (Term vars) -> LowerM (Maybe Ty)
peelAppRetTys _ ty [] = ok (Just ty)
peelAppRetTys fc (TClosure cid) (_ :: as) =
  bindL (requireClosHandle fc cid) $ \h => peelAppRetTys fc h.retTy as
peelAppRetTys _ ty _ = ok (Just ty)

||| Recover the exact lowered `Ty` of an expression in head/force position when
||| statically determinable, avoiding approximate caller `expTy` propagation.
inferAppHeadTy : FC -> LocalEnv vars -> Term vars -> LowerM (Maybe Ty)
inferAppHeadTy fc lenv (Local _ _ ix) = bindL (pure (lookupVar fc ix lenv)) $ \case
  VStatic sTm => inferAppHeadTy fc LNil sTm
  VStaticCap capTm capVals =>
    peelCapLams lenv (weakenClosed lenv capTm) capVals [] $ \extEnv, bodyTm, _ =>
      inferAppHeadTy fc extEnv bodyTm
  VRuntime _ ty   => ok (Just ty)
  VRefined _ ty _ => ok (Just ty)
  VErased         => ok Nothing
inferAppHeadTy fc lenv (As _ _ _ p) = inferAppHeadTy fc lenv p
inferAppHeadTy fc lenv (TDelay _ _ tyTm _) =
  map (Just . TMemo) <$> lowerTypeTerm fc (substStaticEnv lenv tyTm)
inferAppHeadTy fc lenv (TForce _ _ inner) =
  bindL (inferAppHeadTy fc lenv inner) $ \case
    Just (TMemo t) => ok (Just t)
    _              => ok Nothing
inferAppHeadTy fc lenv tm@(App {}) = case unwindApp tm of
  (Ref _ Func fn, hArgs) => do
    defs <- get Ctxt
    Just gdef <- toFullNames fn >>= flip lookupCtxtExact defs.gamma | Nothing => ok Nothing
    case gdef.definition of
      PMDef _ pmArgs _ =>
        let ar = length pmArgs in
        if length hArgs >= ar
          then let (callArgs, extraArgs) = splitAt ar hArgs in
               bindL (partitionCallArgs fc ar gdef callArgs lenv) $ \(params, _) =>
               bindL (lowerTypeTerm fc params.result) $ \retTy =>
                 peelAppRetTys fc retTy extraArgs
          else ok Nothing
      _ => ok Nothing
  (h@(Local {}), hArgs) =>
    bindL (inferAppHeadTy fc lenv h) $ maybe (ok Nothing) (\hTy => peelAppRetTys fc hTy hArgs)
  _ => ok Nothing
inferAppHeadTy fc _ (Ref _ Func fn) = do
  defs <- get Ctxt
  Just gdef <- toFullNames fn >>= flip lookupCtxtExact defs.gamma | Nothing => ok Nothing
  case gdef.definition of
    PMDef _ [] _ => map Just <$> lowerTypeTerm fc gdef.type
    _            => ok Nothing
inferAppHeadTy _ _ _ = ok Nothing

packPolyFn : {0 world : CheckedWorld} -> {x : Name} -> FC -> (sid : Nat) ->
             LocalEnv vars -> FC -> FC -> RigCount -> PiInfo (Term vars) ->
             Term vars -> Term (x :: vars) -> FnBuilder -> LowerM {world} (UOpId, FnBuilder)
packPolyFn fc sid lenv bfc lfc rig info domTy sc b0 = do
  prepLam <- prepareStatic lenv (Bind bfc x (Lam lfc rig info domTy) sc)
  let (capTm0, capVals) = abstractRuntimeLocals fc lenv prepLam
  capTm <- toFullNames capTm0
  let capTys = map snd capVals
      capKey = termKey capTm
  st <- get LSt
  let (cnt, mems) = polyMemberList sid st.polyMems
  case find (\m => m.pmCtor.fieldTys == capTys && m.pmCapKey == capKey) mems of
    Just m  => pure (emitCon (fcToLoc fc) m.pmCtor (map fst capVals) b0)
    Nothing => do
      Just _ <- pure (lookupSumInfoReg sid st.sumReg)
        | Nothing => failE (refuse RefType fc ("missing closure layout for sum#" ++ show sid)
                               "register the polymorphic function family before capturing it")
      cn <- intern ("PolyMem_" ++ show sid ++ "_" ++ show cnt)
      let Just (newCtor, _, reg') = addPolyMemberCtor st.sumReg sid (UN (Basic cn)) capTys
            | Nothing => failE (refuse RefType fc ("sum#" ++ show sid ++ " is not a registered polymorphic function family")
                                  "register the polymorphic function family before capturing it")
      bindL (pure (emitCon (fcToLoc fc) newCtor (map fst capVals) b0)) $ \out => do
        put LSt (recordPolyMember sid (MkPolyMember newCtor capTm capKey fc) reg' st)
        ok out

lowerLambda : {0 world : CheckedWorld} -> {x : Name} -> LowerCallbacks world -> FC -> LocalEnv vars ->
              FC -> FC -> RigCount -> PiInfo (Term vars) -> Term vars ->
              Term (x :: vars) -> Ty -> FnBuilder -> LowerM {world} (UOpId, FnBuilder)
lowerLambda cb fc lenv bfc lfc rig info domTy sc (TClosure cid) b0 =
  bindL (requireClosHandle fc cid) $ \h => do
    source <- prepareLambdaBody lenv sc
    let (captured, install) = prepareCaptures (freeIndicesSet 1 source) lenv
    bindL (pure (enterLambda (fcToLoc fc) h captured b0)) $ \(pIds, b1) =>
      let body : LocalVal -> List UOpId -> Core (Either FrontErr (UOpId, FnBuilder))
          body arg ids =
            bindL (openCaptures b1 (install ids)) $ \inner =>
            bindL (cb.lowerTail fc (LCons {x} arg inner) source (TargetReturn h.retTy) b1) $ \term =>
              pure (finishBody (fcToLoc fc) term)
      in case (isErased rig, h.closBinder, pIds) of
        (True,  ErasedBinder,       ids)      => body VErased ids
        (False, RuntimeBinder ty _, u :: ids) => body (VRuntime u ty) ids
        _ => failE (refuse RefType fc "lambda multiplicity disagrees with closure signature"
                      "preserve the erased and runtime binders of the declared function type")
lowerLambda cb fc lenv bfc lfc rig info domTy sc (TSum sid) b0 = do
  st <- get LSt
  bindL (lookupSumInfo sid) $ \case
    Just si => case si.origin of
      Functions _ => packPolyFn fc sid lenv bfc lfc rig info domTy sc b0
      Union _ => case mapMaybe (functionMember st) si.ctors of
        [(uci, fnTy)] =>
          bindL (lowerLambda cb fc lenv bfc lfc rig info domTy sc fnTy b0) $ \(lamU, b1) =>
            pure (emitCon (fcToLoc fc) uci [lamU] b1)
        _ => badExpTy
      _ => badExpTy
    _ => badExpTy
  where
    badExpTy : Core (Either FrontErr (UOpId, FnBuilder))
    badExpTy = failE (refuse RefType fc
      ("lambda expression requires a closure expected type, got " ++ show (TSum sid))
      "provide a concrete monomorphic function type for this lambda")

    functionMember : {0 w : CheckedWorld} -> LowerState w -> CtorInfo -> Maybe (CtorInfo, Ty)
    functionMember st ci = case ci.fieldTys of
      [ty@(TClosure _)] => Just (ci, ty)
      [ty@(TSum s)] => case (.origin) <$> lookupSumInfoReg s st.sumReg of
        Just (Union _)     => Just (ci, ty)
        Just (Functions _) => Just (ci, ty)
        _                  => Nothing
      _ => Nothing
lowerLambda _ _ _ _ _ _ _ _ _ TUnit b0 = ok (emitConst CUnit b0)
lowerLambda _ fc _ _ _ _ _ _ _ expTy _ =
  failE (refuse RefType fc
    ("lambda expression requires a closure expected type, got " ++ show expTy)
    "provide a concrete monomorphic function type for this lambda")

lowerMemoDelay : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> LocalEnv vars ->
                 Term vars -> Term vars -> Ty -> FnBuilder -> LowerM {world} (UOpId, FnBuilder)
lowerMemoDelay cb fc lenv tyTm argTm expTy b0 =
  let resTyAct = case expTy of TMemo inner => ok inner; _ => lowerTypeTerm fc (substStaticEnv lenv tyTm) in
  bindL resTyAct $ \resTy => do
    source <- prepareStatic lenv argTm
    let (captured, install) = prepareCaptures (freeIndicesSet 0 source) lenv
    bindL (pure (enterMemo (fcToLoc fc) resTy captured b0)) $ \(capParamUids, b1) =>
      bindL (openCaptures b1 (install capParamUids)) $ \innerEnv =>
      bindL (cb.lowerTail fc innerEnv source (TargetReturn resTy) b1) $ \term =>
      bindL (pure (finishBody (fcToLoc fc) term)) $ \(mUid, b4) =>
        coerceUnionVal fc mUid (TMemo resTy) expTy b4

lowerLeaf : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> LocalEnv vars ->
            Term vars -> Ty -> FnBuilder -> LowerM {world} (UOpId, FnBuilder)
lowerLeaf _ fc _ (PrimVal _ cst) expTy b0 =
  bindL (lowerConstant fc cst b0) $ \(u, b1) =>
  bindL (pure (operandTy (fcToLoc fc) b1 u)) $ \ty =>
    coerceUnionVal fc u ty expTy b1
lowerLeaf cb fc lenv (Bind bfc x (Lam lfc rig info dom) sc) expTy b0 =
  lowerLambda cb fc lenv bfc lfc rig info dom sc expTy b0
lowerLeaf cb fc lenv (TDelay _ _ tyTm argTm) expTy b0 =
  lowerMemoDelay cb fc lenv tyTm argTm expTy b0
lowerLeaf _ fc _ (Erased _ Placeholder) expTy b0 = case decEqTy expTy TUnit of
  Yes Refl => ok (emitConst CUnit b0)
  No _ => failE (refuse RefUnsupported fc ("missing runtime value for " ++ show expTy)
                   "retain the binding that supplies this value during specialization")
lowerLeaf _ fc _ (Erased _ Impossible) _ _ =
  failE (refuse RefUnsupported fc "impossible term in value position" "impossible branches must appear in tail position")
lowerLeaf _ fc _ (TType _ _) expTy b0 =
  let (u, b1) = emitConst CUnit b0 in coerceUnionVal fc u TUnit expTy b1
lowerLeaf _ fc lenv tm@(Bind _ _ (Pi {}) _) expTy b0 = case decEqTy expTy TUnit of
  Yes Refl => ok (emitConst CUnit b0)
  No _ => failE (refuse RefUnsupported fc ("unsupported expression: " ++ show (substStaticEnv lenv tm))
                   "stay within the strict monomorphic Idris 2 subset")
lowerLeaf _ fc lenv tm _ _ =
  failE (refuse RefUnsupported fc ("unsupported expression: " ++ show (substStaticEnv lenv tm))
           "stay within the strict monomorphic Idris 2 subset")

lowerNonLet : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> LocalEnv vars ->
              Term vars -> List (Term vars) -> Ty -> FnBuilder -> LowerM {world} (UOpId, FnBuilder)
lowerNonLet cb fc lenv head [] expTy b0 = lowerLeaf cb fc lenv head expTy b0
lowerNonLet cb fc lenv head args expTy b0 =
  bindL (inferAppHeadTy fc lenv head) $ \mHeadTy =>
  bindL (lowerLeaf cb fc lenv head (fromMaybe expTy mHeadTy) b0) $ \(fnUid, b1) =>
  bindL (pure (operandTy (fcToLoc fc) b1 fnUid)) $ \fnTy =>
    applyAndCoerce cb fc lenv fnUid fnTy args expTy b1

branchBoolArms : UOpId -> (FnBuilder -> Core (Either FrontErr RegionEnd)) ->
                 (FnBuilder -> Core (Either FrontErr RegionEnd)) -> FnBuilder ->
                 Core (Either FrontErr RegionEnd)
branchBoolArms condUid mkTrue mkFalse b0 =
  bindL (mkTrue (enterArm b0)) $ \tEnd =>
  bindL (pure (finishSubE tEnd)) $ \(tArm, b1) =>
  bindL (mkFalse (enterArm b1)) $ \fEnd =>
  bindL (pure (finishSubE fEnd)) $ \(fArm, b2) =>
    ok (BranchOn condUid [(1, tArm)] fArm, b2)

lookupTwoCtorSum : Bool -> FC -> Name -> List (Term vars) -> LocalEnv vars ->
                   LowerM (Maybe (Nat, CtorInfo, CtorInfo))
lookupTwoCtorSum isEither fc fullN preArgs lenv = do
  defs <- get Ctxt; st0 <- get LSt
  Just gdef <- lookupCtxtExact fullN defs.gamma | Nothing => ok Nothing
  False <- pure (isUserFCSet st0.userModSet gdef.location) | True => ok Nothing
  Just scrutClosed <- scrutTypeAt False gdef.type preArgs lenv | Nothing => ok Nothing
  let (first, second) = if isEither then ("Left", "Right") else ("Nothing", "Just")
  bindL (lowerTypeTerm fc scrutClosed) $ \case
    TSum sid => bindL (lookupSumInfo sid) $ \case
      Just si => case (si.ctors, si.origin) of
        ([c0, c1], Nominal _) =>
          ok (toMaybe (not c0.isImpossible && not c1.isImpossible
                       && c0.ctorId == 0 && c1.ctorId == 1
                       && hasCtorLeaf c0.ctorName first && hasCtorLeaf c1.ctorName second)
                      (sid, c0, c1))
        _ => ok Nothing
      _ => ok Nothing
    _ => ok Nothing

data EvalMode = EvalVal | EvalIO

mutual
  prepLazyBranch : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> LocalEnv vars -> Term vars ->
                   LowerTarget -> FnBuilder -> LowerM {world} (LazyBranch vars, FnBuilder)
  prepLazyBranch cb fc lenv tm tgt b0 = case unwrapDelayedArg tm of
    Just inner => ok (LBDelayed inner, b0)
    Nothing => if isTrivialLazy tm then ok (LBDelayed (TForce fc LLazy tm), b0)
      else case tgt of
        TargetIOReturn innerTy =>
          bindL (ensureClosHandle (RuntimeBinder TUnit Owned) innerTy) $ \h =>
          bindL (lowerExprU cb fc lenv tm (TMemo (TClosure h.closId)) b0) $ \(mUid, b1) =>
            ok (LBEager mUid (Just h), b1)
        TargetReturn retTy =>
          bindL (lowerExprU cb fc lenv tm (TMemo retTy) b0) $ \(mUid, b1) =>
            ok (LBEager mUid Nothing, b1)

  runLazyBranch : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> LocalEnv vars ->
                  LazyBranch vars -> LowerTarget -> FnBuilder -> LowerM {world} RegionEnd
  runLazyBranch cb fc lenv (LBDelayed body) tgt b0 = Front.Lower.Tail.lowerTail cb fc lenv body tgt b0
  runLazyBranch _ fc _ (LBEager mUid (Just h)) _ b0 = do
    st <- get LSt
    bindL (pure (emitMemoForce (crashLoc st fc) mUid b0)) $ \(fUid, _, b1) =>
      let (wU, b2) = emitConst CUnit b1
      in map (map (\(resU, b3) => (YieldValue resU, b3))) (emitApplyHandleM fc h fUid [wU] b2)
  runLazyBranch _ fc _ (LBEager mUid Nothing) _ b0 = do
    st <- get LSt
    map (map (\(fUid, _, b1) => (YieldValue fUid, b1))) (pure (emitMemoForce (crashLoc st fc) mUid b0))

  lowerShortCircuitBool : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> Bool ->
                          Term vars -> Term vars -> LocalEnv vars -> LowerTarget -> FnBuilder ->
                          LowerM {world} RegionEnd
  lowerShortCircuitBool cb fc isAnd lhsTm rhsTm lenv tgt b0 =
    bindL (lowerExprU cb fc lenv lhsTm TBool b0) $ \(lUid, b1) =>
    bindL (prepLazyBranch cb fc lenv rhsTm tgt b1) $ \(rhsBr, b2) =>
      let shortArm : FnBuilder -> Core (Either FrontErr RegionEnd)
          shortArm b = let (s, b') = emitConst (CBool (not isAnd)) b in ok (YieldValue s, b')
          rhsArm : FnBuilder -> Core (Either FrontErr RegionEnd)
          rhsArm b = runLazyBranch cb fc lenv rhsBr tgt b
      in if isAnd then branchBoolArms lUid rhsArm shortArm b2 else branchBoolArms lUid shortArm rhsArm b2

  lowerIfThenElse : {0 world : CheckedWorld} -> LowerCallbacks world -> FC ->
                    Term vars -> Term vars -> Term vars -> LocalEnv vars -> LowerTarget -> FnBuilder ->
                    LowerM {world} RegionEnd
  lowerIfThenElse cb fc condTm tTm fTm lenv tgt b0 =
    bindL (lowerExprU cb fc lenv condTm TBool b0) $ \(cUid, b1) =>
    bindL (prepLazyBranch cb fc lenv tTm tgt b1) $ \(tBr, b2) =>
    bindL (prepLazyBranch cb fc lenv fTm tgt b2) $ \(fBr, b3) =>
      branchBoolArms cUid (\b => runLazyBranch cb fc lenv tBr tgt b) (\b => runLazyBranch cb fc lenv fBr tgt b) b3

  export
  emitTwoCtorSwitch : {0 world : CheckedWorld} -> LowerCallbacks world -> FC ->
                      Maybe (CtorInfo, Ty) -> CtorInfo -> Ty ->
                      Term vars -> Term vars -> UOpId ->
                      LocalEnv vars -> LowerTarget -> FnBuilder ->
                      LowerM {world} (UOpId, RegionId, RegionId, FnBuilder)
  emitTwoCtorSwitch cb fc mLeft c1 ty1 arm0Tm arm1Tm scrutUid lenv tgt b0 =
    bindL (pure (emitTag (fcToLoc fc) scrutUid b0)) $ \(tagUid, b1) =>
       let buildArm0 : Core (Either FrontErr RegionEnd)
           buildArm0 = case mLeft of
             Nothing => Front.Lower.Tail.lowerTail cb fc lenv arm0Tm tgt (enterArm b1)
             Just (c0, t0) =>
               bindL (pure (emitField (fcToLoc fc) c0 0 scrutUid (enterArm b1))) $ \(f0Uid, b1a) =>
                 Front.Lower.Tail.lowerTail cb fc (LCons {x = MN (known Kx) 0} (VRuntime f0Uid t0) lenv)
                   (App fc (weaken arm0Tm) (localOf fc Nothing Var.first)) tgt b1a
       in bindL buildArm0 $ \end0 =>
          bindL (pure (finishSubE end0)) $ \(rgn0, b2) =>
          bindL (pure (emitField (fcToLoc fc) c1 0 scrutUid (enterArm b2))) $ \(f1Uid, b3) =>
          bindL (Front.Lower.Tail.lowerTail cb fc (LCons {x = MN (known Kx) 0} (VRuntime f1Uid ty1) lenv)
                   (App fc (weaken arm1Tm) (localOf fc Nothing Var.first)) tgt b3) $ \end1 =>
          bindL (pure (finishSubE end1)) $ \(rgn1, b4) =>
            ok (tagUid, rgn0, rgn1, b4)

  lowerTwoCtor : {0 world : CheckedWorld} -> (m : CallDest) -> Bool -> LowerCallbacks world -> FC -> Name ->
                 List (Term vars) -> Term vars -> Term vars -> Term vars -> LocalEnv vars ->
                 LowerTarget -> FnBuilder -> Core (Either FrontErr (CallOut m)) -> LowerM {world} (CallOut m)
  lowerTwoCtor m isEither cb fc fullN preArgs aLazy bLazy scrutTm lenv tgt b0 fallbackAct =
    case (unwrapDelayedArg aLazy, unwrapDelayedArg bLazy) of
      (Just aInner, Just bInner) =>
        bindL (lookupTwoCtorSum isEither fc fullN preArgs lenv) $ \case
          Just (sid, c0, c1) => case (isEither, c0.fieldTys, c1.fieldTys) of
            (True,  [lTy], [rTy]) => go sid (Just (c0, lTy)) c1 rTy aInner bInner
            (False, [],    [jTy]) => go sid Nothing          c1 jTy aInner bInner
            _ => fallbackAct
          Nothing => fallbackAct
      _ => fallbackAct
    where
      go : Nat -> Maybe (CtorInfo, Ty) -> CtorInfo -> Ty -> Term vars -> Term vars -> Core (Either FrontErr (CallOut m))
      go sid mLeft c1 t1 aIn bIn =
        bindL (lowerExprU cb fc lenv scrutTm (TSum sid) b0) $ \(u, b1) => case m of
          DestTail =>
            bindL (emitTwoCtorSwitch cb fc mLeft c1 t1 aIn bIn u lenv tgt b1) $ \(tagUid, r0, r1, bEnd) =>
              ok (BranchOn tagUid [(0, r0)] r1, bEnd)
          DestExpr =>
            cb.cbBranch fc lenv u (TaggedChoice sid mLeft c1 t1) (targetTy tgt) aIn bIn b1

  runActionClos : (m : CallDest) -> FC -> Ty -> (Ty -> Core (Either FrontErr (UOpId, FnBuilder))) ->
                  LowerM (CallOut m)
  runActionClos m loc innerTy mkAct =
    bindL (ensureClosHandle (RuntimeBinder TUnit Owned) innerTy) $ \h =>
    bindL (mkAct (TClosure h.closId)) $ \(actU, b1) =>
      let (wU, b2) = emitConst CUnit b1
      in map (liftCallOut m) <$> emitApplyHandleM loc h actU [wU] b2

  execFallback : {0 world : CheckedWorld} -> (m : CallDest) -> LowerCallbacks world -> FC -> LocalEnv vars ->
                 Term vars -> List (Term vars) -> Ty -> FnBuilder -> LowerM {world} (CallOut m)
  execFallback m cb fc lenv head args ty b0 =
    runActionClos m fc ty (\clTy => lowerSpine EvalVal DestExpr cb fc lenv head args clTy b0)

  forceId : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> LocalEnv vars ->
            FC -> UOpId -> List (Term vars) -> Ty -> FnBuilder -> LowerM {world} (UOpId, FnBuilder)
  forceId cb fc lenv tfc tUid args expTy b0 = do
    st <- get LSt
    let useFc = if tfc == EmptyFC then fc else tfc
    bindL (pure (emitMemoForce (crashLoc st useFc) tUid b0)) $ \(fUid, innerTy, b1) =>
      applyAndCoerce cb fc lenv fUid innerTy args expTy b1

  forceEval : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> LocalEnv vars ->
              FC -> Term vars -> List (Term vars) -> Ty -> FnBuilder -> LowerM {world} (UOpId, FnBuilder)
  forceEval cb fc lenv tfc inner args expTy b0 =
    let ffc = if tfc == EmptyFC then fc else tfc in
    bindL (inferAppHeadTy ffc lenv inner) $ \mMemoTy =>
      let memoTy = case mMemoTy of Just m@(TMemo _) => m; _ => TMemo expTy in
      bindL (lowerSpine EvalVal DestExpr cb ffc lenv inner [] memoTy b0) $ \(tUid, b1) =>
        forceId cb fc lenv tfc tUid args expTy b1

  lowerValForce : {0 world : CheckedWorld} -> (m : CallDest) -> LowerCallbacks world -> FC -> LocalEnv vars ->
                  FC -> LazyReason -> Term vars -> List (Term vars) -> Ty -> FnBuilder ->
                  LowerM {world} (CallOut m)
  lowerValForce m cb fc lenv tfc r (As _ _ _ p) args expTy b0 =
    lowerValForce m cb fc lenv tfc r p args expTy b0
  lowerValForce m cb fc lenv _ _ (TDelay _ _ _ body) args expTy b0 =
    lowerSpine EvalVal m cb fc lenv body args expTy b0
  lowerValForce m cb fc lenv tfc r tm@(Bind bfc x b sc) args expTy b0 = case letBinder b of
    Just _  => lowerSpine EvalVal m cb fc lenv (Bind bfc x b (TForce tfc r sc)) args expTy b0
    Nothing => map (liftCallOut m) <$> forceEval cb fc lenv tfc tm args expTy b0
  lowerValForce m cb fc lenv tfc r tm@(Local _ _ ix) args expTy b0 =
    bindL (pure (lookupVar fc ix lenv)) $ \case
      VStatic sTm => lowerSpine EvalVal m cb fc lenv (TForce tfc r (weakenClosed lenv sTm)) args expTy b0
      VStaticCap capTm capVals =>
        peelCapLams lenv (weakenClosed lenv capTm) capVals args $ \extEnv, bodyTm, wArgs =>
          lowerSpine EvalVal m cb fc extEnv (TForce tfc r bodyTm) wArgs expTy b0
      VRuntime uid (TMemo _)   => map (liftCallOut m) <$> forceId cb fc lenv tfc uid args expTy b0
      VRefined uid (TMemo _) _ => map (liftCallOut m) <$> forceId cb fc lenv tfc uid args expTy b0
      _                        => map (liftCallOut m) <$> forceEval cb fc lenv tfc tm args expTy b0
  lowerValForce m cb fc lenv tfc _ inner args expTy b0 =
    map (liftCallOut m) <$> forceEval cb fc lenv tfc inner args expTy b0

  ||| Unified application-spine lowerer shared across value (`EvalVal DestExpr`),
  ||| tail (`EvalVal DestTail`), and IO-execution (`EvalIO DestExpr | DestTail`) modes.
  lowerSpine : {0 world : CheckedWorld} -> EvalMode -> (m : CallDest) -> LowerCallbacks world ->
               FC -> LocalEnv vars -> Term vars -> List (Term vars) -> Ty -> FnBuilder ->
               LowerM {world} (CallOut m)
  lowerSpine mode m cb fc lenv (App _ f a) args ty b0 =
    lowerSpine mode m cb fc lenv f (a :: args) ty b0
  lowerSpine mode m cb fc lenv (As _ _ _ pat) args ty b0 =
    lowerSpine mode m cb fc lenv pat args ty b0
  lowerSpine mode m cb fc lenv (Bind _ x (Lam _ rig _ domTy) sc) (a :: as) ty b0 =
    let wAs = map weaken as
        bindArg = case mode of
          EvalVal => bindLocalArg cb fc lenv rig a domTy b0
          EvalIO  => deferBindLet cb fc lenv rig a domTy sc wAs b0
    in bindL bindArg $ \(lv, b1) =>
         lowerSpine mode m cb fc (LCons {x} lv lenv) sc wAs ty b1
  lowerSpine EvalIO m cb fc lenv (Bind _ x (Lam {}) sc) [] ty b0 =
    let (wU, b1) = emitConst CUnit b0
        env1 = LCons {x} (VRuntime wU TUnit) lenv
    in do
      bodyTm <- fromMaybe sc <$> matchPureReceiptReturn (AtCall env1) sc
      lowerSpine EvalVal m cb fc env1 bodyTm [] ty b1
  lowerSpine mode m cb fc lenv tm@(Bind bfc x b sc) args ty b0 = case letBinder b of
    Just (lfc, rig, val, bty) => case mode of
      EvalVal => case (args, ty, unwrapDelayedLet sc) of
        ([], TMemo inner, Just body) =>
          map (liftCallOut m) <$> lowerMemoDelay cb fc lenv (Erased fc Placeholder) (Bind bfc x (Let lfc rig val bty) body) (TMemo inner) b0
        _ => bindL (bindLetArg cb fc lenv rig val bty sc b0) $ \(lv, b1) =>
               lowerSpine EvalVal m cb fc (LCons {x} lv lenv) sc (map weaken args) ty b1
      EvalIO =>
        let wArgs = map weaken args in
        bindL (deferBindLet cb fc lenv rig val bty sc wArgs b0) $ \(lv, b1) =>
          lowerSpine EvalIO m cb fc (LCons {x} lv lenv) sc wArgs ty b1
    Nothing => lowerHead mode m cb fc lenv tm args ty b0
  lowerSpine mode m cb fc lenv head@(Local _ _ ix) args ty b0 =
    bindL (pure (lookupVar fc ix lenv)) $ \case
      VStatic sTm =>
        if isNil args then lowerSpine mode m cb fc LNil sTm [] ty b0
        else let (sh, shArgs) = unwindApp sTm
             in lowerSpine mode m cb fc lenv (weakenClosed lenv sh) (map (weakenClosed lenv) shArgs ++ args) ty b0
      VStaticCap capTm capVals =>
        peelCapLams lenv (weakenClosed lenv capTm) capVals args $ \extEnv, bodyTm, wArgs =>
          lowerSpine mode m cb fc extEnv bodyTm wArgs ty b0
      lv => case mode of
        EvalIO => execFallback m cb fc lenv head args ty b0
        EvalVal => case lv of
          VRuntime uid lty   => map (liftCallOut m) <$> applyAndCoerce cb fc lenv uid lty args ty b0
          VRefined uid lty _ => map (liftCallOut m) <$> applyAndCoerce cb fc lenv uid lty args ty b0
          _ => case ty of
            TUnit => ok (liftCallOut m (emitConst CUnit b0))
            _ => failE (refuse RefUnsupported fc ("runtime use of erased variable #" ++ show ix ++ " expecting " ++ show ty)
                          "do not inspect quantity-0 arguments at runtime")
  lowerSpine _ DestTail _ fc _ (Erased _ Impossible) [] _ b0 = emitPremiseCrash fc b0
  lowerSpine mode m cb fc lenv head@(TForce tfc r inner) args ty b0 = case mode of
    EvalVal => lowerValForce m cb fc lenv tfc r inner args ty b0
    EvalIO  =>
      let fb = execFallback m cb fc lenv head args ty b0
          runBody : {0 ws : Scope} -> LocalEnv ws -> Term ws -> Core (Either FrontErr (CallOut m))
          runBody env tm = maybe fb (\body => lowerSpine EvalIO m cb fc env body [] ty b0) (unwrapDelayedArg tm)
      in if not (isNil args) then fb
         else case unwrapDelayedArg inner of
           Just body => lowerSpine EvalIO m cb fc lenv body [] ty b0
           Nothing => case inner of
             Local _ _ ix => bindL (pure (lookupVar fc ix lenv)) $ \case
               VStatic sTm => runBody lenv (weakenClosed lenv sTm)
               VStaticCap capTm capVals =>
                 peelCapLams lenv (weakenClosed lenv capTm) capVals [] $ \extEnv, bodyTm, _ => runBody extEnv bodyTm
               _ => fb
             _ => fb
  lowerSpine mode m cb fc lenv head args ty b0 = lowerHead mode m cb fc lenv head args ty b0

  lowerHead : {0 world : CheckedWorld} -> EvalMode -> (m : CallDest) -> LowerCallbacks world ->
              FC -> LocalEnv vars -> Term vars -> List (Term vars) -> Ty -> FnBuilder ->
              LowerM {world} (CallOut m)
  lowerHead EvalVal m cb fc lenv (Ref rfc (DataCon tag ar) dn) args ty b0 =
    map (liftCallOut m) <$> lowerDataCon cb (if rfc == EmptyFC then fc else rfc) dn tag ar args lenv ty b0
  lowerHead EvalIO m cb fc lenv head@(Ref _ (DataCon _ _) dn) args ty b0 =
    case !(unwrapIOCon dn args) of
      Just (fnTm, cond) =>
        if !(condHoldsForDConArgs cond (AtCall lenv) args)
          then lowerSpine EvalIO m cb fc lenv fnTm [] ty b0
          else execFallback m cb fc lenv head args ty b0
      Nothing => execFallback m cb fc lenv head args ty b0
  lowerHead EvalVal m cb fc lenv (Ref rfc (TyCon ar) tn) args ty b0 = do
    let loc = if rfc == EmptyFC then fc else rfc
    name <- toFullNames tn
    if length args < ar
      then map (liftCallOut m) <$> lowerPartialApp cb loc (TyCon ar) name ar args lenv ty b0
      else do
        defs <- get Ctxt
        Just _ <- lookupCtxtExact name defs.gamma
          | Nothing => failE (refuse RefType loc ("unknown type constructor " ++ show name) "import the declaration of the type")
        True <- pure (length args == ar)
          | False => failE (refuse RefType loc ("too many arguments to " ++ show name) "check the type constructor arity")
        let (u, b1) = emitConst CUnit b0
        map (liftCallOut m) <$> coerceUnionVal loc u TUnit ty b1
  lowerHead EvalVal m cb fc lenv (Ref rfc Func fn) args ty b0 = do
    st0 <- get LSt; fullN <- toFullNames fn
    let callFc = pickCallFc st0 fc rfc
    Just binding <- resolveCall st0 fullN
      | Nothing => failE (refuse RefUnsupported callFc ("undefined symbol " ++ show fullN) "ensure symbol is defined and imported")
    case binding of
      Left (_ ** op) => lowerPrimApp m cb callFc fullN op args lenv ty b0
      Right call => case m of
        DestExpr => lowerResolvedFuncApp DestExpr cb fc rfc call args lenv ty b0
        DestTail =>
          let lowerCall = lowerResolvedFuncApp DestTail cb fc rfc call args lenv ty b0
              twoCtor = \isE, pre, l, r, s => lowerTwoCtor DestTail isE cb callFc fullN pre l r s lenv (TargetReturn ty) b0 lowerCall
          in case knownCall call of
            Just (FnControl CtrlAnd)        => case args of [a, b] => lowerShortCircuitBool cb callFc True a b lenv (TargetReturn ty) b0; _ => lowerCall
            Just (FnControl CtrlOr)         => case args of [a, b] => lowerShortCircuitBool cb callFc False a b lenv (TargetReturn ty) b0; _ => lowerCall
            Just (FnControl CtrlIfThenElse) => case args of [_, c, t, f] => lowerIfThenElse cb callFc c t f lenv (TargetReturn ty) b0; _ => lowerCall
            Just (FnControl CtrlEither)     => case args of [t0, t1, t2, f, g, e] => twoCtor True [t0, t1, t2, f, g] f g e; _ => lowerCall
            Just (FnControl CtrlMaybe)      => case args of [t0, t1, n, j, mTm] => twoCtor False [t0, t1, n, j] n j mTm; _ => lowerCall
            _ => lowerCall
  lowerHead EvalIO m cb fc lenv head@(Ref rfc Func fn) args innerTy b0 = do
    st0 <- get LSt; fullN <- toFullNames fn
    let callFc = pickCallFc st0 fc rfc
    Just binding <- resolveCall st0 fullN | Nothing => fallback
    case binding of
      Left (_ ** Crash) => case m of DestExpr => fallbackAt DestExpr; DestTail => lowerCrashTail cb callFc lenv args b0
      Left _ => fallback
      Right call => case call.selection of
        Just (Element (ImportLeaf leaf) _) =>
          if not (importIsPure leaf) && length args == length leaf.operands
            then runHook callFc call args lenv
            else fallback
        Just (Element (LibraryHook (FnHook hook)) _) =>
          if isDirectPrimIOHook hook then runHook callFc call args lenv else fallback
        Just (Element (LibraryHook (FnControl ctrl)) _) => case (ctrl, args) of
          (CtrlFromPrim,   [_, fnTm])              => lowerSpine EvalIO  m cb callFc lenv fnTm [] innerTy b0
          (CtrlToPrim,     [_, fnTm])              => lowerSpine EvalIO  m cb callFc lenv fnTm [] innerTy b0
          (CtrlIOPure,     [_, xTm])               => lowerSpine EvalVal m cb callFc lenv xTm  [] innerTy b0
          (CtrlIOBind,     [t0, t1, act, k])       => bindThen False callFc (bindActArgTy call.callee [t0, t1] lenv) act k
          (CtrlIOMap,      [t0, t1, fTm, actTm])   => bindThen True  callFc (bindActArgTy call.callee [t0, t1, fTm] lenv) actTm fTm
          (CtrlIfThenElse, [_, condTm, tTm, fTm])  => execIf callFc condTm tTm fTm
          (CtrlEither,     [t0, t1, t2, f, g, e])  => lowerTwoCtor m True  cb callFc fullN [t0, t1, t2, f, g] f g e lenv (TargetIOReturn innerTy) b0 fallback
          (CtrlMaybe,      [t0, t1, n, j, mTm])    => lowerTwoCtor m False cb callFc fullN [t0, t1, n, j] n j mTm lenv (TargetIOReturn innerTy) b0 fallback
          _ => fallback
        Just (Element (LibraryHook _) _) => fallback
        Nothing => do
          False <- checksPayload fullN call.callee | True => fallback
          dispatchExecDef callFc call args call.callee.definition
    where
      fallbackAt : (d : CallDest) -> Core (Either FrontErr (CallOut d))
      fallbackAt d = execFallback d cb fc lenv head args innerTy b0

      fallback : Core (Either FrontErr (CallOut m))
      fallback = fallbackAt m

      runHook : {0 ws : Scope} -> FC -> SourceCall world -> List (Term ws) -> LocalEnv ws ->
                Core (Either FrontErr (CallOut m))
      runHook loc call hArgs env =
        let actuals = hArgs ++ [PrimVal loc WorldVal] in
        case call.selection of
          Just (Element (ImportLeaf _) _) => map (liftCallOut m) <$> lowerForeign cb loc call actuals env innerTy b0
          _                               => map (liftCallOut m) <$> lowerHook cb loc call actuals env innerTy b0

      execViaPartitioned : FC -> SourceCall world -> List (Term vars) -> List (Term vars) ->
                           Params -> List RtArg -> Core (Either FrontErr (CallOut m))
      execViaPartitioned loc call callArgs extraArgs params rtTerms =
        map (liftCallOut m) <$>
          runActionClos DestExpr loc innerTy (\ty => lowerPartitionedPm cb loc call callArgs extraArgs params rtTerms lenv ty b0)

      execIf : FC -> Term vars -> Term vars -> Term vars -> Core (Either FrontErr (CallOut m))
      execIf ifc condTm tTm fTm = case m of
        DestExpr => case (unwrapDelayedArg tTm, unwrapDelayedArg fTm) of
          (Just ti, Just fi) =>
            bindL (lowerExprU cb ifc lenv condTm TBool b0) $ \(cUid, b1) =>
              cb.cbBranch ifc lenv cUid BooleanChoice innerTy ti fi b1
          _ => fallbackAt DestExpr
        DestTail => lowerIfThenElse cb ifc condTm tTm fTm lenv (TargetIOReturn innerTy) b0

      execute : FC -> SourceCall world -> List (Term vars) -> FnInfo -> List RtArg ->
                Core (Either FrontErr (CallOut m))
      execute loc call callArgs info actuals = do
        let gdef = call.callee
            ordinary : Core (Either FrontErr (CallOut m))
            ordinary =
              bindL (lowerRtArgList cb loc actuals (map fst info.paramTys) b0) $ \(ids, raw) =>
                finishCall m loc lenv gdef callArgs info ids (TargetIOReturn innerTy) raw
        case (actuals, info.paramTys) of
          ([RtExpr env action], [_]) => do
            let (Ref refFc Func n, supplied) = unwindApp action | _ => ordinary
            True <- pure (info.retTy == innerTy) | _ => ordinary
            st <- get LSt
            Just RunAction <- pure (SortedMap.lookup info.fnId st.actionFlows) | _ => ordinary
            Just primCall <- primitiveAction st n supplied env | _ => ordinary
            runHook (pickCallFc st loc refFc) primCall supplied env
          ([RtExpr env action, RtExpr scope (TDelay _ _ ty next)], [(_, Owned), (_, Owned)]) => do
            True <- pure (info.retTy == innerTy) | _ => ordinary
            st <- get LSt
            Just RunThen <- pure (SortedMap.lookup info.fnId st.actionFlows) | _ => ordinary
            True <- isUnitStateAction (substStaticEnv scope ty) | _ => ordinary
            bindL (lowerSpine EvalIO DestExpr cb loc env action [] TUnit b0) $ \(_, b1) =>
              lowerSpine EvalIO m cb loc scope next [] innerTy b1
          _ => ordinary

      bindThen : Bool -> FC -> Core (Maybe ClosedTerm) -> Term vars -> Term vars ->
                 Core (Either FrontErr (CallOut m))
      bindThen isPure bfc resultTy act k = do
        Fuse {x} rig dom body <- pure (formationOrder k) | FormFirst => fallback
        Just aClosed <- resultTy | Nothing => fallback
        bindL (lowerTypeTerm bfc aClosed) $ \aTy =>
          bindL (lowerSpine EvalIO DestExpr cb bfc lenv act [] aTy b0) $ \(xUid, b1) =>
            let envX = LCons {x = MN (known Kx) 0} (VRuntime xUid aTy) lenv in
            if isPure
              then lowerSpine EvalVal m cb bfc envX (weaken k) [localOf bfc Nothing Var.first] innerTy b1
              else bindL (deferBindLet cb bfc envX rig (localOf bfc Nothing Var.first) (weaken dom) body [] b1) $ \(lv, b2) =>
                lowerSpine EvalIO m cb bfc (LCons {x} lv lenv) body [] innerTy b2

      dispatchExecDef : FC -> SourceCall world -> List (Term vars) -> Def -> Core (Either FrontErr (CallOut m))
      dispatchExecDef callFc call dArgs (ExternDef _) =
        map (liftCallOut m) <$> lowerForeign cb callFc call dArgs lenv innerTy b0
      dispatchExecDef callFc call dArgs (ForeignDef _ _) =
        map (liftCallOut m) <$> lowerForeign cb callFc call dArgs lenv innerTy b0
      dispatchExecDef callFc call dArgs (PMDef _ pmArgs body) = do
        let gdef = call.callee
            fullN = declarationName call.origin
        case !(peelIOUnwrapFn (AtCall lenv) fullN dArgs) of
          Just actTm => lowerSpine EvalIO m cb callFc lenv actTm [] innerTy b0
          Nothing => case !(matchExecBind fullN gdef lenv dArgs) of
            Just (aClosed, act, k) => bindThen False callFc (pure (Just aClosed)) act k
            Nothing =>
              let ar = length pmArgs in
              if length dArgs == ar then
                let callNormal = bindL (partitionCallArgs {target=Just gdef} callFc ar gdef dArgs lenv) $ \(params, rtTerms) =>
                                   if !(isUnitStateAction params.result)
                                     then bindL (cb.cbEnsureFnIO callFc call params lenv dArgs) $ \fnInfo => execute callFc call dArgs fnInfo rtTerms
                                     else execViaPartitioned callFc call dArgs [] params rtTerms
                in tryUnfoldInlineIO cb callFc lenv fullN gdef pmArgs body dArgs b0 callNormal
                     (\ib => do
                        Just retT <- map restOf <$> typePast False gdef.type dArgs lenv | Nothing => pure Nothing
                        True <- isUnitStateAction retT | False => pure Nothing
                        facts <- inlineFacts fullN ib
                        mFirstOk <- firstOperand (AtCall lenv) (<=) gdef facts dArgs
                        canUnfold <- if isJust mFirstOk || facts.inertFormation then pure True else isExecBranchBody ib
                        pure (toMaybe canUnfold mFirstOk))
                     (\finalEnv, rhsTm, b1 => withInlineCallSite callFc gdef $
                        lowerSpine EvalIO m cb callFc finalEnv rhsTm [] innerTy b1)
              else if S (length dArgs) == ar then
                lowerSpine EvalVal m cb callFc lenv head (dArgs ++ [PrimVal callFc WorldVal]) innerTy b0
              else if length dArgs > ar then
                let (callArgs, extraArgs) = splitAt ar dArgs in
                bindL (partitionCallArgs callFc ar gdef callArgs lenv) $ \(params, rtTerms) =>
                  case !(unfoldStaticBind callFc gdef rtTerms callArgs extraArgs lenv) of
                    Just nextTm => withInlineCallSite callFc gdef $
                      lowerSpine EvalIO m cb callFc lenv nextTm [] innerTy b0
                    Nothing => execViaPartitioned callFc call callArgs extraArgs params rtTerms
              else fallback
      dispatchExecDef _ _ _ _ = fallback
  lowerHead EvalVal m cb fc lenv head args ty b0 =
    map (liftCallOut m) <$> lowerNonLet cb fc lenv head args ty b0
  lowerHead EvalIO m cb fc lenv head args ty b0 =
    execFallback m cb fc lenv head args ty b0

  tryUnfoldInlineIO : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> LocalEnv vars -> Name -> GlobalDef -> (pmArgs : Scope) ->
                      Body pmArgs -> List (Term vars) -> FnBuilder ->
                      Core (Either FrontErr r) ->
                      (InlineBody pmArgs -> Core (Maybe (Maybe Nat))) ->
                      ({0 ws : Scope} -> LocalEnv ws -> Term ws -> FnBuilder -> Core (Either FrontErr r)) ->
                      LowerM {world} r
  tryUnfoldInlineIO cb fc lenv fullN gdef pmArgs body args b0 onMiss checkBody onHit = do
    st0 <- get LSt
    if length args /= length pmArgs || not !(isInlineOrForward gdef)
       || (isUserFCSet st0.userModSet gdef.location && not st0.activeFn.inUserCode) || not !(isAcyclicInlineVisited [] fullN)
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

  export
  lowerValueExpr : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> LocalEnv vars ->
                   Term vars -> Ty -> FnBuilder -> LowerM {world} (UOpId, FnBuilder)
  lowerValueExpr cb fc lenv tm expTy b0 = lowerSpine EvalVal DestExpr cb fc lenv tm [] expTy b0

  public export
  lowerExecIO : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> LocalEnv vars ->
                Term vars -> Ty -> FnBuilder -> LowerM {world} (UOpId, FnBuilder)
  lowerExecIO cb fc lenv tm innerTy b0 = lowerSpine EvalIO DestExpr cb fc lenv tm [] innerTy b0

  export
  lowerTail : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> LocalEnv vars ->
              Term vars -> LowerTarget -> FnBuilder -> LowerM {world} RegionEnd
  lowerTail cb fc lenv tm (TargetReturn retTy) b0    = lowerSpine EvalVal DestTail cb fc lenv tm [] retTy b0
  lowerTail cb fc lenv tm (TargetIOReturn innerTy) b0 = lowerSpine EvalIO  DestTail cb fc lenv tm [] innerTy b0

  ||| Single unified value-position lowering for unit-state binds (`io_bind`,
  ||| `Prelude.IO.(>>=)`, `Linear.ST.stBind`) and `%inline` pure-action combinators
  ||| into one outer unit-token closure whose body runs in `DestTail`.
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
            bindL (lowerTypeTerm fc aClosed) $ \aTy => case !(unwrapPureAction lenv act) of
              Just xTm =>
                bindL (lowerExprU cb fc lenv xTm aTy b0) $ \(xUid, b1) =>
                  emitFusedBind fc h lenv k (VRuntime xUid aTy) b1 $ \innerEnv, b2 =>
                    lowerSpine EvalIO DestTail cb fc innerEnv (localOf fc Nothing (Var.later Var.first)) [localOf fc Nothing Var.first] h.retTy b2
              Nothing =>
                bindL (ensureClosHandle (RuntimeBinder TUnit Owned) aTy) $ \actH => do
                  bindL (if !(formedAt ClosureInput (AtCall lenv) act)
                           then (\lv => Right (lv, b0)) <$> captureStaticVal fc lenv act
                           else bindL (lowerExprU cb fc lenv act (TClosure actH.closId) b0) $ \(u, b1) =>
                                  ok (VRuntime u (TClosure actH.closId), b1)) $ \(actLV, b1) =>
                    emitFusedBind fc h lenv k actLV b1 $ \innerEnv, b2 =>
                      bindL (lowerSpine EvalIO DestExpr cb fc innerEnv (localOf fc Nothing Var.first) [] aTy b2) $ \(xUid, b3) =>
                        let kEnv = LCons {x = MN (known Kx) 2} (VRuntime xUid aTy) innerEnv in
                        lowerSpine EvalIO DestTail cb fc kEnv (localOf fc Nothing (Var.later (Var.later Var.first))) [localOf fc Nothing Var.first] h.retTy b3
          Nothing => case gdef.definition of
            PMDef _ pmArgs body =>
              tryUnfoldInlineIO cb fc lenv fullN gdef pmArgs body args b0 (ok Nothing)
                (\ib => (\facts => toMaybe facts.inertFormation Nothing) <$> inlineFacts fullN ib)
                (\finalEnv, rhsTm, b1 => do
                   source <- prepareStatic finalEnv rhsTm
                   enterUnitAction fc h (freeIndicesSet 0 source) finalEnv b1 $ \innerEnv, b2 =>
                     withInlineCallSite fc gdef (lowerSpine EvalIO DestTail cb fc innerEnv source [] h.retTy b2))
            _ => ok Nothing
