-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
module TTImp.Elab.ImplicitBind

import Core.Case.CaseTree
import Core.Coverage
import Core.Env
import Core.Meta.Frontier
import Core.Meta.Store
import Core.Normalise
import Core.TT.Var
import Core.Unify
import Core.Value

import Idris.REPL.Opts
import Idris.Syntax

import TTImp.Elab.Check
import TTImp.Elab.Delayed
import TTImp.TTImp

import Libraries.Data.IntMap
import Libraries.Data.SnocList.SizeOf

%default covering

-- Kernel-checked reconstruction of `(outerEnv, Thin outer vars)` from `EState`
-- (0 `believe_me`: `rebuildThin` verifies scope equality at every binder).
withOuterSub : {vars : Scope} -> EState ->
               ({outer : Scope} -> Env Term outer -> Thin outer vars -> Core a) -> Core a
withOuterSub {vars} est k =
  let (outer ** oenv) = est.outerEnvBox in
  case rebuildThin {outer} {vars} est.thinMask of
    Just sub => k oenv sub
    Nothing  => throw (InternalError "Badly formed outer thinning mask")

mkOuterHole : {vars : _} ->
              {auto e : Ref EST EState} ->
              {auto c : Ref Ctxt Defs} ->
              {auto u : Ref UST UState} ->
              ElabInfo -> FC -> RigCount ->
              Name -> Env Term vars -> Maybe (Glued vars) ->
              Core (MetaId, Term vars, Term vars, Maybe (Glued vars))
mkOuterHole info loc rig n topenv (Just expty_in) = do
  est <- get EST
  expected <- getTerm expty_in
  withOuterSub est $ \oenv, sub =>
    case shrinkType expected sub of
      Nothing => do
        (mid, tm, ty, _) <- mkOuterHole info loc rig n topenv Nothing
        pure (mid, tm, ty, Just expty_in)
      Just exp' => do
        (mid, tm) <- implBindVarWithId loc rig oenv n exp'
        pure (mid, thin tm sub, thin exp' sub, Nothing)
mkOuterHole info loc rig n topenv Nothing = do
  est <- get EST
  withOuterSub est $ \oenv, sub => do
    nm <- genName !(intern ("type_of_" ++ nameRoot n))
    u <- uniVar
    (tyMid, ty) <- metaVarWithId loc erased oenv nm (TType loc u)
    when (allowsBindIfUnsolved info) $
      put EST (addBindIfUnsolved tyMid nm loc rig Explicit topenv (thin ty sub) (TType loc u) est)
    (mid, tm) <- implBindVarWithId loc rig oenv n ty
    pure (mid, thin tm sub, thin ty sub, Nothing)

underBinders : {vs : _} ->
               FC -> Env Term vs -> (ty : Term vs) -> Thin newvars vs ->
               Maybe (Term newvars, List (Term vs))
underBinders _ _ ty Refl = Just (ty, [])
underBinders {vs = x :: _} loc (b :: env) ty (Drop p) = do
  let arrow = Pi (binderLoc b) (multiplicity b) (piInfo b) (binderType b)
  (ty', args) <- underBinders loc env (Bind loc x arrow ty) p
  Just (ty', map weaken args ++ [Local loc Nothing (MkIx 0)])
underBinders _ _ _ _ = Nothing

export
mkPatternHole : {vars' : _} ->
                {auto e : Ref EST EState} ->
                {auto c : Ref Ctxt Defs} ->
                {auto u : Ref UST UState} ->
                FC -> RigCount -> Name -> Env Term vars' -> BindMode ->
                Maybe (Glued vars') ->
                Core (MetaId, Term vars', Term vars', Term vars', Maybe (Glued vars'))
mkPatternHole loc rig n env imode@(PI _) exp = do
  let info = MkElabInfo InType imode False True False NoContHint
  (mid, tm, exp', still) <- mkOuterHole info loc rig n env exp
  pure (mid, tm, exp', exp', still)
mkPatternHole loc rig n topenv imode (Just expty_in) = do
  est <- get EST
  expected <- getTerm expty_in
  withOuterSub est $ \oenv, sub =>
    case underBinders loc topenv expected sub of
      Nothing => mkPatternHole loc rig n topenv imode Nothing
      Just (exp', args) => do
        (mid, tm) <- implBindVarWithId loc rig oenv n exp'
        pure (mid, apply loc (thin tm sub) args, expected, thin exp' sub, Nothing)
mkPatternHole loc _ n _ _ _ =
  throw (GenericMsg loc ("Unknown type for pattern variable " ++ show n))

bindUnsolved : {vars : _} ->
               {auto c : Ref Ctxt Defs} ->
               {auto e : Ref EST EState} ->
               {auto u : Ref UST UState} ->
               FC -> ElabMode -> BindMode -> Env Term vars -> Core ()
bindUnsolved _ _ NONE _ = pure ()
bindUnsolved {vars} fc elabmode impmode venv = do
  est <- get EST
  let bifs = est.bindIfUnsolved
  unless (isNil bifs) $ do
    defs <- get Ctxt
    withOuterSub est $ \oenv, subvars =>
      traverse_ (mkImplicit defs oenv subvars) bifs
  where
    makeBoundVar : {outer, vs : _} ->
                   Name -> FC -> RigCount -> PiInfo (Term vs) ->
                   Env Term outer -> Env Term vs -> Thin outer vs -> Thin outer vars ->
                   Term vs -> Core (Term vs)
    makeBoundVar n loc rig p oenv inner sub subvars expected =
      case (case impmode of
              PI _ => map (\ty => (ty, [])) (shrinkType expected sub)
              _ => underBinders fc inner expected sub) of
        Nothing => do
          tmn <- toFullNames expected
          throw (GenericMsg fc ("Can't bind implicit " ++ show n ++ " of type " ++ show tmn))
        Just (exp', args) => do
          impn <- genVarName !(rootIdent n)
          (mid, tm) <- metaVarWithId fc rig oenv impn exp'
          let p' : PiInfo (Term vars) = forgetDef p
              ib = mkImplBinding venv (NameBinding mid loc rig p' (thin tm subvars) (thin exp' subvars))
          update EST { toBind $= ((impn, ib) ::) }
          pure (apply fc (thin tm sub) args)

    mkImplicit : {outer : _} ->
                 Defs -> Env Term outer -> Thin outer vars ->
                 BindIfUnsolvedEntry -> Core ()
    mkImplicit defs oenv subvars (MkBindIfUnsolved mid n loc rig mask (vs ** (env, p, tm, exp))) = do
      Just _ <- elaborationHole defs mid | Nothing => pure ()
      let Just sub = rebuildThin {outer} {vars = vs} mask
            | Nothing => throw (InternalError "Badly formed site thinning mask")
      bindtm <- makeBoundVar n loc rig p oenv env sub subvars !(normaliseHoles defs env exp)
      ignore $ unify (if onLHS elabmode then inLHS else inTerm) fc env tm bindtm

export
bindImplicits : {vars : Scope} ->
                FC -> BindMode -> List (Name, MetaId, ImplBindingAt vars) ->
                Term vars -> Term vars -> (Term vars, Term vars)
bindImplicits _ NONE _ scope scty = (scope, scty)
bindImplicits _ _ [] scope scty = (scope, scty)
bindImplicits {vars} fc mode imps_in scope scty =
  let imps = map (\(x, _, bind) => (tidyName x, x, bind)) imps_in in
  getBinds imps None scope scty
  where
    tidyName : Name -> Name
    tidyName (NS _ n) = tidyName n
    tidyName (PV n _) = tidyName n
    tidyName (Nested _ inner) = tidyName inner
    tidyName n = n

    getBinds : (imps : List (Name, Name, ImplBindingAt vars)) ->
               Bounds new -> Term vars -> Term vars ->
               (Term (new ++ vars), Term (new ++ vars))
    getBinds [] bs tm ty = (refsToLocals bs tm, refsToLocals bs ty)
    getBinds ((n, metan, NameBinding _ loc c p _ bty) :: rest) bs tm ty =
      let (tm', ty') = getBinds rest (Add n metan bs) tm ty
          bty' = refsToLocals bs bty
      in case mode of
           PI c' => (Bind fc _ (Pi fc c' Implicit bty') tm', TType fc (MN (known Ktop) 0))
           _ => (Bind fc _ (PVar loc c (map (weakenNs (sizeOf bs)) p) bty') tm',
                 Bind fc _ (PVTy fc c bty') ty')
    getBinds ((n, metan, AsBinding _ c _ _ bty bpat) :: rest) bs tm ty =
      let (tm', ty') = getBinds rest (Add n metan bs) tm ty
          bty' = refsToLocals bs bty
          bpat' = refsToLocals bs bpat
      in (Bind fc _ (PLet fc c bpat' bty') tm', Bind fc _ (PLet fc c bpat' bty') ty')

-- W3.1a + W3.2b: transition `MetaInfer | MetaImplicit` -> `MetaImpBind` in
-- `WorldArray MetaEntry` and notify `FrontierGraph.onMetaBound` (`#522`, `#526`).
implicitBind : {auto c : Ref Ctxt Defs} ->
               {auto u : Ref UST UState} ->
               MetaId -> Core ()
implicitBind mid = do
  defs <- get Ctxt
  Just _ <- elaborationHole defs mid | Nothing => pure ()
  bindImplicitMetaCtxt mid
  update Ctxt { frontiers $= snd . onMetaBound mid }
  removeHole mid

export
getToBind : {vars : _} ->
            {auto c : Ref Ctxt Defs} ->
            {auto e : Ref EST EState} ->
            {auto u : Ref UST UState} ->
            FC -> ElabMode -> BindMode ->
            Env Term vars -> (excepts : List Name) ->
            Core (List (Name, MetaId, ImplBindingAt vars))
getToBind _ _ NONE _ _ = pure []
getToBind {vars} fc elabmode impmode env excepts = do
  let mode = if onLHS elabmode then inLHS else inTerm
  ust0 <- get UST
  unless (IntMap.isEmpty (constraints ust0)) $ solveConstraints mode Normal
  bindUnsolved fc elabmode impmode env
  ust1 <- get UST
  unless (IntMap.isEmpty (constraints ust1)) $ solveConstraints mode Normal
  defs <- get Ctxt
  est <- get EST
  let tob = reverse (filter (\x => not (fst x `elem` excepts)) est.toBind)
  res <- normImps defs IntMap.empty tob
  pure (depSort res)
  where
    bindingTypeHere : ImplBindingAt vars -> Term vars
    bindingTypeHere (NameBinding _ _ _ _ _ ty) = ty
    bindingTypeHere (AsBinding _ _ _ _ ty _) = ty

    bindingTermHere : ImplBindingAt vars -> Term vars
    bindingTermHere (NameBinding _ _ _ _ tm _) = tm
    bindingTermHere (AsBinding _ _ _ tm _ _) = tm

    bindingMetasHere : ImplBindingAt vars -> IntMap Bool
    bindingMetasHere (NameBinding _ _ _ _ _ ty) = termMetas IntMap.empty ty
    bindingMetasHere (AsBinding _ _ _ _ ty pat) = termMetas (termMetas IntMap.empty ty) pat

    normBindingTy : Defs -> MetaId -> ImplBindingAt vars -> Core (ImplBindingAt vars)
    normBindingTy defs mid bound = do
      let bty = bindingTypeHere bound
      case impmode of
        COVERAGE => when !(isEmpty defs env !(nf defs env bty)) (throw ImpossibleCase)
        _ => pure ()
      ty <- normaliseHoles defs env bty
      case bound of
        NameBinding _ loc c p tm _ => pure (NameBinding mid loc c p tm ty)
        AsBinding _ c p tm _ pat => AsBinding mid c p tm ty <$> normaliseHoles defs env pat

    unsolvedAs : Defs -> Name -> ImplBindingAt vars -> Core (Maybe (Name, MetaId))
    unsolvedAs _ n@(PV {}) b =
      let mid = case b of { NameBinding m _ _ _ _ _ => m; AsBinding m _ _ _ _ _ => m }
      in pure (Just (n, mid))
    unsolvedAs defs _ b = do
      tmnf <- normaliseHoles defs env (bindingTermHere b)
      let Meta _ n' i _ = getFn tmnf | _ => pure Nothing
      Just _ <- elaborationHole defs i | Nothing => pure Nothing
      pure (Just (n', i))

    normImps : Defs -> IntMap () -> List (Name, ImplBinding) ->
               Core (List (Name, MetaId, ImplBindingAt vars))
    normImps _ _ [] = pure []
    normImps defs seen ((nm, ib) :: ts) = do
      here <- weakenBindingAt {vars} fc ib
      Just (n, mid) <- unsolvedAs defs nm here | Nothing => normImps defs seen ts
      let Nothing = IntMap.lookup mid seen | Just () => normImps defs seen ts
      b' <- normBindingTy defs mid here
      rest <- normImps defs (IntMap.insert mid () seen) ts
      pure ((n, mid, b') :: rest)

    depSort : List (Name, MetaId, ImplBindingAt vars) -> List (Name, MetaId, ImplBindingAt vars)
    depSort bs = map fst (sorted (map (\b@(_, _, ib) => (b, bindingMetasHere ib)) bs))
      where
        ins : ((Name, MetaId, ImplBindingAt vars), IntMap Bool) ->
              List ((Name, MetaId, ImplBindingAt vars), IntMap Bool) ->
              List ((Name, MetaId, ImplBindingAt vars), IntMap Bool)
        ins h [] = [h]
        ins h@((_, mid, _), _) (e :: rest) =
          case IntMap.lookup mid (snd e) of
            Just _  => h :: e :: rest
            Nothing => e :: ins h rest

        sorted : List ((Name, MetaId, ImplBindingAt vars), IntMap Bool) ->
                 List ((Name, MetaId, ImplBindingAt vars), IntMap Bool)
        sorted [] = []
        sorted (h :: hs) = ins h (sorted hs)

export
checkBindVar : {vars : _} ->
               {auto c : Ref Ctxt Defs} ->
               {auto u : Ref UST UState} ->
               {auto dl : Ref DLY DelayedElabs} ->
               {auto e : Ref EST EState} ->
               {auto s : Ref Syn SyntaxInfo} ->
               {auto o : Ref ROpts REPLOpts} ->
               RigCount -> ElabInfo ->
               NestedNames vars -> Env Term vars ->
               FC -> Name ->
               Maybe (Glued vars) ->
               Core (Term vars, Glued vars)
checkBindVar {vars} rig elabinfo nest env fc nm topexp = do
  let infoClean = clearContHint elabinfo
      alreadyInVars = case implicitMode infoClean of
                        PI _ => nm `elem` vars
                        _ => False
  if alreadyInVars
    then check rig infoClean nest env (IVar fc nm) topexp
    else do
      est0 <- get EST
      let n = PV nm est0.defining
      noteLHSPatVar (elabMode infoClean) nm
      est <- get EST
      case lookup n est.boundNames of
        Nothing => do
          (mid, tm, exp, bty, still) <- mkPatternHole fc rig n env (implicitMode infoClean) topexp
          case implicitMode infoClean of
            PI _ => setMetaInvertibleCtxt mid True
            _ => pure ()
          update EST { boundNames $= ((n, mkImplBinding env (NameBinding mid fc rig Explicit tm exp)) ::)
                     , toBind $= ((n, mkImplBinding env (NameBinding mid fc rig Explicit tm bty)) ::) }
          checkExp rig infoClean env fc tm (gnf env exp) still
        Just bty => do
          combine nm rig (bindingRig bty)
          let newRig = rig |+| bindingRig bty
          when (newRig /= bindingRig bty) $ do
            let upd = \(k, ib) => if k == n then (k, setBindingRig newRig ib) else (k, ib)
            update EST { boundNames $= map upd, toBind $= map upd }
            setMetaRigCtxt (bindingMetaId bty) newRig
          here <- weakenBindingAt {vars} fc bty
          let (tm, ty) = case here of
                NameBinding _ _ _ _ t e => (t, e)
                AsBinding _ _ _ t e _   => (t, e)
          checkExp rig infoClean env fc tm (gnf env ty) topexp
  where
    isIncompatible : RigCount -> RigCount -> Bool
    isIncompatible l r = (isLinear l || isLinear r) && linear < (l |+| r)

    combine : Name -> RigCount -> RigCount -> Core ()
    combine n l r = when (isIncompatible l r) (throw (LinearUsed fc 2 n))

settlePolyConstraints : {auto c : Ref Ctxt Defs} ->
                        {auto u : Ref UST UState} ->
                        List PolyConstraint -> Core ()
settlePolyConstraints [] = pure ()
settlePolyConstraints cons = do
  left <- filterM stillUnknown cons
  if length left < length cons
    then settlePolyConstraints left
    else traverse_ notConcrete left
  where
    stillUnknown : PolyConstraint -> Core Bool
    stillUnknown (MkPolyConstraint fc env arg x y) = do
      defs <- get Ctxt
      xnf <- liftNbE (whnfView defs env !(continueNF defs env x))
      case xnf of
        NApp _ (NMeta {}) _ => pure True
        t => do
          ynf <- continueNF defs env y
          res <- unify ({ atTop := False } inLHS) fc env t ynf
          whenJust (constraints res) $ \cs =>
            ignore $ newConstant fc erased env arg !(quoteCleared defs env t) cs
          pure False

    notConcrete : PolyConstraint -> Core ()
    notConcrete (MkPolyConstraint fc env arg _ y) = do
      defs <- get Ctxt
      when !(concrete defs env !(continueNF defs env y)) $
        throw (MatchTooSpecific fc env arg)

unifiedParts : List Unified -> Unified
unifiedParts us =
  InParts [ (i, u) | (i, u) <- zip [0 .. length us] us
                   , case u of { InParts [] => False; InParts (_ :: _) => True; Entirely => True } ]

-- W3.1a: reads solved metas directly from `WorldArray MetaEntry` (`metaSolutionTerm`).
unifiedIn : {auto c : Ref Ctxt Defs} ->
            (marks : List Name) -> (top : Bool) -> Term vars -> Core Unified
unifiedIn [] _ _ = pure noneUnified
unifiedIn marks top tm = go IntMap.empty top tm
  where
    go : {0 vs : Scope} -> IntMap () -> Bool -> Term vs -> Core Unified
    go seen isTop (Meta fc n i args) = do
      let False = n `elem` marks | True => pure Entirely
      let Nothing = IntMap.lookup i seen | Just () => pure noneUnified
      Just entry <- lookupMeta i | Nothing => pure noneUnified
      let Just soln = metaSolutionTerm entry | Nothing => pure noneUnified
      go (IntMap.insert i () seen) isTop (expandMeta fc soln args)
    go seen _ (As _ _ _ p) = go seen False p
    go seen _ (Erased _ (Dotted p)) = go seen False p
    go seen _ (TDelay _ _ _ v) = pure (unifiedParts [Entirely, !(go seen False v)])
    go seen _ (Bind _ _ (Pi _ _ _ s) t) = pure (unifiedParts [!(go seen False s), !(go seen False t)])
    go seen isTop t = do
      let (Ref _ nt _, args) = getFnArgs t | _ => pure noneUnified
      if isTop || isJust (isCon nt)
        then unifiedParts <$> traverse (go seen False) args
        else pure noneUnified

export
checkBindHere : {vars : _} ->
                {auto c : Ref Ctxt Defs} ->
                {auto u : Ref UST UState} ->
                {auto dl : Ref DLY DelayedElabs} ->
                {auto e : Ref EST EState} ->
                {auto s : Ref Syn SyntaxInfo} ->
                {auto o : Ref ROpts REPLOpts} ->
                RigCount -> ElabInfo ->
                NestedNames vars -> Env Term vars ->
                FC -> BindMode -> RawImp ->
                Maybe (Glued vars) ->
                Core (Term vars, Glued vars)
checkBindHere rig elabinfo nest env fc bindmode tm exp = do
  est0 <- get EST
  let oldCurDepth    = est0.curDepth
      oldOuterActive = est0.outerActive
      oldThinMask    = est0.thinMask
      oldOuterEnvBox = est0.outerEnvBox
      oldBifs        = est0.bindIfUnsolved
      dontbind       = map fst est0.toBind
      canBind        = case bindmode of { NONE => False; _ => True }
  put EST (enterBindHereEnv canBind env est0)
  constart <- getNextMetaCtxt
  let innerInfo = { implicitMode := bindmode, bindingVars := canBind } (clearContHint elabinfo)
  (tmv, tmt) <- check rig innerInfo nest env tm exp
  let solvemode = if onLHS (elabMode elabinfo) then inLHS else inTerm
  delayed <- get DLY
  unless (isNil delayed) $
    catch (retryDelayed solvemode delayed)
          (\err => put DLY (the DelayedElabs []) *> throw err)
  ust <- get UST
  let cons = polyConstraints ust
  unless (isNil cons) $ do
    put UST ({ polyConstraints := [] } ust)
    settlePolyConstraints cons
  case bindmode of
    PI _ => solveConstraintsAfter constart solvemode MatchArgs
    _ => pure ()
  solveConstraintsAfter constart solvemode Defaults
  uni <- if onLHS (elabMode elabinfo) then unifiedIn (marks !(get EST)) True tmv else pure noneUnified
  dotted <- checkDots
  update EST { unified := (dotted, uni) }
  argImps <- getToBind fc (elabMode elabinfo) bindmode env dontbind
  clearToBind dontbind
  update EST $ \st =>
    { curDepth := oldCurDepth
    , outerActive := oldOuterActive
    , thinMask := oldThinMask
    , outerEnvBox := oldOuterEnvBox
    , bindIfUnsolved := oldBifs
    , boundNames := []
    } st
  if isNil argImps
    then checkExp rig (clearContHint elabinfo) env fc tmv tmt exp
    else do
      ty <- getTerm tmt
      defs <- get Ctxt
      let (bv, bt) = bindImplicits fc bindmode argImps
                       !(normaliseHoles defs env tmv)
                       !(normaliseHoles defs env ty)
      traverse_ (\(_, mid, _) => implicitBind mid) argImps
      checkExp rig (clearContHint elabinfo) env fc bv (gnf env bt) exp
