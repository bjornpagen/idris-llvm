-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
module TTImp.Elab.ImplicitBind

import Core.Case.CaseTree
import Core.Coverage
import Core.Context
import Core.Env
import Core.Meta.Frontier
import Core.Meta.Store
import Core.Normalise
import Core.Unify
import Core.Value

import Idris.Syntax

import TTImp.Elab.Check
import TTImp.Elab.Delayed
import TTImp.TTImp

import Libraries.Data.IntMap
import Libraries.Data.SnocList.SizeOf

%default covering

-- Make a hole for an unbound implicit in the outer environment
mkOuterHole : {vars : _} ->
              {auto e : Ref EST EState} ->
              {auto c : Ref Ctxt Defs} ->
              {auto u : Ref UST UState} ->
              FC -> RigCount ->
              Name -> Env Term vars -> Maybe (Glued vars) ->
              Core (MetaId, Term vars, Term vars, Maybe (Glued vars))
mkOuterHole {vars} loc rig n topenv (Just expty_in) = do
  MkOuterScope oenv sub <- outerScope {vars} !(get EST)
  expected <- getTerm expty_in
  case shrinkType expected sub of
    -- Can't shrink so rely on unification with expected type later
    Nothing => do
      (mid, tm, ty, _) <- mkOuterHole loc rig n topenv Nothing
      pure (mid, tm, ty, Just expty_in)
    Just exp' => do
      (mid, tm) <- implBindVarWithId loc rig oenv n exp'
      pure (mid, thin tm sub, thin exp' sub, Nothing)
mkOuterHole {vars} loc rig n topenv Nothing = do
  MkOuterScope oenv sub <- outerScope {vars} !(get EST)
  nm <- genName !(intern ("type_of_" ++ nameRoot n))
  u <- uniVar
  (tyMid, ty) <- metaVarWithId loc erased oenv nm (TType loc u)
  addBindIfUnsolved tyMid nm loc rig Explicit topenv (thin ty sub) (TType loc u)
  (mid, tm) <- implBindVarWithId loc rig oenv n ty
  pure (mid, thin tm sub, thin ty sub, Nothing)

-- What a hole of type `ty` under a pattern's binders is in the outer
-- environment: its type over them, and their variables, outermost first,
-- which it is applied to. A codomain may use its argument, and a pattern's
-- does wherever it can: `Nat -> _` is every function type from `Nat`.
underBinders : {vs : _} ->
               FC -> Env Term vs -> (ty : Term vs) -> Thin newvars vs ->
               Maybe (Term newvars, List (Term vs))
underBinders _ _ ty Refl = Just (ty, [])
underBinders {vs = x :: _} loc (b :: env) ty (Drop p) = do
  let arrow = Pi (binderLoc b) (multiplicity b) (piInfo b) (binderType b)
  (ty', args) <- underBinders loc env (Bind loc x arrow ty) p
  Just (ty', map weaken args ++ [Local loc Nothing (MkIx 0)])
underBinders _ _ _ _ = Nothing

-- Make a hole standing for the pattern variable, which we'll instantiate
-- with a bound pattern variable later.
-- Returns the hole and its term, its expected type (this is the type we'll
-- use when we see the name later), the type the binder will need to be when
-- we instantiate it, and the expected type where the hole's is still to
-- unify with it: made at that type, it is that type.
export
mkPatternHole : {vars' : _} ->
                {auto e : Ref EST EState} ->
                {auto c : Ref Ctxt Defs} ->
                {auto u : Ref UST UState} ->
                FC -> RigCount -> Name -> Env Term vars' -> BindMode ->
                Maybe (Glued vars') ->
                Core (MetaId, Term vars', Term vars', Term vars', Maybe (Glued vars'))
mkPatternHole loc rig n env (PI _) exp = do
  (mid, tm, exp', still) <- mkOuterHole loc rig n env exp
  pure (mid, tm, exp', exp', still)
mkPatternHole {vars'} loc rig n topenv imode (Just expty_in) = do
  MkOuterScope oenv sub <- outerScope {vars = vars'} !(get EST)
  expected <- getTerm expty_in
  let Just (exp', args) = underBinders loc topenv expected sub
        | Nothing => mkPatternHole loc rig n topenv imode Nothing
  (mid, tm) <- implBindVarWithId loc rig oenv n exp'
  pure (mid, apply loc (thin tm sub) args, expected, thin exp' sub, Nothing)
mkPatternHole loc _ n _ _ _ =
  throw (GenericMsg loc ("Unknown type for pattern variable " ++ show n))

-- For any of the 'bindIfUnsolved' - these were added as holes during
-- elaboration, but are as yet unsolved, so create a pattern variable for
-- them and unify.
-- (This is only when we're in a mode that allows unbound implicits)
bindUnsolved : {vars : _} ->
               {auto c : Ref Ctxt Defs} ->
               {auto e : Ref EST EState} ->
               {auto u : Ref UST UState} ->
               FC -> ElabMode -> BindMode -> Env Term vars -> Core ()
bindUnsolved _ _ NONE _ = pure ()
bindUnsolved {vars} fc elabmode impmode venv = do
  est <- get EST
  let bifs@(_ :: _) = est.bindIfUnsolved | [] => pure ()
  defs <- get Ctxt
  MkOuterScope oenv sub <- outerScope {vars} est
  traverse_ (mkImplicit defs oenv sub) bifs
  where
    -- The outer environment is one, but the hole's scope and this one may
    -- each hold it under its own names (`here`, `outer`).
    makeBoundVar : {here, outer, vs : _} ->
                   Name -> FC -> RigCount -> PiInfo (Term vs) ->
                   CompatibleVars here outer -> CompatibleVars outer here ->
                   Env Term outer -> Env Term vs -> Thin here vs -> Thin outer vars ->
                   Term vs -> Core (Term vs)
    makeBoundVar {here} {vs} n loc rig p out back oenv inner sub subvars expected =
      case the (Maybe (Term here, List (Term vs))) (case impmode of
              PI _ => map (\ty => (ty, [])) (shrinkType expected sub)
              _ => underBinders fc inner expected sub) of
        Nothing => do
          tmn <- toFullNames expected
          throw (GenericMsg fc ("Can't bind implicit " ++ show n ++ " of type " ++ show tmn))
        Just (type, args) => do
          let exp' = compatTerm out type
          impn <- genVarName !(rootIdent n)
          (mid, tm) <- metaVarWithId fc rig oenv impn exp'
          let p' : PiInfo (Term vars) = forgetDef p
              ib = mkImplBinding venv (NameBinding mid loc rig p' (thin tm subvars) (thin exp' subvars))
          update EST { toBind $= ((impn, ib) ::) }
          pure (apply fc (thin (compatTerm back tm) sub) args)

    mkImplicit : {outer : _} ->
                 Defs -> Env Term outer -> Thin outer vars ->
                 BindIfUnsolved -> Core ()
    mkImplicit {outer} defs oenv subvars (MkBindIfUnsolved mid n loc rig env p tm exp (MkOuterScope {outer = here} _ sub)) = do
      Just _ <- elaborationHole defs mid | Nothing => pure ()
      let Just (out, back) = [| MkPair (renaming here outer) (renaming outer here) |]
            | Nothing => throw (InternalError "An unsolved implicit is of another outer environment")
      bindtm <- makeBoundVar n loc rig p out back oenv env sub subvars !(normaliseHoles defs env exp)
      ignore $ unify (if onLHS elabmode then inLHS else inTerm) fc env tm bindtm

-- Bind implicit arguments, returning the new term and its updated type
export
bindImplicits : {vars : Scope} ->
                FC -> BindMode -> List (Name, MetaId, ImplBindingAt vars) ->
                Term vars -> Term vars -> (Term vars, Term vars)
bindImplicits _ NONE _ scope scty = (scope, scty)
bindImplicits {vars} fc mode imps_in scope scty =
  let imps = map (\(x, _, bind) => (tidyName x, x, bind)) imps_in in
  getBinds imps None scope scty
  where
    -- Turn the pattern variable name into the user's original choice,
    -- now that there's no longer a risk of clash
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

implicitBind : {auto c : Ref Ctxt Defs} ->
               {auto u : Ref UST UState} ->
               MetaId -> Core ()
implicitBind mid = do
  defs <- get Ctxt
  Just _ <- elaborationHole defs mid | Nothing => pure ()
  bindImplicitMetaCtxt mid
  update Ctxt { frontiers $= onMetaBound mid }
  removeHole mid

-- 'toBind' are the names which are to be implicitly bound (pattern bindings and
-- unbound implicits).
-- Return the names in the order they should be bound: i.e. respecting
-- dependencies between types, and putting @-patterns last because their
-- value is determined from the patterns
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
  solveConstraints mode Normal
  bindUnsolved fc elabmode impmode env
  solveConstraints mode Normal
  defs <- get Ctxt
  est <- get EST
  let tob = reverse (filter (\x => not (fst x `elem` excepts)) est.toBind)
  -- Make sure all the hole names are normalised in the implicitly
  -- bound types, because otherwise we'll bind them too
  res <- normImps defs IntMap.empty tob
  pure (depSort res)
  where
    bindingTypeHere : ImplBindingAt vars -> Term vars
    bindingTypeHere (NameBinding _ _ _ _ _ ty) = ty
    bindingTypeHere (AsBinding _ _ _ _ ty _) = ty

    bindingTermHere : ImplBindingAt vars -> Term vars
    bindingTermHere (NameBinding _ _ _ _ tm _) = tm
    bindingTermHere (AsBinding _ _ _ tm _ _) = tm

    bindingMetasHere : ImplBindingAt vars -> MetaMap ()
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

    -- The hole to bind for a name: its own if the source wrote the name, else
    -- the one it reduces to. None if that is something concrete, and a goal the
    -- source wrote is: it stays its author's to give, for no caller to choose.
    unsolvedAs : Defs -> Name -> MetaId -> ImplBindingAt vars -> Core (Maybe (Name, MetaId))
    unsolvedAs _ n@(PV {}) mid _ = pure (Just (n, mid))
    unsolvedAs defs _ _ b = do
      tmnf <- normaliseHoles defs env (bindingTermHere b)
      let Meta _ n' i _ = getFn tmnf | _ => pure Nothing
      Just _ <- elaborationHole defs i | Nothing => pure Nothing
      pure (Just (n', i))

    normImps : Defs -> MetaMap () -> List (Name, ImplBinding) ->
               Core (List (Name, MetaId, ImplBindingAt vars))
    normImps _ _ [] = pure []
    normImps defs seen ((nm, ib) :: ts) = do
      here <- weakenBindingAt {vars} fc ib
      Just (n, mid) <- unsolvedAs defs nm (bindingMetaId ib) here | Nothing => normImps defs seen ts
      let Nothing = IntMap.lookup mid seen | Just () => normImps defs seen ts
      b' <- normBindingTy defs mid here
      rest <- normImps defs (IntMap.insert mid () seen) ts
      pure ((n, mid, b') :: rest)

    -- Sort the list of implicits so that each binding is inserted *after*
    -- all the things it depends on (assumes no cycles): a binding goes
    -- before the first one after it whose type (or as-pattern) uses it as a
    -- metavariable. What each binding uses is found once, beside it.
    depSort : List (Name, MetaId, ImplBindingAt vars) -> List (Name, MetaId, ImplBindingAt vars)
    depSort bs = map fst (sorted (map (\b@(_, _, ib) => (b, bindingMetasHere ib)) bs))
      where
        ins : ((Name, MetaId, ImplBindingAt vars), MetaMap ()) ->
              List ((Name, MetaId, ImplBindingAt vars), MetaMap ()) ->
              List ((Name, MetaId, ImplBindingAt vars), MetaMap ())
        ins h [] = [h]
        ins h@((_, mid, _), _) (e :: rest) =
          case IntMap.lookup mid (snd e) of
            Just _  => h :: e :: rest
            Nothing => e :: ins h rest

        sorted : List ((Name, MetaId, ImplBindingAt vars), MetaMap ()) ->
                 List ((Name, MetaId, ImplBindingAt vars), MetaMap ())
        sorted [] = []
        sorted (h :: hs) = ins h (sorted hs)

export
checkBindVar : {vars : _} ->
               {auto c : Ref Ctxt Defs} ->
               {auto u : Ref UST UState} ->
               {auto dl : Ref DLY DelayedElabs} ->
               {auto e : Ref EST EState} ->
               {auto s : Ref Syn SyntaxInfo} ->
               RigCount -> ElabInfo ->
               NestedNames vars -> Env Term vars ->
               FC -> Name ->
               Maybe (Glued vars) ->
               Core (Term vars, Glued vars)
checkBindVar {vars} rig elabinfo nest env fc nm topexp = do
  -- In types, a name already in scope denotes that variable.
  let False = case implicitMode elabinfo of
                PI _ => nm `elem` vars
                _ => False
        | True => check rig elabinfo nest env (IVar fc nm) topexp
  est <- get EST
  let n = PV nm est.defining
  noteLHSPatVar (elabMode elabinfo) nm
  let Just bty = lookup n est.boundNames
        | Nothing => do
            (mid, tm, exp, bty, still) <- mkPatternHole fc rig n env (implicitMode elabinfo) topexp
            -- In PI mode, it's invertible like any other pi bound thing
            case implicitMode elabinfo of
              PI _ => setInvertible fc mid
              _ => pure ()
            update EST { boundNames $= ((n, mkImplBinding env (NameBinding mid fc rig Explicit tm exp)) ::)
                       , toBind $= ((n, mkImplBinding env (NameBinding mid fc rig Explicit tm bty)) ::) }
            checkExp rig elabinfo env fc tm (gnf env exp) still
  combine nm rig (bindingRig bty)
  let newRig = rig |+| bindingRig bty
  when (newRig /= bindingRig bty) $ do
    let upd = \(k, ib) => if k == n then (k, setBindingRig newRig ib) else (k, ib)
    update EST { boundNames $= map upd, toBind $= map upd }
    setMetaRigCtxt (bindingMetaId bty) newRig
  (tm, ty) <- (\case NameBinding _ _ _ _ t e => (t, e)
                     AsBinding _ _ _ t e _   => (t, e)) <$> weakenBindingAt {vars} fc bty
  checkExp rig elabinfo env fc tm (gnf env ty) topexp
  where
    -- Two variables are incompatible if at least one of them appears in a linear position
    -- and their sum is bigger than 1
    isIncompatible : RigCount -> RigCount -> Bool
    isIncompatible l r = (isLinear l || isLinear r) && linear < (l |+| r)

    combine : Name -> RigCount -> RigCount -> Core ()
    combine n l r = when (isIncompatible l r) (throw (LinearUsed fc 2 n))

-- What a left-hand side's patterns ask of their expected types. While an
-- expected type is unknown its pattern waits, since settling another may fix
-- it; one that stays unknown must not have a concrete pattern. What
-- unification leaves open holds until it is solved.
settlePolyConstraints : {auto c : Ref Ctxt Defs} ->
                        {auto u : Ref UST UState} ->
                        List PolyConstraint -> Core ()
settlePolyConstraints cons = do
  left <- filterM stillUnknown cons
  if length left < length cons
    then settlePolyConstraints left
    else traverse_ notConcrete left
  where
    stillUnknown : PolyConstraint -> Core Bool
    stillUnknown (MkPolyConstraint fc env arg x y) = do
      defs <- get Ctxt
      case !(continueNF defs env x) of
        NApp _ (NMeta {}) _ => pure True
        t => do
          res <- unify ({ atTop := False } inLHS) fc env t !(continueNF defs env y)
          whenJust (constraints res) $ \cs =>
            ignore $ newConstant fc erased env arg !(quoteCleared defs env t) cs
          pure False

    notConcrete : PolyConstraint -> Core ()
    notConcrete (MkPolyConstraint fc env arg _ y) = do
      defs <- get Ctxt
      when !(concrete defs env !(continueNF defs env y)) $
        throw (MatchTooSpecific fc env arg)

-- What unification found of a pattern's parts, each part by its place
-- among them; a part the clause wrote is no place of it.
unifiedParts : List Unified -> Unified
unifiedParts us =
  InParts [ (i, u) | (i, u) <- zip [0 .. length us] us
                   , case u of { InParts [] => False; InParts (_ :: _) => True; Entirely => True } ]

-- Where a pattern's holes for the arguments it leaves to unification
-- (`marks`) stand, read before their solutions are put in place, along the
-- parts the case tree splits a pattern into, from the function a left-hand
-- side defines (`top`). Any other solved hole is read through its solution,
-- past its binders: what waited for an argument further left stands as one.
-- A delay's type no clause can write.
unifiedIn : {auto c : Ref Ctxt Defs} ->
            (marks : List Name) -> (top : Bool) -> Term vars -> Core Unified
unifiedIn [] _ _ = pure noneUnified
unifiedIn marks top tm = go IntMap.empty top tm
  where
    go : {0 vs : Scope} -> MetaMap () -> Bool -> Term vs -> Core Unified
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
                RigCount -> ElabInfo ->
                NestedNames vars -> Env Term vars ->
                FC -> BindMode -> RawImp ->
                Maybe (Glued vars) ->
                Core (Term vars, Glued vars)
checkBindHere rig elabinfo nest env fc bindmode tm exp = do
  est0 <- get EST
  let dontbind = map fst est0.toBind
  -- Unbound implicits have access to whatever is in scope here.
  put EST (enterBindHere env est0)
  constart <- getNextMetaCtxt
  (tmv, tmt) <- check rig ({ implicitMode := bindmode } elabinfo) nest env tm exp
  let solvemode = if onLHS (elabMode elabinfo) then inLHS else inTerm
  delayed <- get DLY
  catch (retryDelayed solvemode delayed)
        (\err => put DLY (the DelayedElabs []) *> throw err)
  -- Check all the patterns standing for polymorphic variables are
  -- indeed polymorphic
  ust <- get UST
  let cons = polyConstraints ust
  put UST ({ polyConstraints := [] } ust)
  settlePolyConstraints cons
  -- In a type, an implicit argument still unsolved is about to be
  -- bound as an argument of the type, standing for any value, outside
  -- every local the type binds. So the arguments of the applications
  -- a postponed constraint relates are matched first, as they are for
  -- any other term before its defaults: `firstOf w`, with
  -- `firstOf : P (xs ++ ys) n -> P xs n` and `w : P (as ++ bs) n`,
  -- has `xs` solved by `as` here, as on a right-hand side. Binding
  -- `xs` first would leave a constraint between `as` and a name bound
  -- outside it, which nothing solves. A left-hand side's unsolved
  -- implicit, and the coverage check's, becomes a pattern variable
  -- instead, and keeps the order it had; with no binding, none is
  -- bound.
  case bindmode of
    PI _ => solveConstraintsAfter constart solvemode MatchArgs
    PATTERN => pure ()
    COVERAGE => pure ()
    NONE => pure ()
  solveConstraintsAfter constart solvemode Defaults
  -- What the pattern leaves to unification, where it stands, read
  -- while each hole for it is still a hole (`normaliseHoles`, below,
  -- puts the solutions in their places).
  uni <- if onLHS (elabMode elabinfo) then unifiedIn (marks !(get EST)) True tmv else pure noneUnified
  -- Check dot patterns unifying with the claimed thing before binding names
  dotted <- checkDots
  update EST { unified := (dotted, uni) }
  argImps <- getToBind fc (elabMode elabinfo) bindmode env dontbind
  clearToBind dontbind
  update EST { outer := est0.outer, bindIfUnsolved := est0.bindIfUnsolved, boundNames := [] }
  ty <- getTerm tmt
  defs <- get Ctxt
  let (bv, bt) = bindImplicits fc bindmode argImps
                   !(normaliseHoles defs env tmv)
                   !(normaliseHoles defs env ty)
  traverse_ (\(_, mid, _) => implicitBind mid) argImps
  checkExp rig elabinfo env fc bv (gnf env bt) exp
