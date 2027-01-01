-- SPDX-License-Identifier: BSD-3-Clause AND MIT
-- Adapted from elaboration-zoo (GluedEval.hs) and smalltt (Evaluation.hs).
-- Copyright (c) 2016, 2020, 2021, 2026 András Kovács, Edwin Brady, Bjorn Pagen
module Core.Normalise.Quote

import Core.Case.CaseTree
import Core.Context
import Core.Env
import Core.NbE
import Core.Normalise.Eval
import Core.Normalise.Run
import Core.Value

%default covering

-- Read back in `env`, whose length is `baseLvl`, under `bdepth` binders
-- crossed since: the next one's variable is the level past them all.
parameters {0 free : Scope} (defs : Defs) (env : Env Term free) (baseLvl : Int)
  -- The variable of a binder being read back. It may be a `let`'s, so it is
  -- not marked as none (`Local`'s `Just False`): the evaluator would never
  -- look its value up again.
  crossed : (0 x : Name) -> FC -> (bdepth : Int) -> Closure free
  crossed x fc bdepth =
    MkNFClosure defaultOpts env (NApp fc (NLocal Nothing (MkLvl (baseLvl + bdepth)) (BoundLvl x)) [])

  localAt : {0 bound : Scope} -> (bdepth : Int) -> FC -> Maybe Bool -> Lvl -> Term (bound ++ free)
  localAt bdepth fc mrig lvl = Local fc mrig (lvlToIx (baseLvl + bdepth) lvl)

  mutual
    quoteArg : {0 bound : Scope} -> LookupScope ->
               (bdepth : Int) -> Closure free -> NbE (Term (bound ++ free))
    quoteArg scope bdepth (MkSharedClosure var _) = quoteArg scope bdepth var
    -- No `let`'s variable, so itself: most of what an unknown is applied to.
    quoteArg _ bdepth (MkClosure o _ EmptyL _ (Local fc r@(Just False) ix)) =
      pure (localAt bdepth fc r (outerLvl baseLvl o ix))
    quoteArg scope bdepth a = quoteNF scope bdepth !(evalClosureGlued scope defs a)

    -- The arguments are already in application order. Each one extends
    -- the term at its own source location as soon as it is read back.
    quoteApplied : {0 bound : Scope} -> LookupScope -> (bdepth : Int) ->
                   Term (bound ++ free) -> Stack free -> NbE (Term (bound ++ free))
    quoteApplied _ _ f [] = pure f
    quoteApplied scope bdepth f ((fc, a) :: args) =
      quoteApplied scope bdepth (App fc f !(quoteArg scope bdepth a)) args

    quoteHead : {0 bound : Scope} -> LookupScope ->
                (bdepth : Int) -> FC -> NHead free -> NbE (Term (bound ++ free))
    quoteHead _ bdepth fc (NLocal mrig lvl _) = pure (localAt bdepth fc mrig lvl)
    quoteHead _ _ fc (NRef rk n) = pure (Ref fc (nameTypeOf rk) n)
    quoteHead scope bdepth fc (NMeta n i args) =
      Meta fc n i <$> traverse (quoteArg scope bdepth) args

    quotePi : {0 bound : Scope} -> LookupScope ->
              (bdepth : Int) -> PiInfo (Closure free) -> NbE (PiInfo (Term (bound ++ free)))
    quotePi scope bdepth = NbE.PiInfo.traverse (quoteArg scope bdepth)

    quoteBinder : {0 bound : Scope} -> LookupScope ->
                  (bdepth : Int) -> Binder (Closure free) -> NbE (Binder (Term (bound ++ free)))
    quoteBinder scope bdepth = NbE.Binder.traverse (quoteArg scope bdepth)

    -- A binder's scope at the variable it binds. One that is only a shared
    -- `let`'s variable is that variable, as an argument is (`quoteArg`): its
    -- value is written at the `let`, and written here too, a nest of such
    -- `let`s would double at each. One applied is its value applied: the
    -- totality check follows a `let`'s variable only where it stands alone
    -- (`CallGraph.findSC`), and would lose the calls its value makes.
    sharedResult : ScopeClosure free -> Closure free -> Maybe (Closure free)
    sharedResult (Sharing val sc) var = sharedResult sc (MkSharedClosure var val)
    sharedResult (Applied _ _ sc []) var = sharedResult sc var
    sharedResult (Evaluating o ev env' locs sc []) var =
      case mkClosure o ev (ConsL var locs) env' sc of
        MkSharedClosure v _ => Just v
        _ => Nothing
    sharedResult _ _ = Nothing

    quoteScope : {0 bound : Scope} -> LookupScope ->
                 (bdepth : Int) -> ScopeClosure free -> Closure free ->
                 NbE (Term (bound ++ free))
    quoteScope scope bdepth (Sharing val sc) var = quoteScope scope bdepth sc (MkSharedClosure var val)
    quoteScope scope bdepth (Evaluating o ev env' locs sc []) var =
      quoteArg scope bdepth (mkClosure o ev (ConsL var locs) env' sc)
    quoteScope scope bdepth sc var = case sharedResult sc var of
      Just v => quoteArg scope bdepth v
      Nothing => quoteNF scope bdepth !(applyScopeGlued scope defs sc var)

    quoteNF : {0 bound : Scope} -> LookupScope ->
              (bdepth : Int) -> NF free -> NbE (Term (bound ++ free))
    quoteNF scope bdepth (NBind fc n b sc) = do
      sc' <- quoteScope {bound = n :: bound} scope (bdepth + 1) sc (crossed n fc bdepth)
      (\b' => Bind fc n b' sc') <$> quoteBinder scope bdepth b
    quoteNF scope bdepth (NApp fc f args) = do
      f' <- quoteHead scope bdepth fc f
      quoteApplied scope bdepth f' args
    -- Glue reads back as what the scope shows of its run: the call as it was
    -- made where the scope withholds its definition.
    quoteNF scope bdepth vg@(VGlue {}) = quoteNF scope bdepth !(forceWHNF defs scope vg)
    -- Closed naturals held as counts read back as `natTerm` (`literalIn`).
    quoteNF scope bdepth (NDCon fc n t ar args) = case literalIn args of
      Just (m, i) => pure (natTerm fc m i)
      Nothing => quoteApplied scope bdepth (Ref fc (DataCon t ar) n) args
    quoteNF scope bdepth (NTCon fc n ar args) =
      quoteApplied scope bdepth (Ref fc (TyCon ar) n) args
    quoteNF scope bdepth (NAs fc side n pat) =
      As fc side <$> quoteNF scope bdepth n <*> quoteNF scope bdepth pat
    quoteNF scope bdepth (NDelayed fc r arg) =
      TDelayed fc r <$> quoteNF scope bdepth arg
    quoteNF scope bdepth (NDelay fc r ty tm) = do
      tm' <- quoteArg scope bdepth (toHolesOnly tm)
      (\ty' => TDelay fc r ty' tm') <$> quoteArg scope bdepth (toHolesOnly ty)
    quoteNF scope bdepth (NForce fc r tm args) = do
      -- A force reads its arguments before its head.
      args' <- traverse (\(loc, a) => (loc,) <$> quoteArg scope bdepth a) args
      (`applyStackWithFC` args') <$> case tm of
        NDelay _ _ _ a => quoteArg scope bdepth a
        _ => TForce fc r <$> quoteNF scope bdepth tm
    quoteNF _ _ (NPrimVal fc c) = pure (PrimVal fc c)
    quoteNF _ _ (NErased fc Placeholder) = pure (Erased fc Placeholder)
    quoteNF _ _ (NErased fc Impossible) = pure (Erased fc Impossible)
    quoteNF scope bdepth (NErased fc (Dotted t)) = Erased fc . Dotted <$> quoteNF scope bdepth t
    quoteNF _ _ (NType fc u) = pure (TType fc u)

||| What reads back to a term: a value, or a closure, evaluated first.
public export
interface Quote tm where
  valueIn : {0 vars : Scope} -> LookupScope -> Defs -> tm vars -> NbE (NF vars)
  ||| As `valueIn`, but each `let` its parts would put in stays a `let`.
  valueSharing : {0 vars : Scope} -> LookupScope -> Defs -> tm vars -> NbE (NF vars)

export
Quote NF where
  valueIn _ _ v = pure v
  valueSharing scope defs v = case partsShareLets v of
    VGlue fc hd args ev env => forceWHNF defs scope (VGlue fc hd args (sharingLets ev) env)
    shared => forceWHNF defs scope shared

export
Quote Closure where
  valueIn = evalClosureGlued
  valueSharing scope defs = evalClosureGlued scope defs . toSharedLets

||| A value read back, seeing only what always reduces, under `bdepth` binders
||| crossed since `env`.
export
quoteClearedAtNbE : {0 bound, vars : Scope} ->
                    Defs -> Env Term vars -> (bdepth : Int) -> NF vars ->
                    NbE (Term (bound ++ vars))
quoteClearedAtNbE defs env = quoteNF defs env (lengthInt env) ReturnsReducing

quoteAtNbE : {0 vars : Scope} ->
             LookupScope -> Defs -> Env Term vars -> NbE (NF vars) -> NbE (Term vars)
quoteAtNbE scope defs env v = quoteNF defs env (lengthInt env) {bound = []} scope 0 !v

export
quote : Quote tm => {0 vars : Scope} -> Defs -> Env Term vars -> tm vars -> Core (Term vars)
quote defs env tm = liftNbE (quoteAtNbE ReturnsEvery defs env (valueIn ReturnsEvery defs tm))

||| Quote seeing only `alwaysReduce` definitions, without copying `Defs`/`Context`.
export
quoteCleared : Quote tm => {0 vars : Scope} -> Defs -> Env Term vars -> tm vars -> Core (Term vars)
quoteCleared defs env tm = liftNbE (quoteAtNbE ReturnsReducing defs env (valueIn ReturnsReducing defs tm))

||| A type quoted to be kept: as `quoteCleared`, but a `let` stays a `let`,
||| its value written once however often its variable is used.
export
quoteType : Quote tm => {0 vars : Scope} -> Defs -> Env Term vars -> tm vars -> Core (Term vars)
quoteType defs env tm = liftNbE (quoteAtNbE ReturnsReducing defs env (valueSharing ReturnsReducing defs tm))

||| A type read back with its head open, and the head of what each of its Pis
||| ends in. The value is walked, so each argument's type is read back once,
||| not once for every Pi before it.
export
quoteSpine : {0 vars : Scope} -> Defs -> Env Term vars -> NF vars -> Core (Term vars)
quoteSpine defs env v = liftNbE (walk {bound = []} 0 v)
  where
    base : Int
    base = lengthInt env

    walk : {0 bound : Scope} -> Int -> NF vars -> NbE (Term (bound ++ vars))
    walk bdepth ty = case !(forceWHNF defs ReturnsReducing ty) of
      NBind fc x b@(Pi {}) sc => do
        b' <- quoteBinder defs env base ReturnsReducing bdepth b
        scNF <- applyScopeGlued ReturnsReducing defs sc (crossed defs env base x fc bdepth)
        Bind fc x b' <$> walk {bound = x :: bound} (bdepth + 1) scNF
      w => quoteNF defs env base ReturnsReducing bdepth w

||| Only the binder prefix belongs to a synthesized solution. The types of the
||| metavariable's own arguments are left out: each use supplies those, so
||| their binders are in no term, and copying the ambient types here would make
||| them dependencies of the computation itself. A binder past them stays where
||| the solution is written, and nothing else there says its type.
public export
data Abstracted : Scoped where
  Unabstracted : Abstracted vars
  AbstractsPi  : (fc : FC) -> (x : Name) -> (pfc : FC) -> RigCount -> PiInfo (Term vars) ->
                 (dom : Term vars) -> Abstracted (x :: vars) -> Abstracted vars

-- The binders a value opens, read one Pi at a time: of each, only how it
-- is given is read back, and nothing past the `n`th, or past what is no Pi.
abstractedFrom : {0 bound, vars : Scope} ->
                 (own, n : Nat) -> Defs -> (base, bdepth : Int) -> Env Term vars -> NF vars ->
                 NbE (Abstracted (bound ++ vars))
abstractedFrom own (S n) defs base bdepth env ty = case !(forceWHNF defs ReturnsEvery ty) of
  NBind fc x (Pi pfc c p dom) sc => do
    scNF <- applyScopeGlued ReturnsEvery defs sc (crossed defs env base x fc bdepth)
    sc' <- abstractedFrom {bound = x :: bound} (pred own) n defs base (bdepth + 1) env scNF
    p' <- quotePi defs env base ReturnsReducing bdepth p
    dom' <- if own == 0 then quoteArg defs env base ReturnsReducing bdepth dom else pure (Erased pfc Placeholder)
    pure (AbstractsPi fc x pfc c p' dom' sc')
  _ => pure Unabstracted
abstractedFrom _ _ _ _ _ _ _ = pure Unabstracted

-- The binders a type opens: a Pi written there is one its value opens, so
-- only what stands past the written ones is evaluated.
abstractedIn : {0 vars : Scope} ->
               (own, n : Nat) -> Defs -> Env Term vars -> Term vars -> NbE (Abstracted vars)
abstractedIn _ Z _ _ _ = pure Unabstracted
abstractedIn own (S n) defs env (Bind fc x b@(Pi pfc c p dom) sc) = do
  sc' <- abstractedIn (pred own) n defs (b :: env) sc
  p' <- NbE.PiInfo.traverse (\t => quoteAtNbE ReturnsReducing defs env
                                     (nfGluedWith ReturnsReducing defs env t)) p
  pure (AbstractsPi fc x pfc c p' (if own == 0 then dom else Erased pfc Placeholder) sc')
abstractedIn own n defs env tm =
  abstractedFrom {bound = []} own n defs (lengthInt env) 0 env !(nfGlued defs env tm)

||| The binders a closed type opens for a solution that abstracts `n`
||| variables, where it is a Pi or computes one. The first `own` of them are
||| the metavariable's own arguments.
export
abstractedBy : Defs -> (own, n : Nat) -> ClosedTerm -> Core (Abstracted Scope.empty)
abstractedBy defs own n tm = liftNbE $ abstractedIn own n defs Env.empty tm
