-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.Normalise.Quote

import Core.Case.CaseTree
import Core.Context
import Core.Env
import Core.Normalise.Eval
import Core.Normalise.Run
import Core.Value

import Libraries.Data.List.SizeOf
import Libraries.Data.NatSet

%default covering

export
data QVar : Type where

||| A fresh machine name from a counter of its own, which the conversion
||| check numbers its binders by.
export
genName : {auto q : Ref QVar Int} -> Ident -> Core Name
genName n
    = do i <- get QVar
         put QVar (i + 1)
         pure (MN n i)

-- Read back under the binders crossed (`sz`), whose number is the next one's level.
parameters {auto c : Ref Ctxt Defs} {0 free : Scope} (defs : Defs) (env : Env Term free)
  mutual
    quoteArg : {0 bound : Scope} -> LookupScope ->
               SizeOf bound -> Closure free -> Core (Term (bound ++ free))
    quoteArg scope sz (MkSharedClosure var _) = quoteArg scope sz var
    -- No `let`'s variable, so itself: most of what an unknown is applied to.
    quoteArg _ sz (MkClosure o _ EmptyL _ (Local fc r@(Just False) _ p))
        = pure (headLocal sz fc r (outerVar o p))
    quoteArg scope sz a = quoteNF scope sz !(evalClosureWith scope defs a)

    quoteStack : {0 bound : Scope} -> LookupScope ->
                 SizeOf bound -> Stack free -> Core (List (FC, Term (bound ++ free)))
    quoteStack scope sz = traverse (\(fc, a) => (fc,) <$> quoteArg scope sz a)

    quoteHead : {0 bound : Scope} -> LookupScope ->
                SizeOf bound -> FC -> NHead free -> Core (Term (bound ++ free))
    quoteHead _ sz fc (NLocal mrig _ prf) = pure (headLocal sz fc mrig prf)
    quoteHead _ sz fc (NRef rk n) = pure (headRef sz fc (nameTypeOf rk) n)
    quoteHead scope sz fc (NMeta n i args) = Meta fc n i <$> traverse (quoteArg scope sz) args

    quotePi : {0 bound : Scope} -> LookupScope ->
              SizeOf bound -> PiInfo (Closure free) -> Core (PiInfo (Term (bound ++ free)))
    quotePi scope sz = traverse (quoteArg scope sz)

    quoteBinder : {0 bound : Scope} -> LookupScope ->
                  SizeOf bound -> Binder (Closure free) -> Core (Binder (Term (bound ++ free)))
    quoteBinder scope sz = traverse (quoteArg scope sz)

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
                 SizeOf bound -> ScopeClosure free -> Closure free -> Core (Term (bound ++ free))
    quoteScope scope sz (Sharing val sc) var = quoteScope scope sz sc (MkSharedClosure var val)
    quoteScope scope sz (Evaluating o ev env' locs sc []) var
        = quoteArg scope sz (mkClosure o ev (ConsL var locs) env' sc)
    quoteScope scope sz sc var = case sharedResult sc var of
      Just v => quoteArg scope sz v
      Nothing => quoteNF scope sz !(applyScopeWith scope defs sc var)

    quoteNF : {0 bound : Scope} -> LookupScope ->
              SizeOf bound -> NF free -> Core (Term (bound ++ free))
    quoteNF scope sz (NBind fc n b sc)
        = do sc' <- quoteScope scope (suc sz) sc (toClosure defaultOpts env (Ref fc Bound (levelName (cast (size sz)))))
             (\b' => Bind fc n b' sc') <$> quoteBinder scope sz b
    quoteNF scope sz (NApp fc f args)
        = do f' <- quoteHead scope sz fc f
             applyStackWithFC f' <$> quoteStack scope sz args
    -- Closed naturals held as counts read back as `natTerm` (`literalIn`).
    quoteNF scope sz (NDCon fc n t ar args) = case literalIn args of
      Just (m, i) => pure (natTerm fc m i)
      Nothing => applyStackWithFC (Ref fc (DataCon t ar) n) <$> quoteStack scope sz args
    quoteNF scope sz (NTCon fc n ar args)
        = applyStackWithFC (Ref fc (TyCon ar) n) <$> quoteStack scope sz args
    quoteNF scope sz (NAs fc side n pat) = As fc side <$> quoteNF scope sz n <*> quoteNF scope sz pat
    quoteNF scope sz (NDelayed fc r arg) = TDelayed fc r <$> quoteNF scope sz arg
    quoteNF scope sz (NDelay fc r ty tm)
        = do tm' <- quoteArg scope sz (toHolesOnly tm)
             (\ty' => TDelay fc r ty' tm') <$> quoteArg scope sz (toHolesOnly ty)
    quoteNF scope sz (NForce fc r tm args)
        = do args' <- quoteStack scope sz args
             (`applyStackWithFC` args') <$> case tm of
               NDelay _ _ _ a => quoteArg scope sz a
               _ => TForce fc r <$> quoteNF scope sz tm
    quoteNF _ _ (NPrimVal fc c) = pure (PrimVal fc c)
    quoteNF _ _ (NErased fc Placeholder) = pure (Erased fc Placeholder)
    quoteNF _ _ (NErased fc Impossible) = pure (Erased fc Impossible)
    quoteNF scope sz (NErased fc (Dotted t)) = Erased fc . Dotted <$> quoteNF scope sz t
    quoteNF _ _ (NType fc u) = pure (TType fc u)

||| What reads back to a term: a value, or a closure, evaluated first.
public export
interface Quote tm where
    valueIn : {auto c : Ref Ctxt Defs} -> {0 vars : Scope} -> LookupScope -> Defs -> tm vars -> Core (NF vars)
    ||| As it is, but each `let` it would put in stays a `let`.
    sharingItsLets : tm vars -> tm vars

export
Quote NF where
  valueIn _ _ v = pure v
  sharingItsLets = partsShareLets

export
Quote Closure where
  valueIn = evalClosureWith
  sharingItsLets = toSharedLets

quoteAt : Quote tm => {auto c : Ref Ctxt Defs} -> {0 vars : Scope} ->
          LookupScope -> Defs -> Env Term vars -> tm vars -> Core (Term vars)
quoteAt scope defs env tm
    = do chargeWork defs.gamma.sessionTrace { allocations $= S }
         quoteNF defs env scope zero !(valueIn scope defs tm)

export
quote : Quote tm => {auto c : Ref Ctxt Defs} -> {0 vars : Scope} ->
        Defs -> Env Term vars -> tm vars -> Core (Term vars)
quote = quoteAt ReturnsEvery

||| Quote seeing only `alwaysReduce` definitions, without copying `Defs`/`Context`.
export
quoteCleared : Quote tm => {auto c : Ref Ctxt Defs} -> {0 vars : Scope} ->
               Defs -> Env Term vars -> tm vars -> Core (Term vars)
quoteCleared = quoteAt ReturnsReducing

||| A type quoted to be kept: as `quoteCleared`, but a `let` stays a `let`,
||| its value written once however often its variable is used.
export
quoteType : Quote tm => {auto c : Ref Ctxt Defs} -> {0 vars : Scope} ->
            Defs -> Env Term vars -> tm vars -> Core (Term vars)
quoteType defs env tm = quoteCleared defs env (sharingItsLets tm)

||| A type read back with its head open, and the head of what each of its Pis
||| ends in. The value is walked, so each argument's type is read back once,
||| not once for every Pi before it.
export
quoteSpine : {auto c : Ref Ctxt Defs} -> {0 vars : Scope} -> Defs -> Env Term vars -> NF vars -> Core (Term vars)
quoteSpine defs env = walk zero
  where
    walk : {0 bound : Scope} -> SizeOf bound -> NF vars -> Core (Term (bound ++ vars))
    walk sz (NBind fc x b@(Pi {}) sc)
        = do b' <- quoteBinder defs env ReturnsReducing sz b
             scNF <- applyScopeWith ReturnsReducing defs sc (toClosure defaultOpts env (Ref fc Bound (levelName (cast (size sz)))))
             Bind fc x b' <$> walk (suc sz) scNF
    walk sz v = quoteNF defs env ReturnsReducing sz v

||| Only the binder prefix belongs to a synthesized solution. Its domains
||| are supplied by the checked telescope, so copying the ambient types here
||| would make them dependencies of the computation itself.
public export
data Abstracted : Scoped where
  Unabstracted : Abstracted vars
  AbstractsPi : (fc : FC) -> (x : Name) -> (pfc : FC) -> RigCount -> PiInfo (Term vars) ->
            Abstracted (x :: vars) -> Abstracted vars

-- The binders a value opens, read one Pi at a time: of each, only how it
-- is given is read back, and nothing past the `n`th, or past what is no Pi.
abstractedFrom : {auto _ : Ref Ctxt Defs} ->
                 {0 bound, vars : Scope} ->
                 Nat -> Defs -> SizeOf bound -> Env Term vars -> NF vars ->
                 Core (Abstracted (bound ++ vars))
abstractedFrom (S n) defs sz env (NBind fc x (Pi pfc c p _) sc)
    = do scNF <- applyScope defs sc (toClosure defaultOpts env (Ref fc Bound (levelName (cast (size sz)))))
         sc' <- abstractedFrom n defs (suc sz) env scNF
         p' <- quotePi defs env ReturnsReducing sz p
         pure (AbstractsPi fc x pfc c p' sc')
abstractedFrom _ _ _ _ _ = pure Unabstracted

-- The binders a type opens: a Pi written there is one its value opens, so
-- only what stands past the written ones is evaluated.
abstractedIn : {auto _ : Ref Ctxt Defs} -> {0 vars : Scope} ->
               Nat -> Defs -> Env Term vars -> Term vars -> Core (Abstracted vars)
abstractedIn Z _ _ _ = pure Unabstracted
abstractedIn (S n) defs env (Bind fc x b@(Pi pfc c p _) sc)
    = do sc' <- abstractedIn n defs (b :: env) sc
         p' <- traverse (\t => quoteCleared defs env (toClosure defaultOpts env t)) p
         pure (AbstractsPi fc x pfc c p' sc')
abstractedIn n defs env tm = abstractedFrom n defs zero env !(nf defs env tm)

||| The binders a closed type opens for a solution that abstracts `n`
||| variables, where it is a Pi or computes one.
export
abstractedBy : {auto c : Ref Ctxt Defs} ->
           Defs -> Nat -> ClosedTerm -> Core (Abstracted Scope.empty)
abstractedBy defs n tm
    = do chargeWork defs.gamma.sessionTrace { allocations $= S }
         abstractedIn n defs Env.empty tm

||| Why a binder in a frozen checked telescope is absent at runtime.
public export
data EraseReason
  = KeptRuntime
  | DeclaredZero
  | UnusedLinear
  | ErasedByType

public export
Eq EraseReason where
  KeptRuntime == KeptRuntime = True
  DeclaredZero == DeclaredZero = True
  UnusedLinear == UnusedLinear = True
  ErasedByType == ErasedByType = True
  _ == _ = False

||| One frozen checked Pi telescope carrying declared domains, quantities,
||| erased reasons, and final codomain for downstream lowering.
public export
data CheckedTelescope : Scoped where
  CheckedReturn : (cod : Term vars) -> CheckedTelescope vars
  CheckedBind   : (fc : FC) -> (x : Name) -> (pfc : FC) ->
                  (rig : RigCount) -> (info : PiInfo (Term vars)) ->
                  (dom : Term vars) -> (reason : EraseReason) ->
                  CheckedTelescope (x :: vars) -> CheckedTelescope vars

reasonOf : RigCount -> Nat -> NatSet -> Term vars -> EraseReason
reasonOf q idx erased dom
    = if isErased q then DeclaredZero
      else if NatSet.elem idx erased then UnusedLinear
      else case dom of
                TType {} => ErasedByType
                _ => KeptRuntime

checkedFromNF : {auto c : Ref Ctxt Defs} ->
                {0 bound, vars : Scope} ->
                Nat -> NatSet -> Defs -> SizeOf bound -> Env Term vars -> NF vars ->
                Core (CheckedTelescope (bound ++ vars))
checkedFromNF idx erased defs sz env (NBind fc x (Pi pfc c p dom) sc)
    = do scNF <- applyScope defs sc (toClosure defaultOpts env (Ref fc Bound (levelName (cast (size sz)))))
         sc' <- checkedFromNF (S idx) erased defs (suc sz) env scNF
         p' <- quotePi defs env ReturnsReducing sz p
         dom' <- quoteArg defs env ReturnsReducing sz (toSharedLets dom)
         pure (CheckedBind fc x pfc c p' dom' (reasonOf c idx erased dom') sc')
checkedFromNF _ _ defs sz env ty
    = CheckedReturn <$> quoteNF defs env ReturnsReducing sz (partsShareLets ty)

checkedIn : {auto c : Ref Ctxt Defs} -> {0 vars : Scope} ->
            Nat -> NatSet -> Defs -> Env Term vars -> Term vars ->
            Core (CheckedTelescope vars)
checkedIn idx erased defs env (Bind fc x b@(Pi pfc c p dom) sc)
    = do sc' <- checkedIn (S idx) erased defs (b :: env) sc
         p' <- traverse (\t => quoteCleared defs env (toClosure defaultOpts env t)) p
         pure (CheckedBind fc x pfc c p' dom (reasonOf c idx erased dom) sc')
checkedIn idx erased defs env tm
    = checkedFromNF idx erased defs zero env !(nf defs env tm)

||| Freeze a checked definition's Pi telescope with declared domains,
||| quantities, and erased reasons derived from `def.type` and `def.eraseArgs`.
export
checkedTelescope : {auto c : Ref Ctxt Defs} ->
                   Defs -> GlobalDef -> Core (CheckedTelescope Scope.empty)
checkedTelescope defs def
    = do chargeWork defs.gamma.sessionTrace { allocations $= S }
         checkedIn Z def.eraseArgs defs Env.empty def.type
