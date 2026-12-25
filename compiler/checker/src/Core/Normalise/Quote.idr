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

%default covering

export
data QVar : Type where

||| How deep a read back follows stuck applications: everywhere, or at most
||| so many nested. One that would go deeper ends with `TooDeep`, which only
||| the entry that set a depth (`quoteWithin`) meets.
public export
data Depth = AnyDepth | AtMost Nat

-- The depth left under a stuck application.
below : Depth -> Core Depth
below AnyDepth = pure AnyDepth
below (AtMost Z) = throw TooDeep
below (AtMost (S k)) = pure (AtMost k)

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
    quoteArg : {0 bound : Scope} -> Depth -> LookupScope ->
               SizeOf bound -> Closure free -> Core (Term (bound ++ free))
    quoteArg depth scope sz (MkSharedClosure var _) = quoteArg depth scope sz var
    quoteArg depth scope sz a = quoteNF depth scope sz !(evalClosureWith scope defs a)

    quoteStack : {0 bound : Scope} -> Depth -> LookupScope ->
                 SizeOf bound -> Stack free -> Core (List (FC, Term (bound ++ free)))
    quoteStack depth scope sz = traverse (\(fc, a) => (fc,) <$> quoteArg depth scope sz a)

    quoteHead : {0 bound : Scope} -> Depth -> LookupScope ->
                SizeOf bound -> FC -> NHead free -> Core (Term (bound ++ free))
    quoteHead _ _ sz fc (NLocal mrig _ prf) = pure (headLocal sz fc mrig prf)
    quoteHead _ _ sz fc (NRef rk n) = pure (headRef sz fc (nameTypeOf rk) n)
    quoteHead depth scope sz fc (NMeta n i args) = Meta fc n i <$> traverse (quoteArg depth scope sz) args

    quotePi : {0 bound : Scope} -> Depth -> LookupScope ->
              SizeOf bound -> PiInfo (Closure free) -> Core (PiInfo (Term (bound ++ free)))
    quotePi depth scope sz = traverse (quoteArg depth scope sz)

    quoteBinder : {0 bound : Scope} -> Depth -> LookupScope ->
                  SizeOf bound -> Binder (Closure free) -> Core (Binder (Term (bound ++ free)))
    quoteBinder depth scope sz = traverse (quoteArg depth scope sz)

    -- A binder's scope at the variable it binds. One that is only a shared
    -- `let`'s variable is that variable, as an argument is (`quoteArg`): its
    -- value is written at the `let`, and written here too, a nest of such
    -- `let`s would double at each. One applied is its value applied: the
    -- totality check follows a `let`'s variable only where it stands alone
    -- (`CallGraph.findSC`), and would lose the calls its value makes.
    quoteScope : {0 bound : Scope} -> Depth -> LookupScope ->
                 SizeOf bound -> ScopeClosure free -> Closure free -> Core (Term (bound ++ free))
    quoteScope depth scope sz (Sharing val sc) var = quoteScope depth scope sz sc (MkSharedClosure var val)
    quoteScope depth scope sz (Evaluating o ev env' locs sc []) var
        = quoteArg depth scope sz (mkClosure o ev (ConsL var locs) env' sc)
    quoteScope depth scope sz sc var = quoteNF depth scope sz !(applyScopeWith scope defs sc var)

    quoteNF : {0 bound : Scope} -> Depth -> LookupScope ->
              SizeOf bound -> NF free -> Core (Term (bound ++ free))
    quoteNF depth scope sz (NBind fc n b sc)
        = do sc' <- quoteScope depth scope (suc sz) sc (toClosure defaultOpts env (Ref fc Bound (levelName (cast (size sz)))))
             (\b' => Bind fc n b' sc') <$> quoteBinder depth scope sz b
    quoteNF depth scope sz (NApp fc f args)
        = do f' <- quoteHead depth scope sz fc f
             applyStackWithFC f' <$> quoteStack !(below depth) scope sz args
    -- Closed naturals held as counts read back as `natTerm` (`literalIn`).
    quoteNF depth scope sz (NDCon fc n t ar args) = case literalIn args of
      Just (m, i) => pure (natTerm fc m i)
      Nothing => applyStackWithFC (Ref fc (DataCon t ar) n) <$> quoteStack depth scope sz args
    quoteNF depth scope sz (NTCon fc n ar args)
        = applyStackWithFC (Ref fc (TyCon ar) n) <$> quoteStack depth scope sz args
    quoteNF depth scope sz (NAs fc side n pat) = As fc side <$> quoteNF depth scope sz n <*> quoteNF depth scope sz pat
    quoteNF depth scope sz (NDelayed fc r arg) = TDelayed fc r <$> quoteNF depth scope sz arg
    quoteNF depth scope sz (NDelay fc r ty tm)
        = do tm' <- quoteArg depth scope sz (toHolesOnly tm)
             (\ty' => TDelay fc r ty' tm') <$> quoteArg depth scope sz (toHolesOnly ty)
    quoteNF depth scope sz (NForce fc r tm args)
        = do args' <- quoteStack depth scope sz args
             (`applyStackWithFC` args') <$> case tm of
               NDelay _ _ _ a => quoteArg depth scope sz a
               _ => TForce fc r <$> quoteNF depth scope sz tm
    quoteNF _ _ _ (NPrimVal fc c) = pure (PrimVal fc c)
    quoteNF _ _ _ (NErased fc Placeholder) = pure (Erased fc Placeholder)
    quoteNF _ _ _ (NErased fc Impossible) = pure (Erased fc Impossible)
    quoteNF depth scope sz (NErased fc (Dotted t)) = Erased fc . Dotted <$> quoteNF depth scope sz t
    quoteNF _ _ _ (NType fc u) = pure (TType fc u)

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
          LookupScope -> Depth -> Defs -> Env Term vars -> tm vars -> Core (Term vars)
quoteAt scope depth defs env tm = quoteNF defs env depth scope zero !(valueIn scope defs tm)

export
quote : Quote tm => {auto c : Ref Ctxt Defs} -> {0 vars : Scope} ->
        Defs -> Env Term vars -> tm vars -> Core (Term vars)
quote = quoteAt ReturnsEvery AnyDepth

||| Quote seeing only `alwaysReduce` definitions, without copying `Defs`/`Context`.
export
quoteCleared : Quote tm => {auto c : Ref Ctxt Defs} -> {0 vars : Scope} ->
               Defs -> Env Term vars -> tm vars -> Core (Term vars)
quoteCleared = quoteAt ReturnsReducing AnyDepth

||| A type quoted to be kept: as `quoteCleared`, but a `let` stays a `let`,
||| its value written once however often its variable is used.
export
quoteType : Quote tm => {auto c : Ref Ctxt Defs} -> {0 vars : Scope} ->
            Defs -> Env Term vars -> tm vars -> Core (Term vars)
quoteType defs env tm = quoteCleared defs env (sharingItsLets tm)

||| Quoting, seeing what `scope` shows, with stuck applications followed at
||| most `limit` deep, or, where they go deeper, the term `otherwise` makes.
||| The depth decides only how much work a stored term's form costs, never
||| whether a program is accepted.
export
quoteWithin : Quote tm => {auto c : Ref Ctxt Defs} -> {0 vars : Scope} ->
              LookupScope -> (limit : Nat) -> Defs -> Env Term vars -> tm vars ->
              (otherwise : Lazy (Core (Term vars))) -> Core (Term vars)
quoteWithin scope limit defs env tm otherwise
    = catch (quoteAt scope (AtMost limit) defs env tm) $ \case
        TooDeep => otherwise
        err => throw err

||| A type read back with its head open, and the head of what each of its Pis
||| ends in. The value is walked, so each argument's type is read back once,
||| not once for every Pi before it.
export
quoteSpine : {auto c : Ref Ctxt Defs} -> {0 vars : Scope} -> Defs -> Env Term vars -> NF vars -> Core (Term vars)
quoteSpine defs env = walk zero
  where
    walk : {0 bound : Scope} -> SizeOf bound -> NF vars -> Core (Term (bound ++ vars))
    walk sz (NBind fc x b@(Pi {}) sc)
        = do b' <- quoteBinder (clearDefs defs) env AnyDepth ReturnsEvery sz b
             scNF <- applyScope defs sc (toClosure defaultOpts env (Ref fc Bound (levelName (cast (size sz)))))
             Bind fc x b' <$> walk (suc sz) scNF
    walk sz v = quoteNF (clearDefs defs) env AnyDepth ReturnsEvery sz v

||| The binders a metavariable's type opens for a solution that abstracts
||| `n` variables: `n` Pis, each with its places, name, quantity and how it
||| is given. A Pi's type is not here, since a solution binds each variable
||| it abstracts at a placeholder type, and neither is a let, whose variable
||| no solution uses, nor the type past them (`Unabstracted`). A type that
||| opens fewer Pis than that ends `Unabstracted` early, and the solution's
||| maker answers that it is too short.
public export
data Abstracted : Scoped where
  Unabstracted : Abstracted vars
  AbstractsPi : (fc : FC) -> (x : Name) -> (pfc : FC) -> RigCount -> PiInfo (Term vars) ->
            Abstracted (x :: vars) -> Abstracted vars

-- The binders a value opens, read one Pi at a time: of each, only how it
-- is given is read back, and nothing past the `n`th. What stands where a
-- Pi was wanted opens none, and is read back whole, which need not end.
abstractedFrom : {auto _ : Ref Ctxt Defs} ->
                 {0 bound, vars : Scope} ->
                 Nat -> Defs -> SizeOf bound -> Env Term vars -> NF vars ->
                 Core (Abstracted (bound ++ vars))
abstractedFrom (S n) defs sz env (NBind fc x (Pi pfc c p _) sc)
    = do scNF <- applyScope defs sc (toClosure defaultOpts env (Ref fc Bound (levelName (cast (size sz)))))
         sc' <- abstractedFrom n defs (suc sz) env scNF
         p' <- quotePi defs env AnyDepth ReturnsReducing sz p
         pure (AbstractsPi fc x pfc c p' sc')
abstractedFrom _ _ _ _ (NErased {}) = pure Unabstracted
abstractedFrom Z _ _ _ _ = pure Unabstracted
abstractedFrom _ defs sz env v = const Unabstracted <$> quoteNF defs env AnyDepth ReturnsReducing sz v

-- The binders a type opens: a Pi written there is one its value opens, so
-- only what stands past the written ones is evaluated.
abstractedIn : {auto _ : Ref Ctxt Defs} -> {0 vars : Scope} ->
               Nat -> Defs -> Env Term vars -> Term vars -> Core (Abstracted vars)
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
abstractedBy defs n tm@(Bind _ _ (Pi {}) _) = abstractedIn n defs Env.empty tm
abstractedBy defs n tm
    = case !(nf defs Env.empty tm) of
           v@(NBind _ _ (Pi {}) _) => abstractedFrom n defs zero Env.empty v
           _ => pure Unabstracted
