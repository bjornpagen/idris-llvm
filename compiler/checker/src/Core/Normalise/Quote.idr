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

||| A quote that follows stuck applications only so deep: the term, or the
||| news that it is deeper, where the caller then quotes another way. The
||| depth decides only how much work a stored term's form costs, never
||| whether a program is accepted.
public export
data Quoted : Scoped where
  WithinDepth : Term vars -> Quoted vars
  TooDeep : Quoted vars

public export
interface Quote tm where
    quote : {auto c : Ref Ctxt Defs} ->
            {0 vars : Scope} ->
            Defs -> Env Term vars -> tm vars -> Core (Term vars)
    ||| Quote seeing only `alwaysReduce` definitions, without copying `Defs`/`Context`.
    quoteCleared : {auto c : Ref Ctxt Defs} ->
                   {0 vars : Scope} ->
                   Defs -> Env Term vars -> tm vars -> Core (Term vars)
    ||| A type quoted to be kept: as `quoteCleared`, but a `let` stays a `let`,
    ||| its value written once however often its variable is used.
    quoteType : {auto c : Ref Ctxt Defs} ->
                {0 vars : Scope} ->
                Defs -> Env Term vars -> tm vars -> Core (Term vars)
    ||| Quoting with stuck applications followed at most `limit` deep.
    quoteWithin : {auto c : Ref Ctxt Defs} ->
                  {0 vars : Scope} ->
                  (limit : Nat) -> Defs -> Env Term vars -> tm vars -> Core (Quoted vars)
    ||| Like `quoteWithin`, seeing only `alwaysReduce` definitions without copying `Defs`/`Context`.
    quoteWithinCleared : {auto c : Ref Ctxt Defs} ->
                         {0 vars : Scope} ->
                         (limit : Nat) -> Defs -> Env Term vars -> tm vars -> Core (Quoted vars)

||| A fresh machine name from a counter of its own, which the conversion
||| check numbers its binders by.
export
genName : {auto q : Ref QVar Int} -> Ident -> Core Name
genName n
    = do i <- get QVar
         put QVar (i + 1)
         pure (MN n i)

||| Indexed read-back mode: complete terms (`RTerms`, unit budget), or
||| depth-bounded terms (`RWithin`, carrying an unboxed `Int` limit and
||| returning `Maybe a`). Coercing a bounded failure into a whole quotation is
||| unrepresentable.
public export
data ReadSpec = RTerms | RWithin

public export
0 SpecBudget : ReadSpec -> Type
SpecBudget RTerms = ()
SpecBudget RWithin = Int
public export
0 SpecOut : ReadSpec -> Type -> Type
SpecOut RTerms a = a
SpecOut RWithin a = Maybe a

pureOut : (s : ReadSpec) -> a -> SpecOut s a
pureOut RTerms x = x
pureOut RWithin x = Just x
mapOut : (s : ReadSpec) -> (a -> b) -> SpecOut s a -> SpecOut s b
mapOut RTerms f x = f x
mapOut RWithin f x = f <$> x

-- Dependent continuation `(s' : ReadSpec) -> SpecBudget s' -> ...` classifies
-- `k` as a static template so native specialization eliminates closures on
-- `RTerms`.
bindOut : (s : ReadSpec) -> SpecOut s a ->
          ((s' : ReadSpec) -> SpecBudget s' -> a -> Core (SpecOut s b)) ->
          Core (SpecOut s b)
bindOut RTerms x k = k RTerms () x
bindOut RWithin Nothing _ = pure Nothing
bindOut RWithin (Just x) k = k RWithin 0 x

-- Single indexed read-back for unbounded and depth-bounded quotation, under
-- the binders it has crossed (`sz`), whose number is the next one's level.
parameters {auto c : Ref Ctxt Defs} {0 free : Scope} (defs : Defs) (env : Env Term free)
  mutual
    quoteArg : {0 bound : Scope} -> (s : ReadSpec) -> SpecBudget s -> LookupScope ->
               SizeOf bound -> Closure free -> Core (SpecOut s (Term (bound ++ free)))
    quoteArg s bud scope sz (MkSharedClosure var _) = quoteArg s bud scope sz var
    quoteArg s bud scope sz a = quoteNF s bud scope sz !(evalClosureWith scope defs a)

    quoteArgs : {0 bound : Scope} -> (s : ReadSpec) -> SpecBudget s -> LookupScope ->
                SizeOf bound -> List (Closure free) -> Core (SpecOut s (List (Term (bound ++ free))))
    quoteArgs s _ _ _ [] = pure (pureOut s Prelude.Nil)
    quoteArgs s bud scope sz (a :: as)
        = do r1 <- quoteArg s bud scope sz a
             bindOut s r1 $ \_, _, t => mapOut s (Prelude.(::) t) <$> quoteArgs s bud scope sz as

    quoteStack : {0 bound : Scope} -> (s : ReadSpec) -> SpecBudget s -> LookupScope ->
                 SizeOf bound -> Stack free -> Core (SpecOut s (List (FC, Term (bound ++ free))))
    quoteStack s _ _ _ [] = pure (pureOut s Prelude.Nil)
    quoteStack s bud scope sz ((fc, a) :: as)
        = do r1 <- quoteArg s bud scope sz a
             bindOut s r1 $ \_, _, t => mapOut s (Prelude.(::) (fc, t)) <$> quoteStack s bud scope sz as

    quoteHead : {0 bound : Scope} -> (s : ReadSpec) -> SpecBudget s -> LookupScope ->
                SizeOf bound -> FC -> NHead free -> Core (SpecOut s (Term (bound ++ free)))
    quoteHead s _ _ sz fc (NLocal mrig _ prf) = pure (pureOut s (headLocal sz fc mrig prf))
    quoteHead s _ _ sz fc (NRef rk n) = pure (pureOut s (headRef sz fc (nameTypeOf rk) n))
    quoteHead s bud scope sz fc (NMeta n i args) = mapOut s (Meta fc n i) <$> quoteArgs s bud scope sz args

    quotePi : {0 bound : Scope} -> (s : ReadSpec) -> SpecBudget s -> LookupScope ->
              SizeOf bound -> PiInfo (Closure free) -> Core (SpecOut s (PiInfo (Term (bound ++ free))))
    quotePi s _ _ _ Explicit = pure (pureOut s Explicit)
    quotePi s _ _ _ Implicit = pure (pureOut s Implicit)
    quotePi s _ _ _ AutoImplicit = pure (pureOut s AutoImplicit)
    quotePi s bud scope sz (DefImplicit t) = mapOut s DefImplicit <$> quoteArg s bud scope sz t

    quoteBinder : {0 bound : Scope} -> (s : ReadSpec) -> SpecBudget s -> LookupScope ->
                  SizeOf bound -> Binder (Closure free) -> Core (SpecOut s (Binder (Term (bound ++ free))))
    quoteBinder s bud scope sz b = case b of
      Lam fc r p ty => typed (\ty', p' => Lam fc r p' ty') p ty
      Pi fc r p ty => typed (\ty', p' => Pi fc r p' ty') p ty
      PVar fc r p ty => typed (\ty', p' => PVar fc r p' ty') p ty
      Let fc r val ty => valued (Let fc r) val ty
      PLet fc r val ty => valued (PLet fc r) val ty
      PVTy fc r ty => mapOut s (PVTy fc r) <$> quoteArg s bud scope sz ty
      where
        typed : (Term (bound ++ free) -> PiInfo (Term (bound ++ free)) -> Binder (Term (bound ++ free))) ->
                PiInfo (Closure free) -> Closure free -> Core (SpecOut s (Binder (Term (bound ++ free))))
        typed f p ty = do rty <- quoteArg s bud scope sz ty
                          bindOut s rty $ \_, _, ty' => mapOut s (f ty') <$> quotePi s bud scope sz p

        valued : (Term (bound ++ free) -> Term (bound ++ free) -> Binder (Term (bound ++ free))) ->
                 Closure free -> Closure free -> Core (SpecOut s (Binder (Term (bound ++ free))))
        valued f val ty = do rval <- quoteArg s bud scope sz val
                             bindOut s rval $ \_, _, val' => mapOut s (f val') <$> quoteArg s bud scope sz ty

    -- Mode-specific application dispatch kept out of `quoteNF`'s pattern match
    -- so Idris's case-tree compiler splits `quoteNF` only on `NF`.
    quoteApp : {0 bound : Scope} -> (s : ReadSpec) -> SpecBudget s -> LookupScope ->
               SizeOf bound -> FC -> NHead free -> Stack free -> Core (SpecOut s (Term (bound ++ free)))
    quoteApp RTerms () scope sz fc f args
        = do f' <- quoteHead RTerms () scope sz fc f
             applyStackWithFC f' <$> quoteStack RTerms () scope sz args
    quoteApp RWithin lim scope sz fc f args
        = do Just f' <- quoteHead RWithin lim scope sz fc f
               | Nothing => pure Nothing
             if lim <= 0 then pure Nothing
                else mapOut RWithin (applyStackWithFC f') <$> quoteStack RWithin (lim - 1) scope sz args

    quoteNF : {0 bound : Scope} -> (s : ReadSpec) -> SpecBudget s -> LookupScope ->
              SizeOf bound -> NF free -> Core (SpecOut s (Term (bound ++ free)))
    quoteNF s bud scope sz (NBind fc n b sc)
        = do scNF <- applyScopeWith scope defs sc (toClosure defaultOpts env (Ref fc Bound (levelName (cast (size sz)))))
             rsc <- quoteNF s bud scope (suc sz) scNF
             bindOut s rsc $ \_, _, sc' => mapOut s (\b' => Bind fc n b' sc') <$> quoteBinder s bud scope sz b
    quoteNF s bud scope sz (NApp fc f args) = quoteApp s bud scope sz fc f args
    -- Closed naturals held as counts read back as `natTerm` (`literalIn`).
    quoteNF s bud scope sz (NDCon fc n t ar args) = case literalIn args of
      Just (m, i) => pure (pureOut s (natTerm fc m i))
      Nothing => mapOut s (applyStackWithFC (Ref fc (DataCon t ar) n)) <$> quoteStack s bud scope sz args
    quoteNF s bud scope sz (NTCon fc n ar args)
        = mapOut s (applyStackWithFC (Ref fc (TyCon ar) n)) <$> quoteStack s bud scope sz args
    quoteNF s bud scope sz (NAs fc side n pat)
        = do rn <- quoteNF s bud scope sz n
             bindOut s rn $ \_, _, n' => mapOut s (As fc side n') <$> quoteNF s bud scope sz pat
    quoteNF s bud scope sz (NDelayed fc r arg) = mapOut s (TDelayed fc r) <$> quoteNF s bud scope sz arg
    quoteNF s bud scope sz (NDelay fc r ty tm)
        = do rtm <- quoteArg s bud scope sz (toHolesOnly tm)
             bindOut s rtm $ \_, _, tm' => mapOut s (\ty' => TDelay fc r ty' tm') <$> quoteArg s bud scope sz (toHolesOnly ty)
    quoteNF s bud scope sz (NForce fc r tm args)
        = do rargs <- quoteStack s bud scope sz args
             bindOut s rargs $ \_, _, args' => case tm of
               NDelay _ _ _ a => mapOut s (\a' => applyStackWithFC a' args') <$> quoteArg s bud scope sz a
               _ => mapOut s (\tm' => applyStackWithFC (TForce fc r tm') args') <$> quoteNF s bud scope sz tm
    quoteNF s _ _ _ (NPrimVal fc c) = pure (pureOut s (PrimVal fc c))
    quoteNF s _ _ _ (NErased fc Placeholder) = pure (pureOut s (Erased fc Placeholder))
    quoteNF s _ _ _ (NErased fc Impossible) = pure (pureOut s (Erased fc Impossible))
    quoteNF s bud scope sz (NErased fc (Dotted t)) = mapOut s (Erased fc . Dotted) <$> quoteNF s bud scope sz t
    quoteNF s _ _ _ (NType fc u) = pure (pureOut s (TType fc u))

-- A value read back only so deep (`Quoted`).
quoteShallow : {auto c : Ref Ctxt Defs} -> {0 vars : Scope} ->
               LookupScope -> Nat -> Defs -> Env Term vars -> NF vars -> Core (Quoted vars)
quoteShallow scope limit defs env tm = maybe TooDeep WithinDepth <$> quoteNF defs env RWithin (cast limit) scope zero tm

export
Quote NF where
  quote defs env tm = quoteNF defs env RTerms () ReturnsEvery zero tm
  quoteCleared defs env tm = quoteNF defs env RTerms () ReturnsReducing zero tm
  quoteType defs env tm = quoteCleared defs env (partsShareLets tm)
  quoteWithin = quoteShallow ReturnsEvery
  quoteWithinCleared = quoteShallow ReturnsReducing

export
Quote Term where
  quote _ _ tm = pure tm
  quoteCleared _ _ tm = pure tm
  quoteType _ _ tm = pure tm
  quoteWithin _ _ _ tm = pure (WithinDepth tm)
  quoteWithinCleared _ _ _ tm = pure (WithinDepth tm)

export
Quote Closure where
  quote defs env c = quote defs env !(evalClosure defs c)
  quoteCleared defs env c = quoteCleared defs env !(evalClosureCleared defs c)
  quoteType defs env c = quoteCleared defs env (toSharedLets c)
  quoteWithin limit defs env c = quoteWithin limit defs env !(evalClosure defs c)
  quoteWithinCleared limit defs env c = quoteWithinCleared limit defs env !(evalClosureCleared defs c)

||| A type read back with its head open, and the head of what each of its Pis
||| ends in. The value is walked, so each argument's type is read back once,
||| not once for every Pi before it.
export
quoteSpine : {auto c : Ref Ctxt Defs} -> {0 vars : Scope} -> Defs -> Env Term vars -> NF vars -> Core (Term vars)
quoteSpine defs env = walk zero
  where
    walk : {0 bound : Scope} -> SizeOf bound -> NF vars -> Core (Term (bound ++ vars))
    walk sz (NBind fc x b@(Pi {}) sc)
        = do b' <- quoteBinder (clearDefs defs) env RTerms () ReturnsEvery sz b
             scNF <- applyScope defs sc (toClosure defaultOpts env (Ref fc Bound (levelName (cast (size sz)))))
             Bind fc x b' <$> walk (suc sz) scNF
    walk sz v = quoteNF (clearDefs defs) env RTerms () ReturnsEvery sz v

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
         p' <- quotePi defs env RTerms () ReturnsReducing sz p
         pure (AbstractsPi fc x pfc c p' sc')
abstractedFrom _ _ _ _ (NErased {}) = pure Unabstracted
abstractedFrom Z _ _ _ _ = pure Unabstracted
abstractedFrom _ defs sz env v = const Unabstracted <$> quoteNF defs env RTerms () ReturnsReducing sz v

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
