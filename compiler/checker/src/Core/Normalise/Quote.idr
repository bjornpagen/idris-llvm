-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.Normalise.Quote

import Core.Case.CaseTree
import Core.Context
import Core.Env
import Core.Normalise.Eval
import Core.Normalise.Run
import Core.Value

import Data.DPair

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
    quoteLHS : {auto c : Ref Ctxt Defs} ->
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

||| Whether pattern read-back is still at the top LHS application or inside
||| one of its arguments, where `NRef` applications read back unreduced.
public export
data PatDepth = TopPattern | SubPattern

||| Complete read-back mode: terms or LHS patterns at a statically tracked
||| pattern depth.
public export
data WholeMode = WTerms | WPat PatDepth

||| Indexed read-back mode: complete read-back (`RWhole`) returns direct
||| `Subset a p` (erased to bare `a`, making `TooDeep` unrepresentable) with
||| unit budget; bounded read-back (`RWithin`) carries an unboxed `Int` depth
||| limit and returns `Maybe (Subset a p)`, making bounded patterns and
||| coercion of a bounded failure into a whole quotation unrepresentable.
public export
data ReadSpec = RWhole WholeMode | RWithin

public export
0 patTop : PatDepth -> Bool
patTop TopPattern = True
patTop SubPattern = False

public export
0 specMode : ReadSpec -> ReadMode
specMode (RWhole WTerms) = ReadsTerms
specMode (RWhole (WPat d)) = ReadsPatterns (patTop d)
specMode RWithin = ReadsTerms

public export
0 SpecBudget : ReadSpec -> Type
SpecBudget (RWhole _) = ()
SpecBudget RWithin = Int

public export
0 SpecOut : (s : ReadSpec) -> (a : Type) -> (0 p : a -> Type) -> Type
SpecOut (RWhole _) a p = Subset a p
SpecOut RWithin a p = Maybe (Subset a p)

pureOut : (s : ReadSpec) -> (x : a) -> (0 _ : p x) -> SpecOut s a p
pureOut (RWhole _) x prf = Element x prf
pureOut RWithin x prf = Just (Element x prf)

reprove : (s : ReadSpec) -> (0 _ : (x : a) -> p x -> q x) -> SpecOut s a p -> SpecOut s a q
reprove (RWhole _) f (Element x px) = Element x (f x px)
reprove RWithin _ Nothing = Nothing
reprove RWithin f (Just (Element x px)) = Just (Element x (f x px))

mapOut : (s : ReadSpec) -> (f : a -> b) -> (0 _ : (x : a) -> p x -> q (f x)) ->
         SpecOut s a p -> SpecOut s b q
mapOut (RWhole _) f g (Element x px) = Element (f x) (g x px)
mapOut RWithin _ _ Nothing = Nothing
mapOut RWithin f g (Just (Element x px)) = Just (Element (f x) (g x px))

-- Dependent continuation `(s' : ReadSpec) -> SpecBudget s' -> ...` classifies
-- `k` as a static template so native specialization eliminates `bindOut`
-- closures, while `Subset a p` passes the value without a retained proof slot.
bindOut : (s : ReadSpec) -> SpecBudget s -> SpecOut s a p ->
          ((s' : ReadSpec) -> SpecBudget s' -> Subset a p -> Core (SpecOut s b q)) ->
          Core (SpecOut s b q)
bindOut (RWhole m) () res k = k (RWhole m) () res
bindOut RWithin _ Nothing _ = pure Nothing
bindOut RWithin lim (Just res) k = k RWithin lim res

-- Single binder-aware indexed read-back covering unbounded term/pattern
-- read-back and depth-bounded read-back without a second parallel traversal.
parameters {auto c : Ref Ctxt Defs} {0 free : Scope} (defs : Defs) (env : Env Term free)
  mutual
    quoteArgEval : {0 bound : Scope} ->
                   (s : ReadSpec) -> SpecBudget s -> (src : Source) -> (level : Int) ->
                   (0 bounds : Bounds bound) -> (qb : QuoteBounds level bound) ->
                   (a : Closure free) -> (0 _ : isShared a = False) ->
                   Core (SpecOut s (Term (bound ++ free)) (ArgReadsBack src defs (specMode s) level bounds env a))
    quoteArgEval s bud src level bounds qb a notShared
        = do Element v rv <- closureRun defs src a
             res <- quoteNF s bud src level bounds qb v
             pure (reprove s (\_, rt => QArg notShared rv rt) res)

    quoteArg : {0 bound : Scope} ->
               (s : ReadSpec) -> SpecBudget s -> (src : Source) -> (level : Int) ->
               (0 bounds : Bounds bound) -> (qb : QuoteBounds level bound) ->
               (a : Closure free) ->
               Core (SpecOut s (Term (bound ++ free)) (ArgReadsBack src defs (specMode s) level bounds env a))
    -- A `let`'s shared value reads back as its variable, so it is read back
    -- once at its `let`. Direct constructor matching discharges
    -- `isShared a = False` with `Refl` without allocating a `SharedClosure` view.
    quoteArg s bud src level bounds qb (MkSharedClosure var val)
        = do res <- quoteArg s bud src level bounds qb var
             pure (reprove s (\_, rt => QShared rt) res)
    quoteArg s bud src level bounds qb a@(MkClosure {}) = quoteArgEval s bud src level bounds qb a Refl
    quoteArg s bud src level bounds qb a@(MkNFClosure {}) = quoteArgEval s bud src level bounds qb a Refl
    quoteArg s bud src level bounds qb a@(MkNatClosure {}) = quoteArgEval s bud src level bounds qb a Refl
    quoteArg s bud src level bounds qb a@(MkReadClosure {}) = quoteArgEval s bud src level bounds qb a Refl

    quoteArgs : {0 bound : Scope} ->
                (s : ReadSpec) -> SpecBudget s -> (src : Source) -> (level : Int) ->
                (0 bounds : Bounds bound) -> (qb : QuoteBounds level bound) ->
                (as : List (Closure free)) ->
                Core (SpecOut s (List (Term (bound ++ free))) (ArgsReadBack src defs (specMode s) level bounds env as))
    quoteArgs s _ _ _ _ _ [] = pure (pureOut s Prelude.Nil QArgsNil)
    quoteArgs s bud src level bounds qb (a :: as)
        = do r1 <- quoteArg s bud src level bounds qb a
             bindOut s bud r1 $ \_, _, (Element t rt) =>
               do r2 <- quoteArgs s bud src level bounds qb as
                  pure (mapOut s (Prelude.(::) t) (\_, rts => QArgsCons rt rts) r2)

    quoteArgsWithFC : {0 bound : Scope} ->
                      (s : ReadSpec) -> SpecBudget s -> (src : Source) -> (level : Int) ->
                      (0 bounds : Bounds bound) -> (qb : QuoteBounds level bound) ->
                      (as : List (FC, Closure free)) ->
                      Core (SpecOut s (List (FC, Term (bound ++ free))) (ArgsReadBackFC src defs (specMode s) level bounds env as))
    quoteArgsWithFC s _ _ _ _ _ [] = pure (pureOut s Prelude.Nil QArgsFCNil)
    quoteArgsWithFC s bud src level bounds qb ((fc, a) :: as)
        = do r1 <- quoteArg s bud src level bounds qb a
             bindOut s bud r1 $ \_, _, (Element t rt) =>
               do r2 <- quoteArgsWithFC s bud src level bounds qb as
                  pure (mapOut s (Prelude.(::) (fc, t)) (\_, rts => QArgsFCCons rt rts) r2)

    quoteHead : {0 bound : Scope} ->
                (s : ReadSpec) -> SpecBudget s -> (src : Source) -> (level : Int) ->
                (0 bounds : Bounds bound) -> (qb : QuoteBounds level bound) ->
                (fc : FC) -> (f : NHead free) ->
                Core (SpecOut s (Term (bound ++ free)) (HeadReadsBack src defs (specMode s) level bounds env fc f))
    quoteHead s _ _ _ _ qb fc (NLocal mrig _ prf)
        = pure (pureOut s (headLocalQB qb fc mrig prf) (HLocal {qb}))
    quoteHead s _ _ _ _ qb fc (NRef rk n)
        = pure (pureOut s (headRefQB qb fc (nameTypeOf rk) n) (HRef {qb}))
    quoteHead s bud src level bounds qb fc (NMeta n i args)
        = do res <- quoteArgs s bud src level bounds qb args
             pure (mapOut s (Meta fc n i) (\_, ra => HMeta ra) res)

    quotePi : {0 bound : Scope} ->
              (s : ReadSpec) -> SpecBudget s -> (src : Source) -> (level : Int) ->
              (0 bounds : Bounds bound) -> (qb : QuoteBounds level bound) ->
              (p : PiInfo (Closure free)) ->
              Core (SpecOut s (PiInfo (Term (bound ++ free))) (PiReadsBack src defs (specMode s) level bounds env p))
    quotePi s _ _ _ _ _ Explicit = pure (pureOut s Explicit QExplicit)
    quotePi s _ _ _ _ _ Implicit = pure (pureOut s Implicit QImplicit)
    quotePi s _ _ _ _ _ AutoImplicit = pure (pureOut s AutoImplicit QAutoImplicit)
    quotePi s bud src level bounds qb (DefImplicit t)
        = do res <- quoteArg s bud src level bounds qb t
             pure (mapOut s DefImplicit (\_, rt => QDefImplicit rt) res)

    quoteBinder : {0 bound : Scope} ->
                  (s : ReadSpec) -> SpecBudget s -> (src : Source) -> (level : Int) ->
                  (0 bounds : Bounds bound) -> (qb : QuoteBounds level bound) ->
                  (b : Binder (Closure free)) ->
                  Core (SpecOut s (Binder (Term (bound ++ free))) (BinderReadsBack src defs (specMode s) level bounds env b))
    quoteBinder s bud src level bounds qb (Lam fc r p ty)
        = do rty <- quoteArg s bud src level bounds qb ty
             bindOut s bud rty $ \_, _, (Element ty' pty) =>
               do rp <- quotePi s bud src level bounds qb p
                  pure (mapOut s (\p' => Lam fc r p' ty') (\_, pp => QLam pty pp) rp)
    quoteBinder s bud src level bounds qb (Let fc r val ty)
        = do rval <- quoteArg s bud src level bounds qb val
             bindOut s bud rval $ \_, _, (Element val' pval) =>
               do rty <- quoteArg s bud src level bounds qb ty
                  pure (mapOut s (Let fc r val') (\_, pty => QLet pval pty) rty)
    quoteBinder s bud src level bounds qb (Pi fc r p ty)
        = do rty <- quoteArg s bud src level bounds qb ty
             bindOut s bud rty $ \_, _, (Element ty' pty) =>
               do rp <- quotePi s bud src level bounds qb p
                  pure (mapOut s (\p' => Pi fc r p' ty') (\_, pp => QPi pty pp) rp)
    quoteBinder s bud src level bounds qb (PVar fc r p ty)
        = do rty <- quoteArg s bud src level bounds qb ty
             bindOut s bud rty $ \_, _, (Element ty' pty) =>
               do rp <- quotePi s bud src level bounds qb p
                  pure (mapOut s (\p' => PVar fc r p' ty') (\_, pp => QPVar pty pp) rp)
    quoteBinder s bud src level bounds qb (PLet fc r val ty)
        = do rval <- quoteArg s bud src level bounds qb val
             bindOut s bud rval $ \_, _, (Element val' pval) =>
               do rty <- quoteArg s bud src level bounds qb ty
                  pure (mapOut s (PLet fc r val') (\_, pty => QPLet pval pty) rty)
    quoteBinder s bud src level bounds qb (PVTy fc r ty)
        = do rty <- quoteArg s bud src level bounds qb ty
             pure (mapOut s (PVTy fc r) (\_, pty => QPVTy pty) rty)

    -- Mode-specific application dispatch kept out of `quoteNF`'s pattern match
    -- so Idris's case-tree compiler splits `quoteNF` only on `NF`.
    quoteApp : {0 bound : Scope} ->
               (s : ReadSpec) -> SpecBudget s -> (src : Source) -> (level : Int) ->
               (0 bounds : Bounds bound) -> (qb : QuoteBounds level bound) ->
               (fc : FC) -> (f : NHead free) -> (args : Stack free) ->
               Core (SpecOut s (Term (bound ++ free)) (ReadsBack src defs (specMode s) level bounds env (NApp fc f args)))
    quoteApp (RWhole WTerms) () src level bounds qb fc f args
        = do Element f' pf <- quoteHead (RWhole WTerms) () src level bounds qb fc f
             Element args' pa <- quoteArgsWithFC (RWhole WTerms) () src level bounds qb args
             pure (Element (applyStackWithFC f' args') (QApp pf Refl pa))
    quoteApp (RWhole (WPat TopPattern)) () src level bounds qb fc f args
        = do Element f' pf <- quoteHead (RWhole (WPat TopPattern)) () src level bounds qb fc f
             Element args' pa <- quoteArgsWithFC (RWhole (WPat SubPattern)) () src level bounds qb args
             pure (Element (applyStackWithFC f' args') (QApp pf Refl pa))
    quoteApp (RWhole (WPat SubPattern)) () src level bounds qb fc f args
        = do Element f' pf <- quoteHead (RWhole (WPat SubPattern)) () src level bounds qb fc f
             case f of
               NRef _ _ =>
                 do Element args' pa <- quoteArgsWithFC (RWhole (WPat SubPattern)) () (reducingSource src) level bounds qb (writtenStack args)
                    pure (Element (applyStackWithFC f' args') (QAppUnreduced pf Refl pa))
               NLocal {} =>
                 do Element args' pa <- quoteArgsWithFC (RWhole (WPat SubPattern)) () src level bounds qb args
                    pure (Element (applyStackWithFC f' args') (QApp pf Refl pa))
               NMeta {} =>
                 do Element args' pa <- quoteArgsWithFC (RWhole (WPat SubPattern)) () src level bounds qb args
                    pure (Element (applyStackWithFC f' args') (QApp pf Refl pa))
    quoteApp RWithin lim src level bounds qb fc f args
        = do Just (Element f' pf) <- quoteHead RWithin lim src level bounds qb fc f
               | Nothing => pure Nothing
             if lim <= 0
                then pure Nothing
                else do Just (Element args' pa) <- quoteArgsWithFC RWithin (lim - 1) src level bounds qb args
                          | Nothing => pure Nothing
                        pure (Just (Element (applyStackWithFC f' args') (QApp pf Refl pa)))

    -- A successor whose field is the predecessor of a closed natural held as
    -- its count reads back as `natTerm` in term modes; pattern modes read
    -- constructors as written with zero literal check.
    quoteDCon : {0 bound : Scope} ->
                (s : ReadSpec) -> SpecBudget s -> (src : Source) -> (level : Int) ->
                (0 bounds : Bounds bound) -> (qb : QuoteBounds level bound) ->
                (fc : FC) -> (n : Name) -> (t : Int) -> (ar : Nat) -> (args : Stack free) ->
                Core (SpecOut s (Term (bound ++ free)) (ReadsBack src defs (specMode s) level bounds env (NDCon fc n t ar args)))
    quoteDCon (RWhole (WPat d)) () src level bounds qb fc n t ar args
        = do Element args' ra <- quoteArgsWithFC (RWhole (WPat d)) () src level bounds qb args
             pure (Element (applyStackWithFC (Ref fc (DataCon t ar) n) args') (QDCon Refl ra))
    quoteDCon (RWhole WTerms) () src level bounds qb fc n t ar args with (literalIn ReadsTerms args) proof literal
      _ | Just (m, i) = pure (Element (natTerm fc m i) (QNatural literal))
      _ | Nothing
          = do Element args' ra <- quoteArgsWithFC (RWhole WTerms) () src level bounds qb args
               pure (Element (applyStackWithFC (Ref fc (DataCon t ar) n) args') (QDCon literal ra))
    quoteDCon RWithin lim src level bounds qb fc n t ar args with (literalIn ReadsTerms args) proof literal
      _ | Just (m, i) = pure (Just (Element (natTerm fc m i) (QNatural literal)))
      _ | Nothing
          = do Just (Element args' ra) <- quoteArgsWithFC RWithin lim src level bounds qb args
                 | Nothing => pure Nothing
               pure (Just (Element (applyStackWithFC (Ref fc (DataCon t ar) n) args') (QDCon literal ra)))

    quoteNF : {0 bound : Scope} ->
              (s : ReadSpec) -> SpecBudget s -> (src : Source) -> (level : Int) ->
              (0 bounds : Bounds bound) -> (qb : QuoteBounds level bound) ->
              (nf : NF free) ->
              Core (SpecOut s (Term (bound ++ free)) (ReadsBack src defs (specMode s) level bounds env nf))
    quoteNF s bud src level bounds qb (NBind fc n b sc)
        = do Element scNF rsc <- scopeRun defs src sc (toClosure defaultOpts env (Ref fc Bound (levelName level)))
             rsc' <- quoteNF s bud src (level + 1) (Add n (levelName level) bounds) (pushBound n level qb) scNF
             bindOut s bud rsc' $ \_, _, (Element sc' psc) =>
               do rb <- quoteBinder s bud src level bounds qb b
                  pure (mapOut s (\b' => Bind fc n b' sc') (\_, pb => QBind rsc psc pb) rb)
    quoteNF s bud src level bounds qb (NApp fc f args)
        = quoteApp s bud src level bounds qb fc f args
    quoteNF s bud src level bounds qb (NDCon fc n t ar args)
        = quoteDCon s bud src level bounds qb fc n t ar args
    quoteNF s bud src level bounds qb (NTCon fc n ar args)
        = do res <- quoteArgsWithFC s bud src level bounds qb args
             pure (mapOut s (applyStackWithFC (Ref fc (TyCon ar) n)) (\_, ra => QTCon ra) res)
    quoteNF s bud src level bounds qb (NAs fc st n pat)
        = do rn <- quoteNF s bud src level bounds qb n
             bindOut s bud rn $ \_, _, (Element n' pn) =>
               do rp <- quoteNF s bud src level bounds qb pat
                  pure (mapOut s (As fc st n') (\_, pp => QAs pn pp) rp)
    quoteNF s bud src level bounds qb (NDelayed fc r argNF)
        = do res <- quoteNF s bud src level bounds qb argNF
             pure (mapOut s (TDelayed fc r) (\_, ra => QDelayed ra) res)
    quoteNF s bud src level bounds qb (NDelay fc r ty tm)
        = do rtm <- quoteArg s bud src level bounds qb (toHolesOnly tm)
             bindOut s bud rtm $ \_, _, (Element tm' ptm) =>
               do rty <- quoteArg s bud src level bounds qb (toHolesOnly ty)
                  pure (mapOut s (\ty' => TDelay fc r ty' tm') (\_, pt => QDelay ptm pt) rty)
    quoteNF s bud src level bounds qb (NForce fc r tm args)
        = do rargs <- quoteArgsWithFC s bud src level bounds qb args
             bindOut s bud rargs $ \_, _, (Element args' pa) =>
               case forcedView tm of
                 IsADelay _ _ _ a =>
                   do ra <- quoteArg s bud src level bounds qb a
                      pure (mapOut s (\a' => applyStackWithFC a' args') (\_, rarg => QForced pa rarg) ra)
                 NotADelay notDelay =>
                   do ra <- quoteNF s bud src level bounds qb tm
                      pure (mapOut s (\tm' => applyStackWithFC (TForce fc r tm') args') (\_, rarg => QForceStuck pa notDelay rarg) ra)
    quoteNF s _ _ _ _ _ (NPrimVal fc c) = pure (pureOut s (PrimVal fc c) QPrimVal)
    quoteNF s _ _ _ _ _ (NErased fc Placeholder) = pure (pureOut s (Erased fc Placeholder) QPlaceholder)
    quoteNF s _ _ _ _ _ (NErased fc Impossible) = pure (pureOut s (Erased fc Impossible) QImpossible)
    quoteNF s bud src level bounds qb (NErased fc (Dotted t))
        = do res <- quoteNF s bud src level bounds qb t
             pure (mapOut s (\t' => Erased fc (Dotted t')) (\_, rt => QDotted rt) res)
    quoteNF s _ _ _ _ _ (NType fc u) = pure (pureOut s (TType fc u) QType)

||| Single typed read-back entry point indexed by `ReadSpec` (complete term,
||| top/nested LHS pattern, or depth-bounded term), scope (`bound ++ vars`),
||| binder environment (`bounds` at `level`), and `ReadsBack` evidence.
export
readBack : {auto c : Ref Ctxt Defs} ->
           {0 bound, vars : Scope} ->
           (s : ReadSpec) -> SpecBudget s ->
           (defs : Defs) -> (src : Source) -> (level : Int) -> (bounds : Bounds bound) ->
           (env : Env Term vars) -> (nf : NF vars) ->
           Core (SpecOut s (Term (bound ++ vars)) (ReadsBack src defs (specMode s) level bounds env nf))
readBack s bud defs src level bounds env nf
    = quoteNF defs env s bud src level bounds (parseBounds level bounds) nf

||| A value read back at a source, as `quote` reads it, under the binders a
||| walk of a value has crossed (`bounds`, the next one binding at `level`;
||| none, at level 0, for a value read back whole), with the read-back it
||| took.
export
readBackRun : {auto c : Ref Ctxt Defs} ->
              {0 bound, vars : Scope} -> (defs : Defs) -> (src : Source) -> (level : Int) -> (bounds : Bounds bound) ->
              (env : Env Term vars) -> (nf : NF vars) ->
              Core (Subset (Term (bound ++ vars)) (ReadsBack src defs ReadsTerms level bounds env nf))
readBackRun = readBack (RWhole WTerms) ()

export
Quote NF where
  quote defs env tm
      = do Element t _ <- quoteNF defs env (RWhole WTerms) () (Live ReturnsEvery) 0 None (emptyQuoteBounds 0) tm
           pure t
  quoteCleared defs env tm
      = do Element t _ <- quoteNF defs env (RWhole WTerms) () (Live ReturnsReducing) 0 None (emptyQuoteBounds 0) tm
           pure t
  quoteLHS defs env tm
      = do Element t _ <- quoteNF defs env (RWhole (WPat TopPattern)) () (Live ReturnsEvery) 0 None (emptyQuoteBounds 0) tm
           pure t
  quoteWithin limit defs env tm
      = do res <- quoteNF defs env RWithin (cast limit) (Live ReturnsEvery) 0 None (emptyQuoteBounds 0) tm
           pure (case res of Nothing => TooDeep; Just (Element t _) => WithinDepth t)
  quoteWithinCleared limit defs env tm
      = do res <- quoteNF defs env RWithin (cast limit) (Live ReturnsReducing) 0 None (emptyQuoteBounds 0) tm
           pure (case res of Nothing => TooDeep; Just (Element t _) => WithinDepth t)

export
Quote Term where
  quote _ _ tm = pure tm
  quoteCleared _ _ tm = pure tm
  quoteLHS _ _ tm = pure tm
  quoteWithin _ _ _ tm = pure (WithinDepth tm)
  quoteWithinCleared _ _ _ tm = pure (WithinDepth tm)

export
Quote Closure where
  quote defs env c = quote defs env !(evalClosure defs c)
  quoteCleared defs env c = quoteCleared defs env !(evalClosureCleared defs c)
  quoteLHS defs env c = quoteLHS defs env !(evalClosure defs c)
  quoteWithin limit defs env c = quoteWithin limit defs env !(evalClosure defs c)
  quoteWithinCleared limit defs env c = quoteWithinCleared limit defs env !(evalClosureCleared defs c)

||| The binders a metavariable's type opens for a solution that abstracts
||| `n` variables: `n` Pis, each with its places, name, quantity and how it
||| is given, and every let among them or after the last, as it stands.
||| A Pi's type is not here, since a solution binds each variable it
||| abstracts at a placeholder type, and neither is the type past them
||| (`Unabstracted`), which no solution reads. A type that opens fewer Pis than
||| that ends `Unabstracted` early, and the solution's maker answers that it is
||| too short.
public export
data Abstracted : Scoped where
  Unabstracted : Abstracted vars
  AbstractsPi : (fc : FC) -> (x : Name) -> (pfc : FC) -> RigCount -> PiInfo (Term vars) ->
            Abstracted (x :: vars) -> Abstracted vars
  AbstractsLet : (fc : FC) -> (x : Name) -> (lfc : FC) -> RigCount -> (val, ty : Term vars) ->
             Abstracted (x :: vars) -> Abstracted vars

||| The binders a type opens as it is written.
abstractedIn : Nat -> Term vars -> Abstracted vars
abstractedIn (S n) (Bind fc x (Pi pfc c p _) sc) = AbstractsPi fc x pfc c p (abstractedIn n sc)
abstractedIn n (Bind fc x (Let lfc c val ty) sc) = AbstractsLet fc x lfc c val ty (abstractedIn n sc)
abstractedIn _ _ = Unabstracted

-- The binders a value opens, read one Pi at a time: of each, only how it
-- is given is read back, and nothing past the `n`th. What stands where a
-- Pi was wanted is read back whole, and its binders as written, as is a
-- let past the last Pi.
abstractedFrom : {auto _ : Ref Ctxt Defs} ->
                 {0 bound, vars : Scope} ->
                 Nat -> Defs -> (level : Int) -> (0 bounds : Bounds bound) -> QuoteBounds level bound ->
                 Env Term vars -> NF vars ->
                 Core (Abstracted (bound ++ vars))
abstractedFrom (S n) defs level bounds qb env (NBind fc x (Pi pfc c p _) sc)
    = do scNF <- applyScope defs sc (toClosure defaultOpts env (Ref fc Bound (levelName level)))
         sc' <- abstractedFrom n defs (level + 1) (Add x (levelName level) bounds) (pushBound x level qb) env scNF
         Element p' _ <- quotePi defs env (RWhole WTerms) () (Live ReturnsReducing) level bounds qb p
         pure (AbstractsPi fc x pfc c p' sc')
abstractedFrom _ _ _ _ _ _ (NErased {}) = pure Unabstracted
abstractedFrom Z defs level bounds qb env v@(NBind _ _ (Let {}) _)
    = do Element t _ <- quoteNF defs env (RWhole WTerms) () (Live ReturnsReducing) level bounds qb v
         pure (abstractedIn Z t)
abstractedFrom Z _ _ _ _ _ _ = pure Unabstracted
abstractedFrom n defs level bounds qb env v
    = do Element t _ <- quoteNF defs env (RWhole WTerms) () (Live ReturnsReducing) level bounds qb v
         pure (abstractedIn n t)

||| The binders a closed type opens for a solution that abstracts `n`
||| variables: read off its normal form where that opens with a Pi, which
||| a type that computes a function type needs, and as written otherwise.
export
abstractedBy : {auto c : Ref Ctxt Defs} ->
           Defs -> Nat -> ClosedTerm -> Core (Abstracted Scope.empty)
abstractedBy defs n tm
    = do tmnf <- nf defs Env.empty tm
         case tmnf of
              NBind _ _ (Pi {}) _ => abstractedFrom n defs 0 None (emptyQuoteBounds 0) Env.empty tmnf
              _ => pure (abstractedIn n tm)
