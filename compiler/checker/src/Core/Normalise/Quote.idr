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
import Data.List.Quantifiers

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

||| How deep a quote follows stuck applications. A quote hands what it builds
||| to a continuation, whose answer has type `answer`: the whole term, for any
||| answer; or only up to a depth, for a quote whose answer is `Quoted`, so
||| the depth reached answers `TooDeep` and ends the quote, as no other quote
||| can.
public export
data Depth : Type -> Type where
  Whole : Depth answer
  UpTo : Nat -> Depth (Quoted vars)

public export
record QuoteOpts answer where
  constructor MkQuoteOpts
  topLevel : Bool -- At the top level application
  patterns : Bool -- only quote as far as is useful to get LHS patterns.
                  -- That means, stop on encountering a block function or
                  -- local
  depth : Depth answer

public export
interface Quote tm where
    quote : {auto c : Ref Ctxt Defs} ->
            {vars : Scope} ->
            Defs -> Env Term vars -> tm vars -> Core (Term vars)
    quoteLHS : {auto c : Ref Ctxt Defs} ->
               {vars : Scope} ->
               Defs -> Env Term vars -> tm vars -> Core (Term vars)
    ||| Quoting with stuck applications followed at most `limit` deep.
    quoteWithin : {auto c : Ref Ctxt Defs} ->
                  {vars : Scope} ->
                  (limit : Nat) -> Defs -> Env Term vars -> tm vars -> Core (Quoted vars)

    quoteGen : {auto c : Ref Ctxt Defs} ->
               {vars : _} ->
               QuoteOpts answer ->
               Defs -> Env Term vars -> tm vars ->
               (Term vars -> Core answer) -> Core answer

    quote defs env tm
        = quoteGen (MkQuoteOpts True False Whole) defs env tm (\t => pure t)

    quoteLHS defs env tm
        = quoteGen (MkQuoteOpts True True Whole) defs env tm (\t => pure t)

    quoteWithin limit defs env tm
        = quoteGen (MkQuoteOpts False False (UpTo limit)) defs env tm
                   (\t => pure (WithinDepth t))

||| A fresh machine name from a counter of its own, which the conversion
||| check numbers its binders by.
export
genName : {auto q : Ref QVar Int} -> Ident -> Core Name
genName n
    = do i <- get QVar
         put QVar (i + 1)
         pure (MN n i)

-- One stuck application deeper: the quote goes on with the depth left, or,
-- with none left, answers that the term is deeper.
deeper : Depth answer -> (Depth answer -> Core answer) -> Core answer
deeper Whole go = go Whole
deeper (UpTo Z) go = pure TooDeep
deeper (UpTo (S k)) go = go (UpTo k)

-- Each function below reads a value back at a source, in a mode
-- (`ReadMode`), under the binders it has crossed (`QuoteBounds`, with
-- `Bounds` erased for the `ReadsBack` derivation), the next binding at
-- `level`, and hands the term to its continuation with the read-back it
-- took (`ReadsBack`), at quantity 0.
mutual
  quoteArg : {auto c : Ref Ctxt Defs} ->
             {0 bound : Scope} -> {free : _} ->
             (src : Source) -> (mode : ReadMode) -> Depth answer -> (defs : Defs) -> (level : Int) ->
             (0 bounds : Bounds bound) -> (qb : QuoteBounds level bound) ->
             (env : Env Term free) -> (a : Closure free) ->
             ((t : Term (bound ++ free)) -> (0 _ : ArgReadsBack src defs mode level bounds env a t) -> Core answer) ->
             Core answer
  quoteArg src mode d defs level bounds qb env a k with (sharedClosure a)
    -- A `let`'s shared value is read back as its variable, so the value is
    -- read back once, at its `let`.
    quoteArg src mode d defs level bounds qb env (MkSharedClosure var val) k | IsShared var val
        = quoteArg src mode d defs level bounds qb env var $ \t, rt => k t (QShared rt)
    quoteArg src mode d defs level bounds qb env a k | NotSharedClosure notShared
        = do Element v rv <- closureRun defs src a
             quoteGenNF src mode d defs level bounds qb env v $ \t, rt => k t (QArg notShared rv rt)

  quoteArgs : {auto c : Ref Ctxt Defs} ->
              {0 bound : Scope} -> {free : _} ->
              (src : Source) -> (mode : ReadMode) -> Depth answer -> (defs : Defs) -> (level : Int) ->
              (0 bounds : Bounds bound) -> (qb : QuoteBounds level bound) ->
              (env : Env Term free) -> (as : List (Closure free)) ->
              ((ts : List (Term (bound ++ free))) -> (0 _ : ArgsReadBack src defs mode level bounds env as ts) -> Core answer) ->
              Core answer
  quoteArgs src mode d defs level bounds qb env [] k = k [] QArgsNil
  quoteArgs src mode d defs level bounds qb env (a :: as) k
      = quoteArg src mode d defs level bounds qb env a $ \t, rt =>
          quoteArgs src mode d defs level bounds qb env as $ \ts, rts => k (t :: ts) (QArgsCons rt rts)

  quoteArgsWithFC : {auto c : Ref Ctxt Defs} ->
                    {0 bound : Scope} -> {free : _} ->
                    (src : Source) -> (mode : ReadMode) -> Depth answer -> (defs : Defs) -> (level : Int) ->
                    (0 bounds : Bounds bound) -> (qb : QuoteBounds level bound) ->
                    (env : Env Term free) -> (as : List (FC, Closure free)) ->
                    ((ts : List (FC, Term (bound ++ free))) -> (0 _ : ArgsReadBackFC src defs mode level bounds env as ts) -> Core answer) ->
                    Core answer
  quoteArgsWithFC src mode d defs level bounds qb env [] k = k [] QArgsFCNil
  quoteArgsWithFC src mode d defs level bounds qb env ((fc, a) :: as) k
      = quoteArg src mode d defs level bounds qb env a $ \t, rt =>
          quoteArgsWithFC src mode d defs level bounds qb env as $ \ts, rts => k ((fc, t) :: ts) (QArgsFCCons rt rts)

  quoteHead : {auto c : Ref Ctxt Defs} ->
              {0 bound : Scope} -> {free : _} ->
              (src : Source) -> (mode : ReadMode) -> Depth answer -> (defs : Defs) -> (level : Int) ->
              (0 bounds : Bounds bound) -> (qb : QuoteBounds level bound) ->
              (env : Env Term free) -> (fc : FC) -> (f : NHead free) ->
              ((t : Term (bound ++ free)) -> (0 _ : HeadReadsBack src defs mode level bounds env fc f t) -> Core answer) ->
              Core answer
  quoteHead src mode d defs level bounds qb env fc (NLocal mrig _ prf) k
      = k (headLocalQB qb fc mrig prf) (HLocal {qb})
  quoteHead src mode d defs level bounds qb env fc (NRef rk n) k
      = k (headRefQB qb fc (nameTypeOf rk) n) (HRef {qb})
  quoteHead src mode d defs level bounds qb env fc (NMeta n i args) k
      = quoteArgs src mode d defs level bounds qb env args $ \args', ra => k (Meta fc n i args') (HMeta ra)

  quotePi : {auto c : Ref Ctxt Defs} ->
            {0 bound : Scope} -> {free : _} ->
            (src : Source) -> (mode : ReadMode) -> Depth answer -> (defs : Defs) -> (level : Int) ->
            (0 bounds : Bounds bound) -> (qb : QuoteBounds level bound) ->
            (env : Env Term free) -> (p : PiInfo (Closure free)) ->
            ((p' : PiInfo (Term (bound ++ free))) -> (0 _ : PiReadsBack src defs mode level bounds env p p') -> Core answer) ->
            Core answer
  quotePi src mode d defs level bounds qb env Explicit k = k Explicit QExplicit
  quotePi src mode d defs level bounds qb env Implicit k = k Implicit QImplicit
  quotePi src mode d defs level bounds qb env AutoImplicit k = k AutoImplicit QAutoImplicit
  quotePi src mode d defs level bounds qb env (DefImplicit t) k
      = quoteArg src mode d defs level bounds qb env t $ \t', rt => k (DefImplicit t') (QDefImplicit rt)

  quoteBinder : {auto c : Ref Ctxt Defs} ->
                {0 bound : Scope} -> {free : _} ->
                (src : Source) -> (mode : ReadMode) -> Depth answer -> (defs : Defs) -> (level : Int) ->
                (0 bounds : Bounds bound) -> (qb : QuoteBounds level bound) ->
                (env : Env Term free) -> (b : Binder (Closure free)) ->
                ((b' : Binder (Term (bound ++ free))) -> (0 _ : BinderReadsBack src defs mode level bounds env b b') -> Core answer) ->
                Core answer
  quoteBinder src mode d defs level bounds qb env (Lam fc r p ty) k
      = quoteArg src mode d defs level bounds qb env ty $ \ty', rty =>
          quotePi src mode d defs level bounds qb env p $ \p', rp =>
            k (Lam fc r p' ty') (QLam rty rp)
  quoteBinder src mode d defs level bounds qb env (Let fc r val ty) k
      = quoteArg src mode d defs level bounds qb env val $ \val', rval =>
          quoteArg src mode d defs level bounds qb env ty $ \ty', rty =>
            k (Let fc r val' ty') (QLet rval rty)
  quoteBinder src mode d defs level bounds qb env (Pi fc r p ty) k
      = quoteArg src mode d defs level bounds qb env ty $ \ty', rty =>
          quotePi src mode d defs level bounds qb env p $ \p', rp =>
            k (Pi fc r p' ty') (QPi rty rp)
  quoteBinder src mode d defs level bounds qb env (PVar fc r p ty) k
      = quoteArg src mode d defs level bounds qb env ty $ \ty', rty =>
          quotePi src mode d defs level bounds qb env p $ \p', rp =>
            k (PVar fc r p' ty') (QPVar rty rp)
  quoteBinder src mode d defs level bounds qb env (PLet fc r val ty) k
      = quoteArg src mode d defs level bounds qb env val $ \val', rval =>
          quoteArg src mode d defs level bounds qb env ty $ \ty', rty =>
            k (PLet fc r val' ty') (QPLet rval rty)
  quoteBinder src mode d defs level bounds qb env (PVTy fc r ty) k
      = quoteArg src mode d defs level bounds qb env ty $ \ty', rty =>
          k (PVTy fc r ty') (QPVTy rty)

  -- An application's arguments read back below its head: reading patterns
  -- below the top level under a reference, as they were written, seeing
  -- only the definitions that always reduce (`argsUnreduced`).
  quoteAppArgs : {auto c : Ref Ctxt Defs} ->
                 {0 bound : Scope} -> {vars : _} ->
                 (src : Source) -> (mode : ReadMode) -> Depth answer -> (defs : Defs) -> (level : Int) ->
                 (0 bounds : Bounds bound) -> (qb : QuoteBounds level bound) -> (env : Env Term vars) ->
                 (fc : FC) -> (f : NHead vars) -> (f' : Term (bound ++ vars)) ->
                 (0 _ : HeadReadsBack src defs mode level bounds env fc f f') ->
                 (args : List (FC, Closure vars)) ->
                 (unreduced : Bool) -> (0 _ : argsUnreduced mode f = unreduced) ->
                 ((t : Term (bound ++ vars)) -> (0 _ : ReadsBack src defs mode level bounds env (NApp fc f args) t) -> Core answer) ->
                 Core answer
  quoteAppArgs src mode d defs level bounds qb env fc f f' rf args True unreduced k
      = quoteArgsWithFC (reducingSource src) (argsMode mode) d (clearDefs defs) level bounds qb env (writtenStack args) $ \args', ra =>
          k (applyStackWithFC f' args') (QAppUnreduced rf unreduced ra)
  quoteAppArgs src mode d defs level bounds qb env fc f f' rf args False reduced k
      = quoteArgsWithFC src (argsMode mode) d defs level bounds qb env args $ \args', ra =>
          k (applyStackWithFC f' args') (QApp rf reduced ra)

  quoteGenNF : {auto c : Ref Ctxt Defs} ->
               {0 bound : Scope} -> {vars : _} ->
               (src : Source) -> (mode : ReadMode) -> Depth answer -> (defs : Defs) -> (level : Int) ->
               (0 bounds : Bounds bound) -> (qb : QuoteBounds level bound) ->
               (env : Env Term vars) -> (nf : NF vars) ->
               ((t : Term (bound ++ vars)) -> (0 _ : ReadsBack src defs mode level bounds env nf t) -> Core answer) ->
               Core answer
  quoteGenNF src mode d defs level bounds qb env (NBind fc n b sc) k
      = do Element scNF rsc <- scopeRun defs src sc (toClosure defaultOpts env (Ref fc Bound (levelName level)))
           quoteGenNF src mode d defs (level + 1) (Add n (levelName level) bounds) (pushBound n level qb) env scNF $ \sc', rsc' =>
             quoteBinder src mode d defs level bounds qb env b $ \b', rb =>
               k (Bind fc n b' sc') (QBind rsc rsc' rb)
  quoteGenNF src mode d defs level bounds qb env (NApp fc f args) k
      = quoteHead src mode d defs level bounds qb env fc f $ \f', rf =>
          deeper d $ \d' =>
            quoteAppArgs src mode d' defs level bounds qb env fc f f' rf args (argsUnreduced mode f) Refl k
  -- A successor whose field is the predecessor of a closed natural held
  -- as its count reads back as that natural's literal (`natTerm`), the
  -- size of its digits; any other constructor as itself over its fields.
  quoteGenNF src mode d defs level bounds qb env (NDCon fc n t ar args) k with (literalIn mode args) proof literal
    _ | Just (m, i) = k (natTerm fc m i) (QNatural literal)
    _ | Nothing = quoteArgsWithFC src mode d defs level bounds qb env args $ \args', ra =>
                    k (applyStackWithFC (Ref fc (DataCon t ar) n) args') (QDCon literal ra)
  quoteGenNF src mode d defs level bounds qb env (NTCon fc n ar args) k
      = quoteArgsWithFC src mode d defs level bounds qb env args $ \args', ra =>
          k (applyStackWithFC (Ref fc (TyCon ar) n) args') (QTCon ra)
  quoteGenNF src mode d defs level bounds qb env (NAs fc s n pat) k
      = quoteGenNF src mode d defs level bounds qb env n $ \n', rn =>
          quoteGenNF src mode d defs level bounds qb env pat $ \pat', rp =>
            k (As fc s n' pat') (QAs rn rp)
  quoteGenNF src mode d defs level bounds qb env (NDelayed fc r arg) k
      = quoteGenNF src mode d defs level bounds qb env arg $ \arg', ra =>
          k (TDelayed fc r arg') (QDelayed ra)
  quoteGenNF src mode d defs level bounds qb env (NDelay fc r ty arg) k
      = quoteArg src mode d defs level bounds qb env (toHolesOnly arg) $ \arg', ra =>
          quoteArg src mode d defs level bounds qb env (toHolesOnly ty) $ \ty', rty =>
            k (TDelay fc r ty' arg') (QDelay ra rty)
  quoteGenNF src mode d defs level bounds qb env (NForce fc r arg args) k
      = quoteArgsWithFC src mode d defs level bounds qb env args $ \args', ra =>
          case forcedView arg of
            IsADelay _ _ _ a =>
              quoteArg src mode d defs level bounds qb env a $ \a', rarg =>
                k (applyStackWithFC a' args') (QForced ra rarg)
            NotADelay notDelay =>
              quoteGenNF src mode d defs level bounds qb env arg $ \arg', rarg =>
                k (applyStackWithFC (TForce fc r arg') args') (QForceStuck ra notDelay rarg)
  quoteGenNF src mode d defs level bounds qb env (NPrimVal fc c) k = k (PrimVal fc c) QPrimVal
  quoteGenNF src mode d defs level bounds qb env (NErased fc Placeholder) k = k (Erased fc Placeholder) QPlaceholder
  quoteGenNF src mode d defs level bounds qb env (NErased fc Impossible) k = k (Erased fc Impossible) QImpossible
  quoteGenNF src mode d defs level bounds qb env (NErased fc (Dotted t)) k
      = quoteGenNF src mode d defs level bounds qb env t $ \t', rt => k (Erased fc (Dotted t')) (QDotted rt)
  quoteGenNF src mode d defs level bounds qb env (NType fc u) k = k (TType fc u) QType

||| A value read back at a source, as `quote` reads it, under the binders a
||| walk of a value has crossed (`bounds`, the next one binding at `level`;
||| none, at level 0, for a value read back whole), with the read-back it
||| took.
export
readBackRun : {auto c : Ref Ctxt Defs} ->
              {bound, vars : _} -> (defs : Defs) -> (src : Source) -> (level : Int) -> (bounds : Bounds bound) ->
              (env : Env Term vars) -> (nf : NF vars) ->
              Core (Subset (Term (bound ++ vars)) (ReadsBack src defs ReadsTerms level bounds env nf))
readBackRun defs src level bounds env nf
    = quoteGenNF src ReadsTerms Whole defs level bounds (parseBounds level bounds) env nf (\t, rb => pure (Element t rb))

-- The mode a quote's options read in.
modeOf : QuoteOpts answer -> ReadMode
modeOf opts = if opts.patterns then ReadsPatterns opts.topLevel else ReadsTerms

export
Quote NF where
  quoteGen opts defs env tm k
      = quoteGenNF Live (modeOf opts) opts.depth defs 0 None (emptyQuoteBounds 0) env tm (\t, _ => k t)

export
Quote Term where
  quoteGen opts defs env tm k = k tm

export
Quote Closure where
  quoteGen opts defs env c k = quoteGen opts defs env !(evalClosure defs c) k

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
             {0 bound : Scope} -> {vars : _} ->
             Nat -> Defs -> (level : Int) -> (0 bounds : Bounds bound) -> QuoteBounds level bound ->
             Env Term vars -> NF vars ->
             (Abstracted (bound ++ vars) -> Core answer) -> Core answer
abstractedFrom (S n) defs level bounds qb env (NBind fc x (Pi pfc c p _) sc) k
    = do scNF <- applyScope defs sc (toClosure defaultOpts env (Ref fc Bound (levelName level)))
         abstractedFrom n defs (level + 1) (Add x (levelName level) bounds) (pushBound x level qb) env scNF $ \sc' =>
           quotePi Live ReadsTerms Whole (clearDefs defs) level bounds qb env p $ \p', _ =>
             k (AbstractsPi fc x pfc c p' sc')
abstractedFrom n defs level bounds qb env (NErased {}) k = k Unabstracted
abstractedFrom Z defs level bounds qb env v@(NBind _ _ (Let {}) _) k
    = quoteGenNF Live ReadsTerms Whole (clearDefs defs) level bounds qb env v (\t, _ => k (abstractedIn Z t))
abstractedFrom Z defs level bounds qb env _ k = k Unabstracted
abstractedFrom n defs level bounds qb env v k
    = quoteGenNF Live ReadsTerms Whole (clearDefs defs) level bounds qb env v (\t, _ => k (abstractedIn n t))

||| The binders a closed type opens for a solution that abstracts `n`
||| variables: read off its normal form where that opens with a Pi, which
||| a type that computes a function type needs, and as written otherwise.
export
abstractedBy : {auto c : Ref Ctxt Defs} ->
           Defs -> Nat -> ClosedTerm -> Core (Abstracted Scope.empty)
abstractedBy defs n tm
    = do tmnf <- nf defs Env.empty tm
         case tmnf of
              NBind _ _ (Pi {}) _ => abstractedFrom n defs 0 None (emptyQuoteBounds 0) Env.empty tmnf pure
              _ => pure (abstractedIn n tm)
