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

||| Indexed read-back mode: complete terms (`RTerms`, unit state, zero mode
||| flag), complete LHS patterns (`RPat`, carrying `PatDepth`), or depth-bounded
||| terms (`RWithin`, carrying an unboxed `Int` limit and returning `Maybe a`).
||| Bounded patterns and coercing a bounded failure into a whole quotation are
||| unrepresentable.
public export
data ReadSpec = RTerms | RPat | RWithin

public export
0 patTop : PatDepth -> Bool
patTop TopPattern = True
patTop SubPattern = False
public export
0 SpecBudget : ReadSpec -> Type
SpecBudget RTerms = ()
SpecBudget RPat = PatDepth
SpecBudget RWithin = Int
public export
0 specMode : (s : ReadSpec) -> SpecBudget s -> ReadMode
specMode RTerms _ = ReadsTerms
specMode RPat d = ReadsPatterns (patTop d)
specMode RWithin _ = ReadsTerms
public export
0 SpecCarrier : ReadSpec -> Type -> Type
SpecCarrier RTerms a = a
SpecCarrier RPat a = a
SpecCarrier RWithin a = Maybe a
public export
0 MaybePred : (0 _ : a -> Type) -> Maybe a -> Type
MaybePred _ Nothing = ()
MaybePred p (Just x) = p x
public export
0 SpecPred : (s : ReadSpec) -> (0 _ : a -> Type) -> SpecCarrier s a -> Type
SpecPred RTerms p = p
SpecPred RPat p = p
SpecPred RWithin p = MaybePred p

||| Outermost `Subset` erases proofs uniformly across complete and bounded modes
||| so `reprove` is a zero-cost identity in every mode.
public export
0 SpecOut : (s : ReadSpec) -> (a : Type) -> (0 p : a -> Type) -> Type
SpecOut s a p = Subset (SpecCarrier s a) (SpecPred s p)

pureOut : (s : ReadSpec) -> (x : a) -> (0 _ : p x) -> SpecOut s a p
pureOut RTerms x px = Element x px
pureOut RPat x px = Element x px
pureOut RWithin x px = Element (Just x) px
0 liftPred : (s : ReadSpec) -> (0 _ : (x : a) -> p x -> q x) ->
             (v : SpecCarrier s a) -> SpecPred s p v -> SpecPred s q v
liftPred RTerms f x px = f x px
liftPred RPat f x px = f x px
liftPred RWithin _ Nothing _ = ()
liftPred RWithin f (Just x) px = f x px
reprove : (0 s : ReadSpec) -> (0 _ : (x : a) -> p x -> q x) -> SpecOut s a p -> SpecOut s a q
reprove s f (Element v pv) = Element v (liftPred s f v pv)
mapOut : (s : ReadSpec) -> (f : a -> b) -> (0 _ : (x : a) -> p x -> q (f x)) ->
         SpecOut s a p -> SpecOut s b q
mapOut RTerms f g (Element x px) = Element (f x) (g x px)
mapOut RPat f g (Element x px) = Element (f x) (g x px)
mapOut RWithin _ _ (Element Nothing _) = Element Nothing ()
mapOut RWithin f g (Element (Just x) px) = Element (Just (f x)) (g x px)

-- Dependent continuation `(s' : ReadSpec) -> SpecBudget s' -> ...` classifies
-- `k` as a static template so native specialization eliminates closures on
-- `RTerms`, while `Subset a p` passes the value without a retained proof slot.
bindOut : (s : ReadSpec) -> SpecOut s a p ->
          ((s' : ReadSpec) -> SpecBudget s' -> Subset a p -> Core (SpecOut s b q)) ->
          Core (SpecOut s b q)
bindOut RTerms (Element x px) k = k RTerms () (Element x px)
bindOut RPat (Element x px) k = k RPat SubPattern (Element x px)
bindOut RWithin (Element Nothing _) _ = pure (Element Nothing ())
bindOut RWithin (Element (Just x) px) k = k RWithin 0 (Element x px)

data PiBinderKind = BKLam | BKPi | BKPVar
mkPiBinder : PiBinderKind -> FC -> RigCount -> PiInfo a -> a -> Binder a
mkPiBinder BKLam fc r p ty = Lam fc r p ty
mkPiBinder BKPi fc r p ty = Pi fc r p ty
mkPiBinder BKPVar fc r p ty = PVar fc r p ty

-- Single binder-aware indexed read-back for unbounded and depth-bounded quotation.
parameters {auto c : Ref Ctxt Defs} {0 free : Scope} (defs : Defs) (env : Env Term free)
  mutual
    quoteArgEval : {0 bound : Scope} -> (s : ReadSpec) -> (bud : SpecBudget s) ->
                   (src : Source) -> (level : Int) -> (0 bounds : Bounds bound) ->
                   (qb : QuoteBounds level bounds) -> (a : Closure free) ->
                   (0 _ : isShared a = False) ->
                   Core (SpecOut s (Term (bound ++ free)) (ArgReadsBack src defs (specMode s bud) level bounds env a))
    quoteArgEval s bud src level bounds qb a notShared
        = do Element v rv <- closureRun defs src a
             res <- quoteNF s bud src level bounds qb v
             pure (reprove s (\_, prf => QArg notShared rv prf) res)

    quoteArg : {0 bound : Scope} -> (s : ReadSpec) -> (bud : SpecBudget s) ->
               (src : Source) -> (level : Int) -> (0 bounds : Bounds bound) ->
               (qb : QuoteBounds level bounds) -> (a : Closure free) ->
               Core (SpecOut s (Term (bound ++ free)) (ArgReadsBack src defs (specMode s bud) level bounds env a))
    quoteArg s bud src level bounds qb a@(MkSharedClosure var _)
        = do res <- quoteArg s bud src level bounds qb var
             pure (reprove s (\_, prf => QShared prf) res)
    quoteArg s bud src level bounds qb a@(MkClosure {}) = quoteArgEval s bud src level bounds qb a Refl
    quoteArg s bud src level bounds qb a@(MkNFClosure {}) = quoteArgEval s bud src level bounds qb a Refl
    quoteArg s bud src level bounds qb a@(MkNatClosure {}) = quoteArgEval s bud src level bounds qb a Refl
    quoteArg s bud src level bounds qb a@(MkReadClosure {}) = quoteArgEval s bud src level bounds qb a Refl

    quoteArgs : {0 bound : Scope} -> (s : ReadSpec) -> (bud : SpecBudget s) ->
                (src : Source) -> (level : Int) -> (0 bounds : Bounds bound) ->
                (qb : QuoteBounds level bounds) -> (as : List (Closure free)) ->
                Core (SpecOut s (List (Term (bound ++ free))) (ArgsReadBack src defs (specMode s bud) level bounds env as))
    quoteArgs s _ _ _ _ _ [] = pure (pureOut s Prelude.Nil QArgsNil)
    quoteArgs s bud src level bounds qb (a :: as)
        = do r1 <- quoteArg s bud src level bounds qb a
             bindOut s r1 $ \_, _, (Element t rt) =>
               do r2 <- quoteArgs s bud src level bounds qb as
                  pure (mapOut s (Prelude.(::) t) (\_, rts => QArgsCons rt rts) r2)

    quoteArgsWithFC : {0 bound : Scope} -> (s : ReadSpec) -> (bud : SpecBudget s) ->
                      (src : Source) -> (level : Int) -> (0 bounds : Bounds bound) ->
                      (qb : QuoteBounds level bounds) -> (as : List (FC, Closure free)) ->
                      Core (SpecOut s (List (FC, Term (bound ++ free))) (ArgsReadBackFC src defs (specMode s bud) level bounds env as))
    quoteArgsWithFC s _ _ _ _ _ [] = pure (pureOut s Prelude.Nil QArgsFCNil)
    quoteArgsWithFC s bud src level bounds qb ((fc, a) :: as)
        = do r1 <- quoteArg s bud src level bounds qb a
             bindOut s r1 $ \_, _, (Element t rt) =>
               do r2 <- quoteArgsWithFC s bud src level bounds qb as
                  pure (mapOut s (Prelude.(::) (fc, t)) (\_, rts => QArgsFCCons rt rts) r2)

    quoteHead : {0 bound : Scope} -> (s : ReadSpec) -> (bud : SpecBudget s) ->
                (src : Source) -> (level : Int) -> (0 bounds : Bounds bound) ->
                (qb : QuoteBounds level bounds) -> (fc : FC) -> (f : NHead free) ->
                Core (SpecOut s (Term (bound ++ free)) (HeadReadsBack src defs (specMode s bud) level bounds env fc f))
    quoteHead s bud src level bounds qb fc (NLocal mrig _ prf)
        = pure (pureOut s (headLocalQB qb fc mrig prf)
                 (Builtin.replace {p = HeadReadsBack src defs (specMode s bud) level bounds env fc (NLocal mrig _ prf)}
                                  (sym (headLocalQBEq qb fc mrig prf)) HLocal))
    quoteHead s _ _ _ _ qb fc (NRef rk n)
        = pure (pureOut s (headRefQB qb fc (nameTypeOf rk) n) (HRef {qb}))
    quoteHead s bud src level bounds qb fc (NMeta n i args)
        = do res <- quoteArgs s bud src level bounds qb args
             pure (mapOut s (Meta fc n i) (\_, ra => HMeta ra) res)

    quotePi : {0 bound : Scope} -> (s : ReadSpec) -> (bud : SpecBudget s) ->
              (src : Source) -> (level : Int) -> (0 bounds : Bounds bound) ->
              (qb : QuoteBounds level bounds) -> (p : PiInfo (Closure free)) ->
              Core (SpecOut s (PiInfo (Term (bound ++ free))) (PiReadsBack src defs (specMode s bud) level bounds env p))
    quotePi s _ _ _ _ _ Explicit = pure (pureOut s Explicit QExplicit)
    quotePi s _ _ _ _ _ Implicit = pure (pureOut s Implicit QImplicit)
    quotePi s _ _ _ _ _ AutoImplicit = pure (pureOut s AutoImplicit QAutoImplicit)
    quotePi s bud src level bounds qb (DefImplicit t)
        = do res <- quoteArg s bud src level bounds qb t
             pure (mapOut s DefImplicit (\_, rt => QDefImplicit rt) res)

    quoteBinder : {0 bound : Scope} -> (s : ReadSpec) -> (bud : SpecBudget s) ->
                  (src : Source) -> (level : Int) -> (0 bounds : Bounds bound) ->
                  (qb : QuoteBounds level bounds) -> (b : Binder (Closure free)) ->
                  Core (SpecOut s (Binder (Term (bound ++ free))) (BinderReadsBack src defs (specMode s bud) level bounds env b))
    quoteBinder s bud src level bounds qb b = case b of
      Lam fc r p ty => piB BKLam fc r p ty
      Pi fc r p ty => piB BKPi fc r p ty
      PVar fc r p ty => piB BKPVar fc r p ty
      Let fc r val ty => do rval <- quoteArg s bud src level bounds qb val
                            bindOut s rval $ \_, _, (Element val' pval) =>
                              do rty <- quoteArg s bud src level bounds qb ty
                                 pure (mapOut s (Let fc r val') (\_, pty => QLet pval pty) rty)
      PLet fc r val ty => do rval <- quoteArg s bud src level bounds qb val
                             bindOut s rval $ \_, _, (Element val' pval) =>
                               do rty <- quoteArg s bud src level bounds qb ty
                                  pure (mapOut s (PLet fc r val') (\_, pty => QPLet pval pty) rty)
      PVTy fc r ty => do rty <- quoteArg s bud src level bounds qb ty
                         pure (mapOut s (PVTy fc r) (\_, pty => QPVTy pty) rty)
      where
        0 piPrf : (bk : PiBinderKind) -> ArgReadsBack src defs (specMode s bud) level bounds env ty ty' ->
                  PiReadsBack src defs (specMode s bud) level bounds env p p' ->
                  BinderReadsBack src defs (specMode s bud) level bounds env
                    (mkPiBinder bk fc r p ty) (mkPiBinder bk fc r p' ty')
        piPrf BKLam pty pp = QLam pty pp
        piPrf BKPi pty pp = QPi pty pp
        piPrf BKPVar pty pp = QPVar pty pp
        piB : (bk : PiBinderKind) -> (fc : FC) -> (r : RigCount) -> (p : PiInfo (Closure free)) -> (ty : Closure free) ->
              Core (SpecOut s (Binder (Term (bound ++ free)))
                     (BinderReadsBack src defs (specMode s bud) level bounds env (mkPiBinder bk fc r p ty)))
        piB bk fc r p ty = do rty <- quoteArg s bud src level bounds qb ty
                              bindOut s rty $ \_, _, (Element ty' pty) =>
                                do rp <- quotePi s bud src level bounds qb p
                                   pure (mapOut s (\p' => mkPiBinder bk fc r p' ty') (\_, pp => piPrf bk pty pp) rp)

    -- Mode-specific application dispatch kept out of `quoteNF`'s pattern match
    -- so Idris's case-tree compiler splits `quoteNF` only on `NF`.
    quoteApp : {0 bound : Scope} -> (s : ReadSpec) -> (bud : SpecBudget s) ->
               (src : Source) -> (level : Int) -> (0 bounds : Bounds bound) ->
               (qb : QuoteBounds level bounds) -> (fc : FC) -> (f : NHead free) -> (args : Stack free) ->
               Core (SpecOut s (Term (bound ++ free)) (ReadsBack src defs (specMode s bud) level bounds env (NApp fc f args)))
    quoteApp RTerms () src level bounds qb fc f args
        = do Element f' pf <- quoteHead RTerms () src level bounds qb fc f
             Element args' pa <- quoteArgsWithFC RTerms () src level bounds qb args
             pure (Element (applyStackWithFC f' args') (QApp pf Refl pa))
    quoteApp RPat TopPattern src level bounds qb fc f args
        = do Element f' pf <- quoteHead RPat TopPattern src level bounds qb fc f
             Element args' pa <- quoteArgsWithFC RPat SubPattern src level bounds qb args
             pure (Element (applyStackWithFC f' args') (QApp pf Refl pa))
    quoteApp RPat SubPattern src level bounds qb fc f args
        = do Element f' pf <- quoteHead RPat SubPattern src level bounds qb fc f
             case f of
               NRef _ _ =>
                 do Element args' pa <- quoteArgsWithFC RPat SubPattern (reducingSource src) level bounds qb (writtenStack args)
                    pure (Element (applyStackWithFC f' args') (QAppUnreduced pf Refl pa))
               NLocal {} =>
                 do Element args' pa <- quoteArgsWithFC RPat SubPattern src level bounds qb args
                    pure (Element (applyStackWithFC f' args') (QApp pf Refl pa))
               NMeta {} =>
                 do Element args' pa <- quoteArgsWithFC RPat SubPattern src level bounds qb args
                    pure (Element (applyStackWithFC f' args') (QApp pf Refl pa))
    quoteApp RWithin lim src level bounds qb fc f args
        = do rhead <- quoteHead RWithin lim src level bounds qb fc f
             case rhead of
               Element Nothing _ => pure (Element Nothing ())
               Element (Just f') pf =>
                 if lim <= 0 then pure (Element Nothing ())
                 else do rargs <- quoteArgsWithFC RWithin (lim - 1) src level bounds qb args
                         pure (mapOut RWithin (applyStackWithFC f') (\_, pa => QApp pf Refl pa) rargs)

    quoteDCon : {0 bound : Scope} -> (s : ReadSpec) -> (bud : SpecBudget s) ->
                (src : Source) -> (level : Int) -> (0 bounds : Bounds bound) ->
                (qb : QuoteBounds level bounds) -> (fc : FC) -> (n : Name) ->
                (t : Int) -> (ar : Nat) -> (args : Stack free) ->
                Core (SpecOut s (Term (bound ++ free)) (ReadsBack src defs (specMode s bud) level bounds env (NDCon fc n t ar args)))
    quoteDCon RTerms () src level bounds qb fc n t ar args with (literalIn ReadsTerms args) proof lit
      _ | Just (m, i) = pure (Element (natTerm fc m i) (QNatural lit))
      _ | Nothing = do Element as pa <- quoteArgsWithFC RTerms () src level bounds qb args
                       pure (Element (applyStackWithFC (Ref fc (DataCon t ar) n) as) (QDCon lit pa))
    quoteDCon RPat d src level bounds qb fc n t ar args
        = do Element as pa <- quoteArgsWithFC RPat d src level bounds qb args
             pure (Element (applyStackWithFC (Ref fc (DataCon t ar) n) as)
                           (QDCon (case d of TopPattern => Refl; SubPattern => Refl) pa))
    quoteDCon RWithin lim src level bounds qb fc n t ar args with (literalIn ReadsTerms args) proof lit
      _ | Just (m, i) = pure (Element (Just (natTerm fc m i)) (QNatural lit))
      _ | Nothing = do res <- quoteArgsWithFC RWithin lim src level bounds qb args
                       pure (mapOut RWithin (applyStackWithFC (Ref fc (DataCon t ar) n)) (\_, pa => QDCon lit pa) res)

    quoteNF : {0 bound : Scope} -> (s : ReadSpec) -> (bud : SpecBudget s) ->
              (src : Source) -> (level : Int) -> (0 bounds : Bounds bound) ->
              (qb : QuoteBounds level bounds) -> (v : NF free) ->
              Core (SpecOut s (Term (bound ++ free)) (ReadsBack src defs (specMode s bud) level bounds env v))
    quoteNF s bud src level bounds qb (NBind fc n b sc)
        = do Element scNF rsc <- scopeRun defs src sc (toClosure defaultOpts env (Ref fc Bound (levelName level)))
             rsc' <- quoteNF s bud src (level + 1) (Add n (levelName level) bounds) (pushBound n level qb) scNF
             bindOut s rsc' $ \_, _, (Element sc' psc) =>
               do rb <- quoteBinder s bud src level bounds qb b
                  pure (mapOut s (\b' => Bind fc n b' sc') (\_, pb => QBind rsc psc pb) rb)
    quoteNF s bud src level bounds qb (NApp fc f args) = quoteApp s bud src level bounds qb fc f args
    -- Closed naturals held as counts read back as `natTerm` in term modes (`literalIn`).
    quoteNF s bud src level bounds qb (NDCon fc n t ar args) = quoteDCon s bud src level bounds qb fc n t ar args
    quoteNF s bud src level bounds qb (NTCon fc n ar args)
        = do res <- quoteArgsWithFC s bud src level bounds qb args
             pure (mapOut s (applyStackWithFC (Ref fc (TyCon ar) n)) (\_, ra => QTCon ra) res)
    quoteNF s bud src level bounds qb (NAs fc side n pat)
        = do rn <- quoteNF s bud src level bounds qb n
             bindOut s rn $ \_, _, (Element n' pn) =>
               do rp <- quoteNF s bud src level bounds qb pat
                  pure (mapOut s (As fc side n') (\_, pp => QAs pn pp) rp)
    quoteNF s bud src level bounds qb (NDelayed fc r argNF)
        = do res <- quoteNF s bud src level bounds qb argNF
             pure (mapOut s (TDelayed fc r) (\_, ra => QDelayed ra) res)
    quoteNF s bud src level bounds qb (NDelay fc r ty tm)
        = do rtm <- quoteArg s bud src level bounds qb (toHolesOnly tm)
             bindOut s rtm $ \_, _, (Element tm' ptm) =>
               do rty <- quoteArg s bud src level bounds qb (toHolesOnly ty)
                  pure (mapOut s (\ty' => TDelay fc r ty' tm') (\_, pt => QDelay ptm pt) rty)
    quoteNF s bud src level bounds qb (NForce fc r tm args)
        = do rargs <- quoteArgsWithFC s bud src level bounds qb args
             bindOut s rargs $ \_, _, (Element args' pa) =>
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
||| LHS pattern at `PatDepth`, or depth-bounded term), scope (`bound ++ vars`),
||| erased `bounds`, sealed `QuoteBounds`, and `ReadsBack` evidence.
export
readBack : {auto c : Ref Ctxt Defs} -> {0 bound, vars : Scope} ->
           (s : ReadSpec) -> (bud : SpecBudget s) ->
           (defs : Defs) -> (src : Source) -> (level : Int) ->
           (0 bounds : Bounds bound) -> (qb : QuoteBounds level bounds) ->
           (env : Env Term vars) -> (nf : NF vars) ->
           Core (SpecOut s (Term (bound ++ vars)) (ReadsBack src defs (specMode s bud) level bounds env nf))
readBack s bud defs src level bounds qb env nf = quoteNF defs env s bud src level bounds qb nf

||| A value read back at a source, as `quote` reads it, under the binders a
||| walk of a value has crossed (sealed `QuoteBounds` over erased `bounds`,
||| the next binder at `level`; `emptyQuoteBounds 0` for a value read back
||| whole), with the read-back it took.
export
readBackRun : {auto c : Ref Ctxt Defs} -> {0 bound, vars : Scope} ->
              (defs : Defs) -> (src : Source) -> (level : Int) ->
              (0 bounds : Bounds bound) -> (qb : QuoteBounds level bounds) ->
              (env : Env Term vars) -> (nf : NF vars) ->
              Core (Subset (Term (bound ++ vars)) (ReadsBack src defs ReadsTerms level bounds env nf))
readBackRun = readBack RTerms ()

export
Quote NF where
  quote defs env tm = (.fst) <$> quoteNF defs env RTerms () (Live ReturnsEvery) 0 None (emptyQuoteBounds 0) tm
  quoteCleared defs env tm = (.fst) <$> quoteNF defs env RTerms () (Live ReturnsReducing) 0 None (emptyQuoteBounds 0) tm
  quoteLHS defs env tm = (.fst) <$> quoteNF defs env RPat TopPattern (Live ReturnsEvery) 0 None (emptyQuoteBounds 0) tm
  quoteWithin limit defs env tm
      = do Element res _ <- quoteNF defs env RWithin (cast limit) (Live ReturnsEvery) 0 None (emptyQuoteBounds 0) tm
           pure (case res of Nothing => TooDeep; Just t => WithinDepth t)
  quoteWithinCleared limit defs env tm
      = do Element res _ <- quoteNF defs env RWithin (cast limit) (Live ReturnsReducing) 0 None (emptyQuoteBounds 0) tm
           pure (case res of Nothing => TooDeep; Just t => WithinDepth t)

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
                 Nat -> Defs -> (level : Int) -> (0 bounds : Bounds bound) -> QuoteBounds level bounds ->
                 Env Term vars -> NF vars ->
                 Core (Abstracted (bound ++ vars))
abstractedFrom (S n) defs level bounds qb env (NBind fc x (Pi pfc c p _) sc)
    = do scNF <- applyScope defs sc (toClosure defaultOpts env (Ref fc Bound (levelName level)))
         sc' <- abstractedFrom n defs (level + 1) (Add x (levelName level) bounds) (pushBound x level qb) env scNF
         Element p' _ <- quotePi defs env RTerms () (Live ReturnsReducing) level bounds qb p
         pure (AbstractsPi fc x pfc c p' sc')
abstractedFrom _ _ _ _ _ _ (NErased {}) = pure Unabstracted
abstractedFrom Z defs level bounds qb env v@(NBind _ _ (Let {}) _)
    = abstractedIn Z . fst <$> quoteNF defs env RTerms () (Live ReturnsReducing) level bounds qb v
abstractedFrom Z _ _ _ _ _ _ = pure Unabstracted
abstractedFrom n defs level bounds qb env v
    = abstractedIn n . fst <$> quoteNF defs env RTerms () (Live ReturnsReducing) level bounds qb v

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
