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

-- Direct-style unbounded read-back: reads a value back at a source, in a mode
-- (`ReadMode`), under the binders it has crossed (`QuoteBounds`, with `Bounds`
-- erased for the `ReadsBack` derivation), returning `Subset (Term ...) (ReadsBack ...)`
-- directly with zero CPS continuation closures and zero `Maybe` wrapping (`TooDeep`
-- is unrepresentable here).
mutual
  quoteArg : {auto c : Ref Ctxt Defs} ->
             {0 bound, free : Scope} ->
             (src : Source) -> (mode : ReadMode) -> (defs : Defs) -> (level : Int) ->
             (0 bounds : Bounds bound) -> (qb : QuoteBounds level bound) ->
             (env : Env Term free) -> (a : Closure free) ->
             Core (Subset (Term (bound ++ free)) (ArgReadsBack src defs mode level bounds env a))
  quoteArg src mode defs level bounds qb env a with (sharedClosure a)
    -- A `let`'s shared value is read back as its variable, so the value is
    -- read back once, at its `let`.
    quoteArg src mode defs level bounds qb env (MkSharedClosure var val) | IsShared var val
        = do Element t rt <- quoteArg src mode defs level bounds qb env var
             pure (Element t (QShared rt))
    quoteArg src mode defs level bounds qb env a | NotSharedClosure notShared
        = do Element v rv <- closureRun defs src a
             Element t rt <- quoteNF src mode defs level bounds qb env v
             pure (Element t (QArg notShared rv rt))

  quoteArgs : {auto c : Ref Ctxt Defs} ->
              {0 bound, free : Scope} ->
              (src : Source) -> (mode : ReadMode) -> (defs : Defs) -> (level : Int) ->
              (0 bounds : Bounds bound) -> (qb : QuoteBounds level bound) ->
              (env : Env Term free) -> (as : List (Closure free)) ->
              Core (Subset (List (Term (bound ++ free))) (ArgsReadBack src defs mode level bounds env as))
  quoteArgs src mode defs level bounds qb env [] = pure (Element [] QArgsNil)
  quoteArgs src mode defs level bounds qb env (a :: as)
      = do Element t rt <- quoteArg src mode defs level bounds qb env a
           Element ts rts <- quoteArgs src mode defs level bounds qb env as
           pure (Element (t :: ts) (QArgsCons rt rts))

  quoteArgsWithFC : {auto c : Ref Ctxt Defs} ->
                    {0 bound, free : Scope} ->
                    (src : Source) -> (mode : ReadMode) -> (defs : Defs) -> (level : Int) ->
                    (0 bounds : Bounds bound) -> (qb : QuoteBounds level bound) ->
                    (env : Env Term free) -> (as : List (FC, Closure free)) ->
                    Core (Subset (List (FC, Term (bound ++ free))) (ArgsReadBackFC src defs mode level bounds env as))
  quoteArgsWithFC src mode defs level bounds qb env [] = pure (Element [] QArgsFCNil)
  quoteArgsWithFC src mode defs level bounds qb env ((fc, a) :: as)
      = do Element t rt <- quoteArg src mode defs level bounds qb env a
           Element ts rts <- quoteArgsWithFC src mode defs level bounds qb env as
           pure (Element ((fc, t) :: ts) (QArgsFCCons rt rts))

  quoteHead : {auto c : Ref Ctxt Defs} ->
              {0 bound, free : Scope} ->
              (src : Source) -> (mode : ReadMode) -> (defs : Defs) -> (level : Int) ->
              (0 bounds : Bounds bound) -> (qb : QuoteBounds level bound) ->
              (env : Env Term free) -> (fc : FC) -> (f : NHead free) ->
              Core (Subset (Term (bound ++ free)) (HeadReadsBack src defs mode level bounds env fc f))
  quoteHead src mode defs level bounds qb env fc (NLocal mrig _ prf)
      = pure (Element (headLocalQB qb fc mrig prf) (HLocal {qb}))
  quoteHead src mode defs level bounds qb env fc (NRef rk n)
      = pure (Element (headRefQB qb fc (nameTypeOf rk) n) (HRef {qb}))
  quoteHead src mode defs level bounds qb env fc (NMeta n i args)
      = do Element args' ra <- quoteArgs src mode defs level bounds qb env args
           pure (Element (Meta fc n i args') (HMeta ra))

  quotePi : {auto c : Ref Ctxt Defs} ->
            {0 bound, free : Scope} ->
            (src : Source) -> (mode : ReadMode) -> (defs : Defs) -> (level : Int) ->
            (0 bounds : Bounds bound) -> (qb : QuoteBounds level bound) ->
            (env : Env Term free) -> (p : PiInfo (Closure free)) ->
            Core (Subset (PiInfo (Term (bound ++ free))) (PiReadsBack src defs mode level bounds env p))
  quotePi _ _ _ _ _ _ _ Explicit = pure (Element Explicit QExplicit)
  quotePi _ _ _ _ _ _ _ Implicit = pure (Element Implicit QImplicit)
  quotePi _ _ _ _ _ _ _ AutoImplicit = pure (Element AutoImplicit QAutoImplicit)
  quotePi src mode defs level bounds qb env (DefImplicit t)
      = do Element t' rt <- quoteArg src mode defs level bounds qb env t
           pure (Element (DefImplicit t') (QDefImplicit rt))

  quoteBinder : {auto c : Ref Ctxt Defs} ->
                {0 bound, free : Scope} ->
                (src : Source) -> (mode : ReadMode) -> (defs : Defs) -> (level : Int) ->
                (0 bounds : Bounds bound) -> (qb : QuoteBounds level bound) ->
                (env : Env Term free) -> (b : Binder (Closure free)) ->
                Core (Subset (Binder (Term (bound ++ free))) (BinderReadsBack src defs mode level bounds env b))
  quoteBinder src mode defs level bounds qb env (Lam fc r p ty)
      = do Element ty' rty <- quoteArg src mode defs level bounds qb env ty
           Element p' rp <- quotePi src mode defs level bounds qb env p
           pure (Element (Lam fc r p' ty') (QLam rty rp))
  quoteBinder src mode defs level bounds qb env (Let fc r val ty)
      = do Element val' rval <- quoteArg src mode defs level bounds qb env val
           Element ty' rty <- quoteArg src mode defs level bounds qb env ty
           pure (Element (Let fc r val' ty') (QLet rval rty))
  quoteBinder src mode defs level bounds qb env (Pi fc r p ty)
      = do Element ty' rty <- quoteArg src mode defs level bounds qb env ty
           Element p' rp <- quotePi src mode defs level bounds qb env p
           pure (Element (Pi fc r p' ty') (QPi rty rp))
  quoteBinder src mode defs level bounds qb env (PVar fc r p ty)
      = do Element ty' rty <- quoteArg src mode defs level bounds qb env ty
           Element p' rp <- quotePi src mode defs level bounds qb env p
           pure (Element (PVar fc r p' ty') (QPVar rty rp))
  quoteBinder src mode defs level bounds qb env (PLet fc r val ty)
      = do Element val' rval <- quoteArg src mode defs level bounds qb env val
           Element ty' rty <- quoteArg src mode defs level bounds qb env ty
           pure (Element (PLet fc r val' ty') (QPLet rval rty))
  quoteBinder src mode defs level bounds qb env (PVTy fc r ty)
      = do Element ty' rty <- quoteArg src mode defs level bounds qb env ty
           pure (Element (PVTy fc r ty') (QPVTy rty))

  -- An application's arguments read back below its head: reading patterns
  -- below the top level under a reference, as they were written, seeing
  -- only the definitions that always reduce (`argsUnreduced`).
  quoteAppArgs : {auto c : Ref Ctxt Defs} ->
                 {0 bound, vars : Scope} ->
                 (src : Source) -> (mode : ReadMode) -> (defs : Defs) -> (level : Int) ->
                 (0 bounds : Bounds bound) -> (qb : QuoteBounds level bound) -> (env : Env Term vars) ->
                 (fc : FC) -> (f : NHead vars) -> (f' : Term (bound ++ vars)) ->
                 (0 _ : HeadReadsBack src defs mode level bounds env fc f f') ->
                 (args : List (FC, Closure vars)) ->
                 (unreduced : Bool) -> (0 _ : argsUnreduced mode f = unreduced) ->
                 Core (Subset (Term (bound ++ vars)) (ReadsBack src defs mode level bounds env (NApp fc f args)))
  quoteAppArgs src mode defs level bounds qb env fc f f' rf args True unreduced
      = do Element args' ra <- quoteArgsWithFC (reducingSource src) (argsMode mode) defs level bounds qb env (writtenStack args)
           pure (Element (applyStackWithFC f' args') (QAppUnreduced rf unreduced ra))
  quoteAppArgs src mode defs level bounds qb env fc f f' rf args False reduced
      = do Element args' ra <- quoteArgsWithFC src (argsMode mode) defs level bounds qb env args
           pure (Element (applyStackWithFC f' args') (QApp rf reduced ra))

  quoteNF : {auto c : Ref Ctxt Defs} ->
            {0 bound, vars : Scope} ->
            (src : Source) -> (mode : ReadMode) -> (defs : Defs) -> (level : Int) ->
            (0 bounds : Bounds bound) -> (qb : QuoteBounds level bound) ->
            (env : Env Term vars) -> (nf : NF vars) ->
            Core (Subset (Term (bound ++ vars)) (ReadsBack src defs mode level bounds env nf))
  quoteNF src mode defs level bounds qb env (NBind fc n b sc)
      = do Element scNF rsc <- scopeRun defs src sc (toClosure defaultOpts env (Ref fc Bound (levelName level)))
           Element sc' rsc' <- quoteNF src mode defs (level + 1) (Add n (levelName level) bounds) (pushBound n level qb) env scNF
           Element b' rb <- quoteBinder src mode defs level bounds qb env b
           pure (Element (Bind fc n b' sc') (QBind rsc rsc' rb))
  quoteNF src mode defs level bounds qb env (NApp fc f args)
      = do Element f' rf <- quoteHead src mode defs level bounds qb env fc f
           quoteAppArgs src mode defs level bounds qb env fc f f' rf args (argsUnreduced mode f) Refl
  -- A successor whose field is the predecessor of a closed natural held
  -- as its count reads back as that natural's literal (`natTerm`), the
  -- size of its digits; any other constructor as itself over its fields.
  quoteNF src mode defs level bounds qb env (NDCon fc n t ar args) with (literalIn mode args) proof literal
    _ | Just (m, i) = pure (Element (natTerm fc m i) (QNatural literal))
    _ | Nothing
        = do Element args' ra <- quoteArgsWithFC src mode defs level bounds qb env args
             pure (Element (applyStackWithFC (Ref fc (DataCon t ar) n) args') (QDCon literal ra))
  quoteNF src mode defs level bounds qb env (NTCon fc n ar args)
      = do Element args' ra <- quoteArgsWithFC src mode defs level bounds qb env args
           pure (Element (applyStackWithFC (Ref fc (TyCon ar) n) args') (QTCon ra))
  quoteNF src mode defs level bounds qb env (NAs fc s n pat)
      = do Element n' rn <- quoteNF src mode defs level bounds qb env n
           Element pat' rp <- quoteNF src mode defs level bounds qb env pat
           pure (Element (As fc s n' pat') (QAs rn rp))
  quoteNF src mode defs level bounds qb env (NDelayed fc r arg)
      = do Element arg' ra <- quoteNF src mode defs level bounds qb env arg
           pure (Element (TDelayed fc r arg') (QDelayed ra))
  quoteNF src mode defs level bounds qb env (NDelay fc r ty arg)
      = do Element arg' ra <- quoteArg src mode defs level bounds qb env (toHolesOnly arg)
           Element ty' rty <- quoteArg src mode defs level bounds qb env (toHolesOnly ty)
           pure (Element (TDelay fc r ty' arg') (QDelay ra rty))
  quoteNF src mode defs level bounds qb env (NForce fc r arg args)
      = do Element args' ra <- quoteArgsWithFC src mode defs level bounds qb env args
           case forcedView arg of
             IsADelay _ _ _ a =>
               do Element a' rarg <- quoteArg src mode defs level bounds qb env a
                  pure (Element (applyStackWithFC a' args') (QForced ra rarg))
             NotADelay notDelay =>
               do Element arg' rarg <- quoteNF src mode defs level bounds qb env arg
                  pure (Element (applyStackWithFC (TForce fc r arg') args') (QForceStuck ra notDelay rarg))
  quoteNF _ _ _ _ _ _ _ (NPrimVal fc c) = pure (Element (PrimVal fc c) QPrimVal)
  quoteNF _ _ _ _ _ _ _ (NErased fc Placeholder) = pure (Element (Erased fc Placeholder) QPlaceholder)
  quoteNF _ _ _ _ _ _ _ (NErased fc Impossible) = pure (Element (Erased fc Impossible) QImpossible)
  quoteNF src mode defs level bounds qb env (NErased fc (Dotted t))
      = do Element t' rt <- quoteNF src mode defs level bounds qb env t
           pure (Element (Erased fc (Dotted t')) (QDotted rt))
  quoteNF _ _ _ _ _ _ _ (NType fc u) = pure (Element (TType fc u) QType)

-- Direct-style depth-bounded read-back for `quoteWithin`: uses an `Int`
-- counter (`limit <= 0` stops on the next stuck application with `Nothing`),
-- with zero `Nat` fuel and zero CPS continuation closures.
mutual
  quoteArgB : {auto c : Ref Ctxt Defs} ->
              {0 bound, free : Scope} ->
              LookupScope -> Int -> Defs -> (level : Int) -> QuoteBounds level bound ->
              Env Term free -> Closure free -> Core (Maybe (Term (bound ++ free)))
  quoteArgB scope limit defs level qb env (MkSharedClosure var _)
      = quoteArgB scope limit defs level qb env var
  quoteArgB scope limit defs level qb env a
      = quoteNFB scope limit defs level qb env !(evalClosureWith scope defs a)

  quoteArgsB : {auto c : Ref Ctxt Defs} ->
               {0 bound, free : Scope} ->
               LookupScope -> Int -> Defs -> (level : Int) -> QuoteBounds level bound ->
               Env Term free -> List (Closure free) -> Core (Maybe (List (Term (bound ++ free))))
  quoteArgsB _ _ _ _ _ _ [] = pure (Just [])
  quoteArgsB scope limit defs level qb env (a :: as)
      = do Just t <- quoteArgB scope limit defs level qb env a
             | Nothing => pure Nothing
           Just ts <- quoteArgsB scope limit defs level qb env as
             | Nothing => pure Nothing
           pure (Just (t :: ts))

  quoteArgsWithFCB : {auto c : Ref Ctxt Defs} ->
                     {0 bound, free : Scope} ->
                     LookupScope -> Int -> Defs -> (level : Int) -> QuoteBounds level bound ->
                     Env Term free -> List (FC, Closure free) -> Core (Maybe (List (FC, Term (bound ++ free))))
  quoteArgsWithFCB _ _ _ _ _ _ [] = pure (Just [])
  quoteArgsWithFCB scope limit defs level qb env ((fc, a) :: as)
      = do Just t <- quoteArgB scope limit defs level qb env a
             | Nothing => pure Nothing
           Just ts <- quoteArgsWithFCB scope limit defs level qb env as
             | Nothing => pure Nothing
           pure (Just ((fc, t) :: ts))

  quoteHeadB : {auto c : Ref Ctxt Defs} ->
               {0 bound, free : Scope} ->
               LookupScope -> Int -> Defs -> (level : Int) -> QuoteBounds level bound ->
               Env Term free -> FC -> NHead free -> Core (Maybe (Term (bound ++ free)))
  quoteHeadB _ _ _ _ qb _ fc (NLocal mrig _ prf) = pure (Just (headLocalQB qb fc mrig prf))
  quoteHeadB _ _ _ _ qb _ fc (NRef rk n) = pure (Just (headRefQB qb fc (nameTypeOf rk) n))
  quoteHeadB scope limit defs level qb env fc (NMeta n i args)
      = do Just args' <- quoteArgsB scope limit defs level qb env args
             | Nothing => pure Nothing
           pure (Just (Meta fc n i args'))

  quotePiB : {auto c : Ref Ctxt Defs} ->
             {0 bound, free : Scope} ->
             LookupScope -> Int -> Defs -> (level : Int) -> QuoteBounds level bound ->
             Env Term free -> PiInfo (Closure free) -> Core (Maybe (PiInfo (Term (bound ++ free))))
  quotePiB _ _ _ _ _ _ Explicit = pure (Just Explicit)
  quotePiB _ _ _ _ _ _ Implicit = pure (Just Implicit)
  quotePiB _ _ _ _ _ _ AutoImplicit = pure (Just AutoImplicit)
  quotePiB scope limit defs level qb env (DefImplicit t)
      = do Just t' <- quoteArgB scope limit defs level qb env t
             | Nothing => pure Nothing
           pure (Just (DefImplicit t'))

  quoteBinderB : {auto c : Ref Ctxt Defs} ->
                 {0 bound, free : Scope} ->
                 LookupScope -> Int -> Defs -> (level : Int) -> QuoteBounds level bound ->
                 Env Term free -> Binder (Closure free) -> Core (Maybe (Binder (Term (bound ++ free))))
  quoteBinderB scope limit defs level qb env (Lam fc r p ty)
      = do Just ty' <- quoteArgB scope limit defs level qb env ty
             | Nothing => pure Nothing
           Just p' <- quotePiB scope limit defs level qb env p
             | Nothing => pure Nothing
           pure (Just (Lam fc r p' ty'))
  quoteBinderB scope limit defs level qb env (Let fc r val ty)
      = do Just val' <- quoteArgB scope limit defs level qb env val
             | Nothing => pure Nothing
           Just ty' <- quoteArgB scope limit defs level qb env ty
             | Nothing => pure Nothing
           pure (Just (Let fc r val' ty'))
  quoteBinderB scope limit defs level qb env (Pi fc r p ty)
      = do Just ty' <- quoteArgB scope limit defs level qb env ty
             | Nothing => pure Nothing
           Just p' <- quotePiB scope limit defs level qb env p
             | Nothing => pure Nothing
           pure (Just (Pi fc r p' ty'))
  quoteBinderB scope limit defs level qb env (PVar fc r p ty)
      = do Just ty' <- quoteArgB scope limit defs level qb env ty
             | Nothing => pure Nothing
           Just p' <- quotePiB scope limit defs level qb env p
             | Nothing => pure Nothing
           pure (Just (PVar fc r p' ty'))
  quoteBinderB scope limit defs level qb env (PLet fc r val ty)
      = do Just val' <- quoteArgB scope limit defs level qb env val
             | Nothing => pure Nothing
           Just ty' <- quoteArgB scope limit defs level qb env ty
             | Nothing => pure Nothing
           pure (Just (PLet fc r val' ty'))
  quoteBinderB scope limit defs level qb env (PVTy fc r ty)
      = do Just ty' <- quoteArgB scope limit defs level qb env ty
             | Nothing => pure Nothing
           pure (Just (PVTy fc r ty'))

  quoteNFB : {auto c : Ref Ctxt Defs} ->
             {0 bound, vars : Scope} ->
             LookupScope -> Int -> Defs -> (level : Int) -> QuoteBounds level bound ->
             Env Term vars -> NF vars -> Core (Maybe (Term (bound ++ vars)))
  quoteNFB scope limit defs level qb env (NBind fc n b sc)
      = do scNF <- applyScopeWith scope defs sc (toClosure defaultOpts env (Ref fc Bound (levelName level)))
           Just sc' <- quoteNFB scope limit defs (level + 1) (pushBound n level qb) env scNF
             | Nothing => pure Nothing
           Just b' <- quoteBinderB scope limit defs level qb env b
             | Nothing => pure Nothing
           pure (Just (Bind fc n b' sc'))
  quoteNFB scope limit defs level qb env (NApp fc f args)
      = do Just f' <- quoteHeadB scope limit defs level qb env fc f
             | Nothing => pure Nothing
           if limit <= 0
              then pure Nothing
              else do Just args' <- quoteArgsWithFCB scope (limit - 1) defs level qb env args
                        | Nothing => pure Nothing
                      pure (Just (applyStackWithFC f' args'))
  quoteNFB scope limit defs level qb env (NDCon fc n t ar args)
      = case literalIn ReadsTerms args of
             Just (m, i) => pure (Just (natTerm fc m i))
             Nothing =>
               do Just args' <- quoteArgsWithFCB scope limit defs level qb env args
                    | Nothing => pure Nothing
                  pure (Just (applyStackWithFC (Ref fc (DataCon t ar) n) args'))
  quoteNFB scope limit defs level qb env (NTCon fc n ar args)
      = do Just args' <- quoteArgsWithFCB scope limit defs level qb env args
             | Nothing => pure Nothing
           pure (Just (applyStackWithFC (Ref fc (TyCon ar) n) args'))
  quoteNFB scope limit defs level qb env (NAs fc s n pat)
      = do Just n' <- quoteNFB scope limit defs level qb env n
             | Nothing => pure Nothing
           Just pat' <- quoteNFB scope limit defs level qb env pat
             | Nothing => pure Nothing
           pure (Just (As fc s n' pat'))
  quoteNFB scope limit defs level qb env (NDelayed fc r arg)
      = do Just arg' <- quoteNFB scope limit defs level qb env arg
             | Nothing => pure Nothing
           pure (Just (TDelayed fc r arg'))
  quoteNFB scope limit defs level qb env (NDelay fc r ty arg)
      = do Just arg' <- quoteArgB scope limit defs level qb env (toHolesOnly arg)
             | Nothing => pure Nothing
           Just ty' <- quoteArgB scope limit defs level qb env (toHolesOnly ty)
             | Nothing => pure Nothing
           pure (Just (TDelay fc r ty' arg'))
  quoteNFB scope limit defs level qb env (NForce fc r arg args)
      = do Just args' <- quoteArgsWithFCB scope limit defs level qb env args
             | Nothing => pure Nothing
           case forcedView arg of
             IsADelay _ _ _ a =>
               do Just a' <- quoteArgB scope limit defs level qb env a
                    | Nothing => pure Nothing
                  pure (Just (applyStackWithFC a' args'))
             NotADelay _ =>
               do Just arg' <- quoteNFB scope limit defs level qb env arg
                    | Nothing => pure Nothing
                  pure (Just (applyStackWithFC (TForce fc r arg') args'))
  quoteNFB _ _ _ _ _ _ (NPrimVal fc c) = pure (Just (PrimVal fc c))
  quoteNFB _ _ _ _ _ _ (NErased fc Placeholder) = pure (Just (Erased fc Placeholder))
  quoteNFB _ _ _ _ _ _ (NErased fc Impossible) = pure (Just (Erased fc Impossible))
  quoteNFB scope limit defs level qb env (NErased fc (Dotted t))
      = do Just t' <- quoteNFB scope limit defs level qb env t
             | Nothing => pure Nothing
           pure (Just (Erased fc (Dotted t')))
  quoteNFB _ _ _ _ _ _ (NType fc u) = pure (Just (TType fc u))

||| A value read back at a source, as `quote` reads it, under the binders a
||| walk of a value has crossed (`bounds`, the next one binding at `level`;
||| none, at level 0, for a value read back whole), with the read-back it
||| took.
export
readBackRun : {auto c : Ref Ctxt Defs} ->
              {0 bound, vars : Scope} -> (defs : Defs) -> (src : Source) -> (level : Int) -> (bounds : Bounds bound) ->
              (env : Env Term vars) -> (nf : NF vars) ->
              Core (Subset (Term (bound ++ vars)) (ReadsBack src defs ReadsTerms level bounds env nf))
readBackRun defs src level bounds env nf
    = quoteNF src ReadsTerms defs level bounds (parseBounds level bounds) env nf

export
Quote NF where
  quote defs env tm
      = (.fst) <$> quoteNF (Live ReturnsEvery) ReadsTerms defs 0 None (emptyQuoteBounds 0) env tm
  quoteCleared defs env tm
      = (.fst) <$> quoteNF (Live ReturnsReducing) ReadsTerms defs 0 None (emptyQuoteBounds 0) env tm
  quoteLHS defs env tm
      = (.fst) <$> quoteNF (Live ReturnsEvery) (ReadsPatterns True) defs 0 None (emptyQuoteBounds 0) env tm
  quoteWithin limit defs env tm
      = maybe TooDeep WithinDepth <$> quoteNFB ReturnsEvery (cast limit) defs 0 (emptyQuoteBounds 0) env tm
  quoteWithinCleared limit defs env tm
      = maybe TooDeep WithinDepth <$> quoteNFB ReturnsReducing (cast limit) defs 0 (emptyQuoteBounds 0) env tm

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
         Element p' _ <- quotePi (Live ReturnsReducing) ReadsTerms defs level bounds qb env p
         pure (AbstractsPi fc x pfc c p' sc')
abstractedFrom _ _ _ _ _ _ (NErased {}) = pure Unabstracted
abstractedFrom Z defs level bounds qb env v@(NBind _ _ (Let {}) _)
    = do Element t _ <- quoteNF (Live ReturnsReducing) ReadsTerms defs level bounds qb env v
         pure (abstractedIn Z t)
abstractedFrom Z _ _ _ _ _ _ = pure Unabstracted
abstractedFrom n defs level bounds qb env v
    = do Element t _ <- quoteNF (Live ReturnsReducing) ReadsTerms defs level bounds qb env v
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
