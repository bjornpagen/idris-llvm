-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.Normalise

import public Core.Normalise.Convert
import public Core.Normalise.Eval
import public Core.Normalise.Quote

import Core.Context.Log
import Core.Env
import Core.CompileExpr
import Core.Name.Naturals
import Core.Normalise.Run
import Core.Value

import Libraries.Data.List.SizeOf

%default covering

------------------------------------------------------------------------------
-- First-order glued values (zero closure allocation)
------------------------------------------------------------------------------

||| A pair of a term and its normal form, represented as a closed first-order
||| ADT so constructing a glued value allocates one flat cell with zero
||| `Core` thunk closures and zero duplicated captures. The constructor itself
||| carries whether it was built from a term (`isFromTerm`).
public export
data Glued : Scoped where
  GlueTerm       : Env Term vars -> Term vars -> Glued vars
  GlueTail       : {0 pref, tail : Scope} -> (0 same : pref ++ tail = vars) ->
                   (shift : SizeOf pref) -> Env Term vars -> Term tail -> Glued vars
  GlueClosed     : Env Term vars -> ClosedTerm -> Glued vars
  GlueClosedWith : Env Term vars -> List (Term vars) -> ClosedTerm -> Glued vars
  GlueType       : FC -> Name -> Glued vars
  GlueErased     : FC -> Glued vars
  GlueNF         : Defs -> Env Term vars -> NF vars -> Glued vars
  GlueClosure    : Defs -> Env Term vars -> Closure vars -> Glued vars

useVarsClosed : {0 vs : Scope} -> List (Term vs) -> Term vs -> Term vs
useVarsClosed [] sc = sc
useVarsClosed (a :: as) (Bind bfc n (Pi loc q _ ty) sc)
    = Bind bfc n (Let loc q a ty) (useVarsClosed (map weaken as) sc)
useVarsClosed as (Bind bfc n (Let loc q v ty) sc)
    = Bind bfc n (Let loc q v ty) (useVarsClosed (map weaken as) sc)
useVarsClosed _ sc = sc

export
isFromTerm : Glued vars -> Bool
isFromTerm (GlueNF {}) = False
isFromTerm (GlueClosure {}) = False
isFromTerm _ = True

export
getTerm : {auto c : Ref Ctxt Defs} -> {0 vars : Scope} -> Glued vars -> Core (Term vars)
getTerm (GlueTerm _ tm) = pure tm
getTerm (GlueTail same shift _ tm) = pure (rewrite sym same in weakenNs shift tm)
getTerm (GlueClosed _ tm) = pure (embed tm)
getTerm (GlueClosedWith _ args tm) = pure (useVarsClosed args (embed tm))
getTerm (GlueType loc u) = pure (TType loc u)
getTerm (GlueErased loc) = pure (Erased loc Placeholder)
getTerm (GlueNF defs env nf) = quoteCleared defs env nf
getTerm (GlueClosure defs env clos) = quoteCleared defs env clos

export
getNF : {auto c : Ref Ctxt Defs} -> {0 vars : Scope} -> Glued vars -> Core (NF vars)
getNF (GlueTerm env tm) = do defs <- get Ctxt; nf defs env tm
getNF (GlueTail same shift env tm) = do defs <- get Ctxt; nfTail defs same shift env tm
getNF (GlueClosed env tm) = do defs <- get Ctxt; nfClosed defs env tm
getNF (GlueClosedWith env args tm) = do defs <- get Ctxt; nfClosedWith defs env args tm
getNF (GlueType loc u) = pure (NType loc u)
getNF (GlueErased loc) = pure (NErased loc Placeholder)
getNF (GlueNF _ _ nf) = pure nf
getNF (GlueClosure defs _ clos) = evalClosure defs clos

export
gnf : {0 vars : Scope} -> Env Term vars -> Term vars -> Glued vars
gnf = GlueTerm

||| A binder's unweakened term in a defining tail scope `tail` (`pref ++ tail = vars`),
||| evaluated directly in `env` via `Outer.Tail` without copying its AST;
||| `weakenNs` runs only if `getTerm` is forced.
export
gnfTail : {0 pref, tail, vars : Scope} ->
          (0 same : pref ++ tail = vars) ->
          (shift : SizeOf pref) ->
          Env Term vars -> Term tail -> Glued vars
gnfTail = GlueTail

||| A glued closed term in an outer scope: `getNF` evaluates the closed term
||| directly (`nfClosed`) and `embed` copies the AST only if `getTerm` is forced.
export
gnfClosed : {0 vars : Scope} -> Env Term vars -> ClosedTerm -> Glued vars
gnfClosed = GlueClosed

||| A glued closed type with leading `Pi` binders instantiated to `args`:
||| `getNF` runs `nfClosedWith` without copying `tm`, and `embed` + `useVarsClosed`
||| run only if `getTerm` is forced.
export
gnfClosedWith : {0 vars : Scope} ->
                Env Term vars -> List (Term vars) -> ClosedTerm -> Glued vars
gnfClosedWith env [] tm = GlueClosed env tm
gnfClosedWith env args tm = GlueClosedWith env args tm

export
gType : FC -> Name -> Glued vars
gType = GlueType

export
gErased : FC -> Glued vars
gErased = GlueErased

export
glueBack : {0 vars : Scope} ->
           Defs -> Env Term vars -> NF vars -> Glued vars
glueBack = GlueNF

export
glueClosure : {0 vars : Scope} ->
              Defs -> Env Term vars -> Closure vars -> Glued vars
glueClosure = GlueClosure

export
normalise : {auto c : Ref Ctxt Defs} ->
            {0 free : Scope} ->
            Defs -> Env Term free -> Term free -> Core (Term free)
normalise defs env tm = quote defs env !(nf defs env tm)

export
normaliseOpts : {auto c : Ref Ctxt Defs} ->
                {0 free : Scope} ->
                Evaluation -> Defs -> Env Term free -> Term free -> Core (Term free)
normaliseOpts opts defs env tm
    = quote defs env !(nfOpts opts defs env tm)

export
normaliseHoles : {auto c : Ref Ctxt Defs} ->
                 {0 free : Scope} ->
                 Defs -> Env Term free -> Term free -> Core (Term free)
normaliseHoles defs env tm
    = quote defs env !(nfOpts withHoles defs env tm)

||| The normal form, its stuck applications followed at most `limit` deep,
||| or `TooDeep`, where the caller keeps the term another way: the limit
||| decides only a stored term's form.
export
tryNormaliseSizeLimit : {auto c : Ref Ctxt Defs} ->
                     {0 free : Scope} ->
                     Defs -> Nat ->
                     Env Term free -> Term free -> Core (Quoted free)
tryNormaliseSizeLimit defs limit env tm
    = do tm' <- nf defs env tm
         quoteWithin limit defs env tm'

-- The size limit here is the depth of stuck applications. If it gets past
-- that size, return the original
export
normaliseSizeLimit : {auto c : Ref Ctxt Defs} ->
                     {0 free : Scope} ->
                     Defs -> Nat ->
                     Env Term free -> Term free -> Core (Term free)
normaliseSizeLimit defs limit env tm
    = case !(tryNormaliseSizeLimit defs limit env tm) of
           WithinDepth tm' => pure tm'
           TooDeep => pure tm

export
normaliseArgHoles : {auto c : Ref Ctxt Defs} ->
                    {0 free : Scope} ->
                    Defs -> Env Term free -> Term free -> Core (Term free)
normaliseArgHoles defs env tm
    = quote defs env !(nfOpts withArgHoles defs env tm)

-- Normalise, but without normalising the types of binders. Dealing with
-- binders is the slow part of normalisation so whenever we can avoid it, it's
-- a big win
export
normaliseScope : {auto c : Ref Ctxt Defs} ->
                 {0 free : Scope} ->
                 Defs -> Env Term free -> Term free -> Core (Term free)
normaliseScope defs env (Bind fc n b sc)
    = pure $ Bind fc n b !(normaliseScope defs (b :: env) sc)
normaliseScope defs env tm = normalise defs env tm

export
etaContract : {auto _ : Ref Ctxt Defs} ->
              {vars : _} -> Term vars -> Core (Term vars)
etaContract tm = do
  defs <- get Ctxt
  logTerm "eval.eta" 5 "Attempting to eta contract subterms of" tm
  -- The normal form is only shown, so it is computed only where it is.
  when !(logging "eval.eta" 5) $
    do nf <- normalise defs (mkEnv EmptyFC _) tm
       logTerm "eval.eta" 5 "Evaluated to" nf
  res <- mapTermM act tm
  logTerm "eval.eta" 5 "Result of eta-contraction" res
  pure res

   where

    act : {vars : _} -> Term vars -> Core (Term vars)
    act tm = do
      logTerm "eval.eta" 10 "  Considering" tm
      case tm of
        (Bind _ x (Lam {}) (App _ fn (Local _ _ Z _))) => do
          logTerm "eval.eta" 10 "  Shrinking candidate" fn
          let shrunk = shrink fn (Drop Refl)
          case shrunk of
            Nothing => do
              log "eval.eta" 10 "  Failure!"
              pure tm
            Just tm' => do
              logTerm "eval.eta" 10 "  Success!" tm'
              pure tm'
        _ => pure tm

getValArity : {auto c : Ref Ctxt Defs} -> {0 vars : Scope} -> Defs -> Env Term vars -> NF vars -> Core Nat
getValArity defs env (NBind fc x (Pi {}) sc)
    = pure (S !(getValArity defs env !(applyScope defs sc (toClosure defaultOpts env (Erased fc Placeholder)))))
getValArity defs env val = pure 0

export
getArity : {auto c : Ref Ctxt Defs} ->
           {0 vars : Scope} ->
           Defs -> Env Term vars -> Term vars -> Core Nat
getArity defs env tm = getValArity defs env !(nf defs env tm)

-- Log message with a value, translating back to human readable names first
export
logNF : {vars : _} ->
        {auto c : Ref Ctxt Defs} ->
        LogTopic -> Nat -> Lazy String -> Env Term vars -> NF vars -> Core ()
logNF s n msg env tmnf
    = when !(logging s n) $
        do defs <- get Ctxt
           tm <- quote defs env tmnf
           tm' <- toFullNames tm
           logString s.topic n (msg ++ ": " ++ show tm')

-- Log message with a term, reducing holes and translating back to human
-- readable names first
logTermNF' : {vars : _} ->
             {auto c : Ref Ctxt Defs} ->
             LogTopic ->
             Nat -> Lazy String -> Env Term vars -> Term vars -> Core ()
logTermNF' s n msg env tm
    = do defs <- get Ctxt
         tmnf <- normaliseHoles defs env tm
         tm' <- toFullNames tmnf
         logString s.topic n (msg ++ ": " ++ show tm')

export
logTermNF : {vars : _} ->
            {auto c : Ref Ctxt Defs} ->
            LogTopic ->
            Nat -> Lazy String -> Env Term vars -> Term vars -> Core ()
logTermNF s n msg env tm
    = when !(logging s n) $ logTermNF' s n msg env tm

export
logGlue : {vars : _} ->
          {auto c : Ref Ctxt Defs} ->
          LogTopic ->
          Nat -> Lazy String -> Glued vars -> Core ()
logGlue s n msg gtm
    = when !(logging s n) $
        do defs <- get Ctxt
           tm <- getTerm gtm
           tm' <- toFullNames tm
           logString s.topic n (msg ++ ": " ++ show tm')

export
logGlueNF : {vars : _} ->
            {auto c : Ref Ctxt Defs} ->
            LogTopic ->
            Nat -> Lazy String -> Env Term vars -> Glued vars -> Core ()
logGlueNF s n msg env gtm
    = when !(logging s n) $
        do defs <- get Ctxt
           tm <- getTerm gtm
           tmnf <- normaliseHoles defs env tm
           tm' <- toFullNames tmnf
           logString s.topic n (msg ++ ": " ++ show tm')

export
logEnv : {vars : _} ->
         {auto c : Ref Ctxt Defs} ->
         LogTopic ->
         Nat -> String -> Env Term vars -> Core ()
logEnv s n msg env
    = when !(logging s n) $
        do logString s.topic n msg
           dumpEnv env

  where

    dumpEnv : {vs : Scope} -> Env Term vs -> Core ()
    dumpEnv [] = pure ()
    dumpEnv {vs = x :: _} (Let _ c val ty :: bs)
        = do logTermNF' s n (msg ++ ": let " ++ show x) bs val
             logTermNF' s n (msg ++ ":" ++ show c ++ " " ++ show x) bs ty
             dumpEnv bs
    dumpEnv {vs = x :: _} (b :: bs)
        = do logTermNF' s n (msg ++ ":" ++ show (multiplicity b) ++ " " ++
                           show (piInfo b) ++ " " ++
                           show x) bs (binderType b)
             dumpEnv bs
replace' : {auto c : Ref Ctxt Defs} ->
           {0 vars : Scope} ->
           Int -> Defs -> Env Term vars ->
           (lhs : NF vars) -> (parg : Term vars) -> (exp : NF vars) ->
           Core (Term vars)
replace' tmpi defs env lhs parg tm
    = if !(convert defs env lhs tm)
         then pure parg
         else repSub tm
  where
    -- A held count holds a value converting with `lhs` only where `lhs`
    -- can convert with a constructor's value. An application, a type
    -- constructor's value, a constant or a type converts with none, so
    -- the held count holds no occurrence of it and reads back whole, at
    -- once (`FieldView`); against any other `lhs` it is taken apart.
    repArg : (Closure vars) -> Core (Term vars)
    repArg c = case (fieldView c, lhs) of
      (HeldField _, NApp {}) => readBack
      (HeldField _, NTCon {}) => readBack
      (HeldField _, NPrimVal {}) => readBack
      (HeldField _, NType {}) => readBack
      _ => replace' tmpi defs env lhs parg !(evalClosure defs c)
      where
        readBack : Core (Term vars)
        readBack = quoteCleared defs env !(evalClosure defs c)

    repSub : NF vars -> Core (Term vars)
    repSub (NBind fc x b scfn)
        = do b' <- traverse (\c => repSub !(evalClosure defs c)) b
             let x' = MN (known Ktmp) tmpi
             sc' <- replace' (tmpi + 1) defs env lhs parg
                             !(applyScope defs scfn (toClosure defaultOpts env (Ref fc Bound x')))
             pure (Bind fc x b' (refsToLocals (Add x x' None) sc'))
    repSub (NApp fc hd [])
        = quoteCleared defs env (NApp fc hd [])
    repSub (NApp fc hd args)
        = do args' <- traverse (traversePair repArg) args
             pure $ applyStackWithFC
                        !(replace' tmpi defs env lhs parg (NApp fc hd []))
                        args'
    repSub (NDCon fc n t a args)
        = do args' <- traverse (traversePair repArg) args
             pure $ applyStackWithFC
                        !(quoteCleared defs env (NDCon fc n t a []))
                        args'
    repSub (NTCon fc n a args)
        = do args' <- traverse (traversePair repArg) args
             pure $ applyStackWithFC
                        !(quoteCleared defs env (NTCon fc n a []))
                        args'
    repSub (NAs fc s a p)
        = do a' <- repSub a
             p' <- repSub p
             pure (As fc s a' p')
    repSub (NDelayed fc r tm)
        = do tm' <- repSub tm
             pure (TDelayed fc r tm')
    repSub (NDelay fc r ty tm)
        = do ty' <- replace' tmpi defs env lhs parg !(evalClosure defs ty)
             tm' <- replace' tmpi defs env lhs parg !(evalClosure defs tm)
             pure (TDelay fc r ty' tm')
    repSub (NForce fc r tm args)
        = do args' <- traverse (traversePair repArg) args
             tm' <- repSub tm
             pure $ applyStackWithFC (TForce fc r tm') args'
    repSub (NErased fc (Dotted t))
        = do t' <- repSub t
             pure (Erased fc (Dotted t'))
    repSub tm = quoteCleared defs env tm

export
replace : {auto c : Ref Ctxt Defs} ->
          {0 vars : Scope} ->
          Defs -> Env Term vars ->
          (orig : NF vars) -> (new : Term vars) -> (tm : NF vars) ->
          Core (Term vars)
replace = replace' 0

-- If the term is an application of a primitive conversion (fromInteger etc)
-- and it's applied to a constant, fully normalise the term. The conversion
-- runs only the primitives every backend computes alike (sharedOp): any
-- other primitive it applies, such as the integer a String reads as in a
-- FromString implementation, is the backend's to compute, and stays applied.
-- A pattern (all) is matched against the constant, so there a literal
-- whose conversion needs another primitive is an error: the call left in it
-- would be unmatchable, and an unmatchable pattern matches anything; and it
-- is read back as the constructors a case tree matches on, a closed natural
-- among them, never as the literal a term reads one back as.
-- In an expression the conversion is folded only to a value, a term that
-- applies no function, a closed natural's literal (`CaseTree.natTerm`) being a
-- value: one stuck on what elaboration has not solved yet (a
-- Fin's bound, at `[<2]` in a lambda whose array's shape is still a hole)
-- would put the conversion's own body in the caller, the erased proofs of
-- its where block among them, so the call stays as written.
-- The functions a term applies to an `Integer` constant, the heads a
-- closed natural's literal reads back under (`CaseTree.natTerm`).
literalHeads : Term ws -> List Name
literalHeads (App _ (Ref _ Func n) (PrimVal _ (BI _))) = [n]
literalHeads (Meta _ _ _ args) = concatMap literalHeads args
literalHeads (Bind _ _ b sc) = concatMap literalHeads b ++ literalHeads sc
literalHeads (App _ f a) = literalHeads f ++ literalHeads a
literalHeads (As _ _ a p) = literalHeads a ++ literalHeads p
literalHeads (TDelayed _ _ t) = literalHeads t
literalHeads (TDelay _ _ ty t) = literalHeads ty ++ literalHeads t
literalHeads (TForce _ _ t) = literalHeads t
literalHeads (Erased _ (Dotted t)) = literalHeads t
literalHeads _ = []

||| The makers of closed naturals the literals in terms name (`CaseTree.natTerm`):
||| each function a term applies to an `Integer` constant whose entry is
||| flagged as making the natural of an `Integer`, with the constructors
||| its flag names, read at its entry once.
export
literalMakers : {auto c : Ref Ctxt Defs} -> Defs -> Term vs -> Core (List NaturalMaker)
literalMakers defs tm = makers (literalHeads tm)
  where
    makers : List Name -> Core (List NaturalMaker)
    makers [] = pure []
    makers (n :: ns) = do
      rest <- makers ns
      Just d <- lookupCtxtExact n (gamma defs)
        | Nothing => pure rest
      pure (case naturalOf (flags d) of
              Just (OfInteger ** NaturalOf zero succ) => MkNaturalMaker n zero succ :: rest
              _ => rest)

-- The maker of a term that is a closed natural's literal, read at the
-- maker's own entry: a function applied to an `Integer` constant whose
-- entry is flagged as making the natural of an `Integer`.
literalMakerIn : Defs -> Term vs -> Core (Maybe NaturalMaker)
literalMakerIn defs (App _ (Ref _ Func n) (PrimVal _ (BI _)))
    = do Just d <- lookupCtxtExact n (gamma defs)
           | Nothing => pure Nothing
         pure (case naturalOf (flags d) of
                 Just (OfInteger ** NaturalOf zero succ) => Just (MkNaturalMaker n zero succ)
                 _ => Nothing)
literalMakerIn defs t = pure Nothing

||| A term as a reader of its constructors reads it (`presentNatural`): a
||| closed natural's literal as its outermost constructor, its maker read
||| at its own entry.
export
presentedTerm : Defs -> Term vs -> Core (Term vs)
presentedTerm defs t = case !(literalMakerIn defs t) of
  Just m => pure (presentNatural [m] t)
  Nothing => pure t

||| A term as a reader comparing it with others reads it, where it is a
||| closed natural's literal: its maker, read at its own entry, and its
||| count (`Run.literalCount`).
export
literalCountIn : Defs -> Term vs -> Core (Maybe (NaturalMaker, Integer))
literalCountIn defs t = case !(literalMakerIn defs t) of
  Just m => pure ((\i => (m, i)) <$> literalCount [m] t)
  Nothing => pure Nothing

||| Whether a type is a natural: its two constructors carry the flags its
||| declaration was given by its shape, a zero and a successor of the type
||| itself, in either order (`ConType ZERO` and `SUCC`, the shape
||| `%builtin Natural` checks). A natural has exactly two constructors, so
||| the test reads two entries, whatever the type.
export
naturalType : {auto c : Ref Ctxt Defs} -> GlobalDef -> Core Bool
naturalType gdef
    = do let TCon _ _ _ _ _ (Just [one, other]) _ = definition gdef
               | _ => pure False
         defs <- get Ctxt
         pure (flagged !(lookupCtxtExact one (gamma defs))
                 && flagged !(lookupCtxtExact other (gamma defs)))
  where
    natural : DefFlag -> Bool
    natural (ConType ZERO) = True
    natural (ConType SUCC) = True
    natural _ = False

    flagged : Maybe GlobalDef -> Bool
    flagged (Just con) = any natural con.flags
    flagged Nothing = False

||| What a literal's value reads back as, from its type's normal form:
||| written as the literal is, in as many symbols as its digits at every
||| magnitude (a primitive type's constants); its count, where its type is
||| a natural (`naturalType`) and the evaluator holds the literal's value by
||| its count, which its value shows (`countedOf`); or built by its type's
||| conversion, which grows with the magnitude (a `Fin`'s successors).
public export
data LiteralForm = AsWritten | AsCount | Built

||| A literal's form, read off its type's normal form.
export
literalFormOf : {auto c : Ref Ctxt Defs} -> NF vs -> Core LiteralForm
literalFormOf (NPrimVal _ (PrT _)) = pure AsWritten
literalFormOf (NTCon _ tn _ _)
    = do defs <- get Ctxt
         Just gdef <- lookupCtxtExact tn (gamma defs)
           | Nothing => pure Built
         pure (if !(naturalType gdef) then AsCount else Built)
literalFormOf _ = pure Built

||| Where a literal is read: on a left-hand side, where it is the
||| constructors it matches (reduced with every definition, read back as a
||| pattern), or in a term, at its form (`literalFormOf` of the type the
||| literal's conversion is applied to).
public export
data LiteralSite = OnLeftHandSide | InTerm

export
normalisePrims : {auto c : Ref Ctxt Defs} -> {0 vs : Scope} ->
                 -- where the literal is read
                 LiteralSite ->
                 -- view to check whether an argument is a constant
                 (arg -> Maybe Constant) ->
                 -- list of primitives
                 List Name ->
                 -- view of the potential redex
                 (n : Name) ->          -- function name
                 (args : List arg) ->   -- arguments from inside out (arg1, ..., argk)
                 -- actual term to evaluate if needed
                 (tm : Term vs) ->      -- original term (n arg1 ... argk)
                 Env Term vs ->         -- evaluation environment
                 -- output only evaluated if primitive
                 Core (Maybe (Term vs))
normalisePrims site viewConstant prims n args tm env
   = do let True = isPrimName prims !(getFullName n) -- is a primitive
              | _ => pure Nothing
        let (mc :: _) = reverse args -- with at least one argument
              | _ => pure Nothing
        let (Just _) = viewConstant mc -- that is a constant
              | _ => pure Nothing
        -- A literal is its one form where its type writes its values as the
        -- literal is, at every magnitude, and on a left-hand side, whose
        -- literals are the constructors it matches; one its type's
        -- conversion builds keeps its conversion, at every magnitude, so
        -- its cost never grows with the literal.
        form <- formAt site
        let all = onLeftHandSide site
        defs <- get Ctxt
        let opts = if all then withAll else defaultOpts
        v <- nfOpts ({ running := RunsSharedPrimitives } opts) defs env tm
        AsWritten <- pure (heldAs form v)
          | _ => pure Nothing
        tm' <- readBack all defs v
        when all $
          do full <- readBack all defs !(nfOpts opts defs env tm)
             when (full /= tm') $
               throw (GenericMsg (getLoc tm)
                        ("Can't match on a literal whose value depends on the backend: "
                         ++ "its conversion applies a primitive other than Integer's "
                         ++ "arithmetic or a cast from Integer"))
        makers <- literalMakers defs tm'
        pure (if all || not (appliesFunction makers tm') then Just tm' else Nothing)
  where
    -- A term's literal takes its form from the type its conversion is
    -- applied to, the conversion's first argument, as the term holds it:
    -- the type the literal's elaboration solved, which the application's
    -- own result type may not yet show.
    formAt : LiteralSite -> Core LiteralForm
    formAt OnLeftHandSide = pure AsWritten
    formAt InTerm = case getFnArgs tm of
      (_, ty :: _ :: _) => do defs <- get Ctxt
                              literalFormOf !(nf defs env ty)
      _ => pure Built

    -- A natural's literal is its count only where the evaluator holds its
    -- value by its count, as its value, taken to its head, shows: a held
    -- count costs its digits to read back, where a natural the evaluator
    -- builds a successor at a time would cost its magnitude. The head is
    -- all that is evaluated, so the test costs nothing that grows with
    -- the literal.
    heldAs : LiteralForm -> NF vs -> LiteralForm
    heldAs AsCount v = maybe Built (const AsWritten) (countedOf v)
    heldAs form _ = form

    -- Upstream's reading of a left-hand side: reduced with every
    -- definition, read back as a pattern, and checked to match only what
    -- every backend computes alike.
    onLeftHandSide : LiteralSite -> Bool
    onLeftHandSide OnLeftHandSide = True
    onLeftHandSide InTerm = False

    -- A normal form read back as a pattern, or as a term.
    readBack : Bool -> Defs -> NF vs -> Core (Term vs)
    readBack True defs nf = quoteLHS defs env nf
    readBack False defs nf = quote defs env nf

    -- Whether a term applies a function anywhere: a reference to a
    -- definition that is neither a constructor nor a type, nor one of the
    -- functions that make a closed natural's literal (`makers`), whose
    -- application to the count is the natural's value.
    appliesFunction : List NaturalMaker -> Term ws -> Bool
    appliesFunction makers (App _ (Ref _ Func n) (PrimVal _ (BI _))) = isNothing (makerNamed makers n)
    appliesFunction makers (Ref _ Func _) = True
    appliesFunction makers (Meta _ _ _ args) = any (appliesFunction makers) args
    appliesFunction makers (Bind _ _ b sc) = any (appliesFunction makers) b || appliesFunction makers sc
    appliesFunction makers (App _ f a) = appliesFunction makers f || appliesFunction makers a
    appliesFunction makers (As _ _ a p) = appliesFunction makers a || appliesFunction makers p
    appliesFunction makers (TDelayed _ _ t) = appliesFunction makers t
    appliesFunction makers (TDelay _ _ ty t) = appliesFunction makers ty || appliesFunction makers t
    appliesFunction makers (TForce _ _ t) = appliesFunction makers t
    appliesFunction makers (Erased _ (Dotted t)) = appliesFunction makers t
    appliesFunction makers _ = False

||| A checked term with each literal whose type its elaboration did not yet
||| know (an unknown then, solved since) normalised as elaboration
||| normalises one whose type it knew (`normalisePrims`), where its type
||| writes its values as the literal is (`AsWritten`): so a closed natural
||| is one term, its count, whether its type was known where it was
||| written or learned after.
export
settleLiterals : {auto c : Ref Ctxt Defs} -> {0 vs : Scope} -> List Name -> Env Term vs -> Term vs -> Core (Term vs)
settleLiterals prims env (Bind fc x b sc)
    = do b' <- traverse (settleLiterals prims env) b
         pure (Bind fc x b' !(settleLiterals prims (b' :: env) sc))
settleLiterals prims env tm@(App _ _ _)
    = do let (f, args) = spine [] tm
         Nothing <- settled f (map snd args)
           | Just v => pure v
         pure (applyStackWithFC !(settleLiterals prims env f) !(traverse settleArg args))
  where
    -- An application's head and its arguments, each with its own location,
    -- read in one walk down the spine, so each application is visited once.
    spine : List (FC, Term vs) -> Term vs -> (Term vs, List (FC, Term vs))
    spine acc (App fc g a) = spine ((fc, a) :: acc) g
    spine acc t = (t, acc)

    settleArg : (FC, Term vs) -> Core (FC, Term vs)
    settleArg (fc, a) = map (MkPair fc) (settleLiterals prims env a)

    constantOf : Term vs -> Maybe Constant
    constantOf (PrimVal _ c) = Just c
    constantOf _ = Nothing

    -- A conversion (`fromInteger`, `fromString`, ...) applied to its type,
    -- its implementation and a constant, at a type that writes its values
    -- as the literal is.
    settled : Term vs -> List (Term vs) -> Core (Maybe (Term vs))
    settled (Ref _ Func n) args@(_ :: _ :: _) = normalisePrims InTerm constantOf prims n args tm env
    settled _ _ = pure Nothing
settleLiterals prims env (As fc s a p) = pure (As fc s !(settleLiterals prims env a) !(settleLiterals prims env p))
settleLiterals prims env (TDelayed fc r t) = pure (TDelayed fc r !(settleLiterals prims env t))
settleLiterals prims env (TDelay fc r ty t) = pure (TDelay fc r !(settleLiterals prims env ty) !(settleLiterals prims env t))
settleLiterals prims env (TForce fc r t) = pure (TForce fc r !(settleLiterals prims env t))
settleLiterals prims env tm = pure tm
