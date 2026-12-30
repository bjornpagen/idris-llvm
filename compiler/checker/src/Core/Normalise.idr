-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.Normalise

import public Core.Normalise.Convert
import public Core.Normalise.Eval
import public Core.Normalise.Quote

import Core.Case.CaseTree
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
  ||| A binder's term in its defining tail scope, evaluated there and copied
  ||| (`weakenNs`) only if its term is asked for.
  GlueTail       : {0 pref, tail : Scope} -> (0 same : pref ++ tail = vars) ->
                   (shift : SizeOf pref) -> Env Term vars -> Term tail -> Glued vars
  ||| A closed type, its leading `Pi`s instantiated to arguments, evaluated
  ||| closed and copied (`embed`) only if its term is asked for.
  GlueClosed     : Env Term vars -> List (Term vars) -> ClosedTerm -> Glued vars
  GlueType       : FC -> Name -> Glued vars
  GlueErased     : FC -> Glued vars
  GlueNF         : Env Term vars -> NF vars -> Glued vars
  GlueClosure    : Env Term vars -> Closure vars -> Glued vars
  -- A final argument checked before the application result. Only a lambda
  -- with exactly that result can carry its eventual rigid head to the body.
  GlueContinuation : Name -> NF vars -> Env Term vars -> Closure vars -> Glued vars
  GlueResult       : Name -> Env Term vars -> Term vars -> Glued vars

||| Each argument crosses the preceding binders once, at its Pi.
||| A let adds a binder without consuming an argument.
||| Any `Local` marked `Just False` that refers to a `Pi` converted to a `Let`
||| is updated to `Just True` so `outerLetTail`, `localBlocker`, and `Convert`
||| never treat the newly-defined variable as rigid.
export
useVarsClosed : {0 vs : Scope} -> List (Term vs) -> ClosedTerm -> Term vs
useVarsClosed = go zero []
  where
    markLets : {0 ws : Scope} -> List Bool -> Term ws -> Term ws
    markLets marks tm
        = if not (any id marks)
             then tm
             else case mapTermOpt step tm of
                       Just tm' => tm'
                       Nothing => tm
      where
        isConverted : Nat -> List Bool -> Bool
        isConverted Z (b :: _) = b
        isConverted (S k) (_ :: bs) = isConverted k bs
        isConverted _ [] = False

        step : {0 ext : Scope} -> SizeOf ext -> Term (ext ++ ws) -> Maybe (Term (ext ++ ws))
        step ext (Local fc (Just False) idx p)
            = let depth = size ext in
              if idx >= depth && isConverted (minus idx depth) marks
                 then Just (Local fc (Just True) idx p)
                 else Nothing
        step _ _ = Nothing

    go : {0 bound : Scope} -> SizeOf bound -> List Bool -> List (Term vs) -> Term bound -> Term (bound ++ vs)
    go sz marks (a :: as) (Bind fc x (Pi loc q _ ty) sc)
        = Bind fc x (Let loc q (weakenNs sz a) (markLets marks (embed ty)))
                    (go (suc sz) (True :: marks) as sc)
    go sz marks args@(_ :: _) (Bind fc x b@(Let {}) sc)
        = Bind fc x (map (markLets marks) (scopeBinder RenEmbed b))
                    (go (suc sz) (False :: marks) args sc)
    go sz marks _ tm = markLets marks (embed tm)

export
isFromTerm : Glued vars -> Bool
isFromTerm (GlueTerm {}) = True
isFromTerm (GlueType {}) = True
isFromTerm (GlueErased {}) = True
isFromTerm (GlueResult {}) = True
isFromTerm _ = False

export
getTerm : {auto c : Ref Ctxt Defs} -> {0 vars : Scope} -> Glued vars -> Core (Term vars)
getTerm (GlueTerm _ tm) = pure tm
getTerm (GlueTail same shift _ tm) = pure (rewrite sym same in weakenNs shift tm)
getTerm (GlueClosed _ args tm) = pure (useVarsClosed args tm)
getTerm (GlueType loc u) = pure (TType loc u)
getTerm (GlueErased loc) = pure (Erased loc Placeholder)
getTerm (GlueNF env nf) = do defs <- get Ctxt; quoteType defs env nf
getTerm (GlueClosure env clos) = do defs <- get Ctxt; quoteType defs env clos
getTerm (GlueContinuation _ _ env clos) = getTerm (GlueClosure env clos)
getTerm (GlueResult _ _ tm) = pure tm

export
getNF : {auto c : Ref Ctxt Defs} -> {0 vars : Scope} -> Glued vars -> Core (NF vars)
getNF (GlueTerm env tm) = do defs <- get Ctxt; nf defs env tm
getNF (GlueTail same shift env tm) = do defs <- get Ctxt; nfTail defs same shift env tm
getNF (GlueClosed env args tm) = do defs <- get Ctxt; nfClosedWith defs env args tm
getNF (GlueType loc u) = pure (NType loc u)
getNF (GlueErased loc) = pure (NErased loc Placeholder)
getNF (GlueNF _ nf) = pure nf
getNF (GlueClosure _ clos) = do defs <- get Ctxt; evalClosure defs clos
getNF (GlueContinuation _ _ env clos) = getNF (GlueClosure env clos)
getNF (GlueResult _ env tm) = getNF (GlueTerm env tm)

export
gnf : {0 vars : Scope} -> Env Term vars -> Term vars -> Glued vars
gnf = GlueTerm

||| The type of a local, kept in the scope its binder is in and evaluated
||| there via `Outer.Tail` without copying its AST; `weakenNs` runs only if
||| `getTerm` is forced.
export
gnfLocal : {idx : Nat} -> (0 p : IsVar n idx vars) -> Env Term vars -> Glued vars
gnfLocal p env
    = let MkBinderTail same shift b _ = getBinderTail p env in
      GlueTail same shift env (binderType b)

export
gType : FC -> Name -> Glued vars
gType = GlueType

export
gErased : FC -> Glued vars
gErased = GlueErased

export
glueBack : {0 vars : Scope} ->
           Env Term vars -> NF vars -> Glued vars
glueBack = GlueNF

export
normalise : {auto c : Ref Ctxt Defs} ->
            {0 free : Scope} ->
            Defs -> Env Term free -> Term free -> Core (Term free)
normalise defs env tm = quote defs env !(nf defs env tm)

export
normaliseOpts : {auto c : Ref Ctxt Defs} ->
                {0 free : Scope} ->
                Evaluation -> Defs -> Env Term free -> Term free -> Core (Term free)
normaliseOpts opts defs env tm = quote defs env !(nfOpts opts defs env tm)

export
normaliseHoles : {auto c : Ref Ctxt Defs} ->
                 {0 free : Scope} ->
                 Defs -> Env Term free -> Term free -> Core (Term free)
normaliseHoles = normaliseOpts withHoles

||| `normaliseHoles` of a term that was in that form when it was made. Only an
||| unknown solved since can change it, so one that holds none is as it stands.
export
fillHoles : {auto c : Ref Ctxt Defs} -> {0 free : Scope} ->
            Defs -> Env Term free -> Term free -> Core (Term free)
fillHoles defs env tm
    = if foldMetas (\_, _, _ => True) False tm then normaliseHoles defs env tm else pure tm

export
normaliseArgHoles : {auto c : Ref Ctxt Defs} ->
                    {0 free : Scope} ->
                    Defs -> Env Term free -> Term free -> Core (Term free)
normaliseArgHoles = normaliseOpts withArgHoles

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

||| A binder of a function type, its argument's type read under those before it.
public export
record Parameter (vars : Scope) where
  constructor MkParameter
  loc : FC
  name : Name
  binder : Binder (Closure vars)

||| A function type's binders in order, and the type past the last, with the
||| term `stands` gives for each binder's variable.
export
telescope : {auto c : Ref Ctxt Defs} -> {0 vars : Scope} ->
            (stands : FC -> Name -> Term vars) -> Defs -> Env Term vars -> NF vars ->
            Core (List (Parameter vars), NF vars)
telescope stands defs env (NBind fc x b@(Pi {}) sc)
    = do (params, ret) <- telescope stands defs env !(applyScope defs sc (toClosure defaultOpts env (stands fc x)))
         pure (MkParameter fc x b :: params, ret)
telescope _ _ _ ret = pure ([], ret)

||| The telescope, each variable's value unknown.
export
signature : {auto c : Ref Ctxt Defs} -> {0 vars : Scope} ->
            Defs -> Env Term vars -> NF vars -> Core (List (Parameter vars), NF vars)
signature = telescope (\fc, _ => Erased fc Placeholder)

export
getArity : {auto c : Ref Ctxt Defs} ->
           {0 vars : Scope} ->
           Defs -> Env Term vars -> Term vars -> Core Nat
getArity defs env tm = length . fst <$> signature defs env !(nf defs env tm)

-- Log message with a value, translating back to human readable names first
export
logNF : {vars : _} ->
        {auto c : Ref Ctxt Defs} ->
        LogTopic -> Nat -> Lazy String -> Env Term vars -> NF vars -> Core ()
logNF s n msg env tmnf
    = when !(logging s n) $ do logTerm s n msg !(quote !(get Ctxt) env tmnf)

-- Log message with a term, reducing holes and translating back to human
-- readable names first
export
logTermNF : {vars : _} ->
            {auto c : Ref Ctxt Defs} ->
            LogTopic ->
            Nat -> Lazy String -> Env Term vars -> Term vars -> Core ()
logTermNF s n msg env tm
    = when !(logging s n) $ do logTerm s n msg !(normaliseHoles !(get Ctxt) env tm)

export
logGlue : {vars : _} ->
          {auto c : Ref Ctxt Defs} ->
          LogTopic ->
          Nat -> Lazy String -> Glued vars -> Core ()
logGlue s n msg gtm
    = when !(logging s n) $ do logTerm s n msg !(getTerm gtm)

export
logGlueNF : {vars : _} ->
            {auto c : Ref Ctxt Defs} ->
            LogTopic ->
            Nat -> Lazy String -> Env Term vars -> Glued vars -> Core ()
logGlueNF s n msg env gtm
    = when !(logging s n) $ do logTermNF s n msg env !(getTerm gtm)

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
        = do logTermNF s n (msg ++ ": let " ++ show x) bs val
             logTermNF s n (msg ++ ":" ++ show c ++ " " ++ show x) bs ty
             dumpEnv bs
    dumpEnv {vs = x :: _} (b :: bs)
        = do logTermNF s n (msg ++ ":" ++ show (multiplicity b) ++ " " ++
                           show (piInfo b) ++ " " ++
                           show x) bs (binderType b)
             dumpEnv bs

replace' : {auto c : Ref Ctxt Defs} ->
           {0 vars : Scope} ->
           LookupScope -> Maybe (Var vars) -> Int -> Defs -> Env Term vars ->
           (lhs : NF vars) -> (parg : Term vars) -> (exp : NF vars) ->
           Core (Term vars)
replace' scope witness tmpi defs env lhs parg tm
    = do same <- case scope of
                      ReturnsEvery => convert defs env lhs tm
                      ReturnsReducing => convertCleared defs env lhs tm
         if same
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
      _ => replace' scope witness tmpi defs env lhs parg !(evalClosureWith scope defs c)
      where
        readBack : Core (Term vars)
        readBack = quoteCleared defs env !(evalClosureWith scope defs c)

    -- Abstracting the scrutinee changes a dependent argument's domain.
    -- In a remembered equality original = value, Refl value no longer
    -- fits. Keep it for reflexive domains and use the local witness
    -- only when the instantiated Pi actually asks for its type.
    repApply : Term vars -> (FC, Closure vars) -> Core (Term vars)
    repApply f (fc, arg) = do
      a <- repArg arg
      let unchanged = App fc f a
      let Just (MkVar p) = witness | _ => pure unchanged
      let Local _ _ i _ = parg | _ => pure unchanged
      let App _ (App _ (Ref _ (DataCon _ _) n) _) (Local _ _ j _) = a
        | _ => pure unchanged
      True <- pure (i == j && !(getFullName n) == NS builtinNS (knownUN KRefl))
        | _ => pure unchanged
      let (Ref _ _ fn, args) = getFnArgs f | _ => pure unchanged
      Just ty <- lookupTyExact fn (gamma defs) | _ => pure unchanged
      NBind _ _ (Pi _ _ _ domain) _ <- nfWith scope defs env (useVarsClosed args ty)
        | _ => pure unchanged
      want <- evalClosureWith scope defs domain
      given <- nfWith scope defs env !(getTerm (gnfLocal p env))
      fits <- case scope of
                   ReturnsEvery => convert defs env want given
                   ReturnsReducing => convertCleared defs env want given
      pure (if fits then App fc f (Local fc (Just False) _ p) else unchanged)

    repSub : NF vars -> Core (Term vars)
    repSub (NBind fc x b scfn)
        = do b' <- traverse (\c => repSub !(evalClosureWith scope defs c)) b
             let x' = MN (known Ktmp) tmpi
             sc' <- replace' scope witness (tmpi + 1) defs env lhs parg
                             !(applyScopeWith scope defs scfn (toClosure defaultOpts env (Ref fc Bound x')))
             pure (Bind fc x b' (refsToLocals (Add x x' None) sc'))
    repSub (NApp fc hd [])
        = quoteCleared defs env (NApp fc hd [])
    repSub (NApp fc hd args)
        = foldlC repApply !(replace' scope witness tmpi defs env lhs parg (NApp fc hd [])) args
    repSub (NDCon fc n t a args)
        = foldlC repApply (Ref fc (DataCon t a) n) args
    repSub (NTCon fc n a args)
        = foldlC repApply (Ref fc (TyCon a) n) args
    repSub (NAs fc s a p)
        = do a' <- repSub a
             p' <- repSub p
             pure (As fc s a' p')
    repSub (NDelayed fc r tm)
        = do tm' <- repSub tm
             pure (TDelayed fc r tm')
    repSub (NDelay fc r ty tm)
        = do ty' <- replace' scope witness tmpi defs env lhs parg !(evalClosureWith scope defs ty)
             tm' <- replace' scope witness tmpi defs env lhs parg !(evalClosureWith scope defs tm)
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
replaceWith : {auto c : Ref Ctxt Defs} ->
              {0 vars : Scope} ->
              LookupScope -> Maybe (Var vars) -> Defs -> Env Term vars ->
              (orig : NF vars) -> (new : Term vars) -> (tm : NF vars) ->
              Core (Term vars)
replaceWith scope witness = replace' scope witness 0

export
replace : {auto c : Ref Ctxt Defs} ->
          {0 vars : Scope} ->
          Defs -> Env Term vars ->
          (orig : NF vars) -> (new : Term vars) -> (tm : NF vars) ->
          Core (Term vars)
replace = replaceWith ReturnsEvery Nothing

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

-- A function a term applies: to an `Integer` constant, as a closed
-- natural's literal reads back under its maker (`CaseTree.natTerm`), or
-- otherwise.
data FnUse = ToInteger Name | AnyOther

-- The functions a term applies anywhere: each reference to a definition
-- that is neither a constructor nor a type.
functionsOf : Term ws -> List FnUse
functionsOf (App _ (Ref _ Func n) (PrimVal _ (BI _))) = [ToInteger n]
functionsOf (Ref _ Func _) = [AnyOther]
functionsOf (Meta _ _ _ args) = concatMap functionsOf args
functionsOf (Bind _ _ b sc) = concatMap functionsOf b ++ functionsOf sc
functionsOf (App _ f a) = functionsOf f ++ functionsOf a
functionsOf (As _ _ a p) = functionsOf a ++ functionsOf p
functionsOf (TDelayed _ _ t) = functionsOf t
functionsOf (TDelay _ _ ty t) = functionsOf ty ++ functionsOf t
functionsOf (TForce _ _ t) = functionsOf t
functionsOf (Erased _ (Dotted t)) = functionsOf t
functionsOf _ = []

-- The maker of the naturals of integers a function applied to a constant
-- is, where its entry is flagged as one, with the constructors its flag
-- names.
makerOf : Defs -> FnUse -> Core (Maybe NaturalMaker)
makerOf defs (ToInteger n) = pure (literalMaker n (naturalOf (maybe [] flags !(lookupCtxtExact n (gamma defs)))))
makerOf _ AnyOther = pure Nothing

||| The makers of closed naturals the literals in terms name (`CaseTree.natTerm`):
||| each function a term applies to an `Integer` constant that is one.
export
literalMakers : Defs -> Term vs -> Core (List NaturalMaker)
literalMakers defs tm = mapMaybeM (makerOf defs) (functionsOf tm)

-- The maker of a term that is a closed natural's literal.
literalMakerIn : Defs -> Term vs -> Core (Maybe NaturalMaker)
literalMakerIn defs (App _ (Ref _ Func n) (PrimVal _ (BI _))) = makerOf defs (ToInteger n)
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

export
normalisePrims : {auto c : Ref Ctxt Defs} -> {0 vs : Scope} ->
                 -- view to check whether an argument is a constant
                 (arg -> Maybe Constant) ->
                 -- view of the potential redex
                 (n : Name) ->          -- function name
                 (args : List arg) ->   -- arguments from inside out (arg1, ..., argk)
                 -- actual term to evaluate if needed
                 (tm : Term vs) ->      -- original term (n arg1 ... argk)
                 Env Term vs ->         -- evaluation environment
                 -- output only evaluated if primitive
                 Core (Maybe (Term vs))
normalisePrims viewConstant n args tm env
   = do let Just _ = last' args >>= viewConstant -- its last argument is a constant
              | _ => pure Nothing
        let True = isPrimName !getPrimitiveNames !(getFullName n) -- is a primitive
              | _ => pure Nothing
        -- Read the solved type argument before evaluating the conversion.
        -- Building a Fin here can cost its entire magnitude, only to discard it.
        let (_, ty :: _ :: _) = getFnArgs tm
              | _ => pure Nothing
        defs <- get Ctxt
        case !(literalFormOf !(nf defs env ty)) of
          Built => pure Nothing
          AsWritten => readLiteral defs (const True)
          AsCount => readLiteral defs (isJust . countedOf)
  where
    -- Only quote a natural already held as a count. Any application left
    -- after quoting must itself be a constructor for that count.
    readLiteral : Defs -> (NF vs -> Bool) -> Core (Maybe (Term vs))
    readLiteral defs compact = do
      v <- nfOpts ({ running := RunsSharedPrimitives } defaultOpts) defs env tm
      True <- pure (compact v) | False => pure Nothing
      tm' <- quote defs env v
      value <- allM (map isJust . makerOf defs) (functionsOf tm')
      pure (toMaybe value tm')

||| A checked term with each literal whose type its elaboration did not yet
||| know (an unknown then, solved since) normalised as elaboration
||| normalises one whose type it knew (`normalisePrims`), where its type
||| writes its values as the literal is (`AsWritten`): so a closed natural
||| is one term, its count, whether its type was known where it was
||| written or learned after.
export
settleLiterals : {auto c : Ref Ctxt Defs} -> {0 vs : Scope} -> Env Term vs -> Term vs -> Core (Term vs)
settleLiterals env (Bind fc x b sc)
    = do b' <- traverse (settleLiterals env) b
         pure (Bind fc x b' !(settleLiterals (b' :: env) sc))
settleLiterals env tm@(App _ _ _)
    = do let (f, args) = spine [] tm
         Nothing <- settled f args
           | Just v => pure v
         pure (applyStackWithFC !(settleLiterals env f) !(traverse settleArg args))
  where
    -- An application's head and its arguments, each with its own location,
    -- read in one walk down the spine, so each application is visited once.
    spine : List (FC, Term vs) -> Term vs -> (Term vs, List (FC, Term vs))
    spine acc (App fc g a) = spine ((fc, a) :: acc) g
    spine acc t = (t, acc)

    settleArg : (FC, Term vs) -> Core (FC, Term vs)
    settleArg (fc, a) = map (MkPair fc) (settleLiterals env a)

    constantOf : Term vs -> Maybe Constant
    constantOf (PrimVal _ c) = Just c
    constantOf _ = Nothing

    -- A conversion (`fromInteger`, `fromString`, ...) applied to its type,
    -- its implementation and a constant, at a type that writes its values
    -- as the literal is.
    settled : Term vs -> List (FC, Term vs) -> Core (Maybe (Term vs))
    settled (Ref _ Func n) args@(_ :: _ :: _) = normalisePrims (constantOf . snd) n args tm env
    settled _ _ = pure Nothing
settleLiterals env (As fc s a p) = pure (As fc s !(settleLiterals env a) !(settleLiterals env p))
settleLiterals env (TDelayed fc r t) = pure (TDelayed fc r !(settleLiterals env t))
settleLiterals env (TDelay fc r ty t) = pure (TDelay fc r !(settleLiterals env ty) !(settleLiterals env t))
settleLiterals env (TForce fc r t) = pure (TForce fc r !(settleLiterals env t))
settleLiterals env tm = pure tm

------------------------------------------------------------------------------
-- Primitive types, Pi-spine stepping, and solved-meta expansion
-- (relocated from deleted Core.GetType; no untyped `getType` reconstruction)
------------------------------------------------------------------------------

||| The declared type of a constant (`PrimVal`), never `Erased`.
export total
primValType : FC -> Constant -> Term vars
primValType fc x = maybe (TType fc (MN (known Ktop) 0)) (PrimVal fc . PrT) (primType x)

||| Peel a list of arguments through a normalized function type,
||| rejecting any argument applied past a non-Pi type.
export
applyPiArgs : {auto c : Ref Ctxt Defs} -> {vars : Scope} ->
              FC -> Defs -> Env Term vars -> NF vars -> List (Term vars) ->
              Core (NF vars)
applyPiArgs _ _ _ ty [] = pure ty
applyPiArgs fc defs env (NBind _ _ (Pi {}) sc) (a :: as)
    = do chargeWork defs.gamma.sessionTrace { spineTraversals $= S }
         applyPiArgs fc defs env !(applyScope defs sc (toClosure defaultOpts env a)) as
applyPiArgs fc defs env ty (_ :: _)
    = throw (NotFunctionType fc env !(quoteCleared defs env ty))

||| The term a metavariable is solved with, when it is solved: a
||| definition of no arguments whose tree is a term.
export
metaSolution : {auto c : Ref Ctxt Defs} -> Def -> Core (Maybe ClosedTerm)
metaSolution (PMDef _ [] body)
    = do STerm _ fn <- treeOf body | _ => pure Nothing
         pure (Just fn)
metaSolution _ = pure Nothing

data MetaSpine : Scope -> Scoped where
  Solved : MetaSpine [] vars
  Supplied : Term vars -> MetaSpine ds vars -> MetaSpine (n :: ds) vars
  SolutionLet : Term ds -> MetaSpine ds vars -> MetaSpine (n :: ds) vars

bindings : MetaSpine ds vars -> SubstEnv ds vars
bindings Solved = Subst.empty
bindings (Supplied arg rest) = arg :: bindings rest
bindings (SolutionLet val rest) =
  let env = bindings rest in instantiateAll env val :: env

||| Consume a solution's leading lambdas and lets, then apply excess arguments.
export
expandMeta : FC -> ClosedTerm -> List (Term vars) -> Term vars
expandMeta fc fn args = enter Solved fn args
  where
    enter : {0 ds : Scope} -> MetaSpine ds vars -> Term ds -> List (Term vars) -> Term vars
    enter sp (Bind _ _ (Lam {}) sc) (a :: as) = enter (Supplied a sp) sc as
    enter sp (Bind _ _ (Let _ _ val _) sc) as = enter (SolutionLet val sp) sc as
    enter (Supplied a _) (Local _ _ Z First) as = apply fc a as
    enter (SolutionLet val sp) (Local _ _ Z First) as = enter sp val as
    enter (Supplied _ sp) (Local l r (S i) (Later p)) as = enter sp (Local l r i p) as
    enter (SolutionLet _ sp) (Local l r (S i) (Later p)) as = enter sp (Local l r i p) as
    enter sp rhs as = apply fc (instantiateAll (bindings sp) rhs) as

||| What an unknown read from a file stands for, where this context has no
||| entry for it: the file names it and holds no type for it, so a reader of
||| its type reads its solution.
export
unlisted : {auto c : Ref Ctxt Defs} -> NameType -> Name -> Core (Maybe ClosedTerm)
unlisted Func n@(NS _ (MN _ _))
    = do Just gdef <- lookupCtxtExact n (gamma !(get Ctxt)) | _ => pure Nothing
         let Erased {} = gdef.type | _ => pure Nothing
         metaSolution (definition gdef)
unlisted _ _ = pure Nothing
