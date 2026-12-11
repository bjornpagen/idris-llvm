-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.Normalise.Eval

import Core.Case.CaseTree
import Core.Context.Log
import Core.Env
import Core.Normalise.Decoded
import Core.Normalise.Run
import Core.Primitives
import Core.TT.Stored
import Core.Value

import Array
import Data.DPair
import Data.List.Quantifiers
import Data.So
import Data.Vect
import Libraries.Data.List.SizeOf

-- The evaluator runs whatever a term computes, and Idris's theory is not
-- strongly normalising, so it is covering.
%default covering

-- A pair of a term and its normal form. This could be constructed either
-- from a term (via 'gnf') or a normal form (via 'glueBack') but the other
-- part will only be constructed when needed, because it's in Core.
public export
data Glued : Scoped where
     MkGlue : (fromTerm : Bool) -> -- is it built from the term; i.e. can
                                   -- we read the term straight back?
              Core (Term vars) -> (Ref Ctxt Defs -> Core (NF vars)) -> Glued vars

export
isFromTerm : Glued vars -> Bool
isFromTerm (MkGlue ft _ _) = ft

export
getTerm : Glued vars -> Core (Term vars)
getTerm (MkGlue _ tm _) = tm

export
getNF : {auto c : Ref Ctxt Defs} -> Glued vars -> Core (NF vars)
getNF {c} (MkGlue _ _ nf) = nf c

||| A closure of a term in an environment, with no local of its own.
public export
toClosure : Evaluation -> Env Term outer -> Term outer -> Closure outer
toClosure opts env tm = MkClosure Whole opts LocalEnv.empty env tm

||| `eval` at an evaluation and a source, with the run it took: what a
||| closure's evaluation, which is its own, and a definition's leaf use.
evalRun : {auto c : Ref Ctxt Defs} ->
          {free, vars : _} -> {0 ext : Scope} ->
          (defs : Defs) -> (opts : Evaluation) -> (src : Source) -> (o : Outer free ext) ->
          (env : Env Term free) -> (locs : LocalEnv free vars) ->
          (tm : Term (vars ++ ext)) -> (stk : Stack free) ->
          {0 r : NF free -> Type} ->
          (0 lift : {v : NF free} -> Evaluates src defs opts o env locs tm stk v -> r v) ->
          Core (Subset (NF free) r)

-- `applyToStack` at an evaluation and a source, with the run it took: what
-- a value a run read is applied at, where it is read again, which is
-- not always the run's own evaluation (`LCRead`).
applyRun : {auto c : Ref Ctxt Defs} ->
           {free : _} -> (defs : Defs) -> (opts : Evaluation) -> (src : Source) ->
           (env : Env Term free) -> (nf : NF free) -> (stk : Stack free) ->
           {0 r : NF free -> Type} ->
           (0 lift : {v : NF free} -> Applies src defs opts env nf stk v -> r v) ->
           Core (Subset (NF free) r)

||| A closure evaluated, applied to nothing, with the run it took.
export
closureRun : {auto c : Ref Ctxt Defs} ->
             {free : _} -> (defs : Defs) -> (src : Source) -> (cl : Closure free) ->
             Core (Subset (NF free) (ClosureRuns src defs cl))

||| A binder's scope applied to the argument the binder binds
||| (`ScopeClosure`), with the run it took: what every reader of a binder's
||| value does with its scope.
export
scopeRun : {auto c : Ref Ctxt Defs} ->
           {free : _} -> (defs : Defs) -> (src : Source) -> (sc : ScopeClosure free) -> (arg : Closure free) ->
           Core (Subset (NF free) (ScopeRuns src defs sc arg))

-- A reference to a definition, a name's or an unknown's, applied to a
-- stack: what the run decides of it, then what it does by that.
funcRefRun : {auto c : Ref Ctxt Defs} ->
             {free : _} -> (defs : Defs) -> (opts : Evaluation) -> (src : Source) ->
             (env : Env Term free) -> (s : Stays free) -> (stk : Stack free) ->
             {0 r : NF free -> Type} ->
             (0 lift : {v : NF free} -> FuncRuns src defs opts env s stk v -> r v) ->
             Core (Subset (NF free) r)

-- An implementation a type's normalisation over a fixed table keeps
-- folded, unfolded where a match takes it apart, as the table holds it.
implementationRun : {auto c : Ref Ctxt Defs} ->
                    {free : _} -> (defs : Defs) -> (opts : Evaluation) -> (tbl : Table) ->
                    (env : Env Term free) -> (fc : FC) -> (b : Blocker) -> (n : Name) -> (args : Stack free) ->
                    (0 forTypes : opts.unfolding = ForTypes) ->
                    Core (Subset (NF free) (UnfoldedRuns (Fixed tbl) defs opts env (NApp fc (NRef (StuckOn b) n) args)))

-- What an alternative matches, for a message: a stored tree's terms are
-- not decoded to say why a match got stuck, so the alternative's tree is
-- not shown.
matched : {auto c : Ref Ctxt Defs} -> CaseAlt' t vars -> Core String
matched (ConCase n _ args _)
    = do n' <- toFullNames n
         pure (foldl (\acc, a => acc ++ " " ++ show a) (show n') args)
matched (DelayCase _ arg _) = pure ("Delay " ++ show arg)
matched (ConstCase c _) = pure (show c)
matched (DefaultCase _) = pure "_"

------------------------------------------------------------------------------
-- What a type's normalisation asks of a definition, decided where it is read
------------------------------------------------------------------------------

-- Is a definition's type a universe, after its arguments: does it compute
-- a type? Through the names the type is written with (`VarSet : Scoped` is
-- `Scope -> Type`), each followed once: a name met again is an alias that
-- leads back to itself, which computes no type, and the context holds
-- finitely many names, so the walk ends. Each leaf is read off as it is
-- held, a stored one without decoding it (`leafHead`).
computesType : {auto c : Ref Ctxt Defs} -> Defs -> List Name -> ResultHead -> Core TypeComputing
computesType defs _ HeadUniverse = pure ComputesAType
computesType defs seen (HeadAlias n)
    = if n `elem` seen then pure ComputesNoType else do
        Just def <- lookupCtxtExact n (gamma defs)
          | Nothing => pure ComputesNoType
        case definition def of
          PMDef _ [] body =>
            walkTree body (\leaf, tree => case tree of
                             STerm _ tm => leafHead leaf tm >>= computesType defs (n :: seen)
                             _ => pure ComputesNoType)
          _ => pure ComputesNoType
computesType defs _ _ = pure ComputesNoType

||| Whether a definition's type computes a type (`computesType`), which the
||| frontend's reading decides once for each definition it reads
||| (`Decoded.typeComputes`).
export
computesTypeOf : {auto c : Ref Ctxt Defs} -> Defs -> GlobalDef -> Core TypeComputing
computesTypeOf defs res = computesType defs [] (resultHead res.type)

||| Whether a definition is an implementation: is its type, after its
||| arguments, an interface's, the record type declared with a unique
||| search? The frontend's reading decides it once for each definition it
||| reads (`Decoded.anImplementation`).
export
implementationOf : {auto c : Ref Ctxt Defs} -> Defs -> GlobalDef -> Core Implementing
implementationOf defs res
  = do let HeadFamily tn = resultHead res.type
         | _ => pure NoImplementation
       Just tdef <- lookupCtxtExact tn (gamma defs)
         | Nothing => pure NoImplementation
       case definition tdef of
         TCon _ _ _ flags _ _ _ => pure (if uniqueAuto flags then Implementation else NoImplementation)
         _ => pure NoImplementation

------------------------------------------------------------------------------
-- What a run decides of a reference, and what a reader of a stopped run finds
------------------------------------------------------------------------------

-- What a run decides of a definition the live context holds that the
-- evaluation unfolds (`DefDecides`).
defDecision : (ev : Evaluation) -> (a : Asked) -> (rigd : RigCount) -> (d : Def) -> (flags : List DefFlag) ->
              Subset (Decided Live) (DefDecides ev a rigd d flags)
defDecision ev a rigd d flags with (defView d)
  defDecision ev a rigd (PMDef info args body) flags | IsMatching with (runsDefinition ev.running (alwaysReduce info) a rigd flags) proof runs
    _ | True = Element (Answered (WalksLive flags args body)) (DWalks runs)
    _ | False = Element (Withheld (Waiting OfTheRun (OnRef a))) (DNotRun runs)
  defDecision ev a rigd (Builtin op) flags | IsPrimitive = Element (Answered (Computes op)) DComputes
  defDecision ev a rigd d flags | IsInert inert = Element (Withheld (inertBlocker d inert a)) (DInert inert)

-- What a run decides of an entry of a fixed table it unfolds
-- (`EntryDecides`).
entryDecision : (tbl : Table) -> (ev : Evaluation) -> (a : Asked) -> (e : Decoded) ->
                Subset (Decided (Fixed tbl)) (EntryDecides tbl ev a e)
entryDecision tbl ev a e with (runOf e) proof isRun
  _ | WalksTree tf with (runsEntry ev.running e.typeComputes (alwaysReduce tf.info) a (multiplicity e.global) (flags e.global)) proof runs
    _ | True = Element (Answered (WalksEntry e tf)) (DEntryWalks isRun runs)
    _ | False = Element (Withheld (Waiting OfTheRun (OnRef a))) (DEntryNotRun isRun runs)
  _ | ComputesPrimitive op eq = Element (Answered (Computes op)) (DEntryComputes isRun)
  _ | LeavesApplied inert = Element (Withheld (inertBlocker (definition e.global) inert a)) (DEntryInert isRun)

-- What a run decides of a reference before it runs anything
-- (`RefDecides`): the run's own decision, and a reader's of a run stopped
-- on the reference, which asks it again of its own source, definitions
-- and evaluation.
refDecision : {auto c : Ref Ctxt Defs} ->
              (defs : Defs) -> (ev : Evaluation) -> (src : Source) -> (a : Asked) ->
              Core (Subset (Decided src) (RefDecides src defs ev a))
refDecision defs ev Live a
    = do Just res <- shownOrLiteral
           | Nothing => do logC "eval.stuck.outofscope" 5 $ do n' <- toFullNames (askedName a)
                                                               pure $ "Stuck function: " ++ show n'
                           pure (Element (Withheld (Waiting OfTheRun (OnRef a))) DAbsent)
         shown res
  where
    -- The name's entry where the evaluation's context shows it; where the
    -- context hides it (a cleared one shows only what always reduces), its
    -- entry where the name applied here is a closed natural's literal, the
    -- natural it makes in every evaluation, as the constant it is applied
    -- to is. So the cleared conversion meets one value, never a value on
    -- one side and a stuck application on the other; and a definition the
    -- context hides is still never unfolded.
    shownOrLiteral : Core (Maybe GlobalDef)
    shownOrLiteral
        = do Nothing <- lookupCtxtExact (askedName a) (gamma defs)
               | Just res => pure (Just res)
             let ALiteral n _ = a
                   | _ => pure Nothing
             Just res <- lookupCtxtExact n ({ lookupReturns := ReturnsEvery } (gamma defs))
               | Nothing => pure Nothing
             pure (const res <$> literalMade a (flags res) (definition res))

    shown : GlobalDef -> Core (Subset (Decided Live) (RefDecides Live defs ev a))
    shown res with (literalMade a (flags res) (definition res)) proof made
      _ | Just (m, i) = pure (Element (Answered (Literal m i)) (DLiveLiteral made))
      _ | Nothing with (unfolds defs ev res) proof unfolding
        _ | False = do logC "eval.stuck" 5 $ do n' <- toFullNames (askedName a)
                                                pure $ "Stuck function: \{show n'}"
                       pure (Element (Withheld (Waiting OfTheRun (OnRef a))) (DHidden unfolding))
        _ | True = let Element d run = defDecision ev a (multiplicity res) (definition res) (flags res) in
                   pure (Element d (DUnfolds unfolding run))
refDecision defs ev (Fixed tbl) a with (tbl.find (askedName a)) proof found
  _ | Nothing = pure (Element (Withheld (Waiting OfTheRun (OnRef a))) (DMissing found))
  _ | Just (Element e f) with (literalMade a (flags e.global) (definition e.global)) proof made
    _ | Just (m, i) = pure (Element (Answered (Literal m i)) (DLiteral found made))
    _ | Nothing with (unfoldsEntry defs ev e) proof unfolding
      _ | False = pure (Element (Withheld (Waiting OfTheRun (OnRef a))) (DFolded found unfolding))
      _ | True = let Element d run = entryDecision tbl ev a e in
                 pure (Element d (DEntry found unfolding run))

-- What a reader of a run stopped on a blocker finds of it, given the new
-- arguments (`Reading`): each question asked again as the reader's run
-- would ask it, of its own source and definitions, at the evaluation the
-- question belongs to, so that the reader runs the definition again
-- exactly where its run would go further, and otherwise adds the
-- arguments to the spine the stopped run left.
blockerRead : {auto c : Ref Ctxt Defs} ->
              {free : _} -> (defs : Defs) -> (ev : Evaluation) -> (src : Source) -> (b : Blocker) -> (stk : Stack free) ->
              Core (Reading src defs ev b stk)
blockerRead defs ev src Rigid stk = pure (StillHeld Rigid HRigid)
blockerRead defs ev src (UnderApplied k) stk = pure $ case supplied k (length stk) of
  Enough given => Released (LGiven given)
  Fewer short => StillHeld (UnderApplied (minus k (length stk))) (HShort short)
blockerRead defs ev src (Waiting a (OnRef w)) stk
    = do Element d run <- refDecision defs (askedEvaluation ev a) src w
         pure (reread d run)
  where
    reread : (d : Decided src) -> (0 _ : RefDecides src defs (askedEvaluation ev a) w d) ->
             Reading src defs ev (Waiting a (OnRef w)) stk
    reread (Withheld b) run = StillHeld (rebase a b) (HWithheld run)
    reread (Answered x) run = Released (LAnswered run)
blockerRead defs ev src (Waiting a OnLocalLet) stk with ((askedEvaluation ev a).running) proof runs
  _ | RunsAll _ = pure (Released (LLetUnfolds runs))
  _ | RunsSome i h = pure (StillHeld (Waiting a OnLocalLet) (HLetKept runs))
blockerRead defs ev src (Waiting a OnAsPattern) stk with ((askedEvaluation ev a).asPatterns) proof kept
  _ | KeepsAs = pure (StillHeld (Waiting a OnAsPattern) (HAsKept kept))
  _ | RemovesAs = pure (Released (LAsRemoved kept))
blockerRead defs ev src (Waiting a (OnPrimitives k)) stk = pure $ case sameTable (tableOf (askedEvaluation ev a)) k of
  Yes same => StillHeld (Waiting a (OnPrimitives k)) (HTableKept same)
  No other => Released (LTableOther other)

------------------------------------------------------------------------------
-- The evaluator
------------------------------------------------------------------------------

-- Each function below takes, at quantity 0, what to make of the run it
-- takes (`lift`), and returns the value with what that made of it: a call
-- in tail position passes its own lift on, wrapped in its rule, so the
-- evidence is built where the code runs and never by rewrapping a result,
-- and the code is what it would be with no evidence at all (`Subset` is
-- its value at run time).
parameters (defs : Defs) (topopts : Evaluation) (src : Source)
  mutual
    eval : {auto c : Ref Ctxt Defs} ->
           {free, vars : _} -> {0 ext : Scope} ->
           (o : Outer free ext) ->
           (env : Env Term free) -> (locs : LocalEnv free vars) ->
           (tm : Term (vars ++ ext)) -> (stk : Stack free) ->
           {0 r : NF free -> Type} ->
           (0 lift : {v : NF free} -> Evaluates src defs topopts o env locs tm stk v -> r v) ->
           Core (Subset (NF free) r)
    eval o env locs (Local fc mrig idx prf) stk lift
        = evalLocal o env fc mrig idx prf stk locs (\y => lift (ELocal y))
    eval o env locs (Ref fc nt fn) stk lift
        = evalRef env fc nt fn stk (\y => lift (ERef y))
    -- A metavariable is applied to every variable of its scope, so a
    -- solution's body applies the next one to each of the locals its
    -- lambdas bound (`metaArgs`).
    eval o env locs (Meta fc name idx args) stk lift
        = evalMeta env fc name idx (metaArgs o topopts locs env args) stk (\y => lift (EMeta y))
    eval o env locs (Bind fc x (Lam lfc r p ty) scope) (thunk :: stk) lift
        = eval o env (ConsL (snd thunk) locs) scope stk (\y => lift (ELam y))
    eval o env locs (Bind fc x b@(Lam {}) scope) [] lift
        = pure (Element (NBind fc x (map (mkClosure o topopts locs env) b) (Evaluating o topopts env locs scope []))
                        (lift (EBinder FloatingLam)))
    eval o env locs (Bind fc x (Let lfc r val ty) scope) stk lift with (letHandling topopts.running) proof handling
      _ | Keeps = pure (Element (NBind fc x (map (mkClosure o topopts locs env) (Let lfc r val ty)) (Evaluating o topopts env locs scope stk))
                                (lift (ELetKept handling)))
      _ | Shares = pure (Element (NBind fc x (map (mkClosure o topopts locs env) (Let lfc r val ty))
                                   (Sharing o topopts env locs (mkClosure o topopts locs env val) scope stk))
                                 (lift (ELetShared handling)))
      _ | PutsIn = eval o env (ConsL (mkClosure o topopts locs env val) locs) scope stk (\y => lift (ELetPutIn handling y))
    eval o env locs (Bind fc x b@(Pi {}) scope) stk lift
        = pure (Element (NBind fc x (map (mkClosure o topopts locs env) b) (Evaluating o topopts env locs scope stk))
                        (lift (EBinder FloatingPi)))
    eval o env locs (Bind fc x b@(PVar {}) scope) stk lift
        = pure (Element (NBind fc x (map (mkClosure o topopts locs env) b) (Evaluating o topopts env locs scope stk))
                        (lift (EBinder FloatingPVar)))
    eval o env locs (Bind fc x b@(PLet {}) scope) stk lift
        = pure (Element (NBind fc x (map (mkClosure o topopts locs env) b) (Evaluating o topopts env locs scope stk))
                        (lift (EBinder FloatingPLet)))
    eval o env locs (Bind fc x b@(PVTy {}) scope) stk lift
        = pure (Element (NBind fc x (map (mkClosure o topopts locs env) b) (Evaluating o topopts env locs scope stk))
                        (lift (EBinder FloatingPVTy)))
    eval o env locs (App fc fn arg) stk lift
        = eval o env locs fn ((fc, mkClosure o topopts locs env arg) :: stk) (\y => lift (EApp y))
    eval o env locs (As fc s n tm) stk lift with (topopts.asPatterns) proof asp
      _ | RemovesAs = eval o env locs tm stk (\y => lift (EAsRemoved asp y))
      _ | KeepsAs = do Element n' rn <- eval o env locs n stk id
                       Element tm' rt <- eval o env locs tm stk id
                       pure (Element (NAs fc s n' tm') (lift (EAsKept asp rn rt)))
    eval o env locs (TDelayed fc r ty) stk lift
        = do Element ty' rty <- eval o env locs ty stk id
             pure (Element (NDelayed fc r ty') (lift (EDelayed rty)))
    eval o env locs (TDelay fc r ty tm) stk lift
        = pure (Element (NDelay fc r (mkClosure o topopts locs env ty) (mkClosure o topopts locs env tm))
                        (lift EDelay))
    eval o env locs (TForce fc r tm) stk lift
        = do Element tm0 rtm <- eval o env locs tm [] id
             Element tm' ro <- opened tm0
             case forcedView tm' of
               IsADelay _ _ _ arg =>
                 eval o env (ConsL arg locs) (Local {name = knownUN Kfvar} fc Nothing _ First) stk (\y => lift (EForced rtm ro y))
               NotADelay notDelay => pure (Element (NForce fc r tm' stk) (lift (EForceStuck rtm ro notDelay)))
    eval o env locs (PrimVal fc c) stk lift = pure (Element (NPrimVal fc c) (lift EPrimVal))
    eval o env locs (Erased fc Placeholder) stk lift = pure (Element (NErased fc Placeholder) (lift EPlaceholder))
    eval o env locs (Erased fc Impossible) stk lift = pure (Element (NErased fc Impossible) (lift EImpossible))
    eval o env locs (Erased fc (Dotted t)) stk lift
        = do Element t' rt <- eval o env locs t stk id
             pure (Element (NErased fc (Dotted t')) (lift (EDotted rt)))
    eval o env locs (TType fc u) stk lift = pure (Element (NType fc u) (lift EType))

    -- Apply an evaluated argument (perhaps cached from an earlier evaluation)
    -- to a stack
    applyToStack : {auto c : Ref Ctxt Defs} ->
                   {free : _} ->
                   (env : Env Term free) -> (nf : NF free) -> (stk : Stack free) ->
                   {0 r : NF free -> Type} ->
                   (0 lift : {v : NF free} -> Applies src defs topopts env nf stk v -> r v) ->
                   Core (Subset (NF free) r)
    applyToStack env (NBind fc x (Lam {}) sc) (arg :: stk) lift
        = do Element arg' ra <- scopeRun defs src sc (snd arg)
             applyToStack env arg' stk (\y => lift (ALam ra y))
    applyToStack env (NBind fc x b@(Lam {}) sc) [] lift
        = pure (Element (NBind fc x b (Applied defs topopts env sc [])) (lift (ABinder FloatingLam)))
    applyToStack env (NBind fc x (Let lfc r val ty) sc) stk lift with (letHandling topopts.running) proof handling
      _ | Keeps = pure (Element (NBind fc x (Let lfc r val ty) (Applied defs topopts env sc stk))
                                (lift (ALetKept (rewrite handling in KeptAsIs))))
      _ | Shares = pure (Element (NBind fc x (Let lfc r val ty) (Applied defs topopts env sc stk))
                                 (lift (ALetKept (rewrite handling in KeptShared))))
      _ | PutsIn = do Element v' rv <- scopeRun defs src sc val
                      applyToStack env v' stk (\y => lift (ALetPutIn handling rv y))
    applyToStack env (NBind fc x b@(Pi {}) sc) stk lift
        = pure (Element (NBind fc x b (Applied defs topopts env sc stk)) (lift (ABinder FloatingPi)))
    applyToStack env (NBind fc x b@(PVar {}) sc) stk lift
        = pure (Element (NBind fc x b (Applied defs topopts env sc stk)) (lift (ABinder FloatingPVar)))
    applyToStack env (NBind fc x b@(PLet {}) sc) stk lift
        = pure (Element (NBind fc x b (Applied defs topopts env sc stk)) (lift (ABinder FloatingPLet)))
    applyToStack env (NBind fc x b@(PVTy {}) sc) stk lift
        = pure (Element (NBind fc x b (Applied defs topopts env sc stk)) (lift (ABinder FloatingPVTy)))
    applyToStack env (NApp fc (NRef BoundName n) args) stk lift
        = pure (Element (NApp fc (NRef BoundName n) (args ++ stk)) (lift ABound))
    -- A defined name's run that stopped is run again only where what
    -- stopped it is lifted for this reader (`blockerRead`); otherwise the
    -- new arguments are put after the spine it left, whose arguments hold
    -- what the run read, so that reading a value stopped deep down costs
    -- its arguments, never its run again.
    applyToStack env (NApp fc (NRef (StuckOn b) n) args) stk lift
        = do read <- blockerRead defs topopts src b stk
             case read of
               StillHeld b' holds => pure (Element (NApp fc (NRef (StuckOn b') n) (args ++ stk)) (lift (AStays holds)))
               Released lifts => funcRefRun defs topopts src env (NameStays fc n) (args ++ stk) (\y => lift (ARuns lifts y))
    applyToStack env (NApp fc (NLocal mrig idx p) args) stk lift
        = evalLocal Whole env fc mrig _ p (args ++ stk) LocalEnv.empty (\y => lift (ALocal y))
    applyToStack env (NApp fc (NMeta n i args) args') stk lift
        = evalMeta env fc n i args (args' ++ stk) (\y => lift (AMeta y))
    applyToStack env (NDCon fc n t a args) stk lift
        = pure (Element (NDCon fc n t a (args ++ stk)) (lift ADCon))
    applyToStack env (NTCon fc n a args) stk lift
        = pure (Element (NTCon fc n a (args ++ stk)) (lift ATCon))
    applyToStack env (NAs fc s p t) stk lift with (topopts.asPatterns) proof asp
      _ | RemovesAs = applyToStack env t stk (\y => lift (AAsRemoved asp y))
      _ | KeepsAs = do Element p' rp <- applyToStack env p [] id
                       Element t' rt <- applyToStack env t stk id
                       pure (Element (NAs fc s p' t') (lift (AAsKept asp rp rt)))
    applyToStack env (NDelayed fc r tm) stk lift
        = do Element tm' rtm <- applyToStack env tm stk id
             pure (Element (NDelayed fc r tm') (lift (ADelayed rtm)))
    applyToStack env nf@(NDelay {}) stk lift
        = pure (Element nf (lift ADelay)) -- the stack is empty here
    applyToStack env (NForce fc r tm args) stk lift
        = do Element tm0 rtm <- applyToStack env tm [] id
             Element tm' ro <- opened tm0
             case forcedView tm' of
               IsADelay _ _ _ arg =>
                 eval Whole env (ConsL arg EmptyL) (Local {name = knownUN Kfvar} fc Nothing _ First) stk (\y => lift (AForced rtm ro y))
               NotADelay notDelay => pure (Element (NForce fc r tm' (args ++ stk)) (lift (AForceStuck rtm ro notDelay)))
    applyToStack env nf@(NPrimVal {}) _ lift = pure (Element nf (lift APrimVal))
    applyToStack env (NErased fc Placeholder) stk lift = pure (Element (NErased fc Placeholder) (lift APlaceholder))
    applyToStack env (NErased fc Impossible) stk lift = pure (Element (NErased fc Impossible) (lift AImpossible))
    applyToStack env (NErased fc (Dotted t)) stk lift
        = do Element t' rt <- applyToStack env t stk id
             pure (Element (NErased fc (Dotted t')) (lift (ADotted rt)))
    applyToStack env nf@(NType {}) _ lift = pure (Element nf (lift AType))

    -- A local's closure applied to a stack: a term at its own evaluation; a
    -- value at the run's, as Idris's evaluator applies it; a value a run
    -- read, as what was applied there would be (`slotAsked`).
    evalLocClosure : {auto c : Ref Ctxt Defs} ->
                     {free : _} ->
                     (stk : Stack free) -> (cl : Closure free) ->
                     {0 r : NF free -> Type} ->
                     (0 lift : {v : NF free} -> LocClosureRuns src defs topopts stk cl v -> r v) ->
                     Core (Subset (NF free) r)
    evalLocClosure stk (MkClosure o opts locs' env' tm') lift
        = evalRun defs opts src o env' locs' tm' stk (\y => lift (LCTerm y))
    evalLocClosure stk (MkNFClosure opts env' nf) lift
        = applyToStack env' nf stk (\y => lift (LCValue y))
    evalLocClosure stk (MkNatClosure m i) lift
        = pure (Element (natValueOn EmptyFC m (i - 1) stk) (lift LCNatural))
    evalLocClosure stk (MkReadClosure applied _ env' nf) lift
        = applyRun defs (askedEvaluation topopts (slotAsked applied)) src env' nf stk (\y => lift (LCRead y))
    evalLocClosure stk (MkSharedClosure _ val) lift
        = evalLocClosure stk val (\y => lift (LCShared y))

    evalLocal : {auto c : Ref Ctxt Defs} ->
                {free, vars : _} -> {0 ext : Scope} ->
                (o : Outer free ext) ->
                (env : Env Term free) ->
                (fc : FC) -> (mrig : Maybe Bool) ->
                (idx : Nat) -> (0 p : IsVar nm idx (vars ++ ext)) ->
                (stk : Stack free) ->
                (locs : LocalEnv free vars) ->
                {0 r : NF free -> Type} ->
                (0 lift : {v : NF free} -> LocalRuns src defs topopts o env fc mrig idx p stk locs v -> r v) ->
                Core (Subset (NF free) r)
    -- One of the free variables: itself, unless the evaluation unfolds the
    -- `let` it is bound to (`outerLetTail`), evaluated directly in its defining
    -- tail scope via `Outer.Tail` with zero `weakenNs` AST copy.
    evalLocal o env fc mrig idx prf stk EmptyL lift with (outerLetTail topopts.running mrig (outerVar o prf) env) proof bound
      _ | IsOuterLet o' val = eval o' env LocalEnv.empty val stk (\y => lift (LOuterLet bound y))
      _ | NoOuterLet = pure (Element (NApp fc (NLocal mrig (outerIdx o idx) (outerVar o prf)) stk) (lift (LOuter bound)))
    evalLocal o env fc mrig idx prf stk (FrameL len hl vec) lift with (choose (idx < len)) proof inFrame
      _ | Left lt = evalLocClosure stk (index1 vec (natToFinLt idx @{lt})) (\y => lift (LFrame inFrame y))
      _ | Right ge = evalLocal o env fc mrig (minus idx len) (dropFrameIsVar hl ge prf) stk EmptyL (\y => lift (LPastFrame inFrame y))
    evalLocal o env fc mrig Z First stk (ConsL x locs) lift
        = evalLocClosure stk x (\y => lift (LHere y))
    evalLocal o env fc mrig (S idx) (Later p) stk (ConsL _ locs) lift
        = evalLocal o env fc mrig idx p stk locs (\y => lift (LThere y))

    evalMeta : {auto c : Ref Ctxt Defs} ->
               {free : _} ->
               (env : Env Term free) ->
               (fc : FC) -> (nm : Name) -> (i : Int) -> (args : List (Closure free)) ->
               (stk : Stack free) ->
               {0 r : NF free -> Type} ->
               (0 lift : {v : NF free} -> MetaRuns src defs topopts env fc nm i args stk v -> r v) ->
               Core (Subset (NF free) r)
    evalMeta env fc nm i args stk lift
        = funcRefRun defs topopts src env (UnknownStays fc nm i args stk) (metaStack args stk) (\y => lift (MRef y))

    evalRef : {auto c : Ref Ctxt Defs} ->
              {free : _} ->
              (env : Env Term free) ->
              (fc : FC) -> (nt : NameType) -> (n : Name) -> (stk : Stack free) ->
              {0 r : NF free -> Type} ->
              (0 lift : {v : NF free} -> RefRuns src defs topopts env fc nt n stk v -> r v) ->
              Core (Subset (NF free) r)
    evalRef env fc (DataCon tag arity) fn stk lift
        = pure (Element (NDCon fc fn tag arity stk) (lift RCon))
    evalRef env fc (TyCon arity) fn stk lift
        = pure (Element (ntCon fc fn arity stk) (lift RFamily))
    evalRef env fc Bound fn stk lift
        = pure (Element (NApp fc (NRef BoundName fn) stk) (lift RBound))
    evalRef env fc Func n stk lift
        = funcRefRun defs topopts src env (NameStays fc n) stk (\y => lift (RFunc y))

    -- An alternative tried against a scrutinee's form, by how it meets it
    -- (`altView`), the scrutinee read at its slot (`asked`).
    tryAlt : {auto c : Ref Ctxt Defs} ->
             {free, more : _} -> {0 t : Scoped} ->
             (env : Env Term free) -> (asked : AskedOf) ->
             (loc : LocalEnv free more) -> (opts : Evaluation) -> (fc : FC) ->
             (stk : Stack free) -> (val : NF free) -> (alt : CaseAlt' t more) ->
             Core (Subset (AltOutcome t free more) (AltRuns src defs topopts env asked loc opts fc stk val alt))
    tryAlt env asked loc opts fc stk val alt with (altView opts env val alt) proof view
      _ | ThroughDot tm = do Element tm' ro <- opened tm
                             Element res run <- tryAlt env asked loc opts fc stk tm' alt
                             pure (Element res (ViaDot view ro run))
      _ | Fields args' args sc with (caseBound args' args loc) proof bound
        _ | Nothing = pure (Element (Matched (StuckWith Rigid loc)) (ViaFields view bound))
        _ | Just loc' = do Element w run <- evalTree env loc' opts fc stk sc
                           pure (Element (Matched (outerWalked args w)) (ViaBound view bound run))
      _ | Subtree sc = do Element w run <- evalTree env loc opts fc stk sc
                          pure (Element (Matched w) (ViaSubtree view run))
      _ | DelayParts {tyn} {argn} ty arg sc
          = do Element w run <- evalTree env (ConsL ty (ConsL arg loc)) opts fc stk sc
               pure (Element (Matched (outerWalked [tyn, argn] w)) (ViaDelay view run))
      _ | Misses = pure (Element Missed (ViaMiss view))
      _ | Stuck = pure (Element (Matched (StuckWith (rebase asked (blockerOf env val)) loc)) (ViaStuck view))

    findAlt : {auto c : Ref Ctxt Defs} ->
              {args, free : _} -> {0 t : Scoped} ->
              (env : Env Term free) -> (asked : AskedOf) ->
              (loc : LocalEnv free args) -> (opts : Evaluation) -> (fc : FC) ->
              (stk : Stack free) -> (val : NF free) -> (alts : List (CaseAlt' t args)) ->
              Core (Subset (Walked t free args) (AltsRun src defs topopts env asked loc opts fc stk val alts))
    findAlt env asked loc opts fc stk val [] = do
      log "eval.casetree.stuck" 2 "Ran out of alternatives"
      pure (Element (StuckWith Rigid loc) NoneLeft)
    findAlt env asked loc opts fc stk val (x :: xs)
         = do Element (Matched w) run <- tryAlt env asked loc opts fc stk val x
                | Element Missed run => do Element w' run' <- findAlt env asked loc opts fc stk val xs
                                           pure (Element w' (Next run run'))
              case w of
                StuckWith _ _ => logC "eval.casetree.stuck" 5 $ do
                                   val <- toFullNames val
                                   alt <- matched x
                                   pure $ "Got stuck matching \{show val} against \{alt}"
                AtLeaf _ => pure ()
              pure (Element w (Taken run))

    evalTree : {auto c : Ref Ctxt Defs} ->
               {args, free : _} -> {0 t : Scoped} -> (env : Env Term free) -> (loc : LocalEnv free args) ->
               (opts : Evaluation) -> (fc : FC) ->
               (stk : Stack free) -> (tree : CaseTree' t args) ->
               Core (Subset (Walked t free args) (TreeRuns src defs topopts env loc opts fc stk tree))
    evalTree env loc opts fc stk (Case {name} idx x _ alts)
      = do Element xval0 rx <- evalLocal Leaf env fc Nothing idx (embedIsVar x) [] loc id
           Element xval1 ro <- opened xval0
           Element xval ru <- unfolded src env xval1
           -- we have not defined quote yet (it depends on eval itself) so we show the NF
           -- i.e. only the top-level constructor.
           logC "eval.casetree" 5 $ do
             xval <- toFullNames xval
             pure "Evaluated \{show name} to \{show xval}"
           Element res ra <- findAlt env (localAsked idx x loc) (updateLocal {ext = Scope.empty} opts env idx (embedIsVar x) loc xval)
                                     opts fc stk xval alts
           pure (Element res (TCase rx ro ru ra))
    evalTree env loc opts fc stk (STerm _ tm)
          = pure (Element (AtLeaf $ MkReached loc tm) TLeaf)
    evalTree env loc opts fc stk Unmatched = pure (Element (StuckWith Rigid loc) TUnmatched)
    evalTree env loc opts fc stk Impossible = pure (Element (StuckWith Rigid loc) TImpossible)

    -- A `let` the evaluation shares, opened where a reader takes the value
    -- apart: its scope, read with the `let`'s value, as the value put in
    -- would have been read.
    opened : {auto c : Ref Ctxt Defs} -> {free : _} -> (val : NF free) ->
             Core (Subset (NF free) (OpenedRuns src defs topopts val))
    opened val with (sharedView topopts val)
      opened (NBind fc x (Let lfc r v ty) sc) | SharedLet shares
          = do Element v' rs <- scopeRun defs src sc v
               Element w ro <- opened v'
               pure (Element w (OShared shares rs ro))
      opened val | NotShared notShared = pure (Element val (OAsItIs notShared))

    -- An implementation that normalising a type over a fixed table keeps
    -- folded (`unfoldsEntry`), unfolded where a match takes it apart, as
    -- `evalRef` would otherwise.
    unfolded : {auto c : Ref Ctxt Defs} -> {free : _} -> (from : Source) -> (env : Env Term free) -> (val : NF free) ->
               Core (Subset (NF free) (UnfoldedRuns from defs topopts env val))
    unfolded from env val with (foldsView from topopts val)
      unfolded (Fixed tbl) env (NApp fc (NRef (StuckOn b) n) args) | Unfoldable forTypes
          = implementationRun defs topopts tbl env fc b n args forTypes
      unfolded from env val | Kept folds = pure (Element val (UAsItIs folds))

    -- A primitive applied to a stack: short of its operands, it waits for
    -- them; applied to more, it stays; applied to exactly them, they are
    -- evaluated and computed by the evaluation's table where the table
    -- computes it, and otherwise it stays over them as read
    -- (`operationBlocker`).
    evalOp : {auto c : Ref Ctxt Defs} ->
             {arity, free : _} ->
             (env : Env Term free) -> (s : Stays free) ->
             (fn : Vect arity (NF free) -> Maybe (NF free)) ->
             (stk : Stack free) ->
             {0 r : NF free -> Type} ->
             (0 lift : {v : NF free} -> OpRuns src defs topopts env s fn stk v -> r v) ->
             Core (Subset (NF free) r)
    evalOp {arity} env s fn stk lift with (takeLocated arity stk) proof taken
      _ | ShortOf more = pure (Element (stuckValue s (UnderApplied more) stk) (lift (OShort taken)))
      _ | SplitAt ops (_ :: _) = pure (Element (stuckValue s Rigid stk) (lift (OOver taken)))
      _ | SplitAt ops [] = do Element vs rargs <- argsRun (closuresOf ops)
                              pure (outcome vs rargs)
        where
          outcome : (vs : Vect arity (NF free)) -> (0 _ : ArgsRun src defs topopts (closuresOf ops) vs) -> Subset (NF free) r
          outcome vs rargs with (fn vs) proof result
            _ | Just v = Element v (lift (OComputed taken rargs result))
            _ | Nothing = Element (stuckValue s (operationBlocker topopts env (askedOf s stk) vs) (readOperands topopts env ops vs))
                                  (lift (OUncomputed taken rargs result))

    -- A definition the evaluation runs, before its walk: a function on
    -- naturals computed on its operands' counts where it can be
    -- (`NaturalTry`). Its operands are read in order, as an Agda or Lean
    -- kernel evaluates a builtin's on naturals, as far as the first that is
    -- not a closed natural: one past it cannot make the function
    -- computable, and evaluating it would cost its body's own reading of it
    -- again (a sum stuck on a variable would evaluate its other operand to
    -- its depth). Its walk starts from them as the run left them.
    naturalTry : {auto c : Ref Ctxt Defs} -> {free : _} ->
                 (env : Env Term free) -> (fc : FC) -> (n : Name) -> (flags : List DefFlag) -> (stk : Stack free) ->
                 Core (Subset (Either (NF free) (Stack free)) (NaturalTry src defs topopts env fc n flags stk))
    naturalTry env fc n flags stk with (naturalOf flags) proof isOp
      _ | Nothing = pure (Element (Right stk) (NoOperation isOp))
      _ | Just (op ** cons) with (operandsOf op stk) proof taken
        _ | Nothing = pure (Element (Right stk) (NotExactly isOp taken))
        _ | Just (ops, rest) = do Element r rr <- operandsRun (operandKind op) (closuresOf ops)
                                  pure (outcome r rr)
          where
            outcome : (r : OperandsRead (operandKind op) (operands op) free) ->
                      (0 _ : OperandsRun src defs topopts (operandKind op) (closuresOf ops) r) ->
                      Subset (Either (NF free) (Stack free)) (NaturalTry src defs topopts env fc n flags stk)
            outcome (AllRead os vs) rr with (naturalResult fc n op cons os) proof result
              _ | Just v = Element (Left v) (Computed isOp taken rr result)
              _ | Nothing = Element (Right (operandsStack topopts env ops (evaluated vs) rest)) (Uncomputed isOp taken rr result)
            outcome (ReadTo ss) rr = Element (Right (operandsStack topopts env ops ss rest)) (Unread isOp taken rr)

    -- An operation's operands evaluated in order, each once, as far as the
    -- first whose value it does not read (no traverse for Vect in Core).
    operandsRun : {auto c : Ref Ctxt Defs} -> {free : _} -> (k : OperandKind) ->
                  (cls : Vect n (Closure free)) -> Core (Subset (OperandsRead k n free) (OperandsRun src defs topopts k cls))
    operandsRun k [] = pure (Element (AllRead [] []) ReadDone)
    operandsRun k (cl :: cls) = do Element v0 rv <- closureRun defs src cl
                                   Element v ro <- opened v0
                                   operandNext k cl cls v rv ro

    -- An operand's value, read on to the next operand where it is what the
    -- operation reads, and otherwise where the reading stops.
    operandNext : {auto c : Ref Ctxt Defs} -> {free : _} -> {0 m : Nat} -> {0 v0 : NF free} -> (k : OperandKind) ->
                  (0 cl : Closure free) -> (cls : Vect m (Closure free)) -> (v : NF free) ->
                  (0 _ : ClosureRuns src defs cl v0) -> (0 _ : OpenedRuns src defs topopts v0 v) ->
                  Core (Subset (OperandsRead k (S m) free) (OperandsRun src defs topopts k (cl :: cls)))
    operandNext k cl cls v rv ro with (operandValue k v) proof reads
      _ | Just o = do Element r rr <- operandsRun k cls
                      pure (Element (readFirst o v r) (ReadNext rv ro reads rr))
      _ | Nothing = pure (Element (ReadTo (Evaluated v :: unevaluated cls)) (ReadStops rv ro reads))

    -- Each closure of a vector evaluated, in order (no traverse for Vect
    -- in Core).
    argsRun : {auto c : Ref Ctxt Defs} -> {free : _} ->
              (cls : Vect n (Closure free)) -> Core (Subset (Vect n (NF free)) (ArgsRun src defs topopts cls))
    argsRun [] = pure (Element [] ArgsDone)
    argsRun (c :: cs) = do Element v0 rv <- closureRun defs src c
                           Element v ro <- opened v0
                           Element vs rvs <- argsRun cs
                           pure (Element (v :: vs) (ArgsNext rv ro rvs))

-- Make sure implicit argument order is right... 'vars' is used so we'll
-- write it explicitly, but it does appear after the parameters in 'eval'!
evalRun {vars} defs opts src = eval {vars} defs opts src

applyRun {free} defs opts src = applyToStack {free} defs opts src

closureRun defs src (MkClosure o opts locs env tm)
    = eval defs opts src o env locs tm [] (\y => CTerm y)
closureRun defs src (MkNFClosure opts env nf)
    = applyToStack defs opts src env nf [] (\y => CValue y)
closureRun defs src (MkNatClosure m i)
    = pure (Element (natValue EmptyFC m (i - 1)) CNatural)
closureRun defs src (MkReadClosure applied opts env nf)
    = applyToStack defs opts src env nf [] (\y => CRead y)
closureRun defs src (MkSharedClosure _ val)
    = do Element v rv <- closureRun defs src val
         pure (Element v (CShared rv))

scopeRun defs src (Evaluating o opts env locs scope stk) arg
    = eval defs opts src o env (ConsL arg locs) scope stk (\y => SEvaluating y)
scopeRun defs src (Applied defs' opts env sc stk) arg
    = do Element v' run <- scopeRun defs src sc arg
         applyToStack defs' opts src env v' stk (\y => SApplied run y)
scopeRun defs src (Sharing o opts env locs val scope stk) arg
    = eval defs opts src o env (ConsL (MkSharedClosure arg val) locs) scope stk (\y => SSharing y)

-- A definition the live context holds that the run walks, applied to a
-- stack (`DefRuns`): a function on naturals computed on its operands'
-- counts where it can be; otherwise its case tree walked as its body gives
-- it, from the stack its run left, to a leaf, which is evaluated, or to a
-- stop, where it stays over its arguments as the walk left them.
defRun : {auto c : Ref Ctxt Defs} ->
         {free : _} -> (defs : Defs) -> (opts : Evaluation) ->
         (env : Env Term free) -> (s : Stays free) ->
         (flags : List DefFlag) -> (args : Scope) -> (body : Body args) ->
         (stk : Stack free) ->
         {0 r : NF free -> Type} ->
         (0 lift : {v : NF free} -> DefRuns defs opts env s flags args body stk v -> r v) ->
         Core (Subset (NF free) r)
defRun defs opts env s flags args body stk lift
    = do Element tried rt <- naturalTry defs opts Live env (staysFC s) (staysName s) flags stk
         walked tried rt
  where
    -- The value a function on naturals computed, or the walk of the
    -- definition's tree from where its run left the stack.
    walked : (tried : Either (NF free) (Stack free)) -> (0 _ : NaturalTry Live defs opts env (staysFC s) (staysName s) flags stk tried) ->
             Core (Subset (NF free) r)
    walked (Left v) rt = pure (Element v (lift (DNatural rt)))
    walked (Right start) rt with (argsFromStack args start) proof given
      _ | ShortBy more
          = do logC "eval.def.underapplied" 50 $ do
                 n <- toFullNames (staysName s)
                 pure "Cannot reduce under-applied \{show n}"
               pure (Element (stuckValue s (UnderApplied more) start) (lift (DUnderApplied rt given)))
      _ | AllGiven fcs locs rest
          = do countWork { definitionRuns $= S }
               walkTree body (\leaf, tree =>
                 do Element (AtLeaf (MkReached newLoc leafAt)) run <- evalTree defs opts Live env locs opts (staysFC s) rest tree
                      | Element (StuckWith b locs') run =>
                          do logC "eval.def.stuck" 50 $ do
                               n <- toFullNames (staysName s)
                               pure "evalTree failed on \{show n}"
                             pure (Element (stuckValue s b (respine fcs locs' rest)) (lift (DStuckTree rt given run)))
                    tm <- leafTerm leaf leafAt
                    evalRun defs opts Live Leaf env newLoc tm rest (\y => lift (DLeaf rt given run y)))

-- An entry of a fixed table the run walks, applied to a stack
-- (`EntryRuns`), as `defRun` walks the live context's: its case tree the
-- one the table decoded, its leaves terms as held; short of arguments,
-- its eta-expansion where a type's normalisation reads it so.
entryRun : {auto c : Ref Ctxt Defs} ->
           {free : _} -> (defs : Defs) -> (opts : Evaluation) -> (tbl : Table) ->
           (env : Env Term free) -> (s : Stays free) ->
           (e : Decoded) -> (tf : DefTree (definition e.global)) -> (stk : Stack free) ->
           {0 r : NF free -> Type} ->
           (0 lift : {v : NF free} -> EntryRuns tbl defs opts env s e tf stk v -> r v) ->
           Core (Subset (NF free) r)
entryRun defs opts tbl env s e tf stk lift
    = do Element tried rt <- naturalTry defs opts (Fixed tbl) env (staysFC s) (staysName s) (flags e.global) stk
         walked tried rt
  where
    -- The value a function on naturals computed, or the walk of the
    -- entry's tree from where its run left the stack.
    walked : (tried : Either (NF free) (Stack free)) ->
             (0 _ : NaturalTry (Fixed tbl) defs opts env (staysFC s) (staysName s) (flags e.global) stk tried) ->
             Core (Subset (NF free) r)
    walked (Left v) rt = pure (Element v (lift (ENatural rt)))
    walked (Right start) rt with (argsFromStack tf.args start) proof given
      _ | ShortBy more with (underApplied opts e.typeComputes s e.global.type env more start) proof expanded
        _ | Left b = pure (Element (stuckValue s b start) (lift (EUnderApplied rt given expanded)))
        _ | Right v = pure (Element v (lift (EEtaExpands rt given expanded)))
      _ | AllGiven fcs locs rest
          = do countWork { definitionRuns $= S }
               Element (AtLeaf (MkReached newLoc leaf)) run <- evalTree defs opts (Fixed tbl) env locs opts (staysFC s) rest tf.tree
                 | Element (StuckWith b locs') run =>
                     pure (Element (stuckValue s b (respine fcs locs' rest)) (lift (EStuckTree rt given run)))
               evalRun defs opts (Fixed tbl) Leaf env newLoc (ownScope leaf) rest (\y => lift (ELeaf rt given run y))

-- What a run does by what it decided of a reference (`DecisionRuns`): a
-- primitive that computes something is reduced where a definition would
-- be, by the evaluation's table (`primitiveTable`): a mode that only
-- reduces leaves it applied, as it leaves a function or a 'let', so that
-- elaboration does not replace a primitive applied to constants in the
-- term it checks with this compiler's own result, which need not be what
-- the backend computes; such a mode still reduces believe_me, which
-- computes nothing (coercionOp). Where only the primitives every backend
-- computes alike may run (a literal's conversion, normalisePrims), the
-- others stay applied too.
decisionRun : {auto c : Ref Ctxt Defs} ->
              {free : _} -> (defs : Defs) -> (opts : Evaluation) -> (src : Source) ->
              (env : Env Term free) -> (s : Stays free) -> (stk : Stack free) -> (d : Decided src) ->
              {0 r : NF free -> Type} ->
              (0 lift : {v : NF free} -> DecisionRuns src defs opts env s stk d v -> r v) ->
              Core (Subset (NF free) r)
decisionRun defs opts src env s stk (Withheld b) lift
    = pure (Element (stuckValue s b stk) (lift RWithheld))
decisionRun defs opts src env s stk (Answered (Literal m i)) lift
    = pure (Element (natValue (staysFC s) m i) (lift RLiteral))
decisionRun defs opts Live env s stk (Answered (WalksLive flags args body)) lift
    = defRun defs opts env s flags args body stk (\y => lift (RWalks y))
decisionRun defs opts (Fixed tbl) env s stk (Answered (WalksEntry e tf)) lift
    = entryRun defs opts tbl env s e tf stk (\y => lift (REntry y))
decisionRun defs opts src env s stk (Answered (Computes op)) lift
    = evalOp defs opts src env s (primitiveTable opts op) stk (\y => lift (RComputes y))

funcRefRun defs opts src env s stk lift
    = do Element d decides <- refDecision defs opts src (askedOf s stk)
         decisionRun defs opts src env s stk d (\y => lift (FDecided decides y))

implementationRun defs opts tbl env fc b n args forTypes with (implementationIn tbl n) proof impl
  _ | Nothing = pure (Element (NApp fc (NRef (StuckOn b) n) args) (UFixedStays forTypes impl))
  _ | Just (e ** _)
      = let Element d decides = entryDecision tbl opts (askedOf (NameStays fc n) args) e in
        decisionRun defs opts (Fixed tbl) env (NameStays fc n) args d (\y => UFixed forTypes impl decides y)

||| A closure evaluated, applied to nothing, in the live context.
export
evalClosure : {auto c : Ref Ctxt Defs} ->
              {free : _} -> Defs -> Closure free -> Core (NF free)
evalClosure defs cl = (.fst) <$> closureRun defs Live cl

export
evalArg : {auto c : Ref Ctxt Defs} -> {free : _} -> Defs -> Closure free -> Core (NF free)
evalArg defs c = evalClosure defs c

||| A binder's scope applied to the argument the binder binds
||| (`ScopeClosure`), in the live context: what every reader of a binder's
||| value does with its scope.
export
applyScope : {auto c : Ref Ctxt Defs} ->
             {free : _} -> Defs -> ScopeClosure free -> Closure free -> Core (NF free)
applyScope defs sc arg = (.fst) <$> scopeRun defs Live sc arg

||| A term evaluated at an evaluation and a source, with the run it took.
export
normalRun : {auto c : Ref Ctxt Defs} ->
            {vars : _} -> (defs : Defs) -> (opts : Evaluation) -> (src : Source) ->
            (env : Env Term vars) -> (tm : Term vars) ->
            Core (Subset (NF vars) (Evaluates src defs opts Whole env LocalEnv.empty tm []))
normalRun defs opts src env tm = eval defs opts src Whole env LocalEnv.empty tm [] id

export
nf : {auto c : Ref Ctxt Defs} ->
     {vars : _} ->
     Defs -> Env Term vars -> Term vars -> Core (NF vars)
nf defs env tm = (.fst) <$> normalRun defs defaultOpts Live env tm

export
nfOpts : {auto c : Ref Ctxt Defs} ->
         {vars : _} ->
         Evaluation -> Defs -> Env Term vars -> Term vars -> Core (NF vars)
nfOpts opts defs env tm = (.fst) <$> normalRun defs opts Live env tm

export
gnf : {vars : _} ->
      Env Term vars -> Term vars -> Glued vars
gnf env tm
    = MkGlue True
             (pure tm)
             (\c => do defs <- get Ctxt
                       nf defs env tm)

||| A binder's unweakened term in a defining tail scope `tail` (`pref ++ tail = vars`),
||| evaluated directly in `env` via `Outer.Tail` without copying its AST;
||| `weakenNs` runs only if `getTerm` is forced.
export
gnfTail : {0 pref, tail : Scope} -> {vars : Scope} ->
          (0 same : pref ++ tail = vars) ->
          (shift : SizeOf pref) ->
          Env Term vars -> Term tail -> Glued vars
gnfTail same shift env tm
    = MkGlue True
             (pure (rewrite sym same in weakenNs shift tm))
             (\c => do defs <- get Ctxt
                       (.fst) <$> eval defs defaultOpts Live (Tail shift same) env LocalEnv.empty tm [] id)

||| A closed term evaluated in an outer scope without copying its AST into
||| that scope (`Leaf` leaves the outer environment out of the term's scope).
export
evalClosed : {auto c : Ref Ctxt Defs} ->
             {vars : _} ->
             Defs -> Evaluation -> Env Term vars -> ClosedTerm -> Core (NF vars)
evalClosed defs opts env tm
    = (.fst) <$> eval defs opts Live Leaf env LocalEnv.empty tm [] id

||| A closed term normalised in an outer scope without copying its AST.
export
nfClosed : {auto c : Ref Ctxt Defs} ->
           {vars : _} ->
           Defs -> Env Term vars -> ClosedTerm -> Core (NF vars)
nfClosed defs env tm = evalClosed defs defaultOpts env tm

||| A glued closed term in an outer scope: `getNF` evaluates the closed term
||| directly (`nfClosed`) and `embed` copies the AST only if `getTerm` is forced.
export
gnfClosed : {vars : _} ->
            Env Term vars -> ClosedTerm -> Glued vars
gnfClosed env tm
    = MkGlue True
             (do t <- pure tm
                 pure (embed t))
             (\c => do defs <- get Ctxt
                       nfClosed defs env tm)

||| A closed type evaluated with leading `Pi` binders instantiated to `args`,
||| without copying its AST into `vars`.
export
nfClosedWith : {auto c : Ref Ctxt Defs} ->
               {vars : _} ->
               Defs -> Env Term vars -> List (Term vars) -> ClosedTerm -> Core (NF vars)
nfClosedWith defs env args tm = go LocalEnv.empty args tm
  where
    go : {inner : _} ->
         LocalEnv vars inner -> List (Term vars) -> Term inner -> Core (NF vars)
    go locs [] sc
        = (.fst) <$> eval defs defaultOpts Live Leaf env locs (ownScope sc) [] id
    go locs (a :: as) (Bind _ x (Pi {}) sc)
        = go (ConsL (toClosure defaultOpts env a) locs) as sc
    go locs as (Bind _ x (Let _ _ val _) sc)
        = go (ConsL (mkClosure Leaf defaultOpts locs env (ownScope val)) locs) as sc
    go locs _ sc
        = (.fst) <$> eval defs defaultOpts Live Leaf env locs (ownScope sc) [] id

||| A glued closed type with leading `Pi` binders instantiated to `args`:
||| `getNF` runs `nfClosedWith` without copying `tm`, and `embed` + `useVars`
||| run only if `getTerm` is forced.
export
gnfClosedWith : {vars : _} ->
                Env Term vars -> List (Term vars) -> ClosedTerm -> Glued vars
gnfClosedWith env [] tm = gnfClosed env tm
gnfClosedWith env args tm
    = MkGlue True
             (do t <- pure tm
                 pure (useVars args (embed t)))
             (\c => do defs <- get Ctxt
                       nfClosedWith defs env args tm)
  where
    useVars : {vs : _} -> List (Term vs) -> Term vs -> Term vs
    useVars [] sc = sc
    useVars (a :: as) (Bind bfc n (Pi fc c _ ty) sc)
        = Bind bfc n (Let fc c a ty) (useVars (map weaken as) sc)
    useVars as (Bind bfc n (Let fc c v ty) sc)
        = Bind bfc n (Let fc c v ty) (useVars (map weaken as) sc)
    useVars _ sc = sc

export
gType : FC -> Name -> Glued vars
gType fc u = MkGlue True (pure (TType fc u)) (const (pure (NType fc u)))

export
gErased : FC -> Glued vars
gErased fc = MkGlue True (pure (Erased fc Placeholder)) (const (pure (NErased fc Placeholder)))

-- A value read again, applied to nothing, in the context as it is now:
-- what is run again is what a blocker the value holds says is lifted
-- (`blockerRead`), as a stored constraint is read again once its unknowns
-- may have been solved.
export
continueNF : {auto c : Ref Ctxt Defs} ->
             {vars : _} ->
             Defs -> Env Term vars -> NF vars -> Core (NF vars)
continueNF defs env stuck
   = (.fst) <$> applyToStack defs defaultOpts Live env stuck [] id
