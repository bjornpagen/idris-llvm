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

import Data.DPair
import Data.List.Quantifiers
import Data.Vect
import Libraries.Data.List.SizeOf

-- The evaluator runs whatever a term computes, and Idris's theory is not
-- strongly normalising, so it is covering.
%default covering

------------------------------------------------------------------------------
-- Closures
------------------------------------------------------------------------------

||| A closure of a term in an environment, with no local of its own.
public export
toClosure : Evaluation -> Env Term outer -> Term outer -> Closure outer
toClosure ev env tm = MkClosure Whole ev LocalEnv.empty env tm

------------------------------------------------------------------------------
-- Mutual entry points between the evaluator and definition dispatch
------------------------------------------------------------------------------

evalRun : {auto c : Ref Ctxt Defs} ->
          {0 free, vars, ext : Scope} ->
          (defs : Defs) -> (ev : Evaluation) -> (src : Source) -> (o : Outer free ext) ->
          (env : Env Term free) -> (locs : LocalEnv free vars) ->
          (tm : Term (vars ++ ext)) -> (stk : Stack free) ->
          {0 r : NF free -> Type} ->
          (0 lift : {v : NF free} -> Evaluates src defs ev o env locs tm stk v -> r v) ->
          Core (Subset (NF free) r)

applyRun : {auto c : Ref Ctxt Defs} ->
           {0 free : Scope} -> (defs : Defs) -> (ev : Evaluation) -> (src : Source) ->
           (env : Env Term free) -> (nf : NF free) -> (stk : Stack free) ->
           {0 r : NF free -> Type} ->
           (0 lift : {v : NF free} -> Applies src defs ev env nf stk v -> r v) ->
           Core (Subset (NF free) r)

||| A closure evaluated, applied to nothing, with the run it took.
export
closureRun : {auto c : Ref Ctxt Defs} ->
             {0 free : Scope} -> (defs : Defs) -> (src : Source) -> (cl : Closure free) ->
             Core (Subset (NF free) (ClosureRuns src defs cl))

||| A binder's scope applied to the argument the binder binds
||| (`ScopeClosure`), with the run it took: what every reader of a binder's
||| value does with its scope.
export
scopeRun : {auto c : Ref Ctxt Defs} ->
           {0 free : Scope} -> (defs : Defs) -> (src : Source) -> (sc : ScopeClosure free) -> (arg : Closure free) ->
           Core (Subset (NF free) (ScopeRuns src defs sc arg))

funcRefRun : {auto c : Ref Ctxt Defs} ->
             {0 free : Scope} -> (defs : Defs) -> (ev : Evaluation) -> (src : Source) ->
             (env : Env Term free) -> (s : Stays free) -> (stk : Stack free) ->
             {0 r : NF free -> Type} ->
             (0 lift : {v : NF free} -> FuncRuns src defs ev env s stk v -> r v) ->
             Core (Subset (NF free) r)

implementationRun : {auto c : Ref Ctxt Defs} ->
                    {0 free : Scope} -> (defs : Defs) -> (ev : Evaluation) -> (tbl : Table) ->
                    (env : Env Term free) -> (loc : FC) -> (b : Blocker) -> (n : Name) -> (args : Stack free) ->
                    (0 forTypes : ev.unfolding = ForTypes) ->
                    Core (Subset (NF free) (UnfoldedRuns (Fixed tbl) defs ev env (NApp loc (NRef (StuckOn b) n) args)))

blockerRead : {auto c : Ref Ctxt Defs} ->
              {0 free : Scope} -> (defs : Defs) -> (ev : Evaluation) -> (src : Source) ->
              (b : Blocker) -> (stk : Stack free) ->
              Core (Reading src defs ev b stk)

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
-- Core evaluator: one path for terms, stacks, locals, and case trees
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
           {0 free, vars, ext : Scope} ->
           (o : Outer free ext) ->
           (env : Env Term free) -> (locs : LocalEnv free vars) ->
           (tm : Term (vars ++ ext)) -> (stk : Stack free) ->
           {0 r : NF free -> Type} ->
           (0 lift : {v : NF free} -> Evaluates src defs topopts o env locs tm stk v -> r v) ->
           Core (Subset (NF free) r)
    eval o env locs (Local loc mrig idx prf) stk lift
        = evalLocal o env loc mrig idx prf stk locs (\y => lift (ELocal y))
    eval o env locs (Ref loc nt fn) stk lift
        = evalRef env loc nt fn stk (\y => lift (ERef y))
    eval o env locs (Meta loc name idx args) stk lift
        = evalMeta env loc name idx (metaArgs o topopts locs env args) stk (\y => lift (EMeta y))
    eval o env locs (Bind loc x b scope) stk lift with (bindView b stk)
      eval o env locs (Bind loc x (Lam lfc q p ty) scope) (thunk :: rest) lift | ApplyLam lfc q p ty thunk rest with (keepsApplied topopts.running) proof shares
        _ | False = eval o env (ConsL (snd thunk) locs) scope rest (\y => lift (ELam shares y))
        _ | True = pure (Element (NBind loc x (Let lfc q (snd thunk) (mkClosure o topopts locs env ty))
                                        (Sharing (snd thunk) (Evaluating o topopts env locs scope rest)))
                                 (lift (ELamShared shares)))
      eval o env locs (Bind loc x (Let lfc q val ty) scope) stk lift | HandleLet lfc q val ty
          = evalLet o env locs loc x lfc q val ty scope stk lift
      eval o env locs (Bind loc x b scope) stk lift | FloatBinder fl
          = pure (Element (NBind loc x (closeBinder o topopts locs env b)
                                 (Evaluating o topopts env locs scope stk))
                          (lift (EBinder fl)))
    eval o env locs (App loc fn arg) stk lift
        = eval o env locs fn ((loc, mkClosure o topopts locs env arg) :: stk) (\y => lift (EApp y))
    eval o env locs (As loc s n tm) stk lift with (topopts.asPatterns) proof asp
      _ | RemovesAs = eval o env locs tm stk (\y => lift (EAsRemoved asp y))
      _ | KeepsAs = do Element n' rn <- eval o env locs n stk id
                       Element tm' rt <- eval o env locs tm stk id
                       pure (Element (NAs loc s n' tm') (lift (EAsKept asp rn rt)))
    eval o env locs (TDelayed loc q ty) stk lift
        = do Element ty' rty <- eval o env locs ty stk id
             pure (Element (NDelayed loc q ty') (lift (EDelayed rty)))
    eval o env locs (TDelay loc q ty tm) stk lift
        = pure (Element (NDelay loc q (mkClosure o topopts locs env ty)
                                (mkClosure o topopts locs env tm))
                        (lift EDelay))
    eval o env locs (TForce loc q tm) stk lift
        = do Element tm0 rtm <- eval o env locs tm [] id
             Element tm' ro <- opened tm0
             case forcedView tm' of
               IsADelay _ _ _ arg =>
                 evalLocClosure stk arg (\y => lift (EForced rtm ro y))
               NotADelay notDelay =>
                 pure (Element (NForce loc q tm' stk) (lift (EForceStuck rtm ro notDelay)))
    eval o env locs (PrimVal loc k) stk lift = pure (Element (NPrimVal loc k) (lift EPrimVal))
    eval o env locs (Erased loc Placeholder) stk lift = pure (Element (NErased loc Placeholder) (lift EPlaceholder))
    eval o env locs (Erased loc Impossible) stk lift = pure (Element (NErased loc Impossible) (lift EImpossible))
    eval o env locs (Erased loc (Dotted t)) stk lift
        = do Element t' rt <- eval o env locs t stk id
             pure (Element (NErased loc (Dotted t')) (lift (EDotted rt)))
    eval o env locs (TType loc u) stk lift = pure (Element (NType loc u) (lift EType))

    evalLet : {auto c : Ref Ctxt Defs} ->
              {0 free, vars, ext : Scope} ->
              (o : Outer free ext) ->
              (env : Env Term free) -> (locs : LocalEnv free vars) ->
              (loc : FC) -> (x : Name) -> (lfc : FC) -> (q : RigCount) ->
              (val, ty : Term (vars ++ ext)) -> (scope : Term (x :: (vars ++ ext))) ->
              (stk : Stack free) ->
              {0 r : NF free -> Type} ->
              (0 lift : {v : NF free} -> Evaluates src defs topopts o env locs (Bind loc x (Let lfc q val ty) scope) stk v -> r v) ->
              Core (Subset (NF free) r)
    evalLet o env locs loc x lfc q val ty scope stk lift with (letHandling topopts.running) proof handling
      _ | Keeps
          = pure (Element (NBind loc x (Let lfc q (mkClosure o topopts locs env val) (mkClosure o topopts locs env ty))
                                 (Evaluating o topopts env locs scope stk))
                          (lift (ELetKept handling)))
      _ | Shares
          = pure (Element (NBind loc x (Let lfc q (mkClosure o topopts locs env val) (mkClosure o topopts locs env ty))
                                 (Sharing (mkClosure o topopts locs env val) (Evaluating o topopts env locs scope stk)))
                          (lift (ELetShared handling)))
      _ | PutsIn
          = eval o env (ConsL (mkClosure o topopts locs env val) locs) scope stk (\y => lift (ELetPutIn handling y))

    -- Apply an evaluated argument (perhaps cached from an earlier evaluation)
    -- to a stack.
    applyToStack : {auto c : Ref Ctxt Defs} ->
                   {0 free : Scope} ->
                   (env : Env Term free) -> (nf : NF free) -> (stk : Stack free) ->
                   {0 r : NF free -> Type} ->
                   (0 lift : {v : NF free} -> Applies src defs topopts env nf stk v -> r v) ->
                   Core (Subset (NF free) r)
    applyToStack env (NBind loc x b sc) stk lift with (bindView b stk)
      applyToStack env (NBind loc x (Lam lfc q p ty) sc) (arg :: rest) lift | ApplyLam lfc q p ty arg rest with (keepsApplied topopts.running) proof shares
        _ | False = do Element arg' ra <- scopeRun defs src sc (snd arg)
                       applyToStack env arg' rest (\y => lift (ALam shares ra y))
        _ | True = pure (Element (NBind loc x (Let lfc q (snd arg) ty) (Applied defs topopts env (Sharing (snd arg) sc) rest))
                                 (lift (ALamShared shares)))
      applyToStack env (NBind loc x (Let lfc q val ty) sc) stk lift | HandleLet lfc q val ty
          = applyLet env loc x lfc q val ty sc stk lift
      applyToStack env (NBind loc x b sc) stk lift | FloatBinder fl
          = pure (Element (NBind loc x b (Applied defs topopts env sc stk)) (lift (ABinder fl)))
    applyToStack env (NApp loc (NRef BoundName n) args) stk lift
        = pure (Element (NApp loc (NRef BoundName n) (args ++ stk)) (lift ABound))
    -- A defined name's run that stopped is run again only where what
    -- stopped it is lifted for this reader (`blockerRead`); otherwise the
    -- new arguments are put after the spine it left.
    applyToStack env (NApp loc (NRef (StuckOn b) n) args) stk lift
        = do read <- blockerRead defs topopts src b stk
             case read of
               StillHeld b' holds =>
                 pure (Element (NApp loc (NRef (StuckOn b') n) (args ++ stk)) (lift (AStays holds)))
               Released lifts =>
                 funcRefRun defs topopts src env (NameStays loc n) (args ++ stk) (\y => lift (ARuns lifts y))
    applyToStack env (NApp loc (NLocal mrig idx p) args) stk lift
        = evalLocal Whole env loc mrig _ p (args ++ stk) LocalEnv.empty (\y => lift (ALocal y))
    applyToStack env (NApp loc (NMeta n i args) args') stk lift
        = evalMeta env loc n i args (args' ++ stk) (\y => lift (AMeta y))
    applyToStack env (NDCon loc n t a args) stk lift
        = pure (Element (NDCon loc n t a (args ++ stk)) (lift ADCon))
    applyToStack env (NTCon loc n a args) stk lift
        = pure (Element (NTCon loc n a (args ++ stk)) (lift ATCon))
    applyToStack env (NAs loc s p t) stk lift with (topopts.asPatterns) proof asp
      _ | RemovesAs = applyToStack env t stk (\y => lift (AAsRemoved asp y))
      _ | KeepsAs = do Element p' rp <- applyToStack env p [] id
                       Element t' rt <- applyToStack env t stk id
                       pure (Element (NAs loc s p' t') (lift (AAsKept asp rp rt)))
    applyToStack env (NDelayed loc q tm) stk lift
        = do Element tm' rtm <- applyToStack env tm stk id
             pure (Element (NDelayed loc q tm') (lift (ADelayed rtm)))
    applyToStack env nf@(NDelay {}) stk lift
        = pure (Element nf (lift ADelay))
    applyToStack env (NForce loc q tm args) stk lift
        = do Element tm0 rtm <- applyToStack env tm [] id
             Element tm' ro <- opened tm0
             case forcedView tm' of
               IsADelay _ _ _ arg =>
                 evalLocClosure (args ++ stk) arg (\y => lift (AForced rtm ro y))
               NotADelay notDelay =>
                 pure (Element (NForce loc q tm' (args ++ stk)) (lift (AForceStuck rtm ro notDelay)))
    applyToStack env nf@(NPrimVal {}) _ lift = pure (Element nf (lift APrimVal))
    applyToStack env (NErased loc Placeholder) stk lift = pure (Element (NErased loc Placeholder) (lift APlaceholder))
    applyToStack env (NErased loc Impossible) stk lift = pure (Element (NErased loc Impossible) (lift AImpossible))
    applyToStack env (NErased loc (Dotted t)) stk lift
        = do Element t' rt <- applyToStack env t stk id
             pure (Element (NErased loc (Dotted t')) (lift (ADotted rt)))
    applyToStack env nf@(NType {}) _ lift = pure (Element nf (lift AType))

    applyLet : {auto c : Ref Ctxt Defs} ->
               {0 free : Scope} ->
               (env : Env Term free) -> (loc : FC) -> (x : Name) ->
               (lfc : FC) -> (q : RigCount) -> (val, ty : Closure free) ->
               (sc : ScopeClosure free) -> (stk : Stack free) ->
               {0 r : NF free -> Type} ->
               (0 lift : {v : NF free} -> Applies src defs topopts env (NBind loc x (Let lfc q val ty) sc) stk v -> r v) ->
               Core (Subset (NF free) r)
    applyLet env loc x lfc q val ty sc stk lift with (letHandling topopts.running) proof handling
      _ | Keeps
          = pure (Element (NBind loc x (Let lfc q val ty) (Applied defs topopts env sc stk))
                          (lift (ALetKept (rewrite handling in KeptAsIs))))
      _ | Shares
          = pure (Element (NBind loc x (Let lfc q val ty) (Applied defs topopts env sc stk))
                          (lift (ALetKept (rewrite handling in KeptShared))))
      _ | PutsIn
          = do Element v' rv <- scopeRun defs src sc val
               applyToStack env v' stk (\y => lift (ALetPutIn handling rv y))

    -- A local's closure applied to a stack: a term at its own evaluation; a
    -- value at the run's; a value a run read, as what was applied there
    -- would be (`slotAsked`).
    evalLocClosure : {auto c : Ref Ctxt Defs} ->
                     {0 free : Scope} ->
                     (stk : Stack free) -> (cl : Closure free) ->
                     {0 r : NF free -> Type} ->
                     (0 lift : {v : NF free} -> LocClosureRuns src defs topopts stk cl v -> r v) ->
                     Core (Subset (NF free) r)
    evalLocClosure stk (MkClosure o ev locs' env' tm') lift
        = evalRun defs ev src o env' locs' tm' stk (\y => lift (LCTerm y))
    evalLocClosure stk (MkNFClosure ev env' nf) lift
        = applyToStack env' nf stk (\y => lift (LCValue y))
    evalLocClosure stk (MkNatClosure m i) lift
        = pure (Element (natValueOn EmptyFC m (i - 1) stk) (lift LCNatural))
    evalLocClosure stk (MkReadClosure applied _ env' nf) lift
        = applyRun defs (askedEvaluation topopts (slotAsked applied)) src env' nf stk (\y => lift (LCRead y))
    evalLocClosure stk (MkSharedClosure _ val) lift
        = evalLocClosure stk val (\y => lift (LCShared y))
    evalLocClosure stk (MkMarkedClosure _ val) lift
        = evalLocClosure stk val (\y => lift (LCMarked y))

    -- Direct indexed scope lookup: walks `locs` in O(idx) with zero allocation,
    -- and unfolds outer `Let` binders directly in their defining tail scope
    -- via `Outer.Tail` with zero `weakenNs` AST copy.
    evalLocal : {auto c : Ref Ctxt Defs} ->
                {0 free, vars, ext : Scope} ->
                (o : Outer free ext) ->
                (env : Env Term free) ->
                (loc : FC) -> (mrig : Maybe Bool) ->
                (idx : Nat) -> (0 p : IsVar nm idx (vars ++ ext)) ->
                (stk : Stack free) ->
                (locs : LocalEnv free vars) ->
                {0 r : NF free -> Type} ->
                (0 lift : {v : NF free} -> LocalRuns src defs topopts o env loc mrig idx p stk locs v -> r v) ->
                Core (Subset (NF free) r)
    evalLocal o env loc mrig idx prf stk EmptyL lift with (outerLetTail topopts.running mrig (outerVar o prf) env) proof bound
      _ | IsOuterLet o' val = eval o' env LocalEnv.empty val stk (\y => lift (LOuterLet bound y))
      _ | NoOuterLet = pure (Element (NApp loc (NLocal mrig (outerIdx o idx) (outerVar o prf)) stk) (lift (LOuter bound)))
    evalLocal o env loc mrig Z First stk (ConsL x locs) lift
        = evalLocClosure stk x (\y => lift (LHere y))
    evalLocal o env loc mrig (S idx) (Later p) stk (ConsL _ locs) lift
        = evalLocal o env loc mrig idx p stk locs (\y => lift (LThere y))

    evalMeta : {auto c : Ref Ctxt Defs} ->
               {0 free : Scope} ->
               (env : Env Term free) ->
               (loc : FC) -> (nm : Name) -> (i : Int) -> (args : List (Closure free)) ->
               (stk : Stack free) ->
               {0 r : NF free -> Type} ->
               (0 lift : {v : NF free} -> MetaRuns src defs topopts env loc nm i args stk v -> r v) ->
               Core (Subset (NF free) r)
    evalMeta env loc nm i args stk lift
        = funcRefRun defs topopts src env (UnknownStays loc nm i args stk) (metaStack args stk) (\y => lift (MRef y))

    evalRef : {auto c : Ref Ctxt Defs} ->
              {0 free : Scope} ->
              (env : Env Term free) ->
              (loc : FC) -> (nt : NameType) -> (n : Name) -> (stk : Stack free) ->
              {0 r : NF free -> Type} ->
              (0 lift : {v : NF free} -> RefRuns src defs topopts env loc nt n stk v -> r v) ->
              Core (Subset (NF free) r)
    evalRef env loc (DataCon tag ar) fn stk lift
        = pure (Element (NDCon loc fn tag ar stk) (lift RCon))
    evalRef env loc (TyCon ar) fn stk lift
        = pure (Element (ntCon loc fn ar stk) (lift RFamily))
    evalRef env loc Bound fn stk lift
        = pure (Element (NApp loc (NRef BoundName fn) stk) (lift RBound))
    evalRef env loc Func n stk lift
        = funcRefRun defs topopts src env (NameStays loc n) stk (\y => lift (RFunc y))

    -- Case-tree evaluation: scrutinise one local, open shared lets and folded
    -- implementations, cache the read value in `loc`, and match alternatives.
    evalTree : {auto c : Ref Ctxt Defs} ->
               {0 args, free : Scope} -> {0 t : Scoped} ->
               (env : Env Term free) -> (loc : LocalEnv free args) ->
               (ev : Evaluation) -> (fc0 : FC) ->
               (stk : Stack free) -> (tree : CaseTree' t args) ->
               Core (Subset (Walked t free args) (TreeRuns src defs topopts env loc ev fc0 stk tree))
    evalTree env loc ev fc0 stk (Case {name} idx x _ alts)
      = do Element xval0 rx <- evalLocal Leaf env fc0 Nothing idx (embedIsVar x) [] loc id
           Element xval1 ro <- opened xval0
           Element xval ru <- unfolded src env xval1
           logC "eval.casetree" 5 $ do
             xval <- toFullNames xval
             pure "Evaluated \{show name} to \{show xval}"
           Element res ra <- findAlt env (localAsked idx x loc)
                                     (updateLocal {ext = Scope.empty} ev env idx (embedIsVar x) loc xval)
                                     ev fc0 stk xval alts
           pure (Element res (TCase rx ro ru ra))
    evalTree env loc ev fc0 stk (STerm _ tm)
          = pure (Element (AtLeaf $ MkReached loc tm) TLeaf)
    evalTree env loc ev fc0 stk Unmatched = pure (Element (StuckWith Rigid loc) TUnmatched)
    evalTree env loc ev fc0 stk Impossible = pure (Element (StuckWith Rigid loc) TImpossible)

    findAlt : {auto c : Ref Ctxt Defs} ->
              {0 args, free : Scope} -> {0 t : Scoped} ->
              (env : Env Term free) -> (asked : AskedOf) ->
              (loc : LocalEnv free args) -> (ev : Evaluation) -> (fc0 : FC) ->
              (stk : Stack free) -> (val : NF free) -> (alts : List (CaseAlt' t args)) ->
              Core (Subset (Walked t free args) (AltsRun src defs topopts env asked loc ev fc0 stk val alts))
    findAlt env asked loc ev fc0 stk val [] = do
      log "eval.casetree.stuck" 2 "Ran out of alternatives"
      pure (Element (StuckWith Rigid loc) NoneLeft)
    findAlt env asked loc ev fc0 stk val (x :: xs)
         = do Element (Matched w) run <- tryAlt env asked loc ev fc0 stk val x
                | Element Missed run => do Element w' run' <- findAlt env asked loc ev fc0 stk val xs
                                           pure (Element w' (Next run run'))
              case w of
                StuckWith _ _ => logC "eval.casetree.stuck" 5 $ do
                                   val <- toFullNames val
                                   alt <- matched x
                                   pure $ "Got stuck matching \{show val} against \{alt}"
                AtLeaf _ => pure ()
              pure (Element w (Taken run))

    tryAlt : {auto c : Ref Ctxt Defs} ->
             {0 free, more : Scope} -> {0 t : Scoped} ->
             (env : Env Term free) -> (asked : AskedOf) ->
             (loc : LocalEnv free more) -> (ev : Evaluation) -> (fc0 : FC) ->
             (stk : Stack free) -> (val : NF free) -> (alt : CaseAlt' t more) ->
             Core (Subset (AltOutcome t free more) (AltRuns src defs topopts env asked loc ev fc0 stk val alt))
    tryAlt env asked loc ev fc0 stk val alt with (altView ev env val alt) proof view
      _ | ThroughDot tm = do Element tm' ro <- opened tm
                             Element res run <- tryAlt env asked loc ev fc0 stk tm' alt
                             pure (Element res (ViaDot view ro run))
      _ | ThroughResult sc arg = do Element v rs <- scopeRun defs src sc arg
                                    Element v' ro <- opened v
                                    Element res run <- tryAlt env asked loc ev fc0 stk v' alt
                                    pure (Element res (ViaResult view rs ro run))
      _ | Fields args' args sc with (caseBound args' args loc) proof bound
        _ | Nothing = pure (Element (Matched (StuckWith Rigid loc)) (ViaFields view bound))
        _ | Just loc' = do Element w run <- evalTree env loc' ev fc0 stk sc
                           pure (Element (Matched (outerWalked args w)) (ViaBound view bound run))
      _ | Subtree sc = do Element w run <- evalTree env loc ev fc0 stk sc
                          pure (Element (Matched w) (ViaSubtree view run))
      _ | DelayParts ty arg sc
          = do Element w run <- evalTree env (ConsL ty (ConsL arg loc)) ev fc0 stk sc
               pure (Element (Matched (outerWalked2 w)) (ViaDelay view run))
      _ | Misses = pure (Element Missed (ViaMiss view))
      _ | Stuck = pure (Element (Matched (StuckWith (rebase asked (blockerOf env val)) loc)) (ViaStuck view))

    -- A `let` the evaluation shares, opened where a reader takes the value apart.
    opened : {auto c : Ref Ctxt Defs} -> {0 free : Scope} -> (val : NF free) ->
             Core (Subset (NF free) (OpenedRuns src defs topopts val))
    opened val with (sharedView topopts val)
      opened (NBind loc x (Let lfc q v ty) sc) | SharedLet shares
          = do Element v' rs <- scopeRun defs src sc v
               Element w ro <- opened v'
               pure (Element w (OShared shares rs ro))
      opened val | NotShared notShared = pure (Element val (OAsItIs notShared))

    -- An implementation that normalising a type over a fixed table keeps
    -- folded (`unfoldsEntry`), unfolded where a match takes it apart.
    unfolded : {auto c : Ref Ctxt Defs} -> {0 free : Scope} -> (from : Source) -> (env : Env Term free) -> (val : NF free) ->
               Core (Subset (NF free) (UnfoldedRuns from defs topopts env val))
    unfolded from env val with (foldsView from topopts val)
      unfolded (Fixed tbl) env (NApp loc (NRef (StuckOn b) n) args) | Unfoldable forTypes
          = implementationRun defs topopts tbl env loc b n args forTypes
      unfolded from env val | Kept folds = pure (Element val (UAsItIs folds))

    -- Primitive and closed-natural fast paths.
    evalOp : {auto c : Ref Ctxt Defs} ->
             {ar : Nat} -> {0 free : Scope} ->
             (env : Env Term free) -> (s : Stays free) ->
             (fn : Vect ar (NF free) -> Maybe (NF free)) ->
             (stk : Stack free) ->
             {0 r : NF free -> Type} ->
             (0 lift : {v : NF free} -> OpRuns src defs topopts env s fn stk v -> r v) ->
             Core (Subset (NF free) r)
    evalOp {ar} env s fn stk lift with (takeLocated ar stk) proof taken
      _ | ShortOf more = pure (Element (stuckValue s (UnderApplied more) stk) (lift (OShort taken)))
      _ | SplitAt ops (_ :: _) = pure (Element (stuckValue s Rigid stk) (lift (OOver taken)))
      _ | SplitAt ops [] = do Element vs rargs <- argsRun (closuresOf ops)
                              pure (outcome vs rargs)
        where
          outcome : (vs : Vect ar (NF free)) ->
                    (0 _ : ArgsRun src defs topopts (closuresOf ops) vs) ->
                    Subset (NF free) r
          outcome vs rargs with (fn vs) proof result
            _ | Just v = Element v (lift (OComputed taken rargs result))
            _ | Nothing = Element (stuckValue s (operationBlocker topopts env (askedOf s stk) vs) (readOperands topopts env ops vs))
                                  (lift (OUncomputed taken rargs result))

    naturalTry : {auto c : Ref Ctxt Defs} -> {0 free : Scope} ->
                 (env : Env Term free) -> (fc0 : FC) -> (n : Name) -> (flgs : List DefFlag) -> (stk : Stack free) ->
                 Core (Subset (Either (NF free) (Stack free)) (NaturalTry src defs topopts env fc0 n flgs stk))
    naturalTry env fc0 n flgs stk with (naturalOf flgs) proof isOp
      _ | Nothing = pure (Element (Right stk) (NoOperation isOp))
      _ | Just (op ** cons) with (operandsOf op stk) proof taken
        _ | Nothing = pure (Element (Right stk) (NotExactly isOp taken))
        _ | Just (ops, rest) = do Element r rr <- operandsRun (operandKind op) (closuresOf ops)
                                  pure (outcome r rr)
          where
            outcome : (r : OperandsRead (operandKind op) (operands op) free) ->
                      (0 _ : OperandsRun src defs topopts (operandKind op) (closuresOf ops) r) ->
                      Subset (Either (NF free) (Stack free)) (NaturalTry src defs topopts env fc0 n flgs stk)
            outcome (AllRead os vs) rr with (naturalResult fc0 n op cons os) proof result
              _ | Just v = Element (Left v) (Computed isOp taken rr result)
              _ | Nothing = Element (Right (operandsStack topopts env ops (evaluated vs) rest)) (Uncomputed isOp taken rr result)
            outcome (ReadTo ss) rr
              = Element (Right (operandsStack topopts env ops ss rest)) (Unread isOp taken rr)

    operandsRun : {auto c : Ref Ctxt Defs} -> {0 free : Scope} -> (k : OperandKind) ->
                  (cls : Vect n (Closure free)) -> Core (Subset (OperandsRead k n free) (OperandsRun src defs topopts k cls))
    operandsRun k [] = pure (Element (AllRead [] []) ReadDone)
    operandsRun k (cl :: cls) = do Element v0 rv <- closureRun defs src cl
                                   Element v ro <- opened v0
                                   operandNext k cl cls v rv ro

    operandNext : {auto c : Ref Ctxt Defs} -> {0 free : Scope} -> {0 m : Nat} -> {0 v0 : NF free} -> (k : OperandKind) ->
                  (0 cl : Closure free) -> (cls : Vect m (Closure free)) -> (v : NF free) ->
                  (0 _ : ClosureRuns src defs cl v0) -> (0 _ : OpenedRuns src defs topopts v0 v) ->
                  Core (Subset (OperandsRead k (S m) free) (OperandsRun src defs topopts k (cl :: cls)))
    operandNext k cl cls v rv ro with (operandValue k v) proof reads
      _ | Just o = do Element r rr <- operandsRun k cls
                      pure (Element (readFirst o v r) (ReadNext rv ro reads rr))
      _ | Nothing = pure (Element (ReadTo (Evaluated v :: unevaluated cls)) (ReadStops rv ro reads))

    argsRun : {auto c : Ref Ctxt Defs} -> {0 free : Scope} ->
              (cls : Vect n (Closure free)) -> Core (Subset (Vect n (NF free)) (ArgsRun src defs topopts cls))
    argsRun [] = pure (Element [] ArgsDone)
    argsRun (c :: cs) = do Element v0 rv <- closureRun defs src c
                           Element v ro <- opened v0
                           Element vs rvs <- argsRun cs
                           pure (Element (v :: vs) (ArgsNext rv ro rvs))

evalRun defs ev src = eval defs ev src

applyRun defs ev src = applyToStack defs ev src

closureRun defs src (MkClosure o ev locs env tm)
    = eval defs ev src o env locs tm [] (\y => CTerm y)
closureRun defs src (MkNFClosure ev env nf)
    = applyToStack defs ev src env nf [] (\y => CValue y)
closureRun defs src (MkNatClosure m i)
    = pure (Element (natValue EmptyFC m (i - 1)) CNatural)
closureRun defs src (MkReadClosure applied ev env nf)
    = applyToStack defs ev src env nf [] (\y => CRead y)
closureRun defs src (MkSharedClosure _ val)
    = do Element v rv <- closureRun defs src val
         pure (Element v (CShared rv))
closureRun defs src (MkMarkedClosure _ val)
    = do Element v rv <- closureRun defs src val
         pure (Element v (CMarked rv))

scopeRun defs src (Evaluating o ev env locs scope stk) arg
    = eval defs ev src o env (ConsL arg locs) scope stk (\y => SEvaluating y)
scopeRun defs src (Applied defs' ev env sc stk) arg
    = do Element v' run <- scopeRun defs src sc arg
         applyToStack defs' ev src env v' stk (\y => SApplied run y)
scopeRun defs src (Sharing val sc) arg
    = do Element v run <- scopeRun defs src sc (MkSharedClosure arg val)
         pure (Element v (SSharing run))

------------------------------------------------------------------------------
-- Reference decisions, blockers, and definition execution
------------------------------------------------------------------------------

defDecision : {0 scope : LookupScope} -> (ev : Evaluation) -> (a : Asked) -> (rigd : RigCount) -> (d : Def) -> (flgs : List DefFlag) ->
              Subset (Decided (Live scope)) (DefDecides {scope} ev a rigd d flgs)
defDecision ev a rigd d flgs with (defView d)
  defDecision ev a rigd (PMDef info args body) flgs | IsMatching with (runsDefinition ev.running (alwaysReduce info) a rigd flgs) proof runs
    _ | True = Element (Answered (WalksLive flgs args body)) (DWalks runs)
    _ | False = Element (Withheld (Waiting OfTheRun (OnRef a))) (DNotRun runs)
  defDecision ev a rigd (Builtin op) flgs | IsPrimitive = Element (Answered (Computes op)) DComputes
  defDecision ev a rigd d flgs | IsInert inert = Element (Withheld (inertBlocker d inert a)) (DInert inert)

entryDecision : (tbl : Table) -> (ev : Evaluation) -> (a : Asked) -> (e : Decoded) ->
                Subset (Decided (Fixed tbl)) (EntryDecides tbl ev a e)
entryDecision tbl ev a e with (runOf e) proof isRun
  _ | WalksTree tf with (runsEntry ev.running e.typeComputes (alwaysReduce tf.info) a (multiplicity e.global) (flags e.global)) proof runs
    _ | True = Element (Answered (WalksEntry e tf)) (DEntryWalks isRun runs)
    _ | False = Element (Withheld (Waiting OfTheRun (OnRef a))) (DEntryNotRun isRun runs)
  _ | ComputesPrimitive op eq = Element (Answered (Computes op)) (DEntryComputes isRun)
  _ | LeavesApplied inert = Element (Withheld (inertBlocker (definition e.global) inert a)) (DEntryInert isRun)

refDecision : {auto c : Ref Ctxt Defs} ->
              (defs : Defs) -> (ev : Evaluation) -> (src : Source) -> (a : Asked) ->
              Core (Subset (Decided src) (RefDecides src defs ev a))
refDecision defs ev (Live scope) a
    = do Just res <- shownOrLiteral
           | Nothing => do logC "eval.stuck.outofscope" 5 $ do n' <- toFullNames (askedName a)
                                                               pure $ "Stuck function: " ++ show n'
                           pure (Element (Withheld (Waiting OfTheRun (OnRef a))) DAbsent)
         shown res
  where
    effective : LookupScope
    effective = case scope of
      ReturnsReducing => ReturnsReducing
      ReturnsEvery => lookupReturns (gamma defs)

    -- Where a cleared context hides a definition, still recognise closed
    -- natural literals so cleared conversion meets one canonical value.
    shownOrLiteral : Core (Maybe GlobalDef)
    shownOrLiteral
        = do Nothing <- lookupCtxtExactWith effective (askedName a) (gamma defs)
               | Just res => pure (Just res)
             let ALiteral n _ = a
                   | _ => pure Nothing
             Just res <- lookupCtxtExactWith ReturnsEvery n (gamma defs)
               | Nothing => pure Nothing
             pure (const res <$> literalMade a (flags res) (definition res))

    shown : GlobalDef -> Core (Subset (Decided (Live scope)) (RefDecides (Live scope) defs ev a))
    shown res with (literalMade a (flags res) (definition res)) proof made
      _ | Just (m, i) = pure (Element (Answered (Literal m i)) (DLiveLiteral made))
      _ | Nothing with (unfolds defs ev res) proof unfolding
        _ | False = do logC "eval.stuck" 5 $ do n' <- toFullNames (askedName a)
                                                pure $ "Stuck function: \{show n'}"
                       pure (Element (Withheld (Waiting OfTheRun (OnRef a))) (DHidden unfolding))
        _ | True = let Element d run = defDecision {scope} ev a (multiplicity res) (definition res) (flags res) in
                   pure (Element d (DUnfolds unfolding run))
refDecision defs ev (Fixed tbl) a with (tbl.find (askedName a)) proof found
  _ | Nothing = pure (Element (Withheld (Waiting OfTheRun (OnRef a))) (DMissing found))
  _ | Just (Element e f) with (literalMade a (flags e.global) (definition e.global)) proof made
    _ | Just (m, i) = pure (Element (Answered (Literal m i)) (DLiteral found made))
    _ | Nothing with (unfoldsEntry defs ev e) proof unfolding
      _ | False = pure (Element (Withheld (Waiting OfTheRun (OnRef a))) (DFolded found unfolding))
      _ | True = let Element d run = entryDecision tbl ev a e in
                 pure (Element d (DEntry found unfolding run))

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
blockerRead defs ev src (Waiting a OnLocalLet) stk with (runsAll (askedEvaluation ev a).running) proof runs
  _ | True = pure (Released (LLetUnfolds runs))
  _ | False = pure (StillHeld (Waiting a OnLocalLet) (HLetKept runs))
blockerRead defs ev src (Waiting a OnAsPattern) stk with ((askedEvaluation ev a).asPatterns) proof kept
  _ | KeepsAs = pure (StillHeld (Waiting a OnAsPattern) (HAsKept kept))
  _ | RemovesAs = pure (Released (LAsRemoved kept))
blockerRead defs ev src (Waiting a (OnPrimitives k)) stk = pure $ case sameTable (tableOf (askedEvaluation ev a)) k of
  Yes same => StillHeld (Waiting a (OnPrimitives k)) (HTableKept same)
  No other => Released (LTableOther other)

defRun : {auto c : Ref Ctxt Defs} ->
         {0 free : Scope} -> (scope : LookupScope) -> (defs : Defs) -> (ev : Evaluation) ->
         (env : Env Term free) -> (s : Stays free) ->
         (flgs : List DefFlag) -> (args : Scope) -> (body : Body args) ->
         (stk : Stack free) ->
         {0 r : NF free -> Type} ->
         (0 lift : {v : NF free} -> DefRuns scope defs ev env s flgs args body stk v -> r v) ->
         Core (Subset (NF free) r)
defRun scope defs ev env s flgs args body stk lift
    = do Element tried rt <- naturalTry defs ev (Live scope) env (staysFC s) (staysName s) flgs stk
         walked tried rt
  where
    walked : (tried : Either (NF free) (Stack free)) ->
             (0 _ : NaturalTry (Live scope) defs ev env (staysFC s) (staysName s) flgs stk tried) ->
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
                 do Element (AtLeaf (MkReached newLoc leafAt)) run <- evalTree defs ev (Live scope) env locs ev (staysFC s) rest tree
                      | Element (StuckWith b locs') run =>
                          do logC "eval.def.stuck" 50 $ do
                               n <- toFullNames (staysName s)
                               pure "evalTree failed on \{show n}"
                             pure (Element (stuckValue s b (respine fcs locs' rest)) (lift (DStuckTree rt given run)))
                    tm <- leafTerm leaf leafAt
                    evalRun defs ev (Live scope) Leaf env newLoc tm rest (\y => lift (DLeaf rt given run y)))

entryRun : {auto c : Ref Ctxt Defs} ->
           {0 free : Scope} -> (defs : Defs) -> (ev : Evaluation) -> (tbl : Table) ->
           (env : Env Term free) -> (s : Stays free) ->
           (e : Decoded) -> (tf : DefTree (definition e.global)) -> (stk : Stack free) ->
           {0 r : NF free -> Type} ->
           (0 lift : {v : NF free} -> EntryRuns tbl defs ev env s e tf stk v -> r v) ->
           Core (Subset (NF free) r)
entryRun defs ev tbl env s e tf stk lift
    = do Element tried rt <- naturalTry defs ev (Fixed tbl) env (staysFC s) (staysName s) (flags e.global) stk
         walked tried rt
  where
    walked : (tried : Either (NF free) (Stack free)) ->
             (0 _ : NaturalTry (Fixed tbl) defs ev env (staysFC s) (staysName s) (flags e.global) stk tried) ->
             Core (Subset (NF free) r)
    walked (Left v) rt = pure (Element v (lift (ENatural rt)))
    walked (Right start) rt with (argsFromStack tf.args start) proof given
      _ | ShortBy more with (underApplied ev e.typeComputes s e.global.type env more start) proof expanded
        _ | Left b = pure (Element (stuckValue s b start) (lift (EUnderApplied rt given expanded)))
        _ | Right v = pure (Element v (lift (EEtaExpands rt given expanded)))
      _ | AllGiven fcs locs rest
          = do countWork { definitionRuns $= S }
               Element (AtLeaf (MkReached newLoc leaf)) run <- evalTree defs ev (Fixed tbl) env locs ev (staysFC s) rest tf.tree
                 | Element (StuckWith b locs') run =>
                     pure (Element (stuckValue s b (respine fcs locs' rest)) (lift (EStuckTree rt given run)))
               evalRun defs ev (Fixed tbl) Leaf env newLoc (ownScope leaf) rest (\y => lift (ELeaf rt given run y))

decisionRun : {auto c : Ref Ctxt Defs} ->
              {0 free : Scope} -> (defs : Defs) -> (ev : Evaluation) -> (src : Source) ->
              (env : Env Term free) -> (s : Stays free) -> (stk : Stack free) -> (d : Decided src) ->
              {0 r : NF free -> Type} ->
              (0 lift : {v : NF free} -> DecisionRuns src defs ev env s stk d v -> r v) ->
              Core (Subset (NF free) r)
decisionRun defs ev src env s stk (Withheld b) lift
    = pure (Element (stuckValue s b stk) (lift RWithheld))
decisionRun defs ev src env s stk (Answered (Literal m i)) lift
    = pure (Element (natValue (staysFC s) m i) (lift RLiteral))
decisionRun defs ev (Live scope) env s stk (Answered (WalksLive flgs args body)) lift
    = defRun scope defs ev env s flgs args body stk (\y => lift (RWalks y))
decisionRun defs ev (Fixed tbl) env s stk (Answered (WalksEntry e tf)) lift
    = entryRun defs ev tbl env s e tf stk (\y => lift (REntry y))
decisionRun defs ev src env s stk (Answered (Computes op)) lift
    = evalOp defs ev src env s (primitiveTable ev op) stk (\y => lift (RComputes y))

funcRefRun defs ev src env s stk lift
    = do Element d decides <- refDecision defs ev src (askedOf s stk)
         decisionRun defs ev src env s stk d (\y => lift (FDecided decides y))

implementationRun defs ev tbl env loc b n args forTypes with (implementationIn tbl n) proof impl
  _ | Nothing = pure (Element (NApp loc (NRef (StuckOn b) n) args) (UFixedStays forTypes impl))
  _ | Just (e ** _)
      = let Element d decides = entryDecision tbl ev (askedOf (NameStays loc n) args) e in
        decisionRun defs ev (Fixed tbl) env (NameStays loc n) args d (\y => UFixed forTypes impl decides y)

------------------------------------------------------------------------------
-- Public normalisation entry points
------------------------------------------------------------------------------

||| A closure evaluated under an explicit `LookupScope`, applied to nothing.
export
evalClosureWith : {auto c : Ref Ctxt Defs} ->
                  {0 free : Scope} -> LookupScope -> Defs -> Closure free -> Core (NF free)
evalClosureWith scope defs cl = (.fst) <$> closureRun defs (Live scope) cl

||| A closure evaluated, applied to nothing, in the live context.
export
evalClosure : {auto c : Ref Ctxt Defs} ->
              {0 free : Scope} -> Defs -> Closure free -> Core (NF free)
evalClosure = evalClosureWith ReturnsEvery

||| A closure evaluated with only `alwaysReduce` definitions visible (zero `clearDefs` copy).
export
evalClosureCleared : {auto c : Ref Ctxt Defs} ->
                     {0 free : Scope} -> Defs -> Closure free -> Core (NF free)
evalClosureCleared = evalClosureWith ReturnsReducing

||| A binder's scope applied to the argument the binder binds under an explicit `LookupScope`.
export
applyScopeWith : {auto c : Ref Ctxt Defs} ->
                 {0 free : Scope} -> LookupScope -> Defs -> ScopeClosure free -> Closure free -> Core (NF free)
applyScopeWith scope defs sc arg = (.fst) <$> scopeRun defs (Live scope) sc arg

||| A binder's scope applied to the argument the binder binds
||| (`ScopeClosure`), in the live context: what every reader of a binder's
||| value does with its scope.
export
applyScope : {auto c : Ref Ctxt Defs} ->
             {0 free : Scope} -> Defs -> ScopeClosure free -> Closure free -> Core (NF free)
applyScope = applyScopeWith ReturnsEvery

||| A term evaluated at an evaluation and a source, with the run it took.
export
normalRun : {auto c : Ref Ctxt Defs} ->
            {0 vars : Scope} -> (defs : Defs) -> (ev : Evaluation) -> (src : Source) ->
            (env : Env Term vars) -> (tm : Term vars) ->
            Core (Subset (NF vars) (Evaluates src defs ev Whole env LocalEnv.empty tm []))
normalRun defs ev src env tm = eval defs ev src Whole env LocalEnv.empty tm [] id

export
nfWith : {auto c : Ref Ctxt Defs} ->
         {0 vars : Scope} ->
         LookupScope -> Defs -> Env Term vars -> Term vars -> Core (NF vars)
nfWith scope defs env tm = (.fst) <$> normalRun defs defaultOpts (Live scope) env tm

export
nf : {auto c : Ref Ctxt Defs} ->
     {0 vars : Scope} ->
     Defs -> Env Term vars -> Term vars -> Core (NF vars)
nf = nfWith ReturnsEvery

export
nfCleared : {auto c : Ref Ctxt Defs} ->
            {0 vars : Scope} ->
            Defs -> Env Term vars -> Term vars -> Core (NF vars)
nfCleared = nfWith ReturnsReducing

export
nfOpts : {auto c : Ref Ctxt Defs} ->
         {0 vars : Scope} ->
         Evaluation -> Defs -> Env Term vars -> Term vars -> Core (NF vars)
nfOpts ev defs env tm = (.fst) <$> normalRun defs ev (Live ReturnsEvery) env tm

-- A value read again, applied to nothing, in the context as it is now:
-- what is run again is what a blocker the value holds says is lifted
-- (`blockerRead`), as a stored constraint is read again once its unknowns
-- may have been solved.
export
continueNF : {auto c : Ref Ctxt Defs} ->
             {0 vars : Scope} ->
             Defs -> Env Term vars -> NF vars -> Core (NF vars)
continueNF defs env stuck
   = (.fst) <$> applyToStack defs defaultOpts (Live ReturnsEvery) env stuck [] id

||| Apply an elaborator continuation without reading its function back
||| into syntax. Its argument is a script result and may reduce fully.
export
applyArg : {auto c : Ref Ctxt Defs} ->
           {0 vars : Scope} ->
           Defs -> Evaluation -> Env Term vars -> NF vars -> Term vars -> Core (NF vars)
applyArg defs ev env fn arg
    = (.fst) <$> applyToStack defs ev (Live ReturnsEvery) env fn [(getLoc arg, toClosure withAll env arg)] id

||| A binder's unweakened term in a defining tail scope `tail` (`pref ++ tail = vars`),
||| evaluated directly in `env` via `Outer.Tail` without copying its AST.
export
nfTail : {auto c : Ref Ctxt Defs} ->
         {0 pref, tail, vars : Scope} ->
         Defs -> (0 same : pref ++ tail = vars) -> (shift : SizeOf pref) ->
         Env Term vars -> Term tail -> Core (NF vars)
nfTail defs same shift env tm
    = (.fst) <$> eval defs defaultOpts (Live ReturnsEvery) (Tail shift same) env LocalEnv.empty tm [] id

||| A closed term normalised in an outer scope without copying its AST.
export
nfClosed : {auto c : Ref Ctxt Defs} ->
           {0 vars : Scope} ->
           Defs -> Env Term vars -> ClosedTerm -> Core (NF vars)
nfClosed defs env tm
    = (.fst) <$> eval defs defaultOpts (Live ReturnsEvery) Leaf env LocalEnv.empty tm [] id

export
nfClosedWith : {auto c : Ref Ctxt Defs} ->
               {0 vars : Scope} ->
               Defs -> Env Term vars -> List (Term vars) -> ClosedTerm -> Core (NF vars)
nfClosedWith defs env args tm = go LocalEnv.empty args tm
  where
    go : {0 inner : Scope} ->
         LocalEnv vars inner -> List (Term vars) -> Term inner -> Core (NF vars)
    go locs [] sc
        = (.fst) <$> eval defs defaultOpts (Live ReturnsEvery) Leaf env locs (ownScope sc) [] id
    go locs (a :: as) (Bind _ x (Pi {}) sc)
        = go (ConsL (toClosure defaultOpts env a) locs) as sc
    go locs as (Bind _ x (Let _ _ val _) sc)
        = go (ConsL (mkClosure Leaf defaultOpts locs env (ownScope val)) locs) as sc
    go locs _ sc
        = (.fst) <$> eval defs defaultOpts (Live ReturnsEvery) Leaf env locs (ownScope sc) [] id

------------------------------------------------------------------------------
-- Definition queries used when decoding a fixed table
------------------------------------------------------------------------------

-- Is a definition's type a universe, after its arguments: does it compute
-- a type? Each alias is followed at most once so cyclic aliases end.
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

||| Whether a definition's type computes a type (`computesType`), decided once
||| per definition when decoding a fixed table (`Decoded.typeComputes`).
export
computesTypeOf : {auto c : Ref Ctxt Defs} -> Defs -> GlobalDef -> Core TypeComputing
computesTypeOf defs res = computesType defs [] (resultHead res.type)

||| Whether a definition is an implementation (its result type is an interface
||| record with unique search), decided once per definition (`Decoded.anImplementation`).
export
implementationOf : {auto c : Ref Ctxt Defs} -> Defs -> GlobalDef -> Core Implementing
implementationOf defs res
  = do let HeadFamily tn = resultHead res.type
         | _ => pure NoImplementation
       Just tdef <- lookupCtxtExact tn (gamma defs)
         | Nothing => pure NoImplementation
       case definition tdef of
         TCon _ _ _ flgs _ _ _ => pure (if uniqueAuto flgs then Implementation else NoImplementation)
         _ => pure NoImplementation
