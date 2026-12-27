-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.Normalise.Eval

import Core.Case.CaseTree
import Core.Context.Log
import Core.Env
import Core.Normalise.Run
import Core.Primitives
import Core.TT.Stored
import Core.Value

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
-- What the evaluator runs at an evaluation or an environment not its own
------------------------------------------------------------------------------

evalAt : {auto c : Ref Ctxt Defs} -> {0 free, vars, ext : Scope} ->
         Defs -> Evaluation -> LookupScope -> Env Term free ->
         Outer free ext -> LocalEnv free vars -> Term (vars ++ ext) -> Stack free -> Core (NF free)

applyAt : {auto c : Ref Ctxt Defs} -> {0 free : Scope} ->
          Defs -> Evaluation -> LookupScope -> Env Term free -> NF free -> Stack free -> Core (NF free)

||| A closure evaluated under an explicit `LookupScope`, applied to nothing.
export
evalClosureWith : {auto c : Ref Ctxt Defs} ->
                  {0 free : Scope} -> LookupScope -> Defs -> Closure free -> Core (NF free)

||| A binder's scope applied to the argument the binder binds
||| (`ScopeClosure`) under an explicit `LookupScope`.
export
applyScopeWith : {auto c : Ref Ctxt Defs} ->
                 {0 free : Scope} -> LookupScope -> Defs -> ScopeClosure free -> Closure free -> Core (NF free)

------------------------------------------------------------------------------
-- What a run decides of a reference
------------------------------------------------------------------------------

-- A name the context shows nothing for, or whose definition the evaluation
-- does not unfold, waits for a reader that does; a closed natural's literal
-- is a value in every evaluation; a definition it unfolds is decided by what
-- it is (`defDecision`).
refDecision : {auto c : Ref Ctxt Defs} ->
              Defs -> Evaluation -> LookupScope -> Asked -> Core Decided
refDecision defs ev scope a
    = do Just res <- shownOrLiteral
           | Nothing => do logC "eval.stuck.outofscope" 5 $ do n' <- toFullNames (askedName a)
                                                               pure $ "Stuck function: " ++ show n'
                           pure (waits a)
         let Nothing = literalMade a (flags res) (definition res)
           | Just (m, i) => pure (Literal m i)
         if unfolds defs ev res
            then pure (defDecision ev a res)
            else do logC "eval.stuck" 5 $ do n' <- toFullNames (askedName a)
                                             pure $ "Stuck function: \{show n'}"
                    pure (waits a)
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

-- What a reader of a stopped run finds of its blocker, given the new
-- arguments: still holding, asked as the reader's run would ask it; or
-- nothing, where it is lifted, so the run runs again. What nothing moves is
-- never lifted.
blockerRead : {auto c : Ref Ctxt Defs} -> {0 free : Scope} ->
              Defs -> Evaluation -> LookupScope -> Blocker -> Stack free -> Core (Maybe Blocker)
blockerRead defs ev scope Rigid stk = pure (Just Rigid)
blockerRead defs ev scope (UnderApplied more) stk
    = let given = length stk in
      pure (if given > more then Nothing else Just (UnderApplied (minus more given)))
blockerRead defs ev scope b@(Waiting a w) stk = case w of
    OnRef r => do Withheld b' <- refDecision defs asked scope r
                    | _ => pure Nothing
                  pure (Just (rebase a b'))
    OnLocalLet => heldWhere (not (runsAll asked.running))
    OnAsPattern => heldWhere (case asked.asPatterns of { KeepsAs => True; RemovesAs => False })
    OnPrimitives k => heldWhere (sameTable (tableOf asked) k)
  where
    asked : Evaluation
    asked = askedEvaluation ev a

    heldWhere : Bool -> Core (Maybe Blocker)
    heldWhere holds = pure (if holds then Just b else Nothing)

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

-- A value's arguments applied to more. To none they are themselves, which
-- every read of a value already read asks.
onto : Stack free -> Stack free -> Stack free
onto args [] = args
onto args stk = args ++ stk

------------------------------------------------------------------------------
-- Core evaluator: one path for terms, stacks, locals, and case trees
------------------------------------------------------------------------------

parameters {auto c : Ref Ctxt Defs} {0 free : Scope}
           (defs : Defs) (topopts : Evaluation) (scope : LookupScope) (env : Env Term free)
  mutual
    eval : {0 vars, ext : Scope} -> (o : Outer free ext) -> (locs : LocalEnv free vars) ->
           Term (vars ++ ext) -> (stk : Stack free) -> Core (NF free)
    eval o locs (Local loc mrig idx prf) stk = evalLocal o loc mrig idx prf stk locs
    eval o locs (Ref loc nt fn) stk = case nt of
        DataCon tag ar => pure (NDCon loc fn tag ar stk)
        TyCon ar => pure (ntCon loc fn ar stk)
        Bound => pure (NApp loc (NRef BoundName fn) stk)
        Func => evalRef (NameStays loc fn) stk
    eval o locs (Meta loc name idx args) stk
        = evalMeta loc name idx (metaArgs o topopts locs env args) stk
    eval o locs (Bind loc x (Lam lfc q _ ty) sc) ((_, arg) :: rest)
        = if keepsApplied topopts.running
             then pure (NBind loc x (Let lfc q arg (mkClosure o topopts locs env ty))
                                    (Sharing arg (Evaluating o topopts env locs sc rest)))
             else eval o (ConsL arg locs) sc rest
    eval o locs (Bind loc x (Let lfc q val ty) sc) stk
        = let val' = mkClosure o topopts locs env val in
          case letHandling topopts.running of
            PutsIn => eval o (ConsL val' locs) sc stk
            Keeps => pure (NBind loc x (Let lfc q val' (mkClosure o topopts locs env ty)) (Evaluating o topopts env locs sc stk))
            Shares => pure (NBind loc x (Let lfc q val' (mkClosure o topopts locs env ty)) (Sharing val' (Evaluating o topopts env locs sc stk)))
    -- Any other binder is not applied: the stack floats into its scope.
    eval o locs (Bind loc x b sc) stk
        = pure (NBind loc x (closeBinder o topopts locs env b) (Evaluating o topopts env locs sc stk))
    eval o locs (App loc fn arg) stk = eval o locs fn ((loc, mkClosure o topopts locs env arg) :: stk)
    eval o locs (As loc s n tm) stk = case topopts.asPatterns of
        RemovesAs => eval o locs tm stk
        KeepsAs => do n' <- eval o locs n stk
                      tm' <- eval o locs tm stk
                      pure (NAs loc s n' tm')
    eval o locs (TDelayed loc q ty) stk = NDelayed loc q <$> eval o locs ty stk
    eval o locs (TDelay loc q ty tm) stk
        = pure (NDelay loc q (mkClosure o topopts locs env ty) (mkClosure o topopts locs env tm))
    eval o locs (TForce loc q tm) stk = forced loc q !(opened !(eval o locs tm [])) stk
    eval o locs (PrimVal loc k) stk = pure (NPrimVal loc k)
    eval o locs (Erased loc Placeholder) stk = pure (NErased loc Placeholder)
    eval o locs (Erased loc Impossible) stk = pure (NErased loc Impossible)
    eval o locs (Erased loc (Dotted t)) stk = NErased loc . Dotted <$> eval o locs t stk
    eval o locs (TType loc u) stk = pure (NType loc u)

    -- Apply an evaluated argument (perhaps cached from an earlier evaluation)
    -- to a stack.
    applyToStack : NF free -> Stack free -> Core (NF free)
    applyToStack (NBind loc x (Lam lfc q _ ty) sc) ((_, arg) :: rest)
        = if keepsApplied topopts.running
             then pure (NBind loc x (Let lfc q arg ty) (Applied defs topopts env (Sharing arg sc) rest))
             else applyToStack !(applyScopeWith scope defs sc arg) rest
    applyToStack (NBind loc x b@(Let _ _ val _) sc) stk = case letHandling topopts.running of
        PutsIn => applyToStack !(applyScopeWith scope defs sc val) stk
        _ => pure (NBind loc x b (Applied defs topopts env sc stk))
    applyToStack (NBind loc x b sc) stk = pure (NBind loc x b (Applied defs topopts env sc stk))
    applyToStack (NApp loc hd args) stk = case hd of
        NRef BoundName n => pure (NApp loc hd (onto args stk))
        -- A defined name's run that stopped is run again only where what
        -- stopped it is lifted for this reader (`blockerRead`); otherwise the
        -- new arguments are put after the spine it left.
        NRef (StuckOn b) n =>
          do Just b' <- blockerRead defs topopts scope b stk
               | Nothing => evalRef (NameStays loc n) (onto args stk)
             pure (NApp loc (NRef (StuckOn b') n) (onto args stk))
        NLocal mrig idx p => evalLocal Whole loc mrig idx p (onto args stk) LocalEnv.empty
        NMeta n i margs => evalMeta loc n i margs (onto args stk)
    applyToStack (NDCon loc n t a args) stk = pure (NDCon loc n t a (onto args stk))
    applyToStack (NTCon loc n a args) stk = pure (NTCon loc n a (onto args stk))
    applyToStack (NAs loc s p t) stk = case topopts.asPatterns of
        RemovesAs => applyToStack t stk
        KeepsAs => do p' <- applyToStack p []
                      t' <- applyToStack t stk
                      pure (NAs loc s p' t')
    applyToStack (NDelayed loc q tm) stk = NDelayed loc q <$> applyToStack tm stk
    applyToStack (NForce loc q tm args) stk = forced loc q !(opened !(applyToStack tm [])) (onto args stk)
    applyToStack (NErased loc (Dotted t)) stk = NErased loc . Dotted <$> applyToStack t stk
    applyToStack nf@(NErased _ Placeholder) _ = pure nf
    applyToStack nf@(NErased _ Impossible) _ = pure nf
    applyToStack nf@(NDelay {}) _ = pure nf
    applyToStack nf@(NPrimVal {}) _ = pure nf
    applyToStack nf@(NType {}) _ = pure nf

    -- A value forced, applied to a stack: a delay's own value; any other
    -- stays forced.
    forced : FC -> LazyReason -> NF free -> Stack free -> Core (NF free)
    forced _ _ (NDelay _ _ _ arg) stk = evalLocClosure stk arg
    forced loc q tm stk = pure (NForce loc q tm stk)

    -- A local's closure applied to a stack: a term at its own evaluation; a
    -- value at the run's; a value a run read, as what was applied there
    -- would be (`slotAsked`).
    evalLocClosure : Stack free -> Closure free -> Core (NF free)
    evalLocClosure stk (MkClosure o ev locs' env' tm') = evalAt defs ev scope env' o locs' tm' stk
    evalLocClosure stk (MkNFClosure _ env' nf) = applyAt defs topopts scope env' nf stk
    evalLocClosure stk (MkNatClosure m i) = pure (natValueOn EmptyFC m (i - 1) stk)
    evalLocClosure stk (MkReadClosure applied _ env' nf)
        = applyAt defs (askedEvaluation topopts (slotAsked applied)) scope env' nf stk
    evalLocClosure stk (MkSharedClosure _ val) = evalLocClosure stk val
    evalLocClosure stk (MkMarkedClosure _ val) = evalLocClosure stk val

    -- Direct indexed scope lookup: walks `locs` in O(idx) with zero allocation,
    -- and unfolds outer `Let` binders directly in their defining tail scope
    -- via `Outer.Tail` with zero `weakenNs` AST copy.
    evalLocal : {0 vars, ext : Scope} -> (o : Outer free ext) -> FC -> Maybe Bool ->
                (idx : Nat) -> (0 p : IsVar nm idx (vars ++ ext)) ->
                Stack free -> LocalEnv free vars -> Core (NF free)
    evalLocal o loc mrig idx prf stk EmptyL
        = case outerLetTail topopts.running mrig (outerVar o prf) env of
            IsOuterLet o' val => eval o' LocalEnv.empty val stk
            NoOuterLet => pure (NApp loc (NLocal mrig (outerIdx o idx) (outerVar o prf)) stk)
    evalLocal o loc mrig Z First stk (ConsL x locs) = evalLocClosure stk x
    evalLocal o loc mrig (S idx) (Later p) stk (ConsL _ locs) = evalLocal o loc mrig idx p stk locs

    evalMeta : FC -> Name -> Int -> List (Closure free) -> Stack free -> Core (NF free)
    evalMeta loc nm i args stk = evalRef (UnknownStays loc nm i args stk) stk

    -- Case-tree evaluation: scrutinise one local, open shared lets, keep the
    -- read value in its slot, and match alternatives.
    evalTree : {0 args : Scope} -> {0 t : Scoped} -> LocalEnv free args -> CaseTree' t args -> Core (Walked t free args)
    evalTree loc (Case {name} idx x _ alts)
      = do let slot = argumentAt idx x loc
           xval <- opened !(evalLocClosure [] slot)
           logC "eval.casetree" 5 $ do
             xval <- toFullNames xval
             pure "Evaluated \{show name} to \{show xval}"
           evalAlts (slotAsked slot) (readArgument topopts env idx x slot xval loc) xval alts
    evalTree loc (STerm _ tm) = pure (AtLeaf loc tm)
    evalTree loc Unmatched = pure (StuckWith Rigid loc)
    evalTree loc Impossible = pure (StuckWith Rigid loc)

    -- The first alternative that matches a scrutinee, tried in order: through
    -- a dot, what it stands for; through a function, which only an arrow's
    -- codomain is where a pattern looks, its result at an argument nothing
    -- is known of (`triedOnResult`). A value an alternative cannot take
    -- apart, or no alternative takes, stops the walk on what stops the value
    -- (`blockerOf`), asked of the evaluation the scrutinee was read at
    -- (`asked`).
    evalAlts : {0 args : Scope} -> {0 t : Scoped} -> (asked : AskedOf) -> LocalEnv free args ->
               NF free -> List (CaseAlt' t args) -> Core (Walked t free args)
    evalAlts asked loc val [] = do
      log "eval.casetree.stuck" 2 "Ran out of alternatives"
      pure (StuckWith (rebase asked (blockerOf env val)) loc)
    evalAlts asked loc (NErased _ (Dotted tm)) alts = evalAlts asked loc !(opened tm) alts
    evalAlts asked loc (NBind fc _ (Lam {}) sc) alts
        = evalAlts asked loc !(opened !(applyScopeWith scope defs sc (MkNFClosure topopts env (NErased fc Placeholder)))) (triedOnResult sc alts)
    evalAlts asked loc val (alt@(DefaultCase sc) :: _)
        = if concrete val then evalTree loc sc else evalStuck asked loc val alt
    evalAlts asked loc val@(NDCon _ _ tag' _ args') (ConCase _ tag args sc :: alts)
        = if tag == tag' then evalFields loc args' args sc else evalAlts asked loc val alts
    -- A constructor's name may be written full or resolved, so what is compared is its entry.
    evalAlts asked loc val@(NTCon _ nm _ args') (ConCase nm' _ args sc :: alts)
        = if !(resolved (gamma defs) nm) == !(resolved (gamma defs) nm') then evalFields loc args' args sc else evalAlts asked loc val alts
    evalAlts asked loc val@(NPrimVal _ c) (ConCase nm _ args sc :: alts)
        = if map PrT (isConstantType nm) == Just c then evalFields loc [] args sc else evalAlts asked loc val alts
    evalAlts asked loc val@(NType {}) (ConCase nm _ args sc :: alts)
        = if nm == knownUN KType then evalFields loc [] args sc else evalAlts asked loc val alts
    evalAlts asked loc val@(NBind pfc x (Pi fc' r e aty) scty) (alt@(ConCase nm _ args sc) :: alts)
        = if nm /= knownUN KArrow then evalAlts asked loc val alts
             else if plainArrow r e
                then evalFields loc [(pfc, aty), (pfc, MkNFClosure topopts env (NBind pfc x (Lam fc' r e aty) scty))] args sc
                else evalStuck asked loc val alt
    evalAlts asked loc (NDelay fc _ ty arg) (DelayCase tyn argn sc :: _) = evalFields loc [(fc, ty), (fc, arg)] [tyn, argn] sc
    evalAlts asked loc val@(NPrimVal _ c') (ConstCase c sc :: alts)
        = if c == c' then evalTree loc sc else evalAlts asked loc val alts
    evalAlts asked loc val (alt :: _) = evalStuck asked loc val alt

    evalStuck : {0 args : Scope} -> {0 t : Scoped} -> AskedOf -> LocalEnv free args -> NF free -> CaseAlt' t args -> Core (Walked t free args)
    evalStuck asked loc val alt = do
      logC "eval.casetree.stuck" 5 $ do
        val <- toFullNames val
        alt <- matched alt
        pure $ "Got stuck matching \{show val} against \{alt}"
      pure (StuckWith (rebase asked (blockerOf env val)) loc)

    evalFields : {0 more : Scope} -> {0 t : Scoped} -> LocalEnv free more -> Stack free ->
                 (args : List Name) -> CaseTree' t (Scope.addInner more args) -> Core (Walked t free more)
    evalFields loc args' args sc = case caseBound topopts env args' args loc of
      Nothing => pure (StuckWith Rigid loc)
      Just loc' => outerWalked args <$> evalTree loc' sc

    -- A `let` the evaluation shares, opened where a reader takes the value apart.
    opened : NF free -> Core (NF free)
    opened val@(NBind _ _ (Let _ _ v _) sc) = case letHandling topopts.running of
        Shares => opened !(applyScopeWith scope defs sc v)
        _ => pure val
    opened val = pure val

    readOperand : (FC, Closure free) -> Core (NF free)
    readOperand (_, cl) = opened !(evalClosureWith scope defs cl)

    -- Primitive and closed-natural fast paths.
    evalOp : {ar : Nat} -> Stays free -> (Vect ar (NF free) -> Maybe (NF free)) -> Stack free -> Core (NF free)
    evalOp {ar} s fn stk = case takeLocated ar stk of
      ShortOf more => pure (stuckValue s (UnderApplied more) stk)
      SplitAt ops (_ :: _) => pure (stuckValue s Rigid stk)
      SplitAt ops [] =>
        do vs <- traverseVect readOperand ops
           let Nothing = fn vs
             | Just v => pure v
           pure (stuckValue s (operationBlocker topopts env (askedOf s stk) vs) (readOperands topopts env ops vs))

    -- What a definition the evaluator runs makes of the stack it is applied
    -- to before its walk. A function on naturals the evaluator computes on
    -- counts (`naturalOf`), applied exactly (`operandsOf`), is the value it
    -- computes of its operands (`naturalResult`), or its walk starts from
    -- them as they were read. Any other definition's walk starts from the
    -- stack as it is.
    evalNatural : FC -> Name -> List DefFlag -> Stack free -> Core (Either (NF free) (Stack free))
    evalNatural fc n flgs stk = case naturalOf flgs of
      Nothing => pure (Right stk)
      Just (op ** cons) => case operandsOf op stk of
        Nothing => pure (Right stk)
        Just (ops, rest) =>
          do (os, start) <- readNaturals (operandKind op) ops rest
             pure (maybe (Right start) Left (os >>= naturalResult fc n op cons))

    -- An operation's operands read in order, as far as the first that is not
    -- what it reads: one past that cannot make it computable, so only its
    -- body reads it. Beside them the stack its walk starts from, each
    -- operand read held with what it read (`readClosure`).
    readNaturals : {0 n : Nat} -> (k : OperandKind) -> Vect n (FC, Closure free) -> (rest : Stack free) ->
                   Core (Maybe (Vect n (OperandValue k)), Stack free)
    readNaturals k [] rest = pure (Just [], rest)
    readNaturals k (op@(fc, cl) :: ops) rest
        = do v <- readOperand op
             let held = (fc, readClosure topopts env cl v)
             let Just o = operandValue k v
               | Nothing => pure (Nothing, held :: toList ops ++ rest)
             (os, start) <- readNaturals k ops rest
             pure ((o ::) <$> os, held :: start)

    evalRef : Stays free -> Stack free -> Core (NF free)
    evalRef s stk = case !(refDecision defs topopts scope (askedOf s stk)) of
      Withheld b => pure (stuckValue s b stk)
      Literal m i => pure (natValue (staysFC s) m i)
      Computes op => evalOp s (primitiveTable topopts op) (runsOn s stk)
      Walks flgs args body =>
        do Right start <- evalNatural (staysFC s) (staysName s) flgs (runsOn s stk)
             | Left v => pure v
           evalBody s args body start

    evalBody : Stays free -> (args : Scope) -> Body args -> Stack free -> Core (NF free)
    evalBody s args body start = case argsFromStack args start of
      ShortBy more =>
        do logC "eval.def.underapplied" 50 $ do
             n <- toFullNames (staysName s)
             pure "Cannot reduce under-applied \{show n}"
           pure (stuckValue s (UnderApplied more) start)
      AllGiven locs rest =>
        do countWork { definitionRuns $= S }
           walkTree body (\leaf, tree =>
             do AtLeaf locs' leafAt <- evalTree locs tree
                  | StuckWith b locs' =>
                      do logC "eval.def.stuck" 50 $ do
                           n <- toFullNames (staysName s)
                           pure "evalTree failed on \{show n}"
                         pure (stuckValue s b (respine start locs'))
                eval Leaf locs' !(leafTerm leaf leafAt) rest)

evalAt defs ev scope env = eval defs ev scope env

applyAt defs ev scope env = applyToStack defs ev scope env

evalClosureWith scope defs (MkClosure o ev locs env tm) = evalAt defs ev scope env o locs tm []
evalClosureWith scope defs (MkNFClosure ev env nf) = applyAt defs ev scope env nf []
evalClosureWith scope defs (MkNatClosure m i) = pure (natValue EmptyFC m (i - 1))
evalClosureWith scope defs (MkReadClosure _ ev env nf) = applyAt defs ev scope env nf []
evalClosureWith scope defs (MkSharedClosure _ val) = evalClosureWith scope defs val
evalClosureWith scope defs (MkMarkedClosure _ val) = evalClosureWith scope defs val

applyScopeWith scope defs (Evaluating o ev env locs sc stk) arg = evalAt defs ev scope env o (ConsL arg locs) sc stk
applyScopeWith scope defs (Applied defs' ev env sc stk) arg
    = applyAt defs' ev scope env !(applyScopeWith scope defs sc arg) stk
applyScopeWith scope defs (Sharing val sc) arg = applyScopeWith scope defs sc (MkSharedClosure arg val)

------------------------------------------------------------------------------
-- Public normalisation entry points
------------------------------------------------------------------------------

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

||| An open hole still needs unification. A solved one can expose its
||| head for comparison without making its solution globally transparent.
public export
data HoleView : Scoped where
  OpenHole, WithheldHole : HoleView free
  HoleSolution : NF free -> HoleView free

export
holeView : {auto c : Ref Ctxt Defs} -> {0 free : Scope} ->
           Defs -> Env Term free -> Closure free -> NF free -> Core (HoleView free)
holeView defs env cl (NApp fc (NMeta n i args) stk) = do
  Just d <- lookupCtxtExactById i defs.gamma | Nothing => pure WithheldHole
  case d.definition of
    Hole {} => pure OpenHole
    PMDef (MkPMDefInfo (SolvedHole _) _) _ _ => do
      let ev = askedEvaluation defaultOpts (closureAsked cl)
      let True = unfolds defs ev d | False => pure WithheldHole
      let Walks _ vs body = defDecision ev (AnUnknown i) d | _ => pure WithheldHole
      let s = UnknownStays fc n i args stk
      HoleSolution <$> evalBody defs ev ReturnsReducing env s vs body (runsOn s stk)
    _ => pure WithheldHole
holeView _ _ _ _ = pure WithheldHole

||| A binder's scope applied to the argument the binder binds
||| (`ScopeClosure`), in the live context: what every reader of a binder's
||| value does with its scope.
export
applyScope : {auto c : Ref Ctxt Defs} ->
             {0 free : Scope} -> Defs -> ScopeClosure free -> Closure free -> Core (NF free)
applyScope = applyScopeWith ReturnsEvery

||| A term normalised at an evaluation, under an explicit `LookupScope`.
nfAt : {auto c : Ref Ctxt Defs} ->
       {0 vars : Scope} ->
       Evaluation -> LookupScope -> Defs -> Env Term vars -> Term vars -> Core (NF vars)
nfAt ev scope defs env tm = evalAt defs ev scope env Whole LocalEnv.empty tm []

export
nfWith : {auto c : Ref Ctxt Defs} ->
         {0 vars : Scope} ->
         LookupScope -> Defs -> Env Term vars -> Term vars -> Core (NF vars)
nfWith = nfAt defaultOpts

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
nfOpts ev = nfAt ev ReturnsEvery

-- A value read again, applied to nothing, in the context as it is now:
-- what is run again is what a blocker the value holds says is lifted
-- (`blockerRead`), as a stored constraint is read again once its unknowns
-- may have been solved.
export
continueNF : {auto c : Ref Ctxt Defs} ->
             {0 vars : Scope} ->
             Defs -> Env Term vars -> NF vars -> Core (NF vars)
continueNF defs env stuck = applyAt defs defaultOpts ReturnsEvery env stuck []

||| Apply an elaborator continuation without reading its function back
||| into syntax. Its argument is a script result and may reduce fully.
export
applyArg : {auto c : Ref Ctxt Defs} ->
           {0 vars : Scope} ->
           Defs -> Evaluation -> Env Term vars -> NF vars -> Term vars -> Core (NF vars)
applyArg defs ev env fn arg = applyAt defs ev ReturnsEvery env fn [(getLoc arg, toClosure withAll env arg)]

||| A binder's unweakened term in a defining tail scope `tail` (`pref ++ tail = vars`),
||| evaluated directly in `env` via `Outer.Tail` without copying its AST.
export
nfTail : {auto c : Ref Ctxt Defs} ->
         {0 pref, tail, vars : Scope} ->
         Defs -> (0 same : pref ++ tail = vars) -> (shift : SizeOf pref) ->
         Env Term vars -> Term tail -> Core (NF vars)
nfTail defs same shift env tm
    = evalAt defs defaultOpts ReturnsEvery env (Tail shift same) LocalEnv.empty tm []

||| A closed term normalised in an outer scope without copying its AST.
export
nfClosed : {auto c : Ref Ctxt Defs} ->
           {0 vars : Scope} ->
           Defs -> Env Term vars -> ClosedTerm -> Core (NF vars)
nfClosed defs env tm = evalAt defs defaultOpts ReturnsEvery env Leaf LocalEnv.empty tm []

export
nfClosedWith : {auto c : Ref Ctxt Defs} ->
               {0 vars : Scope} ->
               Defs -> Env Term vars -> List (Term vars) -> ClosedTerm -> Core (NF vars)
nfClosedWith defs env args tm = go LocalEnv.empty args tm
  where
    go : {0 inner : Scope} ->
         LocalEnv vars inner -> List (Term vars) -> Term inner -> Core (NF vars)
    go locs (a :: as) (Bind _ x (Pi {}) sc)
        = go (ConsL (toClosure defaultOpts env a) locs) as sc
    go locs as@(_ :: _) (Bind _ x (Let _ _ val _) sc)
        = go (ConsL (mkClosure Leaf defaultOpts locs env (ownScope val)) locs) as sc
    go locs _ sc = evalAt defs defaultOpts ReturnsEvery env Leaf locs (ownScope sc) []

------------------------------------------------------------------------------
-- Definition queries
------------------------------------------------------------------------------

||| Whether a definition is an implementation (its result type is an interface
||| record with unique search).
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
