-- SPDX-License-Identifier: BSD-3-Clause AND MIT
-- Adapted from elaboration-zoo (GluedEval.hs) and smalltt (Evaluation.hs).
-- Copyright (c) 2016, 2020, 2021, 2026 András Kovács, Edwin Brady, Bjorn Pagen
module Core.Normalise.Eval

import Core.Case.CaseTree
import Core.Context
import Core.Env
import Core.Meta.Store
import Core.NbE
import Core.Normalise.Run
import Core.Primitives
import Core.TT.Stored
import Core.Value

import Data.IORef
import Data.Vect
import Libraries.Data.List.SizeOf

%default covering

||| A closure of a term in an environment, with no local of its own.
public export
toClosure : Evaluation -> Env Term outer -> Term outer -> Closure outer
toClosure ev env tm = MkClosure Whole ev LocalEnv.empty env tm

%inline
newGlueCache : Evaluation -> Env Term free -> NbE (IORef (GlueCache free))
newGlueCache ev env = liftIO (newIORef (Unforced ev env))

------------------------------------------------------------------------------
-- What the evaluator runs at an evaluation or an environment not its own
------------------------------------------------------------------------------

evalGluedAt : {0 free, vars, ext : Scope} ->
              Defs -> Evaluation -> LookupScope -> Env Term free ->
              Outer free ext -> LocalEnv free vars -> Term (vars ++ ext) -> Stack free -> NbE (NF free)

||| A value applied to a stack in `env`: what it stopped on is read again
||| for this evaluation (`blockerRead`), and its head is left glued.
export
applyToStackGlued : {0 free : Scope} ->
                    Defs -> Evaluation -> LookupScope -> Env Term free ->
                    NF free -> Stack free -> NbE (NF free)

||| A closure evaluated under an explicit `LookupScope`, applied to nothing.
export
evalClosureGlued : {0 free : Scope} -> LookupScope -> Defs -> Closure free -> NbE (NF free)

||| A binder's scope applied to the argument the binder binds
||| (`ScopeClosure`) under an explicit `LookupScope`.
export
applyScopeGlued : {0 free : Scope} ->
                  LookupScope -> Defs -> ScopeClosure free -> Closure free -> NbE (NF free)

||| A glued value run one step: its head's definition or solution put in, at
||| the evaluation and in the environment it was glued at, whoever reads it.
||| `Nothing` where it is no glue, or where the reader's scope shows less
||| than the scope it was glued under.
export
forceStep : {0 free : Scope} -> Defs -> LookupScope -> NF free -> NbE (Maybe (NF free))

||| A value run until its head is no glue the scope unfolds.
export
forceAll : {0 free : Scope} -> Defs -> LookupScope -> NF free -> NbE (NF free)
forceAll defs scope v = maybe (pure v) (forceAll defs scope) !(forceStep defs scope v)

||| A value with no glue where a reader matches: at its head, and under a
||| delay, an as pattern or a dot, whose parts are values, not closures. Glue
||| the scope withholds stands as the stopped run it is (`demoteGlueHead`).
export
forceWHNF : {0 free : Scope} -> Defs -> LookupScope -> NF free -> NbE (NF free)
forceWHNF defs scope v0 = case !(forceAll defs scope v0) of
  NAs fc s a p => NAs fc s <$> forceWHNF defs scope a <*> forceWHNF defs scope p
  NDelayed fc r t => NDelayed fc r <$> forceWHNF defs scope t
  NErased fc (Dotted t) => NErased fc . Dotted <$> forceWHNF defs scope t
  v => pure (demoteGlueHead v)

------------------------------------------------------------------------------
-- What a run decides of a reference
------------------------------------------------------------------------------

-- A name the context shows nothing for, or whose definition the evaluation
-- does not unfold, waits for a reader that does; a closed natural's literal
-- is a value in every evaluation; a definition it unfolds is decided by what
-- it is (`defDecision`).
refDecision : Defs -> Evaluation -> LookupScope -> Asked -> NbE Decided
refDecision defs ev scope a = do
  Just res <- shownOrLiteral
    | Nothing => pure (waits a)
  let Nothing = literalMade a (flags res) (definition res)
    | Just (m, i) => pure (Literal m i)
  pure (if unfolds defs ev res then defDecision ev a res else waits a)
  where
    -- Where a cleared context hides a definition, still recognise closed
    -- natural literals so cleared conversion meets one canonical value.
    shownOrLiteral : NbE (Maybe GlobalDef)
    shownOrLiteral = do
      Nothing <- lookupCtxtNbE (seenIn defs scope) (askedName a) (gamma defs)
        | Just res => pure (Just res)
      let ALiteral n _ = a
        | _ => pure Nothing
      Just res <- lookupCtxtNbE ReturnsEvery n (gamma defs)
        | Nothing => pure Nothing
      pure (const res <$> literalMade a (flags res) (definition res))

-- What a reader of a stopped run finds of its blocker, given the new
-- arguments: still holding, asked as the reader's run would ask it; or
-- nothing, where it is lifted, so the run runs again. What nothing moves is
-- never lifted.
blockerRead : {0 free : Scope} ->
              Defs -> Evaluation -> LookupScope -> Blocker -> Stack free -> NbE (Maybe Blocker)
blockerRead _ _ _ Rigid _ = pure (Just Rigid)
blockerRead _ _ _ (UnderApplied more) stk =
  let given = length stk
  in pure (if given > more then Nothing else Just (UnderApplied (minus more given)))
blockerRead defs ev scope b@(Waiting a w) _ = case w of
  OnRef r => do
    Withheld b' <- refDecision defs asked scope r | _ => pure Nothing
    pure (Just (rebase a b'))
  OnUnknown i => do
    entry <- readMetaNbE defs.metas i
    pure (if maybe False (metaUnfolds defs asked scope) entry then Nothing else Just b)
  OnLocalLet => pure (if not (runsAll asked.running) then Just b else Nothing)
  OnAsPattern => pure (case asked.asPatterns of { KeepsAs => Just b; RemovesAs => Nothing })
  OnPrimitives k => pure (if sameTable (tableOf asked) k then Just b else Nothing)
  where
    asked : Evaluation
    asked = askedEvaluation ev a

-- A value's arguments applied to more. To none they are themselves, which
-- every read of a value already read asks.
onto : Stack free -> Stack free -> Stack free
onto args [] = args
onto args stk = args ++ stk

------------------------------------------------------------------------------
-- Core evaluator: one path for terms, stacks, locals, and case trees
------------------------------------------------------------------------------

parameters {0 free : Scope}
           (defs : Defs) (topopts : Evaluation) (scope : LookupScope) (env : Env Term free)
  mutual
    eval : {0 vars, ext : Scope} -> (o : Outer free ext) -> (locs : LocalEnv free vars) ->
           Term (vars ++ ext) -> (stk : Stack free) -> NbE (NF free)
    eval o locs (Local loc mrig ix) stk = evalLocal o loc mrig ix stk locs
    eval _ _ (Ref loc nt fn) stk = case nt of
      DataCon tag ar => pure (NDCon loc fn tag ar stk)
      TyCon ar => pure (ntCon loc fn ar stk)
      Bound => pure (NApp loc (NRef BoundName fn) stk)
      Func => evalTopRef loc fn stk
    eval o locs (Meta loc name idx args) stk =
      evalMetaRef loc name idx (metaArgs o topopts locs env args) stk
    eval o locs (Bind loc x (Lam lfc q _ ty) sc) ((_, arg) :: rest) =
      if keepsApplied topopts.running
         then pure (NBind loc x (Let lfc q arg (mkClosure o topopts locs env ty))
                                (Sharing arg (Evaluating o topopts env locs sc rest)))
         else eval o (ConsL arg locs) sc rest
    eval o locs (Bind loc x (Let lfc q val ty) sc) stk =
      let val' = mkClosure o topopts locs env val
      in case letHandling topopts.running of
           PutsIn => eval o (ConsL val' locs) sc stk
           Keeps  => pure (NBind loc x (Let lfc q val' (mkClosure o topopts locs env ty))
                                 (Evaluating o topopts env locs sc stk))
           Shares => pure (NBind loc x (Let lfc q val' (mkClosure o topopts locs env ty))
                                 (Sharing val' (Evaluating o topopts env locs sc stk)))
    eval o locs (Bind loc x b sc) stk =
      pure (NBind loc x (closeBinder o topopts locs env b) (Evaluating o topopts env locs sc stk))
    eval o locs (App loc fn arg) stk =
      eval o locs fn ((loc, mkClosure o topopts locs env arg) :: stk)
    eval o locs (As loc s n tm) stk = case topopts.asPatterns of
      RemovesAs => eval o locs tm stk
      KeepsAs => NAs loc s <$> eval o locs n stk <*> eval o locs tm stk
    eval o locs (TDelayed loc q ty) stk = NDelayed loc q <$> eval o locs ty stk
    eval o locs (TDelay loc q ty tm) _ =
      pure (NDelay loc q (mkClosure o topopts locs env ty) (mkClosure o topopts locs env tm))
    eval o locs (TForce loc q tm) stk =
      forced loc q !(exposed !(eval o locs tm [])) stk
    eval _ _ (PrimVal loc k) _ = pure (NPrimVal loc k)
    eval _ _ (Erased loc Placeholder) _ = pure (NErased loc Placeholder)
    eval _ _ (Erased loc Impossible) _ = pure (NErased loc Impossible)
    eval o locs (Erased loc (Dotted t)) stk = NErased loc . Dotted <$> eval o locs t stk
    eval _ _ (TType loc u) _ = pure (NType loc u)

    -- A defined name applied: glued where its run goes on, so that a reader
    -- compares or reads back the call before it runs it (`forceStep`), and
    -- otherwise stopped, on why it stops.
    evalTopRef : FC -> Name -> Stack free -> NbE (NF free)
    evalTopRef loc fn stk = case !(refDecision defs topopts scope (askedTop fn stk)) of
      Withheld b => pure (stuckTop loc fn b stk)
      Literal m i => pure (natValue loc m i)
      Computes {arity} _ => case takeLocated arity stk of
        ShortOf more => pure (stuckTop loc fn (UnderApplied more) stk)
        SplitAt _ (_ :: _) => pure (stuckTop loc fn Rigid stk)
        SplitAt _ [] => VGlue loc (UHTopVar fn) stk <$> newGlueCache topopts env
      Walks _ args _ => case argsFromStack args stk of
        ShortBy more => pure (stuckTop loc fn (UnderApplied more) stk)
        AllGiven _ _ => VGlue loc (UHTopVar fn) stk <$> newGlueCache topopts env

    evalMetaRef : FC -> Name -> Int -> List (Closure free) -> Stack free -> NbE (NF free)
    evalMetaRef loc nm idx margs stk = do
      entry <- readMetaNbE defs.metas idx
      if maybe False (metaUnfolds defs topopts scope) entry
         then VGlue loc (UHSolved nm idx margs) stk <$> newGlueCache topopts env
         else pure (NApp loc (NMeta nm idx margs) stk)

    -- A variable of the environment applied: its `let`'s value, where the
    -- evaluation puts it in.
    outerLocal : FC -> Maybe Bool -> Lvl -> Stack free -> NbE (NF free)
    outerLocal loc mrig lvl stk = case outerLetTail topopts.running mrig (lvlToIx (lengthInt env) lvl) env of
      IsOuterLet o val => eval o LocalEnv.empty val stk
      NoOuterLet => pure (NApp loc (NLocal mrig lvl FreeLvl) stk)

    -- Apply an evaluated argument (perhaps cached from an earlier evaluation)
    -- to a stack.
    applyStack : NF free -> Stack free -> NbE (NF free)
    applyStack (NBind loc x (Lam lfc q _ ty) sc) ((_, arg) :: rest) =
      if keepsApplied topopts.running
         then pure (NBind loc x (Let lfc q arg ty) (Applied topopts env (Sharing arg sc) rest))
         else applyStack !(applyScopeGlued scope defs sc arg) rest
    applyStack (NBind loc x b@(Let _ _ val _) sc) stk = case letHandling topopts.running of
      PutsIn => applyStack !(applyScopeGlued scope defs sc val) stk
      _ => pure (NBind loc x b (Applied topopts env sc stk))
    applyStack (NBind loc x b sc) stk = pure (NBind loc x b (Applied topopts env sc stk))
    -- Glue applied is the longer call, where this run evaluates as the glue
    -- does. A run at another evaluation applies what the glue runs to, so
    -- that how it applies it (`keepsApplied`, `letHandling`) is its own.
    applyStack vg@(VGlue loc hd sp cell) stk = do
      (ev, env') <- origOfCache <$> liftIO (readIORef cell)
      if evalKey ev False /= evalKey topopts False then applyStack !(forceWHNF defs scope vg) stk
         else if null stk then pure vg
         else VGlue loc hd (onto sp stk) <$> newGlueCache ev env'
    applyStack (NApp loc hd args) stk = case hd of
      NRef BoundName _ => pure (NApp loc hd (onto args stk))
      -- A defined name's run that stopped is run again only where what
      -- stopped it is lifted for this reader (`blockerRead`); otherwise the
      -- new arguments are put after the spine it left.
      NRef (StuckOn b) n => do
        Just b' <- blockerRead defs topopts scope b stk
          | Nothing => evalTopRef loc n (onto args stk)
        pure (NApp loc (NRef (StuckOn b') n) (onto args stk))
      NLocal mrig lvl _ => outerLocal loc mrig lvl (onto args stk)
      NMeta n i margs => evalMetaRef loc n i margs (onto args stk)
    applyStack (NDCon loc n t a args) stk = pure (NDCon loc n t a (onto args stk))
    applyStack (NTCon loc n a args) stk = pure (NTCon loc n a (onto args stk))
    applyStack (NAs loc s p t) stk = case topopts.asPatterns of
      RemovesAs => applyStack t stk
      KeepsAs => NAs loc s <$> applyStack p [] <*> applyStack t stk
    applyStack (NDelayed loc q tm) stk = NDelayed loc q <$> applyStack tm stk
    applyStack (NForce loc q tm args) stk =
      forced loc q !(exposed !(applyStack tm [])) (onto args stk)
    applyStack (NErased loc (Dotted t)) stk = NErased loc . Dotted <$> applyStack t stk
    applyStack nf _ = pure nf

    -- A value forced, applied to a stack: a delay's own value; any other
    -- stays forced.
    forced : FC -> LazyReason -> NF free -> Stack free -> NbE (NF free)
    forced _ _ (NDelay _ _ _ arg) stk = evalLocClosure stk arg
    forced loc q tm stk = pure (NForce loc q tm stk)

    -- A local's closure applied to a stack: a term at its own evaluation; a
    -- value at the run's; a value a run read, as what was applied there
    -- would be (`slotAsked`).
    evalLocClosure : Stack free -> Closure free -> NbE (NF free)
    evalLocClosure stk (MkClosure o ev locs' env' tm') = evalGluedAt defs ev scope env' o locs' tm' stk
    evalLocClosure stk (MkNFClosure _ env' nf) = applyToStackGlued defs topopts scope env' nf stk
    evalLocClosure stk (MkNatClosure m i) = pure (natValueOn EmptyFC m (i - 1) stk)
    evalLocClosure stk (MkReadClosure applied _ env' nf) =
      applyToStackGlued defs (askedEvaluation topopts (slotAsked applied)) scope env' nf stk
    evalLocClosure stk (MkSharedClosure _ val) = evalLocClosure stk val
    evalLocClosure stk (MkMarkedClosure _ val) = evalLocClosure stk val

    -- Direct indexed scope lookup: walks `locs` in O(idx) with zero allocation,
    -- and unfolds outer `Let` binders directly in their defining tail scope
    -- via `Outer.Tail` with zero `weakenNs` AST copy.
    evalLocal : {0 vars, ext : Scope} -> (o : Outer free ext) -> FC -> Maybe Bool ->
                Ix -> Stack free -> LocalEnv free vars -> NbE (NF free)
    evalLocal o loc mrig ix stk EmptyL = outerLocal loc mrig (outerLvl (lengthInt env) o ix) stk
    evalLocal o loc mrig (MkIx i) stk (ConsL x locs) =
      if i == 0 then evalLocClosure stk x else evalLocal o loc mrig (MkIx (i - 1)) stk locs

    -- Case-tree evaluation: scrutinise one local, open shared lets, keep the
    -- read value in its slot, and match alternatives.
    evalTree : {0 args : Scope} -> {0 t : Scoped} ->
               LocalEnv free args -> CaseTree' t args -> NbE (Walked t free args)
    evalTree loc (Case idx x _ alts) = do
      let slot = argumentAt idx x loc
      xval <- exposed !(evalLocClosure [] slot)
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
    evalAlts : {0 args : Scope} -> {0 t : Scoped} -> (asked : AskedOf) ->
               LocalEnv free args -> NF free -> List (CaseAlt' t args) -> NbE (Walked t free args)
    evalAlts asked loc val [] = pure (StuckWith (rebase asked (blockerOf env val)) loc)
    evalAlts asked loc (NErased _ (Dotted tm)) alts =
      evalAlts asked loc !(exposed tm) alts
    evalAlts asked loc (NBind fc _ (Lam {}) sc) alts =
      evalAlts asked loc
        !(exposed !(applyScopeGlued scope defs sc (MkNFClosure topopts env (NErased fc Placeholder))))
        (triedOnResult sc alts)
    evalAlts asked loc val (DefaultCase sc :: _) =
      if concrete val then evalTree loc sc else pure (StuckWith (rebase asked (blockerOf env val)) loc)
    evalAlts asked loc val@(NDCon _ cn tag' _ args') (ConCase _ tag args sc :: alts) =
      if tag /= tag' then evalAlts asked loc val alts else
        case (topopts.unfolding, args) of
          (TotalDefinitions, _ :: _) => do
            Just con <- lookupCtxtNbE ReturnsEvery cn defs.gamma | Nothing => pure (StuckWith Rigid loc)
            if unfolds defs topopts con then evalFields loc args' args sc else pure (StuckWith Rigid loc)
          _ => evalFields loc args' args sc
    evalAlts asked loc val@(NTCon _ nm _ args') (ConCase nm' _ args sc :: alts) =
      if resolvedNameFast (gamma defs) nm == resolvedNameFast (gamma defs) nm'
         then evalFields loc args' args sc else evalAlts asked loc val alts
    evalAlts asked loc val@(NPrimVal _ c) (ConCase nm _ args sc :: alts) =
      if map PrT (isConstantType nm) == Just c then evalFields loc [] args sc else evalAlts asked loc val alts
    evalAlts asked loc val@(NType {}) (ConCase nm _ args sc :: alts) =
      if nm == knownUN KType then evalFields loc [] args sc else evalAlts asked loc val alts
    evalAlts asked loc val@(NBind pfc x (Pi fc' r e aty) scty) (ConCase nm _ args sc :: alts) =
      if nm /= knownUN KArrow then evalAlts asked loc val alts
         else if plainArrow r e
            then evalFields loc [(pfc, aty), (pfc, MkNFClosure topopts env (NBind pfc x (Lam fc' r e aty) scty))] args sc
            else pure (StuckWith (rebase asked (blockerOf env val)) loc)
    evalAlts _ loc (NDelay fc _ ty arg) (DelayCase tyn argn sc :: _) =
      evalFields loc [(fc, ty), (fc, arg)] [tyn, argn] sc
    evalAlts asked loc val@(NPrimVal _ c') (ConstCase c sc :: alts) =
      if c == c' then evalTree loc sc else evalAlts asked loc val alts
    evalAlts asked loc val _ = pure (StuckWith (rebase asked (blockerOf env val)) loc)

    evalFields : {0 more : Scope} -> {0 t : Scoped} ->
                 LocalEnv free more -> Stack free -> (args : List Name) ->
                 CaseTree' t (Scope.addInner more args) -> NbE (Walked t free more)
    evalFields loc args' args sc = case caseBound topopts env args' args loc of
      Nothing => pure (StuckWith Rigid loc)
      Just loc' => outerWalked args <$> evalTree loc' sc

    -- A value as a walk, an operation or a force reads it: its head run, and
    -- a `let` the evaluation shares opened, since the reader takes the value
    -- apart.
    exposed : NF free -> NbE (NF free)
    exposed v0 = do
      v@(NBind _ _ (Let _ _ val _) sc) <- forceWHNF defs scope v0 | v => pure v
      case letHandling topopts.running of
        Shares => exposed !(applyScopeGlued scope defs sc val)
        _ => pure v

    readOperand : (FC, Closure free) -> NbE (NF free)
    readOperand (_, cl) = exposed !(evalClosureGlued scope defs cl)

    -- A primitive run on its operands, its value applied to what was applied
    -- to the call after it was glued.
    evalOp : {ar : Nat} -> FC -> Name -> (Vect ar (NF free) -> Maybe (NF free)) -> Stack free -> NbE (NF free)
    evalOp fc fn op stk = case takeLocated ar stk of
      ShortOf more => pure (stuckTop fc fn (UnderApplied more) stk)
      SplitAt ops rest => do
        vs <- traverseVect readOperand ops
        let v = fromMaybe (stuckTop fc fn (operationBlocker topopts env (askedTop fn (toList ops)) vs)
                                          (readOperands topopts env ops vs))
                          (op vs)
        if null rest then pure v else applyStack v rest

    -- An operation's operands read in order, as far as the first that is not
    -- what it reads: one past that cannot make it computable, so only its
    -- body reads it. Beside them the stack its walk starts from, each
    -- operand read held with what it read (`readClosure`).
    readNaturals : {0 n : Nat} -> (k : OperandKind) -> Vect n (FC, Closure free) -> (rest : Stack free) ->
                   NbE (Maybe (Vect n (OperandValue k)), Stack free)
    readNaturals _ [] rest = pure (Just [], rest)
    readNaturals k (op@(fc, cl) :: ops) rest = do
      v <- readOperand op
      let held = (fc, readClosure topopts env cl v)
      let Just o = operandValue k v | Nothing => pure (Nothing, held :: toList ops ++ rest)
      (os, start) <- readNaturals k ops rest
      pure ((o ::) <$> os, held :: start)

    -- A glued head put in, where the scope shows it.
    unfoldHead : FC -> UnfoldHead free -> Stack free -> NbE (Maybe (NF free))
    unfoldHead loc (UHSolved nm idx margs) stk = do
      Just entry <- readMetaNbE defs.metas idx | Nothing => pure Nothing
      let Solved rhs _ = entry.state
        | Unsolved => pure (Just (NApp loc (NMeta nm idx margs) stk))
      if metaUnfolds defs topopts scope entry
         then do chargeWorkNbE defs.gamma.sessionTrace { definitionRuns $= S }
                 Just <$> eval Leaf LocalEnv.empty rhs (foldr (\c, rest => (EmptyFC, c) :: rest) stk margs)
         else pure Nothing
    unfoldHead loc (UHTopVar fn) stk = case !(refDecision defs topopts scope (askedTop fn stk)) of
      Withheld _ => pure Nothing
      Literal m i => pure (Just (natValue loc m i))
      Computes op => Just <$> evalOp loc fn (primitiveTable topopts op) stk
      Walks flgs args body => do
        Right start <- evalNatural loc fn flgs stk | Left v => pure (Just v)
        let AllGiven locs rest = argsFromStack args start
          | ShortBy more => pure (Just (stuckTop loc fn (UnderApplied more) start))
        chargeWorkNbE defs.gamma.sessionTrace { definitionRuns $= S }
        Just <$> walkTreeNbE body (\leaf, tree => do
          AtLeaf locs' leafAt <- evalTree locs tree
            | StuckWith b locs' => pure (stuckTop loc fn b (respine start locs'))
          eval Leaf locs' !(leaf.leafTermNbE leafAt) rest)

    -- What a definition the evaluator runs makes of the stack it is applied
    -- to before its walk. A function on naturals the evaluator computes on
    -- counts (`naturalOf`), applied exactly (`operandsOf`), is the value it
    -- computes of its operands (`naturalResult`), or its walk starts from
    -- them as they were read. Any other definition's walk starts from the
    -- stack as it is.
    evalNatural : FC -> Name -> List DefFlag -> Stack free -> NbE (Either (NF free) (Stack free))
    evalNatural fc n flgs stk = case naturalOf flgs of
      Nothing => pure (Right stk)
      Just (op ** cons) => case operandsOf op stk of
        Nothing => pure (Right stk)
        Just (ops, rest) => do
          (os, start) <- readNaturals (operandKind op) ops rest
          pure (maybe (Right start) Left (os >>= naturalResult fc n op cons))

evalGluedAt defs ev scope env = eval defs ev scope env
applyToStackGlued defs ev scope env = applyStack defs ev scope env

evalClosureGlued scope defs (MkClosure o ev locs env tm) = evalGluedAt defs ev scope env o locs tm []
evalClosureGlued scope defs (MkNFClosure ev env nf) = applyToStackGlued defs ev scope env nf []
evalClosureGlued _ _ (MkNatClosure m i) = pure (natValue EmptyFC m (i - 1))
evalClosureGlued scope defs (MkReadClosure _ ev env nf) = applyToStackGlued defs ev scope env nf []
evalClosureGlued scope defs (MkSharedClosure _ val) = evalClosureGlued scope defs val
evalClosureGlued scope defs (MkMarkedClosure _ val) = evalClosureGlued scope defs val

applyScopeGlued scope defs (Evaluating o ev env locs sc stk) arg =
  evalGluedAt defs ev scope env o (ConsL arg locs) sc stk
applyScopeGlued scope defs (Applied ev env sc stk) arg =
  applyToStackGlued defs ev scope env !(applyScopeGlued scope defs sc arg) stk
applyScopeGlued scope defs (Sharing val sc) arg =
  applyScopeGlued scope defs sc (MkSharedClosure arg val)

-- The cell's answer is one step of the call at its own evaluation, under the
-- scope asked, from the namespaces it was read in, in the epoch no unknown has
-- been solved or given up since. It
-- may have stopped on a definition not made yet, so it is read again as any
-- value held is (`blockerRead`), and never handed out as it was kept.
forceStep defs scope (VGlue loc hd sp cell) = do
  held <- liftIO (readIORef cell)
  epoch <- getMetaEpochNbE defs.metas
  let (ev, env) = origOfCache held
      key = evalKey ev (case seenIn defs scope of { ReturnsReducing => True; ReturnsEvery => False })
      run : NbE (Maybe (NF free))
      run = do
        Just v <- unfoldHead defs ev scope env loc hd sp | Nothing => pure Nothing
        unlessFailed (writeIORef cell (Forced key epoch defs.currentNS defs.nestedNS ev env v))
        pure (Just v)
  case held of
    Forced k e current nested _ _ v =>
      if k == key && e == epoch && current == defs.currentNS && nested == defs.nestedNS
         then Just <$> applyToStackGlued defs ev scope env v []
         else run
    Unforced _ _ => run
forceStep _ _ _ = pure Nothing

||| An unknown solved since the value was made, glued to its solution at the
||| reader's evaluation, where that puts solutions in; any other value as it is.
export
forceNone : {0 free : Scope} ->
            Defs -> Evaluation -> LookupScope -> Env Term free -> NF free -> NbE (NF free)
forceNone defs ev scope env (NApp loc (NMeta nm idx margs) stk) = evalMetaRef defs ev scope env loc nm idx margs stk
forceNone _ _ _ _ v = pure v

||| A value's head as it is now (`forceNone`), with no glue (`forceWHNF`).
export
whnfView : {0 free : Scope} -> Defs -> Env Term free -> NF free -> NbE (NF free)
whnfView defs env v = forceNone defs defaultOpts ReturnsEvery env v >>= forceWHNF defs ReturnsEvery

------------------------------------------------------------------------------
-- Public normalisation entry points
------------------------------------------------------------------------------

||| A term evaluated under an explicit `LookupScope`, its head left glued.
export
nfGluedWith : {0 vars : Scope} -> LookupScope -> Defs -> Env Term vars -> Term vars -> NbE (NF vars)
nfGluedWith scope defs env tm = evalGluedAt defs defaultOpts scope env Whole LocalEnv.empty tm []

export
nfGlued : {0 vars : Scope} -> Defs -> Env Term vars -> Term vars -> NbE (NF vars)
nfGlued = nfGluedWith ReturnsEvery

whnf : {0 free : Scope} -> LookupScope -> Defs -> NbE (NF free) -> Core (NF free)
whnf scope defs v = liftNbE (v >>= forceWHNF defs scope)

||| A closure evaluated under an explicit `LookupScope`, applied to nothing.
export
evalClosureWith : {0 free : Scope} -> LookupScope -> Defs -> Closure free -> Core (NF free)
evalClosureWith scope defs cl = whnf scope defs (evalClosureGlued scope defs cl)

||| A closure evaluated, applied to nothing, in the live context.
export
evalClosure : {0 free : Scope} -> Defs -> Closure free -> Core (NF free)
evalClosure = evalClosureWith ReturnsEvery

||| A closure evaluated with only `alwaysReduce` definitions visible, without copying the context.
export
evalClosureCleared : {0 free : Scope} -> Defs -> Closure free -> Core (NF free)
evalClosureCleared = evalClosureWith ReturnsReducing

||| A binder's scope applied to the argument the binder binds
||| (`ScopeClosure`) under an explicit `LookupScope`.
export
applyScopeWith : {0 free : Scope} -> LookupScope -> Defs -> ScopeClosure free -> Closure free -> Core (NF free)
applyScopeWith scope defs sc arg = whnf scope defs (applyScopeGlued scope defs sc arg)

||| A binder's scope applied to the argument the binder binds
||| (`ScopeClosure`), in the live context: what every reader of a binder's
||| value does with its scope.
export
applyScope : {0 free : Scope} -> Defs -> ScopeClosure free -> Closure free -> Core (NF free)
applyScope = applyScopeWith ReturnsEvery

||| An open hole still needs unification. A solved one can expose its
||| head for comparison without making its solution globally transparent.
public export
data HoleView : Scoped where
  OpenHole, WithheldHole : HoleView free
  HoleSolution : NF free -> HoleView free

||| Only a hole unification may fill is open: a search, a guarded constant, a
||| delayed elaboration or an implicitly bound name is another's to settle.
export
holeView : {0 free : Scope} -> Defs -> Env Term free -> Closure free -> NF free -> Core (HoleView free)
holeView defs env cl v = case v of
  NApp _ (NMeta _ i margs) stk => view i margs stk
  VGlue _ (UHSolved _ i margs) stk _ => view i margs stk
  _ => pure WithheldHole
  where
    view : Int -> List (Closure free) -> Stack free -> Core (HoleView free)
    view i margs stk = liftNbE $ do
      Just entry <- readMetaNbE defs.metas i | Nothing => pure WithheldHole
      let ev = askedEvaluation defaultOpts (closureAsked cl)
          Solved rhs _ = entry.state
            | Unsolved => pure (if isElaborationHoleEntry entry || isOpenWrittenGoal entry
                                     then OpenHole else WithheldHole)
      if runsSolution ev.running entry.transparent entry.rig
         then HoleSolution <$> (evalGluedAt defs ev ReturnsReducing env Leaf LocalEnv.empty rhs
                                            (foldr (\c, rest => (EmptyFC, c) :: rest) stk margs)
                                  >>= forceWHNF defs ReturnsReducing)
         else pure WithheldHole

||| A term normalised at an evaluation, under an explicit `LookupScope`.
nfAt : {0 vars, ext : Scope} ->
       Evaluation -> LookupScope -> Defs -> Env Term vars -> Outer vars ext -> Term ext -> Core (NF vars)
nfAt ev scope defs env o tm = whnf scope defs (evalGluedAt defs ev scope env o LocalEnv.empty tm [])

||| A term normalised under an explicit `LookupScope`.
export
nfWith : {0 vars : Scope} -> LookupScope -> Defs -> Env Term vars -> Term vars -> Core (NF vars)
nfWith scope defs env = nfAt defaultOpts scope defs env Whole

export
nf : {0 vars : Scope} -> Defs -> Env Term vars -> Term vars -> Core (NF vars)
nf = nfWith ReturnsEvery

export
nfCleared : {0 vars : Scope} -> Defs -> Env Term vars -> Term vars -> Core (NF vars)
nfCleared = nfWith ReturnsReducing

export
nfOpts : {0 vars : Scope} -> Evaluation -> Defs -> Env Term vars -> Term vars -> Core (NF vars)
nfOpts ev defs env = nfAt ev ReturnsEvery defs env Whole

-- A value read again, applied to nothing, in the context as it is now:
-- what is run again is what a blocker the value holds says is lifted
-- (`blockerRead`), as a stored constraint is read again once its unknowns
-- may have been solved.
export
continueNF : {0 vars : Scope} -> Defs -> Env Term vars -> NF vars -> Core (NF vars)
continueNF defs env stuck = whnf ReturnsEvery defs (applyToStackGlued defs defaultOpts ReturnsEvery env stuck [])

||| Apply an elaborator continuation without reading its function back
||| into syntax. Its argument is a script result and may reduce fully.
export
applyArg : {0 vars : Scope} -> Defs -> Evaluation -> Env Term vars -> NF vars -> Term vars -> Core (NF vars)
applyArg defs ev env fn arg = whnf ReturnsEvery defs
  (applyToStackGlued defs ev ReturnsEvery env fn [(getLoc arg, toClosure withAll env arg)])

||| A term of a scope `env`'s holds (`Outer`), evaluated in `env` without
||| copying its AST.
export
nfOuter : {0 vars, ext : Scope} -> Defs -> Outer vars ext -> Env Term vars -> Term ext -> Core (NF vars)
nfOuter defs o env = nfAt defaultOpts ReturnsEvery defs env o

||| A binder's unweakened term in a defining tail scope `tail` (`pref ++ tail = vars`),
||| evaluated directly in `env` via `Outer.Tail` without copying its AST.
export
nfTail : {0 pref, tail, vars : Scope} ->
         Defs -> (0 same : pref ++ tail = vars) -> (shift : SizeOf pref) ->
         Env Term vars -> Term tail -> Core (NF vars)
nfTail defs same shift = nfOuter defs (Tail shift same)

||| A closed term normalised in an outer scope without copying its AST.
export
nfClosed : {0 vars : Scope} -> Defs -> Env Term vars -> ClosedTerm -> Core (NF vars)
nfClosed defs = nfOuter defs Leaf

||| A closed type, its leading `Pi`s given arguments, normalised.
export
nfClosedWith : {0 vars : Scope} -> Defs -> Env Term vars -> List (Term vars) -> ClosedTerm -> Core (NF vars)
nfClosedWith defs env args tm = whnf ReturnsEvery defs (go LocalEnv.empty args tm)
  where
    go : {0 inner : Scope} -> LocalEnv vars inner -> List (Term vars) -> Term inner -> NbE (NF vars)
    go locs (a :: as) (Bind _ _ (Pi {}) sc) = go (ConsL (toClosure defaultOpts env a) locs) as sc
    go locs as@(_ :: _) (Bind _ _ (Let _ _ val _) sc) =
      go (ConsL (mkClosure Leaf defaultOpts locs env (ownScope val)) locs) as sc
    go locs _ sc = evalGluedAt defs defaultOpts ReturnsEvery env Leaf locs (ownScope sc) []

------------------------------------------------------------------------------
-- Definition queries
------------------------------------------------------------------------------

||| Whether a definition is an implementation (its result type is an interface
||| record with unique search).
export
implementationOf : {auto c : Ref Ctxt Defs} -> Defs -> GlobalDef -> Core Implementing
implementationOf defs res = do
  let HeadFamily tn = resultHead res.type | _ => pure NoImplementation
  Just tdef <- lookupCtxtExact tn (gamma defs) | Nothing => pure NoImplementation
  case definition tdef of
    TCon _ _ _ flgs _ _ _ => pure (if uniqueAuto flgs then Implementation else NoImplementation)
    _ => pure NoImplementation
