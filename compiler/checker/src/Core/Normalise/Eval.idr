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
import Core.Value

import Data.IORef
import Data.Vect
import Libraries.Data.List.SizeOf

%default covering

public export
toClosure : Evaluation -> Env Term outer -> Term outer -> Closure outer
toClosure ev env tm = MkClosure Whole ev LocalEnv.empty env tm

%inline
newGlueCache : Evaluation -> Env Term free -> NbE (IORef (GlueCache free))
newGlueCache ev env = liftIO (newIORef (Unforced ev env))

%inline
isReducingScope : LookupScope -> Bool
isReducingScope ReturnsReducing = True
isReducingScope ReturnsEvery = False

evalGluedAt : {0 free, vars, ext : Scope} ->
              Defs -> Evaluation -> LookupScope -> Env Term free ->
              Outer free ext -> LocalEnv free vars -> Term (vars ++ ext) -> Stack free -> NbE (NF free)

export
applyToStackGlued : {0 free : Scope} ->
                    Defs -> Evaluation -> LookupScope -> Env Term free ->
                    NF free -> Stack free -> NbE (NF free)

export
evalClosureGlued : {0 free : Scope} ->
                   LookupScope -> Defs -> Closure free -> NbE (NF free)

export
applyScopeGlued : {0 free : Scope} ->
                  LookupScope -> Defs -> ScopeClosure free -> Closure free -> NbE (NF free)

export
forceNone : {0 free : Scope} -> Defs -> NF free -> NbE (NF free)

export
forceStep : {0 free : Scope} ->
            Defs -> Evaluation -> LookupScope -> Env Term free ->
            NF free -> NbE (Maybe (NF free))

export
forceMetas : {0 free : Scope} ->
             Defs -> Evaluation -> Env Term free -> NF free -> NbE (NF free)

export
forceAll : {0 free : Scope} ->
           Defs -> Evaluation -> LookupScope -> Env Term free ->
           NF free -> NbE (NF free)

export
forceWHNF : {0 free : Scope} ->
            Defs -> Evaluation -> LookupScope -> Env Term free ->
            NF free -> NbE (NF free)

-- Overload supporting both 2-arg (`w3-4c-inscope`: `whnfView defs nf`) and
-- 3-arg (`w3-3b-rename`: `whnfView defs env nf`) call sites transparently!
namespace DirectView
  export %inline
  whnfView : {0 free : Scope} -> Defs -> NF free -> NbE (NF free)
  whnfView defs v = case v of
    VGlue _ _ _ cell => do
      (_, origEnv) <- origOfCache <$> liftIO (readIORef cell)
      forceWHNF defs defaultOpts ReturnsEvery origEnv v
    NApp _ (NMeta {}) _ =>
      forceWHNF defs defaultOpts ReturnsEvery Empty v
    _ => pure v

namespace EnvView
  export %inline
  whnfView : {0 free : Scope} -> Defs -> Env Term free -> NF free -> NbE (NF free)
  whnfView defs env v = forceWHNF defs defaultOpts ReturnsEvery env v

refDecision : Defs -> Evaluation -> LookupScope -> Asked -> NbE Decided
refDecision defs ev scope a = do
  Just res <- shownOrLiteral
    | Nothing => pure (waits a)
  let Nothing = literalMade a (flags res) (definition res)
    | Just (m, i) => pure (Literal m i)
  pure (if unfolds defs ev res then defDecision ev a res else waits a)
  where
    effective : LookupScope
    effective = case scope of
      ReturnsReducing => ReturnsReducing
      ReturnsEvery => lookupReturns (gamma defs)

    shownOrLiteral : NbE (Maybe GlobalDef)
    shownOrLiteral = do
      Nothing <- lookupCtxtNbE effective (askedName a) (gamma defs)
        | Just res => pure (Just res)
      let ALiteral n _ = a
        | _ => pure Nothing
      Just res <- lookupCtxtNbE ReturnsEvery n (gamma defs)
        | Nothing => pure Nothing
      pure (const res <$> literalMade a (flags res) (definition res))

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
  OnLocalLet => pure (if not (runsAll asked.running) then Just b else Nothing)
  OnAsPattern => pure (case asked.asPatterns of { KeepsAs => Just b; RemovesAs => Nothing })
  OnPrimitives k => pure (if sameTable (tableOf asked) k then Just b else Nothing)
  where
    asked : Evaluation
    asked = askedEvaluation ev a

onto : Stack free -> Stack free -> Stack free
onto args [] = args
onto args stk = args ++ stk

nilAppendRight : {0 xs, ys : List a} -> xs ++ ys = [] -> ys = []
nilAppendRight {xs = []} Refl = Refl
nilAppendRight {xs = _ :: _} Refl impossible

-- Total closed-NF scope lift (`ClosedNF -> NbE (NF free)`, 0 `believe_me`).
mutual
  embedClosedOuter : Outer [] ext -> (ext = [] ** Outer free ext)
  embedClosedOuter Whole = (Refl ** Leaf)
  embedClosedOuter Leaf = (Refl ** Leaf)
  embedClosedOuter (Tail {pref} {ext} _ same) =
    let prf = nilAppendRight {xs = pref} {ys = ext} same
    in (prf ** rewrite prf in Leaf)

  embedClosedLocs : Env Term free -> LocalEnv [] vs -> NbE (LocalEnv free vs)
  embedClosedLocs _ EmptyL = pure EmptyL
  embedClosedLocs env (ConsL c cs) = ConsL <$> embedClosedClosure env c <*> embedClosedLocs env cs

  embedClosedClosure : Env Term free -> ClosedClosure -> NbE (Closure free)
  embedClosedClosure env (MkClosure {vars} o ev locs _ tm) = do
    let (Refl ** Leaf) = embedClosedOuter o
    MkClosure {vars} Leaf ev <$> embedClosedLocs env locs <*> pure env <*> pure tm
  embedClosedClosure env (MkNFClosure ev _ nf) = MkNFClosure ev env <$> embedClosedNF env nf
  embedClosedClosure _ (MkNatClosure m i) = pure (MkNatClosure m i)
  embedClosedClosure env (MkReadClosure app ev _ nf) =
    MkReadClosure <$> embedClosedClosure env app <*> pure ev <*> pure env <*> embedClosedNF env nf
  embedClosedClosure env (MkSharedClosure var val) =
    MkSharedClosure <$> embedClosedClosure env var <*> embedClosedClosure env val
  embedClosedClosure env (MkMarkedClosure mark val) =
    MkMarkedClosure mark <$> embedClosedClosure env val

  embedClosedStack : Env Term free -> Stack [] -> NbE (Stack free)
  embedClosedStack env = traverse (\(fc, c) => (fc,) <$> embedClosedClosure env c)

  embedClosedScope : Env Term free -> ScopeClosure [] -> NbE (ScopeClosure free)
  embedClosedScope env (Evaluating {x} {vars} o ev _ locs sc stk) = do
    let (Refl ** Leaf) = embedClosedOuter o
    Evaluating {x} {vars} Leaf ev env <$> embedClosedLocs env locs <*> pure sc <*> embedClosedStack env stk
  embedClosedScope env (Applied ev _ sc stk) =
    Applied ev env <$> embedClosedScope env sc <*> embedClosedStack env stk
  embedClosedScope env (Sharing val sc) =
    Sharing <$> embedClosedClosure env val <*> embedClosedScope env sc

  embedClosedHead : Env Term free -> NHead [] -> NbE (NHead free)
  embedClosedHead _ (NLocal mrig lvl (BoundLvl b)) = pure (NLocal mrig lvl (BoundLvl b))
  embedClosedHead _ (NLocal mrig lvl FreeLvl) = pure (NLocal mrig lvl FreeLvl)
  embedClosedHead _ (NRef rk n) = pure (NRef rk n)
  embedClosedHead env (NMeta n i ma) = NMeta n i <$> traverse (embedClosedClosure env) ma

  embedClosedUnfold : Env Term free -> UnfoldHead [] -> NbE (UnfoldHead free)
  embedClosedUnfold _ (UHTopVar n) = pure (UHTopVar n)
  embedClosedUnfold env (UHSolved n i ma) = UHSolved n i <$> traverse (embedClosedClosure env) ma

  embedClosedNF : Env Term free -> ClosedNF -> NbE (NF free)
  embedClosedNF env (NBind fc x b sc) =
    NBind fc x <$> traverse (embedClosedClosure env) b <*> embedClosedScope env sc
  embedClosedNF env (NApp fc hd sp) = NApp fc <$> embedClosedHead env hd <*> embedClosedStack env sp
  embedClosedNF env (VGlue fc hd sp cell) = do
    (ev, _) <- origOfCache <$> liftIO (readIORef cell)
    VGlue fc <$> embedClosedUnfold env hd <*> embedClosedStack env sp <*> newGlueCache ev env
  embedClosedNF env (NDCon fc n t ar sp) = NDCon fc n t ar <$> embedClosedStack env sp
  embedClosedNF env (NTCon fc n ar sp) = NTCon fc n ar <$> embedClosedStack env sp
  embedClosedNF env (NAs fc s a p) = NAs fc s <$> embedClosedNF env a <*> embedClosedNF env p
  embedClosedNF env (NDelayed fc r v) = NDelayed fc r <$> embedClosedNF env v
  embedClosedNF env (NDelay fc r ty tm) = NDelay fc r <$> embedClosedClosure env ty <*> embedClosedClosure env tm
  embedClosedNF env (NForce fc r v sp) = NForce fc r <$> embedClosedNF env v <*> embedClosedStack env sp
  embedClosedNF _ (NPrimVal fc c) = pure (NPrimVal fc c)
  embedClosedNF _ (NErased fc Placeholder) = pure (NErased fc Placeholder)
  embedClosedNF _ (NErased fc Impossible) = pure (NErased fc Impossible)
  embedClosedNF env (NErased fc (Dotted t)) = NErased fc . Dotted <$> embedClosedNF env t
  embedClosedNF _ (NType fc u) = pure (NType fc u)

applyClosedSolution : {0 free : Scope} ->
                      Defs -> Evaluation -> LookupScope -> Env Term free ->
                      ClosedNF -> Stack free -> NbE (NF free)
applyClosedSolution defs ev scope env
  (NBind lfc x (Lam bfc q p ty) (Evaluating o fnEv _ locs sc [])) (argPair@(_, arg) :: rest) =
  if keepsApplied ev.running
     then do
       emb <- embedClosedNF env (NBind lfc x (Lam bfc q p ty) (Evaluating o fnEv Env.empty locs sc []))
       applyToStackGlued defs ev scope env emb (argPair :: rest)
     else do
       let (Refl ** Leaf) = embedClosedOuter o
       locs' <- embedClosedLocs env locs
       evalGluedAt defs fnEv scope env Leaf (ConsL arg locs') sc rest
applyClosedSolution defs ev scope env closedNF stk = do
  v <- embedClosedNF env closedNF
  applyToStackGlued defs ev scope env v stk

evalSolvedMeta : {0 free : Scope} ->
                 Defs -> Evaluation -> LookupScope -> Env Term free ->
                 MetaId -> MetaEntry ClosedNF -> List (Closure free) -> Stack free ->
                 NbE (NF free)
evalSolvedMeta defs ev scope env mid entry margs sp = case entry.state of
  Unsolved _ => pure (NApp entry.loc (NMeta entry.name mid margs) sp)
  Solved _ rhs mCached _ => do
    closedNF <- case mCached of
      Just cnf => pure cnf
      Nothing => do
        cnf <- evalGluedAt defs defaultOpts ReturnsEvery Env.empty Leaf LocalEnv.empty rhs []
        cacheMetaNFNbE defs.metas mid cnf
        pure cnf
    applyClosedSolution defs ev scope env closedNF (foldr (\c, rest => (EmptyFC, c) :: rest) sp margs)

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
      forced loc q !(opened !(forceWHNF defs topopts scope env !(eval o locs tm []))) stk
    eval _ _ (PrimVal loc k) _ = pure (NPrimVal loc k)
    eval _ _ (Erased loc Placeholder) _ = pure (NErased loc Placeholder)
    eval _ _ (Erased loc Impossible) _ = pure (NErased loc Impossible)
    eval o locs (Erased loc (Dotted t)) stk = NErased loc . Dotted <$> eval o locs t stk
    eval _ _ (TType loc u) _ = pure (NType loc u)

    evalTopRef : FC -> Name -> Stack free -> NbE (NF free)
    evalTopRef loc fn stk = case !(refDecision defs topopts ReturnsEvery (askedTop fn stk)) of
      Withheld b => pure (stuckTop loc fn b stk)
      Literal m i => pure (natValue loc m i)
      Computes {arity} _ => case takeLocated arity stk of
        ShortOf more => pure (stuckTop loc fn (UnderApplied more) stk)
        SplitAt _ (_ :: _) => pure (stuckTop loc fn Rigid stk)
        SplitAt _ [] => VGlue loc (UHTopVar fn) stk <$> newGlueCache topopts env
      Walks _ _ args _ => case argsFromStack args stk of
        ShortBy more => pure (stuckTop loc fn (UnderApplied more) stk)
        AllGiven _ _ => VGlue loc (UHTopVar fn) stk <$> newGlueCache topopts env

    evalMetaRef : FC -> Name -> Int -> List (Closure free) -> Stack free -> NbE (NF free)
    evalMetaRef loc nm idx margs stk = do
      Just entry <- readMetaNbE defs.metas idx
        | Nothing => pure (NApp loc (NMeta nm idx margs) stk)
      case entry.state of
        Unsolved _ => pure (NApp loc (NMeta nm idx margs) stk)
        Solved {}  =>
          if runsDefinition topopts.running True (AnUnknown idx) entry.rig []
             then VGlue loc (UHSolved nm idx margs) stk <$> newGlueCache topopts env
             else pure (NApp loc (NMeta nm idx margs) stk)

    applyStack : NF free -> Stack free -> NbE (NF free)
    applyStack (NBind loc x (Lam lfc q _ ty) sc) ((_, arg) :: rest) =
      if keepsApplied topopts.running
         then pure (NBind loc x (Let lfc q arg ty) (Applied topopts env (Sharing arg sc) rest))
         else applyStack !(applyScopeGlued scope defs sc arg) rest
    applyStack (NBind loc x b@(Let _ _ val _) sc) stk = case letHandling topopts.running of
      PutsIn => applyStack !(applyScopeGlued scope defs sc val) stk
      _ => pure (NBind loc x b (Applied topopts env sc stk))
    applyStack (NBind loc x b sc) stk = pure (NBind loc x b (Applied topopts env sc stk))
    applyStack vg@(VGlue _ _ _ _) [] = pure vg
    applyStack (VGlue loc hd sp cell) stk = do
      (origEv, origEnv) <- origOfCache <$> liftIO (readIORef cell)
      VGlue loc hd (onto sp stk) <$> newGlueCache origEv origEnv
    applyStack (NApp loc hd args) stk = case hd of
      NRef BoundName _ => pure (NApp loc hd (onto args stk))
      NRef (StuckOn b) n => do
        Just b' <- blockerRead defs topopts scope b stk
          | Nothing => evalTopRef loc n (onto args stk)
        pure (NApp loc (NRef (StuckOn b') n) (onto args stk))
      NLocal mrig lvl _ =>
        let f = lengthInt env
        in if lvl.unLvl >= 0 && lvl.unLvl < f
              then case outerLetTail topopts.running mrig (lvlToIx f lvl) env of
                     IsOuterLet o' val => eval o' LocalEnv.empty val (onto args stk)
                     NoOuterLet => pure (NApp loc hd (onto args stk))
              else pure (NApp loc hd (onto args stk))
      NMeta n i margs => evalMetaRef loc n i margs (onto args stk)
    applyStack (NDCon loc n t a args) stk = pure (NDCon loc n t a (onto args stk))
    applyStack (NTCon loc n a args) stk = pure (NTCon loc n a (onto args stk))
    applyStack (NAs loc s p t) stk = case topopts.asPatterns of
      RemovesAs => applyStack t stk
      KeepsAs => NAs loc s <$> applyStack p [] <*> applyStack t stk
    applyStack (NDelayed loc q tm) stk = NDelayed loc q <$> applyStack tm stk
    applyStack (NForce loc q tm args) stk =
      forced loc q !(opened !(forceWHNF defs topopts scope env !(applyStack tm []))) (onto args stk)
    applyStack (NErased loc (Dotted t)) stk = NErased loc . Dotted <$> applyStack t stk
    applyStack nf _ = pure nf

    forced : FC -> LazyReason -> NF free -> Stack free -> NbE (NF free)
    forced _ _ (NDelay _ _ _ arg) stk = evalLocClosure stk arg
    forced loc q tm stk = pure (NForce loc q tm stk)

    evalLocClosure : Stack free -> Closure free -> NbE (NF free)
    evalLocClosure stk (MkClosure o ev locs' env' tm') = evalGluedAt defs ev scope env' o locs' tm' stk
    evalLocClosure stk (MkNFClosure _ env' nf) = applyToStackGlued defs topopts scope env' nf stk
    evalLocClosure stk (MkNatClosure m i) = pure (natValueOn EmptyFC m (i - 1) stk)
    evalLocClosure stk (MkReadClosure applied _ env' nf) =
      applyToStackGlued defs (askedEvaluation topopts (slotAsked applied)) scope env' nf stk
    evalLocClosure stk (MkSharedClosure _ val) = evalLocClosure stk val
    evalLocClosure stk (MkMarkedClosure _ val) = evalLocClosure stk val

    evalLocal : {0 vars, ext : Scope} -> (o : Outer free ext) -> FC -> Maybe Bool ->
                Ix -> Stack free -> LocalEnv free vars -> NbE (NF free)
    evalLocal o loc mrig ix stk EmptyL =
      case outerLetTail topopts.running mrig (outerIdx o ix) env of
        IsOuterLet o' val => eval o' LocalEnv.empty val stk
        NoOuterLet => pure (NApp loc (NLocal mrig (outerLvl (lengthInt env) o ix) FreeLvl) stk)
    evalLocal o loc mrig (MkIx i) stk (ConsL x locs) =
      if i <= 0 then evalLocClosure stk x else evalLocal o loc mrig (MkIx (i - 1)) stk locs

    evalTree : {0 args : Scope} -> {0 t : Scoped} ->
               LocalEnv free args -> CaseTree' t args -> NbE (Walked t free args)
    evalTree loc (Case idx x _ alts) = do
      let slot = argumentAt idx x loc
      xval <- opened !(forceWHNF defs topopts scope env !(evalLocClosure [] slot))
      evalAlts (slotAsked slot) (readArgument topopts env idx x slot xval loc) xval alts
    evalTree loc (STerm _ tm) = pure (AtLeaf loc tm)
    evalTree loc Unmatched = pure (StuckWith Rigid loc)
    evalTree loc Impossible = pure (StuckWith Rigid loc)

    evalAlts : {0 args : Scope} -> {0 t : Scoped} -> (asked : AskedOf) ->
               LocalEnv free args -> NF free -> List (CaseAlt' t args) -> NbE (Walked t free args)
    evalAlts asked loc val [] = pure (StuckWith (rebase asked (blockerOf env val)) loc)
    evalAlts asked loc (NErased _ (Dotted tm)) alts =
      evalAlts asked loc !(opened !(forceWHNF defs topopts scope env tm)) alts
    evalAlts asked loc (NBind fc _ (Lam {}) sc) alts =
      evalAlts asked loc
        !(opened !(forceWHNF defs topopts scope env
                    !(applyScopeGlued scope defs sc (MkNFClosure topopts env (NErased fc Placeholder)))))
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

    opened : NF free -> NbE (NF free)
    opened val@(NBind _ _ (Let _ _ v _) sc) = case letHandling topopts.running of
      Shares => opened !(forceWHNF defs topopts scope env !(applyScopeGlued scope defs sc v))
      _ => pure val
    opened val = pure val

    readOperand : (FC, Closure free) -> NbE (NF free)
    readOperand (_, cl) = opened !(forceWHNF defs topopts scope env !(evalClosureGlued scope defs cl))

    evalOp : {ar : Nat} -> FC -> Name -> (Vect ar (NF free) -> Maybe (NF free)) -> Stack free -> NbE (NF free)
    evalOp {ar} fc fn op stk = case takeLocated ar stk of
      ShortOf more => pure (stuckTop fc fn (UnderApplied more) stk)
      SplitAt _ (_ :: _) => pure (stuckTop fc fn Rigid stk)
      SplitAt ops [] => do
        vs <- traverseVect readOperand ops
        pure (fromMaybe (stuckTop fc fn (operationBlocker topopts env (askedTop fn stk) vs)
                                        (readOperands topopts env ops vs))
                        (op vs))

    readNaturals : {0 n : Nat} -> (k : OperandKind) -> Vect n (FC, Closure free) -> (rest : Stack free) ->
                   NbE (Maybe (Vect n (OperandValue k)), Stack free)
    readNaturals _ [] rest = pure (Just [], rest)
    readNaturals k (op@(fc, cl) :: ops) rest = do
      v <- readOperand op
      let held = (fc, readClosure topopts env cl v)
      let Just o = operandValue k v | Nothing => pure (Nothing, held :: toList ops ++ rest)
      (os, start) <- readNaturals k ops rest
      pure ((o ::) <$> os, held :: start)

    unfoldTopOnce : FC -> Name -> Stack free -> NbE (Maybe (NF free))
    unfoldTopOnce loc fn stk = case !(refDecision defs topopts scope (askedTop fn stk)) of
      Withheld _ => pure Nothing
      Literal m i => pure (Just (natValue loc m i))
      Computes op => Just <$> evalOp loc fn (primitiveTable topopts op) stk
      Walks _ flgs args body => do
        natOrStart <- case naturalOf flgs of
          Nothing => pure (Right stk)
          Just (op ** cons) => case operandsOf op stk of
            Nothing => pure (Right stk)
            Just (ops, rest) => do
              (os, start) <- readNaturals (operandKind op) ops rest
              pure (maybe (Right start) Left (os >>= naturalResult loc fn op cons))
        case natOrStart of
          Left v => pure (Just v)
          Right start => case argsFromStack args start of
            ShortBy more => pure (Just (stuckTop loc fn (UnderApplied more) start))
            AllGiven locs rest => do
              chargeWorkNbE defs.gamma.sessionTrace { definitionRuns $= S }
              Just <$> walkTreeNbE body (\leaf, tree => do
                AtLeaf locs' leafAt <- evalTree locs tree
                  | StuckWith b locs' => pure (stuckTop loc fn b (respine start locs'))
                tm <- leaf.leafTermNbE leafAt
                eval Leaf locs' tm rest)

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

forceNone defs v@(NApp loc (NMeta nm idx margs) stk) = do
  Just entry <- readMetaNbE defs.metas idx | Nothing => pure v
  case entry.state of
    Unsolved _ => pure v
    Solved {}  => VGlue loc (UHSolved nm idx margs) stk <$> newGlueCache defaultOpts Empty
forceNone _ v = pure v

forceStep defs reqEv scope reqEnv v0 = do
  v <- forceNone defs v0
  case v of
    VGlue loc hd sp cell => do
      st <- liftIO (readIORef cell)
      let (origEv, origEnv) = origOfCache st
          effEv = case letHandling reqEv.running of
                    Shares => { running := reqEv.running } origEv
                    _      => origEv
          key   = evalKey effEv (isReducingScope scope)
      epoch <- getMetaEpochNbE defs.metas
      case st of
        Forced k ep _ _ cached =>
          if k == key && ep == epoch then pure (Just cached)
             else computeAndCache loc hd sp cell effEv origEnv key epoch
        Unforced _ _ =>
          computeAndCache loc hd sp cell effEv origEnv key epoch
    _ => pure Nothing
  where
    computeAndCache : FC -> UnfoldHead free -> Stack free -> IORef (GlueCache free) ->
                      Evaluation -> Env Term free -> Int -> Int -> NbE (Maybe (NF free))
    computeAndCache loc (UHTopVar fn) sp cell effEv origEnv key epoch = do
      Just res <- unfoldTopOnce defs effEv scope reqEnv loc fn sp | Nothing => pure Nothing
      liftIO (writeIORef cell (Forced key epoch origEv origEnv res))
      pure (Just res)
    computeAndCache loc (UHSolved nm idx margs) sp cell effEv origEnv key epoch = do
      Just entry <- readMetaNbE defs.metas idx
        | Nothing => pure (Just (NApp loc (NMeta nm idx margs) sp))
      if isUnsolvedMeta entry
         then pure (Just (NApp loc (NMeta nm idx margs) sp))
         else if not (metaUnfolds effEv scope entry)
            then pure Nothing
            else do
              res <- evalSolvedMeta defs effEv scope reqEnv idx entry margs sp
              liftIO (writeIORef cell (Forced key epoch origEv origEnv res))
              pure (Just res)

forceMetas defs ev env v0 = do
  v <- forceNone defs v0
  case v of
    VGlue _ (UHSolved {}) _ _ =>
      maybe (pure v) (forceMetas defs ev env) !(forceStep defs ev ReturnsEvery env v)
    _ => pure v

forceAll defs ev scope env v0 = do
  v <- forceNone defs v0
  case v of
    VGlue {} =>
      maybe (pure v) (forceAll defs ev scope env) !(forceStep defs ev scope env v)
    _ => pure v

forceWHNF defs ev scope env v0 = demoteGlueHead <$> forceAll defs ev scope env v0

export
nfGluedAt : {0 vars : Scope} ->
            Evaluation -> LookupScope -> Defs -> Env Term vars -> Term vars -> NbE (NF vars)
nfGluedAt ev scope defs env tm = evalGluedAt defs ev scope env Whole LocalEnv.empty tm []

export
nfGluedWith : {0 vars : Scope} -> LookupScope -> Defs -> Env Term vars -> Term vars -> NbE (NF vars)
nfGluedWith = nfGluedAt defaultOpts

export
nfGlued : {0 vars : Scope} -> Defs -> Env Term vars -> Term vars -> NbE (NF vars)
nfGlued = nfGluedWith ReturnsEvery

export
nfOptsNbE : {0 vars : Scope} -> Evaluation -> Defs -> Env Term vars -> Term vars -> NbE (NF vars)
nfOptsNbE ev defs env tm = nfGluedAt ev ReturnsEvery defs env tm >>= forceWHNF defs ev ReturnsEvery env

export
nfTailNbE : {0 pref, tail, vars : Scope} ->
            Defs -> (0 same : pref ++ tail = vars) -> (shift : SizeOf pref) ->
            Env Term vars -> Term tail -> NbE (NF vars)
nfTailNbE defs same shift env tm =
  evalGluedAt defs defaultOpts ReturnsEvery env (Tail shift same) LocalEnv.empty tm []
    >>= forceWHNF defs defaultOpts ReturnsEvery env

export
nfClosedNbE : {0 vars : Scope} -> Defs -> Env Term vars -> ClosedTerm -> NbE (NF vars)
nfClosedNbE defs env tm =
  evalGluedAt defs defaultOpts ReturnsEvery env Leaf LocalEnv.empty tm []
    >>= forceWHNF defs defaultOpts ReturnsEvery env

export
nfClosedWithNbE : {0 vars : Scope} ->
                  Defs -> Env Term vars -> List (Term vars) -> ClosedTerm -> NbE (NF vars)
nfClosedWithNbE defs env args tm =
  go LocalEnv.empty args tm >>= forceWHNF defs defaultOpts ReturnsEvery env
  where
    go : {0 inner : Scope} -> LocalEnv vars inner -> List (Term vars) -> Term inner -> NbE (NF vars)
    go locs (a :: as) (Bind _ _ (Pi {}) sc) = go (ConsL (toClosure defaultOpts env a) locs) as sc
    go locs as@(_ :: _) (Bind _ _ (Let _ _ val _) sc) =
      go (ConsL (mkClosure Leaf defaultOpts locs env (ownScope val)) locs) as sc
    go locs _ sc = evalGluedAt defs defaultOpts ReturnsEvery env Leaf locs (ownScope sc) []

envOfClosure : Closure free -> Env Term free
envOfClosure (MkClosure _ _ _ env _) = env
envOfClosure (MkNFClosure _ env _) = env
envOfClosure (MkNatClosure _ _) = Empty
envOfClosure (MkReadClosure _ _ env _) = env
envOfClosure (MkSharedClosure _ val) = envOfClosure val
envOfClosure (MkMarkedClosure _ val) = envOfClosure val

envOfScope : ScopeClosure free -> Env Term free
envOfScope (Evaluating _ _ env _ _ _) = env
envOfScope (Applied _ env _ _) = env
envOfScope (Sharing _ sc) = envOfScope sc

export
evalClosureWith : {auto c : Ref Ctxt Defs} ->
                  {0 free : Scope} -> LookupScope -> Defs -> Closure free -> Core (NF free)
evalClosureWith scope defs cl =
  let ev = askedEvaluation defaultOpts (closureAsked cl)
  in liftNbE (evalClosureGlued scope defs cl >>= forceWHNF defs ev scope (envOfClosure cl))

export
evalClosure : {auto c : Ref Ctxt Defs} -> {0 free : Scope} -> Defs -> Closure free -> Core (NF free)
evalClosure = evalClosureWith ReturnsEvery

export
evalClosureCleared : {auto c : Ref Ctxt Defs} -> {0 free : Scope} -> Defs -> Closure free -> Core (NF free)
evalClosureCleared = evalClosureWith ReturnsReducing

export
applyScopeWith : {auto c : Ref Ctxt Defs} ->
                 {0 free : Scope} -> LookupScope -> Defs -> ScopeClosure free -> Closure free -> Core (NF free)
applyScopeWith scope defs sc arg =
  liftNbE (applyScopeGlued scope defs sc arg >>= forceWHNF defs defaultOpts scope (envOfScope sc))

export
applyScope : {auto c : Ref Ctxt Defs} ->
             {0 free : Scope} -> Defs -> ScopeClosure free -> Closure free -> Core (NF free)
applyScope = applyScopeWith ReturnsEvery

public export
data HoleView : Scoped where
  OpenHole, WithheldHole : HoleView free
  HoleSolution : NF free -> HoleView free

export
holeView : {auto c : Ref Ctxt Defs} -> {0 free : Scope} ->
           Defs -> Env Term free -> Closure free -> NF free -> Core (HoleView free)
holeView defs env cl v = liftNbE $ do
  let ev = askedEvaluation defaultOpts (closureAsked cl)
  case v of
    NApp _ (NMeta _ i args) stk => peek ev i args stk
    VGlue _ (UHSolved _ i args) stk _ => peek ev i args stk
    _ => pure WithheldHole
  where
    peek : Evaluation -> Int -> List (Closure free) -> Stack free -> NbE (HoleView free)
    peek ev i margs stk = do
      Just entry <- readMetaNbE defs.metas i | Nothing => pure WithheldHole
      if isUnsolvedMeta entry
         then pure OpenHole
         else if not (runsDefinition ev.running True (AnUnknown i) entry.rig [])
            then pure WithheldHole
            else HoleSolution <$> (evalSolvedMeta defs ev ReturnsReducing env i entry margs stk
                                     >>= forceWHNF defs ev ReturnsReducing env)

nfAt : {auto c : Ref Ctxt Defs} -> {0 vars : Scope} ->
       Evaluation -> LookupScope -> Defs -> Env Term vars -> Term vars -> Core (NF vars)
nfAt ev scope defs env tm = liftNbE (nfGluedAt ev scope defs env tm >>= forceWHNF defs ev scope env)

export
nfWith : {auto c : Ref Ctxt Defs} -> {0 vars : Scope} ->
         LookupScope -> Defs -> Env Term vars -> Term vars -> Core (NF vars)
nfWith = nfAt defaultOpts

export
nf : {auto c : Ref Ctxt Defs} -> {0 vars : Scope} -> Defs -> Env Term vars -> Term vars -> Core (NF vars)
nf = nfWith ReturnsEvery

export
nfCleared : {auto c : Ref Ctxt Defs} -> {0 vars : Scope} -> Defs -> Env Term vars -> Term vars -> Core (NF vars)
nfCleared = nfWith ReturnsReducing

export
nfOpts : {auto c : Ref Ctxt Defs} -> {0 vars : Scope} ->
         Evaluation -> Defs -> Env Term vars -> Term vars -> Core (NF vars)
nfOpts ev defs env tm = liftNbE (nfOptsNbE ev defs env tm)

export
continueNF : {auto c : Ref Ctxt Defs} -> {0 vars : Scope} ->
             Defs -> Env Term vars -> NF vars -> Core (NF vars)
continueNF defs env stuck =
  liftNbE (applyToStackGlued defs defaultOpts ReturnsEvery env stuck []
             >>= forceWHNF defs defaultOpts ReturnsEvery env)

export
applyArg : {auto c : Ref Ctxt Defs} -> {0 vars : Scope} ->
           Defs -> Evaluation -> Env Term vars -> NF vars -> Term vars -> Core (NF vars)
applyArg defs ev env fn arg =
  liftNbE (applyToStackGlued defs ev ReturnsEvery env fn [(getLoc arg, toClosure withAll env arg)]
             >>= forceWHNF defs ev ReturnsEvery env)

export
nfTail : {auto c : Ref Ctxt Defs} -> {0 pref, tail, vars : Scope} ->
         Defs -> (0 same : pref ++ tail = vars) -> (shift : SizeOf pref) ->
         Env Term vars -> Term tail -> Core (NF vars)
nfTail defs same shift env tm = liftNbE (nfTailNbE defs same shift env tm)

export
nfClosed : {auto c : Ref Ctxt Defs} -> {0 vars : Scope} -> Defs -> Env Term vars -> ClosedTerm -> Core (NF vars)
nfClosed defs env tm = liftNbE (nfClosedNbE defs env tm)

export
nfClosedWith : {auto c : Ref Ctxt Defs} -> {0 vars : Scope} ->
               Defs -> Env Term vars -> List (Term vars) -> ClosedTerm -> Core (NF vars)
nfClosedWith defs env args tm = liftNbE (nfClosedWithNbE defs env args tm)

export
implementationOf : {auto c : Ref Ctxt Defs} -> Defs -> GlobalDef -> Core Implementing
implementationOf defs res = do
  let HeadFamily tn = resultHead res.type | _ => pure NoImplementation
  Just tdef <- lookupCtxtExact tn (gamma defs) | Nothing => pure NoImplementation
  case definition tdef of
    TCon _ _ _ flgs _ _ _ => pure (if uniqueAuto flgs then Implementation else NoImplementation)
    _ => pure NoImplementation
