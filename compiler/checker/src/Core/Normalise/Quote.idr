-- SPDX-License-Identifier: BSD-3-Clause AND MIT
-- Adapted from elaboration-zoo (GluedEval.hs) and smalltt (Evaluation.hs).
-- Copyright (c) 2016, 2020, 2021, 2026 András Kovács, Edwin Brady, Bjorn Pagen
module Core.Normalise.Quote

import Core.Case.CaseTree
import Core.Context
import Core.Env
import Core.NbE
import Core.Normalise.Eval
import Core.Normalise.Run
import Core.Value

import Libraries.Data.NatSet

%default covering

-- Read back under `baseLvl : Int` (`lengthInt env`) plus `bdepth : Int`
-- crossed binders (W3.3a unboxed `Lvl`/`Ix` + W3.4b infallible `NbE`).
parameters {0 free : Scope} (defs : Defs) (env : Env Term free) (baseLvl : Int)
  mutual
    quoteArg : {0 bound : Scope} -> LookupScope ->
               (bdepth : Int) -> Closure free -> NbE (Term (bound ++ free))
    quoteArg scope bdepth (MkSharedClosure var _) = quoteArg scope bdepth var
    quoteArg _ bdepth (MkClosure o _ EmptyL _ (Local fc r@(Just False) ix)) =
      pure (quoteOuterLocal bdepth fc r o ix)
    quoteArg scope bdepth a = quoteNF scope bdepth !(evalClosureGlued scope defs a)

    quoteStack : {0 bound : Scope} -> LookupScope ->
                 (bdepth : Int) -> Stack free -> NbE (List (FC, Term (bound ++ free)))
    quoteStack scope bdepth = traverse (\(fc, a) => (fc,) <$> quoteArg scope bdepth a)

    quoteHead : {0 bound : Scope} -> LookupScope ->
                (bdepth : Int) -> FC -> NHead free -> NbE (Term (bound ++ free))
    quoteHead _ bdepth fc (NLocal mrig lvl _) =
      pure (quoteLevelLocal (baseLvl + bdepth) fc mrig lvl)
    quoteHead _ _ fc (NRef rk n) = pure (Ref fc (nameTypeOf rk) n)
    quoteHead scope bdepth fc (NMeta n i args) =
      Meta fc n i <$> traverse (quoteArg scope bdepth) args

    quoteUnfoldHead : {0 bound : Scope} -> LookupScope ->
                      (bdepth : Int) -> FC -> UnfoldHead free -> NbE (Term (bound ++ free))
    quoteUnfoldHead _ _ fc (UHTopVar n) = pure (Ref fc Func n)
    quoteUnfoldHead scope bdepth fc (UHSolved n mid margs) =
      Meta fc n mid <$> traverse (quoteArg scope bdepth) margs

    quotePi : {0 bound : Scope} -> LookupScope ->
              (bdepth : Int) -> PiInfo (Closure free) -> NbE (PiInfo (Term (bound ++ free)))
    quotePi scope bdepth = traverse (quoteArg scope bdepth)

    quoteBinder : {0 bound : Scope} -> LookupScope ->
                  (bdepth : Int) -> Binder (Closure free) -> NbE (Binder (Term (bound ++ free)))
    quoteBinder scope bdepth = traverse (quoteArg scope bdepth)

    sharedResult : ScopeClosure free -> Closure free -> Maybe (Closure free)
    sharedResult (Sharing val sc) var = sharedResult sc (MkSharedClosure var val)
    sharedResult (Applied _ _ sc []) var = sharedResult sc var
    sharedResult (Evaluating o ev env' locs sc []) var =
      case mkClosure o ev (ConsL var locs) env' sc of
        MkSharedClosure v _ => Just v
        _ => Nothing
    sharedResult _ _ = Nothing

    quoteScope : {0 x : Name} -> {0 bound : Scope} -> LookupScope ->
                 (bdepth : Int) -> ScopeClosure free -> Closure free ->
                 NbE (Term ((x :: bound) ++ free))
    quoteScope scope bdepth (Sharing val sc) var = quoteScope scope bdepth sc (MkSharedClosure var val)
    quoteScope scope bdepth (Evaluating o ev env' locs sc []) var =
      quoteArg scope bdepth (mkClosure o ev (ConsL var locs) env' sc)
    quoteScope scope bdepth sc var = case sharedResult sc var of
      Just v => quoteArg scope bdepth v
      Nothing => quoteNF scope bdepth !(applyScopeGlued scope defs sc var)

    quoteNF : {0 bound : Scope} -> LookupScope ->
              (bdepth : Int) -> NF free -> NbE (Term (bound ++ free))
    quoteNF scope bdepth (NBind fc n b sc) = do
      let var = freshLvlClosure n fc env (MkLvl (baseLvl + bdepth))
      sc' <- quoteScope {x = n} scope (bdepth + 1) sc var
      (\b' => Bind fc n b' sc') <$> quoteBinder scope bdepth b
    quoteNF scope bdepth (NApp fc f args) = do
      f' <- quoteHead scope bdepth fc f
      applyStackWithFC f' <$> quoteStack scope bdepth args
    quoteNF scope bdepth vg@(VGlue fc hd args _) = case scope of
      ReturnsReducing => case !(forceStep defs defaultOpts ReturnsReducing env vg) of
        Just v' => quoteNF ReturnsReducing bdepth v'
        Nothing => do
          f' <- quoteUnfoldHead ReturnsReducing bdepth fc hd
          applyStackWithFC f' <$> quoteStack ReturnsReducing bdepth args
      ReturnsEvery => case !(forceAll defs defaultOpts ReturnsEvery env vg) of
        VGlue fc' hd' args' _ => do
          f' <- quoteUnfoldHead ReturnsEvery bdepth fc' hd'
          applyStackWithFC f' <$> quoteStack ReturnsEvery bdepth args'
        v' => quoteNF ReturnsEvery bdepth v'
    quoteNF scope bdepth (NDCon fc n t ar args) = case literalIn args of
      Just (m, i) => pure (natTerm fc m i)
      Nothing => applyStackWithFC (Ref fc (DataCon t ar) n) <$> quoteStack scope bdepth args
    quoteNF scope bdepth (NTCon fc n ar args) =
      applyStackWithFC (Ref fc (TyCon ar) n) <$> quoteStack scope bdepth args
    quoteNF scope bdepth (NAs fc side n pat) =
      As fc side <$> quoteNF scope bdepth n <*> quoteNF scope bdepth pat
    quoteNF scope bdepth (NDelayed fc r arg) =
      TDelayed fc r <$> quoteNF scope bdepth arg
    quoteNF scope bdepth (NDelay fc r ty tm) = do
      tm' <- quoteArg scope bdepth (toHolesOnly tm)
      (\ty' => TDelay fc r ty' tm') <$> quoteArg scope bdepth (toHolesOnly ty)
    quoteNF scope bdepth (NForce fc r tm args) = do
      args' <- quoteStack scope bdepth args
      tmForced <- forceNone defs tm
      (`applyStackWithFC` args') <$> case tmForced of
        NDelay _ _ _ a => quoteArg scope bdepth a
        _ => TForce fc r <$> quoteNF scope bdepth tmForced
    quoteNF _ _ (NPrimVal fc c) = pure (PrimVal fc c)
    quoteNF _ _ (NErased fc Placeholder) = pure (Erased fc Placeholder)
    quoteNF _ _ (NErased fc Impossible) = pure (Erased fc Impossible)
    quoteNF scope bdepth (NErased fc (Dotted t)) = Erased fc . Dotted <$> quoteNF scope bdepth t
    quoteNF _ _ (NType fc u) = pure (TType fc u)

public export
interface Quote tm where
  valueInNbE : {0 vars : Scope} -> LookupScope -> Defs -> tm vars -> NbE (NF vars)
  sharingItsLets : tm vars -> tm vars

export
Quote NF where
  valueInNbE _ _ v = pure v
  sharingItsLets = partsShareLets

export
Quote Closure where
  valueInNbE = evalClosureGlued
  sharingItsLets = toSharedLets

export %inline
quoteClearedAtNbE : {0 bound, vars : Scope} ->
                    Defs -> Env Term vars -> (bdepth : Int) -> NF vars ->
                    NbE (Term (bound ++ vars))
quoteClearedAtNbE defs env bdepth v =
  quoteNF defs env (lengthInt env) {bound} ReturnsReducing bdepth v

export
quoteAtNbE : Quote tm => {0 vars : Scope} ->
             LookupScope -> Defs -> Env Term vars -> tm vars -> NbE (Term vars)
quoteAtNbE scope defs env tm = do
  chargeWorkNbE defs.gamma.sessionTrace { allocations $= S }
  quoteNF defs env (lengthInt env) {bound = []} scope 0 !(valueInNbE scope defs tm)

quoteAt : Quote tm => {auto c : Ref Ctxt Defs} -> {0 vars : Scope} ->
          LookupScope -> Defs -> Env Term vars -> tm vars -> Core (Term vars)
quoteAt scope defs env tm = liftNbE (quoteAtNbE scope defs env tm)

export
quote : Quote tm => {auto c : Ref Ctxt Defs} -> {0 vars : Scope} ->
        Defs -> Env Term vars -> tm vars -> Core (Term vars)
quote = quoteAt ReturnsEvery

export
quoteCleared : Quote tm => {auto c : Ref Ctxt Defs} -> {0 vars : Scope} ->
               Defs -> Env Term vars -> tm vars -> Core (Term vars)
quoteCleared = quoteAt ReturnsReducing

export
quoteType : Quote tm => {auto c : Ref Ctxt Defs} -> {0 vars : Scope} ->
            Defs -> Env Term vars -> tm vars -> Core (Term vars)
quoteType defs env tm = quoteCleared defs env (sharingItsLets tm)

export
quoteSpine : {auto c : Ref Ctxt Defs} -> {0 vars : Scope} ->
             Defs -> Env Term vars -> NF vars -> Core (Term vars)
quoteSpine defs env v = liftNbE (walk {bound = []} 0 v)
  where
    base : Int
    base = lengthInt env

    walk : {0 bound : Scope} -> Int -> NF vars -> NbE (Term (bound ++ vars))
    walk bdepth vg = do
      w <- forceWHNF defs defaultOpts ReturnsReducing env vg
      case w of
        NBind fc x b@(Pi {}) sc => do
          b' <- quoteBinder defs env base ReturnsReducing bdepth b
          scNF <- applyScopeGlued ReturnsReducing defs sc (freshLvlClosure x fc env (MkLvl (base + bdepth)))
          Bind fc x b' <$> walk {bound = x :: bound} (bdepth + 1) scNF
        _ => quoteNF defs env base ReturnsReducing bdepth vg

public export
data Abstracted : Scoped where
  Unabstracted : Abstracted vars
  AbstractsPi  : (fc : FC) -> (x : Name) -> (pfc : FC) -> RigCount -> PiInfo (Term vars) ->
                 Abstracted (x :: vars) -> Abstracted vars

abstractedFrom : {0 bound, vars : Scope} ->
                 Nat -> Defs -> Int -> Int -> Env Term vars -> NF vars ->
                 NbE (Abstracted (bound ++ vars))
abstractedFrom (S n) defs base bdepth env ty = do
  w <- forceWHNF defs defaultOpts ReturnsEvery env ty
  case w of
    NBind fc x (Pi pfc c p _) sc => do
      scNF <- applyScopeGlued ReturnsEvery defs sc (freshLvlClosure x fc env (MkLvl (base + bdepth)))
      sc' <- abstractedFrom {bound = x :: bound} n defs base (bdepth + 1) env scNF
      p' <- quotePi defs env base ReturnsReducing bdepth p
      pure (AbstractsPi fc x pfc c p' sc')
    _ => pure Unabstracted
abstractedFrom _ _ _ _ _ _ = pure Unabstracted

abstractedIn : {0 vars : Scope} ->
               Nat -> Defs -> Env Term vars -> Term vars -> NbE (Abstracted vars)
abstractedIn Z _ _ _ = pure Unabstracted
abstractedIn (S n) defs env (Bind fc x b@(Pi pfc c p _) sc) = do
  sc' <- abstractedIn n defs (b :: env) sc
  p' <- traverse (\t => quoteAtNbE ReturnsReducing defs env (toClosure defaultOpts env t)) p
  pure (AbstractsPi fc x pfc c p' sc')
abstractedIn n defs env tm =
  abstractedFrom {bound = []} n defs (lengthInt env) 0 env !(nfGlued defs env tm)

export
abstractedBy : {auto c : Ref Ctxt Defs} ->
               Defs -> Nat -> ClosedTerm -> Core (Abstracted Scope.empty)
abstractedBy defs n tm = do
  chargeWork defs.gamma.sessionTrace { allocations $= S }
  liftNbE (abstractedIn n defs Env.empty tm)

public export
data EraseReason
  = KeptRuntime
  | DeclaredZero
  | UnusedLinear
  | ErasedByType

public export
Eq EraseReason where
  KeptRuntime == KeptRuntime = True
  DeclaredZero == DeclaredZero = True
  UnusedLinear == UnusedLinear = True
  ErasedByType == ErasedByType = True
  _ == _ = False

public export
data CheckedTelescope : Scoped where
  CheckedReturn : (cod : Term vars) -> CheckedTelescope vars
  CheckedBind   : (fc : FC) -> (x : Name) -> (pfc : FC) ->
                  (rig : RigCount) -> (info : PiInfo (Term vars)) ->
                  (dom : Term vars) -> (reason : EraseReason) ->
                  CheckedTelescope (x :: vars) -> CheckedTelescope vars

reasonOf : RigCount -> Nat -> NatSet -> Term vars -> EraseReason
reasonOf q idx erased dom =
  if isErased q then DeclaredZero
  else if NatSet.elem idx erased then UnusedLinear
  else case dom of
         TType {} => ErasedByType
         _ => KeptRuntime

checkedFromNF : {0 bound, vars : Scope} ->
                Nat -> NatSet -> Defs -> Int -> Int -> Env Term vars -> NF vars ->
                NbE (CheckedTelescope (bound ++ vars))
checkedFromNF idx erased defs base bdepth env ty = do
  w <- forceWHNF defs defaultOpts ReturnsEvery env ty
  case w of
    NBind fc x (Pi pfc c p dom) sc => do
      scNF <- applyScopeGlued ReturnsEvery defs sc (freshLvlClosure x fc env (MkLvl (base + bdepth)))
      sc' <- checkedFromNF {bound = x :: bound} (S idx) erased defs base (bdepth + 1) env scNF
      p' <- quotePi defs env base ReturnsReducing bdepth p
      dom' <- quoteArg defs env base ReturnsReducing bdepth (toSharedLets dom)
      pure (CheckedBind fc x pfc c p' dom' (reasonOf c idx erased dom') sc')
    _ => CheckedReturn <$> quoteNF defs env base ReturnsReducing bdepth (partsShareLets ty)

export
checkedIn : {auto c : Ref Ctxt Defs} -> {0 vars : Scope} ->
            Nat -> NatSet -> Defs -> Env Term vars -> Term vars ->
            Core (CheckedTelescope vars)
checkedIn idx erased defs env tm = liftNbE (go idx env tm)
  where
    go : {0 vs : Scope} -> Nat -> Env Term vs -> Term vs -> NbE (CheckedTelescope vs)
    go i e (Bind fc x b@(Pi pfc c p dom) sc) = do
      sc' <- go (S i) (b :: e) sc
      p' <- traverse (\t => quoteAtNbE ReturnsReducing defs e (toClosure defaultOpts e t)) p
      pure (CheckedBind fc x pfc c p' dom (reasonOf c i erased dom) sc')
    go i e t = checkedFromNF {bound = []} i erased defs (lengthInt e) 0 e !(nfGlued defs e t)
