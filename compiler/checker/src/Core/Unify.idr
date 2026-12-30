-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.Unify

import Core.Case.CaseTree
import Core.Context.Log
import Core.Env
import Core.LinearCheck
import Core.Normalise
import Core.Normalise.Run
import Core.Options
import public Core.UnifyState
import Core.Value

import Data.List.Quantifiers
import Data.Maybe

import Libraries.Data.List.SizeOf

import Libraries.Data.VarSet
import Libraries.Data.NatSet

import Libraries.Data.IntMap
import Libraries.Data.NameMap
import Libraries.Data.WithDefault

%hide Libraries.Data.NatSet.union
%hide Libraries.Data.NatSet.partition
%hide Libraries.Data.NatSet.toList

%default covering

public export
data UnifyMode = InLHS
               | InTerm
               | InMatch
               | InSearch

-- Need to record if we're at the top level or not, because top level things
-- can have Force and Delay inserted, and may have been postponed.
public export
record UnifyInfo where
  constructor MkUnifyInfo
  atTop : Bool
  umode : UnifyMode

export
inTerm : UnifyInfo
inTerm = MkUnifyInfo True InTerm

export
inLHS : UnifyInfo
inLHS = MkUnifyInfo True InLHS

inMatch : UnifyInfo
inMatch = MkUnifyInfo True InMatch

lower : UnifyInfo -> UnifyInfo
lower = { atTop := False }

Eq UnifyMode where
   InLHS == InLHS = True
   InTerm == InTerm = True
   InMatch == InMatch = True
   InSearch == InSearch = True
   _ == _ = False

Eq UnifyInfo where
  x == y = atTop x == atTop y && umode x == umode y

Show UnifyMode where
  show InLHS = "InLHS"
  show InTerm = "InTerm"
  show InMatch = "InMatch"
  show InSearch = "InSearch"

-- If we're unifying a Lazy type with a non-lazy type, we need to add an
-- explicit force or delay to the first argument to unification, and between
-- Lazy and Inf both. This says which, if any, at the very top level only.
public export
data AddLazy = NoLazy | AddForce LazyReason | AddDelay LazyReason | Redelay LazyReason LazyReason

export
Show AddLazy where
  show NoLazy = "NoLazy"
  show (AddForce _) = "AddForce"
  show (AddDelay _) = "AddDelay"
  show (Redelay _ _) = "Redelay"

public export
record UnifyResult where
  constructor MkUnifyResult
  ||| The constraints it postponed, none or some.
  constraints : Maybe Postponed
  holesSolved : Bool -- did we solve any holes
  addLazy : AddLazy

-- Two results, their postponed constraints joined in one step: no
-- constraint is in both (`Postponed`), so a join compares or copies none
-- of them: one step, counted as the work the scaling fixtures hold to a
-- law.
export
joinPostponed : {auto c : Ref Ctxt Defs} -> Maybe Postponed -> Maybe Postponed -> Core (Maybe Postponed)
joinPostponed Nothing ys = pure ys
joinPostponed xs Nothing = pure xs
joinPostponed (Just xs) (Just ys)
    = do countWork { constraintJoinWork $= S }
         pure (Just (Both xs ys))

union : {auto c : Ref Ctxt Defs} -> UnifyResult -> UnifyResult -> Core UnifyResult
union u1 u2
    = do cs <- joinPostponed (constraints u1) (constraints u2)
         pure (MkUnifyResult cs
                             (holesSolved u1 || holesSolved u2)
                             NoLazy) -- only top level, so assume no annotation

constrain : Int -> UnifyResult
constrain c = MkUnifyResult (Just (One c)) False NoLazy

success : UnifyResult
success = MkUnifyResult Nothing False NoLazy

solvedHole : UnifyResult
solvedHole = MkUnifyResult Nothing True NoLazy

-- In a call of unification, the first term is the given type and the
-- second the expected one.
public export
interface Unify tm where
  -- Unify returns a list of ids referring to newly added constraints
  unify : {vars : Scope} ->
          {auto c : Ref Ctxt Defs} ->
          {auto u : Ref UST UState} ->
          UnifyInfo ->
          FC -> Env Term vars ->
          tm vars -> tm vars ->
          Core UnifyResult
  -- As unify but at the top level can allow lazy/non-lazy to be mixed in
  -- order to infer annotations
  unifyWithLazy : {vars : Scope} ->
                  {auto c : Ref Ctxt Defs} ->
                  {auto u : Ref UST UState} ->
                  UnifyInfo ->
                  FC -> Env Term vars ->
                  tm vars -> tm vars ->
                  Core UnifyResult
  unifyWithLazy = unify

||| How an automatic search's goals grow along one of its paths: through
||| unknowns a later round of elaboration may fix, or with every part of both
||| goals known, when no later round can change the search.
public export
data Growth = ThroughUnknowns | Settled

||| A search that grew: a later goal of one of its paths into which an
||| earlier goal of the same type constructor embeds. The goals are closed
||| over their environments and read in the context the search had when it
||| met them, which holds the unknowns its own steps made; the names are the
||| hints the search applied between them, in order.
public export
record Grown where
  constructor MkGrown
  growth : Growth
  context : Context
  earlier : ClosedTerm
  later : ClosedTerm
  hints : List Name

||| A search that met a goal again: a later goal of one of its paths
||| convertible with an earlier one. The search finds nothing there for the
||| goal it sought, which is closed and read in the context the search had
||| when it met the repeat.
public export
record Repeat where
  constructor MkRepeat
  context : Context
  sought : ClosedTerm

||| What a step of the automatic search gives when it throws no error: what
||| it found, a goal it repeated, or the growth that stopped it. A repeat
||| fails the step, as upstream's cycle check does, and as an error does:
||| each of the search's choices undoes it and tries what else it has. A
||| growth fails nothing, so no choice can let a sibling answer instead:
||| each passes it up, and the whole search ends with it. All three are
||| values, so every combinator passes each up by its type.
public export
data Searched : Type -> Type where
  Found : a -> Searched a
  Repeated : Repeat -> Searched a
  Grows : Grown -> Searched a

export
Functor Searched where
  map f (Found a) = Found (f a)
  map f (Repeated r) = Repeated r
  map f (Grows g) = Grows g

-- Defined in Core.AutoSearch. A search that finds nothing, by an error, a
-- repeat or a growth, leaves the unknowns and solutions its steps made to
-- its caller to undo, so the search is retried, or refused, whole.
export
search : {auto c : Ref Ctxt Defs} ->
         {auto u : Ref UST UState} ->
         FC -> RigCount -> (defaults : Bool) ->
         (defining : Name) -> (goal : ClosedTerm) -> Core (Searched ClosedTerm)

ufail : FC -> String -> Core a
ufail loc msg = throw (GenericMsg loc msg)

convertError : {vars : _} ->
               {auto c : Ref Ctxt Defs} ->
               FC -> Env Term vars -> NF vars -> NF vars -> Core a
convertError loc env x y
    = do defs <- get Ctxt
         throw (CantConvert loc (gamma defs)
                                env !(quoteCleared defs env x)
                                    !(quoteCleared defs env y))

-- Which way round a unification's two terms stand: the given type first,
-- as the constraint states it, or swapped, so that an error and a
-- postponed constraint state the given type first again.
data Sides = InOrder | Swapped

convertErrorS : {vars : _} ->
                {auto c : Ref Ctxt Defs} ->
                Sides -> FC -> Env Term vars -> NF vars -> NF vars -> Core a
convertErrorS InOrder loc env x y = convertError loc env x y
convertErrorS Swapped loc env x y = convertError loc env y x

-- What a dependency query collects from metavariable entries:
-- - `BareFrontier`: unsolved unknowns reachable through solved definitions.
-- - `WithTypeDeps`: also includes unknowns reachable from each open meta's type.
-- - `SolutionGraph`: retain solved entries when replacing an existing definition.
data DepDemand = BareFrontier | WithTypeDeps | SolutionGraph

-- Per-query state for one shared dependency walk (never kept across mutable
-- `Ctxt` generations). Separating `visiting` from `done` guarantees back edges
-- are never mistaken for empty frontiers and never poison `defs.frontiers`.
record DepWalk where
  constructor MkDepWalk
  visiting : IntMap ()
  done : IntMap ()
  openSet : IntMap ()

data FrState = FrExact (IntMap ()) | FrShared | FrCyclic

addFr : FrState -> FrState -> FrState
addFr FrCyclic _ = FrCyclic
addFr _ FrCyclic = FrCyclic
addFr FrShared _ = FrShared
addFr _ FrShared = FrShared
addFr (FrExact a) (FrExact b) = FrExact (IntMap.mergeLeft a b)

-- Shared dependency collector over solved holes' solutions (`defs.frontiers`),
-- collecting directly into `IntMap ()` without intermediate list-of-lists joins.
collectDeps : {auto c : Ref Ctxt Defs} -> DepDemand -> IntMap () -> Core (IntMap ())
collectDeps demand seeds
    = do st1 <- walkSeeds (MkDepWalk IntMap.empty IntMap.empty IntMap.empty) (IntMap.keys seeds)
         case demand of
              SolutionGraph => pure st1.done
              BareFrontier => pure st1.openSet
              WithTypeDeps =>
                do gam <- gamma <$> get Ctxt
                   st2 <- foldlC (addTypeDeps gam) st1 (IntMap.keys st1.openSet)
                   pure st2.openSet
  where
    entriesIn : Body as -> Core (List Int)
    entriesIn body
        = walkTree body $ \leaf, tree => case tree of
               STerm _ x => IntMap.keys . termMetas IntMap.empty <$> leafTerm leaf x
               _ => pure []

    mutual
      visitChildren : DepWalk -> Bool -> FrState -> List Int -> Core (DepWalk, Bool, FrState)
      visitChildren st changed acc [] = pure (st, changed, acc)
      visitChildren st changed acc (j :: js)
          = do (st', out, solved) <- visitNode st j
               visitChildren st' (changed || solved) (addFr acc out) js

      visitNode : DepWalk -> Int -> Core (DepWalk, FrState, Bool)
      visitNode st i
          = if isJust (IntMap.lookup i st.openSet) then pure (st, FrExact (IntMap.singleton i ()), False)
            else if isJust (IntMap.lookup i st.visiting) then pure (st, FrCyclic, True)
            else if isJust (IntMap.lookup i st.done) then pure (st, FrShared, True)
            else do defs <- get Ctxt
                    case (demand, !(lookupDefExact (Resolved i) (gamma defs))) of
                         -- A cached frontier contracts paths through solved entries.
                         -- Here only reachability matters, so mark each entry on discovery.
                         (SolutionGraph, Just (PMDef _ _ body)) => do
                           seen <- walkSeeds ({ done $= IntMap.insert i () } st) !(entriesIn body)
                           pure (seen, FrShared, True)
                         (SolutionGraph, Just (Guess tm _ _)) => do
                           seen <- walkSeeds ({ done $= IntMap.insert i () } st)
                                             (IntMap.keys (termMetas IntMap.empty tm))
                           pure (seen, FrShared, True)
                         (_, Just (PMDef _ _ body)) =>
                           do let st0 = { visiting $= IntMap.insert i () } st
                              (wasCached, children) <- case IntMap.lookup i (frontiers defs) of
                                Just fr => pure (True, fr)
                                Nothing => (False,) <$> entriesIn body
                              (st1, changed, acc) <- visitChildren st0 False (FrExact IntMap.empty) children
                              let stFin = { visiting $= IntMap.delete i,
                                            done $= IntMap.insert i () } st1
                              let out = if wasCached && not changed
                                           then FrExact (foldl (\m, k => IntMap.insert k () m) IntMap.empty children)
                                           else acc
                              case out of
                                   FrExact m => when (not wasCached || changed) $
                                                  update Ctxt { frontiers $= IntMap.insert i (IntMap.keys m) }
                                   FrShared => when (not wasCached) $
                                                 update Ctxt { frontiers $= IntMap.insert i children }
                                   _ => pure ()
                              pure (stFin, out, True)
                         _ =>
                           let st' = { openSet $= IntMap.insert i (),
                                       done $= IntMap.insert i () } st in
                           pure (st', FrExact (IntMap.singleton i ()), False)

      walkSeeds : DepWalk -> List Int -> Core DepWalk
      walkSeeds = foldlC (\s, i => fst <$> visitNode s i)

    addTypeDeps : Context -> DepWalk -> Int -> Core DepWalk
    addTypeDeps gam st i
        = case !(lookupCtxtExact (Resolved i) gam) of
               Nothing => pure st
               Just gdef => walkSeeds st (IntMap.keys (termMetas IntMap.empty gdef.type))

unknownsOf : {auto c : Ref Ctxt Defs} -> DepDemand -> Term vars -> Core (IntMap ())
unknownsOf demand tm = collectDeps demand (termMetas IntMap.empty tm)

envMetas : IntMap () -> Env Term vs -> IntMap ()
envMetas acc [] = acc
envMetas acc (b :: bs) = envMetas (foldr (flip termMetas) acc b) bs

-- Accumulated binder frames carried in NF space without eager quoting.
-- Stored innermost-first: `(freshBoundName, binderName, binderClosure)`.
ScopeBounds : Scope -> Type
ScopeBounds vars = List (Name, Name, Binder (Closure vars))

isBoundVar : ScopeBounds vars -> Name -> Bool
isBoundVar bs n = any (\(bn, _, _) => bn == n) bs

openBounds : {auto c : Ref Ctxt Defs} -> {vars : Scope} ->
             Defs -> Env Term vars -> ScopeBounds vars ->
             Core (bs : Scope ** (Env Term (bs ++ vars), Bounds bs))
openBounds defs env bounds = go env None (reverse bounds)
  where
    go : {bs : Scope} -> Env Term (bs ++ vars) -> Bounds bs ->
         List (Name, Name, Binder (Closure vars)) ->
         Core (out : Scope ** (Env Term (out ++ vars), Bounds out))
    go {bs} env' sub [] = pure (bs ** (env', sub))
    go env' sub ((xn, bxn, bcl) :: rest) = do
      btm <- traverse (quoteType defs env) bcl
      let btm' = map (refsToLocals sub) btm
      go (extend bxn btm' env') (Add bxn xn sub) rest

materializeBounds : {auto c : Ref Ctxt Defs} -> {vars : Scope} ->
                    Defs -> Env Term vars -> ScopeBounds vars ->
                    NF vars -> NF vars ->
                    Core (vs : Scope ** (Env Term vs, Term vs, Term vs))
materializeBounds defs env bounds x y = do
  (bs ** (env', sub)) <- openBounds defs env bounds
  tmx <- quoteCleared defs env x
  tmy <- quoteCleared defs env y
  pure ((bs ++ vars) ** (env', refsToLocals sub tmx, refsToLocals sub tmy))

-- The unsolved unknowns a set of postponed constraints reaches, including
-- unknowns in the types of unsolved holes they mention (since instantiation
-- and invertible-app unification inspect a hole's type).
unknownsOfConstraints : {auto c : Ref Ctxt Defs} ->
                        {auto u : Ref UST UState} ->
                        List Int -> Core (IntMap ())
unknownsOfConstraints cids
    = do ust <- get UST
         defs <- get Ctxt
         collectDeps WithTypeDeps (foldl (addConstr (gamma defs) ust.constraints) IntMap.empty cids)
  where
    addConstr : Context -> IntMap Constraint -> IntMap () -> Int -> IntMap ()
    addConstr gam store acc cid
        = case IntMap.lookup cid store of
               Just (MkConstraint _ _ env x y) =>
                 nfMetas (Just gam) (nfMetas (Just gam) (envMetas acc env) x) y
               Nothing => acc

postpone : {vars : _} ->
           {auto c : Ref Ctxt Defs} ->
           {auto u : Ref UST UState} ->
           FC -> UnifyInfo -> String ->
           Env Term vars -> NF vars -> NF vars -> Core UnifyResult
postpone loc mode logstr env x y
    = do defs <- get Ctxt
         logC "unify.postpone" 10 $
              do xq <- quote defs env x
                 yq <- quote defs env y
                 pure (logstr ++ ": " ++ show !(toFullNames xq) ++
                                    " =?= " ++ show !(toFullNames yq))

         -- If we're blocked because a name is undefined, give up
         checkDefined defs x
         checkDefined defs y

         c <- addConstraint (MkConstraint loc (atTop mode) env x y)
         log "unify.postpone" 10 $
                 show c ++ " NEW CONSTRAINT " ++ show loc
         logNF "unify.postpone" 10 "X" env x
         logNF "unify.postpone" 10 "Y" env y
         pure (constrain c)
  where
    checkDefined : Defs -> NF vars -> Core ()
    checkDefined defs (NApp _ (NRef _ n) _)
        = do Just _ <- lookupCtxtExact n (gamma defs)
                  | _ => throw (UndefinedName loc n)
             pure ()
    checkDefined _ _ = pure ()

postponeS : {vars : _} ->
            {auto c : Ref Ctxt Defs} ->
            {auto u : Ref UST UState} ->
            Sides -> FC -> UnifyInfo -> String -> Env Term vars ->
            NF vars -> NF vars ->
            Core UnifyResult
postponeS InOrder loc mode logstr env x y = postpone loc mode logstr env x y
postponeS Swapped loc mode logstr env x y = postpone loc (lower mode) logstr env y x

-- Erased scope-length lemmas for identity spine abstraction (`compatTerm`).
0 addZ : (a : Nat) -> a + Z = a
addZ Z = Refl
addZ (S a) = cong S (addZ a)

0 addS : (a, b : Nat) -> a + S b = S (a + b)
addS Z _ = Refl
addS (S a) b = cong S (addS a b)

0 compatOfLen : {xs, ys : Scope} -> length xs = length ys -> CompatibleVars xs ys
compatOfLen {xs = []} {ys = []} _ = Pre
compatOfLen {xs = _ :: _} {ys = _ :: _} prf = Ext (compatOfLen (predEq prf))
  where
    0 predEq : S m = S n -> m = n
    predEq Refl = Refl
compatOfLen {xs = []} {ys = _ :: _} Refl impossible
compatOfLen {xs = _ :: _} {ys = []} Refl impossible

data ExactLen : Scope -> Nat -> Type where
  IsExactLen : (0 eq : length vs = k) -> ExactLen vs k

exactLen : (vs : Scope) -> (k : Nat) -> Maybe (ExactLen vs k)
exactLen [] Z = Just (IsExactLen Refl)
exactLen (_ :: vs) (S k) = case exactLen vs k of
  Just (IsExactLen prf) => Just (IsExactLen (cong S prf))
  Nothing => Nothing
exactLen _ _ = Nothing

data IdTrack = IdEmpty | IdAt Nat | NotId

data SpineArgs : Nat -> Scope -> Type where
  NoArgs : SpineArgs Z vars
  ConsArg : Var vars -> SpineArgs n vars -> SpineArgs (S n) vars

-- Privately constructed, scope-indexed metavariable spine projection.
-- `IdSpine` covers every binder of `vars` in exact application order
-- `[k-1, ..., 0]`, so every term in `vars` is in domain and abstraction
-- preserves de Bruijn indices via `compatTerm` without `Thin` or `LArray`.
-- `SubSpine` carries a distinct proper subset or non-identity permutation
-- whose domain bitset `used`, `arity`, and ordered `args` agree by construction.
data SpineProj : Scope -> Type where
  IdSpine : (arity : Nat) -> (0 sameLen : length vars = arity) -> SpineProj vars
  SubSpine : (arity : Nat) -> (used : NatSet) -> SpineArgs arity vars -> SpineProj vars

projArity : SpineProj vars -> Nat
projArity (IdSpine k _) = k
projArity (SubSpine k _ _) = k

-- Pure O(|tm|) scope-membership test with O(1) bitset lookups and zero term allocation.
termInSet : Nat -> NatSet -> Term vs -> Bool
termInSet d dom (Local _ _ idx _) = idx < d || NatSet.elem (minus idx d) dom
termInSet d dom (Meta _ _ _ xs) = all (termInSet d dom) xs
termInSet d dom (Bind _ _ b sc) = all (termInSet d dom) b && termInSet (S d) dom sc
termInSet d dom (App _ f a) = termInSet d dom f && termInSet d dom a
termInSet d dom (As _ _ a p) = termInSet d dom a && termInSet d dom p
termInSet d dom (TDelayed _ _ t) = termInSet d dom t
termInSet d dom (TDelay _ _ t a) = termInSet d dom t && termInSet d dom a
termInSet d dom (TForce _ _ t) = termInSet d dom t
termInSet d dom (Erased _ (Dotted t)) = termInSet d dom t
termInSet _ _ _ = True

inDomain : SpineProj vars -> Term vars -> Bool
inDomain (IdSpine _ _) _ = True
inDomain (SubSpine _ dom _) tm = termInSet 0 dom tm

-- Single-pass O(k) pattern-spine builder: rejects non-locals and duplicates,
-- distinguishes exact identity `[k-1, ..., 0]` from permutations/subsets, and
-- avoids `fromVarSet`, `Thin`, and quadratic per-variable projection walks.
patternSpine : {vars : Scope} -> (a -> Maybe (Var vars)) -> List a ->
               Maybe (SpineProj vars)
patternSpine {vars} asVar = go Z NatSet.empty IdEmpty
  where
    stepId : IdTrack -> Nat -> IdTrack
    stepId IdEmpty idx = IdAt idx
    stepId (IdAt (S prev)) idx = if idx == prev then IdAt prev else NotId
    stepId _ _ = NotId

    maybeId : Nat -> NatSet -> SpineProj vars
    maybeId seen used = case exactLen vars seen of
      Just (IsExactLen eq) => IdSpine seen eq
      Nothing => SubSpine Z used NoArgs

    go : Nat -> NatSet -> IdTrack -> List a -> Maybe (SpineProj vars)
    go seen used IdEmpty [] = Just (maybeId seen used)
    go seen used (IdAt Z) [] = Just (maybeId seen used)
    go _ used _ [] = Just (SubSpine Z used NoArgs)
    go seen used track (x :: xs) = case asVar x of
      Nothing => Nothing
      Just v =>
        let idx = varIdx v in
        if NatSet.elem idx used
           then Nothing
           else case go (S seen) (NatSet.insert idx used) (stepId track idx) xs of
                     Nothing => Nothing
                     Just sp@(IdSpine _ _) => Just sp
                     Just (SubSpine k dom rest) => Just (SubSpine (S k) dom (ConsArg v rest))

-- Distinctness and argument order are checked here. The solution must
-- subsequently pass the occurs check and stay inside this projection's domain.
patternEnv : {auto c : Ref Ctxt Defs} -> {vars : Scope} ->
             Defs -> Env Term vars -> List (Closure vars) -> Core (Maybe (SpineProj vars))
patternEnv defs env args = patternSpine asLocal <$> traverse readArg args
  where
    readArg : Closure vars -> Core (NF vars)
    readArg cl = do
      v <- evalClosureCleared defs cl
      case !(holeView defs env cl v) of
        HoleSolution head => pure head
        _ => pure v

    asLocal : NF vs -> Maybe (Var vs)
    asLocal (NErased _ (Dotted t)) = asLocal t
    asLocal (NAs _ _ _ p) = asLocal p
    asLocal (NApp _ (NLocal _ _ p) []) = Just (MkVar p)
    asLocal _ = Nothing

patternEnvTm : {vars : Scope} -> List (Term vars) -> Maybe (SpineProj vars)
patternEnvTm = patternSpine (\case Local _ _ _ p => Just (MkVar p)
                                   _ => Nothing)

-- Check that the metavariable doesn't occur in the solution. It is a hole,
-- so it occurs where it is one of the unsolved unknowns the solution
-- reaches through the solutions of those solved (`unknownsOf`, which keeps
-- what each solution reaches). If it does, normalising might help. If it
-- still does, that's an error.
occursCheck : {vars : _} ->
              {auto c : Ref Ctxt Defs} ->
              FC -> Env Term vars ->
              Name -> (mref : Int) -> Term vars -> Core (Maybe (Term vars))
occursCheck fc env mname mref tm
    = do unresolved <- unknownsOf BareFrontier tm
         case IntMap.lookup mref unresolved of
              Nothing => pure (Just tm)
              Just _ => do defs <- get Ctxt
                           tmnf <- normalise defs env tm
                           openNf <- unknownsOf BareFrontier tmnf
                           case IntMap.lookup mref openNf of
                                Nothing => pure (Just tmnf)
                                Just _ => do failOnStrongRigid False
                                                (throw (CyclicMeta fc env mname tmnf))
                                                tmnf
                                             pure Nothing
  where
    -- Throw an occurs check failure if the name appears 'strong rigid',
    -- under constructors alone: any function may drop it, a variable one
    -- too (`n = S (g n)` holds at 1 where `g` is `const 0`).
    failOnStrongRigid : Bool -> Core () -> Term vars -> Core ()
    failOnStrongRigid bad err (Meta _ n _ _)
        = if bad && n == mname
             then err
             else pure ()
    failOnStrongRigid bad err tm
        = case getFnArgs tm of
               (Ref _ nt _, args) => when (isJust (isCon nt)) $ traverse_ (failOnStrongRigid True err) args
               _ => pure ()

||| A solution under a `let`, which is left out where the solution does not
||| use it: its value would run with the solution.
export
letUsed : FC -> (x : Name) -> Binder (Term vars) -> Term (x :: vars) -> Term vars
letUsed fc x b sc = fromMaybe (Bind fc x b sc) (shrink sc (Drop Refl))

-- A written goal is an obligation of its author. Two importers choosing
-- different solutions would make incompatible equations provable by Refl.
assignable : Context -> Int -> GlobalDef -> Bool
assignable ctx i def = i >= ctx.firstEntry && case def.definition of
  Hole _ WrittenGoal => False
  Hole _ _ => True
  PMDef info _ _ => case info.holeInfo of
    SolvedHole _ => True
    _ => False
  _ => False

data Assignment : (0 ctx : Context) -> Int -> Type where
  LocalMeta : (def : GlobalDef) -> (0 ok : assignable ctx i def = True) -> Assignment ctx i

assignment : (ctx : Context) -> (i : Int) -> Core (Maybe (Assignment ctx i))
assignment ctx i = do
  Just def <- lookupCtxtExactById i ctx | Nothing => pure Nothing
  pure (permit def)
  where
    permit : GlobalDef -> Maybe (Assignment ctx i)
    permit def with (assignable ctx i def) proof ok
      _ | True = Just (LocalMeta def ok)
      _ | False = Nothing

-- Structural transparency of a solved hole under cleared evaluation.
-- `ReduceInline`: every peeled lambda parameter (including over-application
-- lambdas) occurs at most once, with no `Let`/`PLet`, beta-redex, `TDelay`,
-- `TForce`, `Dotted`, `As`, or nested `Meta`, so unfolding cannot duplicate an
-- argument into a growing tree or expose hidden work.
-- `KeepShared`: keep the solved definition opaque under cleared evaluation so
-- arguments and computations remain shared behind the hole's entry.
data SolutionReduction = KeepShared | ReduceInline

solutionReduction : ClosedTerm -> SolutionReduction
solutionReduction tm = maybe KeepShared (const ReduceInline) (peel NatSet.empty tm)
  where
    mutual
      checkPiTy : {0 ws : Scope} -> Nat -> NatSet -> PiInfo (Term ws) -> Term ws -> Maybe NatSet
      checkPiTy inner seen (DefImplicit d) ty = inertTerm inner seen d >>= \s => inertTerm inner s ty
      checkPiTy inner seen _ ty = inertTerm inner seen ty

      inertTerms : {0 ws : Scope} -> Nat -> NatSet -> List (Term ws) -> Maybe NatSet
      inertTerms _ seen [] = Just seen
      inertTerms inner seen (t :: ts) = inertTerm inner seen t >>= \s => inertTerms inner s ts

      inertTerm : {0 ws : Scope} -> Nat -> NatSet -> Term ws -> Maybe NatSet
      inertTerm inner seen (Local _ _ idx _)
          = if idx < inner then Just seen
            else let p = minus idx inner in
                     if NatSet.elem p seen then Nothing else Just (NatSet.insert p seen)
      inertTerm _ seen (Ref {}) = Just seen
      inertTerm _ seen (PrimVal {}) = Just seen
      inertTerm _ seen (TType {}) = Just seen
      inertTerm _ seen (Erased _ Placeholder) = Just seen
      inertTerm inner seen (TDelayed _ _ t) = inertTerm inner seen t
      inertTerm inner seen (Bind _ _ (Pi _ _ p ty) sc)
          = checkPiTy inner seen p ty >>= \s => inertTerm (S inner) s sc
      inertTerm inner seen (Bind _ _ (Lam _ _ p ty) sc)
          = checkPiTy inner seen p ty >>= \s => inertTerm (S inner) s sc
      inertTerm inner seen tm@(App {}) = case getFnArgs tm of
        (Bind {}, _) => Nothing
        (hd, args) => inertTerm inner seen hd >>= \s => inertTerms inner s args
      inertTerm _ _ _ = Nothing

    -- Peel every leading lambda (protecting over-application too), shifting
    -- already-seen outer parameter indices to match de Bruijn numbering.
    peel : {0 ws : Scope} -> NatSet -> Term ws -> Maybe NatSet
    peel seen (Bind _ _ (Lam _ _ p ty) sc) = checkPiTy 0 seen p ty >>= \s => peel (NatSet.addNs 1 s) sc
    peel seen tm = case getFnArgs tm of
      (Meta _ _ _ margs, args) => inertTerms 0 seen margs >>= \s => inertTerms 0 s args
      _ => inertTerm 0 seen tm

-- Private single-writer solution ticket and QTT admission gate.
-- No caller outside Core.Unify may mint a SolutionTicket or bypass QTT/cycle
-- checks when establishing or revising a solved metavariable, search, guess,
-- or delayed elaboration.

data SolutionKind
  = FromHole Nat
  | FromRevision Nat
  | FromSearch
  | FromGuess
  | FromDelayed

-- The creation spine survives a revision. Explicit arguments subsequently
-- supplied to a function-valued hole are never ambient captures.
captures : Def -> Nat
captures (Hole n _) = n
captures (PMDef (MkPMDefInfo (SolvedHole n) _) _ _) = n
captures _ = 0

solutionFor : GlobalDef -> Nat -> SolutionKind
solutionFor def = case def.definition of
                       Hole {} => FromHole
                       _ => FromRevision

rejectPattern : {vars : Scope} -> FC -> Env Term vars -> GlobalDef -> Term vars -> Core ()
rejectPattern fc env def rhs = case def.fullname of
  PV {} => throw (PatternVariableUnifies fc (getLoc rhs) env def.fullname rhs)
  _ => pure ()

isGuessKind : SolutionKind -> Bool
isGuessKind FromSearch = True
isGuessKind FromGuess = True
isGuessKind _ = False

isRevisionKind : SolutionKind -> Bool
isRevisionKind (FromRevision _) = True
isRevisionKind _ = False

matchesKind : SolutionKind -> Def -> Bool
matchesKind (FromHole _) (Hole _ Inference) = True
matchesKind (FromHole _) (Hole _ ImplicitBinder) = True
matchesKind (FromRevision _) (PMDef (MkPMDefInfo (SolvedHole _) _) _ _) = True
matchesKind FromSearch (BySearch {}) = True
matchesKind FromGuess (Guess {}) = True
matchesKind FromDelayed Delayed = True
matchesKind _ _ = False

isOpenUnknownDef : Def -> Bool
isOpenUnknownDef (Hole {}) = True
isOpenUnknownDef (BySearch {}) = True
isOpenUnknownDef (Guess {}) = True
isOpenUnknownDef Delayed = True
isOpenUnknownDef _ = False

isSolvedPMDef : Def -> Bool
isSolvedPMDef (PMDef (MkPMDefInfo (SolvedHole _) _) _ _) = True
isSolvedPMDef (PMDef (MkPMDefInfo SolvedSearch _) _ _) = True
isSolvedPMDef (PMDef (MkPMDefInfo NotHole True) _ _) = True
isSolvedPMDef _ = False

-- Compact snapshot of an open unknown read during admission of a ticket that
-- carries deferred obligations: pre-discharge checks exact `slotRev` via
-- `ReadCertificate`; post-discharge permits only open-to-solved transitions
-- whose name, type, quantity, visibility, escape-hatch, and erasure are intact.
record OpenDepSnap where
  constructor MkOpenDepSnap
  openId   : Int
  openFull : Name
  openRev  : Int
  openType : ClosedTerm
  openRig  : RigCount
  openVis  : Visibility
  openEsc  : Bool
  openEr   : List Bits64

||| Sealed admission capability bound to the exact `(ContextWorld, SolverWorld)`,
||| solver epoch, target slot revision (`TargetWitness`), and authoritative
||| `ReadCertificate` recorded when the candidate passed QTT, scope, and cycle checks.
export
data SolutionTicket : Type where
  MkSolutionTicket : (solver : SolverWorld) ->
                     (admittedEpoch : Int) ->
                     (target : TargetWitness) ->
                     (kind : SolutionKind) ->
                     (pminfo : PMDefInfo) ->
                     (rhs : ClosedTerm) ->
                     (aliasOpt : Maybe Int) ->
                     (obligations : List TypeObligation) ->
                     (cert : ReadCertificate) ->
                     (staticReads : List QueryRead) ->
                     (openDeps : List OpenDepSnap) ->
                     (directDeps : List Int) ->
                     SolutionTicket

||| Outcome of attempting to admit a candidate solution into the checked store.
public export
data SolveOutcome
  = Rejected String
  | Admitted SolutionTicket

||| Extract the world- and revision-bound target witness from an admitted ticket.
export
ticketTarget : SolutionTicket -> TargetWitness
ticketTarget (MkSolutionTicket _ _ tw _ _ _ _ _ _ _ _ _) = tw

||| Extract the authoritative `ReadCertificate` recorded when admitting a ticket.
export
ticketCert : SolutionTicket -> ReadCertificate
ticketCert (MkSolutionTicket _ _ _ _ _ _ _ _ cert _ _ _) = cert

||| Extract the positive and negative reads recorded when admitting a ticket.
export
ticketReads : SolutionTicket -> List QueryRead
ticketReads = certReads . ticketCert

ticketObligations : SolutionTicket -> List TypeObligation
ticketObligations (MkSolutionTicket _ _ _ _ _ _ _ obs _ _ _ _) = obs

||| Explicitly release an admitted ticket without modifying the store.
export
discardTicket : SolutionTicket -> Core ()
discardTicket _ = pure ()

-- Compact diagnostic summary of a `Core.Core.Error` preserving the actual
-- innermost diagnostic and source location (`FC`) without `Idris.Error`.
describeError : Error -> String
describeError err =
  let locStr = maybe "" (\fc => show fc ++ ": ") (getErrorLoc err) in
  locStr ++ body (innermost err)
  where
    body : Error -> String
    body (Fatal e) = describeError e
    body (GenericMsg _ msg) = msg
    body (GenericMsgSol _ msg _ _) = msg
    body (InternalError msg) = msg
    body (UserError msg) = msg
    body (UndefinedName _ n) = "Undefined name " ++ show n
    body (InvisibleName _ n _) = "Invisible name " ++ show n
    body (CantConvert _ _ _ x y) = "Mismatch between " ++ show x ++ " and " ++ show y
    body (CantSolveEq _ _ _ x y) = "Can't solve equation " ++ show x ++ " = " ++ show y
    body (CyclicMeta _ _ n tm) = "Cyclic metavariable " ++ show n ++ " = " ++ show tm
    body (PatternVariableUnifies _ _ _ n tm) = "Pattern variable " ++ show n ++ " unifies with " ++ show tm
    body (LinearUsed _ k n) = "There are " ++ show k ++ " uses of linear name " ++ show n
    body (LinearMisuse _ n got exp) = "Trying to use " ++ show got ++ " name " ++ show n ++ " in " ++ show exp ++ " context"
    body (NotFunctionType _ _ ty) = "Not a function type: " ++ show ty
    body (CantSolveGoal _ _ _ ty _) = "Can't find an implementation for " ++ show ty
    body (AlreadyDefined _ n) = show n ++ " is already defined"
    body (NoDeclaration _ n) = "No type declaration for " ++ show n
    body (BadImplicit _ msg) = msg
    body _ = "Solver error"

-- Private atomic transaction bracket: commits staged Ctxt writes only when
-- `keepOnOk` is True and the body succeeds; always restores `startCtxt` and
-- `startUST` otherwise so rejected or read-only checks leave zero mutations.
transact : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
           (keepOnOk : Bool) -> Core a -> Core (Either Error a)
transact keepOnOk act = do
  startCtxt <- get Ctxt
  startUST <- get UST
  ignore branch
  res <- catch (Right <$> act) (pure . Left)
  case res of
       Right v =>
         if keepOnOk
            then do commit
                    pure (Right v)
            else do put Ctxt startCtxt
                    put UST startUST
                    pure (Right v)
       Left err =>
         do put Ctxt startCtxt
            put UST startUST
            pure (Left err)

-- Only ticket-local QTT reads may be repeated after obligations solve
-- a previously opaque metavariable. External observations stay exact.
forReplay : QueryRead -> QueryRead
forReplay (ReadDefExcluded ReturnsReducing nm Nothing Nothing vis rev) =
  ReadDefHit nm Nothing Nothing vis rev
forReplay r = r

-- Partition a `QueryRead` ledger against the base `Defs` (without logging):
-- deduplicate `ReadDefHit`/`ReadDefMiss` and separate local open-unknown reads
-- (which `dischargeObs` may transition from open to solved) from static reads
-- whose exact `slotRev`/origin/digest/visibility must stay unchanged.
partitionReads : Defs -> List QueryRead -> Core (List QueryRead, List OpenDepSnap)
partitionReads defs qs = go ({ gamma->readLog := Nothing } defs) NameMap.empty NameMap.empty IntMap.empty [] [] qs
  where
    go : Defs -> NameMap () -> NameMap () -> IntMap () ->
         List QueryRead -> List OpenDepSnap -> List QueryRead ->
         Core (List QueryRead, List OpenDepSnap)
    go _ _ _ _ sAcc oAcc [] = pure (reverse sAcc, reverse oAcc)
    go d seenHits seenMiss seenOpen sAcc oAcc (r :: rest) = case r of
      ReadDefMiss nm =>
        if isJust (NameMap.lookup nm seenMiss)
           then go d seenHits seenMiss seenOpen sAcc oAcc rest
           else go d seenHits (NameMap.insert nm () seenMiss) seenOpen (r :: sAcc) oAcc rest
      ReadDefHit nm Nothing Nothing _ rev =>
        case !(lookupCtxtExactI nm (gamma d)) of
             Just (idx, gd) =>
               if isOpenUnknownDef gd.definition
                  then if isJust (IntMap.lookup idx seenOpen)
                          then go d seenHits seenMiss seenOpen sAcc oAcc rest
                          else let snap = MkOpenDepSnap idx gd.fullname rev gd.type gd.multiplicity
                                            (collapseDefault gd.visibility) gd.isEscapeHatch
                                            (NatSet.toWords gd.eraseArgs)
                               in go d seenHits seenMiss (IntMap.insert idx () seenOpen) sAcc (snap :: oAcc) rest
                  else if isJust (NameMap.lookup nm seenHits)
                          then go d seenHits seenMiss seenOpen sAcc oAcc rest
                          else go d (NameMap.insert nm () seenHits) seenMiss seenOpen (r :: sAcc) oAcc rest
             Nothing =>
               if isJust (NameMap.lookup nm seenHits)
                  then go d seenHits seenMiss seenOpen sAcc oAcc rest
                  else go d (NameMap.insert nm () seenHits) seenMiss seenOpen (r :: sAcc) oAcc rest
      ReadDefHit nm _ _ _ _ =>
        if isJust (NameMap.lookup nm seenHits)
           then go d seenHits seenMiss seenOpen sAcc oAcc rest
           else go d (NameMap.insert nm () seenHits) seenMiss seenOpen (r :: sAcc) oAcc rest
      _ => go d seenHits seenMiss seenOpen (r :: sAcc) oAcc rest

checkOpenDeps : Defs -> List OpenDepSnap -> Core (Either String ())
checkOpenDeps defs = go (gamma ({ gamma->readLog := Nothing } defs))
  where
    go : Context -> List OpenDepSnap -> Core (Either String ())
    go _ [] = pure (Right ())
    go gam (snap :: rest) =
      if slotRevision snap.openId gam == snap.openRev
         then go gam rest
         else do
           Just cur <- lookupCtxtExactById snap.openId gam
             | Nothing => pure (Left ("Admitted open dependency vanished: " ++ show snap.openFull))
           let ok = isSolvedPMDef cur.definition
                 && cur.fullname == snap.openFull
                 && eqTerm cur.type snap.openType
                 && cur.multiplicity == snap.openRig
                 && collapseDefault cur.visibility == snap.openVis
                 && cur.isEscapeHatch == snap.openEsc
                 && NatSet.toWords cur.eraseArgs == snap.openEr
           if ok
              then go gam rest
              else pure (Left ("Admitted open dependency mutated incompatibly during obligation discharge: " ++ show snap.openFull))

-- Shared 3-color DFS over `base_edges ∪ overrides`: `visiting` catches union
-- cycles; `done` avoids revisiting shared acyclic subgraphs.
checkUnionAcyclic : Defs -> IntMap (List Int) -> List Int -> Core (Either String ())
checkUnionAcyclic defs ov targets =
  map (const ()) <$> dfsList ({ gamma->readLog := Nothing } defs) IntMap.empty IntMap.empty targets
  where
    edgesOf : Defs -> Int -> Core (List Int)
    edgesOf d i =
      case IntMap.lookup i ov of
           Just ds => pure ds
           Nothing => case !(lookupDefExact (Resolved i) (gamma d)) of
                           Just (PMDef _ _ body) =>
                             walkTree body $ \leaf, tree => case tree of
                               STerm _ x => IntMap.keys . termMetas IntMap.empty <$> leafTerm leaf x
                               _ => pure []
                           Just (Guess tm _ _) =>
                             pure (IntMap.keys (termMetas IntMap.empty tm))
                           _ => pure []

    mutual
      dfsList : Defs -> IntMap () -> IntMap () -> List Int -> Core (Either String (IntMap ()))
      dfsList _ _ done [] = pure (Right done)
      dfsList d visiting done (x :: xs) = do
        Right done' <- dfsNode d visiting done x
          | Left err => pure (Left err)
        dfsList d visiting done' xs

      dfsNode : Defs -> IntMap () -> IntMap () -> Int -> Core (Either String (IntMap ()))
      dfsNode d visiting done i =
        if isJust (IntMap.lookup i visiting)
           then pure (Left ("Mutual cycle detected in group delta at meta " ++ show i))
           else if isJust (IntMap.lookup i done)
                   then pure (Right done)
                   else do
                     nexts <- edgesOf d i
                     Right done' <- dfsList d (IntMap.insert i () visiting) done nexts
                       | Left err => pure (Left err)
                     pure (Right (IntMap.insert i () done'))

-- Single-pass ticket verification and override construction: validates
-- `(SolverWorld, ContextWorld)`, optional base epoch, unique target IDs,
-- `noSolve`, live `TargetWitness` revision, kind match, and read assumptions.
prepareTickets : Defs -> UState -> Maybe Int -> (postDischarge : Bool) ->
                 IntMap (List Int) -> List SolutionTicket ->
                 Core (Either String (List (SolutionTicket, GlobalDef), IntMap (List Int)))
prepareTickets _ _ _ _ ov [] = pure (Right ([], ov))
prepareTickets defs ust mEpoch postDischarge ov
               (t@(MkSolutionTicket sw ep tw kind _ _ _ _ cert sReads oDeps depsΔ) :: ts) = do
  let tid = witnessTargetId tw
      defsNoLog = { gamma->readLog := Nothing } defs
  True <- matchesSolverWorld ust sw
    | False => pure (Left ("Cross-solver solution ticket rejected at meta " ++ show tid))
  if maybe False (ep /=) mEpoch
     then pure (Left ("Stale solution ticket epoch at meta " ++ show tid))
     else if isJust (IntMap.lookup tid ov)
             then pure (Left ("Duplicate solution ticket targetId: " ++ show tid))
             else if tid < defs.gamma.firstEntry || isNoSolve tid ust
                     then pure (Left ("Target metavariable is not assignable: " ++ show tid))
                     else do
                       Right cur <- verifyTarget tw (gamma defsNoLog)
                         | Left err => pure (Left err)
                       if not (matchesKind kind cur.definition)
                          then pure (Left ("Target metavariable state does not match ticket kind: " ++ show tid))
                          else do
                            readsOk <- if not postDischarge
                                          then validateReadCert defs cert
                                          else do
                                            True <- sameContextWorld (certWorld cert) defs.gamma.world
                                              | False => pure (Left "Cross-world read certificate rejected")
                                            Right () <- validateGroupReads defs sReads
                                              | Left err => pure (Left err)
                                            checkOpenDeps defsNoLog oDeps
                            case readsOk of
                                 Left err => pure (Left err)
                                 Right () => do
                                   Right (rest, ov') <- prepareTickets defs ust mEpoch postDischarge
                                                          (IntMap.insert tid depsΔ ov) ts
                                     | Left err => pure (Left err)
                                   pure (Right ((t, cur) :: rest, ov'))

validatePrepared : Defs -> UState -> Maybe Int -> (postDischarge : Bool) ->
                   Maybe ReadCertificate ->
                   Maybe (ContextWorld, List QueryRead, List OpenDepSnap) ->
                   List SolutionTicket ->
                   Core (Either String (List (SolutionTicket, GlobalDef)))
validatePrepared defs ust mEpoch postDischarge extraCert extraPost tickets = do
  Right () <- checkExtra
    | Left err => pure (Left err)
  Right (pairs, ov) <- prepareTickets defs ust mEpoch postDischarge IntMap.empty tickets
    | Left err => pure (Left err)
  Right () <- checkUnionAcyclic defs ov (map (witnessTargetId . ticketTarget) tickets)
    | Left err => pure (Left err)
  pure (Right pairs)
  where
    checkExtra : Core (Either String ())
    checkExtra = case (postDischarge, extraCert, extraPost) of
      (False, Just ec, _) => validateReadCert defs ec
      (True, _, Just (w, sReads, oDeps)) => do
        True <- sameContextWorld w defs.gamma.world
          | False => pure (Left "Cross-world read certificate rejected")
        Right () <- validateGroupReads defs sReads
          | Left err => pure (Left err)
        checkOpenDeps defs oDeps
      _ => pure (Right ())

applyPairs : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
             Defs -> List (SolutionTicket, GlobalDef) -> Core ()
applyPairs defs pairs = do
  let targetSet = foldl (\m, (t, _) => IntMap.insert (witnessTargetId (ticketTarget t)) () m)
                        IntMap.empty pairs
  let clearFrontiers = any (\(MkSolutionTicket _ _ tw kind _ _ _ _ _ _ _ _, _) =>
                              isJust (IntMap.lookup (witnessTargetId tw) defs.frontiers) || isRevisionKind kind) pairs
  traverse_ writeOne pairs
  when clearFrontiers $ update Ctxt { frontiers := IntMap.empty }
  traverse_ (settleOne targetSet) pairs
  where
    writeOne : (SolutionTicket, GlobalDef) -> Core ()
    writeOne (MkSolutionTicket _ _ tw _ pminfo rhs _ _ _ _ _ _, cur) =
      ignore $ addDef (Resolved (witnessTargetId tw))
        ({ definition := PMDef pminfo Scope.empty (LiveBody (STerm 0 rhs) []) } cur)

    settleOne : IntMap () -> (SolutionTicket, GlobalDef) -> Core ()
    settleOne targetSet (MkSolutionTicket _ _ tw kind _ _ aliasOpt _ _ _ _ _, _) =
      let tid = witnessTargetId tw in
      if isGuessKind kind
         then removeGuess tid
         else case aliasOpt of
                   Just v => if isJust (IntMap.lookup v targetSet)
                                then removeHole tid
                                else aliasHole tid v
                   Nothing => removeHole tid

aliasableDef : GlobalDef -> Bool
aliasableDef def
    = invertible def && case definition def of
                             Hole _ Inference => True
                             BySearch {} => True
                             _ => False

abstractSolution : {vars : Scope} -> FC -> Name -> (dots : Bool) ->
                   SpineProj vars -> Abstracted Scope.empty -> Term vars ->
                   Core (Maybe ClosedTerm)
abstractSolution loc mname dots proj abstracted tm = case proj of
  IdSpine k sameLen => mkId k (sym sameLen) abstracted
  SubSpine _ _ sargs => mkSub sargs NoVars abstracted
  where
    mkId : {0 vs : Scope} -> (rem : Nat) ->
           (0 eq : length vs + rem = length vars) ->
           Abstracted vs -> Core (Maybe (Term vs))
    mkId (S rem) eq (AbstractsPi bfc x fc c info sc)
        = do sc' <- mkId rem (trans (sym (addS (length vs) rem)) eq) sc
             pure (Bind bfc x (Lam fc c info (Erased bfc Placeholder)) <$> sc')
    mkId Z eq _
        = do let 0 cv : CompatibleVars vars vs
                 cv = compatOfLen (sym (trans (sym (addZ (length vs))) eq))
             body <- if dots then pure tm else undotted tm
             pure (Just (compatTerm cv body))
    mkId _ _ _ = pure Nothing

    mkSub : {0 vs : Scope} -> {0 k : Nat} -> SpineArgs k vars ->
            PatternVars vs vars -> Abstracted vs -> Core (Maybe (Term vs))
    mkSub (ConsArg v vs) pvars (AbstractsPi bfc x fc c info sc)
        = do sc' <- mkSub vs (BindArgument v pvars) sc
             pure (Bind bfc x (Lam fc c info (Erased bfc Placeholder)) <$> sc')
    mkSub NoArgs pvars _
        = case abstractLocals pvars dots tm of
               Just soln' => pure (Just soln')
               Nothing => ufail loc ("Can't make solution for " ++ show mname ++ " " ++ show tm)
    mkSub _ _ _ = pure Nothing

-- What a pair of terms that does not convert becomes: a constraint
-- postponed until more is known, or an error.
data Unconverted = Postponed | Refused

-- Top-level unification demand: strict delay structure, or implicit
-- Force/Delay/Redelay coercions at the NF boundary.
data DemandMode = Ordinary | LazyAware

isPatName : Name -> Bool
isPatName (PV {}) = True
isPatName _ = False

oriented : Sides -> a -> a -> (a, a)
oriented InOrder x y = (x, y)
oriented Swapped x y = (y, x)

mutual
  postponeB : {auto c : Ref Ctxt Defs} ->
              {auto u : Ref UST UState} ->
              {vars : Scope} ->
              ScopeBounds vars -> Sides -> FC -> UnifyInfo -> String ->
              Env Term vars -> NF vars -> NF vars -> Core UnifyResult
  postponeB [] sides loc mode logstr env x y = postponeS sides loc mode logstr env x y
  postponeB bounds sides loc mode logstr env x y
      = do defs <- get Ctxt
           (_ ** (env', tmx, tmy)) <- materializeBounds defs env bounds x y
           xnf <- nf defs env' tmx
           ynf <- nf defs env' tmy
           postponeS sides loc mode logstr env' xnf ynf

  convertErrorB : {auto c : Ref Ctxt Defs} ->
                  {vars : Scope} ->
                  ScopeBounds vars -> Sides -> FC -> Env Term vars ->
                  NF vars -> NF vars -> Core a
  convertErrorB [] sides loc env x y = convertErrorS sides loc env x y
  convertErrorB bounds sides loc env x y
      = do defs <- get Ctxt
           (_ ** (env', tmx, tmy)) <- materializeBounds defs env bounds x y
           let (l, r) = oriented sides tmx tmy
           throw (CantConvert loc (gamma defs) env' l r)

  materializeAndUnify : {auto c : Ref Ctxt Defs} ->
                        {auto u : Ref UST UState} ->
                        {vars : Scope} ->
                        ScopeBounds vars -> Sides -> UnifyInfo -> FC ->
                        Env Term vars -> NF vars -> NF vars -> Core UnifyResult
  materializeAndUnify bounds sides mode loc env x y
      = do defs <- get Ctxt
           (_ ** (env', tmx, tmy)) <- materializeBounds defs env bounds x y
           let (l, r) = oriented sides tmx tmy
           unifyTerm Ordinary mode loc env' l r

  unifyArgsB : {auto c : Ref Ctxt Defs} ->
               {auto u : Ref UST UState} ->
               {vars : Scope} ->
               ScopeBounds vars -> UnifyInfo -> FC -> Env Term vars ->
               List (Closure vars) -> List (Closure vars) -> Core UnifyResult
  unifyArgsB _ _ _ _ [] [] = pure success
  unifyArgsB bounds mode loc env (cx :: cxs) (cy :: cys)
      = do cs <- unifyArgsB bounds mode loc env cxs cys
           res <- unifyClosureB bounds (lower mode) loc env cx cy
           union res cs
  unifyArgsB _ _ loc _ _ _ = ufail loc ""

  unifyIfEqB : {auto c : Ref Ctxt Defs} ->
               {auto u : Ref UST UState} ->
               {vars : _} ->
               ScopeBounds vars -> Unconverted -> FC -> UnifyInfo ->
               Env Term vars -> NF vars -> NF vars -> Core UnifyResult
  unifyIfEqB bounds otherwise loc mode env x y
        = do False <- convert !(get Ctxt) env x y
               | True => pure success
             case otherwise of
                  Postponed => postponeB bounds InOrder loc mode ("Postponing unifyIfEq " ++
                                                   show (atTop mode)) env x y
                  Refused => convertErrorB bounds InOrder loc env x y

  unifyInvertible : {auto c : Ref Ctxt Defs} ->
                    {auto u : Ref UST UState} ->
                    {vars : Scope} ->
                    (sides : Sides) ->
                    UnifyInfo -> FC -> Env Term vars ->
                    (metaname : Name) -> (metaref : Int) ->
                    (margs : List (Closure vars)) ->
                    (margs' : List (Closure vars)) ->
                    (headTy : NF vars) -> (held : List (Closure vars)) ->
                    (List (FC, Closure vars) -> NF vars) ->
                    List (FC, Closure vars) ->
                    Core UnifyResult
  unifyInvertible sides mode fc env mname mref margs margs' headTy held con args'
      = do defs <- get Ctxt
           Just vty <- lookupTyExact (Resolved mref) (gamma defs)
                | Nothing => ufail fc ("No such metavariable " ++ show mname)
           h :: hs <- pure (reverse margs') | [] => later
           (_, f) :: fs <- pure (reverse args') | [] => later
           Just v <- lastDomain defs !(nfClosed defs env vty) (margs ++ margs') | Nothing => later
           Just n <- lastDomain defs headTy (held ++ map snd args') | Nothing => later
           logNF "unify.head" 10 "Unifying head" env v
           logNF "unify.head" 10 ".........with" env n
           recover []
             (do tys <- unifyNF mode fc env v n
                 case (constraints tys, con []) of
                   (Just _, NTCon {}) => later
                   (Just _, NDCon {}) => later
                   _ => do
                     let (ah, af) = oriented sides h f
                     let (hx, hy) = oriented sides (NApp fc (NMeta mname mref margs) (reverse $ map (EmptyFC,) hs))
                                                   (con (reverse fs))
                     args <- unify mode fc env ah af
                     heads <- unifyNF mode fc env hx hy
                     -- The caller may retry with the solved heads. Keep the
                     -- domain obligation alive independently of that equation.
                     whenJust (constraints tys) $ \cs =>
                       ignore $ newConstant fc erased env !(quoteCleared defs env !(evalClosure defs h))
                                            !(quoteCleared defs env n) cs
                     union args heads)
             (\_ => later)
    where
      -- Inversion peels one argument. Instantiate only the prefix on the way to its domain.
      lastDomain : Defs -> NF vars -> List (Closure vars) -> Core (Maybe (NF vars))
      lastDomain defs (NBind _ _ (Pi _ _ _ ty) _) [_] = Just <$> evalClosure defs ty
      lastDomain defs (NBind _ _ (Pi {}) sc) (a :: as) = lastDomain defs !(applyScope defs sc a) as
      lastDomain _ _ _ = pure Nothing

      later : Core UnifyResult
      later = postponeS sides fc mode "Postponing hole application" env
                (NApp fc (NMeta mname mref margs) (map (EmptyFC,) margs')) (con args')

  -- Unify a hole application - we have already checked that the hole is
  -- invertible (i.e. it's a determining argument to a proof search where
  -- it is a constructor or something else invertible in each case)
  unifyHoleApp : {auto c : Ref Ctxt Defs} ->
                 {auto u : Ref UST UState} ->
                 {vars : Scope} ->
                 (sides : Sides) ->
                 UnifyInfo -> FC -> Env Term vars ->
                 (metaname : Name) -> (metaref : Int) ->
                 (margs : List (Closure vars)) ->
                 (margs' : List (Closure vars)) ->
                 NF vars ->
                 Core UnifyResult
  unifyHoleApp sides mode loc env mname mref margs margs' tm = case tm of
    NTCon nfc n a args' => invertCon nfc n (NTCon nfc n a) args'
    NDCon nfc n t a args' => invertCon nfc n (NDCon nfc n t a) args'
    -- A constant solution may still exist when the local head cannot be inverted.
    NApp nfc hd@(NLocal _ _ p) args' =>
      do ty <- getNF (gnfLocal p env)
         tryInvert ty [] (NApp nfc hd) args'
    NApp nfc hd@(NMeta n i margs2) args2' =>
      do defs <- get Ctxt
         Just mdef <- lookupCtxtExact (Resolved i) (gamma defs)
              | Nothing => throw (UndefinedName nfc n)
         if isPatName n || (assignable defs.gamma i mdef && invertible mdef)
            then do ty <- nfClosed defs env mdef.type
                    tryInvert ty margs2 (NApp nfc hd) args2'
            else postponeApp
    _ => postponeApp
    where
      postponeApp : Core UnifyResult
      postponeApp = postponeS sides loc mode "Postponing hole application" env
                      (NApp loc (NMeta mname mref margs) (map (EmptyFC,) margs')) tm

      tryInvert : NF vars -> List (Closure vars) ->
                  (List (FC, Closure vars) -> NF vars) -> List (FC, Closure vars) ->
                  Core UnifyResult
      tryInvert ty held con args'
          = recover [] (unifyInvertible sides (lower mode) loc env mname mref margs margs' ty held con args')
                       (\_ => postponeApp)

      invertCon : FC -> Name -> (List (FC, Closure vars) -> NF vars) ->
                  List (FC, Closure vars) -> Core UnifyResult
      invertCon nfc n con args'
          = do defs <- get Ctxt
               Just ty <- lookupTyExact n (gamma defs) | Nothing => throw (UndefinedName nfc n)
               unifyInvertible sides (lower mode) loc env mname mref margs margs'
                               !(nfClosed defs env ty) [] con args'

  unifyHole : {auto c : Ref Ctxt Defs} ->
              {auto u : Ref UST UState} ->
              {vars : Scope} ->
              (sides : Sides) ->
              UnifyInfo -> FC -> Env Term vars ->
              FC -> (metaname : Name) -> (metaref : Int) ->
              (args : List (Closure vars)) ->
              (args' : List (Closure vars)) ->
              (soln : NF vars) ->
              Core UnifyResult
  -- A delay of unknown reason matches Lazy and Inf, so an unknown solved to
  -- it would equal both: the unknown waits for the reason.
  unifyHole sides mode loc env fc mname mref margs margs' tmnf@(NDelayed _ LUnknown _)
      = postponeS sides loc mode "Unknown delay" env
                  (NApp loc (NMeta mname mref margs) $ map (EmptyFC,) margs') tmnf
  unifyHole sides mode loc env fc mname mref margs margs' tmnf
      = do defs <- get Ctxt
           Just site@(LocalMeta hdef _) <- assignment defs.gamma mref
             | Nothing => postponePatVar
           let Hole _ _ = definition hdef
             | _ => postponePatVar
           let args = if isNil margs' then margs else margs ++ margs'
           logC "unify.hole" 10
                   (do args' <- traverse (evalClosureCleared defs) args
                       qargs <- traverse (quoteCleared defs env) args'
                       qtm <- quoteCleared defs env tmnf
                       pure $ "Unifying: " ++ show mname ++ " " ++ show qargs ++
                              " with " ++ show qtm)
           case !(patternEnv defs env args) of
                Nothing =>
                     if invertible hdef
                        then unifyHoleApp sides mode loc env mname mref margs margs' tmnf
                        else postponePatVar
                Just proj =>
                  do tm <- quoteType defs env tmnf
                     Just tm <- occursCheck loc env mname mref tm
                         | _ => postponeHole "Occurs check failed"

                     let noSolveRes : Core UnifyResult
                         noSolveRes = if umode mode == InLHS
                                         then pure success
                                         else postponeHole "Metavariable is in noSolve"

                     let solveOrElse : Term vars -> Core UnifyResult
                         solveOrElse sol = do
                           ust <- get UST
                           if isNoSolve mref ust
                              then noSolveRes
                              else do ok <- tryInstantiate fc env mref (length margs) site proj sol
                                      if ok then pure solvedHole else postponeHole "Can't instantiate"

                     ust0 <- get UST
                     if isNoSolve mref ust0
                        then noSolveRes
                        else case proj of
                          IdSpine _ _ => solveOrElse tm
                          SubSpine _ dom _ =>
                            if termInSet 0 dom tm
                               then solveOrElse tm
                               else do tm' <- quote defs env tmnf
                                       if termInSet 0 dom tm'
                                          then solveOrElse tm'
                                          else do True <- pruneOutside mode env dom tm'
                                                      | False => postponeHole "Can't shrink"
                                                  defs <- get Ctxt
                                                  tm'' <- normalise defs env tm'
                                                  if termInSet 0 dom tm''
                                                     then solveOrElse tm''
                                                     else postponeHole "Can't shrink"
    where
      postponeHole : String -> Core UnifyResult
      postponeHole msg = postponeS sides loc mode msg env
                           (NApp loc (NMeta mname mref margs) (map (EmptyFC,) margs')) tmnf

      postponePatVar : Core UnifyResult
      postponePatVar
          = do let x = NApp loc (NMeta mname mref margs) (map (EmptyFC,) margs')
               defs <- get Ctxt
               if !(convert defs env x tmnf)
                  then pure success
                  else postponeS sides loc mode "Not in pattern fragment" env x tmnf

  -- Pruning. A solution of a metavariable applied to the variables `dom`
  -- keeps can mention no other variable, so an unsolved metavariable that
  -- stands in it applied to another (its arguments distinct variables, and
  -- not itself in the arguments of another metavariable or of a function,
  -- which might discard it) has no solution that depends on that one. Each
  -- such metavariable whose type does not need the variables it drops is
  -- solved as a fresh one over the variables it keeps, after which the
  -- solution may shrink. Returns whether any was. Only in a term, and only
  -- of a clause's pattern variables, which no metavariable made outside the
  -- clause can depend on.
  pruneOutside : {vars : Scope} ->
                 {auto c : Ref Ctxt Defs} ->
                 {auto u : Ref UST UState} ->
                 UnifyInfo -> Env Term vars -> NatSet ->
                 Term vars -> Core Bool
  pruneOutside mode env dom tm
      = case umode mode of
             InTerm => prune env 0 tm
             _ => pure False
    where
      isPatternVar : {idx : Nat} -> (0 _ : IsVar nm idx vs) -> Env Term vs -> Bool
      isPatternVar p env
          = case getBinderTail p env of
                 MkBinderTail _ _ (PVar {}) _ => True
                 _ => False

      splitPruneArgs : {0 vs : Scope} -> Env Term vs -> Nat ->
                       VarSet vs -> VarSet vs -> List (Var vs) -> List (Term vs) ->
                       Maybe (VarSet vs, List (Var vs))
      splitPruneArgs _ _ _ _ [] [] = Nothing
      splitPruneArgs _ _ _ kept dropped [] = Just (kept, dropped)
      splitPruneArgs env depth seen kept dropped (Local _ _ idx p :: as)
          = let v = MkVar p in
            if VarSet.elem v seen then Nothing
            else let seen' = VarSet.insert v seen in
                 if idx < depth || NatSet.elem (minus idx depth) dom
                    then splitPruneArgs env depth seen' (VarSet.insert v kept) dropped as
                    else if isPatternVar p env
                            then splitPruneArgs env depth seen' kept (v :: dropped) as
                            else Nothing
      splitPruneArgs _ _ _ _ _ _ = Nothing

      -- The fresh metavariable is over the variables kept and those their
      -- binders mention (`closed`), so it is pruned only where that leaves
      -- out every variable dropped.
      pruneMeta : {vs : Scope} -> Env Term vs -> Nat ->
                  FC -> Name -> Int -> List (Term vs) -> Core Bool
      pruneMeta {vs} env depth fc n i args
          = do defs <- get Ctxt
               Just (LocalMeta gdef _) <- assignment defs.gamma i
                    | Nothing => pure False
               let Hole _ Inference = definition gdef | _ => pure False
               let Just (keptSet, dropped) = splitPruneArgs env depth VarSet.empty VarSet.empty [] args
                    | Nothing => pure False
               let (kvs ** kth) = fromVarSet vs keptSet
               let (us ** (uth, _, kenv)) = closed env kth
               let True = all (\v => isNothing (shrink v uth)) dropped
                    | False => pure False
               ty <- quote defs env !(applyPiArgs fc defs env !(nfClosed defs env gdef.type) args)
               let Just kty = shrink ty uth
                    | Nothing => pure False
               n' <- genMVName (dropNS n)
               (_, ptm) <- newMeta fc (multiplicity gdef) kenv n' kty
                                   (Hole (length kenv) Inference) True
               logTerm "unify.hole" 10 ("Pruning " ++ show n ++ " to") (thin ptm uth)
               res <- unifyTerm Ordinary (lower mode) fc env (Meta fc n i args) (thin ptm uth)
               pure (isNothing (constraints res))

      prune : {vs : Scope} -> Env Term vs -> Nat -> Term vs -> Core Bool

      pruneAll : {vs : Scope} -> Env Term vs -> Nat -> List (Term vs) -> Core Bool
      pruneAll env depth ts = any id <$> traverse (prune env depth) ts

      prune env depth (Meta fc n i args) = pruneMeta env depth fc n i args
      prune env depth (Bind _ _ b sc)
          = do pb <- pruneAll env depth (case b of
                                              Let _ _ val ty => [val, ty]
                                              PLet _ _ val ty => [val, ty]
                                              _ => [binderType b])
               psc <- prune (b :: env) (S depth) sc
               pure (pb || psc)
      prune env depth tm@(App {})
          = case getFnArgs tm of
                 (Meta {}, _) => pure False
                 (Ref _ Func _, _) => pure False
                 (f, args) => pruneAll env depth (f :: args)
      prune env depth (TDelayed _ _ t) = prune env depth t
      prune env depth (TDelay _ _ ty t) = pruneAll env depth [ty, t]
      prune env depth (TForce _ _ t) = prune env depth t
      prune _ _ _ = pure False

  isCanonical : NF vs -> Bool
  isCanonical (NBind {}) = True
  isCanonical (NDCon {}) = True
  isCanonical (NTCon {}) = True
  isCanonical (NPrimVal {}) = True
  isCanonical (NType {}) = True
  isCanonical _ = False

  -- Unify an application with something else
  unifyAppB : {auto c : Ref Ctxt Defs} ->
              {auto u : Ref UST UState} ->
              {vars : Scope} ->
              ScopeBounds vars -> (sides : Sides) ->
              UnifyInfo -> FC -> Env Term vars -> FC ->
              NHead vars -> List (FC, Closure vars) -> NF vars ->
              Core UnifyResult
  unifyAppB bounds sides mode loc env fc (NMeta n i margs) args tm
      = case bounds of
             [] => unifyHole sides mode loc env fc n i margs (map snd args) tm
             _ :: _ => materializeAndUnify bounds sides mode loc env (NApp fc (NMeta n i margs) args) tm
  unifyAppB bounds sides mode loc env fc hd args (NApp mfc (NMeta n i margs) margs')
      = case bounds of
             [] => unifyHole sides mode loc env mfc n i margs (map snd margs') (NApp fc hd args)
             _ :: _ => materializeAndUnify bounds sides mode loc env (NApp fc hd args) (NApp mfc (NMeta n i margs) margs')
  unifyAppB bounds sides mode loc env fc hd args (NErased _ (Dotted t))
      = unifyAppB bounds sides mode loc env fc hd args t
  -- A fresh bound variable introduced in NF space behaves as a rigid local.
  unifyAppB bounds sides mode loc env fc hd@(NRef BoundName xn) args tm
      = if isBoundVar bounds xn
           then let app = NApp fc hd args in
                if isCanonical tm
                   then convertErrorB bounds sides loc env app tm
                   else convertOrPostpone bounds sides mode loc env app tm
           else do log "unify.application" 10 $ "Name against app, unifyIfEq"
                   let (l, r) = oriented sides (NApp fc hd args) tm
                   unifyIfEqB bounds Postponed loc mode env l r
  -- Postpone if a name application against an application, unless they are
  -- convertible
  unifyAppB bounds sides mode loc env fc (NRef nt n) args tm
      = do log "unify.application" 10 $ "Name against app, unifyIfEq"
           let (l, r) = oriented sides (NApp fc (NRef nt n) args) tm
           unifyIfEqB bounds Postponed loc mode env l r
  unifyAppB bounds sides mode loc env fc hd args tm
      = let app = NApp fc hd args in
        case hd of
             NLocal {} => if isCanonical tm
                             then convertErrorB bounds sides loc env app tm
                             else convertOrPostpone bounds sides mode loc env app tm
             _ => convertOrPostpone bounds sides mode loc env app tm

  convertOrPostpone : {auto c : Ref Ctxt Defs} ->
                      {auto u : Ref UST UState} ->
                      {vars : Scope} ->
                      ScopeBounds vars -> Sides -> UnifyInfo -> FC ->
                      (envΓ : Env Term vars) -> (x₁, x₂ : NF vars) -> Core UnifyResult
  convertOrPostpone bounds sides mode loc envΓ x₁ x₂
      = do gam <- get Ctxt
           let (l, r) = oriented sides x₁ x₂
           if !(convert gam envΓ l r) then pure success
              else postponeB bounds sides loc mode "Postponing constraint" envΓ x₁ x₂

  unifyBothAppsB : {auto c : Ref Ctxt Defs} ->
                   {auto u : Ref UST UState} ->
                   {vars : Scope} ->
                   ScopeBounds vars -> UnifyInfo -> FC -> Env Term vars ->
                   FC -> NHead vars -> List (FC, Closure vars) ->
                   FC -> NHead vars -> List (FC, Closure vars) ->
                   Core UnifyResult
  unifyBothAppsB bounds mode loc env xfc (NLocal xr x xp) [] yfc (NLocal yr y yp) []
      = if x == y
           then pure success
           else convertErrorB bounds InOrder loc env (NApp xfc (NLocal xr x xp) [])
                                                     (NApp yfc (NLocal yr y yp) [])
  unifyBothAppsB bounds mode@(MkUnifyInfo p InTerm) loc env xfc (NLocal xr x xp) xargs yfc (NLocal yr y yp) yargs
      = if x == y
           then unifyArgsB bounds mode loc env (map snd xargs) (map snd yargs)
           else case (rigidityAt xp env, rigidityAt yp env) of
                     (Rigid, Rigid) =>
                       convertErrorB bounds InOrder loc env (NApp xfc (NLocal xr x xp) xargs)
                                                            (NApp yfc (NLocal yr y yp) yargs)
                     _ => postponeB bounds InOrder loc mode "Postponing local app"
                                    env (NApp xfc (NLocal xr x xp) xargs)
                                        (NApp yfc (NLocal yr y yp) yargs)
  unifyBothAppsB bounds mode loc env xfc (NLocal xr x xp) xargs yfc (NLocal yr y yp) yargs
      = do log "unify.application" 10 $ "Both local apps, unifyIfEq"
           unifyIfEqB bounds Postponed loc mode env (NApp xfc (NLocal xr x xp) xargs)
                                                    (NApp yfc (NLocal yr y yp) yargs)
  unifyBothAppsB bounds mode@(MkUnifyInfo _ InTerm) loc env xfc hx@(NRef BoundName xn) xargs yfc hy@(NRef BoundName yn) yargs
      = if isBoundVar bounds xn || isBoundVar bounds yn
           then if xn == yn
                   then unifyArgsB bounds mode loc env (map snd xargs) (map snd yargs)
                   else if isBoundVar bounds xn && isBoundVar bounds yn
                           then convertErrorB bounds InOrder loc env (NApp xfc hx xargs) (NApp yfc hy yargs)
                           else postponeB bounds InOrder loc mode "Postponing bound app" env (NApp xfc hx xargs) (NApp yfc hy yargs)
           else unifyAppB bounds InOrder mode loc env xfc hx xargs (NApp yfc hy yargs)
  unifyBothAppsB bounds mode@(MkUnifyInfo _ InTerm) loc env xfc hx@(NRef BoundName xn) xargs yfc hy@(NLocal _ _ yp) yargs
      = if isBoundVar bounds xn
           then case rigidityAt yp env of
                     Rigid => convertErrorB bounds InOrder loc env (NApp xfc hx xargs) (NApp yfc hy yargs)
                     _ => postponeB bounds InOrder loc mode "Postponing bound/local app" env (NApp xfc hx xargs) (NApp yfc hy yargs)
           else unifyAppB bounds InOrder mode loc env xfc hx xargs (NApp yfc hy yargs)
  unifyBothAppsB bounds mode@(MkUnifyInfo _ InTerm) loc env xfc hx@(NLocal _ _ xp) xargs yfc hy@(NRef BoundName yn) yargs
      = if isBoundVar bounds yn
           then case rigidityAt xp env of
                     Rigid => convertErrorB bounds InOrder loc env (NApp xfc hx xargs) (NApp yfc hy yargs)
                     _ => postponeB bounds InOrder loc mode "Postponing local/bound app" env (NApp xfc hx xargs) (NApp yfc hy yargs)
           else unifyAppB bounds InOrder mode loc env xfc hx xargs (NApp yfc hy yargs)
  -- If they're both holes, solve the one with the bigger context
  unifyBothAppsB bounds mode loc env xfc (NMeta xn xi xargs) xargs' yfc (NMeta yn yi yargs) yargs'
      = case bounds of
             _ :: _ => materializeAndUnify bounds InOrder mode loc env
                         (NApp xfc (NMeta xn xi xargs) xargs')
                         (NApp yfc (NMeta yn yi yargs) yargs')
             [] => do defs <- get Ctxt
                      Just xd <- lookupCtxtExactById xi defs.gamma | Nothing => throw (UndefinedName loc (Resolved xi))
                      let flex = assignable defs.gamma xi xd
                      if xi == yi && flex && (xd.invertible || umode mode == InSearch)
                         then unifyArgsB [] mode loc env (xargs ++ map snd xargs')
                                                         (yargs ++ map snd yargs')
                         else do xlocs <- localsIn defs xargs
                                 ylocs <- localsIn defs yargs
                                 let xbigger = xlocs > ylocs
                                                 || (xlocs == ylocs &&
                                                      length xargs' <= length yargs')
                                 ust <- get UST
                                 let xFree = flex && not (isNoSolve xi ust)
                                 preferX <- if umode mode == InMatch then pure True
                                              else if not xFree || xbigger then pure xFree
                                              else do yAssigned <- assignment defs.gamma yi
                                                      pure (isNothing yAssigned || isNoSolve yi ust)
                                 if preferX && not (isPatName xn)
                                   then unifyAppB [] InOrder mode loc env xfc (NMeta xn xi xargs) xargs'
                                                  (NApp yfc (NMeta yn yi yargs) yargs')
                                   else unifyAppB [] Swapped mode loc env yfc (NMeta yn yi yargs) yargs'
                                                  (NApp xfc (NMeta xn xi xargs) xargs')
    where
      localsIn : Defs -> List (Closure vars) -> Core Nat
      localsIn _ [] = pure 0
      localsIn defs (c :: cs)
          = case !(evalClosure defs c) of
                 NApp _ (NLocal {}) _ => S <$> localsIn defs cs
                 _ => localsIn defs cs

  unifyBothAppsB bounds mode loc env xfc (NMeta xn xi xargs) xargs' yfc fy yargs'
      = unifyAppB bounds InOrder mode loc env xfc (NMeta xn xi xargs) xargs'
                                                  (NApp yfc fy yargs')
  unifyBothAppsB bounds mode loc env xfc fx xargs' yfc (NMeta yn yi yargs) yargs'
      = if umode mode /= InMatch
           then unifyAppB bounds Swapped mode loc env xfc (NMeta yn yi yargs) yargs'
                                                          (NApp xfc fx xargs')
           else unifyAppB bounds InOrder mode loc env xfc fx xargs'
                                                          (NApp yfc (NMeta yn yi yargs) yargs')
  unifyBothAppsB bounds mode loc env xfc fx@(NRef xt hdx) xargs yfc fy@(NRef yt hdy) yargs
      = if (umode mode == InSearch || umode mode == InMatch) && hdx == hdy
           then do when (umode mode == InMatch) $
                     logC "unify.application" 5
                       (do defs <- get Ctxt
                           xs <- traverse (quote defs env) (map snd xargs)
                           ys <- traverse (quote defs env) (map snd yargs)
                           pure ("Matching args " ++ show xs ++ " " ++ show ys))
                   let byArgs = unifyArgsB bounds mode loc env (map snd xargs) (map snd yargs)
                   Just _ <- bothLocal !(get Ctxt) hdx hdx | Nothing => byArgs
                   recover [] byArgs $ \err =>
                     if !(convert !(get Ctxt) env (NApp xfc fx xargs) (NApp yfc (NRef xt hdx) yargs))
                        then pure success
                        else throw err
           else unifyAppB bounds InOrder mode loc env xfc fx xargs (NApp yfc fy yargs)
  unifyBothAppsB bounds mode loc env xfc fx ax yfc fy ay
      = unifyAppB bounds InOrder mode loc env xfc fx ax (NApp yfc fy ay)

  unifyBothBindersB : {auto c : Ref Ctxt Defs} ->
                      {auto u : Ref UST UState} ->
                      {vars : Scope} ->
                      ScopeBounds vars -> UnifyInfo -> FC -> Env Term vars ->
                      FC -> Name -> Binder (Closure vars) -> ScopeClosure vars ->
                      FC -> Name -> Binder (Closure vars) -> ScopeClosure vars ->
                      Core UnifyResult
  unifyBothBindersB bounds mode loc env xfc x bx scx yfc y by scy = case (bx, by) of
    (Pi fcx cx ix tx, Pi fcy cy iy ty) => do
      Just ci <- checkHeader cx ix cy iy | Nothing => err
      defs <- get Ctxt
      logC "unify.binder" 10 $
        do tx' <- quoteCleared defs env tx
           ty' <- quoteCleared defs env ty
           pure ("Unifying arg types " ++ show tx' ++ " and " ++ show ty')
      ct <- unifyClosureB bounds (lower mode) loc env tx ty
      xn <- genVarName (known Kx)
      defs <- get Ctxt
      let arg = toClosure defaultOpts env (Ref loc Bound xn)
      tscx <- applyScope defs scx arg
      tscy <- applyScope defs scy arg
      case constraints ct of
           Nothing => do
             cs <- unifyNFB ((xn, x, bx) :: bounds) (lower mode) loc env tscx tscy
             union ci !(union ct cs)
           Just cs => do
             (_ ** (env', sub)) <- openBounds defs env bounds
             txtm <- refsToLocals sub <$> undotted !(quoteCleared defs env tx)
             tytm <- refsToLocals sub <$> undotted !(quoteCleared defs env ty)
             c <- newConstant loc erased env'
                    (Bind xfc x (Lam fcy cy Explicit txtm) (Local xfc Nothing _ First))
                    (Bind xfc x (Pi fcy cy Explicit txtm) (weaken tytm)) cs
             let env'' = extend x (Pi fcy cy Explicit txtm) env'
             tmx <- refsToLocals (Add x xn sub) <$> quoteCleared defs env tscx
             rawY <- refsToLocals sub <$> quoteCleared defs env tscy
             let tmy = substName xn (App loc (weaken c) (Local loc Nothing 0 First)) (weaken rawY)
             cs' <- unifyTerm Ordinary (lower mode) loc env'' tmx tmy
             union ci !(union ct cs')
    (Lam fcx cx ix tx, Lam fcy cy iy ty) => do
      Just ci <- checkHeader cx ix cy iy | Nothing => err
      ct <- unifyClosureB bounds (lower mode) loc env tx ty
      xn <- genVarName (known Kx)
      defs <- get Ctxt
      let arg = toClosure defaultOpts env (Ref loc Bound xn)
      tscx <- applyScope defs scx arg
      tscy <- applyScope defs scy arg
      cs <- unifyNFB ((xn, x, bx) :: bounds) (lower mode) loc env tscx tscy
      union ci !(union ct cs)
    _ => err
    where
      err : Core UnifyResult
      err = convertErrorB bounds InOrder loc env (NBind xfc x bx scx) (NBind yfc y by scy)

      checkHeader : RigCount -> PiInfo (Closure vars) -> RigCount -> PiInfo (Closure vars) ->
                    Core (Maybe UnifyResult)
      checkHeader cx ix cy iy
          = if cx /= cy then pure Nothing
            else case (ix, iy) of
                      (Explicit, Explicit) => pure (Just success)
                      (Implicit, Implicit) => pure (Just success)
                      (AutoImplicit, AutoImplicit) => pure (Just success)
                      (DefImplicit a, DefImplicit b) => Just <$> unifyClosureB bounds (lower mode) loc env a b
                      _ => pure Nothing

  unifyNoEtaB : {auto c : Ref Ctxt Defs} ->
                {auto u : Ref UST UState} ->
                {vars : _} ->
                ScopeBounds vars -> UnifyInfo -> FC -> Env Term vars ->
                NF vars -> NF vars ->
                Core UnifyResult
  unifyNoEtaB bounds mode loc env (NDCon xfc x tagx ax xs) (NDCon yfc y tagy ay ys)
      = if x == y
           then unifyArgsB bounds mode loc env (map snd xs) (map snd ys)
           else convertErrorB bounds InOrder loc env
                     (NDCon xfc x tagx ax xs)
                     (NDCon yfc y tagy ay ys)
  unifyNoEtaB bounds mode loc env (NTCon xfc x ax xs) (NTCon yfc y ay ys)
   = do logC "unify" 20 $ do
          x <- toFullNames x
          y <- toFullNames y
          pure $ "Comparing type constructors " ++ show x ++ " and " ++ show y
        if x == y
           then do let xs = map snd xs
                   let ys = map snd ys
                   let dumpArg : Closure vars -> Core ()
                       dumpArg cl = do defs <- get Ctxt
                                       logNF "unify" 20 "  " env !(evalClosureCleared defs cl)
                   logC "unify" 20 $ pure $ "Constructor " ++ show x
                   logC "unify" 20 $ map (const "") $ traverse_ dumpArg xs
                   logC "unify" 20 $ map (const "") $ traverse_ dumpArg ys
                   unifyArgsB bounds mode loc env xs ys
           else convertErrorB bounds InOrder loc env
                     (NTCon xfc x ax xs)
                     (NTCon yfc y ay ys)
  unifyNoEtaB bounds mode loc env x@(NDelayed _ r tx) y@(NDelayed _ r' ty)
      = if compatible r r' then unifyNFB bounds (lower mode) loc env tx ty else convertErrorB bounds InOrder loc env x y
  unifyNoEtaB bounds mode loc env x@(NDelay _ d xty tx) y@(NDelay _ d' yty ty)
      = if compatible d.reason d'.reason
           then unifyArgsB bounds mode loc env [xty, tx] [yty, ty]
           else convertErrorB bounds InOrder loc env x y
  unifyNoEtaB bounds mode loc env (NForce xfc _ x axs) (NForce yfc _ y ays)
      = do cs <- unifyNFB bounds (lower mode) loc env x y
           cs' <- unifyArgsB bounds mode loc env (map snd axs) (map snd ays)
           union cs cs'
  unifyNoEtaB bounds mode loc env x@(NApp xfc fx@(NMeta {}) axs)
                                  y@(NApp yfc fy@(NMeta {}) ays)
      = do defs <- get Ctxt
           if !(convert defs env x y)
               then pure success
               else unifyBothAppsB bounds (lower mode) loc env xfc fx axs yfc fy ays
  unifyNoEtaB bounds mode loc env (NApp xfc fx axs) (NApp yfc fy ays)
      = unifyBothAppsB bounds (lower mode) loc env xfc fx axs yfc fy ays
  unifyNoEtaB bounds mode loc env x (NErased _ (Dotted y)) = unifyNoEtaB bounds mode loc env x y
  unifyNoEtaB bounds mode loc env (NErased _ (Dotted x)) y = unifyNoEtaB bounds mode loc env x y
  unifyNoEtaB bounds mode loc env (NApp xfc hd args) y
      = unifyAppB bounds InOrder (lower mode) loc env xfc hd args y
  unifyNoEtaB bounds mode loc env y (NApp yfc hd args)
      = if umode mode /= InMatch
           then unifyAppB bounds Swapped mode loc env yfc hd args y
           else do log "unify.noeta" 10 $ "Unify if Eq due to something with app"
                   unifyIfEqB bounds Postponed loc mode env y (NApp yfc hd args)
  -- Only try stripping as patterns as a last resort
  unifyNoEtaB bounds mode loc env x (NAs _ _ _ y) = unifyNoEtaB bounds mode loc env x y
  unifyNoEtaB bounds mode loc env (NAs _ _ _ x) y = unifyNoEtaB bounds mode loc env x y
  unifyNoEtaB bounds mode loc env x y
      = do log "unify.noeta" 10 $ "Nothing else worked, unifyIfEq"
           unifyIfEqB bounds (if isDelay x || isDelay y then Postponed else Refused) loc mode env x y
    where
      isDelay : NF vars -> Bool
      isDelay (NDelayed {}) = True
      isDelay _ = False

  export
  unifyNoEta : {auto c : Ref Ctxt Defs} ->
               {auto u : Ref UST UState} ->
               {vars : _} ->
               UnifyInfo -> FC -> Env Term vars ->
               NF vars -> NF vars ->
               Core UnifyResult
  unifyNoEta = unifyNoEtaB []

  ||| A value an unknown heads, applied to anything.
  export
  isHoleApp : NF vars -> Bool
  isHoleApp (NApp _ (NMeta {}) _) = True
  isHoleApp _ = False

  unifyEtaB : {vars : Scope} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
              ScopeBounds vars -> Sides -> UnifyInfo -> FC -> Env Term vars ->
              FC -> Name -> Binder (Closure vars) -> NF vars -> NF vars -> Core UnifyResult
  unifyEtaB bounds sides mode loc env bfc bn b tmx tmy
      = do let (fn, other) = oriented sides tmx tmy
           let (tag, _) = oriented sides "EtaR" "EtaL"
           logNF "unify" 10 tag env tmx
           logNF "unify" 10 "...with" env tmy
           if isHoleApp other
              then do if !(convert !(get Ctxt) env tmx tmy) then pure success
                        else unifyNoEtaB bounds (lower mode) loc env tmx tmy
              else do let eta = etaExpanded bfc bn b env other
                      logNF "unify" 10 "Expand" env eta
                      let (l, r) = oriented sides fn eta
                      unifyNFB bounds (lower mode) loc env l r

  unifyNFB : {vars : Scope} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
             ScopeBounds vars -> UnifyInfo -> FC -> Env Term vars ->
             NF vars -> NF vars -> Core UnifyResult
  unifyNFB bounds mode loc env (NBind xfc x bx scx) (NBind yfc y by scy)
      = unifyBothBindersB bounds mode loc env xfc x bx scx yfc y by scy
  unifyNFB bounds mode loc env tmx@(NBind xfc x b@(Lam {}) _) tmy
      = unifyEtaB bounds InOrder mode loc env xfc x b tmx tmy
  unifyNFB bounds mode loc env tmx tmy@(NBind yfc y b@(Lam {}) _)
      = unifyEtaB bounds Swapped mode loc env yfc y b tmx tmy
  unifyNFB bounds mode loc env tmx tmy = unifyNoEtaB bounds mode loc env tmx tmy

  unifyNF : {vars : Scope} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
            UnifyInfo -> FC -> Env Term vars -> NF vars -> NF vars -> Core UnifyResult
  unifyNF = unifyNFB []

  unifyNFLazy : {vars : Scope} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                UnifyInfo -> FC -> Env Term vars -> NF vars -> NF vars -> Core UnifyResult
  unifyNFLazy mode loc env (NDelayed _ r tmx) (NDelayed _ r' tmy)
      = do vs <- unifyNF (lower mode) loc env tmx tmy
           pure ({ addLazy := if compatible r r' then NoLazy else Redelay r r' } vs)
  unifyNFLazy mode loc env x@(NDelayed _ r tmx) tmy
      = if isHoleApp tmy && not (umode mode == InMatch)
           then postpone loc mode "Postponing in lazy" env x tmy
           else do vs <- unifyNF (lower mode) loc env tmx tmy
                   pure ({ addLazy := AddForce r } vs)
  unifyNFLazy mode loc env tmx (NDelayed _ r tmy)
      = do vs <- unifyNF (lower mode) loc env tmx tmy
           pure ({ addLazy := AddDelay r } vs)
  unifyNFLazy mode loc env tmx tmy = unifyNF mode loc env tmx tmy

  unifyTerm : {vars : Scope} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
              DemandMode -> UnifyInfo -> FC -> Env Term vars ->
              Term vars -> Term vars -> Core UnifyResult
  unifyTerm demand mode loc env x y
      = if x == y
           then do log "unify.equal" 10 $
                          "Skipped unification (equal already): "
                          ++ show x ++ " and " ++ show y
                   pure success
           else do defs <- get Ctxt
                   xnf <- nf defs env x
                   ynf <- nf defs env y
                   case demand of
                        Ordinary => unifyNF mode loc env xnf ynf
                        LazyAware => unifyNFLazy mode loc env xnf ynf

  unifyClosureB : {vars : Scope} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                  ScopeBounds vars -> UnifyInfo -> FC -> Env Term vars ->
                  Closure vars -> Closure vars -> Core UnifyResult
  unifyClosureB bounds mode loc env (MkNatClosure m a) (MkNatClosure m' b)
      = if a == b then pure success
           else convertErrorB bounds InOrder loc env (natValue EmptyFC m (a - 1)) (natValue EmptyFC m' (b - 1))
  unifyClosureB bounds mode loc env x y
      = do defs <- get Ctxt
           x0 <- evalClosureCleared defs x
           y0 <- evalClosureCleared defs y
           if !(convertCleared defs env x0 y0) then pure success
             else case (isHoleApp x0, isHoleApp y0) of
               (True, True) => unifyNFB bounds mode loc env !(evalClosure defs x) !(evalClosure defs y)
               (True, False) => oneHole defs InOrder x0 y0
               (False, True) => oneHole defs Swapped x0 y0
               _ => unifyFull defs x0 y0
    where
      tryMeta : NF vars -> NF vars -> (() -> Core UnifyResult) -> Core UnifyResult
      tryMeta a b retry = do
        -- Both attempts start at the same store. If unfolding also blocks,
        -- retain the original equation and only its own dependencies.
        Gave cs raw <- speculate [] (unifyNFB bounds mode loc env a b)
          | Threw err => throw err
        Nothing <- pure cs.constraints
          | Just _ => do
            Gave forced reduced <- speculate [] (retry ())
              | Threw err => throw err
            if isJust forced.constraints then adopt [] raw *> pure cs
                                         else adopt [] reduced *> pure forced
        adopt [] raw *> pure cs

      unifyFull : Defs -> NF vars -> NF vars -> Core UnifyResult
      unifyFull defs x0 y0 = do
        a <- evalClosure defs x
        b <- evalClosure defs y
        let both = \() => unifyNFB bounds mode loc env a b
        case (isHoleApp a, isHoleApp b) of
          (True, False) => tryMeta a y0 both
          (False, True) => tryMeta b x0 both
          _ => both ()

      oneHole : Defs -> Sides -> NF vars -> NF vars -> Core UnifyResult
      oneHole defs side x0 y0 = do
        let (a, b) = oriented side x0 y0
        let (cl, other) = oriented side x y
        case !(holeView defs env cl a) of
          OpenHole => tryMeta a b $ \() => do
            v <- evalClosure !(get Ctxt) other
            let (l, r) = oriented side a v
            unifyNFB bounds mode loc env l r
          HoleSolution v => do
            let (l, r) = oriented side v b
            if !(convertCleared defs env l r) then pure success else unifyFull defs x0 y0
          WithheldHole => unifyFull defs x0 y0

  dischargeObs : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                 List TypeObligation -> Core ()
  dischargeObs = traverse_ $ \(MkTypeObligation ofc oenv got exp) => do
    ures <- unifyNF inTerm ofc oenv exp got
    when (isJust (constraints ures)) $
      throw (GenericMsg ofc "Unresolved obligation while checking solution")

  ticketQTT : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
              FC -> UState -> Int -> SolutionKind -> ClosedTerm -> GlobalDef ->
              Core (List TypeObligation)
  ticketQTT loc ust mref kind rhs gd =
    let rig = if isErased gd.multiplicity then erased else linear
        ambient = case kind of
                    FromHole n => n
                    FromRevision n => n
                    _ => fromMaybe 0 (IntMap.lookup mref ust.ambientVars)
    in checkSolutionQTT loc rig ambient rhs gd.type

  -- Single QTT/scope/cycle admission gate for EVERY solved definition writer.
  -- Read-only: captures `(TargetWitness, ReadCertificate, SolverWorld)` at
  -- the exact base revision; subordinate unification obligations are checked
  -- inside `transact False` (with `readLog := Nothing`) so pre-trial epoch,
  -- revisions, Ctxt, and UST are never mutated on either `Rejected` or `Admitted`.
  admitClosedSolution : {auto c : Ref Ctxt Defs} ->
                        {auto u : Ref UST UState} ->
                        FC -> Int -> SolutionKind -> ClosedTerm ->
                        Maybe Int -> Core SolveOutcome
  admitClosedSolution loc mref kind rhs aliasCand = do
    defs <- get Ctxt
    ust <- get UST
    if mref < defs.gamma.firstEntry || isNoSolve mref ust
       then pure (Rejected "Target metavariable is not assignable")
       else do
         Just (tw, mdef) <- captureTarget mref (gamma ({ gamma->readLog := Nothing } defs))
           | Nothing => pure (Rejected "Target metavariable not found")
         if not (matchesKind kind mdef.definition)
            then pure (Rejected "Target metavariable state does not match writer kind")
            else do
              (checkRes, rawCert) <- withReadCert $ \_ => do
                deps <- unknownsOf SolutionGraph rhs
                if isJust (IntMap.lookup mref deps)
                   then pure (Left "Cyclic metavariable solution")
                   else do
                     qttRes <- catch (Right <$> ticketQTT loc ust mref kind rhs mdef) (pure . Left)
                     case qttRes of
                          Left err => pure (Left (describeError err))
                          Right obs => do
                            defsNow <- get Ctxt
                            aliasOpt <- case (kind, aliasCand) of
                                             (FromHole _, Just v) => resolveAlias defsNow v
                                             (FromRevision _, Just v) => resolveAlias defsNow v
                                             _ => pure Nothing
                            pure (Right (deps, obs, aliasOpt))
              case checkRes of
                   Left msg => pure (Rejected msg)
                   Right (deps, obs, aliasOpt) => do
                     feas <- case obs of
                                  [] => pure (Right ())
                                  _ => transact False $ do
                                         update Ctxt { gamma->readLog := Nothing }
                                         dischargeObs obs
                                         Right postDef <- verifyTarget tw (gamma !(get Ctxt))
                                           | Left err => throw (GenericMsg loc err)
                                         unless (matchesKind kind postDef.definition) $
                                           throw (GenericMsg loc "Target metavariable state changed during obligation check")
                                         depsPost <- unknownsOf SolutionGraph rhs
                                         when (isJust (IntMap.lookup mref depsPost)) $
                                           throw (GenericMsg loc "Cyclic metavariable solution after obligation check")
                     case feas of
                          Left err => pure (Rejected (describeError err))
                          Right () => do
                            defsBase <- get Ctxt
                            sw <- currentSolverWorld
                            (staticReads, openDeps) <- if null obs
                                                          then pure (certReads rawCert, the (List OpenDepSnap) [])
                                                          else partitionReads defsBase (map forReplay (certReads rawCert))
                            let holeInfo : PMDefInfo =
                                  let transparent = case solutionReduction rhs of
                                                         ReduceInline => not (isUserName mdef.fullname)
                                                         KeepShared => False
                                  in MkPMDefInfo (SolvedHole (captures mdef.definition)) transparent
                            let pminfo = case kind of
                                              FromHole _ => holeInfo
                                              FromRevision _ => holeInfo
                                              FromSearch => MkPMDefInfo SolvedSearch False
                                              FromGuess => MkPMDefInfo NotHole True
                                              FromDelayed => MkPMDefInfo NotHole True
                            let depsΔ = IntMap.keys (termMetas IntMap.empty rhs)
                            pure (Admitted (MkSolutionTicket sw ust.epoch tw kind pminfo rhs aliasOpt obs rawCert staticReads openDeps depsΔ))
    where
      resolveAlias : Defs -> Int -> Core (Maybe Int)
      resolveAlias d v =
        if v == mref
           then pure Nothing
           else case !(lookupCtxtExact (Resolved v) (gamma d)) of
                     Just vdef => pure (if aliasableDef vdef then Just v else Nothing)
                     Nothing => pure Nothing

  ||| Read-only single-decision validator for a group of admitted solution
  ||| tickets (and optional caller `ReadCertificate`).
  export
  validateTicketGroup : {auto c : Ref Ctxt Defs} ->
                        {auto u : Ref UST UState} ->
                        Maybe ReadCertificate -> List SolutionTicket -> Core (Either String ())
  validateTicketGroup extraCert tickets = do
    defs <- get Ctxt
    ust <- get UST
    map (const ()) <$> validatePrepared defs ust (Just ust.epoch) False extraCert Nothing tickets

  ||| Atomically validate and commit a group of admitted solution tickets
  ||| (and optional caller `ReadCertificate`) against one base `(ContextWorld, SolverWorld)`
  ||| and epoch. Each ticket's own `TargetWitness` and `ReadCertificate` are always
  ||| verified even when `extraCert` is `Nothing`; applies all or none.
  export
  commitTicketGroup : {auto c : Ref Ctxt Defs} ->
                      {auto u : Ref UST UState} ->
                      Maybe ReadCertificate -> List SolutionTicket -> Core (Either String ())
  commitTicketGroup extraCert tickets = do
    defs <- get Ctxt
    ust <- get UST
    Right pairs <- validatePrepared defs ust (Just ust.epoch) False extraCert Nothing tickets
      | Left err => pure (Left err)
    let allObs = concatMap ticketObligations tickets
    case allObs of
         [] => do unless (null pairs) (applyPairs defs pairs)
                  pure (Right ())
         _ => do
           extraPost <- case extraCert of
                             Nothing => pure Nothing
                             Just ec => do
                               (sr, od) <- partitionReads defs (certReads ec)
                               pure (Just (certWorld ec, sr, od))
           res <- transact True $ do
             dischargeObs allObs
             defs' <- get Ctxt
             ust' <- get UST
             Right pairs' <- validatePrepared defs' ust' Nothing True extraCert extraPost tickets
               | Left err => throw (GenericMsg EmptyFC err)
             traverse_ (replay defs' ust) pairs'
             unless (null pairs') (applyPairs defs' pairs')
           pure (either (Left . describeError) Right res)

    where
      replay : Defs -> UState -> (SolutionTicket, GlobalDef) -> Core ()
      replay defs ust (t@(MkSolutionTicket _ _ tw kind _ rhs _ _ _ _ _ _), gd) =
        when (any changed (ticketReads t)) $ do
          [] <- ticketQTT gd.location ust (witnessTargetId tw) kind rhs gd
            | _ => throw (GenericMsg gd.location "Unresolved type after solution discharge")
          pure ()
        where
          changed : QueryRead -> Bool
          changed (ReadDefExcluded ReturnsReducing nm Nothing Nothing _ rev) =
            maybe True (\i => slotRevision i defs.gamma /= rev) (getNameID nm defs.gamma)
          changed _ = False

  ||| Commit a single admitted ticket iff its `(ContextWorld, SolverWorld)`,
  ||| solver epoch, `noSolve` status, target revision/kind, read certificate,
  ||| and any deferred obligations all pass.
  export
  commitTicket : {auto c : Ref Ctxt Defs} ->
                 {auto u : Ref UST UState} ->
                 SolutionTicket -> Core Bool
  commitTicket t = either (const False) (const True) <$> commitTicketGroup Nothing [t]

  projectSolution : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                    {vars : Scope} -> FC -> (mref : Int) -> Nat -> GlobalDef ->
                    SpineProj vars -> Term vars -> Core SolveOutcome
  projectSolution loc mref num def proj tm = do
    let arity = projArity proj
    dots <- isJust . openDots <$> get UST
    abstracted <- abstractedBy !(get Ctxt) arity def.type
    Just rhs <- abstractSolution loc def.fullname dots proj abstracted tm
      | Nothing => pure (Rejected "Cannot abstract solution over metavariable type")
    let alias = case (arity == num, getFn tm) of
                     (True, Meta _ _ v _) => Just v
                     _ => Nothing
    admitClosedSolution loc mref (solutionFor def (min num (captures def.definition))) rhs alias

  tryInstantiate : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                   {vars : Scope} -> FC -> Env Term vars -> (mref : Int) ->
                   Nat -> Assignment ctx mref -> SpineProj vars -> Term vars -> Core Bool
  tryInstantiate loc env mref num (LocalMeta def _) proj tm = do
    rejectPattern loc env def tm
    logTerm "unify.instantiate" 5 ("Instantiating " ++ show def.fullname) tm
    Admitted ticket <- projectSolution loc mref num def proj tm
      | Rejected msg => do
          log "unify.instantiate" 5 ("Rejected solution for " ++ show def.fullname ++ ": " ++ msg)
          pure False
    commitTicket ticket

  export
  Unify NF where
    unify mode loc env x y = unifyNF mode loc env x y
    unifyWithLazy mode loc env x y = unifyNFLazy mode loc env x y

  export
  Unify Term where
    unify mode loc env x y = unifyTerm Ordinary mode loc env x y
    unifyWithLazy mode loc env x y = unifyTerm LazyAware mode loc env x y

  export
  Unify Closure where
    unify = unifyClosureB []

||| Single ticketed publication entry for delayed elaborators.
export
publishDelayedSolution : {auto c : Ref Ctxt Defs} ->
                         {auto u : Ref UST UState} ->
                         FC -> Int -> ClosedTerm -> Core Bool
publishDelayedSolution fc hid rhs = do
  Admitted ticket <- admitClosedSolution fc hid FromDelayed rhs Nothing
    | Rejected msg => throw (GenericMsg fc msg)
  commitTicket ticket

||| Single ticketed publication entry for hole-to-hole aliases (e.g. literal
||| pattern own-holes joined back to clause holes).
export
publishHoleAlias : {auto c : Ref Ctxt Defs} ->
                   {auto u : Ref UST UState} ->
                   FC -> (idx : Int) -> (targetName : Name) -> (targetIdx : Int) ->
                   Core Bool
publishHoleAlias fc idx n targetIdx = do
  Admitted ticket <- admitClosedSolution fc idx (FromHole 0) (Meta fc n targetIdx []) (Just targetIdx)
    | Rejected _ => pure False
  commitTicket ticket

data SolutionEdit = FillHole | Revise

-- Retain the exact argument its elaborator checked, including as-patterns.
admitEdit : {vars : Scope} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
            SolutionEdit -> Env Term vars -> Term vars -> Term vars -> Core SolveOutcome
admitEdit edit env (Meta fc _ i args) rhs = do
  defs <- get Ctxt
  Just (LocalMeta def _) <- assignment defs.gamma i
    | Nothing => pure (Rejected "Target is not assignable")
  case (edit, def.definition) of
    (FillHole, PMDef {}) => pure (Rejected "Target is not an open hole")
    _ => do
      rejectPattern fc env def rhs
      let Just proj = patternEnvTm args | Nothing => pure (Rejected "Non-pattern metavariable spine")
      if inDomain proj rhs then projectSolution fc i (projArity proj) def proj rhs else do
        -- Only the original complete argument spine can use a refinement.
        -- Keep its equation on both sides of the typing judgement.
        let Just ty = inEnv env def.type | Nothing => pure (Rejected "Solution escapes metavariable domain")
        let True = length args == captures def.definition && def.type == abstractEnvType fc env ty &&
                   args == getArgs (applyTo fc (Ref fc Func (Resolved i)) env)
          | False => pure (Rejected "Solution escapes metavariable domain")
        body <- if isJust (openDots !(get UST)) then pure rhs else undotted rhs
        admitClosedSolution fc i (solutionFor def (length env)) (mkConstant fc env body) Nothing
admitEdit _ _ _ _ = pure (Rejected "Target is not a metavariable")

export
admitSolution : {vars : Scope} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                Env Term vars -> Term vars -> Term vars -> Core SolveOutcome
admitSolution = admitEdit FillHole

writeSolution : {vars : Scope} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                SolutionEdit -> Env Term vars -> Term vars -> Term vars -> Core Bool
writeSolution FillHole env (Erased _ (Dotted mv)) rhs = writeSolution FillHole env mv rhs
writeSolution edit env mv rhs = do
  Admitted ticket <- admitEdit edit env mv rhs | Rejected _ => pure False
  commitTicket ticket

-- Replace an inferred solution with the checked argument after unification.
export
updateSolution : {vars : Scope} ->
                 {auto c : Ref Ctxt Defs} ->
                 {auto u : Ref UST UState} ->
                 Env Term vars -> Term vars -> Term vars -> Core Bool
updateSolution = writeSolution Revise

export
solveIfUndefined : {vars : _} ->
                   {auto c : Ref Ctxt Defs} ->
                   {auto u : Ref UST UState} ->
                   Env Term vars -> Term vars -> Term vars -> Core Bool
solveIfUndefined = writeSolution FillHole

-- An unknown made invertible unifies differently, so the searches whose
-- retry unifies with it are retried (`madeInvertible`). One already
-- invertible changed nothing: a retry would only fail as the last did.
export
setInvertible : {auto c : Ref Ctxt Defs} ->
                {auto u : Ref UST UState} ->
                FC -> Name -> Core ()
setInvertible fc n
    = do defs <- get Ctxt
         Just (idx, gdef) <- lookupCtxtExactI n (gamma defs)
              | Nothing => throw (UndefinedName fc n)
         when (assignable defs.gamma idx gdef && not (invertible gdef)) $
           do i <- addDef (Resolved idx) ({ invertible := True } gdef)
              madeInvertible i

public export
data SolveMode = Normal -- during elaboration: unifies and searches
               | Defaults -- unifies and searches for default hints only
               | MatchArgs -- match rather than unify
               | LastChance -- as normal, but any failure throws rather than delays

Eq SolveMode where
  Normal == Normal = True
  Defaults == Defaults = True
  MatchArgs == MatchArgs = True
  LastChance == LastChance = True
  _ == _ = False

retry : {auto c : Ref Ctxt Defs} ->
        {auto u : Ref UST UState} ->
        UnifyInfo -> Int -> Core UnifyResult
retry mode c
    = do ust <- get UST
         case lookup c (constraints ust) of
              Nothing => pure success
              Just (MkConstraint loc withLazy env xold yold)
               => do defs <- get Ctxt
                     let resume = withLazy || umode mode == InMatch
                     x <- if resume then continueNF defs env xold else pure xold
                     y <- if resume then continueNF defs env yold else pure yold
                     Right cs <- attempt [] $
                       (do logNF "unify.retry" 5 ("Retrying " ++ show c ++ " " ++ show (umode mode)) env x
                           logNF "unify.retry" 5 "....with" env y
                           log "unify.retry" 5 $ if withLazy
                                      then "(lazy allowed)"
                                      else "(no lazy)"
                           cs <- ifThenElse withLazy
                                    (unifyNFLazy mode loc env x y)
                                    (if resume then unifyNF (lower mode) loc env x y
                                     else unifyClosureB [] (lower mode) loc env
                                            (MkNFClosure defaultOpts env x) (MkNFClosure defaultOpts env y))
                           -- Only delete `c` when genuinely solved; another
                           -- Guess or `stillOpen` may share `c` (e.g. Pi binder
                           -- coercion) and must still see it open if re-postponed.
                           case constraints cs of
                             Nothing =>
                                   do deleteConstraint c
                                      log "unify.retry" 5 $ "Success " ++ show (addLazy cs)
                                      pure cs
                             _ => do log "unify.retry" 5 $ "Constraints " ++ show (addLazy cs)
                                     pure cs)
                       | Left err => do defs <- get Ctxt
                                        throw (WhenUnifying loc (gamma defs) env !(quoteCleared defs env x) !(quoteCleared defs env y) err)
                     pure cs

-- Retry the given constraint, return True if progress was made
retryGuess : {auto c : Ref Ctxt Defs} ->
             {auto u : Ref UST UState} ->
             UnifyInfo -> (smode : SolveMode) -> (hole : (Int, (FC, Name))) ->
             Core Bool
retryGuess mode smode (hid, (loc, hname))
    = do defs <- get Ctxt
         case !(lookupCtxtExact (Resolved hid) (gamma defs)) of
           Nothing => pure False
           Just def =>
             case definition def of
               BySearch rig defining =>
                  do tried <- speculate [] (search loc rig (smode == Defaults) defining def.type)
                     case tried of
                          Threw err => failed rig def err
                          Gave (Found tm) end =>
                            do adopt [] end
                               logTermNF "unify.retry" 5 ("Solved " ++ show hname) Env.empty tm
                               Admitted ticket <- admitClosedSolution loc hid FromSearch tm Nothing
                                 | Rejected msg => failed rig def (GenericMsg loc ("Rejected search solution: " ++ msg))
                               commitTicket ticket
                          -- Here, where the search is retried or refused, a
                          -- repeat is the failure it stands for.
                          Gave (Repeated r) _ => failed rig def
                                          (CantSolveGoal loc r.context Env.empty r.sought Nothing)
                          Gave (Grows g) _ => grown def g
               Guess tm envb constrs =>
                 do let umode = case smode of
                                     MatchArgs => inMatch
                                     _ => mode
                    scBefore <- solvedCount <$> get UST
                    cs <- retryConstrs umode constrs
                    scAfter <- solvedCount <$> get UST
                    defs' <- get Ctxt
                    tm' <- applyLazy defs' def envb (addLazy cs) tm
                    case constraints cs of
                         Nothing =>
                           do logTerm "unify.retry" 5 ("Resolved " ++ show hname) tm'
                              Admitted ticket <- admitClosedSolution loc hid FromGuess tm' Nothing
                                | Rejected msg => case smode of
                                    LastChance => throw (GenericMsg loc ("Rejected guess solution: " ++ msg))
                                    _ => do
                                      when (tm' /= tm) $ do
                                        ignore $ addDef (Resolved hid) ({ definition := Guess tm' envb [] } def)
                                        bumpEpoch
                                      u1 <- unknownsOf WithTypeDeps tm'
                                      u2 <- unknownsOf WithTypeDeps def.type
                                      waitOn hid (IntMap.mergeLeft u1 u2)
                                      pure False
                              commitTicket ticket
                         Just newcs =>
                           do let cids = postponedIds newcs
                              ignore $ addDef (Resolved hid) ({ definition := Guess tm' envb cids } def)
                              bumpEpoch
                              let made = holesSolved cs || scAfter /= scBefore
                              unless made $ waitGuess cids
                              pure made
               _ => pure False
  where
    retryConstrs : UnifyInfo -> List Int -> Core UnifyResult
    retryConstrs _ [] = pure success
    retryConstrs umode [c] = retry umode c
    retryConstrs umode (c :: cs)
        = do r <- retry umode c
             rs <- retryConstrs umode cs
             union r rs

    -- Apply the coercion under exactly the lambdas and refinements that
    -- mkConstant closed over. A shorter prefix is an inconsistent guess.
    peelLazy : {vars : _} -> Defs -> AddLazy -> Nat -> Env Term vars ->
               Term vars -> Term vars -> Core (Term vars)
    peelLazy _ NoLazy _ _ tm _ = pure tm
    peelLazy defs act (S k) env (Bind fc n b sc) (Bind _ _ pb@(Pi {}) tysc)
        = Bind fc n b <$> peelLazy defs act k (extend n pb env) sc (compatTerm (Ext Pre) tysc)
    peelLazy defs act (S k) env (Bind fc n b sc) (Bind _ _ pb@(Let {}) tysc)
        = Bind fc n b <$> peelLazy defs act k (extend n pb env) sc (compatTerm (Ext Pre) tysc)
    peelLazy defs act (S k) env (Bind fc n b sc) ty
        = case act of
               AddForce _ =>
                 Bind fc n b <$> peelLazy defs act k (extend n b env) sc (weaken ty)
               _ => case !(nf defs env ty) of
                         NBind tfc x pb@(Pi {}) psc =>
                           do xn <- genVarName (known Kx)
                              pdomTm <- quoteType defs env (binderType pb)
                              pinfoTm <- traverse (quoteType defs env) (piInfo pb)
                              let pbTm = Pi tfc (multiplicity pb) pinfoTm pdomTm
                              scNF <- applyScope defs psc (toClosure defaultOpts env (Ref tfc Bound xn))
                              scTm <- refsToLocals (Add n xn None) <$> quoteType defs env scNF
                              Bind fc n b <$> peelLazy defs act k (extend n pbTm env) sc scTm
                         other =>
                           do t <- quoteType defs env other
                              Bind fc n b <$> peelLazy defs act k (extend n b env) sc (weaken t)
    peelLazy _ _ (S k) _ tm _
        = throw (InternalError ("Guess " ++ show hname ++ " has inconsistent binder depth: "
                                ++ show (S k) ++ " remaining at " ++ show tm))
    peelLazy defs act Z env tm ty = case act of
      NoLazy => pure tm
      AddForce r => pure (TForce (getLoc tm) r tm)
      AddDelay r => wrapDelay r tm
      Redelay r r' => wrapDelay r' (TForce (getLoc tm) r tm)
      where
        wrapDelay : LazyReason -> Term vars -> Core (Term vars)
        wrapDelay r' body = do
          inner <- case !(nf defs env ty) of
                        NDelayed _ _ t => quoteType defs env t
                        other => quoteType defs env other
          pure (TDelay (getLoc body) (MkDelaying r' ByElaborator) inner body)

    applyLazy : Defs -> GlobalDef -> Nat -> AddLazy -> ClosedTerm -> Core ClosedTerm
    applyLazy _ _ _ NoLazy tm = pure tm
    applyLazy defs def envb act tm = do
      case act of
           AddDelay _ => logTerm "unify.retry" 5 "Retry Delay" tm
           Redelay _ _ => logTerm "unify.retry" 5 "Retry Delay" tm
           _ => pure ()
      peelLazy defs act envb Env.empty tm def.type

    -- A blocked Guess waits on the unsolved unknowns its remaining constraints
    -- reach, so later rounds of the same solver call skip it until one of
    -- those unknowns changes.
    waitGuess : List Int -> Core ()
    waitGuess cids
        = case smode of
               Defaults => pure ()
               MatchArgs => pure ()
               _ => do unknowns <- unknownsOfConstraints cids
                       waitOn hid unknowns
    refuse : Grown -> Core Bool
    refuse g = throw (GrowingSearch loc g.context g.earlier g.later g.hints)

    -- Unknowns a search's goal reaches, including unknowns in those holes'
    -- types (which unification during search inspects).
    goalUnknowns : GlobalDef -> Core (IntMap ())
    goalUnknowns def = unknownsOf WithTypeDeps def.type

    -- A search that failed and changed nothing waits for an unknown its
    -- goal reaches to change, since until then a retry fails the same way.
    -- One that failed in the round that tries default hints is tried
    -- without them in the next, and does not wait.
    stillWaits : GlobalDef -> Core Bool
    stillWaits def
        = do case smode of
                  Defaults => pure ()
                  _ => do unknowns <- goalUnknowns def
                          waitOn hid unknowns
             pure False

    -- A search that grows through unknowns may end once a later round
    -- fixes them, so it waits as a determining argument's does; at the last
    -- chance, the end of the declaration's elaboration, nothing more will be
    -- fixed, and the program is refused. With every part known, no later
    -- round changes it, and the program is refused at once.
    grown : GlobalDef -> Grown -> Core Bool
    grown def g = case g.growth of
                       ThroughUnknowns => case smode of
                                               LastChance => refuse g
                                               _ => stillWaits def
                       Settled => refuse g

    failed : RigCount -> GlobalDef -> Error -> Core Bool
    -- The determining unknown is made invertible, then the search waits
    -- across solver calls: until an unknown its goal reaches changes, a
    -- retry reads the same determining positions and fails the same way.
    -- The determining unknown's class carries it (`Waits`): an alias of
    -- that unknown leaves it failing the same way, and retries nothing.
    failed rig def (DeterminingArg _ n i _ _)
        = do logTerm "unify.retry" 5
                     ("Failed (det " ++ show hname ++ " " ++ show n ++ ")")
                     def.type
             setInvertible loc (Resolved i)
             unknowns <- goalUnknowns def
             waitDetermined hid i unknowns
             pure False -- progress not made yet!
    failed rig def err
        = do let ty = def.type
             logTermNF "unify.retry" 5
                       ("Search failed at " ++ show rig ++ " for " ++ show hname)
                       Env.empty ty
             case smode of
                  LastChance => throw err
                  _ => case innermost err of
                            UndefinedName {} =>
                              do defs <- get Ctxt
                                 throw (CantSolveGoal loc (gamma defs) Env.empty ty (Just err))
                            _ => stillWaits def -- Postpone again

-- First round retries every non-determined guess (`retryAll`); each subsequent
-- round semi-naively retries only guesses woken by a changed unknown or created
-- mid-round, walking past `past` in ascending ID order.
solveConstraintsFrom : {auto c : Ref Ctxt Defs} ->
                       {auto u : Ref UST UState} ->
                       Maybe Int -> UnifyInfo -> (smode : SolveMode) -> Core ()
solveConstraintsFrom past umode smode
    = do retryAll
         rounds smode
  where
    retryRound : SolveMode -> Core Bool
    retryRound mode = go !(guesses <$> get UST) past False
      where
        next : Maybe Int -> Guesses -> Maybe (Int, (FC, Name))
        next after gs = case mode of
                             Defaults => nextForDefaults after gs
                             _ => nextReady after gs

        go : Guesses -> Maybe Int -> Bool -> Core Bool
        go began after progress
            = do ust <- get UST
                 case next after (guesses ust) of
                      Nothing => pure progress
                      Just g =>
                        if isGuess (fst g) began
                           then do let scBefore = solvedCount ust
                                   made <- retryGuess umode mode g
                                   scAfter <- solvedCount <$> get UST
                                   go began (Just (fst g)) (progress || made || scAfter /= scBefore)
                           else go began (Just (fst g)) True

    rounds : SolveMode -> Core ()
    rounds mode
        = do progress <- retryRound mode
             when progress $ rounds Normal

export
solveConstraints : {auto c : Ref Ctxt Defs} ->
                   {auto u : Ref UST UState} ->
                   UnifyInfo -> (smode : SolveMode) -> Core ()
solveConstraints = solveConstraintsFrom Nothing

-- As solveConstraints, of the guesses whose names' ids are `start` on.
export
solveConstraintsAfter : {auto c : Ref Ctxt Defs} ->
                        {auto u : Ref UST UState} ->
                        Int -> UnifyInfo -> (smode : SolveMode) -> Core ()
solveConstraintsAfter start = solveConstraintsFrom (Just (start - 1))

-- Replace any 'BySearch' with 'Hole', so that we don't keep searching
-- fruitlessly while elaborating the rest of a source file
export
giveUpConstraints : {auto c : Ref Ctxt Defs} ->
                    {auto u : Ref UST UState} ->
                    Core ()
giveUpConstraints
    = do ust <- get UST
         traverse_ constraintToHole (IntMap.toList (allGuesses (guesses ust)))
         clearGuesses
         bumpEpoch
  where
    constraintToHole : (Int, (FC, Name)) -> Core ()
    constraintToHole (hid, (_, _))
        = do defs <- get Ctxt
             case !(lookupDefExact (Resolved hid) (gamma defs)) of
                  Just (BySearch {}) =>
                         updateDef (Resolved hid) (const (Just (Hole 0 Inference)))
                  Just (Guess {}) =>
                         updateDef (Resolved hid) (const (Just (Hole 0 Inference)))
                  _ => pure ()

||| Checks each expression a left-hand side has where no pattern can stand
||| against what unification found there, and says whether there was one.
export
checkDots : {auto u : Ref UST UState} ->
            {auto c : Ref Ctxt Defs} ->
            Core Bool
checkDots
    = do ust <- get UST
         traverse_ checkConstraint (reverse (dotConstraints ust))
         update UST { dotConstraints := [] }
         pure (not (null (dotConstraints ust)))
  where
    checkConstraint : (Name, DotReason, Constraint) -> Core ()
    checkConstraint (n, reason, MkConstraint fc wl env xold yold)
        = do defs <- get Ctxt
             x <- continueNF defs env xold
             y <- continueNF defs env yold
             logNF "unify.constraint" 10 "Dot" env y
             logNF "unify.constraint" 10 "  =" env x
             -- What was given (x) has to be what unification found (y). It may
             -- also decide it, or join two unknowns: whether the clause may
             -- say so is asked of its finished patterns (`saysNoMore`).
             recover []
               (do cs <- unifyNF inMatch fc env x y
                   when (isJust (constraints cs)) $
                      throw (InternalError "Dot pattern match fail"))
               (\err =>
                    do -- Clear constraints so we don't report again later
                       update UST { dotConstraints := [] }
                       case err of
                            InternalError _ =>
                              do defs <- get Ctxt
                                 Just dty <- lookupTyExact n (gamma defs)
                                      | Nothing => throw (UndefinedName fc n)
                                 logTermNF "unify.constraint" 5 "Dot type" Env.empty dty
                                 throw (BadDotPattern fc env reason
                                         !(quoteCleared defs env x)
                                         !(quoteCleared defs env y))
                            _ => throw err)
