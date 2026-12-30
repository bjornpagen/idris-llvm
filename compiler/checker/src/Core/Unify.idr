-- SPDX-License-Identifier: BSD-3-Clause AND MIT
-- Adapted from Idris 2, elaboration-zoo, and smalltt
-- Copyright (c) 2016, 2020, 2021, 2026 András Kovács, Edwin Brady, Bjorn Pagen
module Core.Unify

import Core.Case.CaseTree
import Core.Context.Log
import Core.Env
import Core.LinearCheck
import Core.Meta.Frontier
import Core.Meta.Store
import Core.NbE
import Core.Normalise
import Core.Normalise.Run
import Core.Options
import public Core.UnifyState
import Core.Value

import Data.IORef
import Data.List.Quantifiers
import Data.Maybe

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
  constraints : Maybe Postponed
  holesSolved : Bool
  addLazy : AddLazy

export
joinPostponed : {auto c : Ref Ctxt Defs} -> Maybe Postponed -> Maybe Postponed -> Core (Maybe Postponed)
joinPostponed Nothing ys = pure ys
joinPostponed xs Nothing = pure xs
joinPostponed (Just xs) (Just ys) = do
  countWork { constraintJoinWork $= S }
  pure (Just (Both xs ys))

union : {auto c : Ref Ctxt Defs} -> UnifyResult -> UnifyResult -> Core UnifyResult
union u1 u2 = do
  cs <- joinPostponed (constraints u1) (constraints u2)
  pure (MkUnifyResult cs (holesSolved u1 || holesSolved u2) NoLazy)

constrain : Int -> UnifyResult
constrain c = MkUnifyResult (Just (One c)) False NoLazy

success : UnifyResult
success = MkUnifyResult Nothing False NoLazy

solvedHole : UnifyResult
solvedHole = MkUnifyResult Nothing True NoLazy

public export
interface Unify tm where
  unify : {vars : Scope} ->
          {auto c : Ref Ctxt Defs} ->
          {auto u : Ref UST UState} ->
          UnifyInfo -> FC -> Env Term vars ->
          tm vars -> tm vars -> Core UnifyResult
  unifyWithLazy : {vars : Scope} ->
                  {auto c : Ref Ctxt Defs} ->
                  {auto u : Ref UST UState} ->
                  UnifyInfo -> FC -> Env Term vars ->
                  tm vars -> tm vars -> Core UnifyResult
  unifyWithLazy = unify

public export
data Growth = ThroughUnknowns | Settled

public export
record Grown where
  constructor MkGrown
  growth : Growth
  context : Context
  earlier : ClosedTerm
  later : ClosedTerm
  hints : List Name

public export
record Repeat where
  constructor MkRepeat
  context : Context
  sought : ClosedTerm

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

export
search : {auto c : Ref Ctxt Defs} ->
         {auto u : Ref UST UState} ->
         FC -> RigCount -> (defaults : Bool) ->
         (defining : Name) -> (goal : ClosedTerm) -> Core (Searched ClosedTerm)

ufail : FC -> String -> Core a
ufail loc msg = throw (GenericMsg loc msg)

convertError : {vars : _} -> {auto c : Ref Ctxt Defs} ->
               FC -> Env Term vars -> NF vars -> NF vars -> Core a
convertError loc env x y = do
  defs <- get Ctxt
  throw (CantConvert loc (gamma defs) env !(quoteCleared defs env x) !(quoteCleared defs env y))

data Sides = InOrder | Swapped

convertErrorS : {vars : _} -> {auto c : Ref Ctxt Defs} ->
                Sides -> FC -> Env Term vars -> NF vars -> NF vars -> Core a
convertErrorS InOrder loc env x y = convertError loc env x y
convertErrorS Swapped loc env x y = convertError loc env y x

-- Thin W3.3a `Local` constructor helper (`w3-3a-term/Core/TT/Term.idr:115`:
-- `Local : FC -> Maybe Bool -> Ix -> Term vars`).
%inline total
mkLocalIx : {0 vars : Scope} -> FC -> Maybe Bool -> Ix -> Term vars
mkLocalIx fc mrig ix = Local fc mrig ix

-- Optimistic `approxConv` fast gate (`w3-4a-vglue/Core/Normalise/Convert.idr:72`)
-- short-circuiting identical values in O(1) before invoking `convert`.
%inline
fastConvert : {auto c : Ref Ctxt Defs} -> {0 vars : Scope} ->
              Defs -> Int -> Env Term vars -> NF vars -> NF vars -> Core Bool
fastConvert defs lvl env x y = case approxConv lvl x y of
  Just True => pure True
  _         => convert defs env x y

total
stripDots : Term vars -> Term vars
stripDots tm = fromMaybe tm (mapTermOptInt step tm)
  where
    step : {0 ext : Scope} -> Int -> Term (ext ++ vars) -> Maybe (Term (ext ++ vars))
    step _ (Erased _ (Dotted t)) = Just (stripDots t)
    step _ _ = Nothing

------------------------------------------------------------------------
-- W3.2b Dependency-Scoped Frontier Queries (`Core.Meta.Frontier`)
------------------------------------------------------------------------

public export
data DepDemand = BareFrontier | WithTypeDeps

classifyMetaNode : MetaStore ClosedNF -> MetaId -> Core MetaNodeView
classifyMetaNode store mid = do
  Just entry <- coreLift (readMeta store mid) | Nothing => pure NodeClosed
  pure $ case (entry.kind, entry.state) of
    (_, Solved {})   => NodeSolved (directDepsOf entry)
    (MetaImpBind, _) => NodeClosed
    _                => NodeOpen

metaTypeSeeds : MetaStore ClosedNF -> MetaId -> Core (IntMap ())
metaTypeSeeds store mid = do
  Just entry <- coreLift (readMeta store mid) | Nothing => pure IntMap.empty
  if isUnsolvedMeta entry
     then termMetas IntMap.empty <$> coreLift (materializeMetaType store mid entry)
     else pure IntMap.empty

chargeFrontierStats : {auto c : Ref Ctxt Defs} -> FrontierStats -> Core ()
chargeFrontierStats st =
  when (st.hits > 0 || st.misses > 0 || st.evictions > 0 || st.cycleSteps > 0) $
    countWork { frontierHits      $= (+ st.hits)
              , frontierMisses    $= (+ st.misses)
              , frontierEvictions $= (+ st.evictions)
              , cycleBackWalks    $= (+ st.cycleSteps) }

collectDeps : {auto c : Ref Ctxt Defs} -> DepDemand -> IntMap () -> Core (IntMap ())
collectDeps demand seeds =
  if IntMap.isEmpty seeds
     then pure IntMap.empty
     else do
       defs <- get Ctxt
       nextM <- coreLift (getNextMeta defs.metas)
       let fuel = S (cast (max 0 nextM))
       (fg', stats, openSet) <- case demand of
         BareFrontier =>
           collectBareFrontierM fuel (classifyMetaNode defs.metas) defs.frontiers seeds
         WithTypeDeps =>
           collectWithTypeDepsM fuel (classifyMetaNode defs.metas)
                                     (metaTypeSeeds defs.metas) defs.frontiers seeds
       put Ctxt ({ frontiers := fg' } defs)
       chargeFrontierStats stats
       pure openSet

unknownsOf : {auto c : Ref Ctxt Defs} -> DepDemand -> Term vars -> Core (IntMap ())
unknownsOf demand tm = collectDeps demand (termMetas IntMap.empty tm)

envMetas : IntMap () -> Env Term vs -> IntMap ()
envMetas acc [] = acc
envMetas acc (b :: bs) = envMetas (foldr (flip termMetas) acc b) bs

export
expandDefBodyMetas : Context -> List Int -> Core (IntMap ())
expandDefBodyMetas _ [] = pure IntMap.empty
expandDefBodyMetas gam (did :: dids) = do
  rest <- expandDefBodyMetas gam dids
  Just (PMDef _ _ body) <- lookupDefExact (Resolved did) gam | _ => pure rest
  ms <- walkTree body $ \leaf, tree => case tree of
          STerm _ x => termMetas IntMap.empty <$> leafTerm leaf x
          _ => pure IntMap.empty
  pure (IntMap.mergeLeft ms rest)

unknownsOfConstraints : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                        List Int -> Core (IntMap ())
unknownsOfConstraints cids = do
  ust <- get UST
  defs <- get Ctxt
  let seeds = foldl (addConstr (gamma defs) ust.constraints) emptyNfSeeds cids
  extra <- expandDefBodyMetas (gamma defs) (IntMap.keys seeds.defIds)
  collectDeps WithTypeDeps (IntMap.mergeLeft seeds.metaIds extra)
  where
    addConstr : Context -> IntMap Constraint -> NfSeeds -> Int -> NfSeeds
    addConstr gam store acc cid = case IntMap.lookup cid store of
      Just (MkConstraint _ _ env x y) =>
        let res = Just (\nm => getNameID nm gam) in
        nfSeeds res (nfSeeds res ({ metaIds $= (\m => envMetas m env) } acc) x) y
      Nothing => acc

------------------------------------------------------------------------
-- Cold-Only Unquoted Binder Stack (replaces `ScopeBounds` / `materializeBounds`)
------------------------------------------------------------------------

LazyBinders : Scope -> Type
LazyBinders baseVars = List (FC, Name, Binder (Closure baseVars))

openLazyBinders : {auto c : Ref Ctxt Defs} -> {baseVars : Scope} ->
                  Defs -> Env Term baseVars -> LazyBinders baseVars ->
                  Core (bs : Scope ** (Int, Env Term (bs ++ baseVars)))
openLazyBinders defs env lbs = go 0 env (reverse lbs)
  where
    quoteAt : {0 bs : Scope} -> Int -> Closure baseVars -> Core (Term (bs ++ baseVars))
    quoteAt bdepth cl =
      liftNbE (evalClosureGlued ReturnsReducing defs (toSharedLets cl)
               >>= quoteClearedAtNbE defs env bdepth)

    go : {bs : Scope} -> Int -> Env Term (bs ++ baseVars) -> LazyBinders baseVars ->
         Core (out : Scope ** (Int, Env Term (out ++ baseVars)))
    go bdepth curEnv [] = pure (bs ** (bdepth, curEnv))
    go bdepth curEnv ((_, bx, bcl) :: rest) = do
      btm <- traverse (quoteAt bdepth) bcl
      go {bs = bx :: bs} (bdepth + 1) (extend bx btm curEnv) rest

postpone : {vars : _} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
           FC -> UnifyInfo -> String -> Env Term vars -> NF vars -> NF vars -> Core UnifyResult
postpone loc mode _ env x y = do
  defs <- get Ctxt
  checkDefined defs x
  checkDefined defs y
  constrain <$> addConstraint (MkConstraint loc (atTop mode) env x y)
  where
    checkDefined : Defs -> NF vars -> Core ()
    checkDefined defs (NApp _ (NRef _ n) _) = do
      Just _ <- lookupCtxtExact n (gamma defs) | _ => throw (UndefinedName loc n)
      pure ()
    checkDefined _ _ = pure ()

postponeS : {vars : _} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
            Sides -> FC -> UnifyInfo -> String -> Env Term vars -> NF vars -> NF vars -> Core UnifyResult
postponeS InOrder loc mode s env x y = postpone loc mode s env x y
postponeS Swapped loc mode s env x y = postpone loc (lower mode) s env y x

export
letUsed : FC -> (x : Name) -> Binder (Term vars) -> Term (x :: vars) -> Term vars
letUsed fc x b sc = fromMaybe (Bind fc x b sc) (shrink sc (Drop Refl))

------------------------------------------------------------------------
-- Solution Transparency, Admission Tickets, and Error Formatting
------------------------------------------------------------------------

data SolutionReduction = KeepShared | ReduceInline

solutionReduction : ClosedTerm -> SolutionReduction
solutionReduction tm = maybe KeepShared (const ReduceInline) (peel NatSet.empty tm)
  where
    mutual
      checkPiTy : {0 ws : Scope} -> Int -> NatSet -> PiInfo (Term ws) -> Term ws -> Maybe NatSet
      checkPiTy inner seen (DefImplicit d) ty = inertTerm inner seen d >>= \s => inertTerm inner s ty
      checkPiTy inner seen _ ty = inertTerm inner seen ty

      inertTerms : {0 ws : Scope} -> Int -> NatSet -> List (Term ws) -> Maybe NatSet
      inertTerms _ seen [] = Just seen
      inertTerms inner seen (t :: ts) = inertTerm inner seen t >>= \s => inertTerms inner s ts

      inertTerm : {0 ws : Scope} -> Int -> NatSet -> Term ws -> Maybe NatSet
      inertTerm inner seen (Local _ _ idx) =
        if idx.unIx < inner then Just seen
        else let p = idx.unIx - inner in
             if NatSet.elemInt p seen then Nothing else Just (NatSet.insertInt p seen)
      inertTerm _ seen (Ref {}) = Just seen
      inertTerm _ seen (PrimVal {}) = Just seen
      inertTerm _ seen (TType {}) = Just seen
      inertTerm _ seen (Erased _ Placeholder) = Just seen
      inertTerm inner seen (TDelayed _ _ t) = inertTerm inner seen t
      inertTerm inner seen (Bind _ _ (Pi _ _ p ty) sc) = checkPiTy inner seen p ty >>= \s => inertTerm (inner + 1) s sc
      inertTerm inner seen (Bind _ _ (Lam _ _ p ty) sc) = checkPiTy inner seen p ty >>= \s => inertTerm (inner + 1) s sc
      inertTerm inner seen tm@(App {}) = case getFnArgs tm of
        (Bind {}, _) => Nothing
        (hd, args) => inertTerm inner seen hd >>= \s => inertTerms inner s args
      inertTerm _ _ _ = Nothing

    peel : {0 ws : Scope} -> NatSet -> Term ws -> Maybe NatSet
    peel seen (Bind _ _ (Lam _ _ p ty) sc) = checkPiTy 0 seen p ty >>= \s => peel (NatSet.addNs 1 s) sc
    peel seen tm = case getFnArgs tm of
      (Meta _ _ _ margs, args) => inertTerms 0 seen margs >>= \s => inertTerms 0 s args
      _ => inertTerm 0 seen tm

data SolutionKind = FromHole Nat | FromRevision Nat | FromSearch | FromGuess Nat | FromDelayed Nat

solutionFor : MetaEntry ClosedNF -> Nat -> SolutionKind
solutionFor entry = if isUnsolvedMeta entry then FromHole else FromRevision

rejectPattern : {vars : Scope} -> FC -> Env Term vars -> MetaEntry ClosedNF -> Term vars -> Core ()
rejectPattern fc env entry rhs = case entry.name of
  PV {} => throw (PatternVariableUnifies fc (getLoc rhs) env entry.name rhs)
  _ => pure ()

isGuessKind : SolutionKind -> Bool
isGuessKind FromSearch = True
isGuessKind (FromGuess _) = True
isGuessKind _ = False

isRevisionKind : SolutionKind -> Bool
isRevisionKind (FromRevision _) = True
isRevisionKind _ = False

matchesMetaKind : SolutionKind -> MetaEntry ClosedNF -> Bool
matchesMetaKind (FromHole _) e     = isUnsolvedMeta e && (case e.kind of MetaInfer => True; MetaImplicit => True; _ => False)
matchesMetaKind (FromRevision _) e = not (isUnsolvedMeta e) && (case e.kind of MetaInfer => True; MetaImplicit => True; _ => False)
matchesMetaKind FromSearch e       = isUnsolvedMeta e && (case e.kind of MetaSearch {} => True; _ => False)
matchesMetaKind (FromGuess _) e    = isUnsolvedMeta e && (case e.kind of MetaGuess {} => True; _ => False)
matchesMetaKind (FromDelayed _) e  = isUnsolvedMeta e && (case e.kind of MetaDelayed => True; _ => False)

aliasableMeta : MetaEntry ClosedNF -> Bool
aliasableMeta e = e.invertible && isUnsolvedMeta e && case e.kind of
  MetaInfer     => True
  MetaSearch {} => True
  _             => False

describeError : Error -> String
describeError err =
  maybe "" (\fc => show fc ++ ": ") (getErrorLoc err) ++ body (innermost err)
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

-- Under W3.1b `UndoTrail` (`#556`), `attempt []` saves & unwinds the in-place
-- `MetaStore`/`Context` undo mark as well as `Ctxt` and `UST`.
transact : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} -> Core a -> Core (Either Error a)
transact = attempt []

data Unconverted = Postponed | Refused
data DemandMode = Ordinary | LazyAware
data AdmitResult = Admitted | Rejected String

isPatName : Name -> Bool
isPatName (PV {}) = True
isPatName _ = False

isAdmitted : AdmitResult -> Bool
isAdmitted Admitted = True
isAdmitted (Rejected _) = False

oriented : Sides -> a -> a -> (a, a)
oriented InOrder x y = (x, y)
oriented Swapped x y = (y, x)

------------------------------------------------------------------------
-- W3.3b Fused 1-Pass `PartialRenaming` + `05-pruning` Core Types
------------------------------------------------------------------------

data RenameErr = EscapingVar Lvl | WeakCycle MetaId | StrongCycle MetaId | UnknownDelayErr

-- Mirrors `elaboration-zoo/05-pruning/Unification.hs:20-25` + `smalltt`'s
-- `renLen` cutoff: crossing a binder inside `rhs` (`liftPRen`) does ZERO
-- `IntMap.insert` calls (`x >= renLen` maps to `MkIx (cod - x - 1)` in O(1)).
record PartialRenaming where
  constructor MkPRen
  checkOcc   : Bool
  occSet     : IntMap ()
  underCon   : Bool
  dom        : Lvl
  cod        : Lvl
  renLen     : Lvl
  ren        : IntMap Lvl
  dots       : Bool
  allowPrune : Bool

%inline total
liftPRen : PartialRenaming -> PartialRenaming
liftPRen p = { dom := MkLvl (p.dom.unLvl + 1), cod := MkLvl (p.cod.unLvl + 1) } p

%inline total
liftExplicit : PartialRenaming -> PartialRenaming
liftExplicit p = { dom := MkLvl (p.dom.unLvl + 1)
                 , cod := MkLvl (p.cod.unLvl + 1)
                 , ren $= IntMap.insert p.cod.unLvl p.dom } p

%inline total
skipExplicit : PartialRenaming -> PartialRenaming
skipExplicit p = { cod := MkLvl (p.cod.unLvl + 1) } p

%inline total
lockCutoff : PartialRenaming -> PartialRenaming
lockCutoff p = { renLen := p.cod } p

%inline total
lookupPRenIx : PartialRenaming -> Lvl -> Maybe Ix
lookupPRenIx p x =
  if x.unLvl >= p.renLen.unLvl
     then if x.unLvl < p.cod.unLvl then Just (MkIx (p.cod.unLvl - x.unLvl - 1)) else Nothing
     else lvlToIx p.dom.unLvl <$> IntMap.lookup x.unLvl p.ren

Pruning : Type
Pruning = List Bool

total
keptCount : Pruning -> Nat
keptCount [] = Z
keptCount (True :: ps) = S (keptCount ps)
keptCount (False :: ps) = keptCount ps

%inline total
mergeDeps : IntMap () -> IntMap () -> IntMap ()
mergeDeps a b =
  if IntMap.isEmpty a then b else if IntMap.isEmpty b then a else IntMap.mergeLeft a b

-- Monadic result of `renameNF` carrying renamed term + direct `MetaId` set.
RenameM : Type -> Type
RenameM a = Core (Either RenameErr (a, IntMap ()))

%inline
okR : a -> RenameM a
okR x = pure (Right (x, IntMap.empty))

%inline
okDeps : a -> IntMap () -> RenameM a
okDeps x d = pure (Right (x, d))

%inline
failR : RenameErr -> RenameM a
failR e = pure (Left e)

%inline
mapR : (a -> b) -> RenameM a -> RenameM b
mapR f act = do
  Right (v, d) <- act | Left e => pure (Left e)
  pure (Right (f v, d))

%inline
appR : (a -> b -> c) -> RenameM a -> RenameM b -> RenameM c
appR f ma mb = do
  Right (va, da) <- ma | Left e => pure (Left e)
  Right (vb, db) <- mb | Left e => pure (Left e)
  pure (Right (f va vb, mergeDeps da db))

shortListR : (a -> RenameM b) -> List a -> RenameM (List b)
shortListR _ [] = okR []
shortListR f (x :: xs) = appR (::) (f x) (shortListR f xs)

shortPiR : (a -> RenameM b) -> PiInfo a -> RenameM (PiInfo b)
shortPiR _ Explicit = okR Explicit
shortPiR _ Implicit = okR Implicit
shortPiR _ AutoImplicit = okR AutoImplicit
shortPiR f (DefImplicit t) = mapR DefImplicit (f t)

shortBinderR : (a -> RenameM b) -> Binder a -> RenameM (Binder b)
shortBinderR f (Lam fc c p ty)  = appR (Lam fc c) (shortPiR f p) (f ty)
shortBinderR f (Pi fc c p ty)   = appR (Pi fc c) (shortPiR f p) (f ty)
shortBinderR f (PVar fc c p ty) = appR (PVar fc c) (shortPiR f p) (f ty)
shortBinderR f (Let fc c v ty)  = appR (Let fc c) (f v) (f ty)
shortBinderR f (PLet fc c v ty) = appR (PLet fc c) (f v) (f ty)
shortBinderR f (PVTy fc c ty)   = mapR (PVTy fc c) (f ty)

-- Wrap `arity` lambdas from `Abstracted Scope.empty` (`Quote.idr:212`) around a
-- renamed solution body without copying ambient domain types into the solution.
wrapAbstracted : (dots : Bool) -> Nat -> Abstracted vs ->
                 ({outVars : Scope} -> Env Term outVars ->
                  Core (Maybe (Term outVars, IntMap (), Maybe MetaId))) ->
                 Env Term vs ->
                 Core (Maybe (Term vs, IntMap (), Maybe MetaId))
wrapAbstracted _ Z _ k env = k env
wrapAbstracted dots (S rem) (AbstractsPi bfc x pfc rig pinfo sc) k env = do
  let pinfo' = if dots then pinfo else map stripDots pinfo
      bLam   = Lam pfc rig pinfo' (Erased bfc Placeholder)
  Just (body, deps, alias) <- wrapAbstracted dots rem sc k (bLam :: env)
    | Nothing => pure Nothing
  pure (Just (Bind bfc x bLam body, deps, alias))
wrapAbstracted _ (S _) Unabstracted _ _ = pure Nothing

data SpinePruneStatus = OKRenaming | OKNonRenaming | NeedsPruning

readSpineLocal : {auto c : Ref Ctxt Defs} -> {0 vars : Scope} ->
                 Defs -> Int -> Env Term vars -> Closure vars -> Core (Maybe Lvl)
readSpineLocal defs curLvl env cl = case cl of
  MkClosure o _ EmptyL freeEnv (Local _ (Just False) ix) =>
    let l = outerLvl (envDepthInt freeEnv) o ix in
    pure (if l.unLvl < curLvl then Just l else Nothing)
  _ => do
    v <- evalClosureCleared defs cl
    v' <- case !(holeView defs env cl v) of
            HoleSolution head => pure head
            _ => pure v
    asLocal v'
  where
    asLocal : NF vars -> Core (Maybe Lvl)
    asLocal nf = case !(liftNbE (whnfView defs env nf)) of
      NErased _ (Dotted t) => asLocal t
      NAs _ _ _ p => asLocal p
      NApp _ (NLocal _ lvl _) [] => pure (if lvl.unLvl < curLvl then Just lvl else Nothing)
      _ => pure Nothing

-- `05-pruning/Unification.hs:34-54`: single-pass spine inversion.
-- `dom` increments on EVERY spine slot (even nonlinear duplicates, which are
-- deleted from `ren` and added to `nlvars : NatSet`), so `dom == length sp`.
invertSpine : {auto c : Ref Ctxt Defs} -> {0 vars : Scope} ->
              Defs -> Env Term vars -> (gamma : Lvl) -> List (Closure vars) ->
              Core (Maybe (PartialRenaming, Maybe Pruning))
invertSpine defs env gamma = go 0 IntMap.empty NatSet.empty []
  where
    go : Int -> IntMap Lvl -> NatSet -> List Lvl -> List (Closure vars) ->
         Core (Maybe (PartialRenaming, Maybe Pruning))
    go dom ren nl revLvls [] =
      let lvls   = reverse revLvls
          mPrune = if NatSet.isEmpty nl then Nothing
                   else Just (map (\l => not (NatSet.elemInt l.unLvl nl)) lvls)
      in pure (Just (MkPRen False IntMap.empty False (MkLvl dom) gamma gamma ren False False, mPrune))
    go dom ren nl revLvls (cl :: cls) = do
      Just lvl <- readSpineLocal defs gamma.unLvl env cl | Nothing => pure Nothing
      let x = lvl.unLvl
      if isJust (IntMap.lookup x ren) || NatSet.elemInt x nl
         then go (dom + 1) (IntMap.delete x ren) (NatSet.insertInt x nl) (lvl :: revLvls) cls
         else go (dom + 1) (IntMap.insert x (MkLvl dom) ren) nl (lvl :: revLvls) cls

------------------------------------------------------------------------
-- Mutual Unification + Fused 1-Pass `renameNF` + Boundary QTT Gate
------------------------------------------------------------------------

parameters {auto c : Ref Ctxt Defs} {auto u : Ref UST UState}
  mutual
    -- `05-pruning/Unification.hs:57-64`: remove `False` slots from `mty`,
    -- rejecting any dropped `Rig1` parameter or dependent domain escape.
    pruneTy : Defs -> (dots : Bool) -> Pruning -> ClosedTerm -> Core (Maybe ClosedTerm)
    pruneTy defs dots mask0 mty = do
      nf0 <- liftNbE (nfGlued defs Env.empty mty)
      let pren0 = MkPRen False IntMap.empty False (MkLvl 0) (MkLvl 0) (MkLvl 2147483647) IntMap.empty dots False
      go Env.empty mask0 pren0 nf0
      where
        go : {0 vs : Scope} -> Env Term vs -> Pruning -> PartialRenaming -> NF [] ->
             Core (Maybe (Term vs))
        go outEnv [] pren codNF = do
          Right (tm, _) <- renameNF defs Env.empty outEnv (lockCutoff pren) codNF
            | Left _ => pure Nothing
          pure (Just tm)
        go outEnv (keep :: pr) pren nfCur = do
          w <- liftNbE (whnfView defs Env.empty nfCur)
          case w of
            NBind bfc x (Pi pfc rig pinfo pdom) psc =>
              if keep
                 then do
                   let locked = lockCutoff pren
                   Right (domTm, _) <- renameClosure defs Env.empty outEnv locked (toSharedLets pdom)
                     | Left _ => pure Nothing
                   Right (pinfo', _) <- shortPiR (renameClosure defs Env.empty outEnv locked) pinfo
                     | Left _ => pure Nothing
                   let b'  = Pi pfc rig pinfo' domTm
                       var = freshLevelClosure bfc pren.cod.unLvl Env.empty
                   scNF <- liftNbE (applyScopeGlued ReturnsEvery defs psc var)
                   Just sc' <- go (b' :: outEnv) pr (liftExplicit pren) scNF
                     | Nothing => pure Nothing
                   pure (Just (Bind bfc x b' sc'))
                 else if isLinear rig
                 then pure Nothing
                 else do
                   let var = freshLevelClosure bfc pren.cod.unLvl Env.empty
                   scNF <- liftNbE (applyScopeGlued ReturnsEvery defs psc var)
                   go outEnv pr (skipExplicit pren) scNF
            _ => pure Nothing

    -- `05-pruning/Unification.hs:67-78`: prune `False` arguments from `mid`,
    -- allocating `mid'` in `MetaStore` (`W3.1a`) and committing through `admitAndCommitWith`.
    pruneMeta : Pruning -> MetaId -> Core (Maybe (MetaId, Name))
    pruneMeta mask mid = do
      defs <- get Ctxt
      ust <- get UST
      if isNoSolve mid ust
         then pure Nothing
         else do
           Just entry <- lookupMeta mid | Nothing => pure Nothing
           let True = isAssignableMeta defs.metas mid entry && isUnsolvedMeta entry
                      && (case entry.kind of MetaInfer => True; _ => False)
             | False => pure Nothing
           let dots  = isJust ust.openDots
               arity = length mask
               kKept = keptCount mask
           mtyTerm <- coreLift (materializeMetaType defs.metas mid entry)
           Just prunedTy <- pruneTy defs dots mask mtyTerm | Nothing => pure Nothing
           absTele <- abstractedBy defs arity mtyTerm
           n' <- genMVName (dropNS entry.name)
           mid' <- allocMeta (MkMetaEntry entry.loc n' entry.rig kKept entry.noCycles
                                          False False MetaInfer (Unsolved (MetaTyTerm prunedTy)))
           update UST { holes $= insert mid' (entry.loc, n')
                      , currentHoles $= insert mid' (entry.loc, n')
                      , openDots $= map (mid' ::) }
           Just (solBody, deps, _) <- wrapAbstracted dots arity absTele
             (\_ => pure (Just (Meta entry.loc n' mid' (keptLocals entry.loc (cast arity) 0 mask),
                                IntMap.singleton mid' (), Nothing)))
             Env.empty
             | Nothing => pure Nothing
           Admitted <- admitAndCommitWith entry.loc mid (FromHole arity) solBody (Just deps) Nothing
             | Rejected _ => pure Nothing
           pure (Just (mid', n'))
      where
        keptLocals : {0 vs : Scope} -> FC -> Int -> Int -> Pruning -> List (Term vs)
        keptLocals _ _ _ [] = []
        keptLocals fc d cur (True :: ps)  = mkLocalIx fc (Just False) (lvlToIx d (MkLvl cur)) :: keptLocals fc d (cur + 1) ps
        keptLocals fc d cur (False :: ps) = keptLocals fc d (cur + 1) ps

    -- `05-pruning/Unification.hs:87-109`: rename + in-place prune flexible `NMeta`.
    pruneVFlex : {0 inVars, outVars : Scope} ->
                 Defs -> Env Term inVars -> Env Term outVars -> PartialRenaming ->
                 FC -> Name -> MetaId -> List (Closure inVars) -> List (FC, Closure inVars) ->
                 RenameM (Term outVars)
    pruneVFlex defs inEnv outEnv pren fc mname mid margs extraArgs =
      if pren.checkOcc && isJust (IntMap.lookup mid pren.occSet)
         then failR (if pren.underCon then StrongCycle mid else WeakCycle mid)
         else do
           let flexPren = { underCon := False } pren
           Right (slots, dM, status) <- scanMArgs flexPren NatSet.empty margs
             | Left err => failR err
           Right (extraTms, dE) <- renameStack defs inEnv outEnv flexPren extraArgs
             | Left err => failR err
           case status of
             NeedsPruning =>
               if not pren.allowPrune
                  then failR (EscapingVar (MkLvl (-1)))
                  else do
                    Just (mid', n') <- pruneMeta (map isJust slots) mid
                      | Nothing => failR (EscapingVar (MkLvl (-1)))
                    okDeps (applyStackWithFC (Meta fc n' mid' (mapMaybe id slots)) extraTms)
                           (IntMap.insert mid' () (mergeDeps dM dE))
             _ =>
               okDeps (applyStackWithFC (Meta fc mname mid (mapMaybe id slots)) extraTms)
                      (IntMap.insert mid () (mergeDeps dM dE))
      where
        scanMArgs : PartialRenaming -> NatSet -> List (Closure inVars) ->
                    Core (Either RenameErr (List (Maybe (Term outVars)), IntMap (), SpinePruneStatus))
        scanMArgs _ _ [] = pure (Right ([], IntMap.empty, OKRenaming))
        scanMArgs p seen (cl :: cls) = do
          mLvl <- readSpineLocal defs p.cod.unLvl inEnv cl
          case mLvl of
            Just x =>
              let dup   = NatSet.elemInt x.unLvl seen
                  seen' = NatSet.insertInt x.unLvl seen in
              case lookupPRenIx p x of
                Just ix => do
                  Right (rest, d, st) <- scanMArgs p seen' cls | Left e => pure (Left e)
                  case (dup, st) of
                    (True, NeedsPruning) => pure (Left (EscapingVar x))
                    (True, _)            => pure (Right (Just (mkLocalIx fc (Just False) ix) :: rest, d, OKNonRenaming))
                    (False, _)           => pure (Right (Just (mkLocalIx fc (Just False) ix) :: rest, d, st))
                Nothing =>
                  if dup || not p.allowPrune
                     then pure (Left (EscapingVar x))
                     else do
                       Right (rest, d, st) <- scanMArgs p seen' cls | Left e => pure (Left e)
                       case st of
                         OKNonRenaming => pure (Left (EscapingVar x))
                         _             => pure (Right (Nothing :: rest, d, NeedsPruning))
            Nothing => do
              Right (tm, d1) <- renameClosure defs inEnv outEnv p cl | Left e => pure (Left e)
              Right (rest, d2, st) <- scanMArgs p seen cls | Left e => pure (Left e)
              case st of
                NeedsPruning => pure (Left (EscapingVar (MkLvl (-1))))
                _            => pure (Right (Just tm :: rest, mergeDeps d1 d2, OKNonRenaming))

    renameClosure : {0 inVars, outVars : Scope} ->
                    Defs -> Env Term inVars -> Env Term outVars -> PartialRenaming ->
                    Closure inVars -> RenameM (Term outVars)
    renameClosure defs inEnv outEnv pren (MkSharedClosure var _) =
      renameClosure defs inEnv outEnv pren var
    renameClosure _ _ _ pren (MkClosure o _ EmptyL freeEnv (Local fc r@(Just False) ix)) =
      let lvl = outerLvl (envDepthInt freeEnv) o ix in
      maybe (failR (EscapingVar lvl)) (\outIx => okR (mkLocalIx fc r outIx)) (lookupPRenIx pren lvl)
    renameClosure defs inEnv outEnv pren cl = do
      v <- liftNbE (evalClosureGlued ReturnsReducing defs cl)
      renameNF defs inEnv outEnv pren v

    renameStack : {0 inVars, outVars : Scope} ->
                  Defs -> Env Term inVars -> Env Term outVars -> PartialRenaming ->
                  List (FC, Closure inVars) -> RenameM (List (FC, Term outVars))
    renameStack _ _ _ _ [] = okR []
    renameStack defs inEnv outEnv pren ((afc, cl) :: rest) =
      appR (\t, ts => (afc, t) :: ts)
           (renameClosure defs inEnv outEnv pren cl)
           (renameStack defs inEnv outEnv pren rest)

    -- Optimistic `VGlue` renaming (`smalltt` `rigidQuote`/`flexQuote` + `Quote.idr:86-99`):
    -- first unfold `alwaysReduce` / `transparent` steps (`ReturnsReducing`); if still
    -- glued, try renaming the compact neutral spine inside `attempt []` and force
    -- `ReturnsEvery` (`forceAll`) ONLY when an argument hits `EscapingVar` or a cycle!
    renameNeutralGlue : {0 inVars, outVars : Scope} ->
                        Defs -> Env Term inVars -> Env Term outVars -> PartialRenaming ->
                        FC -> UnfoldHead inVars -> List (FC, Closure inVars) -> RenameM (Term outVars)
    renameNeutralGlue defs inEnv outEnv pren fc (UHTopVar n) stk =
      mapR (applyStackWithFC (Ref fc Func n))
           (renameStack defs inEnv outEnv ({ underCon := False } pren) stk)
    renameNeutralGlue defs inEnv outEnv pren fc (UHSolved mname mid margs) stk =
      if pren.checkOcc && isJust (IntMap.lookup mid pren.occSet)
         then failR (if pren.underCon then StrongCycle mid else WeakCycle mid)
         else do
           let argP = { underCon := False } pren
           Right (tm, d) <- appR (\ms, ss => applyStackWithFC (Meta fc mname mid ms) ss)
                                 (shortListR (renameClosure defs inEnv outEnv argP) margs)
                                 (renameStack defs inEnv outEnv argP stk)
             | Left err => failR err
           okDeps tm (IntMap.insert mid () d)

    renameVGlue : {0 inVars, outVars : Scope} ->
                  Defs -> Env Term inVars -> Env Term outVars -> PartialRenaming ->
                  FC -> UnfoldHead inVars -> List (FC, Closure inVars) ->
                  IORef (GlueCache inVars) -> RenameM (Term outVars)
    renameVGlue defs inEnv outEnv pren fc hd stk cell = do
      let vg = VGlue fc hd stk cell
      case !(liftNbE (forceStep defs defaultOpts ReturnsReducing inEnv vg)) of
        Just stepped => renameNF defs inEnv outEnv pren stepped
        Nothing => do
          tried <- attempt [] (renameNeutralGlue defs inEnv outEnv pren fc hd stk)
          case tried of
            Right (Right (tm, deps))     => okDeps tm deps
            Right (Left UnknownDelayErr) => failR UnknownDelayErr
            _ => do
              forced <- liftNbE (forceAll defs defaultOpts ReturnsEvery inEnv vg)
              case forced of
                VGlue fc' hd' stk' _ => renameNeutralGlue defs inEnv outEnv pren fc' hd' stk'
                other                => renameNF defs inEnv outEnv pren other

    renameScope : {0 x : Name} -> {0 inVars, outVars : Scope} ->
                  Defs -> Env Term inVars -> Env Term (x :: outVars) -> PartialRenaming ->
                  ScopeClosure inVars -> Closure inVars -> RenameM (Term (x :: outVars))
    renameScope defs inEnv outEnv pren (Sharing val sc) var =
      renameScope defs inEnv outEnv pren sc (MkSharedClosure var val)
    renameScope defs inEnv outEnv pren (Evaluating o ev env' locs sc []) var =
      renameClosure defs inEnv outEnv pren (mkClosure o ev (ConsL var locs) env' sc)
    renameScope defs inEnv outEnv pren sc var = do
      nfSc <- liftNbE (applyScopeGlued ReturnsReducing defs sc var)
      renameNF defs inEnv outEnv pren nfSc

    -- Single-pass fused `NF -> Term` renamer (`05-pruning/Unification.hs:118-129`).
    renameNF : {0 inVars, outVars : Scope} ->
               Defs -> Env Term inVars -> Env Term outVars -> PartialRenaming ->
               NF inVars -> RenameM (Term outVars)
    renameNF defs inEnv outEnv pren (VGlue fc hd stk cell) =
      renameVGlue defs inEnv outEnv pren fc hd stk cell
    renameNF defs inEnv outEnv pren nf0 = case !(liftNbE (forceNone defs nf0)) of
      VGlue fc hd stk cell => renameVGlue defs inEnv outEnv pren fc hd stk cell
      NErased fc Placeholder => okR (Erased fc Placeholder)
      NErased fc Impossible  => okR (Erased fc Impossible)
      NErased fc (Dotted inner) =>
        if pren.dots then mapR (Erased fc . Dotted) (renameNF defs inEnv outEnv pren inner)
                     else renameNF defs inEnv outEnv pren inner
      NPrimVal fc c => okR (PrimVal fc c)
      NType fc u    => okR (TType fc u)
      NAs fc side a pat =>
        appR (As fc side) (renameNF defs inEnv outEnv pren a) (renameNF defs inEnv outEnv pren pat)
      NDelayed _ LUnknown _ => failR UnknownDelayErr
      NDelayed fc r arg =>
        mapR (TDelayed fc r) (renameNF defs inEnv outEnv ({ underCon := True } pren) arg)
      NDelay fc r ty tm =>
        let conP = { underCon := True } pren in
        appR (TDelay fc r)
             (renameClosure defs inEnv outEnv conP (toHolesOnly ty))
             (renameClosure defs inEnv outEnv conP (toHolesOnly tm))
      NForce fc r tm stk => do
        let flexP = { underCon := False } pren
        tmF <- liftNbE (forceNone defs tm)
        case tmF of
          NDelay _ _ _ a =>
            appR applyStackWithFC (renameClosure defs inEnv outEnv flexP a)
                                  (renameStack defs inEnv outEnv flexP stk)
          _ =>
            appR (\t, s => applyStackWithFC (TForce fc r t) s)
                 (renameNF defs inEnv outEnv flexP tmF)
                 (renameStack defs inEnv outEnv flexP stk)
      NDCon fc n tag ar args => case literalIn args of
        Just (m, i) => okR (natTerm fc m i)
        Nothing =>
          mapR (applyStackWithFC (Ref fc (DataCon tag ar) n))
               (renameStack defs inEnv outEnv ({ underCon := True } pren) args)
      NTCon fc n ar args =>
        mapR (applyStackWithFC (Ref fc (TyCon ar) n))
             (renameStack defs inEnv outEnv ({ underCon := True } pren) args)
      NApp fc (NMeta mname mid margs) extraArgs =>
        pruneVFlex defs inEnv outEnv pren fc mname mid margs extraArgs
      NApp fc (NLocal mrig lvl _) args =>
        case lookupPRenIx pren lvl of
          Nothing => failR (EscapingVar lvl)
          Just outIx =>
            mapR (applyStackWithFC (mkLocalIx fc mrig outIx))
                 (renameStack defs inEnv outEnv ({ underCon := False } pren) args)
      NApp fc (NRef rk n) args =>
        mapR (applyStackWithFC (Ref fc (nameTypeOf rk) n))
             (renameStack defs inEnv outEnv ({ underCon := False } pren) args)
      NBind fc x b sc => do
        let bPren = case b of Pi {} => { underCon := True } pren; _ => pren
            quoteSlot = \cl => case b of
                          Let {}  => renameClosure defs inEnv outEnv bPren cl
                          PLet {} => renameClosure defs inEnv outEnv bPren cl
                          _       => renameClosure defs inEnv outEnv bPren (toSharedLets cl)
        Right (b', dB) <- shortBinderR quoteSlot b | Left err => failR err
        let var = freshLevelClosure fc pren.cod.unLvl inEnv
        Right (sc', dSc) <- renameScope {x} defs inEnv (b' :: outEnv) (liftPRen bPren) sc var
          | Left err => failR err
        okDeps (Bind fc x b' sc') (mergeDeps dB dSc)

    ------------------------------------------------------------------------
    -- Cold LazyBinder Postpone / Error Helpers & Invertible Meta Apps
    ------------------------------------------------------------------------

    postponeL : {vars : Scope} -> LazyBinders vars -> Sides -> FC -> UnifyInfo ->
                String -> Env Term vars -> NF vars -> NF vars -> Core UnifyResult
    postponeL [] sides loc mode logstr env x y = postponeS sides loc mode logstr env x y
    postponeL lbs sides loc mode logstr env x y = do
      defs <- get Ctxt
      (bs ** (bdepth, env')) <- openLazyBinders defs env lbs
      tmx <- liftNbE (quoteClearedAtNbE {bound = bs} defs env bdepth x)
      tmy <- liftNbE (quoteClearedAtNbE {bound = bs} defs env bdepth y)
      postponeS sides loc mode logstr env' !(nf defs env' tmx) !(nf defs env' tmy)

    convertErrorL : {vars : Scope} -> LazyBinders vars -> Sides -> FC -> Env Term vars ->
                    NF vars -> NF vars -> Core a
    convertErrorL [] sides loc env x y = convertErrorS sides loc env x y
    convertErrorL lbs sides loc env x y = do
      defs <- get Ctxt
      (bs ** (bdepth, env')) <- openLazyBinders defs env lbs
      tmx <- liftNbE (quoteClearedAtNbE {bound = bs} defs env bdepth x)
      tmy <- liftNbE (quoteClearedAtNbE {bound = bs} defs env bdepth y)
      let (l, r) = oriented sides tmx tmy
      throw (CantConvert loc (gamma defs) env' l r)

    unifyArgsL : {vars : Scope} -> LazyBinders vars -> Int -> UnifyInfo -> FC -> Env Term vars ->
                 List (Closure vars) -> List (Closure vars) -> Core UnifyResult
    unifyArgsL _ _ _ _ _ [] [] = pure success
    unifyArgsL lbs lvl mode loc env (cx :: cxs) (cy :: cys) = do
      cs <- unifyArgsL lbs lvl mode loc env cxs cys
      res <- unifyClosureL lbs lvl (lower mode) loc env cx cy
      union res cs
    unifyArgsL _ _ _ loc _ _ _ = ufail loc ""

    unifyIfEqL : {vars : _} -> LazyBinders vars -> Int -> Unconverted -> FC -> UnifyInfo ->
                 Env Term vars -> NF vars -> NF vars -> Core UnifyResult
    unifyIfEqL lbs lvl otherwise loc mode env x y = do
      False <- fastConvert !(get Ctxt) lvl env x y | True => pure success
      case otherwise of
        Postponed => postponeL lbs InOrder loc mode "Postponing unifyIfEq" env x y
        Refused   => convertErrorL lbs InOrder loc env x y

    convertOrPostpone : {vars : Scope} -> LazyBinders vars -> Int -> Sides -> UnifyInfo -> FC ->
                        Env Term vars -> NF vars -> NF vars -> Core UnifyResult
    convertOrPostpone lbs lvl sides mode loc env x1 x2 = do
      let (l, r) = oriented sides x1 x2
      if !(fastConvert !(get Ctxt) lvl env l r)
         then pure success
         else postponeL lbs sides loc mode "Postponing constraint" env x1 x2

    unifyInvertible : {vars : Scope} -> LazyBinders vars -> Int -> Sides -> UnifyInfo ->
                      FC -> Env Term vars -> Name -> MetaId ->
                      List (Closure vars) -> List (Closure vars) ->
                      NF vars -> List (Closure vars) ->
                      (List (FC, Closure vars) -> NF vars) -> List (FC, Closure vars) ->
                      Core UnifyResult
    unifyInvertible lbs lvl sides mode fc env mname mref margs margs' headTy held con args' = do
      defs <- get Ctxt
      Just entry <- lookupMeta mref | Nothing => ufail fc ("No such metavariable " ++ show mname)
      vty <- coreLift (materializeMetaType defs.metas mref entry)
      h :: hs <- pure (reverse margs') | [] => later
      (_, f) :: fs <- pure (reverse args') | [] => later
      Just v <- lastDomain defs !(nfClosed defs env vty) (margs ++ margs') | Nothing => later
      Just n <- lastDomain defs headTy (held ++ map snd args') | Nothing => later
      recover []
        (do tys <- unifyNFL lbs lvl mode fc env v n
            case (constraints tys, con []) of
              (Just _, NTCon {}) => later
              (Just _, NDCon {}) => later
              _ => do
                let (ah, af) = oriented sides h f
                let (hx, hy) = oriented sides (NApp fc (NMeta mname mref margs) (reverse $ map (EmptyFC,) hs))
                                              (con (reverse fs))
                args <- unifyClosureL lbs lvl mode fc env ah af
                heads <- unifyNFL lbs lvl mode fc env hx hy
                whenJust (constraints tys) $ \cs => do
                  (bs ** (bdepth, env')) <- openLazyBinders defs env lbs
                  hv <- evalClosure defs h
                  htm <- liftNbE (quoteClearedAtNbE {bound = bs} defs env bdepth hv)
                  ntm <- liftNbE (quoteClearedAtNbE {bound = bs} defs env bdepth n)
                  ignore $ newConstant fc erased env' htm ntm cs
                union args heads)
        (\_ => later)
      where
        lastDomain : Defs -> NF vars -> List (Closure vars) -> Core (Maybe (NF vars))
        lastDomain d ty0 cls = case (cls, !(liftNbE (whnfView d env ty0))) of
          ([_], NBind _ _ (Pi _ _ _ ty) _) => Just <$> evalClosure d ty
          (a :: as, NBind _ _ (Pi {}) sc)  => lastDomain d !(applyScope d sc a) as
          _ => pure Nothing

        later : Core UnifyResult
        later = postponeL lbs sides fc mode "Postponing hole application" env
                  (NApp fc (NMeta mname mref margs) (map (EmptyFC,) margs')) (con args')

    unifyHoleApp : {vars : Scope} -> LazyBinders vars -> Int -> Sides -> UnifyInfo ->
                   FC -> Env Term vars -> Name -> MetaId ->
                   List (Closure vars) -> List (Closure vars) -> NF vars ->
                   Core UnifyResult
    unifyHoleApp lbs lvl sides mode loc env mname mref margs margs' tm0 = do
      defs <- get Ctxt
      case !(liftNbE (whnfView defs env tm0)) of
        NTCon nfc n a args'     => invertCon defs nfc n (NTCon nfc n a) args'
        NDCon nfc n t a args'   => invertCon defs nfc n (NDCon nfc n t a) args'
        NApp nfc hd@(NLocal _ x _) args' =>
          let baseD = envDepthInt env in
          if x.unLvl < baseD
             then case getBinderTailAt (lvlToIx baseD x) env of
                    Just (MkBinderTail same shift b _) => do
                      ty <- nfTail defs same shift.sizeInt env (binderType b)
                      tryInvert ty [] (NApp nfc hd) args'
                    Nothing => postponeApp
             else postponeApp
        NApp nfc hd@(NMeta n i margs2) args2' => do
          Just mentry <- lookupMeta i | Nothing => throw (UndefinedName nfc n)
          if isPatName n || (isAssignableMeta defs.metas i mentry && mentry.invertible)
             then do
               mty <- coreLift (materializeMetaType defs.metas i mentry)
               tryInvert !(nfClosed defs env mty) margs2 (NApp nfc hd) args2'
             else postponeApp
        _ => postponeApp
      where
        postponeApp : Core UnifyResult
        postponeApp = postponeL lbs sides loc mode "Postponing hole application" env
                        (NApp loc (NMeta mname mref margs) (map (EmptyFC,) margs')) tm0

        tryInvert : NF vars -> List (Closure vars) ->
                    (List (FC, Closure vars) -> NF vars) -> List (FC, Closure vars) ->
                    Core UnifyResult
        tryInvert ty held con args' =
          recover [] (unifyInvertible lbs lvl sides (lower mode) loc env mname mref margs margs' ty held con args')
                     (\_ => postponeApp)

        invertCon : Defs -> FC -> Name -> (List (FC, Closure vars) -> NF vars) ->
                    List (FC, Closure vars) -> Core UnifyResult
        invertCon defs nfc n con args' = do
          Just ty <- lookupTyExact n (gamma defs) | Nothing => throw (UndefinedName nfc n)
          unifyInvertible lbs lvl sides (lower mode) loc env mname mref margs margs'
                          !(nfClosed defs env ty) [] con args'

    ------------------------------------------------------------------------
    -- 1-Pass `solveWithPRen`, `unifyHole`, `intersectHoles`, `flexFlexHoles`
    ------------------------------------------------------------------------

    trySolvePatternHole : {vars : Scope} -> LazyBinders vars -> Int -> Sides -> UnifyInfo ->
                          FC -> Env Term vars -> FC -> Name -> MetaId -> MetaEntry ClosedNF ->
                          List (Closure vars) -> List (Closure vars) -> NF vars ->
                          Core (Maybe UnifyResult)
    trySolvePatternHole lbs lvl sides mode loc env mfc mname mref entry margs margs' tmnf = do
      defs <- get Ctxt
      let fullArgs = if isNil margs' then margs else margs ++ margs'
      Just (pren0, mNL) <- invertSpine defs env (MkLvl lvl) fullArgs | Nothing => pure Nothing
      ust0 <- get UST
      let postMsg = \msg => postponeL lbs sides loc mode msg env
                              (NApp mfc (NMeta mname mref margs) (map (EmptyFC,) margs')) tmnf
      if isNoSolve mref ust0
         then Just <$> (if umode mode == InLHS then pure success else postMsg "Metavariable is in noSolve")
         else do
           let dots  = isJust ust0.openDots
               arity = cast pren0.dom.unLvl
               num   = length margs
           mtyTerm <- coreLift (materializeMetaType defs.metas mref entry)
           okNL <- maybe (pure True) (\nl => isJust <$> pruneTy defs dots nl mtyTerm) mNL
           if not okNL
              then pure Nothing
              else do
                absTele <- abstractedBy defs arity mtyTerm
                let (revClose, cycSteps) = revDirectClosure defs.frontiers mref
                when (cycSteps > 0) $ countWork { cycleBackWalks $= (+ cycSteps) }
                let pren = { checkOcc := True
                           , occSet := IntMap.insert mref () revClose
                           , underCon := False
                           , dots := dots
                           , allowPrune := (umode mode == InTerm) } pren0
                mSol <- wrapAbstracted dots arity absTele
                  (\outEnv => do
                    res <- renameNF defs env outEnv pren tmnf
                    case res of
                      Left (StrongCycle _) => do
                        (bs ** (bdepth, env')) <- openLazyBinders defs env lbs
                        badTm <- liftNbE (quoteClearedAtNbE {bound = bs} defs env bdepth tmnf)
                        throw (CyclicMeta loc env' mname badTm)
                      Left _ => pure Nothing
                      Right (tm, deps) => do
                        rejectPattern mfc outEnv entry tm
                        let alias = case (arity == num, getFn tm) of
                                      (True, Meta _ _ v _) => Just v
                                      _ => Nothing
                        pure (Just (tm, deps, alias)))
                  Env.empty
                case mSol of
                  Nothing => pure Nothing
                  Just (solClosed, deps, aliasCand) =>
                    if isNoSolve mref !(get UST) && umode mode == InLHS
                       then pure (Just success)
                       else do
                         Admitted <- admitAndCommitWith mfc mref (solutionFor entry (min num entry.ambient))
                                                        solClosed (Just deps) aliasCand
                           | Rejected _ => pure Nothing
                         pure (Just solvedHole)

    unifyHole : {vars : Scope} -> LazyBinders vars -> Int -> Sides -> UnifyInfo ->
                FC -> Env Term vars -> FC -> Name -> MetaId ->
                List (Closure vars) -> List (Closure vars) -> NF vars ->
                Core UnifyResult
    unifyHole lbs _ sides mode loc env mfc mname mref margs margs' tmnf@(NDelayed _ LUnknown _) =
      postponeL lbs sides loc mode "Unknown delay" env
        (NApp mfc (NMeta mname mref margs) (map (EmptyFC,) margs')) tmnf
    unifyHole lbs lvl sides mode loc env mfc mname mref margs margs' tmnf = do
      defs <- get Ctxt
      Just entry <- lookupMeta mref | Nothing => postponePatVar
      let True = isAssignableMeta defs.metas mref entry && isUnsolvedMeta entry
        | False => postponePatVar
      case !(trySolvePatternHole lbs lvl sides mode loc env mfc mname mref entry margs margs' tmnf) of
        Just res => pure res
        Nothing  =>
          if entry.invertible
             then unifyHoleApp lbs lvl sides mode loc env mname mref margs margs' tmnf
             else postponePatVar
      where
        postponePatVar : Core UnifyResult
        postponePatVar = do
          let x = NApp mfc (NMeta mname mref margs) (map (EmptyFC,) margs')
          if !(fastConvert !(get Ctxt) lvl env x tmnf)
             then pure success
             else postponeL lbs sides loc mode "Not in pattern fragment" env x tmnf

    -- `05-pruning/Unification.hs:198-213`: same-meta intersection (`?m sp =? ?m sp'`).
    intersectHoles : {vars : Scope} -> LazyBinders vars -> Int -> UnifyInfo -> FC -> Env Term vars ->
                     FC -> Name -> MetaId -> MetaEntry ClosedNF ->
                     List (Closure vars) -> List (FC, Closure vars) ->
                     FC -> List (Closure vars) -> List (FC, Closure vars) ->
                     Core UnifyResult
    intersectHoles lbs lvl mode loc env xfc mname mid entry xargs xargs' yfc yargs yargs' =
      if isNil xargs' && isNil yargs' && umode mode == InTerm
         && (case entry.kind of MetaInfer => True; _ => False)
         then do
           defs <- get Ctxt
           case !(buildMask defs xargs yargs) of
             Just mask =>
               if all id mask then pure success
               else maybe fallback (const (pure solvedHole)) !(pruneMeta mask mid)
             Nothing => fallback
         else fallback
      where
        buildMask : Defs -> List (Closure vars) -> List (Closure vars) -> Core (Maybe Pruning)
        buildMask _ [] [] = pure (Just [])
        buildMask d (c1 :: cs1) (c2 :: cs2) = do
          Just l1 <- readSpineLocal d lvl env c1 | Nothing => pure Nothing
          Just l2 <- readSpineLocal d lvl env c2 | Nothing => pure Nothing
          map ((l1.unLvl == l2.unLvl) ::) <$> buildMask d cs1 cs2
        buildMask _ _ _ = pure Nothing

        fallback : Core UnifyResult
        fallback =
          if entry.invertible || umode mode == InSearch
             then unifyArgsL lbs lvl mode loc env (xargs ++ map snd xargs') (yargs ++ map snd yargs')
             else convertOrPostpone lbs lvl InOrder mode loc env
                    (NApp xfc (NMeta mname mid xargs) xargs')
                    (NApp yfc (NMeta mname mid yargs) yargs')

    -- `05-pruning/Unification.hs:180-191`: flex-flex unification (`?m sp =? ?m' sp'`),
    -- trying the longer spine first with speculative rollback fallback.
    flexFlexHoles : {vars : Scope} -> LazyBinders vars -> Int -> UnifyInfo -> FC -> Env Term vars ->
                    FC -> Name -> MetaId -> List (Closure vars) -> List (FC, Closure vars) ->
                    FC -> Name -> MetaId -> List (Closure vars) -> List (FC, Closure vars) ->
                    Core UnifyResult
    flexFlexHoles lbs lvl mode loc env xfc xn xi xargs xargs' yfc yn yi yargs yargs' = do
      defs <- get Ctxt
      ust <- get UST
      mxe <- lookupMeta xi
      mye <- lookupMeta yi
      let xFree = maybe False (\e => isAssignableMeta defs.metas xi e && isUnsolvedMeta e) mxe
                  && not (isNoSolve xi ust) && not (isPatName xn)
          yFree = maybe False (\e => isAssignableMeta defs.metas yi e && isUnsolvedMeta e) mye
                  && not (isNoSolve yi ust) && not (isPatName yn)
          xTerm = NApp xfc (NMeta xn xi xargs) xargs'
          yTerm = NApp yfc (NMeta yn yi yargs) yargs'
          xSp'  = map snd xargs'
          ySp'  = map snd yargs'
      if umode mode == InMatch
         then unifyHole lbs lvl InOrder mode loc env xfc xn xi xargs xSp' yTerm
         else if xFree && (not yFree || length xargs + length xargs' >= length yargs + length yargs')
         then tryOrient InOrder xfc xn xi mxe xargs xSp' yTerm
                        Swapped yfc yn yi yargs ySp' xTerm yFree
         else if yFree
         then tryOrient Swapped yfc yn yi mye yargs ySp' xTerm
                        InOrder xfc xn xi xargs xSp' yTerm xFree
         else convertOrPostpone lbs lvl InOrder mode loc env xTerm yTerm
      where
        tryOrient : Sides -> FC -> Name -> MetaId -> Maybe (MetaEntry ClosedNF) ->
                    List (Closure vars) -> List (Closure vars) -> NF vars ->
                    Sides -> FC -> Name -> MetaId ->
                    List (Closure vars) -> List (Closure vars) -> NF vars ->
                    Bool -> Core UnifyResult
        tryOrient s1 f1 n1 i1 (Just e1) a1 a1' r1 s2 f2 n2 i2 a2 a2' r2 ok2 = do
          Gave mRes1 mom1 <- speculate [] (trySolvePatternHole lbs lvl s1 mode loc env f1 n1 i1 e1 a1 a1' r1)
            | Threw err => throw err
          case mRes1 of
            Just res1 => adopt [] mom1 *> pure res1
            Nothing   => if ok2 then unifyHole lbs lvl s2 mode loc env f2 n2 i2 a2 a2' r2
                                else unifyHole lbs lvl s1 mode loc env f1 n1 i1 a1 a1' r1
        tryOrient s1 f1 n1 i1 Nothing a1 a1' r1 _ _ _ _ _ _ _ _ =
          unifyHole lbs lvl s1 mode loc env f1 n1 i1 a1 a1' r1

    ------------------------------------------------------------------------
    -- Structural NF Unification (Unboxed `Int` `lvl`, Zero `ScopeBounds`)
    ------------------------------------------------------------------------

    isCanonical : NF vs -> Bool
    isCanonical (NBind {}) = True
    isCanonical (NDCon {}) = True
    isCanonical (NTCon {}) = True
    isCanonical (NPrimVal {}) = True
    isCanonical (NType {}) = True
    isCanonical _ = False

    isMetaApp : NF vs -> Bool
    isMetaApp (NApp _ (NMeta {}) _) = True
    isMetaApp _ = False

    unifyAppL : {vars : Scope} -> LazyBinders vars -> Int -> Sides -> UnifyInfo ->
                FC -> Env Term vars -> FC -> NHead vars -> List (FC, Closure vars) ->
                NF vars -> Core UnifyResult
    unifyAppL lbs lvl sides mode loc env fc (NMeta n i margs) args tm =
      unifyHole lbs lvl sides mode loc env fc n i margs (map snd args) tm
    unifyAppL lbs lvl sides mode loc env fc hd args (NApp mfc (NMeta n i margs) margs') =
      unifyHole lbs lvl sides mode loc env mfc n i margs (map snd margs') (NApp fc hd args)
    unifyAppL lbs lvl sides mode loc env fc hd args (NErased _ (Dotted t)) =
      unifyAppL lbs lvl sides mode loc env fc hd args t
    unifyAppL lbs lvl sides mode loc env fc (NRef nt n) args tm =
      let (l, r) = oriented sides (NApp fc (NRef nt n) args) tm in
      unifyIfEqL lbs lvl Postponed loc mode env l r
    unifyAppL lbs lvl sides mode loc env fc hd args tm =
      let app = NApp fc hd args in
      case hd of
        NLocal {} => if isCanonical tm then convertErrorL lbs sides loc env app tm
                                       else convertOrPostpone lbs lvl sides mode loc env app tm
        _ => convertOrPostpone lbs lvl sides mode loc env app tm

    localRigidity : Int -> Env Term vars -> Lvl -> Rigidity
    localRigidity baseD env x =
      if x.unLvl >= baseD then Rigid else rigidityAt (MkVar (lvlToIx baseD x)) env

    unifyBothAppsL : {vars : Scope} -> LazyBinders vars -> Int -> UnifyInfo -> FC -> Env Term vars ->
                     FC -> NHead vars -> List (FC, Closure vars) ->
                     FC -> NHead vars -> List (FC, Closure vars) -> Core UnifyResult
    unifyBothAppsL lbs _ _ loc env xfc (NLocal xr x xp) [] yfc (NLocal yr y yp) [] =
      if x.unLvl == y.unLvl then pure success
      else convertErrorL lbs InOrder loc env (NApp xfc (NLocal xr x xp) []) (NApp yfc (NLocal yr y yp) [])
    unifyBothAppsL lbs lvl mode@(MkUnifyInfo _ InTerm) loc env xfc (NLocal xr x xp) xargs yfc (NLocal yr y yp) yargs =
      if x.unLvl == y.unLvl
         then unifyArgsL lbs lvl mode loc env (map snd xargs) (map snd yargs)
         else let baseD = envDepthInt env in
              case (localRigidity baseD env x, localRigidity baseD env y) of
                (Rigid, Rigid) =>
                  convertErrorL lbs InOrder loc env (NApp xfc (NLocal xr x xp) xargs) (NApp yfc (NLocal yr y yp) yargs)
                _ => postponeL lbs InOrder loc mode "Postponing local app" env
                       (NApp xfc (NLocal xr x xp) xargs) (NApp yfc (NLocal yr y yp) yargs)
    unifyBothAppsL lbs lvl mode loc env xfc (NLocal xr x xp) xargs yfc (NLocal yr y yp) yargs =
      unifyIfEqL lbs lvl Postponed loc mode env (NApp xfc (NLocal xr x xp) xargs) (NApp yfc (NLocal yr y yp) yargs)
    unifyBothAppsL lbs lvl mode loc env xfc (NMeta xn xi xargs) xargs' yfc (NMeta yn yi yargs) yargs' =
      if xi == yi
         then do
           defs <- get Ctxt
           Just entry <- lookupMeta xi | Nothing => throw (UndefinedName loc xn)
           if isAssignableMeta defs.metas xi entry && isUnsolvedMeta entry
              then intersectHoles lbs lvl mode loc env xfc xn xi entry xargs xargs' yfc yargs yargs'
              else convertOrPostpone lbs lvl InOrder mode loc env
                     (NApp xfc (NMeta xn xi xargs) xargs') (NApp yfc (NMeta yn yi yargs) yargs')
         else flexFlexHoles lbs lvl mode loc env xfc xn xi xargs xargs' yfc yn yi yargs yargs'
    unifyBothAppsL lbs lvl mode loc env xfc (NMeta xn xi xargs) xargs' yfc fy yargs' =
      unifyAppL lbs lvl InOrder mode loc env xfc (NMeta xn xi xargs) xargs' (NApp yfc fy yargs')
    unifyBothAppsL lbs lvl mode loc env xfc fx xargs' yfc (NMeta yn yi yargs) yargs' =
      if umode mode /= InMatch
         then unifyAppL lbs lvl Swapped mode loc env xfc (NMeta yn yi yargs) yargs' (NApp xfc fx xargs')
         else unifyAppL lbs lvl InOrder mode loc env xfc fx xargs' (NApp yfc (NMeta yn yi yargs) yargs')
    unifyBothAppsL lbs lvl mode loc env xfc fx@(NRef xt hdx) xargs yfc fy@(NRef _ hdy) yargs =
      if (umode mode == InSearch || umode mode == InMatch) && hdx == hdy
         then do
           let byArgs = unifyArgsL lbs lvl mode loc env (map snd xargs) (map snd yargs)
           Just _ <- pure (bothLocal !(get Ctxt) hdx hdx) | Nothing => byArgs
           recover [] byArgs $ \err =>
             if !(fastConvert !(get Ctxt) lvl env (NApp xfc fx xargs) (NApp yfc (NRef xt hdx) yargs))
                then pure success else throw err
         else unifyAppL lbs lvl InOrder mode loc env xfc fx xargs (NApp yfc fy yargs)
    unifyBothAppsL lbs lvl mode loc env xfc fx ax yfc fy ay =
      unifyAppL lbs lvl InOrder mode loc env xfc fx ax (NApp yfc fy ay)

    unifyBothBindersL : {vars : Scope} -> LazyBinders vars -> Int -> UnifyInfo -> FC -> Env Term vars ->
                        FC -> Name -> Binder (Closure vars) -> ScopeClosure vars ->
                        FC -> Name -> Binder (Closure vars) -> ScopeClosure vars -> Core UnifyResult
    unifyBothBindersL lbs lvl mode loc env xfc x bx scx yfc y by scy = case (bx, by) of
      (Pi _ cx ix tx, Pi fcy cy iy ty) => do
        Just ci <- checkHeader cx ix cy iy | Nothing => err
        ct <- unifyClosureL lbs lvl (lower mode) loc env tx ty
        defs <- get Ctxt
        let arg = freshLevelClosure loc lvl env
        case constraints ct of
          Nothing => do
            tscx <- applyScope defs scx arg
            tscy <- applyScope defs scy arg
            cs <- unifyNFL ((xfc, x, bx) :: lbs) (lvl + 1) (lower mode) loc env tscx tscy
            union ci !(union ct cs)
          Just cs => do
            (bs ** (bdepth, env')) <- openLazyBinders defs env lbs
            txNF <- liftNbE (evalClosureGlued ReturnsReducing defs tx)
            tyNF <- liftNbE (evalClosureGlued ReturnsReducing defs ty)
            txtm <- stripDots <$> liftNbE (quoteClearedAtNbE {bound = bs} defs env bdepth txNF)
            tytm <- stripDots <$> liftNbE (quoteClearedAtNbE {bound = bs} defs env bdepth tyNF)
            c <- newConstant loc erased env'
                   (Bind xfc x (Lam fcy cy Explicit txtm) (mkLocalIx xfc Nothing (MkIx 0)))
                   (Bind xfc x (Pi fcy cy Explicit txtm) (weaken tytm)) cs
            let env'' = extend x (Pi fcy cy Explicit txtm) env'
            tscx <- applyScope defs scx arg
            xn <- genVarName (known Kx)
            tscy <- applyScope defs scy (toClosure defaultOpts env (Ref loc Bound xn))
            tmx <- liftNbE (quoteClearedAtNbE {bound = x :: bs} defs env (bdepth + 1) tscx)
            rawY <- liftNbE (quoteClearedAtNbE {bound = bs} defs env bdepth tscy)
            let cApp = App loc (weaken c) (mkLocalIx loc Nothing (MkIx 0))
                tmy  = substName xn cApp (weaken rawY)
            cs' <- unifyTerm Ordinary (lower mode) loc env'' tmx tmy
            union ci !(union ct cs')
      (Lam _ cx ix tx, Lam _ cy iy ty) => do
        Just ci <- checkHeader cx ix cy iy | Nothing => err
        ct <- unifyClosureL lbs lvl (lower mode) loc env tx ty
        defs <- get Ctxt
        let arg = freshLevelClosure loc lvl env
        tscx <- applyScope defs scx arg
        tscy <- applyScope defs scy arg
        cs <- unifyNFL ((xfc, x, bx) :: lbs) (lvl + 1) (lower mode) loc env tscx tscy
        union ci !(union ct cs)
      _ => err
      where
        err : Core UnifyResult
        err = convertErrorL lbs InOrder loc env (NBind xfc x bx scx) (NBind yfc y by scy)

        checkHeader : RigCount -> PiInfo (Closure vars) -> RigCount -> PiInfo (Closure vars) ->
                      Core (Maybe UnifyResult)
        checkHeader cx ix cy iy =
          if cx /= cy then pure Nothing
          else case (ix, iy) of
            (Explicit, Explicit)         => pure (Just success)
            (Implicit, Implicit)         => pure (Just success)
            (AutoImplicit, AutoImplicit) => pure (Just success)
            (DefImplicit a, DefImplicit b) => Just <$> unifyClosureL lbs lvl (lower mode) loc env a b
            _ => pure Nothing

    unifyNoEtaL : {vars : _} -> LazyBinders vars -> Int -> UnifyInfo -> FC -> Env Term vars ->
                  NF vars -> NF vars -> Core UnifyResult
    unifyNoEtaL lbs lvl mode loc env (NDCon xfc x tagx ax xs) (NDCon yfc y tagy ay ys) =
      if x == y then unifyArgsL lbs lvl mode loc env (map snd xs) (map snd ys)
      else convertErrorL lbs InOrder loc env (NDCon xfc x tagx ax xs) (NDCon yfc y tagy ay ys)
    unifyNoEtaL lbs lvl mode loc env (NTCon xfc x ax xs) (NTCon yfc y ay ys) =
      if x == y then unifyArgsL lbs lvl mode loc env (map snd xs) (map snd ys)
      else convertErrorL lbs InOrder loc env (NTCon xfc x ax xs) (NTCon yfc y ay ys)
    unifyNoEtaL lbs lvl mode loc env x@(NDelayed _ r tx) y@(NDelayed _ r' ty) =
      if compatible r r' then unifyNFL lbs lvl (lower mode) loc env tx ty
      else convertErrorL lbs InOrder loc env x y
    unifyNoEtaL lbs lvl mode loc env x@(NDelay _ d xty tx) y@(NDelay _ d' yty ty) =
      if compatible d.reason d'.reason then unifyArgsL lbs lvl mode loc env [xty, tx] [yty, ty]
      else convertErrorL lbs InOrder loc env x y
    unifyNoEtaL lbs lvl mode loc env (NForce _ _ x axs) (NForce _ _ y ays) = do
      cs <- unifyNFL lbs lvl (lower mode) loc env x y
      cs' <- unifyArgsL lbs lvl mode loc env (map snd axs) (map snd ays)
      union cs cs'
    unifyNoEtaL lbs lvl mode loc env x@(NApp xfc fx@(NMeta {}) axs) y@(NApp yfc fy@(NMeta {}) ays) = do
      if !(fastConvert !(get Ctxt) lvl env x y)
         then pure success
         else unifyBothAppsL lbs lvl (lower mode) loc env xfc fx axs yfc fy ays
    unifyNoEtaL lbs lvl mode loc env (NApp xfc fx axs) (NApp yfc fy ays) =
      unifyBothAppsL lbs lvl (lower mode) loc env xfc fx axs yfc fy ays
    unifyNoEtaL lbs lvl mode loc env x (NErased _ (Dotted y)) = unifyNoEtaL lbs lvl mode loc env x y
    unifyNoEtaL lbs lvl mode loc env (NErased _ (Dotted x)) y = unifyNoEtaL lbs lvl mode loc env x y
    unifyNoEtaL lbs lvl mode loc env (NApp xfc hd args) y =
      unifyAppL lbs lvl InOrder (lower mode) loc env xfc hd args y
    unifyNoEtaL lbs lvl mode loc env y (NApp yfc hd args) =
      if umode mode /= InMatch
         then unifyAppL lbs lvl Swapped mode loc env yfc hd args y
         else unifyIfEqL lbs lvl Postponed loc mode env y (NApp yfc hd args)
    unifyNoEtaL lbs lvl mode loc env x (NAs _ _ _ y) = unifyNoEtaL lbs lvl mode loc env x y
    unifyNoEtaL lbs lvl mode loc env (NAs _ _ _ x) y = unifyNoEtaL lbs lvl mode loc env x y
    unifyNoEtaL lbs lvl mode loc env x y =
      unifyIfEqL lbs lvl (if isDelay x || isDelay y then Postponed else Refused) loc mode env x y
      where
        isDelay : NF vars -> Bool
        isDelay (NDelayed {}) = True
        isDelay _ = False

    unifyEtaL : {vars : Scope} -> LazyBinders vars -> Int -> Sides -> UnifyInfo -> FC ->
                Env Term vars -> FC -> Name -> Binder (Closure vars) -> NF vars -> NF vars ->
                Core UnifyResult
    unifyEtaL lbs lvl sides mode loc env bfc bn b tmx tmy = do
      let (fn, other) = oriented sides tmx tmy
      if isMetaApp other
         then if !(fastConvert !(get Ctxt) lvl env tmx tmy)
                 then pure success
                 else unifyNoEtaL lbs lvl (lower mode) loc env tmx tmy
         else let (l, r) = oriented sides fn (etaExpanded bfc bn b env other) in
              unifyNFL lbs lvl (lower mode) loc env l r

    unifyNFL : {vars : Scope} -> LazyBinders vars -> Int -> UnifyInfo -> FC -> Env Term vars ->
               NF vars -> NF vars -> Core UnifyResult
    unifyNFL lbs lvl mode loc env x0 y0 = do
      defs <- get Ctxt
      tmx <- liftNbE (whnfView defs env x0)
      tmy <- liftNbE (whnfView defs env y0)
      case (tmx, tmy) of
        (NBind xfc x bx scx, NBind yfc y by scy) =>
          unifyBothBindersL lbs lvl mode loc env xfc x bx scx yfc y by scy
        (NBind xfc x b@(Lam {}) _, _) =>
          unifyEtaL lbs lvl InOrder mode loc env xfc x b tmx tmy
        (_, NBind yfc y b@(Lam {}) _) =>
          unifyEtaL lbs lvl Swapped mode loc env yfc y b tmx tmy
        _ => unifyNoEtaL lbs lvl mode loc env tmx tmy

    unifyNF : {vars : Scope} -> UnifyInfo -> FC -> Env Term vars -> NF vars -> NF vars -> Core UnifyResult
    unifyNF mode loc env = unifyNFL [] (envDepthInt env) mode loc env

    unifyNFLazy : {vars : Scope} -> UnifyInfo -> FC -> Env Term vars -> NF vars -> NF vars -> Core UnifyResult
    unifyNFLazy mode loc env x0 y0 = do
      defs <- get Ctxt
      x <- liftNbE (whnfView defs env x0)
      y <- liftNbE (whnfView defs env y0)
      case (x, y) of
        (NDelayed _ r tmx, NDelayed _ r' tmy) => do
          vs <- unifyNF (lower mode) loc env tmx tmy
          pure ({ addLazy := if compatible r r' then NoLazy else Redelay r r' } vs)
        (NDelayed _ r tmx, tmy) =>
          if isMetaApp tmy && not (umode mode == InMatch)
             then postpone loc mode "Postponing in lazy" env x tmy
             else (\vs => { addLazy := AddForce r } vs) <$> unifyNF (lower mode) loc env tmx tmy
        (tmx, NDelayed _ r tmy) =>
          (\vs => { addLazy := AddDelay r } vs) <$> unifyNF (lower mode) loc env tmx tmy
        (tmx, tmy) => unifyNF mode loc env tmx tmy

    unifyTerm : {vars : Scope} -> DemandMode -> UnifyInfo -> FC -> Env Term vars ->
                Term vars -> Term vars -> Core UnifyResult
    unifyTerm demand mode loc env x y =
      if x == y then pure success
      else do
        defs <- get Ctxt
        xnf <- nf defs env x
        ynf <- nf defs env y
        case demand of
          Ordinary  => unifyNF mode loc env xnf ynf
          LazyAware => unifyNFLazy mode loc env xnf ynf

    unifyClosureL : {vars : Scope} -> LazyBinders vars -> Int -> UnifyInfo -> FC -> Env Term vars ->
                    Closure vars -> Closure vars -> Core UnifyResult
    unifyClosureL lbs _ _ loc env (MkNatClosure m a) (MkNatClosure m' b) =
      if a == b then pure success
      else convertErrorL lbs InOrder loc env (natValue EmptyFC m (a - 1)) (natValue EmptyFC m' (b - 1))
    unifyClosureL lbs lvl mode loc env x y = do
      defs <- get Ctxt
      x0 <- evalClosureCleared defs x
      y0 <- evalClosureCleared defs y
      if !(convertCleared defs env x0 y0) then pure success
      else case (isMetaApp x0, isMetaApp y0) of
        (True, True)  => unifyNFL lbs lvl mode loc env !(evalClosure defs x) !(evalClosure defs y)
        (True, False) => oneHole defs InOrder x0 y0
        (False, True) => oneHole defs Swapped x0 y0
        _             => unifyFull defs x0 y0
      where
        tryMeta : NF vars -> NF vars -> (() -> Core UnifyResult) -> Core UnifyResult
        tryMeta a b retryFn = do
          Gave cs raw <- speculate [] (unifyNFL lbs lvl mode loc env a b)
            | Threw err => throw err
          Nothing <- pure cs.constraints
            | Just _ => do
              Gave forced reduced <- speculate [] (retryFn ())
                | Threw err => throw err
              if isJust forced.constraints then adopt [] raw *> pure cs
                                           else adopt [] reduced *> pure forced
          adopt [] raw *> pure cs

        unifyFull : Defs -> NF vars -> NF vars -> Core UnifyResult
        unifyFull defs x0 y0 = do
          a <- evalClosure defs x
          b <- evalClosure defs y
          let both = \() => unifyNFL lbs lvl mode loc env a b
          case (isMetaApp a, isMetaApp b) of
            (True, False) => tryMeta a y0 both
            (False, True) => tryMeta b x0 both
            _             => both ()

        oneHole : Defs -> Sides -> NF vars -> NF vars -> Core UnifyResult
        oneHole defs side x0 y0 = do
          let (a, b) = oriented side x0 y0
          let (cl, other) = oriented side x y
          case !(holeView defs env cl a) of
            OpenHole => tryMeta a b $ \() => do
              v <- evalClosure !(get Ctxt) other
              let (l, r) = oriented side a v
              unifyNFL lbs lvl mode loc env l r
            HoleSolution v => do
              let (l, r) = oriented side v b
              if !(convertCleared defs env l r) then pure success else unifyFull defs x0 y0
            WithheldHole => unifyFull defs x0 y0

    ------------------------------------------------------------------------
    -- W3.1a + W3.2a + W3.2b Single-Writer Admission & Commit Gate
    ------------------------------------------------------------------------

    dischargeObs : List TypeObligation -> Core ()
    dischargeObs = traverse_ $ \(MkTypeObligation ofc oenv got exp) => do
      ures <- unifyNF inTerm ofc oenv exp got
      when (isJust (constraints ures)) $
        throw (GenericMsg ofc "Unresolved obligation while checking solution")

    kindAmbient : MetaEntry ClosedNF -> SolutionKind -> Nat
    kindAmbient _ (FromHole n)     = n
    kindAmbient _ (FromRevision n) = n
    kindAmbient _ (FromGuess n)    = n
    kindAmbient _ (FromDelayed n)  = n
    kindAmbient e FromSearch       = e.ambient

    ticketQTT : FC -> SolutionKind -> ClosedTerm -> ClosedTerm -> MetaEntry ClosedNF ->
                Core (List TypeObligation)
    ticketQTT loc kind rhs mty entry =
      checkSolutionQTT loc (if isErased entry.rig then erased else linear)
                       (kindAmbient entry kind) rhs mty

    canTryFastQtt : SolutionKind -> Bool
    canTryFastQtt (FromHole _)     = True
    canTryFastQtt (FromRevision _) = True
    canTryFastQtt _                = False

    canDeferQtt : UState -> SolutionKind -> MetaEntry ClosedNF -> ClosedTerm -> Bool
    canDeferQtt ust kind entry mty =
      isNothing ust.openDots && not (isLinear entry.rig) &&
      not (hasLinearPi mty) && canTryFastQtt kind

    admitAndCommitWith : FC -> MetaId -> SolutionKind -> ClosedTerm ->
                         Maybe (IntMap ()) -> Maybe MetaId -> Core AdmitResult
    admitAndCommitWith loc mref kind rhs preDirectMetas aliasCand = do
      defs <- get Ctxt
      ust <- get UST
      if isNoSolve mref ust
         then pure (Rejected "Target metavariable is in noSolve")
         else do
           Just entry <- lookupMeta mref | Nothing => pure (Rejected "Target metavariable not found")
           if not (isAssignableMeta defs.metas mref entry && matchesMetaKind kind entry)
              then pure (Rejected "Target metavariable state does not match writer kind")
              else do
                let directSet  = fromMaybe (termMetas IntMap.empty rhs) preDirectMetas
                    directList = IntMap.keys directSet
                    isRev      = isRevisionKind kind
                    cyc        = checkCycleAndRev defs.frontiers mref directSet isRev
                when (cyc.steps > 0) $ countWork { cycleBackWalks $= (+ cyc.steps) }
                if cyc.isCyclic
                   then pure (Rejected "Cyclic metavariable solution")
                   else do
                     mty <- coreLift (materializeMetaType defs.metas mref entry)
                     fastRes <- if canTryFastQtt kind
                                   then fastCheckQTT defs entry.rig rhs mty
                                   else pure NeedsFullQTT
                     case fastRes of
                       FastAdmitted    => commitWrite entry directList cyc.revClosure *> pure Admitted
                       QttRejected err => pure (Rejected (describeError err))
                       NeedsFullQTT    => do
                         qttRes <- catch (Right <$> ticketQTT loc kind rhs mty entry) (pure . Left)
                         case qttRes of
                           Left err => pure (Rejected (describeError err))
                           Right [] => commitWrite entry directList cyc.revClosure *> pure Admitted
                           Right obs@(_ :: _) =>
                             if canDeferQtt ust kind entry mty
                                then do
                                  commitWrite entry directList cyc.revClosure
                                  enqueuePendingQtt (MkPendingQtt loc mref isRev (kindAmbient entry kind) rhs mty obs)
                                  pure Admitted
                                else do
                                  res <- transact $ do
                                    dischargeObs obs
                                    defsPost <- get Ctxt
                                    Just postEntry <- lookupMeta mref
                                      | Nothing => throw (GenericMsg loc "Target metavariable vanished during obligation check")
                                    unless (matchesMetaKind kind postEntry) $
                                      throw (GenericMsg loc "Target metavariable state changed during obligation check")
                                    let cycPost = checkCycleAndRev defsPost.frontiers mref directSet isRev
                                    when (cycPost.steps > 0) $ countWork { cycleBackWalks $= (+ cycPost.steps) }
                                    when cycPost.isCyclic $
                                      throw (GenericMsg loc "Cyclic metavariable solution after obligation check")
                                    postTy <- coreLift (materializeMetaType defsPost.metas mref postEntry)
                                    when (postTy /= mty) $ do
                                      [] <- ticketQTT loc kind rhs postTy postEntry
                                        | _ => throw (GenericMsg loc "Unresolved type after solution discharge")
                                      pure ()
                                    commitWrite postEntry directList cycPost.revClosure
                                  pure (either (Rejected . describeError) (const Admitted) res)
      where
        resolveAlias : MetaId -> Core (Maybe MetaId)
        resolveAlias v =
          if v == mref then pure Nothing
          else do
            Just ve <- lookupMeta v | Nothing => pure Nothing
            pure (if aliasableMeta ve then Just v else Nothing)

        commitWrite : MetaEntry ClosedNF -> List MetaId -> IntMap () -> Core ()
        commitWrite cur directList revClose = do
          clearPendingQttFor mref
          aliasOpt <- case (kind, aliasCand) of
                        (FromHole _, Just v)     => resolveAlias v
                        (FromRevision _, Just v) => resolveAlias v
                        _                        => pure Nothing
          let transp = case kind of
                         FromHole _     => (case solutionReduction rhs of ReduceInline => not (isUserName cur.name); KeepShared => False)
                         FromRevision _ => (case solutionReduction rhs of ReduceInline => not (isUserName cur.name); KeepShared => False)
                         FromSearch     => False
                         FromGuess _    => True
                         FromDelayed _  => True
              oldDeps = directDepsOf cur
          solveMetaCtxt mref rhs Nothing directList transp
          defsCur <- get Ctxt
          let (evicted, fg') =
                if isRevisionKind kind
                   then onMetaRevised mref oldDeps directList revClose defsCur.frontiers
                   else onMetaSolved mref oldDeps directList defsCur.frontiers
          put Ctxt ({ frontiers := fg' } defsCur)
          when (evicted > 0) $ countWork { frontierEvictions $= (+ evicted) }
          if isGuessKind kind
             then removeGuess mref
             else maybe (removeHole mref) (aliasHole mref) aliasOpt

export
isHoleApp : NF vars -> Bool
isHoleApp (NApp _ (NMeta {}) _) = True
isHoleApp _ = False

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
  unify mode loc env = unifyClosureL [] (envDepthInt env) mode loc env

------------------------------------------------------------------------
-- Direct Term Solution Writers (`publish*`, `updateSolution`, `solveIfUndefined`)
------------------------------------------------------------------------

export
publishDelayedSolution : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                         FC -> MetaId -> Nat -> ClosedTerm -> Core Bool
publishDelayedSolution fc hid amb rhs = do
  Admitted <- admitAndCommitWith fc hid (FromDelayed amb) rhs Nothing Nothing
    | Rejected msg => throw (GenericMsg fc msg)
  pure True

export
publishHoleAlias : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                   FC -> (idx : MetaId) -> (targetName : Name) -> (targetIdx : MetaId) -> Core Bool
publishHoleAlias fc idx n targetIdx =
  isAdmitted <$>
    admitAndCommitWith fc idx (FromHole 0) (Meta fc n targetIdx [])
                       (Just (IntMap.singleton targetIdx ())) (Just targetIdx)

data SolutionEdit = FillHole | Revise

invertTermSpine : List (Term vars) -> Maybe (Int, IntMap Int)
invertTermSpine = go 0 IntMap.empty
  where
    go : Int -> IntMap Int -> List (Term vars) -> Maybe (Int, IntMap Int)
    go dom ren [] = Just (dom, ren)
    go dom ren (Local _ _ ix :: rest) =
      if isJust (IntMap.lookup ix.unIx ren) then Nothing
      else go (dom + 1) (IntMap.insert ix.unIx dom ren) rest
    go _ _ _ = Nothing

-- Compact 1-pass `Term -> Term` partial renamer using `Traversable` `Binder`/`PiInfo`.
renameTermInSpine : {0 inVars, outVars : Scope} ->
                    (dots : Bool) -> (dom : Int) -> IntMap Int ->
                    Term inVars -> Maybe (Term outVars, IntMap ())
renameTermInSpine dots0 dom0 ren0 = go 0
  where
    mapIx : Int -> Ix -> Maybe Ix
    mapIx d (MkIx i) =
      if i < d then Just (MkIx i)
      else (\pos => MkIx (d + (dom0 - pos - 1))) <$> IntMap.lookup (i - d) ren0

    seqTrav : Traversable t => (a -> Maybe (b, IntMap ())) -> t a -> Maybe (t b, IntMap ())
    seqTrav f xs = do
      paired <- traverse f xs
      pure (map fst paired, foldr (\(_, d), acc => mergeDeps d acc) IntMap.empty paired)

    go : {0 iv, ov : Scope} -> Int -> Term iv -> Maybe (Term ov, IntMap ())
    go d (Local fc mrig ix)   = (\ix' => (mkLocalIx fc mrig ix', IntMap.empty)) <$> mapIx d ix
    go _ (Ref fc nt n)        = Just (Ref fc nt n, IntMap.empty)
    go d (Meta fc n mid xs)   = (\(xs', ds) => (Meta fc n mid xs', IntMap.insert mid () ds)) <$> seqTrav (go d) xs
    go d (Bind fc x b sc)     = do (b', db) <- seqTrav (go d) b; (sc', ds) <- go (d + 1) sc
                                   Just (Bind fc x b' sc', mergeDeps db ds)
    go d (App fc f a)         = do (f', df) <- go d f; (a', da) <- go d a
                                   Just (App fc f' a', mergeDeps df da)
    go d (As fc s a p)        = do (a', da) <- go d a; (p', dp) <- go d p
                                   Just (As fc s a' p', mergeDeps da dp)
    go d (TDelayed fc r t)    = (\(t', dt) => (TDelayed fc r t', dt)) <$> go d t
    go d (TDelay fc r ty a)   = do (ty', d1) <- go d ty; (a', d2) <- go d a
                                   Just (TDelay fc r ty' a', mergeDeps d1 d2)
    go d (TForce fc r t)      = (\(t', dt) => (TForce fc r t', dt)) <$> go d t
    go _ (PrimVal fc c)       = Just (PrimVal fc c, IntMap.empty)
    go _ (Erased fc Placeholder) = Just (Erased fc Placeholder, IntMap.empty)
    go _ (Erased fc Impossible)  = Just (Erased fc Impossible, IntMap.empty)
    go d (Erased fc (Dotted t))  =
      if dots0 then (\(t', dt) => (Erased fc (Dotted t'), dt)) <$> go d t else go d t
    go _ (TType fc u)         = Just (TType fc u, IntMap.empty)

writeSolution : {vars : Scope} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                SolutionEdit -> Env Term vars -> Term vars -> Term vars -> Core Bool
writeSolution FillHole env (Erased _ (Dotted mv)) rhs = writeSolution FillHole env mv rhs
writeSolution edit env (Meta fc _ mid args) rhs = do
  defs <- get Ctxt
  Just entry <- lookupMeta mid | Nothing => pure False
  let True = isAssignableMeta defs.metas mid entry | False => pure False
  case (edit, isUnsolvedMeta entry) of
    (FillHole, False) => pure False
    _ => do
      rejectPattern fc env entry rhs
      let Just (dom, ren) = invertTermSpine args | Nothing => pure False
          arity = cast dom
      dots <- isJust . openDots <$> get UST
      mty <- coreLift (materializeMetaType defs.metas mid entry)
      absTele <- abstractedBy defs arity mty
      mWrapped <- wrapAbstracted dots arity absTele
        (\_ => case renameTermInSpine dots dom ren rhs of
                 Nothing => pure Nothing
                 Just (tm, deps) =>
                   let alias = case getFn tm of Meta _ _ v _ => Just v; _ => Nothing in
                   pure (Just (tm, deps, alias)))
        Env.empty
      res <- case mWrapped of
        Just (closedSol, deps, alias) =>
          admitAndCommitWith fc mid (solutionFor entry (min arity entry.ambient)) closedSol (Just deps) alias
        Nothing => do
          let Just ty = inEnvDropLets env mty | Nothing => pure (Rejected "Solution escapes metavariable domain")
          let True = length args == entry.ambient && mty == abstractEnvTypePruned fc env ty &&
                     args == getArgs (applyTo fc (Meta fc entry.name mid []) env)
            | False => pure (Rejected "Solution escapes metavariable domain")
          let (closedBody, amb) = mkConstantCount fc env (if dots then rhs else stripDots rhs)
          admitAndCommitWith fc mid (solutionFor entry amb) closedBody Nothing Nothing
      pure (isAdmitted res)
writeSolution _ _ _ _ = pure False

export
updateSolution : {vars : Scope} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                 Env Term vars -> Term vars -> Term vars -> Core Bool
updateSolution = writeSolution Revise

export
solveIfUndefined : {vars : _} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                   Env Term vars -> Term vars -> Term vars -> Core Bool
solveIfUndefined = writeSolution FillHole

export
setInvertible : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} -> FC -> MetaId -> Core ()
setInvertible fc mid = do
  defs <- get Ctxt
  Just entry <- lookupMeta mid | Nothing => throw (UndefinedName fc (Resolved mid))
  when (isAssignableMeta defs.metas mid entry && not entry.invertible) $ do
    setMetaInvertibleCtxt mid True
    madeInvertible mid

------------------------------------------------------------------------
-- Constraint Retrying, Boundary QTT Drainers, and Dot Checking
------------------------------------------------------------------------

public export
data SolveMode = Normal | Defaults | MatchArgs | LastChance

Eq SolveMode where
  Normal == Normal = True
  Defaults == Defaults = True
  MatchArgs == MatchArgs = True
  LastChance == LastChance = True
  _ == _ = False

retry : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
        UnifyInfo -> Int -> Core UnifyResult
retry mode c = do
  ust <- get UST
  case lookup c (constraints ust) of
    Nothing => pure success
    Just (MkConstraint loc withLazy env xold yold) => do
      defs <- get Ctxt
      let resume = withLazy || umode mode == InMatch
      x <- if resume then continueNF defs env xold else pure xold
      y <- if resume then continueNF defs env yold else pure yold
      Right cs <- attempt [] $ do
        cs <- if withLazy then unifyNFLazy mode loc env x y
              else if resume then unifyNF (lower mode) loc env x y
              else unifyClosureL [] (envDepthInt env) (lower mode) loc env
                     (MkNFClosure defaultOpts env x) (MkNFClosure defaultOpts env y)
        when (isNothing (constraints cs)) $ deleteConstraint c
        pure cs
        | Left err => do
            defs <- get Ctxt
            throw (WhenUnifying loc (gamma defs) env !(quoteCleared defs env x) !(quoteCleared defs env y) err)
      pure cs

retryGuess : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
             UnifyInfo -> (smode : SolveMode) -> (hole : (MetaId, (FC, Name))) -> Core Bool
retryGuess mode smode (hid, (loc, hname)) = do
  defs <- get Ctxt
  Just entry <- lookupMeta hid | Nothing => pure False
  if not (isUnsolvedMeta entry)
     then pure False
     else case entry.kind of
       MetaSearch rig defining => do
         mty <- coreLift (materializeMetaType defs.metas hid entry)
         tried <- speculate [] (search loc rig (smode == Defaults) defining mty)
         case tried of
           Threw err => failed mty err
           Gave (Found tm) end => do
             adopt [] end
             Admitted <- admitAndCommitWith loc hid FromSearch tm Nothing Nothing
               | Rejected msg => failed mty (GenericMsg loc ("Rejected search solution: " ++ msg))
             pure True
           Gave (Repeated r) _ => failed mty (CantSolveGoal loc r.context Env.empty r.sought Nothing)
           Gave (Grows g) _    => grown mty g
       MetaGuess tm constrs oldDeps => do
         mty <- coreLift (materializeMetaType defs.metas hid entry)
         let umode = case smode of MatchArgs => inMatch; _ => mode
         scBefore <- solvedCount <$> get UST
         cs <- retryConstrs umode constrs
         scAfter <- solvedCount <$> get UST
         defs' <- get Ctxt
         tm' <- applyLazy defs' mty entry.ambient (addLazy cs) tm
         let newDeps = if tm' == tm then oldDeps else IntMap.keys (termMetas IntMap.empty tm')
         case constraints cs of
           Nothing => do
             let depMap = foldl (\m, k => IntMap.insert k () m) IntMap.empty newDeps
             Admitted <- admitAndCommitWith loc hid (FromGuess entry.ambient) tm' (Just depMap) Nothing
               | Rejected msg => case smode of
                   LastChance => throw (GenericMsg loc ("Rejected guess solution: " ++ msg))
                   _ => do
                     when (tm' /= tm) $ do
                       updateMetaGuessCtxt hid tm' [] newDeps
                       update Ctxt { frontiers $= onGuessWritten hid oldDeps newDeps }
                     u1 <- unknownsOf WithTypeDeps tm'
                     u2 <- unknownsOf WithTypeDeps mty
                     waitOn hid (IntMap.mergeLeft u1 u2)
                     pure False
             pure True
           Just newcs => do
             let cids = postponedIds newcs
             updateMetaGuessCtxt hid tm' cids newDeps
             when (tm' /= tm) $ update Ctxt { frontiers $= onGuessWritten hid oldDeps newDeps }
             let made = holesSolved cs || scAfter /= scBefore
             unless made $ waitGuess cids
             pure made
       _ => pure False
  where
    retryConstrs : UnifyInfo -> List Int -> Core UnifyResult
    retryConstrs _ [] = pure success
    retryConstrs umode [c] = retry umode c
    retryConstrs umode (c :: cs) = union !(retry umode c) !(retryConstrs umode cs)

    peelLazy : {vars : _} -> Defs -> AddLazy -> Nat -> Env Term vars ->
               Term vars -> Term vars -> Core (Term vars)
    peelLazy _ NoLazy _ _ tm _ = pure tm
    peelLazy defs act k env tm (Bind _ _ (Let _ _ v _) tysc) = peelLazy defs act k env tm (subst v tysc)
    peelLazy defs act (S k) env (Bind fc n b@(Let {}) sc) ty =
      Bind fc n b <$> peelLazy defs act k (extend n b env) sc (weaken ty)
    peelLazy defs act (S k) env (Bind fc n b sc) (Bind _ _ pb@(Pi {}) tysc) =
      Bind fc n b <$> peelLazy defs act k (extend n pb env) sc (compatTerm (Ext Pre) tysc)
    peelLazy defs act (S k) env (Bind fc n b sc) ty = case act of
      AddForce _ => Bind fc n b <$> peelLazy defs act k (extend n b env) sc (weaken ty)
      _ => do
        tyNF <- nf defs env ty
        case !(liftNbE (whnfView defs env tyNF)) of
          NBind tfc _ pb@(Pi {}) psc => do
            pdomTm <- quoteType defs env (binderType pb)
            pinfoTm <- traverse (quoteType defs env) (piInfo pb)
            let pbTm = Pi tfc (multiplicity pb) pinfoTm pdomTm
                env' = extend n pbTm env
            scNF <- applyScope defs psc (freshLevelClosure tfc (envDepthInt env) env)
            scTm <- liftNbE (quoteClearedAtNbE {bound = [n]} defs env 1 (partsShareLets scNF))
            Bind fc n b <$> peelLazy defs act k env' sc scTm
          other => Bind fc n b <$> peelLazy defs act k (extend n b env) sc !(weaken <$> quoteType defs env other)
    peelLazy _ _ (S k) _ tm _ =
      throw (InternalError ("Guess " ++ show hname ++ " has inconsistent binder depth: " ++ show (S k) ++ " remaining at " ++ show tm))
    peelLazy defs act Z env tm ty = case act of
      NoLazy       => pure tm
      AddForce r   => pure (TForce (getLoc tm) r tm)
      AddDelay r   => wrapDelay r tm
      Redelay r r' => wrapDelay r' (TForce (getLoc tm) r tm)
      where
        wrapDelay : LazyReason -> Term vars -> Core (Term vars)
        wrapDelay r' body = do
          tyNF <- nf defs env ty
          inner <- case !(liftNbE (whnfView defs env tyNF)) of
                     NDelayed _ _ t => quoteType defs env t
                     other          => quoteType defs env other
          pure (TDelay (getLoc body) (MkDelaying r' ByElaborator) inner body)

    applyLazy : Defs -> ClosedTerm -> Nat -> AddLazy -> ClosedTerm -> Core ClosedTerm
    applyLazy _ _ _ NoLazy tm = pure tm
    applyLazy defs mty envb act tm = peelLazy defs act envb Env.empty tm mty

    waitGuess : List Int -> Core ()
    waitGuess cids = case smode of
      Defaults  => pure ()
      MatchArgs => pure ()
      _         => unknownsOfConstraints cids >>= waitOn hid

    refuse : Grown -> Core Bool
    refuse g = throw (GrowingSearch loc g.context g.earlier g.later g.hints)

    stillWaits : ClosedTerm -> Core Bool
    stillWaits mty = do
      case smode of
        Defaults => pure ()
        _        => unknownsOf WithTypeDeps mty >>= waitOn hid
      pure False

    grown : ClosedTerm -> Grown -> Core Bool
    grown mty g = case g.growth of
      ThroughUnknowns => case smode of LastChance => refuse g; _ => stillWaits mty
      Settled         => refuse g

    failed : ClosedTerm -> Error -> Core Bool
    failed mty (DeterminingArg _ _ i _ _) = do
      setInvertible loc i
      unknownsOf WithTypeDeps mty >>= waitDetermined hid i
      pure False
    failed mty err = case smode of
      LastChance => throw err
      _ => case innermost err of
             UndefinedName {} => do defs <- get Ctxt; throw (CantSolveGoal loc (gamma defs) Env.empty mty (Just err))
             _                => stillWaits mty

solveConstraintsFrom : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                       Maybe Int -> UnifyInfo -> (smode : SolveMode) -> Core ()
solveConstraintsFrom past umode smode = retryAll *> rounds smode
  where
    retryRound : SolveMode -> Core Bool
    retryRound mode = go !(guesses <$> get UST) past False
      where
        next : Maybe Int -> Guesses -> Maybe (Int, (FC, Name))
        next after gs = case mode of Defaults => nextForDefaults after gs; _ => nextReady after gs

        go : Guesses -> Maybe Int -> Bool -> Core Bool
        go began after progress = do
          ust <- get UST
          case next after (guesses ust) of
            Nothing => pure progress
            Just g  =>
              if isGuess (fst g) began
                 then do
                   let scBefore = solvedCount ust
                   made <- retryGuess umode mode g
                   scAfter <- solvedCount <$> get UST
                   go began (Just (fst g)) (progress || made || scAfter /= scBefore)
                 else go began (Just (fst g)) True

    rounds : SolveMode -> Core ()
    rounds mode = do
      progress <- retryRound mode
      when progress $ rounds Normal

export
solveConstraints : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                   UnifyInfo -> (smode : SolveMode) -> Core ()
solveConstraints = solveConstraintsFrom Nothing

export
solveConstraintsAfter : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                        Int -> UnifyInfo -> (smode : SolveMode) -> Core ()
solveConstraintsAfter start = solveConstraintsFrom (Just (start - 1))

verifyDrainedEntry : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} -> PendingQtt -> Core ()
verifyDrainedEntry p = do
  dischargeObs p.obligations
  defsPost <- get Ctxt
  Just postEntry <- lookupMeta p.metaId
    | Nothing => throw (GenericMsg p.loc "Solved metavariable vanished before boundary QTT drain")
  let directSet = foldl (\m, k => IntMap.insert k () m) IntMap.empty (directDepsOf postEntry)
      cycPost   = checkCycleAndRev defsPost.frontiers p.metaId directSet True
  when (cycPost.steps > 0) $ countWork { cycleBackWalks $= (+ cycPost.steps) }
  when cycPost.isCyclic $ throw (GenericMsg p.loc "Cyclic metavariable solution at boundary QTT drain")
  postTy <- coreLift (materializeMetaType defsPost.metas p.metaId postEntry)
  when (postTy /= p.checkedTy) $ do
    let k = if p.isRevision then FromRevision p.ambient else FromHole p.ambient
    [] <- ticketQTT p.loc k p.rhs postTy postEntry
      | _ => throw (GenericMsg p.loc "Unresolved type obligation at boundary QTT drain")
    pure ()

export
drainPendingQttAfter : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} -> Int -> Core ()
drainPendingQttAfter base = do
  batch <- takePendingQttAfter base
  unless (isNil batch) $ traverse_ verifyDrainedEntry batch *> drainPendingQttAfter base

export
drainAllPendingQtt : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} -> Core ()
drainAllPendingQtt = do
  batch <- takeAllPendingQtt
  unless (isNil batch) $ traverse_ verifyDrainedEntry batch *> drainAllPendingQtt

export
giveUpConstraints : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} -> Core ()
giveUpConstraints = do
  ust <- get UST
  traverse_ constraintToHole (IntMap.toList (allGuesses (guesses ust)))
  clearGuesses
  clearAllPendingQtt
  where
    constraintToHole : (MetaId, (FC, Name)) -> Core ()
    constraintToHole (hid, _) = do
      Just entry <- lookupMeta hid | Nothing => pure ()
      when (isUnsolvedMeta entry) $ case entry.kind of
        MetaSearch {} => clearMetaGuessCtxt hid
        MetaGuess _ _ oldDeps => do
          clearMetaGuessCtxt hid
          update Ctxt { frontiers $= onGuessCleared hid oldDeps }
        _ => pure ()

export
checkDots : {auto u : Ref UST UState} -> {auto c : Ref Ctxt Defs} -> Core Bool
checkDots = do
  ust <- get UST
  traverse_ checkConstraint (reverse (dotConstraints ust))
  update UST { dotConstraints := [] }
  pure (not (null (dotConstraints ust)))
  where
    checkConstraint : (Name, DotReason, Constraint) -> Core ()
    checkConstraint (n, reason, MkConstraint fc _ env xold yold) = do
      defs <- get Ctxt
      x <- continueNF defs env xold
      y <- continueNF defs env yold
      recover []
        (do cs <- unifyNF inMatch fc env x y
            when (isJust (constraints cs)) $ throw (InternalError "Dot pattern match fail"))
        (\err => do
          update UST { dotConstraints := [] }
          case err of
            InternalError _ => do
              defs <- get Ctxt
              Just _ <- lookupTyExact n (gamma defs) | Nothing => throw (UndefinedName fc n)
              throw (BadDotPattern fc env reason !(quoteCleared defs env x) !(quoteCleared defs env y))
            _ => throw err)
