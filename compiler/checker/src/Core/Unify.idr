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

import Data.Either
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

-- In a call of unification, the first term is the given type and the
-- second the expected one.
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

||| How an automatic search's goals grow along one of its paths: through
||| unknowns a later round of elaboration may fix, or with every part of both
||| goals known, when no later round can change the search.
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

------------------------------------------------------------------------
-- The open metavariables terms and constraints depend on
------------------------------------------------------------------------

public export
data DepDemand = BareFrontier | WithTypeDeps

metaTypeSeeds : MetaStore -> MetaId -> IO (IntMap ())
metaTypeSeeds store mid = do
  Just entry <- readMeta store mid | Nothing => pure IntMap.empty
  pure (if isUnsolvedMeta entry then termMetas IntMap.empty entry.type else IntMap.empty)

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
       (fg', stats, openSet) <- coreLift $ case demand of
         BareFrontier => collectBareFrontierM fuel (readMetaNodeView defs.metas) defs.frontiers seeds
         WithTypeDeps => collectWithTypeDepsM fuel (readMetaNodeView defs.metas) (metaTypeSeeds defs.metas)
                                              defs.frontiers seeds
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
-- The binders two values are compared under, innermost first. They become
-- an environment only where an equation is kept or refused.
------------------------------------------------------------------------

LazyBinders : Scope -> Type
LazyBinders baseVars = List (FC, Name, Binder (Closure baseVars))

openLazyBinders : {auto c : Ref Ctxt Defs} -> {baseVars : Scope} ->
                  Defs -> Env Term baseVars -> LazyBinders baseVars ->
                  Core (bs : Scope ** (Int, Env Term (bs ++ baseVars)))
openLazyBinders defs env lbs = go {bs = []} 0 env (reverse lbs)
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
           FC -> UnifyInfo -> Env Term vars -> NF vars -> NF vars -> Core UnifyResult
postpone loc mode env x y = do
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
            Sides -> FC -> UnifyInfo -> Env Term vars -> NF vars -> NF vars -> Core UnifyResult
postponeS InOrder loc mode env x y = postpone loc mode env x y
postponeS Swapped loc mode env x y = postpone loc (lower mode) env y x

||| A solution under a `let`, which is left out where the solution does not
||| use it: its value would run with the solution.
export
letUsed : FC -> (x : Name) -> Binder (Term vars) -> Term (x :: vars) -> Term vars
letUsed fc x b sc = fromMaybe (Bind fc x b sc) (shrink sc (Drop Refl))

------------------------------------------------------------------------
-- Solution Transparency, Admission Tickets, and Error Formatting
------------------------------------------------------------------------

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

solutionFor : MetaEntry -> Nat -> SolutionKind
solutionFor entry = if isUnsolvedMeta entry then FromHole else FromRevision

isUnknownHead : TypeObligation -> Bool
isUnknownHead (UnknownHead _) = True
isUnknownHead _ = False

rejectPattern : {vars : Scope} -> FC -> Env Term vars -> MetaEntry -> Term vars -> Core ()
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

matchesMetaKind : SolutionKind -> MetaEntry -> Bool
matchesMetaKind (FromHole _) e     = isUnsolvedMeta e && (case e.kind of MetaInfer => True; MetaImplicit => True; _ => False)
matchesMetaKind (FromRevision _) e = not (isUnsolvedMeta e) && (case e.kind of MetaInfer => True; MetaImplicit => True; _ => False)
matchesMetaKind FromSearch e       = isUnsolvedMeta e && (case e.kind of MetaSearch {} => True; _ => False)
matchesMetaKind (FromGuess _) e    = isUnsolvedMeta e && (case e.kind of MetaGuess {} => True; _ => False)
matchesMetaKind (FromDelayed _) e  = isUnsolvedMeta e && (case e.kind of MetaDelayed => True; _ => False)

aliasableMeta : MetaEntry -> Bool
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

-- Runs an action whose failure takes back everything it wrote.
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
-- Reading a value back as the solution of a metavariable
------------------------------------------------------------------------

||| Where a part of a solution stands, from the outside in. What stands under
||| a function may be discarded once the function runs, so nothing found there
||| is certain; `InCompact` is such a place too, inside an application kept
||| as written while its unfolding has not been tried.
data Place = AtTop | InConstructor | InVariableSpine | InFunction | InCompact

within : Place -> Place -> Place
within new old = if rank new > rank old then new else old
  where
    rank : Place -> Int
    rank AtTop = 0
    rank InConstructor = 1
    rank InVariableSpine = 2
    rank InFunction = 3
    rank InCompact = 4

||| Why a value is no solution as it stands: it names a variable the
||| metavariable is not applied to, it may depend on the metavariable, it holds
||| the metavariable under constructors alone, or it delays for a reason not
||| known yet (which converts with both reasons, so equals no one type).
data RenameErr = Escapes | MayCycle | Cyclic | UnknownDelay

||| A renaming of the variables a metavariable is applied to into the binders
||| of its solution, read by de Bruijn level. The levels from `opened` on are
||| the binders crossed inside the value, which keep their distance to the
||| innermost one, so crossing a binder adds nothing to `ren`.
record PartialRenaming where
  constructor MkPRen
  dom    : Int
  cod    : Int
  opened : Int
  ren    : IntMap Int
  ||| The metavariable being solved, and all whose solutions reach it.
  occurs : Maybe (MetaId, IntMap ())
  dots   : Bool
  prunes : Bool
  place  : Place

%inline total
liftPRen : PartialRenaming -> PartialRenaming
liftPRen = { dom $= (+ 1), cod $= (+ 1) }

||| Past a binder of a telescope that is itself kept, or dropped.
total
keepSlot, dropSlot : PartialRenaming -> PartialRenaming
keepSlot p = { dom := p.dom + 1, cod := p.cod + 1, opened := p.cod + 1, ren $= IntMap.insert p.cod p.dom } p
dropSlot p = { cod := p.cod + 1, opened := p.cod + 1 } p

%inline
into : Place -> PartialRenaming -> PartialRenaming
into new = { place $= within new }

%inline total
renamedIx : PartialRenaming -> Lvl -> Maybe Ix
renamedIx p x =
  if x.unLvl >= p.opened
     then if x.unLvl < p.cod then Just (lvlToIx p.cod x) else Nothing
     else lvlToIx p.dom . MkLvl <$> IntMap.lookup x.unLvl p.ren

rigidityOf : Env Term vars -> Lvl -> Rigidity
rigidityOf env x = rigidityAt (MkVar (lvlToIx (lengthInt env) x)) env

Pruning : Type
Pruning = List Bool

||| A renaming in progress, with the metavariables the result names so far.
record Renamed a where
  constructor MkRenamed
  rename : IntMap () -> Core (Either RenameErr (IntMap (), a))

Functor Renamed where
  map f ra = MkRenamed $ \ms => map (map (map f)) (ra.rename ms)

Applicative Renamed where
  pure x = MkRenamed $ \ms => pure (Right (ms, x))
  rf <*> ra = MkRenamed $ \ms => do
    Right (ms, f) <- rf.rename ms | Left err => pure (Left err)
    Right (ms, x) <- ra.rename ms | Left err => pure (Left err)
    pure (Right (ms, f x))

Monad Renamed where
  ra >>= f = MkRenamed $ \ms => do
    Right (ms, x) <- ra.rename ms | Left err => pure (Left err)
    (f x).rename ms

%inline
refuse : RenameErr -> Renamed a
refuse err = MkRenamed $ \_ => pure (Left err)

%inline
inCore : Core a -> Renamed a
inCore act = MkRenamed $ \ms => Right . (ms,) <$> act

%inline
named : MetaId -> Renamed ()
named mid = MkRenamed $ \ms => pure (Right (IntMap.insert mid () ms, ()))

%inline
orElse : Renamed a -> (RenameErr -> Renamed a) -> Renamed a
orElse ra other = MkRenamed $ \ms => do
  Left err <- ra.rename ms | done => pure done
  (other err).rename ms

||| The body of a solution, the metavariables it names, and the one it is an
||| application of.
Solution : Scoped
Solution vars = (Term vars, IntMap (), Maybe MetaId)

||| The lambdas of a solution over the first binders of its type. Their own
||| types are left out: the type of the metavariable has them.
wrapAbstracted : {vars : Scope} -> Nat -> Abstracted vars -> Env Term vars ->
                 ({inner : Scope} -> Env Term inner -> Core (Either RenameErr (Solution inner))) ->
                 Core (Either RenameErr (Solution vars))
wrapAbstracted Z _ env body = body env
wrapAbstracted (S n) (AbstractsPi fc x pfc rig info sc) env body = do
  let b = Lam pfc rig info (Erased fc Placeholder)
  Right (tm, deps, alias) <- wrapAbstracted n sc (b :: env) body | Left err => pure (Left err)
  pure (Right (Bind fc x b tm, foldr (flip termMetas) deps info, alias))
wrapAbstracted (S _) Unabstracted _ _ = pure (Left Escapes)

||| The level of an argument that is a variable below `bound`.
readSpineLocal : {auto c : Ref Ctxt Defs} -> {0 vars : Scope} ->
                 Defs -> (bound : Int) -> Env Term vars -> Closure vars -> Core (Maybe Lvl)
readSpineLocal defs bound env cl = case cl of
  MkClosure o _ EmptyL freeEnv (Local _ (Just False) ix) => pure (below (outerLvl (lengthInt freeEnv) o ix))
  _ => do
    v <- evalClosureCleared defs cl
    HoleSolution head <- holeView defs env cl v | _ => pure (asLocal v)
    pure (asLocal head)
  where
    below : Lvl -> Maybe Lvl
    below lvl = lvl <$ guard (lvl.unLvl < bound)

    asLocal : NF vars -> Maybe Lvl
    asLocal (NErased _ (Dotted t)) = asLocal t
    asLocal (NAs _ _ _ p) = asLocal p
    asLocal (NApp _ (NLocal _ lvl _) []) = below lvl
    asLocal _ = Nothing

||| Inverts the arguments of a metavariable that are all variables. One given
||| twice is no binder a solution may name, since either could be meant; the
||| mask, where there is one, says which arguments those are.
invertSpine : {auto c : Ref Ctxt Defs} -> {0 vars : Scope} ->
              Defs -> Env Term vars -> (cod : Int) -> List (Closure vars) ->
              Core (Maybe (PartialRenaming, Maybe Pruning))
invertSpine defs env cod = go 0 IntMap.empty NatSet.empty []
  where
    go : Int -> IntMap Int -> NatSet -> List Int -> List (Closure vars) ->
         Core (Maybe (PartialRenaming, Maybe Pruning))
    go dom ren twice seen [] = pure $ Just
      ( MkPRen dom cod cod ren Nothing False False AtTop
      , if NatSet.isEmpty twice then Nothing
           else Just (reverse (map (\x => not (NatSet.elemInt x twice)) seen)))
    go dom ren twice seen (cl :: cls) = do
      Just (MkLvl x) <- readSpineLocal defs cod env cl | Nothing => pure Nothing
      if isJust (IntMap.lookup x ren) || NatSet.elemInt x twice
         then go (dom + 1) (IntMap.delete x ren) (NatSet.insertInt x twice) (x :: seen) cls
         else go (dom + 1) (IntMap.insert x dom ren) twice (x :: seen) cls

||| What solving a metavariable came to. Of one that is not applied to distinct
||| variables, or cannot be solved here at all, it says if it is invertible.
data HoleAttempt = NotAPattern Bool | Blocked | Answered UnifyResult

export
isHoleApp : NF vars -> Bool
isHoleApp (NApp _ (NMeta {}) _) = True
isHoleApp _ = False

------------------------------------------------------------------------
-- Unification, the renamer of solutions, and the one writer of solutions
------------------------------------------------------------------------

parameters {auto c : Ref Ctxt Defs} {auto u : Ref UST UState}
  mutual
    -- The type without the parameters `mask` drops, where what is left does
    -- not mention them.
    pruneTy : Defs -> (dots : Bool) -> Pruning -> ClosedTerm -> Core (Maybe ClosedTerm)
    pruneTy defs dots mask ty = do
      tynf <- liftNbE (nfGlued defs Env.empty ty)
      pruned <- (go mask (MkPRen 0 0 0 IntMap.empty Nothing dots False AtTop) tynf).rename IntMap.empty
      pure (either (const Nothing) (Just . snd) pruned)
      where
        go : {0 vs : Scope} -> Pruning -> PartialRenaming -> NF [] -> Renamed (Term vs)
        go [] pren cod = renameNF defs Env.empty pren cod
        go (keep :: mask) pren ty = do
          NBind fc x b@(Pi {}) sc <- inCore (liftNbE (whnfView defs Env.empty ty))
            | _ => refuse Escapes
          cod <- inCore (liftNbE (applyScopeGlued ReturnsEvery defs sc
                                    (freshLvlClosure x fc Env.empty (MkLvl pren.cod))))
          if keep
             then Bind fc x <$> traverse (renameClosure defs Env.empty pren . toSharedLets) b
                            <*> go mask (keepSlot pren) cod
             else go mask (dropSlot pren) cod

    -- Solves an open metavariable as a fresh one without the arguments `mask`
    -- drops. Everything is taken back where that is no solution.
    pruneMeta : Pruning -> MetaId -> Core Bool
    pruneMeta mask mid = do
      defs <- get Ctxt
      ust <- get UST
      Just entry <- lookupMeta mid | Nothing => pure False
      let True = isAssignableMeta defs.metas mid entry && isUnsolvedMeta entry && not (isNoSolve mid ust)
        | False => pure False
      let MetaInfer = entry.kind | _ => pure False
      Just ty <- pruneTy defs (isJust ust.openDots) mask entry.type | Nothing => pure False
      pruned <- transact $ do
        n <- genMVName (dropNS entry.name)
        let arity = length mask
            unpruned = ufail entry.loc "Cannot prune"
        mid' <- newHole ({ name := n, type := ty, invertible := False
                         , ambient := count id (take entry.ambient mask) } entry)
        Right (sol, deps, _) <- wrapAbstracted arity !(abstractedBy defs arity entry.type) Env.empty
                                 (\_ => pure (Right ( Meta entry.loc n mid' (kept entry.loc (cast arity) mask)
                                                   , IntMap.singleton mid' (), Nothing)))
          | Left _ => unpruned
        Admitted <- admitAndCommitWith entry.loc mid (FromHole (min arity entry.ambient)) sol (Just deps) Nothing
          | Rejected _ => unpruned
        pure ()
      pure (isRight pruned)
      where
        kept : {0 vs : Scope} -> FC -> Int -> Pruning -> List (Term vs)
        kept _ _ [] = []
        kept fc n (keep :: mask) =
          let rest = kept fc (n - 1) mask in
          if keep then Local fc (Just False) (MkIx (n - 1)) :: rest else rest

    -- An open metavariable inside a solution. Applied to a variable the
    -- solution cannot name, it is solved as one without that argument: no
    -- solution of it can use the variable. That holds only where nothing it
    -- stands under may discard it, and where every argument is a variable that
    -- stands for no value, since on a value its solution might compute the
    -- variable away.
    renameMeta : {0 inVars, outVars : Scope} ->
                 Defs -> Env Term inVars -> PartialRenaming ->
                 FC -> Name -> MetaId -> List (Closure inVars) -> Stack inVars ->
                 Renamed (Term outVars)
    renameMeta defs env pren fc n mid margs stk = do
      let loose = into InFunction pren
      whenJust pren.occurs $ \(target, reaching) =>
        if mid == target
           then refuse (case pren.place of InConstructor => Cyclic; _ => MayCycle)
           else when (isJust (IntMap.lookup mid reaching)) $ refuse MayCycle
      Just margs' <- (Just <$> traverse (renameClosure defs env loose) margs) `orElse` pruned
        | Nothing => renameNF defs env pren (NApp fc (NMeta n mid margs) stk)
      named mid
      applyStackWithFC (Meta fc n mid margs') <$> renameStack defs env loose stk
      where
        keeps : Lvl -> Maybe Bool
        keeps x = case rigidityOf env x of
          Rigid => Just (isJust (renamedIx pren x))
          Defined => Nothing

        pruned : RenameErr -> Renamed (Maybe a)
        pruned Escapes = do
          let True = pren.prunes && isNil stk && (case pren.place of InFunction => False; InCompact => False; _ => True)
            | False => refuse Escapes
          lvls <- inCore (Core.traverse (readSpineLocal defs pren.cod env) margs)
          let Just mask = Prelude.traverse (>>= keeps) lvls | Nothing => refuse Escapes
          True <- inCore (pruneMeta mask mid) | False => refuse Escapes
          pure Nothing
        pruned err = refuse err

    renameClosure : {0 inVars, outVars : Scope} ->
                    Defs -> Env Term inVars -> PartialRenaming ->
                    Closure inVars -> Renamed (Term outVars)
    renameClosure defs env pren (MkSharedClosure var _) = renameClosure defs env pren var
    renameClosure _ _ pren (MkClosure o _ EmptyL freeEnv (Local fc r@(Just False) ix)) =
      maybe (refuse Escapes) (pure . Local fc r) (renamedIx pren (outerLvl (lengthInt freeEnv) o ix))
    renameClosure defs env pren cl =
      inCore (liftNbE (evalClosureGlued ReturnsReducing defs cl)) >>= renameNF defs env pren

    renameStack : {0 inVars, outVars : Scope} ->
                  Defs -> Env Term inVars -> PartialRenaming -> Stack inVars ->
                  Renamed (List (FC, Term outVars))
    renameStack defs env pren = traverse (\(fc, cl) => (fc,) <$> renameClosure defs env pren cl)

    -- An application that can still unfold, kept as written.
    renameFolded : {0 inVars, outVars : Scope} ->
                   Defs -> Env Term inVars -> PartialRenaming ->
                   FC -> UnfoldHead inVars -> Stack inVars -> Renamed (Term outVars)
    renameFolded defs env pren fc (UHTopVar n) stk =
      applyStackWithFC (Ref fc Func n) <$> renameStack defs env pren stk
    renameFolded defs env pren fc (UHSolved n mid margs) stk = do
      whenJust pren.occurs $ \(_, reaching) =>
        when (isJust (IntMap.lookup mid reaching)) $ refuse MayCycle
      named mid
      ms <- traverse (renameClosure defs env pren) margs
      applyStackWithFC (Meta fc n mid ms) <$> renameStack defs env pren stk

    renameScope : {0 x : Name} -> {0 inVars, outVars : Scope} ->
                  Defs -> Env Term inVars -> PartialRenaming ->
                  ScopeClosure inVars -> Closure inVars -> Renamed (Term (x :: outVars))
    renameScope defs env pren (Sharing val sc) var =
      renameScope defs env pren sc (MkSharedClosure var val)
    renameScope defs env pren (Evaluating o ev env' locs sc []) var =
      renameClosure defs env pren (mkClosure o ev (ConsL var locs) env' sc)
    renameScope defs env pren sc var =
      inCore (liftNbE (applyScopeGlued ReturnsReducing defs sc var)) >>= renameNF defs env pren

    -- Reads a value back as a solution: quoting, the check that it names only
    -- variables the metavariable is applied to, the occurs check and pruning
    -- are one pass. An application that can unfold is kept as written where
    -- that is a solution, and unfolded where it is not; inside one kept as
    -- written nothing unfolds, so each is unfolded once.
    renameNF : {0 inVars, outVars : Scope} ->
               Defs -> Env Term inVars -> PartialRenaming -> NF inVars -> Renamed (Term outVars)
    renameNF defs env pren nf0 =
      inCore (liftNbE (forceNone defs defaultOpts ReturnsReducing env nf0)) >>= \case
        v@(VGlue fc hd stk _) => do
          Nothing <- inCore (liftNbE (forceStep defs ReturnsReducing v))
            | Just stepped => renameNF defs env pren stepped
          renameFolded defs env (into InCompact pren) fc hd stk `orElse` \err =>
            case pren.place of
              InCompact => refuse err
              _ => inCore (liftNbE (forceAll defs ReturnsEvery v)) >>= \case
                VGlue fc hd stk _ => renameFolded defs env (into InFunction pren) fc hd stk
                forced => renameNF defs env pren forced
        NErased fc Placeholder => pure (Erased fc Placeholder)
        NErased fc Impossible => pure (Erased fc Impossible)
        NErased fc (Dotted v) =>
          (if pren.dots then map (Erased fc . Dotted) else id) (renameNF defs env pren v)
        NPrimVal fc k => pure (PrimVal fc k)
        NType fc u => pure (TType fc u)
        NAs fc side a p => As fc side <$> renameNF defs env pren a <*> renameNF defs env pren p
        NDelayed _ LUnknown _ => refuse UnknownDelay
        NDelayed fc r v => TDelayed fc r <$> renameNF defs env (into InConstructor pren) v
        NDelay fc r ty v =>
          let read = renameClosure defs env (into InConstructor pren) . toHolesOnly in
          TDelay fc r <$> read ty <*> read v
        NForce fc r v stk =>
          applyStackWithFC . TForce fc r <$> renameNF defs env (into InVariableSpine pren) v
                                         <*> renameStack defs env (into InFunction pren) stk
        NDCon fc n tag ar stk => case literalIn stk of
          Just (m, i) => pure (natTerm fc m i)
          Nothing => applyStackWithFC (Ref fc (DataCon tag ar) n)
                       <$> renameStack defs env (into InConstructor pren) stk
        NTCon fc n ar stk =>
          applyStackWithFC (Ref fc (TyCon ar) n) <$> renameStack defs env (into InConstructor pren) stk
        NApp fc (NMeta n mid margs) stk => renameMeta defs env pren fc n mid margs stk
        NApp fc (NLocal mrig lvl _) stk => do
          let Just ix = renamedIx pren lvl | Nothing => refuse Escapes
              spine = if isNil stk then pren else case rigidityOf env lvl of
                        Rigid => into InVariableSpine pren
                        Defined => into InFunction pren
          applyStackWithFC (Local fc mrig ix) <$> renameStack defs env spine stk
        NApp fc (NRef rk n) stk =>
          let head = case rk of BoundName => InVariableSpine; StuckOn _ => InFunction in
          applyStackWithFC (Ref fc (nameTypeOf rk) n) <$> renameStack defs env (into head pren) stk
        NBind fc x b sc => do
          -- A `let`'s variable stays one to look up: it stands for a value.
          let (inBinder, inScope, bound, reads) =
                the (Place, Place, Maybe Bool, Closure inVars -> Closure inVars) $ case b of
                  Pi {} => (InConstructor, InConstructor, Just False, toSharedLets)
                  Let {} => (InFunction, AtTop, Nothing, id)
                  PLet {} => (InFunction, AtTop, Nothing, id)
                  _ => (AtTop, AtTop, Just False, toSharedLets)
          b' <- traverse (renameClosure defs env (into inBinder pren) . reads) b
          Bind fc x b' <$> renameScope defs env (liftPRen (into inScope pren)) sc
                             (MkNFClosure defaultOpts env (NApp fc (NLocal bound (MkLvl pren.cod) (BoundLvl x)) []))

    ------------------------------------------------------------------------
    -- Postponed and refused equations
    ------------------------------------------------------------------------

    -- Two values under the binders they were compared under.
    writtenUnder : {vars : Scope} -> LazyBinders vars -> Env Term vars -> NF vars -> NF vars ->
                   Core (bs : Scope ** (Env Term (bs ++ vars), Term (bs ++ vars), Term (bs ++ vars)))
    writtenUnder lbs env x y = do
      defs <- get Ctxt
      (bs ** (bdepth, env')) <- openLazyBinders defs env lbs
      tmx <- liftNbE (quoteClearedAtNbE {bound = bs} defs env bdepth x)
      tmy <- liftNbE (quoteClearedAtNbE {bound = bs} defs env bdepth y)
      pure (bs ** (env', tmx, tmy))

    postponeL : {vars : Scope} -> LazyBinders vars -> Sides -> FC -> UnifyInfo ->
                Env Term vars -> NF vars -> NF vars -> Core UnifyResult
    postponeL [] sides loc mode env x y = postponeS sides loc mode env x y
    postponeL lbs sides loc mode env x y = do
      (_ ** (env', tmx, tmy)) <- writtenUnder lbs env x y
      defs <- get Ctxt
      postponeS sides loc mode env' !(nf defs env' tmx) !(nf defs env' tmy)

    convertErrorL : {vars : Scope} -> LazyBinders vars -> Sides -> FC -> Env Term vars ->
                    NF vars -> NF vars -> Core a
    convertErrorL [] sides loc env x y = convertErrorS sides loc env x y
    convertErrorL lbs sides loc env x y = do
      (_ ** (env', tmx, tmy)) <- writtenUnder lbs env x y
      let (l, r) = oriented sides tmx tmy
      throw (CantConvert loc (gamma !(get Ctxt)) env' l r)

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
      False <- convertAt lvl !(get Ctxt) env x y | True => pure success
      case otherwise of
        Postponed => postponeL lbs InOrder loc mode env x y
        Refused   => convertErrorL lbs InOrder loc env x y

    convertOrPostpone : {vars : Scope} -> LazyBinders vars -> Int -> Sides -> UnifyInfo -> FC ->
                        Env Term vars -> NF vars -> NF vars -> Core UnifyResult
    convertOrPostpone lbs lvl sides mode loc env x1 x2 = do
      let (l, r) = oriented sides x1 x2
      if !(convertAt lvl !(get Ctxt) env l r)
         then pure success
         else postponeL lbs sides loc mode env x1 x2

    unifyInvertible : {vars : Scope} -> LazyBinders vars -> Int -> Sides -> UnifyInfo ->
                      FC -> Env Term vars -> Name -> MetaId ->
                      List (Closure vars) -> List (Closure vars) ->
                      NF vars -> List (Closure vars) ->
                      (List (FC, Closure vars) -> NF vars) -> List (FC, Closure vars) ->
                      Core UnifyResult
    unifyInvertible lbs lvl sides mode fc env mname mref margs margs' headTy held con args' = do
      defs <- get Ctxt
      Just entry <- lookupMeta mref | Nothing => ufail fc ("No such metavariable " ++ show mname)
      h :: hs <- pure (reverse margs') | [] => later
      (_, f) :: fs <- pure (reverse args') | [] => later
      Just v <- lastDomain defs !(nfClosed defs env entry.type) (margs ++ margs') | Nothing => later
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
                -- The caller may retry with the solved heads. Keep the domain
                -- obligation alive independently of that equation.
                whenJust (constraints tys) $ \cs => do
                  (_ ** (env', htm, ntm)) <- writtenUnder lbs env !(evalClosure defs h) n
                  ignore $ newConstant fc erased env' htm ntm cs
                union args heads)
        (\_ => later)
      where
        -- Inversion peels one argument. Instantiate only the prefix on the way
        -- to its domain.
        lastDomain : Defs -> NF vars -> List (Closure vars) -> Core (Maybe (NF vars))
        lastDomain d (NBind _ _ (Pi _ _ _ ty) _) [_] = Just <$> evalClosure d ty
        lastDomain d (NBind _ _ (Pi {}) sc) (a :: as) = lastDomain d !(applyScope d sc a) as
        lastDomain _ _ _ = pure Nothing

        later : Core UnifyResult
        later = postponeL lbs sides fc mode env
                  (NApp fc (NMeta mname mref margs) (map (EmptyFC,) margs')) (con args')

    unifyHoleApp : {vars : Scope} -> LazyBinders vars -> Int -> Sides -> UnifyInfo ->
                   FC -> Env Term vars -> Name -> MetaId ->
                   List (Closure vars) -> List (Closure vars) -> NF vars ->
                   Core UnifyResult
    unifyHoleApp lbs lvl sides mode loc env mname mref margs margs' tm = do
      defs <- get Ctxt
      case tm of
        NTCon nfc n a args'     => invertCon defs nfc n (NTCon nfc n a) args'
        NDCon nfc n t a args'   => invertCon defs nfc n (NDCon nfc n t a) args'
        -- A constant solution may still exist when the local head cannot be
        -- inverted.
        NApp nfc hd@(NLocal _ x _) args' => do
          Just ty <- localType defs x | Nothing => postponeApp
          tryInvert ty [] (NApp nfc hd) args'
        NApp nfc hd@(NMeta n i margs2) args2' => do
          Just mentry <- lookupMeta i | Nothing => throw (UndefinedName nfc n)
          if isPatName n || (isAssignableMeta defs.metas i mentry && mentry.invertible)
             then tryInvert !(nfClosed defs env mentry.type) margs2 (NApp nfc hd) args2'
             else postponeApp
        _ => postponeApp
      where
        postponeApp : Core UnifyResult
        postponeApp = postponeL lbs sides loc mode env
                        (NApp loc (NMeta mname mref margs) (map (EmptyFC,) margs')) tm

        localType : Defs -> Lvl -> Core (Maybe (NF vars))
        localType defs x =
          let base = lengthInt env in
          if x.unLvl < base
             then case getBinderTailAt (lvlToIx base x) env of
                    Just (MkBinderTail same shift b _) => Just <$> nfTail defs same shift env (binderType b)
                    Nothing => pure Nothing
             else case drop (cast (lvl - 1 - x.unLvl)) lbs of
                    (_, _, b) :: _ => Just <$> evalClosure defs (binderType b)
                    [] => pure Nothing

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
    -- Solving a metavariable from an equation
    ------------------------------------------------------------------------

    solveHole : {vars : Scope} -> LazyBinders vars -> Int -> UnifyInfo ->
                FC -> Env Term vars -> FC -> Name -> MetaId ->
                List (Closure vars) -> List (Closure vars) -> NF vars -> Core HoleAttempt
    solveHole lbs lvl mode loc env mfc mname mref margs margs' tmnf = do
      defs <- get Ctxt
      Just entry <- lookupMeta mref | Nothing => pure (NotAPattern False)
      let True = isAssignableMeta defs.metas mref entry && isUnsolvedMeta entry
        | False => pure (NotAPattern False)
      Just (pren, twice) <- invertSpine defs env lvl (margs ++ margs')
        | Nothing => pure (NotAPattern entry.invertible)
      dots <- isJust . openDots <$> get UST
      -- The type of a solution that names no variable given twice has to do
      -- without them as well.
      True <- maybe (pure True) (\mask => isJust <$> pruneTy defs dots mask entry.type) twice
        | False => pure (NotAPattern entry.invertible)
      let (reaching, steps) = revDirectClosure defs.frontiers mref
          arity = cast pren.dom
          num = length margs
          -- One given a variable twice may still be inverted.
          unsolved = if isJust twice then NotAPattern entry.invertible else Blocked
      when (steps > 0) $ countWork { cycleBackWalks $= (+ steps) }
      solution <- wrapAbstracted arity !(abstractedBy defs arity entry.type) Env.empty $ \_ => do
        Right (deps, tm) <- (renameNF defs env ({ occurs := Just (mref, reaching), dots := dots
                                                , prunes := umode mode == InTerm } pren) tmnf).rename IntMap.empty
          | Left err => pure (Left err)
        pure (Right (tm, deps, case (arity == num, getFn tm) of
                                 (True, Meta _ _ v _) => Just v
                                 _ => Nothing))
      noSolve <- isNoSolve mref <$> get UST
      case solution of
        Left Cyclic => do
          (_ ** (env', tm, _)) <- writtenUnder lbs env tmnf tmnf
          throw (CyclicMeta loc env' mname tm)
        Left MayCycle => pure unsolved
        found => if noSolve
          then pure (if umode mode == InLHS && isNothing twice then Answered success else unsolved)
          else case found of
            Left _ => pure unsolved
            Right (sol, deps, alias) => do
              when (isPatName entry.name) $ do
                (_ ** (env', tm, _)) <- writtenUnder lbs env tmnf tmnf
                rejectPattern mfc env' entry tm
              Admitted <- admitAndCommitWith mfc mref (FromHole (min num entry.ambient)) sol (Just deps) alias
                | Rejected _ => pure unsolved
              pure (Answered solvedHole)

    unifyHole : {vars : Scope} -> LazyBinders vars -> Int -> Sides -> UnifyInfo ->
                FC -> Env Term vars -> FC -> Name -> MetaId ->
                List (Closure vars) -> List (Closure vars) -> NF vars ->
                Core UnifyResult
    unifyHole lbs lvl sides mode loc env mfc mname mref margs margs' tmnf =
      let hole = NApp mfc (NMeta mname mref margs) (map (EmptyFC,) margs') in
      case tmnf of
        -- A delay of unknown reason matches Lazy and Inf, so an unknown solved
        -- to it would equal both: the unknown waits for the reason.
        NDelayed _ LUnknown _ => postponeL lbs sides loc mode env hole tmnf
        _ => solveHole lbs lvl mode loc env mfc mname mref margs margs' tmnf >>= \case
          Answered res => pure res
          Blocked => postponeL lbs sides loc mode env hole tmnf
          NotAPattern True => unifyHoleApp lbs lvl sides mode loc env mname mref margs margs' tmnf
          NotAPattern False => convertOrPostpone lbs lvl sides mode loc env hole tmnf

    -- One metavariable applied to two lists of variables that stand for no
    -- value: its solution uses none of the arguments that differ.
    intersectHoles : {vars : Scope} -> LazyBinders vars -> Int -> UnifyInfo -> FC -> Env Term vars ->
                     FC -> Name -> MetaId -> MetaEntry ->
                     List (Closure vars) -> List (FC, Closure vars) ->
                     FC -> List (Closure vars) -> List (FC, Closure vars) ->
                     Core UnifyResult
    intersectHoles lbs lvl mode loc env xfc mname mid entry xargs xargs' yfc yargs yargs' =
      if entry.invertible || umode mode == InSearch
         then unifyArgsL lbs lvl mode loc env (xargs ++ map snd xargs') (yargs ++ map snd yargs')
         else do
           let True = isNil xargs' && isNil yargs' && umode mode == InTerm | False => blocked
           Just mask <- agreeing !(get Ctxt) xargs yargs | Nothing => blocked
           if all id mask then pure success else do
             True <- pruneMeta mask mid | False => blocked
             pure solvedHole
      where
        blocked : Core UnifyResult
        blocked = convertOrPostpone lbs lvl InOrder mode loc env
                    (NApp xfc (NMeta mname mid xargs) xargs') (NApp yfc (NMeta mname mid yargs) yargs')

        agreeing : Defs -> List (Closure vars) -> List (Closure vars) -> Core (Maybe Pruning)
        agreeing _ [] [] = pure (Just [])
        agreeing defs (x :: xs) (y :: ys) = do
          Just (MkLvl i) <- readSpineLocal defs lvl env x | Nothing => pure Nothing
          Just (MkLvl j) <- readSpineLocal defs lvl env y | Nothing => pure Nothing
          case (rigidityOf env (MkLvl i), rigidityOf env (MkLvl j)) of
            (Rigid, Rigid) => map ((i == j) ::) <$> agreeing defs xs ys
            _ => pure Nothing
        agreeing _ _ _ = pure Nothing

    -- Of two metavariables the one applied to more is solved, or the other
    -- where that one cannot be.
    flexFlexHoles : {vars : Scope} -> LazyBinders vars -> Int -> UnifyInfo -> FC -> Env Term vars ->
                    FC -> Name -> MetaId -> List (Closure vars) -> List (FC, Closure vars) ->
                    FC -> Name -> MetaId -> List (Closure vars) -> List (FC, Closure vars) ->
                    Core UnifyResult
    flexFlexHoles lbs lvl mode loc env xfc xn xi xargs xargs' yfc yn yi yargs yargs' = do
      let x = NApp xfc (NMeta xn xi xargs) xargs'
          y = NApp yfc (NMeta yn yi yargs) yargs'
          solveX = unifyHole lbs lvl InOrder mode loc env xfc xn xi xargs (map snd xargs') y
          solveY = unifyHole lbs lvl Swapped mode loc env yfc yn yi yargs (map snd yargs') x
      if umode mode == InMatch then (if isPatName xn then solveY else solveX) else do
        True <- solvable xn xi | False => solveY
        True <- solvable yn yi | False => solveX
        if length xargs + length xargs' >= length yargs + length yargs'
           then solveHole lbs lvl mode loc env xfc xn xi xargs (map snd xargs') y `orBy` solveY
           else solveHole lbs lvl mode loc env yfc yn yi yargs (map snd yargs') x `orBy` solveX
      where
        solvable : Name -> MetaId -> Core Bool
        solvable n i = do
          defs <- get Ctxt
          Just entry <- lookupMeta i | Nothing => pure False
          pure (isAssignableMeta defs.metas i entry && isUnsolvedMeta entry
                && not (isNoSolve i !(get UST)) && not (isPatName n))

        orBy : Core HoleAttempt -> Core UnifyResult -> Core UnifyResult
        orBy first second = speculate [] first >>= \case
          Threw err => throw err
          Gave (Answered res) end => adopt [] end *> pure res
          _ => second

    ------------------------------------------------------------------------
    -- Unification by structure. `lvl` is the next level no value names yet.
    ------------------------------------------------------------------------

    isCanonical : NF vs -> Bool
    isCanonical (NBind {}) = True
    isCanonical (NDCon {}) = True
    isCanonical (NTCon {}) = True
    isCanonical (NPrimVal {}) = True
    isCanonical (NType {}) = True
    isCanonical _ = False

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

    unifyBothAppsL : {vars : Scope} -> LazyBinders vars -> Int -> UnifyInfo -> FC -> Env Term vars ->
                     FC -> NHead vars -> List (FC, Closure vars) ->
                     FC -> NHead vars -> List (FC, Closure vars) -> Core UnifyResult
    unifyBothAppsL lbs _ _ loc env xfc (NLocal xr x xp) [] yfc (NLocal yr y yp) [] =
      if x.unLvl == y.unLvl then pure success
        else convertErrorL lbs InOrder loc env (NApp xfc (NLocal xr x xp) []) (NApp yfc (NLocal yr y yp) [])
    unifyBothAppsL lbs lvl mode@(MkUnifyInfo _ InTerm) loc env xfc (NLocal xr x xp) xargs yfc (NLocal yr y yp) yargs =
      if x.unLvl == y.unLvl
         then unifyArgsL lbs lvl mode loc env (map snd xargs) (map snd yargs)
         else case (rigidityOf env x, rigidityOf env y) of
                (Rigid, Rigid) =>
                  convertErrorL lbs InOrder loc env (NApp xfc (NLocal xr x xp) xargs) (NApp yfc (NLocal yr y yp) yargs)
                _ => postponeL lbs InOrder loc mode env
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
           Just _ <- bothLocal !(get Ctxt) hdx hdx | Nothing => byArgs
           recover [] byArgs $ \err =>
             if !(convertAt lvl !(get Ctxt) env (NApp xfc fx xargs) (NApp yfc (NRef xt hdx) yargs))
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
        let arg = freshLvlClosure x loc env (MkLvl lvl)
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
            txtm <- undotted !(liftNbE (quoteClearedAtNbE {bound = bs} defs env bdepth txNF))
            tytm <- undotted !(liftNbE (quoteClearedAtNbE {bound = bs} defs env bdepth tyNF))
            c <- newConstant loc erased env'
                   (Bind xfc x (Lam fcy cy Explicit txtm) (Local xfc Nothing (MkIx 0)))
                   (Bind xfc x (Pi fcy cy Explicit txtm) (weaken tytm)) cs
            let env'' = extend x (Pi fcy cy Explicit txtm) env'
            tscx <- applyScope defs scx arg
            xn <- genVarName (known Kx)
            tscy <- applyScope defs scy (toClosure defaultOpts env (Ref loc Bound xn))
            tmx <- liftNbE (quoteClearedAtNbE {bound = x :: bs} defs env (bdepth + 1) tscx)
            rawY <- liftNbE (quoteClearedAtNbE {bound = bs} defs env bdepth tscy)
            let cApp = App loc (weaken c) (Local loc Nothing (MkIx 0))
                tmy  = substName xn cApp (weaken rawY)
            cs' <- unifyTerm Ordinary (lower mode) loc env'' tmx tmy
            union ci !(union ct cs')
      (Lam _ cx ix tx, Lam _ cy iy ty) => do
        Just ci <- checkHeader cx ix cy iy | Nothing => err
        ct <- unifyClosureL lbs lvl (lower mode) loc env tx ty
        defs <- get Ctxt
        let arg = freshLvlClosure x loc env (MkLvl lvl)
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
      if !(convertAt lvl !(get Ctxt) env x y)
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
    -- Only try stripping as patterns as a last resort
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
      if isHoleApp other
         then if !(convertAt lvl !(get Ctxt) env tmx tmy)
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
    unifyNF mode loc env = unifyNFL [] (lengthInt env) mode loc env

    unifyNFLazy : {vars : Scope} -> UnifyInfo -> FC -> Env Term vars -> NF vars -> NF vars -> Core UnifyResult
    unifyNFLazy mode loc env x y = case (x, y) of
      (NDelayed _ r tmx, NDelayed _ r' tmy) => do
        vs <- unifyNF (lower mode) loc env tmx tmy
        pure ({ addLazy := if compatible r r' then NoLazy else Redelay r r' } vs)
      (NDelayed _ r tmx, tmy) =>
        if isHoleApp tmy && not (umode mode == InMatch)
           then postpone loc mode env x tmy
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
      if !(convertClearedAt lvl defs env x0 y0) then pure success
        else case (isHoleApp x0, isHoleApp y0) of
        (True, True)  => unifyNFL lbs lvl mode loc env !(evalClosure defs x) !(evalClosure defs y)
        (True, False) => oneHole defs InOrder x0 y0
        (False, True) => oneHole defs Swapped x0 y0
        _             => unifyFull defs x0 y0
      where
        tryMeta : NF vars -> NF vars -> (() -> Core UnifyResult) -> Core UnifyResult
        tryMeta a b retryFn = do
          -- Both attempts start at the same store. If unfolding also blocks,
          -- retain the original equation and only its own dependencies.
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
          case (isHoleApp a, isHoleApp b) of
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
              if !(convertClearedAt lvl defs env l r) then pure success else unifyFull defs x0 y0
            WithheldHole => unifyFull defs x0 y0

    ------------------------------------------------------------------------
    -- The one writer of solutions
    ------------------------------------------------------------------------

    dischargeObs : List TypeObligation -> Core ()
    dischargeObs = traverse_ $ \case
      UnknownHead _ => pure ()
      MkTypeObligation ofc oenv got exp => do
        ures <- unifyNF inTerm ofc oenv exp got
        when (isJust (constraints ures)) $
          throw (GenericMsg ofc "Unresolved obligation while checking solution")

    ticketQTT : FC -> (ambient : Nat) -> ClosedTerm -> MetaEntry -> Core (List TypeObligation)
    ticketQTT loc ambient rhs entry =
      checkSolutionQTT loc (if isErased entry.rig then erased else linear) ambient rhs entry.type

    -- What reaches a metavariable, unless it can be reached from `deps`.
    acyclic : MetaId -> (deps : IntMap ()) -> (revises : Bool) -> Core (Maybe (IntMap ()))
    acyclic mid deps revises = do
      defs <- get Ctxt
      let found = checkCycleAndRev defs.frontiers mid deps revises
      when (found.steps > 0) $ countWork { cycleBackWalks $= (+ found.steps) }
      pure (if found.isCyclic then Nothing else Just found.revClosure)

    -- Writes a solution that is well typed, uses its variables as often as the
    -- metavariable may, and does not reach the metavariable. Where that waits
    -- for open metavariables the solution is written and its check queued;
    -- the queue is emptied before the declaration ends.
    admitAndCommitWith : FC -> MetaId -> SolutionKind -> ClosedTerm ->
                         Maybe (IntMap ()) -> Maybe MetaId -> Core AdmitResult
    admitAndCommitWith loc mref kind rhs knownDeps aliasCand = do
      defs <- get Ctxt
      ust <- get UST
      let False = isNoSolve mref ust
        | True => pure (Rejected "Target metavariable is in noSolve")
      Just entry <- lookupMeta mref | Nothing => pure (Rejected "Target metavariable not found")
      let True = isLocalMeta defs.metas mref && matchesMetaKind kind entry
        | False => pure (Rejected "Target metavariable state does not match writer kind")
      Just reaching <- acyclic mref deps (isRevisionKind kind)
        | Nothing => pure (Rejected "Cyclic metavariable solution")
      NeedsFullQTT <- (if inferred then fastCheckQTT entry.rig rhs entry.type else pure NeedsFullQTT)
        | FastAdmitted => commitWrite entry reaching *> pure Admitted
        | QttRejected err => pure (Rejected (describeError err))
      Right obs <- catch (Right <$> ticketQTT loc (ambient entry) rhs entry) (pure . Left)
        | Left err => pure (Rejected (describeError err))
      if isNil obs then commitWrite entry reaching *> pure Admitted
        else if any isUnknownHead obs || (inferred && isNothing ust.openDots && not (isLinear entry.rig)
                                          && not (hasLinearPi entry.type))
        then do
          commitWrite entry reaching
          enqueuePendingQtt (MkPendingQtt loc mref (ambient entry) rhs entry.type obs)
          pure Admitted
        else map (either (Rejected . describeError) (const Admitted)) $ transact $ do
          dischargeObs obs
          Just now <- lookupMeta mref
            | Nothing => throw (GenericMsg loc "Target metavariable vanished during obligation check")
          unless (matchesMetaKind kind now) $
            throw (GenericMsg loc "Target metavariable state changed during obligation check")
          Just reaching <- acyclic mref deps (isRevisionKind kind)
            | Nothing => throw (GenericMsg loc "Cyclic metavariable solution after obligation check")
          when (now.type /= entry.type) $ do
            [] <- ticketQTT loc (ambient entry) rhs now
              | _ => throw (GenericMsg loc "Unresolved type after solution discharge")
            pure ()
          commitWrite now reaching
      where
        deps : IntMap ()
        deps = fromMaybe (termMetas IntMap.empty rhs) knownDeps

        -- A solution unification found, not one a search or elaborator made.
        inferred : Bool
        inferred = case kind of
          FromHole _ => True
          FromRevision _ => True
          _ => False

        ambient : MetaEntry -> Nat
        ambient entry = case kind of
          FromHole n => n
          FromRevision n => n
          FromGuess n => n
          FromDelayed n => n
          FromSearch => entry.ambient

        resolveAlias : MetaId -> Core (Maybe MetaId)
        resolveAlias v = do
          let False = v == mref | True => pure Nothing
          Just ve <- lookupMeta v | Nothing => pure Nothing
          pure (v <$ guard (aliasableMeta ve))

        commitWrite : MetaEntry -> IntMap () -> Core ()
        commitWrite cur reaching = do
          clearPendingQttFor mref
          aliasOpt <- if inferred then maybe (pure Nothing) resolveAlias aliasCand else pure Nothing
          let transparent = case kind of
                FromSearch => False
                FromGuess _ => True
                FromDelayed _ => True
                _ => case solutionReduction rhs of
                       ReduceInline => not (isUserName cur.name)
                       KeepShared => False
              newDeps = IntMap.keys deps
          solveMetaCtxt mref rhs newDeps transparent
          defs <- get Ctxt
          let (evicted, frontiers') =
                if isRevisionKind kind
                   then onMetaRevised mref (directDepsOf cur) newDeps reaching defs.frontiers
                   else onMetaSolved mref (directDepsOf cur) newDeps defs.frontiers
          put Ctxt ({ frontiers := frontiers' } defs)
          when (evicted > 0) $ countWork { frontierEvictions $= (+ evicted) }
          if isGuessKind kind
             then removeGuess mref
             else maybe (removeHole mref) (aliasHole mref) aliasOpt

export
Unify NF where
  unify = unifyNF
  unifyWithLazy = unifyNFLazy

export
Unify Term where
  unify = unifyTerm Ordinary
  unifyWithLazy = unifyTerm LazyAware

export
Unify Closure where
  unify mode loc env = unifyClosureL [] (lengthInt env) mode loc env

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

-- A checked argument as a solution, where it names only what `ren` maps.
renameTermInSpine : {0 inVars, outVars : Scope} ->
                    (dots : Bool) -> (dom : Int) -> IntMap Int -> Term inVars -> Maybe (Term outVars)
renameTermInSpine dots dom ren = go 0
  where
    go : {0 iv, ov : Scope} -> Int -> Term iv -> Maybe (Term ov)
    go d (Local fc mrig (MkIx i)) = Local fc mrig . MkIx <$>
      (if i < d then Just i else (\pos => d + (dom - pos - 1)) <$> IntMap.lookup (i - d) ren)
    go _ (Ref fc nt n) = Just (Ref fc nt n)
    go d (Meta fc n mid xs) = Meta fc n mid <$> traverse (go d) xs
    go d (Bind fc x b sc) = Bind fc x <$> traverse (go d) b <*> go (d + 1) sc
    go d (App fc f a) = App fc <$> go d f <*> go d a
    go d (As fc s a p) = As fc s <$> go d a <*> go d p
    go d (TDelayed fc r t) = TDelayed fc r <$> go d t
    go d (TDelay fc r ty a) = TDelay fc r <$> go d ty <*> go d a
    go d (TForce fc r t) = TForce fc r <$> go d t
    go _ (PrimVal fc c) = Just (PrimVal fc c)
    go _ (Erased fc Placeholder) = Just (Erased fc Placeholder)
    go _ (Erased fc Impossible) = Just (Erased fc Impossible)
    go d (Erased fc (Dotted t)) = (if dots then map (Erased fc . Dotted) else id) (go d t)
    go _ (TType fc u) = Just (TType fc u)

-- Keeps the exact argument its elaborator checked, including as-patterns.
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
      wrapped <- wrapAbstracted arity !(abstractedBy defs arity entry.type) Env.empty $ \_ => pure $
        case renameTermInSpine dots dom ren rhs of
          Nothing => Left Escapes
          Just tm => Right (tm, termMetas IntMap.empty tm, case getFn tm of Meta _ _ v _ => Just v; _ => Nothing)
      res <- case wrapped of
        Right (sol, deps, alias) =>
          admitAndCommitWith fc mid (solutionFor entry (min arity entry.ambient)) sol (Just deps) alias
        Left _ => do
          -- Only the original complete argument spine can use a refinement.
          -- Keep its equation on both sides of the typing judgement.
          let Just ty = inEnvDropLets env entry.type | Nothing => pure (Rejected "Solution escapes metavariable domain")
          let True = length args == entry.ambient && entry.type == abstractEnvTypePruned fc env ty &&
                     args == getArgs (applyTo fc (Meta fc entry.name mid []) env)
            | False => pure (Rejected "Solution escapes metavariable domain")
          let (closedBody, amb) = mkConstantCount fc env !(if dots then pure rhs else undotted rhs)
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

-- An unknown made invertible unifies differently, so the searches whose
-- retry unifies with it are retried (`madeInvertible`). One already
-- invertible changed nothing: a retry would only fail as the last did.
export
setInvertible : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} -> FC -> MetaId -> Core ()
setInvertible fc mid = do
  defs <- get Ctxt
  Just entry <- lookupMeta mid | Nothing => ufail fc ("No such metavariable " ++ show mid)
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
              else unifyClosureL [] (lengthInt env) (lower mode) loc env
                     (MkNFClosure defaultOpts env x) (MkNFClosure defaultOpts env y)
        -- Another guess may share `c`, and must still see it open if it is
        -- postponed again.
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
         let mty = entry.type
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
         let mty = entry.type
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

    -- Apply the coercion under exactly the lambdas and refinements that
    -- mkConstantCount closed over. A shorter prefix is an inconsistent guess.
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
        case tyNF of
          NBind tfc _ pb@(Pi {}) psc => do
            pdomTm <- quoteType defs env (binderType pb)
            pinfoTm <- traverse (quoteType defs env) (piInfo pb)
            let pbTm = Pi tfc (multiplicity pb) pinfoTm pdomTm
                env' = extend n pbTm env
            scNF <- applyScope defs psc (freshLvlClosure n tfc env (MkLvl (lengthInt env)))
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
          inner <- case tyNF of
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

    -- A search that failed and changed nothing waits for an unknown its
    -- goal reaches to change, since until then a retry fails the same way.
    -- One that failed in the round that tries default hints is tried
    -- without them in the next, and does not wait.
    stillWaits : ClosedTerm -> Core Bool
    stillWaits mty = do
      case smode of
        Defaults => pure ()
        _        => unknownsOf WithTypeDeps mty >>= waitOn hid
      pure False

    -- A search that grows through unknowns may end once a later round
    -- fixes them, so it waits as a determining argument's does; at the last
    -- chance, the end of the declaration's elaboration, nothing more will be
    -- fixed, and the program is refused. With every part known, no later
    -- round changes it, and the program is refused at once.
    grown : ClosedTerm -> Grown -> Core Bool
    grown mty g = case g.growth of
      ThroughUnknowns => case smode of LastChance => refuse g; _ => stillWaits mty
      Settled         => refuse g

    failed : ClosedTerm -> Error -> Core Bool
    -- The determining unknown is made invertible, then the search waits
    -- across solver calls: until an unknown its goal reaches changes, a
    -- retry reads the same determining positions and fails the same way.
    -- The determining unknown's class carries it (`Waits`): an alias of
    -- that unknown leaves it failing the same way, and retries nothing.
    failed mty (DeterminingArg _ _ i _ _) = do
      setInvertible loc i
      unknownsOf WithTypeDeps mty >>= waitDetermined hid i
      pure False
    failed mty err = case smode of
      LastChance => throw err
      _ => case innermost err of
             UndefinedName {} => do defs <- get Ctxt; throw (CantSolveGoal loc (gamma defs) Env.empty mty (Just err))
             _                => stillWaits mty

-- First round retries every non-determined guess (`retryAll`); each subsequent
-- round semi-naively retries only guesses woken by a changed unknown or created
-- mid-round, walking past `past` in ascending ID order.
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
  Just now <- lookupMeta p.metaId
    | Nothing => throw (GenericMsg p.loc "Solved metavariable vanished before its check")
  Just _ <- acyclic p.metaId (fromList (map (, ()) (directDepsOf now))) True
    | Nothing => throw (GenericMsg p.loc "Cyclic metavariable solution")
  when (now.type /= p.checkedTy || any isUnknownHead p.obligations) $ do
    [] <- ticketQTT p.loc p.ambient p.rhs now
      | _ => throw (GenericMsg p.loc "Unresolved type in a solution")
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
