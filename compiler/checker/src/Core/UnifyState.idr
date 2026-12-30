-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady

module Core.UnifyState

import Core.Case.CaseTree
import Core.Context.Log
import Core.Env
import Core.Normalise
import Core.Value

import Data.IORef
import Data.List.Quantifiers

import Libraries.Data.IntMap
import Libraries.Data.NameMap
import Libraries.Data.UnionFind
import Libraries.Data.WithDefault

import Libraries.Data.SnocList.SizeOf

%default covering

public export
data Constraint : Type where
     -- An unsolved constraint, noting two terms which need to be convertible
     -- in a particular environment
     MkConstraint : {vars : _} ->
                    FC ->
                    (withLazy : Bool) ->
                    (env : Env Term vars) ->
                    (x : NF vars) -> (y : NF vars) ->
                    Constraint

||| The constraints a unification postponed, at least one, in the order they
||| were postponed. Each is made fresh where it is postponed and reaches
||| exactly one result, so two results never share one: joining them is one
||| step, with no repeat to look for.
public export
data Postponed = One Int | Both Postponed Postponed

||| The constraints' numbers, in the order they were postponed.
export
postponedIds : Postponed -> List Int
postponedIds p = idsOnto p []
  where
    idsOnto : Postponed -> List Int -> List Int
    idsOnto (One c) rest = c :: rest
    idsOnto (Both x y) rest = idsOnto x (idsOnto y rest)

||| The constraints still present in the store (resolved constraints are
||| deleted by `deleteConstraint`).
export
stillOpen : IntMap Constraint -> Postponed -> Maybe Postponed
stillOpen store (One c) = const (One c) <$> lookup c store
stillOpen store (Both xs ys)
    = case (stillOpen store xs, stillOpen store ys) of
           (Just xs', Just ys') => Just (Both xs' ys')
           (xs', Nothing) => xs'
           (Nothing, ys') => ys'

-- a constraint on the LHS arising from checking an argument in a position
-- where we expect a polymorphic type. If, in the end, the expected type is
-- polymorphic but the argument is concrete, then the pattern match is too
-- specific
public export
data PolyConstraint : Type where
     MkPolyConstraint : {vars : _} ->
                        FC -> Env Term vars ->
                        (arg : Term vars) ->
                        (expty : NF vars) ->
                        (argty : NF vars) -> PolyConstraint

-- Explanation for why an elaborator has been delayed. It's helpful to know
-- the reason for a delay (I wish airlines and train companies knew this)
-- because it means we can choose to run only a subset (e.g. it's sometimes
-- useful to just retry the case blocks) and because we can run them in the
-- order that prioritises the best error messages.
public export
data DelayReason
      = CaseBlock
      | Ambiguity
      | RecordUpdate
      | Rewrite
      | LazyDelay

public export
Eq DelayReason where
  CaseBlock == CaseBlock = True
  Ambiguity == Ambiguity = True
  RecordUpdate == RecordUpdate = True
  Rewrite == Rewrite = True
  LazyDelay == LazyDelay = True
  _ == _ = False

public export
Ord DelayReason where
  compare x y = compare (tag x) (tag y)
    where
      -- Ordering prioritises the most informative error messages first.
      tag : DelayReason -> Int
      tag CaseBlock = 1
      tag Ambiguity = 2
      tag LazyDelay = 3
      tag RecordUpdate = 4
      tag Rewrite = 5

data WaitHome = ParkWaiting | ParkDetermined

stripTok : (FC, Name, Int) -> (FC, Name)
stripTok (fc, nm, _) = (fc, nm)

||| Pending guesses partitioned across three disjoint maps (`ready`, `waiting`,
||| `determined`) with exact `guessesHeld` count. `waiting` and `determined`
||| stamp each entry with a monotonic `nextWait` epoch so stale memberships in
||| `Waits` from earlier waits, cancellations, or resolved guesses are ignored.
export
record Guesses where
  constructor MkGuesses
  ready : IntMap (FC, Name)
  waiting : IntMap (FC, Name, Int)
  determined : IntMap (FC, Name, Int)
  guessesHeld : Nat
  nextWait : Int

||| Whether `i` is a guess, in whichever home.
export
isGuess : Int -> Guesses -> Bool
isGuess i gs = isJust (lookup i gs.ready) || isJust (lookup i gs.waiting)
                 || isJust (lookup i gs.determined)

||| Every guess, by its name's id.
export
allGuesses : Guesses -> IntMap (FC, Name)
allGuesses gs = mergeLeft gs.ready
                  (mergeLeft (map stripTok gs.waiting) (map stripTok gs.determined))

||| How many guesses there are.
export
guessCount : Guesses -> Nat
guessCount gs = gs.guessesHeld

nextIn : Maybe Int -> IntMap a -> Maybe (Int, a)
nextIn Nothing m = leastEntry m
nextIn (Just k) m = lookupAbove k m

earlierEntry : Maybe (Int, a) -> Maybe (Int, a) -> Maybe (Int, a)
earlierEntry Nothing later = later
earlierEntry first Nothing = first
earlierEntry (Just (i, x)) (Just (j, y)) = if i <= j then Just (i, x) else Just (j, y)

||| Next ready guess strictly past `after`.
export
nextReady : Maybe Int -> Guesses -> Maybe (Int, (FC, Name))
nextReady after gs = nextIn after gs.ready

||| Next guess eligible in a `Defaults` round (`ready` or `determined`) past `after`.
export
nextForDefaults : Maybe Int -> Guesses -> Maybe (Int, (FC, Name))
nextForDefaults after gs
    = earlierEntry (nextIn after gs.ready)
                   (map (\(i, entry) => (i, stripTok entry)) (nextIn after gs.determined))

oneTaken : Nat -> Nat
oneTaken (S n) = n
oneTaken Z = Z

-- Remove `i` from whichever map holds it, returning its `(FC, Name)` without
-- changing `guessesHeld` (callers adjust `guessesHeld` only when adding/deleting).
takeAny : Int -> Guesses -> Maybe ((FC, Name), Guesses)
takeAny i gs
    = case lookup i gs.ready of
           Just at => Just (at, { ready $= delete i } gs)
           Nothing => case lookup i gs.waiting of
             Just entry => Just (stripTok entry, { waiting $= delete i } gs)
             Nothing => case lookup i gs.determined of
               Just entry => Just (stripTok entry, { determined $= delete i } gs)
               Nothing => Nothing

insertReady : Int -> (FC, Name) -> Guesses -> Guesses
insertReady i at gs
    = case takeAny i gs of
           Just (_, rest) => { ready $= insert i at } rest
           Nothing => { ready $= insert i at, guessesHeld $= S } gs

deleteGuess : Int -> Guesses -> Guesses
deleteGuess i gs
    = maybe gs (\(_, rest) => { guessesHeld $= oneTaken } rest) (takeAny i gs)

parkGuess : WaitHome -> Int -> Guesses -> Maybe (Int, Guesses)
parkGuess home i gs
    = case takeAny i gs of
           Nothing => Nothing
           Just ((fc, nm), rest) =>
             let tok = gs.nextWait
                 placed = case home of
                               ParkWaiting => { waiting $= insert i (fc, nm, tok) } rest
                               ParkDetermined => { determined $= insert i (fc, nm, tok) } rest in
             Just (tok, { nextWait := tok + 1 } placed)

||| Searches a class of unknowns holds back, mapping each guess ID to the
||| latest wait-epoch token registered for it, with exact cardinality for
||| union-by-size merges.
export
record Held where
  constructor MkHeld
  searches : IntMap Int
  count : Nat

-- Join the smaller `Held` into the larger, keeping the newest epoch token on
-- duplicate keys and maintaining exact `count`.
joinInto : Held -> Held -> Held
joinInto from to = foldl add to (IntMap.toList from.searches)
  where
    add : Held -> (Int, Int) -> Held
    add h (g, tok) = case lookup g h.searches of
                          Just old => if tok > old then MkHeld (insert g tok h.searches) h.count else h
                          Nothing => MkHeld (insert g tok h.searches) (S h.count)

export
Semigroup Held where
  a <+> b = if a.count <= b.count then joinInto a b else joinInto b a

export
Monoid Held where
  neutral = MkHeld IntMap.empty 0

-- One search held back at wait epoch `tok`.
heldOne : Int -> Int -> Held
heldOne g tok = MkHeld (singleton g tok) 1

||| What a class of unknowns holds back, by what a change of it does to
||| each search. `carried`: the searches that failed on a determining
||| argument the class's unsolved unknown heads. The determining check
||| reads that head alone (`AutoSearch.concrete`): an unsolved unknown that
||| is no implicitly bound hole fails it, and the failure's one effect makes
||| the unknown invertible. So an alias, the unknown solved as an
||| application of another unsolved unknown that is no implicitly bound hole
||| and is invertible already, leaves them failing the same way at the same
||| position (the positions before it stay concrete, and every reduction
||| stuck on the one is stuck on the other): they go on waiting, on the
||| class the two make one, and only a solution that is no alias retries
||| them. `woken`: every other wait, whose retry runs the unifier, where the
||| alias's spine, invertibility or exclusion from solving may differ from
||| the unknown's: any change to the class retries them.
export
record Waits where
  constructor MkWaits
  carried : Held
  woken : Held

export
Semigroup Waits where
  a <+> b = MkWaits (a.carried <+> b.carried) (a.woken <+> b.woken)

export
Monoid Waits where
  neutral = MkWaits neutral neutral

||| Active no-solve guards storing extra nesting depth (`Z` = 1 active owner,
||| `S k` = `S (S k)` active owners). Presence in the map is equivalent to
||| being guarded, so a stale zero-count entry is unrepresentable.
export
data NoSolve : Type where
  MkNoSolve : IntMap Nat -> NoSolve

||| A delayed elaborator captures which holes must be guarded, independently of depth.
export
data NoSolveGuard : Type where
  MkNoSolveGuard : List Int -> NoSolveGuard

emptyNoSolve : NoSolve
emptyNoSolve = MkNoSolve empty

public export
record UState where
  constructor MkUState
  holes : IntMap (FC, Name) -- All metavariables with no definition yet.
                            -- 'Int' is the 'Resolved' name
  guesses : Guesses
  currentHoles : IntMap (FC, Name) -- Holes introduced this elaboration session
  delayedHoles : List (List (Int, (FC, Name)))
                                   -- The holes each elaboration left, latest
                                   -- first. `holes` says which are still open
  constraints : IntMap Constraint -- map for finding constraints by ID
  noSolve : NoSolve -- Names not to solve
                      -- If we're checking an LHS, then checking an argument can't
                      -- solve its own type, or we might end up with something
                      -- less polymorphic than it should be
  polyConstraints : List PolyConstraint -- constraints which need to be solved
                      -- successfully to check an LHS is polymorphic enough
  dotConstraints : List (Name, DotReason, Constraint) -- dot pattern constraints
  openDots : Maybe (List Int) -- Made, solved or retyped since the pattern being checked got a dot
  nextName : Int
  blockOrdinals : NameMap Nat -- per definition, the blocks named in it
  nextConstraint : Int
  -- Alias-equivalence classes of unknowns with the searches waiting on them (`Waits`).
  waits : UnionFind Waits
  -- Monotonic revision counter bumped on every solve, alias, or invertibility/noSolve change.
  solvedCount : Int
  -- Monotonic ticket-validity epoch bumped on every UST or tracked hole mutation
  -- (including withNoSolve, clearGuesses, closeDots, constraint and entry edits).
  epoch : Int
  -- Number of ambient environment binders wrapped around each open entry.
  ambientVars : IntMap Nat
  -- Unforgeable solver-instance identity allocated lazily on first ticket
  -- admission. Distinct across fresh `initUState` worlds and rolled back on
  -- aborted `speculate` branches.
  solverWorld : Maybe (IORef Bool)

export
initUState : UState
initUState = MkUState
  { holes = empty
  , guesses = MkGuesses empty empty empty 0 0
  , currentHoles = empty
  , delayedHoles = []
  , constraints = empty
  , noSolve = emptyNoSolve
  , polyConstraints = []
  , dotConstraints = []
  , openDots = Nothing
  , nextName = 0
  , blockOrdinals = empty
  , nextConstraint = 0
  , waits = UnionFind.empty
  , solvedCount = 0
  , epoch = 0
  , ambientVars = IntMap.empty
  , solverWorld = Nothing
  }

export
data UST : Type where

||| Current monotonic solver epoch used to bind solution tickets.
export
currentEpoch : {auto u : Ref UST UState} -> Core Int
currentEpoch = epoch <$> get UST

||| Advance the monotonic solver epoch after an external hole-metadata edit.
export
bumpEpoch : {auto u : Ref UST UState} -> Core ()
bumpEpoch = update UST { epoch $= (+ 1) }

||| Opaque runtime identity of one live `UST` solver world, complementing
||| `Core.Context.ContextWorld`.
export
data SolverWorld : Type where
  MkSolverWorld : IORef Bool -> SolverWorld

sameSolverRef : IORef Bool -> IORef Bool -> Core Bool
sameSolverRef r₁ r₂ = coreLift $ do
  prev <- readIORef r₁
  let probe = not prev
  writeIORef r₁ probe
  seen <- readIORef r₂
  writeIORef r₁ prev
  pure (seen == probe)

||| Capture the unforgeable identity of the live `UST` solver world.
export
currentSolverWorld : {auto u : Ref UST UState} -> Core SolverWorld
currentSolverWorld = do
  ust <- get UST
  case ust.solverWorld of
       Just r => pure (MkSolverWorld r)
       Nothing => do
         r <- coreLift (newIORef False)
         update UST { solverWorld := Just r }
         pure (MkSolverWorld r)

||| Verify that a `SolverWorld` belongs to the live `UState`.
export
matchesSolverWorld : UState -> SolverWorld -> Core Bool
matchesSolverWorld ust (MkSolverWorld r₁) =
  case ust.solverWorld of
       Nothing => pure False
       Just r₂ => sameSolverRef r₁ r₂

-- Elaborators which we need to try again later, because we didn't have
-- enough type information to elaborate successfully yet, live in a cell of
-- their own, beside the unification state and saved and restored with it.
-- A delayed elaborator is a function given that cell when it is retried,
-- since retrying it may delay more: if it captured the cell instead, the
-- cell would hold closures that hold the cell, and the cell's type would
-- reach itself. Nothing else in the cell or in what its closures capture
-- leads back to it.
export
data DLY : Type where

public export
data DelayedElab : Type where
     MkDelayedElab : (Ref DLY (List (DelayReason, Int, NameMap (), DelayedElab)) ->
                      (ClosedTerm -> Core ()) ->
                      Core (Core ())) ->
                     DelayedElab

-- The 'Int' is the resolved name of the hole the elaborator will fill.
-- NameMap () is the set of local hints at the point of delay
public export
DelayedElabs : Type
DelayedElabs = List (DelayReason, Int, NameMap (), DelayedElab)

export
runDelayedElab : {auto dl : Ref DLY DelayedElabs} ->
                 DelayedElab -> (ClosedTerm -> Core ()) -> Core (Core ())
runDelayedElab {dl} (MkDelayedElab elab) publish = elab dl publish

export
resetNextVar : {auto u : Ref UST UState} ->
               Core ()
resetNextVar = update UST { nextName := 0 }

freshMN : {auto u : Ref UST UState} -> Ident -> Core Name
freshMN root
    = do ust <- get UST
         put UST ({ nextName $= (+1) } ust)
         pure (MN root (nextName ust))

-- Generate a global name based on the given root, in the file's namespace
export
genName : {auto c : Ref Ctxt Defs} ->
          {auto u : Ref UST UState} ->
          Ident -> Core Name
genName root
    = do mn <- freshMN root
         defs <- get Ctxt
         pure (NS (ownNS defs) mn)

-- Generate a global name based on the given name, in the current namespace
export
genMVName : {auto c : Ref Ctxt Defs} ->
            {auto u : Ref UST UState} ->
            Name -> Core Name
genMVName (UN (Basic root)) = genName root
genMVName (UN (Field root)) = genName root
genMVName (UN Underscore) = genName (known K_)
genMVName (MN root _) = genName root
genMVName n = genName !(intern (show n))

-- Generate a unique variable name based on the given root
export
genVarName : {auto c : Ref Ctxt Defs} ->
             {auto u : Ref UST UState} ->
             Ident -> Core Name
genVarName = freshMN

-- A case or with block is named by the full name of the definition that
-- owns it (`Context.blockOwner`) and the block's ordinal among that
-- definition's blocks, the next one of a count kept per owner: what a reader
-- of the block needs, with no text to parse.
nextBlockOrdinal : {auto u : Ref UST UState} -> Name -> Core Nat
nextBlockOrdinal owner
    = do ust <- get UST
         -- a definition's first block has none before it
         let k = fromMaybe 0 (lookup owner (blockOrdinals ust))
         put UST ({ blockOrdinals $= insert owner (S k) } ust)
         pure k

export
genCaseName : {auto c : Ref Ctxt Defs} ->
              {auto u : Ref UST UState} ->
              (owner : Name) -> Core Name
genCaseName owner
    = inCurrentNS (CaseBlock owner !(nextBlockOrdinal owner))

export
genWithName : {auto c : Ref Ctxt Defs} ->
              {auto u : Ref UST UState} ->
              (owner : Name) -> Core Name
genWithName owner
    = inCurrentNS (WithBlock owner !(nextBlockOrdinal owner))

-- Promote every guess in `h` whose live wait-epoch token still matches `tok`.
-- Stale memberships from earlier waits, cancellations, or resolved guesses are
-- ignored in O(log n) without waking a later incarnation for the wrong reason.
release : Held -> Guesses -> Guesses
release h gs
    = if h.count == 0 then gs
      else foldl wakeEntry gs (IntMap.toList h.searches)
  where
    wakeEntry : Guesses -> (Int, Int) -> Guesses
    wakeEntry g (gid, tok)
        = case lookup gid g.waiting of
               Just (fc, nm, cur) =>
                 if cur == tok
                    then { waiting $= delete gid, ready $= insert gid (fc, nm) } g
                    else g
               Nothing => case lookup gid g.determined of
                 Just (fc, nm, cur) =>
                   if cur == tok
                      then { determined $= delete gid, ready $= insert gid (fc, nm) } g
                      else g
                 Nothing => g

-- The woken of an unknown's class, taken out of it.
takeWoken : Int -> UnionFind Waits -> (Held, UnionFind Waits)
takeWoken = takeWith (\w => (w.woken, { woken := neutral } w))

-- One state transition per true event on an unknown:
-- - `UnknownSolved`: wakes both `woken` and `carried` in the class.
-- - `UnknownAliased v`: carries `carried` onto `v`'s class and wakes `woken`.
-- - `UnknownChanged`: wakes `woken` alone (`carried` stays), used when an
--   unknown becomes invertible or leaves `noSolve`.
data WakeEvent = UnknownSolved | UnknownAliased Int | UnknownChanged

wake : Int -> WakeEvent -> UState -> UState
wake n ev ust
    = let (woken, carried, waits') = case ev of
            UnknownSolved =>
              let (h, r) = takeWith (\w => (w, neutral)) n ust.waits in (h.woken, h.carried, r)
            UnknownAliased v =>
              let (w, r) = takeWoken n ust.waits in (w, neutral, merge n v r)
            UnknownChanged =>
              let (w, r) = takeWoken n ust.waits in (w, neutral, r) in
      { waits := waits',
        guesses $= release woken . release carried,
        solvedCount $= (+ 1),
        epoch $= (+ 1) } ust

||| An unknown made invertible unifies differently: the searches whose
||| retry unifies with it are retried. Those it carries fail on it as they
||| did, invertible or not, and go on waiting.
export
madeInvertible : {auto u : Ref UST UState} -> Int -> Core ()
madeInvertible n = update UST (wake n UnknownChanged)

-- Stamp `g` at epoch `tok` into the `woken` set of every unknown in `ns`.
wokenBy : (search : Int) -> (tok : Int) -> (unknowns : IntMap ()) ->
          UnionFind Waits -> UnionFind Waits
wokenBy g tok ns cls
    = let w = MkWaits neutral (heldOne g tok) in
      foldl (\c, n => addTo n w c) cls (keys ns)

||| A search or constraint guess that failed and changed nothing waits in
||| `waiting` on the unknowns it reaches, stamped with a fresh wait epoch.
export
waitOn : {auto u : Ref UST UState} ->
         (search : Int) -> (unknowns : IntMap ()) -> Core ()
waitOn g ns
    = update UST $ \ust =>
        case parkGuess ParkWaiting g ust.guesses of
             Nothing => ust
             Just (tok, gs') =>
               { waits $= wokenBy g tok ns, guesses := gs' } ust

||| A search that failed on a determining argument the unknown `i` heads
||| waits in `determined`: `i`'s class carries it (`Waits`), and the other
||| unknowns its goal reaches wake it, all stamped with one fresh wait epoch.
export
waitDetermined : {auto u : Ref UST UState} ->
                 (search : Int) -> (i : Int) -> (unknowns : IntMap ()) -> Core ()
waitDetermined g i ns
    = update UST $ \ust =>
        case parkGuess ParkDetermined g ust.guesses of
             Nothing => ust
             Just (tok, gs') =>
               { waits $= wokenBy g tok (delete i ns)
                            . addTo i (MkWaits (heldOne g tok) neutral),
                 guesses := gs' } ust

||| A new call of the solver retries every `waiting` guess once: what changed
||| between two calls is not only unknowns. `determined` waits stay.
export
retryAll : {auto u : Ref UST UState} -> Core ()
retryAll = update UST { guesses $= \gs =>
             if IntMap.isEmpty gs.waiting then gs
                else { ready := mergeLeft gs.ready (map stripTok gs.waiting),
                       waiting := empty } gs }

||| A declaration is over, checked or given up: the holes it leaves and the
||| names and numbers it took stay, and the rest of the state starts anew.
export
clearGuesses : {auto u : Ref UST UState} -> Core ()
clearGuesses = update UST $ \ust =>
    { holes := ust.holes, delayedHoles := ust.delayedHoles, nextName := ust.nextName, blockOrdinals := ust.blockOrdinals,
      nextConstraint := ust.nextConstraint, solvedCount := ust.solvedCount, epoch := ust.epoch + 1,
      ambientVars := ust.ambientVars, solverWorld := ust.solverWorld } initUState

-- Delete an unknown from all hole tables in `UState`.
dropHoleTables : Int -> UState -> UState
dropHoleTables n
    = { holes $= delete n,
        currentHoles $= delete n,
        openDots $= map (n ::),
        ambientVars $= delete n }

||| A hole solved: every search its class holds back is retried.
export
removeHole : {auto u : Ref UST UState} ->
             Int -> Core ()
removeHole n = update UST (wake n UnknownSolved . dropHoleTables n)

||| A hole solved as an alias of the unsolved unknown `v` (`Waits`): the
||| searches its class carries go on waiting, on `v`'s.
export
aliasHole : {auto u : Ref UST UState} ->
            Int -> (v : Int) -> Core ()
aliasHole n v = update UST (wake n (UnknownAliased v) . dropHoleTables n)

export
removeHoleName : {auto c : Ref Ctxt Defs} ->
                 {auto u : Ref UST UState} ->
                 Name -> Core ()
removeHoleName n
    = do defs <- get Ctxt
         whenJust (getNameID n defs.gamma) removeHole

||| Whether `i` is currently guarded against solving.
export
isNoSolve : Int -> UState -> Bool
isNoSolve i ust = let MkNoSolve m = ust.noSolve in isJust (lookup i m)

||| Canonically ordered hole IDs currently guarded against solving.
export
noSolveKeys : UState -> List Int
noSolveKeys ust = let MkNoSolve m = ust.noSolve in IntMap.keys m

||| Active nested guard depth for `i` (`0` when unguarded).
export
noSolveDepth : Int -> UState -> Nat
noSolveDepth i ust = let MkNoSolve m = ust.noSolve in maybe 0 S (lookup i m)

||| Snapshot currently guarded hole IDs (one entry per unique guarded hole)
||| for a delayed elaborator.
export
captureNoSolve : {auto u : Ref UST UState} -> Core NoSolveGuard
captureNoSolve = MkNoSolveGuard . noSolveKeys <$> get UST

acquireOne : Int -> IntMap Nat -> IntMap Nat
acquireOne i m = case lookup i m of
  Nothing => insert i Z m
  Just k  => insert i (S k) m

releaseOne : Int -> UState -> UState
releaseOne i ust =
  let MkNoSolve m = ust.noSolve in
  case lookup i m of
    Nothing    => ust
    Just Z     => wake i UnknownChanged ({ noSolve := MkNoSolve (delete i m) } ust)
    Just (S k) => { noSolve := MkNoSolve (insert i k m), epoch $= (+ 1) } ust

releaseNoSolves : {auto u : Ref UST UState} -> List Int -> Core ()
releaseNoSolves ids = update UST (\ust => foldl (\acc, i => releaseOne i acc) ust ids)

||| Release exactly the layers acquired here, even on failure.
||| Only the outermost release wakes blocked guesses.
withNoSolves : {auto u : Ref UST UState} ->
               List Int -> Core a -> Core a
withNoSolves [] act = act
withNoSolves ids act = do
  update UST $ \ust =>
    let MkNoSolve m = ust.noSolve
        m' = foldl (\acc, i => acquireOne i acc) m ids
    in { noSolve := MkNoSolve m', epoch $= (+ 1) } ust
  res <- catch act (\err => releaseNoSolves ids *> throw err)
  releaseNoSolves ids
  pure res

||| Restore only missing guards. A still-live lexical owner already covers its hole.
export
withNoSolveGuard : {auto u : Ref UST UState} ->
                   NoSolveGuard -> Core a -> Core a
withNoSolveGuard (MkNoSolveGuard ids) act = do
  ust <- get UST
  withNoSolves (filter (\i => not (isNoSolve i ust)) ids) act

||| Guard a single hole `i` for the exact dynamic extent of `act`.
export
withNoSolve : {auto u : Ref UST UState} ->
              Int -> Core a -> Core a
withNoSolve i = withNoSolves [i]

export
saveHoles : {auto u : Ref UST UState} ->
            Core (IntMap (FC, Name))
saveHoles
    = do ust <- get UST
         put UST ({ currentHoles := empty } ust)
         pure (currentHoles ust)

export
restoreHoles : {auto u : Ref UST UState} ->
               IntMap (FC, Name) -> Core ()
restoreHoles hs = update UST { currentHoles := hs }

export
removeGuess : {auto u : Ref UST UState} ->
              Int -> Core ()
removeGuess n
    = update UST (\ust =>
        wake n UnknownSolved ({ guesses $= deleteGuess n, openDots $= map (n ::) } ust))

-- A dot is its pattern's. Types and solutions made while the pattern is
-- checked keep it, and an outer definition may read them, or a guess may
-- still wait, so once the pattern is read its dots go from all of them.
export
closeDots : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} -> (outer : Maybe (List Int)) -> Core ()
closeDots outer
    = do noted <- openDots <$> get UST
         update UST { openDots := outer, epoch $= (+ 1) }
         traverse_ close (fromMaybe [] noted)
  where
    plain : Def -> Core Def
    plain (PMDef info [] (LiveBody (STerm k tm) cs))
        = (\t => PMDef info [] (LiveBody (STerm k t) cs)) <$> undotted tm
    plain (Guess tm envb cs) = (\t => Guess t envb cs) <$> undotted tm
    plain def = pure def

    close : Int -> Core ()
    close i = whenJust !(lookupCtxtExact (Resolved i) (gamma !(get Ctxt))) $ \def =>
                do ty <- undotted def.type
                   body <- plain def.definition
                   ignore $ addDef (Resolved i) ({ type := ty, definition := body } def)

-- Get all of the hole data
export
getHoles : {auto u : Ref UST UState} ->
           Core (IntMap (FC, Name))
getHoles = holes <$> get UST

export
getGuesses : {auto u : Ref UST UState} ->
           Core (IntMap (FC, Name))
getGuesses = (allGuesses . guesses) <$> get UST

-- Get the hole data for holes in the current elaboration session
-- (i.e. since the last 'saveHoles')
export
getCurrentHoles : {auto u : Ref UST UState} ->
                  Core (IntMap (FC, Name))
getCurrentHoles = currentHoles <$> get UST

export
isCurrentHole : {auto u : Ref UST UState} ->
                Int -> Core Bool
isCurrentHole i = isJust . lookup i <$> getCurrentHoles

export
deleteConstraint : {auto u : Ref UST UState} ->
                Int -> Core ()
deleteConstraint cid = update UST { constraints $= delete cid, epoch $= (+ 1) }

export
addConstraint : {auto u : Ref UST UState} ->
                {auto c : Ref Ctxt Defs} ->
                Constraint -> Core Int
addConstraint constr
    = do ust <- get UST
         let cid = nextConstraint ust
         put UST ({ constraints $= insert cid constr,
                    nextConstraint := cid+1,
                    epoch $= (+ 1) } ust)
         pure cid

export
addDot : {vars : _} ->
         {auto c : Ref Ctxt Defs} ->
         {auto u : Ref UST UState} ->
         FC -> Env Term vars -> Name -> Term vars -> DotReason -> Term vars ->
         Core ()
addDot fc env dotarg x reason y
    = do defs <- get Ctxt
         xnf <- nf defs env x
         ynf <- nf defs env y
         update UST { dotConstraints $= ((dotarg, reason, MkConstraint fc False env xnf ynf) ::) }

data EntryKind = HoleEntry | GuessEntry

data ScopeBind = DropLets | KeepLets

-- The environment visits the innermost binder first. Consing its local
-- directly gives application order. Even an omitted let occupies a slot.
scopeArgs : {0 vars : Scope} -> ScopeBind -> FC -> Env Term vars -> List (Term vars)
scopeArgs bind fc env = go [<] env []
  where
    go : {0 seen : SnocList Name} -> {0 rest : Scope} ->
         SizeOf seen -> Env Term rest ->
         List (Term (seen <>> rest)) -> List (Term (seen <>> rest))
    go s [] acc = acc
    go {rest = x :: xs} s (b :: bs) acc =
      let bound = isLet b
          keep = case bind of
                      KeepLets => True
                      DropLets => not bound in
      go (s :< x) bs $
        if keep
           then Local fc (Just bound) (size s)
                      (mkIsVarChiply {nm = x} {outer = xs} (hasLength s)) :: acc
           else acc

export
applyTo : {vars : _} ->
          FC -> Term vars -> Env Term vars -> Term vars
applyTo fc tm env = apply fc tm (scopeArgs DropLets fc env)

export
applyToFull : {vars : _} ->
              FC -> Term vars -> Env Term vars -> Term vars
applyToFull fc tm env = apply fc tm (scopeArgs KeepLets fc env)

registerEntry : {vars : _} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                EntryKind -> ScopeBind -> (noCyc : Bool) ->
                FC -> RigCount -> Env Term vars -> Name -> Term vars -> Def ->
                Core (Int, ClosedTerm, Term vars)
registerEntry kind bind nocyc fc rig env n ty def
    = do let hty = case bind of
                        KeepLets => abstractFullEnvType fc env ty
                        DropLets => abstractEnvType fc env ty
         let args = scopeArgs bind fc env
         -- A hole abstracts just its supplied locals. An omitted refinement
         -- must never grant affine use of the first lambda of the answer.
         let entry = case def of
                         Hole k flavour => Hole (min k (length args)) flavour
                         _ => def
         let gdef = { noCycles := nocyc }
                      (newDef fc n rig Scope.empty hty (specified Public) entry)
         idx <- addDef n gdef
         let ambCount = length env
         case kind of
              HoleEntry => update UST { holes $= insert idx (fc, n), openDots $= map (idx ::),
                                        currentHoles $= insert idx (fc, n),
                                        ambientVars $= insert idx ambCount, epoch $= (+ 1) }
              GuessEntry => update UST { guesses $= insertReady idx (fc, n), openDots $= map (idx ::),
                                         ambientVars $= insert idx ambCount, epoch $= (+ 1) }
         pure (idx, hty, Meta fc n idx args)

-- Create a new metavariable with the given name and return type,
-- and return a term which is the metavariable applied to the environment.
export
newMetaLets : {vars : _} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
              FC -> RigCount -> Env Term vars -> Name -> Term vars -> Def ->
              Bool -> Bool -> Core (Int, Term vars)
newMetaLets fc rig env n ty def nocyc lets
    = do (idx, hty, tm) <- registerEntry HoleEntry (if lets then KeepLets else DropLets) nocyc fc rig env n ty def
         log "unify.meta" 5 $ "Adding new meta " ++ show (n, fc, rig)
         logTerm "unify.meta" 10 ("New meta type " ++ show n) hty
         pure (idx, tm)

export
newMeta : {vars : _} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
          FC -> RigCount -> Env Term vars -> Name -> Term vars -> Def ->
          Bool -> Core (Int, Term vars)
newMeta fc r env n ty def cyc = newMetaLets fc r env n ty def cyc False

-- A refinement in a clause is a definition, so closing a term keeps it as
-- a let, matching abstractEnvType and the arguments supplied by scopeArgs.
export
mkConstant : {vars : _} -> FC -> Env Term vars -> Term vars -> ClosedTerm
mkConstant fc [] tm = tm
mkConstant fc (b@(Let {}) :: env) tm = mkConstant fc env (Bind fc _ b tm)
mkConstant {vars = x :: _} fc (b :: env) tm
    = mkConstant fc env (Bind fc x (Lam (binderLoc b) (multiplicity b) Explicit (binderType b)) tm)

-- Given a term and a type, add a new guarded constant to the global context
-- by applying the term to the current environment.
export
newConstant : {vars : _} -> {auto u : Ref UST UState} -> {auto c : Ref Ctxt Defs} ->
              FC -> RigCount -> Env Term vars ->
              (tm : Term vars) -> (ty : Term vars) -> (constrs : Postponed) ->
              Core (Term vars)
newConstant fc rig env tm ty constrs
    = do cn <- genName (known Kpostpone)
         let def = Guess (mkConstant fc env tm) (length env) (postponedIds constrs)
         (_, defty, res) <- registerEntry GuessEntry DropLets False fc rig env cn ty def
         log "unify.constant" 5 $ "Adding new constant " ++ show (cn, fc, rig)
         logTerm "unify.constant" 10 ("New constant type " ++ show cn) defty
         pure res

-- Create a new search with the given name and return type,
-- and return a term which is the name applied to the environment.
export
newSearch : {vars : _} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
            FC -> RigCount -> Name -> Env Term vars -> Name -> Term vars ->
            Core (Int, Term vars)
newSearch fc rig def env n ty
    = do (idx, hty, tm) <- registerEntry GuessEntry DropLets False fc rig env n ty (BySearch rig def)
         log "unify.search" 10 $ "Adding new search " ++ show fc ++ " " ++ show n
         logTermNF "unify.search" 10 "New search type" Env.empty hty
         pure (idx, tm)

-- Add a hole which stands for a delayed elaborator
export
newDelayed : {vars : _} -> {auto u : Ref UST UState} -> {auto c : Ref Ctxt Defs} ->
             FC -> RigCount -> Env Term vars -> Name -> (ty : Term vars) ->
             Core (Int, Term vars)
newDelayed fc rig env n ty
    = do (idx, _, tm) <- registerEntry HoleEntry DropLets False fc rig env n ty Delayed
         log "unify.delay" 10 $ "Added delayed elaborator " ++ show (n, idx)
         pure (idx, tm)

||| The additional mutable references beside `UST` (`UState`) and `Ctxt`
||| (`Defs`) that a speculative trial may mutate.
|||
||| Rollback coverage guarantee:
||| - `UST` (`UState`: holes, guesses, constraints, waits `UnionFind`,
|||   `noSolve`, `polyConstraints`, `dotConstraints`, `solvedCount`, counters)
|||   is 100% persistent and always restored by `speculate` / `attempt` /
|||   `recover`.
||| - `Ctxt` (`Defs`: `gamma` staged overlay + `branchDepth`, `frontiers`,
|||   hints, warnings, namespaces, options) is branched before the trial so
|||   context writes stay in persistent `staging`/`resolvedAs` and cannot
|||   leak into the base array on rollback.
||| - Every extra `Ref` mutated inside the trial (`DLY`, `EST`, `Syn`, etc.)
|||   MUST be listed in the `Ledger` passed to `speculate`/`attempt`/`recover`
|||   so it is snapshotted before and written back on rollback.
public export
data Ledger : List Type -> Type where
  Nil : Ledger []
  (::) : {0 lt : Type} -> {0 l : lt} -> Ref l t -> Ledger ts -> Ledger (t :: ts)

||| The state a trial can change, at one moment: the unification state, the
||| context, and what the ledger's references held. A trial's context is a
||| branch of the one it started in, its writes staged there, so the moment
||| a trial ended is a value that outlives the state being put back.
public export
record Moment (ts : List Type) where
  constructor MkMoment
  atUnify : UState
  atCtxt : Defs
  atRefs : All (\ty => ty) ts

||| How a trial went, the state already back as it was before it: the error
||| it threw, or what it gave and the moment it ended.
public export
data Trial : List Type -> Type -> Type where
  Threw : Error -> Trial ts a
  Gave : a -> Moment ts -> Trial ts a

||| How a trial went where the moment it ended is not taken up: the error it
||| threw, or what it gave.
export
outcomeOf : Trial ts a -> Either Error a
outcomeOf (Threw err) = Left err
outcomeOf (Gave x _) = Right x

||| What a trial gave, where the moment it ended is not taken up; the error
||| it threw, thrown.
export
given : Trial ts a -> Core a
given = either throw pure . outcomeOf

hold : {auto c : Ref Ctxt Defs} ->
       {auto u : Ref UST UState} ->
       Ledger ts -> Core (Moment ts)
hold ledger = pure (MkMoment !(get UST) !(get Ctxt) !(heldBy ledger))
  where
    heldBy : Ledger ts' -> Core (All (\ty => ty) ts')
    heldBy [] = pure []
    heldBy ((::) {l} r rs) = pure (!(get l {ref = r}) :: !(heldBy rs))

putBack : {auto c : Ref Ctxt Defs} ->
          {auto u : Ref UST UState} ->
          Ledger ts -> Moment ts -> Core ()
putBack ledger at
    = do curEpoch <- epoch <$> get UST
         let nextEpoch = max curEpoch at.atUnify.epoch + 1
         put UST ({ epoch := nextEpoch } at.atUnify)
         put Ctxt at.atCtxt
         writeBack ledger at.atRefs
  where
    writeBack : Ledger ts' -> All (\ty => ty) ts' -> Core ()
    writeBack [] [] = pure ()
    writeBack ((::) {l} r rs) (v :: vs)
        = do put l {ref = r} v
             writeBack rs vs

||| Runs a trial and puts the state back as it was before it, however the
||| trial went, giving back the moment it ended: the one bracket in which
||| every choice that may be taken back is made. The trial's context is a
||| branch, so its writes are staged in it and the moment it ended can be
||| taken up later (`adopt`), as a choice among alternatives takes up the
||| one that worked after trying them all.
export
speculate : {auto c : Ref Ctxt Defs} ->
            {auto u : Ref UST UState} ->
            Ledger ts -> Core a -> Core (Trial ts a)
speculate ledger trial
    = do start <- hold ledger
         ignore branch
         outcome <- catch (Right <$> trial) (pure . Left)
         case outcome of
              Left err =>
                do putBack ledger start
                   pure (Threw err)
              Right res =>
                do end <- hold ledger
                   putBack ledger start
                   pure (Gave res end)

||| Takes up the moment a trial ended, its context's staged writes
||| committed into the enclosing context.
export
adopt : {auto c : Ref Ctxt Defs} ->
        {auto u : Ref UST UState} ->
        Ledger ts -> Moment ts -> Core ()
adopt ledger end
    = do putBack ledger end
         commit

||| A trial kept where it gives a result and taken back where it throws.
||| Commits directly on success without the extra hold/putBack round-trip
||| that `speculate` + `adopt` needs for deferred multi-branch choice.
export
attempt : {auto c : Ref Ctxt Defs} ->
          {auto u : Ref UST UState} ->
          Ledger ts -> Core a -> Core (Either Error a)
attempt ledger trial
    = do start <- hold ledger
         ignore branch
         catch (do res <- trial
                   commit
                   pure (Right res))
               (\err => do putBack ledger start
                           pure (Left err))

||| A trial kept where it gives a result; where it throws, taken back and
||| its error handled.
export
recover : {auto c : Ref Ctxt Defs} ->
          {auto u : Ref UST UState} ->
          Ledger ts -> Core a -> (Error -> Core a) -> Core a
recover ledger trial handler
    = do Right res <- attempt ledger trial
              | Left err => handler err
         pure res

isWritten : {auto c : Ref Ctxt Defs} -> (Int, (FC, Name)) -> Core Bool
isWritten (i, _) = do
  Just (Hole _ WrittenGoal) <- lookupDefExact (Resolved i) (gamma !(get Ctxt))
    | _ => pure False
  pure True

-- An unsolved implicit is an error once no written hole left with it is
-- open: until then, filling that hole may still solve it.
export
checkDelayedHoles : {auto u : Ref UST UState} -> {auto c : Ref Ctxt Defs} ->
                    Core (Maybe Error)
checkDelayedHoles
    = do ust <- get UST
         let left = map (filter (\h => isJust (lookup (fst h) ust.holes))) ust.delayedHoles
         missing <- filterM (\hs => not <$> anyM isWritten hs) left
         pure $ case concat (reverse missing) of
                     [] => Nothing
                     hs => Just (UnsolvedHoles (map snd hs))

-- Report unresolved searches, guarded constants, or (when `now` is set, e.g. on
-- a LHS) remaining user/implicit holes from the current elaboration session.
export
checkUserHolesAfter : {auto u : Ref UST UState} -> {auto c : Ref Ctxt Defs} ->
                      Int -> Bool -> Core ()
checkUserHolesAfter base now
    = do ust <- get UST
         defs <- get Ctxt
         let gs = toList (allGuesses (guesses ust))
         log "unify.unsolved" 10 $ "Unsolved guesses " ++ show gs
         List.traverse_ (checkValid ust defs) gs
         let hs = toList (currentHoles ust)
         when (now && not (isNil hs)) $
              unless !(anyM isWritten hs) (throw (UnsolvedHoles (map snd (nubBy nameEq hs))))
         -- Resolved by the end of the source file (`checkDelayedHoles`)
         unless (isNil hs) $ update UST { delayedHoles $= (hs ::) }
  where
    nameEq : (a, b, Name) -> (a, b, Name) -> Bool
    nameEq (_, _, x) (_, _, y) = x == y

    checkValid : UState -> Defs -> (Int, (FC, Name)) -> Core ()
    checkValid ust defs (idx, (fc, _)) = when (idx >= base) $ do
      Just gdef <- lookupCtxtExact (Resolved idx) (gamma defs) | Nothing => pure ()
      case definition gdef of
           BySearch {} => throw (CantSolveGoal fc (gamma defs) Env.empty gdef.type Nothing)
           Guess _ _ (con :: _) =>
             case lookup con (constraints ust) of
                  Nothing => pure ()
                  Just (MkConstraint cfc _ env x y) =>
                    throw (CantSolveEq cfc (gamma defs) env !(quoteCleared defs env x) !(quoteCleared defs env y))
           _ => pure ()
