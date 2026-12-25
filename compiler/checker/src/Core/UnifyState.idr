-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady

module Core.UnifyState

import Core.Case.CaseTree
import Core.Context.Log
import Core.Env
import Core.Normalise
import Core.Value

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

export
Show Postponed where
  show = show . postponedIds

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
      -- The ordering here is chosen to give the most likely useful error
      -- messages first. For example, often the real reason for a strange error
      -- is because there's an ambiguity that can't be resolved.
      tag : DelayReason -> Int
      tag CaseBlock = 1 -- we can often proceed even if there's still some
                        -- ambiguity
      tag Ambiguity = 2
      tag LazyDelay = 3
      tag RecordUpdate = 4
      tag Rewrite = 5

||| The one home a pending guess occupies inside `Guesses`:
||| - `InReady`: retried in the current solver round.
||| - `InWaiting`: failed without progress; woken when any dependent unknown
|||   changes (`UnknownSolved`, `UnknownAliased`, `UnknownChanged`), or at
|||   the start of the next solver call (`retryAll`).
||| - `InDetermined`: failed on a determining argument; stays across solver
|||   calls (except `Defaults` rounds) until its determining class is solved
|||   (non-alias) or another dependent unknown changes.
data GuessHome = InReady | InWaiting | InDetermined

||| The guesses, names which will be defined when constraints are solved
||| (auto implicit searches among them), partitioned across three disjoint
||| maps by their `GuessHome`. Encapsulated so every insertion, move, wakeup,
||| and removal preserves one home per guess and an exact `guessesHeld` count.
export
record Guesses where
  constructor MkGuesses
  ready : IntMap (FC, Name)
  waiting : IntMap (FC, Name)
  determined : IntMap (FC, Name)
  guessesHeld : Nat

export
noGuesses : Guesses
noGuesses = MkGuesses empty empty empty 0

||| Whether `i` is a guess, in whichever home.
export
isGuess : Int -> Guesses -> Bool
isGuess i gs = isJust (lookup i gs.ready) || isJust (lookup i gs.waiting)
                 || isJust (lookup i gs.determined)

||| Every guess, by its name's id.
export
allGuesses : Guesses -> IntMap (FC, Name)
allGuesses gs = mergeLeft gs.ready (mergeLeft gs.waiting gs.determined)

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

||| Next guess eligible in a `Defaults` round (either `ready` or `determined`)
||| strictly past `after`.
export
nextForDefaults : Maybe Int -> Guesses -> Maybe (Int, (FC, Name))
nextForDefaults after gs = earlierEntry (nextIn after gs.ready) (nextIn after gs.determined)

-- One guess fewer than `n` guesses, which hold the one taken.
oneTaken : Nat -> Nat
oneTaken (S n) = n
oneTaken Z = Z

-- `i` out of whichever home holds it, with where it was made: one guess fewer.
takeGuess : Int -> Guesses -> Maybe ((FC, Name), Guesses)
takeGuess i gs
    = case lookup i gs.ready of
           Just at => Just (at, { ready $= delete i, guessesHeld $= oneTaken } gs)
           Nothing => case lookup i gs.waiting of
             Just at => Just (at, { waiting $= delete i, guessesHeld $= oneTaken } gs)
             Nothing => case lookup i gs.determined of
               Just at => Just (at, { determined $= delete i, guessesHeld $= oneTaken } gs)
               Nothing => Nothing

-- Place `i` into a single home, removing any previous home so `ready`,
-- `waiting`, and `determined` remain pairwise disjoint and `guessesHeld` exact.
placeGuess : GuessHome -> Int -> (FC, Name) -> Guesses -> Guesses
placeGuess home i at gs
    = let base = maybe gs snd (takeGuess i gs) in
          case home of
               InReady => { ready $= insert i at, guessesHeld $= S } base
               InWaiting => { waiting $= insert i at, guessesHeld $= S } base
               InDetermined => { determined $= insert i at, guessesHeld $= S } base

-- Move an existing guess `i` to `home`; no-op if `i` is no longer a guess.
moveGuess : GuessHome -> Int -> Guesses -> Guesses
moveGuess home i gs
    = case takeGuess i gs of
           Just (at, rest) =>
             case home of
                  InReady => { ready $= insert i at, guessesHeld $= S } rest
                  InWaiting => { waiting $= insert i at, guessesHeld $= S } rest
                  InDetermined => { determined $= insert i at, guessesHeld $= S } rest
           Nothing => gs

-- A guess whose wait ends: one in `waiting` or `determined` becomes `ready`.
readyAgain : Int -> Guesses -> Guesses
readyAgain i gs
    = case lookup i gs.waiting of
           Just at => { waiting $= delete i, ready $= insert i at } gs
           Nothing => case lookup i gs.determined of
             Just at => { determined $= delete i, ready $= insert i at } gs
             Nothing => gs

||| Searches a class of unknowns holds back, with how many: two sets join
||| by inserting the fewer into the more, so merging two classes moves the
||| searches of the smaller set alone.
export
record Held where
  constructor MkHeld
  searches : IntMap ()
  count : Nat

-- The searches of the first set joined into the second.
joinInto : Held -> Held -> Held
joinInto from to = foldl add to (keys from.searches)
  where
    add : Held -> Int -> Held
    add h g = case lookup g h.searches of
                   Just _ => h
                   Nothing => MkHeld (insert g () h.searches) (S h.count)

export
Semigroup Held where
  a <+> b = if a.count <= b.count then joinInto a b else joinInto b a

export
Monoid Held where
  neutral = MkHeld IntMap.empty 0

-- One search held back.
heldOne : Int -> Held
heldOne g = MkHeld (singleton g ()) 1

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
  noSolve : IntMap () -- Names not to solve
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
  -- The constraint store's index: the classes of unknowns aliases make one
  -- (an unknown solved as an application of another), each with the
  -- searches it holds back. A search that failed and changed nothing waits
  -- on every unsolved unknown its goal reaches, since until one of them
  -- changes a retry fails the same way (`waiting`, within a solver call;
  -- `determined`, one that failed on a determining argument, across calls:
  -- its outcome reads only its goal and the goal's determining positions,
  -- so only a changed unknown can change it). What a change retries is
  -- read off the changed unknown's class by the change (`Waits`): a
  -- solution that is no alias retries every search the class holds back,
  -- an alias and the unknown made invertible only the woken.
  waits : UnionFind Waits
  -- Monotonic revision counter incremented whenever a hole or guess is solved
  -- or made invertible, allowing O(1) progress checks across solver passes and
  -- delayed elaboration retries.
  solvedCount : Int

export
initUState : UState
initUState = MkUState
  { holes = empty
  , guesses = noGuesses
  , currentHoles = empty
  , delayedHoles = []
  , constraints = empty
  , noSolve = empty
  , polyConstraints = []
  , dotConstraints = []
  , openDots = Nothing
  , nextName = 0
  , blockOrdinals = empty
  , nextConstraint = 0
  , waits = UnionFind.empty
  , solvedCount = 0
  }

export
data UST : Type where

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
                      Core ClosedTerm) ->
                     DelayedElab

-- The 'Int' is the resolved name of the hole the elaborator will fill.
-- NameMap () is the set of local hints at the point of delay
public export
DelayedElabs : Type
DelayedElabs = List (DelayReason, Int, NameMap (), DelayedElab)

export
runDelayedElab : {auto dl : Ref DLY DelayedElabs} ->
                 DelayedElab -> Core ClosedTerm
runDelayedElab {dl} (MkDelayedElab elab) = elab dl

export
resetNextVar : {auto u : Ref UST UState} ->
               Core ()
resetNextVar = update UST { nextName := 0 }

-- Generate a global name based on the given root, in the file's namespace
export
genName : {auto c : Ref Ctxt Defs} ->
          {auto u : Ref UST UState} ->
          Ident -> Core Name
genName root
    = do ust <- get UST
         put UST ({ nextName $= (+1) } ust)
         defs <- get Ctxt
         pure (NS (ownNS defs) (MN root (nextName ust)))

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
genVarName root
    = do ust <- get UST
         put UST ({ nextName $= (+1) } ust)
         pure (MN root (nextName ust))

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

addHoleName : {auto u : Ref UST UState} ->
              FC -> Name -> Int -> Core ()
addHoleName fc n i = update UST { holes $= insert i (fc, n), openDots $= map (i ::),
                                  currentHoles $= insert i (fc, n) }

addGuessName : {auto u : Ref UST UState} ->
               FC -> Name -> Int -> Core ()
addGuessName fc n i
    = update UST { guesses $= placeGuess InReady i (fc, n), openDots $= map (i ::) }

-- The searches of a set are ready again: an unknown they wait on changed,
-- so their next retry may not fail as the last did.
release : Held -> Guesses -> Guesses
release h gs = foldl (flip readyAgain) gs (keys h.searches)

-- The woken of an unknown's class, taken out of it.
takeWoken : Int -> UnionFind Waits -> (Held, UnionFind Waits)
takeWoken = takeWith (\w => (w.woken, { woken := neutral } w))

-- The three state transitions on an unknown that can wake waiting guesses:
-- - `UnknownSolved`: wakes every search in the class (`woken` and `carried`).
-- - `UnknownAliased v`: merges `carried` onto `v`'s class and wakes `woken`.
-- - `UnknownChanged`: wakes `woken` alone (`carried` stays on the class), used
--   when an unknown becomes invertible or leaves `noSolve`.
-- Every wakeup transition increments `solvedCount`, giving `retryRound` and
-- `retryDelayed` one single O(1) progress signal.
data WakeEvent = UnknownSolved | UnknownAliased Int | UnknownChanged

wake : Int -> WakeEvent -> UState -> UState
wake n UnknownSolved ust
    = let (held, rest) = takeWith (\w => (w, neutral)) n ust.waits in
          { waits := rest,
            guesses $= release held.woken . release held.carried,
            solvedCount $= (+ 1) } ust
wake n (UnknownAliased v) ust
    = let (woken, rest) = takeWoken n ust.waits in
          { waits := merge n v rest,
            guesses $= release woken,
            solvedCount $= (+ 1) } ust
wake n UnknownChanged ust
    = let (woken, rest) = takeWoken n ust.waits in
          { waits := rest,
            guesses $= release woken,
            solvedCount $= (+ 1) } ust

||| An unknown made invertible unifies differently: the searches whose
||| retry unifies with it are retried. Those it carries fail on it as they
||| did, invertible or not (the determining check does not read it), and
||| go on waiting.
export
madeInvertible : {auto u : Ref UST UState} -> Int -> Core ()
madeInvertible n = update UST (wake n UnknownChanged)

-- A search woken by a change to any of the unknowns.
wokenBy : (search : Int) -> (unknowns : List Int) ->
          UnionFind Waits -> UnionFind Waits
wokenBy g ns cls = foldl (\c, n => addTo n (MkWaits neutral (heldOne g)) c) cls ns

||| A search or constraint guess that failed and changed nothing waits in
||| `InWaiting` on the unknowns it reaches.
export
waitOn : {auto u : Ref UST UState} ->
         (search : Int) -> (unknowns : List Int) -> Core ()
waitOn g ns
    = update UST { waits $= wokenBy g ns,
                   guesses $= moveGuess InWaiting g }

||| A search that failed on a determining argument the unknown `i` heads
||| waits in `InDetermined`: a new solver call does not end its wait, since
||| nothing but a changed unknown changes its outcome. `i`'s class carries
||| it (`Waits`), and the other unknowns its goal reaches wake it.
export
waitDetermined : {auto u : Ref UST UState} ->
                 (search : Int) -> (i : Int) -> (unknowns : List Int) -> Core ()
waitDetermined g i ns
    = update UST { waits $= wokenBy g (filter (/= i) ns)
                              . addTo i (MkWaits (heldOne g) neutral),
                   guesses $= moveGuess InDetermined g }

||| A new call of the solver retries every `InWaiting` guess once: what changed
||| between two calls is not only unknowns. `InDetermined` waits stay: their
||| outcome cannot have changed without a dependent unknown changing.
export
retryAll : {auto u : Ref UST UState} -> Core ()
retryAll = update UST { guesses $= \gs => { ready := mergeLeft gs.ready gs.waiting,
                                              waiting := empty } gs }

||| Abandon all pending guesses and their wait entries (used when giving up
||| on remaining constraints after an elaboration error).
export
clearGuesses : {auto u : Ref UST UState} -> Core ()
clearGuesses = update UST { guesses := noGuesses, waits := UnionFind.empty }

-- Delete an unknown from all hole tables in `UState`.
dropHoleTables : Int -> UState -> UState
dropHoleTables n
    = { holes $= delete n,
        currentHoles $= delete n,
        openDots $= map (n ::) }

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

export
addNoSolve : {auto u : Ref UST UState} ->
             Int -> Core ()
addNoSolve i = update UST { noSolve $= insert i () }

export
removeNoSolve : {auto u : Ref UST UState} ->
                Int -> Core ()
removeNoSolve i
    = update UST $ \ust =>
        case lookup i ust.noSolve of
             Nothing => ust
             Just _ => wake i UnknownChanged ({ noSolve $= delete i } ust)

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
    = update UST $ \ust =>
        let ust' = case takeGuess n ust.guesses of
                        Just (_, gs') => { guesses := gs' } ust
                        Nothing => ust in
            wake n UnknownSolved ({ openDots $= map (n ::) } ust')

-- A dot is its pattern's. Types and solutions made while the pattern is
-- checked keep it, and an outer definition may read them, or a guess may
-- still wait, so once the pattern is read its dots go from all of them.
export
closeDots : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} -> (outer : Maybe (List Int)) -> Core ()
closeDots outer
    = do noted <- openDots <$> get UST
         update UST { openDots := outer }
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
deleteConstraint cid = update UST { constraints $= delete cid }

export
addConstraint : {auto u : Ref UST UState} ->
                {auto c : Ref Ctxt Defs} ->
                Constraint -> Core Int
addConstraint constr
    = do ust <- get UST
         let cid = nextConstraint ust
         put UST ({ constraints $= insert cid constr,
                    nextConstraint := cid+1 } ust)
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

export
addPolyConstraint : {vars : _} ->
                    {auto u : Ref UST UState} ->
                    FC -> Env Term vars -> Term vars -> NF vars -> NF vars ->
                    Core ()
addPolyConstraint fc env arg x@(NApp _ (NMeta {}) _) y
    = update UST { polyConstraints $= ((MkPolyConstraint fc env arg x y) ::) }
addPolyConstraint fc env arg x y
    = pure ()

-- A local of the scope at its place past the locals before it, whose count
-- the walk carries (`SizeOf`), so naming it measures nothing: a scope's k
-- locals are named in k steps, where measuring the locals before each was
-- k^2 for every unknown made over the scope.
mkLocal : {0 wkns : SnocList Name} -> SizeOf wkns -> FC -> Binder (Term vars) ->
          Term (wkns <>> x :: (vars ++ done))
mkLocal s fc b = Local fc (Just (isLet b)) (size s) (mkIsVarChiply (hasLength s))

mkConstantAppArgs : {vars : _} ->
                    Bool -> FC -> Env Term vars ->
                    {0 wkns : SnocList Name} -> SizeOf wkns ->
                    List (Term (wkns <>> (vars ++ done)))
mkConstantAppArgs lets fc [] s = []
mkConstantAppArgs {done} {vars = x :: xs} lets fc (b :: env) s
    = let rec = mkConstantAppArgs {done} lets fc env (s :< x) in
          if lets || not (isLet b)
             then mkLocal s fc b :: rec
             else rec

export
applyTo : {vars : _} ->
          FC -> Term vars -> Env Term vars -> Term vars
applyTo fc tm env
  = let args = reverse (mkConstantAppArgs {done = Scope.empty} False fc env [<]) in
        apply fc tm (rewrite sym (appendNilRightNeutral vars) in args)

export
applyToFull : {vars : _} ->
              FC -> Term vars -> Env Term vars -> Term vars
applyToFull fc tm env
  = let args = reverse (mkConstantAppArgs {done = Scope.empty} True fc env [<]) in
        apply fc tm (rewrite sym (appendNilRightNeutral vars) in args)

-- Create a new metavariable with the given name and return type,
-- and return a term which is the metavariable applied to the environment
-- (and which has the given type)
-- Flag whether cycles are allowed in the result, and whether to abstract
-- over lets
export
newMetaLets : {vars : _} ->
              {auto c : Ref Ctxt Defs} ->
              {auto u : Ref UST UState} ->
              FC -> RigCount ->
              Env Term vars -> Name -> Term vars -> Def ->
              Bool -> Bool ->
              Core (Int, Term vars)
newMetaLets {vars} fc rig env n ty def nocyc lets
    = do let hty = if lets then abstractFullEnvType fc env ty
                           else abstractEnvType fc env ty
         let hole = { noCycles := nocyc }
                           (newDef fc n rig Scope.empty hty (specified Public) def)
         log "unify.meta" 5 $ "Adding new meta " ++ show (n, fc, rig)
         logTerm "unify.meta" 10 ("New meta type " ++ show n) hty
         idx <- addDef n hole
         addHoleName fc n idx
         pure (idx, Meta fc n idx envArgs)
  where
    envArgs : List (Term vars)
    envArgs = let args = reverse (mkConstantAppArgs {done = Scope.empty} lets fc env [<]) in
                  rewrite sym (appendNilRightNeutral vars) in args

export
newMeta : {vars : _} ->
          {auto c : Ref Ctxt Defs} ->
          {auto u : Ref UST UState} ->
          FC -> RigCount ->
          Env Term vars -> Name -> Term vars -> Def ->
          Bool ->
          Core (Int, Term vars)
newMeta fc r env n ty def cyc = newMetaLets fc r env n ty def cyc False

mkConstant : {vars : _} ->
             FC -> Env Term vars -> Term vars -> ClosedTerm
mkConstant fc [] tm = tm
-- mkConstant {vars = x :: _} fc (Let c val ty :: env) tm
--     = mkConstant fc env (Bind fc x (Let c val ty) tm)
mkConstant {vars = x :: _} fc (b :: env) tm
    = let ty = binderType b in
          mkConstant fc env (Bind fc x (Lam fc (multiplicity b) Explicit ty) tm)

-- Given a term and a type, add a new guarded constant to the global context
-- by applying the term to the current environment
-- Return the replacement term (the name applied to the environment)
export
newConstant : {vars : _} ->
              {auto u : Ref UST UState} ->
              {auto c : Ref Ctxt Defs} ->
              FC -> RigCount -> Env Term vars ->
              (tm : Term vars) -> (ty : Term vars) ->
              (constrs : Postponed) ->
              Core (Term vars)
newConstant {vars} fc rig env tm ty constrs
    = do let def = mkConstant fc env tm
         let defty = abstractFullEnvType fc env ty
         cn <- genName (known Kpostpone)
         let guess = newDef fc cn rig Scope.empty defty (specified Public)
                            (Guess def (length env) (postponedIds constrs))
         log "unify.constant" 5 $ "Adding new constant " ++ show (cn, fc, rig)
         logTerm "unify.constant" 10 ("New constant type " ++ show cn) defty
         idx <- addDef cn guess
         addGuessName fc cn idx
         pure (Meta fc cn idx envArgs)
  where
    envArgs : List (Term vars)
    envArgs = let args = reverse (mkConstantAppArgs {done = Scope.empty} True fc env [<]) in
                  rewrite sym (appendNilRightNeutral vars) in args

-- Create a new search with the given name and return type,
-- and return a term which is the name applied to the environment
-- (and which has the given type)
export
newSearch : {vars : _} ->
            {auto c : Ref Ctxt Defs} ->
            {auto u : Ref UST UState} ->
            FC -> RigCount -> Name ->
            Env Term vars -> Name -> Term vars -> Core (Int, Term vars)
newSearch {vars} fc rig def env n ty
    = do let hty = abstractEnvType fc env ty
         let hole = newDef fc n rig Scope.empty hty (specified Public) (BySearch rig def)
         log "unify.search" 10 $ "Adding new search " ++ show fc ++ " " ++ show n
         logTermNF "unify.search" 10 "New search type" Env.empty hty
         idx <- addDef n hole
         addGuessName fc n idx
         pure (idx, Meta fc n idx envArgs)
  where
    envArgs : List (Term vars)
    envArgs = let args = reverse (mkConstantAppArgs {done = Scope.empty} False fc env [<]) in
                  rewrite sym (appendNilRightNeutral vars) in args

-- Add a hole which stands for a delayed elaborator
export
newDelayed : {vars : _} ->
             {auto u : Ref UST UState} ->
             {auto c : Ref Ctxt Defs} ->
             FC -> RigCount ->
             Env Term vars -> Name ->
             (ty : Term vars) -> Core (Int, Term vars)
newDelayed {vars} fc rig env n ty
    = do let hty = abstractEnvType fc env ty
         let hole = newDef fc n rig Scope.empty hty (specified Public) Delayed
         idx <- addDef n hole
         log "unify.delay" 10 $ "Added delayed elaborator " ++ show (n, idx)
         addHoleName fc n idx
         pure (idx, Meta fc n idx envArgs)
  where
    envArgs : List (Term vars)
    envArgs = let args = reverse (mkConstantAppArgs {done = Scope.empty} False fc env [<]) in
                  rewrite sym (appendNilRightNeutral vars) in args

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
    = do put UST at.atUnify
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

isWritten : (Int, (FC, Name)) -> Bool
isWritten (_, _, n) = isUserName n

-- An unsolved implicit is an error once no written hole left with it is
-- open: until then, filling that hole may still solve it.
export
checkDelayedHoles : {auto u : Ref UST UState} ->
                    Core (Maybe Error)
checkDelayedHoles
    = do ust <- get UST
         let left = map (filter (\h => isJust (lookup (fst h) ust.holes))) ust.delayedHoles
         pure $ case concat (reverse (filter (not . any isWritten) left)) of
                     [] => Nothing
                     hs => Just (UnsolvedHoles (map snd hs))

-- A hole is 'valid' - i.e. okay to leave unsolved for later - as long as it's
-- not guarded by a unification problem (in which case, report that the unification
-- problem is unsolved) and it doesn't depend on an implicit pattern variable
-- (in which case, perhaps suggest binding it explicitly)
checkValidHole : {auto c : Ref Ctxt Defs} ->
                 {auto u : Ref UST UState} ->
                 Int -> (Int, (FC, Name)) -> Core ()
checkValidHole base (idx, (fc, n))
  = when (idx >= base) $
      do defs <- get Ctxt
         Just gdef <- lookupCtxtExact (Resolved idx) (gamma defs)
              | Nothing => pure ()
         case definition gdef of
              BySearch {} =>
                  do defs <- get Ctxt
                     Just ty <- lookupTyExact n (gamma defs)
                          | Nothing => pure ()
                     throw (CantSolveGoal fc (gamma defs) Env.empty ty Nothing)
              Guess tm envb (con :: _) =>
                  do ust <- get UST
                     let Just (MkConstraint fc l env x y) = lookup con (constraints ust)
                          | Nothing => pure ()
                     put UST ({ guesses := noGuesses, waits := UnionFind.empty } ust)
                     xnf <- quoteCleared defs env x
                     ynf <- quoteCleared defs env y
                     throw (CantSolveEq fc (gamma defs) env xnf ynf)
              _ => do let ty = gdef.type
                      traverse_ checkRef !(traverse getFullName
                                             (keys (getRefs (Resolved (-1)) ty)))
  where
    checkRef : Name -> Core ()
    checkRef (PV n f)
        = throw (GenericMsg fc
                   ("Hole cannot depend on an unbound implicit " ++ show n))
    checkRef _ = pure ()

-- Bool flag says whether it's an error for there to have been holes left
-- in the last session. Usually we can leave them to the end, but it's not
-- valid for there to be holes remaining when checking a LHS.
-- Also throw an error if there are unresolved guarded constants or
-- unsolved searches
export
checkUserHolesAfter : {auto u : Ref UST UState} ->
                      {auto c : Ref Ctxt Defs} ->
                      Int -> Bool -> Core ()
checkUserHolesAfter base now
    = do gs_map <- getGuesses
         let gs = toList gs_map
         log "unify.unsolved" 10 $ "Unsolved guesses " ++ show gs
         List.traverse_ (checkValidHole base) gs
         hs <- toList <$> getCurrentHoles
         when (now && not (isNil hs || any isWritten hs)) $
              throw (UnsolvedHoles (map snd (nubBy nameEq hs)))
         -- Resolved by the end of the source file (`checkDelayedHoles`)
         unless (isNil hs) $ update UST { delayedHoles $= (hs ::) }
  where
    nameEq : (a, b, Name) -> (a, b, Name) -> Bool
    nameEq (_, _, x) (_, _, y) = x == y

dumpHole : {auto u : Ref UST UState} ->
           {auto c : Ref Ctxt Defs} ->
           LogTopic -> Nat -> (hole : Int) -> Core ()
dumpHole s n hole
    = do ust <- get UST
         defs <- get Ctxt
         case !(lookupCtxtExact (Resolved hole) (gamma defs)) of
          Nothing => pure ()
          Just gdef => do
           let ty = gdef.type
           case definition gdef of
             Guess tm envb constraints =>
                  do logString s.topic n $
                       "!" ++ show !(getFullName (Resolved hole)) ++ " : "
                           ++ show !(toFullNames !(normaliseHoles defs Env.empty ty))
                       ++ "\n\t  = "
                           ++ show !(normaliseHoles defs Env.empty tm)
                           ++ "\n\twhen"
                     traverse_ dumpConstraint constraints
             Hole _ p =>
                  logString s.topic n $
                    "?" ++ show (fullname gdef) ++ " : "
                        ++ show !(normaliseHoles defs Env.empty ty)
                        ++ if implbind p then " (ImplBind)" else ""
                        ++ if invertible gdef then " (Invertible)" else ""
             BySearch _ _ =>
                  logString s.topic n $
                     "Search " ++ show hole ++ " : " ++
                     show !(toFullNames !(normaliseHoles defs Env.empty ty))
             PMDef {} =>
                  log s 4 $
                     "Solved: " ++ show hole ++ " : " ++
                     show !(normalise defs Env.empty ty) ++
                     " = " ++ show !(normalise defs Env.empty (Ref emptyFC Func (Resolved hole)))
             ImpBind =>
                  log s 4 $
                      "Bound: " ++ show hole ++ " : " ++
                      show !(normalise defs Env.empty ty)
             Delayed =>
                  log s 4 $
                     "Delayed elaborator : " ++
                     show !(normalise defs Env.empty ty)
             _ => pure ()
  where
    dumpConstraint : Int -> Core ()
    dumpConstraint cid
        = do ust <- get UST
             defs <- get Ctxt
             case lookup cid (constraints ust) of
                  Nothing => pure ()
                  Just (MkConstraint _ lazy env x y) =>
                    do logString s.topic n $
                         "\t  " ++ show !(toFullNames !(quote defs env x))
                                ++ " =?= " ++ show !(toFullNames !(quote defs env y))
                       log s 5 $
                         "\t    from " ++ show !(toFullNames !(quoteCleared defs env x))
                            ++ " =?= " ++ show !(toFullNames !(quoteCleared defs env y))
                            ++ if lazy then "\n\t(lazy allowed)" else ""

export
dumpConstraints : {auto u : Ref UST UState} ->
                  {auto c : Ref Ctxt Defs} ->
                  LogTopic -> (verbosity : Nat) -> (all : Bool) -> Core ()
dumpConstraints s n all
    = do ust <- get UST
         defs <- get Ctxt
         when !(logging s n) $ do
           let hs = toList (allGuesses (guesses ust)) ++
                    toList (if all then holes ust else currentHoles ust)
           unless (isNil hs) $
             do logString s.topic n "--- CONSTRAINTS AND HOLES ---"
                traverse_ (dumpHole s n) (map fst hs)
