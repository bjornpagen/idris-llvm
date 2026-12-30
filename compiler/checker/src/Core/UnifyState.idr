-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020, 2026 Edwin Brady, Bjorn Pagen

module Core.UnifyState

import Core.Case.CaseTree
import Core.Context.Log
import Core.Env
import Core.Meta.Frontier
import Core.Meta.Store
import Core.Meta.Undo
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
     MkConstraint : {vars : _} ->
                    FC ->
                    (withLazy : Bool) ->
                    (env : Env Term vars) ->
                    (x : NF vars) -> (y : NF vars) ->
                    Constraint

||| The constraints a unification postponed, at least one, in the order they
||| were postponed.
public export
data Postponed = One Int | Both Postponed Postponed

export
postponedIds : Postponed -> List Int
postponedIds p = idsOnto p []
  where
    idsOnto : Postponed -> List Int -> List Int
    idsOnto (One c) rest = c :: rest
    idsOnto (Both x y) rest = idsOnto x (idsOnto y rest)

export
stillOpen : IntMap Constraint -> Postponed -> Maybe Postponed
stillOpen store (One c) = const (One c) <$> lookup c store
stillOpen store (Both xs ys)
    = case (stillOpen store xs, stillOpen store ys) of
           (Just xs', Just ys') => Just (Both xs' ys')
           (xs', Nothing) => xs'
           (Nothing, ys') => ys'

public export
data PolyConstraint : Type where
     MkPolyConstraint : {vars : _} ->
                        FC -> Env Term vars ->
                        (arg : Term vars) ->
                        (expty : NF vars) ->
                        (argty : NF vars) -> PolyConstraint

||| Pending definitional equality obligation deferred only when an open
||| metavariable blocks pure conversion during solution QTT checking.
public export
data TypeObligation : Type where
  MkTypeObligation : {vars : Scope} -> FC -> Env Term vars ->
                     (got : NF vars) -> (expected : NF vars) -> TypeObligation

||| Deferred boundary QTT verification entry for non-linear `FromHole` /
||| `FromRevision` solves whose `FinalAdmit` 0/1 usage succeeded, but emitted
||| open-meta `TypeObligation`s. Drained at the declaration boundary after
||| `solveConstraintsAfter ... LastChance` instead of entering `transact` per meta.
public export
record PendingQtt where
  constructor MkPendingQtt
  loc         : FC
  metaId      : MetaId
  isRevision  : Bool
  ambient     : Nat
  rhs         : ClosedTerm
  checkedTy   : ClosedTerm
  obligations : List TypeObligation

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
      tag : DelayReason -> Int
      tag CaseBlock = 1
      tag Ambiguity = 2
      tag LazyDelay = 3
      tag RecordUpdate = 4
      tag Rewrite = 5

data WaitHome = ParkWaiting | ParkDetermined

stripTok : (FC, Name, Int) -> (FC, Name)
stripTok (fc, nm, _) = (fc, nm)

export
record Guesses where
  constructor MkGuesses
  ready : IntMap (FC, Name)
  waiting : IntMap (FC, Name, Int)
  determined : IntMap (FC, Name, Int)
  guessesHeld : Nat
  nextWait : Int

export
isGuess : Int -> Guesses -> Bool
isGuess i gs = isJust (lookup i gs.ready) || isJust (lookup i gs.waiting)
                 || isJust (lookup i gs.determined)

export
allGuesses : Guesses -> IntMap (FC, Name)
allGuesses gs = mergeLeft gs.ready
                  (mergeLeft (map stripTok gs.waiting) (map stripTok gs.determined))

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

export
nextReady : Maybe Int -> Guesses -> Maybe (Int, (FC, Name))
nextReady after gs = nextIn after gs.ready

export
nextForDefaults : Maybe Int -> Guesses -> Maybe (Int, (FC, Name))
nextForDefaults after gs
    = earlierEntry (nextIn after gs.ready)
                   (map (\(i, entry) => (i, stripTok entry)) (nextIn after gs.determined))

oneTaken : Nat -> Nat
oneTaken (S n) = n
oneTaken Z = Z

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

export
record Held where
  constructor MkHeld
  searches : IntMap Int
  count : Nat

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

heldOne : Int -> Int -> Held
heldOne g tok = MkHeld (singleton g tok) 1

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

export
data NoSolve : Type where
  MkNoSolve : IntMap Nat -> NoSolve

export
data NoSolveGuard : Type where
  MkNoSolveGuard : List Int -> NoSolveGuard

emptyNoSolve : NoSolve
emptyNoSolve = MkNoSolve empty

public export
record UState where
  constructor MkUState
  holes : IntMap (FC, Name)
  guesses : Guesses
  currentHoles : IntMap (FC, Name)
  delayedHoles : List (List (Int, (FC, Name)))
  constraints : IntMap Constraint
  noSolve : NoSolve
  polyConstraints : List PolyConstraint
  dotConstraints : List (Name, DotReason, Constraint)
  openDots : Maybe (List Int)
  nextName : Int
  blockOrdinals : NameMap Nat
  nextConstraint : Int
  waits : UnionFind Waits
  solvedCount : Int
  pendingQtt : List PendingQtt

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
  , pendingQtt = []
  }

export
data UST : Type where

export
data DLY : Type where

public export
data DelayedElab : Type where
     MkDelayedElab : (Ref DLY (List (DelayReason, Int, NameMap (), DelayedElab)) ->
                      (Nat -> ClosedTerm -> Core ()) ->
                      Core (Core ())) ->
                     DelayedElab

public export
DelayedElabs : Type
DelayedElabs = List (DelayReason, Int, NameMap (), DelayedElab)

export
runDelayedElab : {auto dl : Ref DLY DelayedElabs} ->
                 DelayedElab -> (Nat -> ClosedTerm -> Core ()) -> Core (Core ())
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

export
genName : {auto c : Ref Ctxt Defs} ->
          {auto u : Ref UST UState} ->
          Ident -> Core Name
genName root
    = do mn <- freshMN root
         defs <- get Ctxt
         pure (NS (ownNS defs) mn)

export
genMVName : {auto c : Ref Ctxt Defs} ->
            {auto u : Ref UST UState} ->
            Name -> Core Name
genMVName (UN (Basic root)) = genName root
genMVName (UN (Field root)) = genName root
genMVName (UN Underscore) = genName (known K_)
genMVName (MN root _) = genName root
genMVName n = genName !(intern (show n))

export
genVarName : {auto c : Ref Ctxt Defs} ->
             {auto u : Ref UST UState} ->
             Ident -> Core Name
genVarName = freshMN

nextBlockOrdinal : {auto u : Ref UST UState} -> Name -> Core Nat
nextBlockOrdinal owner
    = do ust <- get UST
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

takeWoken : Int -> UnionFind Waits -> (Held, UnionFind Waits)
takeWoken = takeWith (\w => (w.woken, { woken := neutral } w))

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
        solvedCount $= (+ 1) } ust

export
madeInvertible : {auto u : Ref UST UState} -> Int -> Core ()
madeInvertible n = update UST (wake n UnknownChanged)

wokenBy : (search : Int) -> (tok : Int) -> (unknowns : IntMap ()) ->
          UnionFind Waits -> UnionFind Waits
wokenBy g tok ns cls
    = let w = MkWaits neutral (heldOne g tok) in
      foldl (\c, n => addTo n w c) cls (keys ns)

export
waitOn : {auto u : Ref UST UState} ->
         (search : Int) -> (unknowns : IntMap ()) -> Core ()
waitOn g ns
    = update UST $ \ust =>
        case parkGuess ParkWaiting g ust.guesses of
             Nothing => ust
             Just (tok, gs') =>
               { waits $= wokenBy g tok ns, guesses := gs' } ust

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

export
retryAll : {auto u : Ref UST UState} -> Core ()
retryAll = update UST { guesses $= \gs =>
             if IntMap.isEmpty gs.waiting then gs
                else { ready := mergeLeft gs.ready (map stripTok gs.waiting),
                       waiting := empty } gs }

export
clearGuesses : {auto u : Ref UST UState} -> Core ()
clearGuesses = update UST $ \ust =>
    { holes := ust.holes, delayedHoles := ust.delayedHoles, nextName := ust.nextName,
      blockOrdinals := ust.blockOrdinals, nextConstraint := ust.nextConstraint,
      solvedCount := ust.solvedCount, pendingQtt := ust.pendingQtt } initUState

dropHoleTables : Int -> UState -> UState
dropHoleTables n
    = { holes $= delete n,
        currentHoles $= delete n,
        openDots $= map (n ::) }

export
removeHole : {auto u : Ref UST UState} ->
             Int -> Core ()
removeHole n = update UST (wake n UnknownSolved . dropHoleTables n)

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
         case !(coreLift (lookupGoal defs.metas n)) of
              Just mid => removeHole mid
              Nothing  => whenJust (getNameID n defs.gamma) removeHole

export
isNoSolve : Int -> UState -> Bool
isNoSolve i ust = let MkNoSolve m = ust.noSolve in isJust (lookup i m)

export
noSolveKeys : UState -> List Int
noSolveKeys ust = let MkNoSolve m = ust.noSolve in IntMap.keys m

export
noSolveDepth : Int -> UState -> Nat
noSolveDepth i ust = let MkNoSolve m = ust.noSolve in maybe 0 S (lookup i m)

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
    Just (S k) => { noSolve := MkNoSolve (insert i k m) } ust

releaseNoSolves : {auto u : Ref UST UState} -> List Int -> Core ()
releaseNoSolves ids = update UST (\ust => foldl (\acc, i => releaseOne i acc) ust ids)

withNoSolves : {auto u : Ref UST UState} ->
               List Int -> Core a -> Core a
withNoSolves [] act = act
withNoSolves ids act = do
  update UST $ \ust =>
    let MkNoSolve m = ust.noSolve
        m' = foldl (\acc, i => acquireOne i acc) m ids
    in { noSolve := MkNoSolve m' } ust
  res <- catch act (\err => releaseNoSolves ids *> throw err)
  releaseNoSolves ids
  pure res

export
withNoSolveGuard : {auto u : Ref UST UState} ->
                   NoSolveGuard -> Core a -> Core a
withNoSolveGuard (MkNoSolveGuard ids) act = do
  ust <- get UST
  withNoSolves (filter (\i => not (isNoSolve i ust)) ids) act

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

export
closeDots : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} -> (outer : Maybe (List Int)) -> Core ()
closeDots outer
    = do noted <- openDots <$> get UST
         update UST { openDots := outer }
         traverse_ close (fromMaybe [] noted)
  where
    close : MetaId -> Core ()
    close mid = do
      defs <- get Ctxt
      whenJust !(lookupMeta mid) $ \entry => do
        mty <- coreLift (materializeMetaType defs.metas mid entry)
        ty' <- undotted mty
        when (ty' /= mty) $
          ignore $ coreLift (reviseMetaType (metaUndoLogger defs) defs.metas mid ty')
        case entry.state of
          Solved _ rhs _ deps => do
            rhs' <- undotted rhs
            when (rhs' /= rhs) $
              solveMetaCtxt mid rhs' Nothing deps entry.transparent
          Unsolved _ => case entry.kind of
            MetaGuess tm cs deps => do
              tm' <- undotted tm
              when (tm' /= tm) $
                ignore $ coreLift (updateMetaGuess (metaUndoLogger defs) defs.metas mid tm' cs deps)
            _ => pure ()

export
getHoles : {auto u : Ref UST UState} ->
           Core (IntMap (FC, Name))
getHoles = holes <$> get UST

export
getGuesses : {auto u : Ref UST UState} ->
           Core (IntMap (FC, Name))
getGuesses = (allGuesses . guesses) <$> get UST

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

data EntryKind = HoleEntry | GuessEntry

data ScopeBind = DropLets | SearchLets | KeepLets

scopeArgs : {0 vars : Scope} -> ScopeBind -> FC -> Env Term vars -> List (Term vars)
scopeArgs bind fc env = go [<] env []
  where
    go : {0 seen : SnocList Name} -> {0 rest : Scope} ->
         SnocList.SizeOf.SizeOf seen -> Env Term rest ->
         List (Term (seen <>> rest)) -> List (Term (seen <>> rest))
    go s [] acc = acc
    go {rest = x :: xs} s (b :: bs) acc =
      let bound = isLet b
          keep = case bind of
                      KeepLets => True
                      SearchLets => not bound
                      DropLets => not bound in
      go (s :< x) bs $
        if keep
           then Local fc (Just bound) (MkIx s.sizeInt) :: acc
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
                EntryKind -> ScopeBind -> (noCyc : Bool) -> Maybe Nat ->
                FC -> RigCount -> Env Term vars -> Name -> Term vars -> MetaKind ->
                Core (MetaId, ClosedTerm, Term vars)
registerEntry kind bind nocyc mAmb fc rig env n ty mkind
    = do let hty = case bind of
                        KeepLets => abstractFullEnvType fc env ty
                        SearchLets => abstractEnvType fc env ty
                        DropLets => abstractEnvTypePruned fc env ty
         let args = scopeArgs bind fc env
             amb  = fromMaybe (length args) mAmb
             mentry = MkMetaEntry fc n rig amb nocyc False False mkind (Unsolved (MetaTyTerm hty))
         idx <- allocMeta mentry
         case kind of
              HoleEntry => update UST { holes $= insert idx (fc, n), openDots $= map (idx ::),
                                        currentHoles $= insert idx (fc, n) }
              GuessEntry => update UST { guesses $= insertReady idx (fc, n), openDots $= map (idx ::) }
         pure (idx, hty, Meta fc n idx args)

export
newMetaLets : {vars : _} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
              FC -> RigCount -> Env Term vars -> Name -> Term vars -> MetaKind ->
              Bool -> Bool -> Core (MetaId, Term vars)
newMetaLets fc rig env n ty mkind nocyc lets
    = do (idx, _, tm) <- registerEntry HoleEntry (if lets then KeepLets else DropLets) nocyc Nothing fc rig env n ty mkind
         pure (idx, tm)

export
newMeta : {vars : _} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
          FC -> RigCount -> Env Term vars -> Name -> Term vars -> MetaKind ->
          Bool -> Core (MetaId, Term vars)
newMeta fc r env n ty mkind cyc = newMetaLets fc r env n ty mkind cyc False

export
mkConstantCount : {vars : _} -> FC -> Env Term vars -> Term vars -> (ClosedTerm, Nat)
mkConstantCount fc env tm = go Z env tm
  where
    go : {vs : _} -> Nat -> Env Term vs -> Term vs -> (ClosedTerm, Nat)
    go n [] tm = (tm, n)
    go n (b@(Let {}) :: env) tm =
      case shrink tm (Drop Refl) of
        Just tm' => go n env tm'
        Nothing  => go (S n) env (Bind fc _ b tm)
    go {vs = x :: _} n (b :: env) tm =
      go (S n) env (Bind fc x (Lam (binderLoc b) (multiplicity b) Explicit (binderType b)) tm)

export
newConstant : {vars : _} -> {auto u : Ref UST UState} -> {auto c : Ref Ctxt Defs} ->
              FC -> RigCount -> Env Term vars ->
              (tm : Term vars) -> (ty : Term vars) -> (constrs : Postponed) ->
              Core (Term vars)
newConstant fc rig env tm ty constrs
    = do cn <- genName (known Kpostpone)
         let (closedTm, amb) = mkConstantCount fc env tm
             cids = postponedIds constrs
             guessDeps = IntMap.keys (termMetas IntMap.empty closedTm)
             mkind = MetaGuess closedTm cids guessDeps
         (idx, _, res) <- registerEntry GuessEntry DropLets False (Just amb) fc rig env cn ty mkind
         update Ctxt { frontiers $= onGuessWritten idx [] guessDeps }
         pure res

export
newSearch : {vars : _} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
            FC -> RigCount -> Name -> Env Term vars -> Name -> Term vars ->
            Core (MetaId, Term vars)
newSearch fc rig def env n ty
    = do (idx, _, tm) <- registerEntry GuessEntry SearchLets False Nothing fc rig env n ty (MetaSearch rig def)
         pure (idx, tm)

export
newDelayed : {vars : _} -> {auto u : Ref UST UState} -> {auto c : Ref Ctxt Defs} ->
             FC -> RigCount -> Env Term vars -> Name -> (ty : Term vars) ->
             Core (MetaId, Term vars)
newDelayed fc rig env n ty
    = do (idx, _, tm) <- registerEntry HoleEntry DropLets False Nothing fc rig env n ty MetaDelayed
         pure (idx, tm)

public export
data Ledger : List Type -> Type where
  Nil : Ledger []
  (::) : {0 lt : Type} -> {0 l : lt} -> Ref l t -> Ledger ts -> Ledger (t :: ts)

||| Post-trial state captured when a `speculate` trial succeeds (`Gave`),
||| carrying the self-contained `TrailDelta` needed by `adopt` / `withMoment`.
public export
record Moment (ts : List Type) where
  constructor MkMoment
  atUnify : UState
  atCtxt  : Defs
  atRefs  : All (\ty => ty) ts
  atDelta : TrailDelta ContextSlot ClosedNF

private
record Checkpoint (ts : List Type) where
  constructor MkCheckpoint
  atMark  : UndoMark
  atUnify : UState
  atCtxt  : Defs
  atRefs  : All (\ty => ty) ts

public export
data Trial : List Type -> Type -> Type where
  Threw : Error -> Trial ts a
  Gave : a -> Moment ts -> Trial ts a

export
outcomeOf : Trial ts a -> Either Error a
outcomeOf (Threw err) = Left err
outcomeOf (Gave x _) = Right x

export
given : Trial ts a -> Core a
given = either throw pure . outcomeOf

heldBy : Ledger ts -> Core (All (\ty => ty) ts)
heldBy [] = pure []
heldBy ((::) {l} r rs) = pure (!(get l {ref = r}) :: !(heldBy rs))

writeBack : Ledger ts -> All (\ty => ty) ts -> Core ()
writeBack [] [] = pure ()
writeBack ((::) {l} r rs) (v :: vs) = do
  put l {ref = r} v
  writeBack rs vs

checkpoint : {auto c : Ref Ctxt Defs} ->
             {auto u : Ref UST UState} ->
             Ledger ts -> Core (Checkpoint ts)
checkpoint ledger =
  pure (MkCheckpoint !(saveCtxtMark) !(get UST) !(get Ctxt) !(heldBy ledger))

restoreCheckpoint : {auto c : Ref Ctxt Defs} ->
                    {auto u : Ref UST UState} ->
                    Ledger ts -> Checkpoint ts -> Core ()
restoreCheckpoint ledger cp = do
  rollbackCtxtTo cp.atMark cp.atCtxt
  put UST cp.atUnify
  writeBack ledger cp.atRefs

export
speculate : {auto c : Ref Ctxt Defs} ->
            {auto u : Ref UST UState} ->
            Ledger ts -> Core a -> Core (Trial ts a)
speculate ledger trial = do
  start <- checkpoint ledger
  ignore branch
  outcome <- catch (Right <$> trial) (pure . Left)
  case outcome of
    Left err => do
      restoreCheckpoint ledger start
      pure (Threw err)
    Right res => do
      delta <- captureCtxtDelta start.atMark
      let end = MkMoment !(get UST) !(get Ctxt) !(heldBy ledger) delta
      restoreCheckpoint ledger start
      pure (Gave res end)

export
adopt : {auto c : Ref Ctxt Defs} ->
        {auto u : Ref UST UState} ->
        Ledger ts -> Moment ts -> Core ()
adopt ledger end = do
  enclosingDepth <- (.gamma.branchDepth) <$> get Ctxt
  put UST end.atUnify
  put Ctxt end.atCtxt
  writeBack ledger end.atRefs
  replayCtxtDelta enclosingDepth end.atDelta
  commit

export
withMoment : {auto c : Ref Ctxt Defs} ->
             {auto u : Ref UST UState} ->
             Ledger ts -> Moment ts -> Core a -> Core a
withMoment ledger end act = do
  saved <- checkpoint ledger
  ignore branch
  put UST end.atUnify
  put Ctxt end.atCtxt
  writeBack ledger end.atRefs
  enclosing <- (.gamma.branchDepth) <$> get Ctxt
  replayCtxtDelta (max 1 enclosing) end.atDelta
  catch (do x <- act
            restoreCheckpoint ledger saved
            pure x)
        (\err => do restoreCheckpoint ledger saved
                    throw err)

export
attempt : {auto c : Ref Ctxt Defs} ->
          {auto u : Ref UST UState} ->
          Ledger ts -> Core a -> Core (Either Error a)
attempt ledger trial = do
  start <- checkpoint ledger
  ignore branch
  catch (do res <- trial
            commit
            pure (Right res))
        (\err => do restoreCheckpoint ledger start
                    pure (Left err))

export
recover : {auto c : Ref Ctxt Defs} ->
          {auto u : Ref UST UState} ->
          Ledger ts -> Core a -> (Error -> Core a) -> Core a
recover ledger trial handler
    = do Right res <- attempt ledger trial
              | Left err => handler err
         pure res

------------------------------------------------------------------------------
-- W3.2a: Boundary QTT obligation queue (`UST.pendingQtt`)
------------------------------------------------------------------------------

export
clearPendingQttFor : {auto u : Ref UST UState} -> MetaId -> Core ()
clearPendingQttFor mid = do
  ust <- get UST
  when (not (isNil ust.pendingQtt)) $
    put UST ({ pendingQtt $= filter (\p => p.metaId /= mid) } ust)

export
enqueuePendingQtt : {auto u : Ref UST UState} -> PendingQtt -> Core ()
enqueuePendingQtt entry =
  update UST { pendingQtt $= (entry ::) . filter (\p => p.metaId /= entry.metaId) }

export
takePendingQttAfter : {auto u : Ref UST UState} -> MetaId -> Core (List PendingQtt)
takePendingQttAfter base = do
  ust <- get UST
  case ust.pendingQtt of
    [] => pure []
    ps => do
      let (nowRev, keep) = partition (\p => p.metaId >= base) ps
      put UST ({ pendingQtt := keep } ust)
      pure (reverse nowRev)

export
takeAllPendingQtt : {auto u : Ref UST UState} -> Core (List PendingQtt)
takeAllPendingQtt = do
  ust <- get UST
  case ust.pendingQtt of
    [] => pure []
    ps => do
      put UST ({ pendingQtt := [] } ust)
      pure (reverse ps)

export
clearAllPendingQtt : {auto u : Ref UST UState} -> Core ()
clearAllPendingQtt = update UST { pendingQtt := [] }

export
assertNoPendingQttAfter : {auto u : Ref UST UState} -> MetaId -> Core ()
assertNoPendingQttAfter base = do
  ust <- get UST
  case find (\p => p.metaId >= base) ust.pendingQtt of
    Nothing => pure ()
    Just p  => throw (GenericMsg p.loc "Undrained pending QTT obligation at elaboration boundary")

isWritten : {auto c : Ref Ctxt Defs} -> (Int, (FC, Name)) -> Core Bool
isWritten (i, _) = maybe False isOpenWrittenGoal <$> lookupMeta i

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

export
checkUserHolesAfter : {auto u : Ref UST UState} -> {auto c : Ref Ctxt Defs} ->
                      Int -> Bool -> Core ()
checkUserHolesAfter base now
    = do when now $ assertNoPendingQttAfter base
         ust <- get UST
         defs <- get Ctxt
         let gs = toList (allGuesses (guesses ust))
         List.traverse_ (checkValid ust defs) gs
         let hs = toList (currentHoles ust)
         when (now && not (isNil hs)) $
              unless !(anyM isWritten hs) (throw (UnsolvedHoles (map snd (nubBy nameEq hs))))
         unless (isNil hs) $ update UST { delayedHoles $= (hs ::) }
  where
    nameEq : (a, b, Name) -> (a, b, Name) -> Bool
    nameEq (_, _, x) (_, _, y) = x == y

    checkValid : UState -> Defs -> (MetaId, (FC, Name)) -> Core ()
    checkValid ust defs (idx, (fc, _)) = when (idx >= base) $ do
      Just entry <- lookupMeta idx | Nothing => pure ()
      when (isUnsolvedMeta entry) $ case entry.kind of
           MetaSearch {} => do
             mty <- coreLift (materializeMetaType defs.metas idx entry)
             throw (CantSolveGoal fc (gamma defs) Env.empty mty Nothing)
           MetaGuess _ (con :: _) _ =>
             case lookup con (constraints ust) of
                  Nothing => pure ()
                  Just (MkConstraint cfc _ env x y) =>
                    throw (CantSolveEq cfc (gamma defs) env !(quoteCleared defs env x) !(quoteCleared defs env y))
           _ => pure ()
