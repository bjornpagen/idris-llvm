-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2026 Bjorn Pagen
||| Dependency-scoped metavariable frontier graph and `O(1)` backward cycle
||| check, eliminating global `Defs.frontiers := IntMap.empty` wipes and
||| `O(N^2)` per-solve `SolutionGraph` AST traversals.
module Core.Meta.Frontier

import Core.Meta.Store
import Core.TT
import Data.List
import Data.Maybe
import Libraries.Data.IntMap

%default total

||| Abstract dependency view of a `MetaEntry nf` slot.
public export
data MetaNodeView : Type where
  NodeSolved : (directDeps : List MetaId) -> MetaNodeView
  NodeOpen   : MetaNodeView
  NodeClosed : MetaNodeView

||| Classify a `Core.Meta.Store.MetaEntry` in `O(1)` with zero AST traversal.
public export %inline
classifyMetaEntry : MetaEntry nf -> MetaNodeView
classifyMetaEntry e = case (e.kind, e.state) of
  (_, Solved _ _ _ deps) => NodeSolved deps
  (MetaImpBind, _)       => NodeClosed
  _                      => NodeOpen

export %inline
readMetaNodeView : HasIO io => MetaStore nf -> MetaId -> io MetaNodeView
readMetaNodeView store mid =
  maybe NodeClosed classifyMetaEntry <$> readMeta store mid

export
readMetaTypeSeeds : HasIO io => (ClosedTerm -> IntMap ()) ->
                    MetaStore nf -> MetaId -> io (IntMap ())
readMetaTypeSeeds extract store mid = do
  Just e <- readMeta store mid | Nothing => pure IntMap.empty
  pure (if isUnsolvedMeta e then extract (metaEntryTypeTerm e) else IntMap.empty)

||| Pure work counters reported back to `Core.Trace.WorkDone`.
public export
record FrontierStats where
  constructor MkFrontierStats
  hits, misses, evictions, cycleSteps : Nat

public export
emptyFrontierStats : FrontierStats
emptyFrontierStats = MkFrontierStats 0 0 0 0

public export
Semigroup FrontierStats where
  a <+> b = MkFrontierStats (a.hits + b.hits) (a.misses + b.misses)
                            (a.evictions + b.evictions) (a.cycleSteps + b.cycleSteps)

public export
Monoid FrontierStats where
  neutral = emptyFrontierStats

||| Persistent dependency-scoped frontier cache stored on `Defs` (`O(1)` exact
||| rollback & `adopt` via `Moment.atCtxt`, zero `UndoTrail` entries):
||| - (I1) `v in directDeps(u) <=> u in revDirect[v]` for `Solved` & `MetaGuess`
|||        `u`, `revNodes == |dom(revDirect)|`, zero empty buckets.
||| - (I2) `i in dom(cached) => i is Solved /\ cached[i] == F*(i) <= Open(M)`
|||        (exact contracted open frontier; hits do 0 child recursion).
||| - (I3) `revFront[k] == { i in dom(cached) | k in cached[i] }`, zero empty
|||        buckets (solving `k` evicts ONLY `revFront[k]`).
public export
record FrontierGraph where
  constructor MkFrontierGraph
  revDirect : IntMap (IntMap ())
  revNodes  : Nat
  cached    : IntMap (IntMap ())
  revFront  : IntMap (IntMap ())

export
emptyFrontierGraph : FrontierGraph
emptyFrontierGraph = MkFrontierGraph IntMap.empty 0 IntMap.empty IntMap.empty

export %inline
lookupCachedFrontier : MetaId -> FrontierGraph -> Maybe (IntMap ())
lookupCachedFrontier i fg = IntMap.lookup i fg.cached

private
predNat : Nat -> Nat
predNat (S k) = k
predNat Z = Z

private
addRevDirectOne : MetaId -> MetaId -> FrontierGraph -> FrontierGraph
addRevDirectOne u v fg = case IntMap.lookup v fg.revDirect of
  Nothing => { revDirect $= IntMap.insert v (IntMap.singleton u ()), revNodes $= S } fg
  Just b  => case IntMap.lookup u b of
    Just () => fg
    Nothing => { revDirect $= IntMap.insert v (IntMap.insert u () b) } fg

private
delRevDirectOne : MetaId -> MetaId -> FrontierGraph -> FrontierGraph
delRevDirectOne u v fg = case IntMap.lookup v fg.revDirect of
  Nothing => fg
  Just b  => case IntMap.lookup u b of
    Nothing => fg
    Just () =>
      let b' = IntMap.delete u b in
      if IntMap.isEmpty b'
         then { revDirect $= IntMap.delete v, revNodes $= predNat } fg
         else { revDirect $= IntMap.insert v b' } fg

export
setDirectDeps : MetaId -> (oldDeps, newDeps : List MetaId) ->
                FrontierGraph -> FrontierGraph
setDirectDeps u oldDeps newDeps fg0 =
  let fg1 = foldl (\g, v => delRevDirectOne u v g) fg0 oldDeps
  in foldl (\g, v => addRevDirectOne u v g) fg1 newDeps

private
addRevFrontOne : MetaId -> MetaId -> IntMap (IntMap ()) -> IntMap (IntMap ())
addRevFrontOne i k rf = case IntMap.lookup k rf of
  Nothing => IntMap.insert k (IntMap.singleton i ()) rf
  Just b  => IntMap.insert k (IntMap.insert i () b) rf

private
delRevFrontOne : MetaId -> MetaId -> IntMap (IntMap ()) -> IntMap (IntMap ())
delRevFrontOne i k rf = case IntMap.lookup k rf of
  Nothing => rf
  Just b  =>
    let b' = IntMap.delete i b in
    if IntMap.isEmpty b' then IntMap.delete k rf else IntMap.insert k b' rf

export
evictFrontier : MetaId -> FrontierGraph -> (Nat, FrontierGraph)
evictFrontier i fg = case IntMap.lookup i fg.cached of
  Nothing => (0, fg)
  Just fr =>
    let rf' = foldl (\m, k => delRevFrontOne i k m) fg.revFront (IntMap.keys fr)
    in (1, { cached $= IntMap.delete i, revFront := rf' } fg)

export
evictFrontiers : List MetaId -> FrontierGraph -> (Nat, FrontierGraph)
evictFrontiers [] fg = (0, fg)
evictFrontiers (i :: is) fg =
  let (c1, fg1) = evictFrontier i fg
      (c2, fg2) = evictFrontiers is fg1
  in (c1 + c2, fg2)

export
cacheFrontier : MetaId -> IntMap () -> FrontierGraph -> FrontierGraph
cacheFrontier i fr fg0 =
  let (_, fg1) = evictFrontier i fg0
      rf' = foldl (\m, k => addRevFrontOne i k m) fg1.revFront (IntMap.keys fr)
  in { cached $= IntMap.insert i fr, revFront := rf' } fg1

-- Unified total layer-by-layer backward BFS over `revDirect`.
-- Shortest simple path depth `L` satisfies `L <= |dom(revDirect)| == fg.revNodes`
-- because all `L` predecessors have non-empty buckets in `dom(revDirect)`.
private
addBfsParents : MetaId -> Maybe (IntMap ()) -> List MetaId ->
                IntMap () -> List MetaId -> Nat ->
                (Bool, IntMap (), List MetaId, Nat)
addBfsParents _ _ [] seen next steps = (False, seen, next, steps)
addBfsParents origin stopAt (p :: ps) seen next steps =
  case stopAt of
    Just targets =>
      if isJust (IntMap.lookup p targets)
         then (True, seen, [], S steps)
         else step p
    Nothing => step p
  where
    step : MetaId -> (Bool, IntMap (), List MetaId, Nat)
    step q =
      if q == origin || isJust (IntMap.lookup q seen)
         then addBfsParents origin stopAt ps seen next (S steps)
         else addBfsParents origin stopAt ps (IntMap.insert q () seen) (q :: next) (S steps)

private
expandBfsLayer : MetaId -> Maybe (IntMap ()) -> IntMap (IntMap ()) ->
                 IntMap () -> List MetaId -> Nat -> List MetaId ->
                 (Bool, IntMap (), List MetaId, Nat)
expandBfsLayer _ _ _ seen next steps [] = (False, seen, next, steps)
expandBfsLayer origin stopAt rev seen next steps (cur :: rest) =
  case IntMap.lookup cur rev of
    Nothing => expandBfsLayer origin stopAt rev seen next steps rest
    Just parents =>
      let (hit, seen', next', steps') =
            addBfsParents origin stopAt (IntMap.keys parents) seen next steps
      in if hit
            then (True, seen', [], steps')
            else expandBfsLayer origin stopAt rev seen' next' steps' rest

private
bfsRevLayers : Nat -> MetaId -> Maybe (IntMap ()) -> IntMap (IntMap ()) ->
               IntMap () -> Nat -> List MetaId -> (Bool, IntMap (), Nat)
bfsRevLayers Z _ _ _ seen steps _ = (False, seen, steps)
bfsRevLayers _ _ _ _ seen steps [] = (False, seen, steps)
bfsRevLayers (S fuel) origin stopAt rev seen steps layer =
  let (hit, seen', nextLayer, steps') =
        expandBfsLayer origin stopAt rev seen [] steps layer
  in if hit
        then (True, seen', steps')
        else case nextLayer of
               [] => (False, seen', steps')
               _  => bfsRevLayers fuel origin stopAt rev seen' steps' nextLayer

||| Exact reverse-dependency closure `{ u /= mref | u ->+ mref }` (`O(1)` when
||| `mref` has no reverse dependents).
export
revDirectClosure : FrontierGraph -> MetaId -> (IntMap (), Nat)
revDirectClosure fg mref = case IntMap.lookup mref fg.revDirect of
  Nothing => (IntMap.empty, 0)
  Just _  =>
    let (_, seen, steps) =
          bfsRevLayers (S fg.revNodes) mref Nothing fg.revDirect IntMap.empty 0 [mref]
    in (seen, steps)

||| Backward cycle check (`O(1)` whenever `revDirect[mref]` is empty).
export
reachesAnyBack : FrontierGraph -> MetaId -> (targets : IntMap ()) -> (Bool, Nat)
reachesAnyBack fg mref targets =
  if IntMap.isEmpty targets then (False, 0)
  else if isJust (IntMap.lookup mref targets) then (True, 0)
  else case IntMap.lookup mref fg.revDirect of
         Nothing => (False, 0)
         Just _  =>
           let (hit, _, steps) =
                 bfsRevLayers (S fg.revNodes) mref (Just targets) fg.revDirect IntMap.empty 0 [mref]
           in (hit, steps)

public export
record CycleCheck where
  constructor MkCycleCheck
  isCyclic   : Bool
  revClosure : IntMap ()
  steps      : Nat

export
checkCycleAndRev : FrontierGraph -> MetaId -> (directRhs : IntMap ()) ->
                   (isRevision : Bool) -> CycleCheck
checkCycleAndRev fg mref directRhs False =
  let (hit, steps) = reachesAnyBack fg mref directRhs
  in MkCycleCheck hit IntMap.empty steps
checkCycleAndRev fg mref directRhs True =
  if isJust (IntMap.lookup mref directRhs)
     then MkCycleCheck True IntMap.empty 0
     else case IntMap.lookup mref fg.revDirect of
            Nothing => MkCycleCheck False IntMap.empty 0
            Just _  =>
              let (revClose, steps) = revDirectClosure fg mref
                  hit = any (\v => isJust (IntMap.lookup v revClose)) (IntMap.keys directRhs)
              in MkCycleCheck hit revClose steps

export
onMetaSolved : MetaId -> (oldDeps, newDeps : List MetaId) ->
               FrontierGraph -> (Nat, FrontierGraph)
onMetaSolved mref oldDeps newDeps fg0 =
  let fg1 = setDirectDeps mref oldDeps newDeps fg0
      deps = maybe [mref] (\b => mref :: IntMap.keys b) (IntMap.lookup mref fg1.revFront)
  in evictFrontiers deps fg1

export
onMetaRevised : MetaId -> (oldDeps, newDeps : List MetaId) ->
                (revClose : IntMap ()) -> FrontierGraph -> (Nat, FrontierGraph)
onMetaRevised mref oldDeps newDeps revClose fg0 =
  let (evicted, fg1) = evictFrontiers (mref :: IntMap.keys revClose) fg0
  in (evicted, setDirectDeps mref oldDeps newDeps fg1)

export
onMetaBound : MetaId -> FrontierGraph -> (Nat, FrontierGraph)
onMetaBound mref fg0 =
  let fg1 = setDirectDeps mref [] [] fg0
      deps = maybe [mref] (\b => mref :: IntMap.keys b) (IntMap.lookup mref fg1.revFront)
  in evictFrontiers deps fg1

export %inline
onGuessWritten : MetaId -> (oldDeps, newDeps : List MetaId) ->
                 FrontierGraph -> FrontierGraph
onGuessWritten = setDirectDeps

export %inline
onGuessCleared : MetaId -> (oldDeps : List MetaId) -> FrontierGraph -> FrontierGraph
onGuessCleared hid oldDeps = setDirectDeps hid oldDeps []

private
data FrState = FrExact (IntMap ()) | FrCyclic

private
addFr : FrState -> FrState -> FrState
addFr FrCyclic _ = FrCyclic
addFr _ FrCyclic = FrCyclic
addFr (FrExact a) (FrExact b) = FrExact (IntMap.mergeLeft a b)

private
record WalkState where
  constructor MkWalkState
  fg       : FrontierGraph
  visiting : IntMap ()
  done     : IntMap ()
  openSet  : IntMap ()
  hits     : Nat
  misses   : Nat

private
foldChildren : Monad m => (WalkState -> MetaId -> m (WalkState, FrState)) ->
               WalkState -> FrState -> List MetaId -> m (WalkState, FrState)
foldChildren _ st acc [] = pure (st, acc)
foldChildren step st acc (j :: js) = do
  (st', out) <- step st j
  foldChildren step st' (addFr acc out) js

private
visitNode : Monad m => Nat -> (MetaId -> m MetaNodeView) ->
            WalkState -> MetaId -> m (WalkState, FrState)
visitNode fuel classify st i =
  if isJust (IntMap.lookup i st.openSet)
     then pure (st, FrExact (IntMap.singleton i ()))
     else if isJust (IntMap.lookup i st.visiting)
             then pure (st, FrCyclic)
             else case IntMap.lookup i st.fg.cached of
                    Just fr =>
                      let st' = if IntMap.isEmpty fr || isJust (IntMap.lookup i st.done)
                                   then { hits $= S } st
                                   else { done $= IntMap.insert i ()
                                        , openSet $= (\os => IntMap.mergeLeft os fr)
                                        , hits $= S } st
                      in pure (st', FrExact fr)
                    Nothing => do
                      case !(classify i) of
                        NodeClosed => pure (st, FrExact IntMap.empty)
                        NodeOpen =>
                          pure ({ openSet $= IntMap.insert i (), done $= IntMap.insert i () } st,
                                FrExact (IntMap.singleton i ()))
                        NodeSolved [] => pure ({ hits $= S } st, FrExact IntMap.empty)
                        NodeSolved deps@(_ :: _) => case fuel of
                          Z => pure (st, FrCyclic)
                          S remFuel => do
                            (st1, acc) <- foldChildren (visitNode remFuel classify)
                                            ({ visiting $= IntMap.insert i () } st)
                                            (FrExact IntMap.empty) deps
                            let st2 = { visiting $= IntMap.delete i } st1
                            pure $ case acc of
                              FrCyclic   => (st2, FrCyclic)
                              FrExact fr => ({ fg $= cacheFrontier i fr
                                             , done $= IntMap.insert i ()
                                             , misses $= S } st2, FrExact fr)

private
walkSeedsM : Monad m => Nat -> (MetaId -> m MetaNodeView) ->
             WalkState -> List MetaId -> m WalkState
walkSeedsM _ _ st [] = pure st
walkSeedsM fuel classify st (i :: is) = do
  (st', _) <- visitNode fuel classify st i
  walkSeedsM fuel classify st' is

export
collectBareFrontierM : Monad m => (fuel : Nat) -> (MetaId -> m MetaNodeView) ->
                       FrontierGraph -> IntMap () ->
                       m (FrontierGraph, FrontierStats, IntMap ())
collectBareFrontierM fuel classify fg0 seeds =
  if IntMap.isEmpty seeds
     then pure (fg0, emptyFrontierStats, IntMap.empty)
     else do
       st <- walkSeedsM fuel classify
               (MkWalkState fg0 IntMap.empty IntMap.empty IntMap.empty 0 0)
               (IntMap.keys seeds)
       pure (st.fg, MkFrontierStats st.hits st.misses 0 0, st.openSet)

private
expandTypeSeedsM : Monad m => (MetaId -> m (IntMap ())) ->
                   IntMap () -> List MetaId -> m (IntMap ())
expandTypeSeedsM _ acc [] = pure acc
expandTypeSeedsM typeSeedsOf acc (k :: ks) = do
  seeds <- typeSeedsOf k
  expandTypeSeedsM typeSeedsOf (IntMap.mergeLeft acc seeds) ks

private
typeDepRoundsM : Monad m => Nat -> Nat -> (MetaId -> m MetaNodeView) ->
                 (MetaId -> m (IntMap ())) -> IntMap () ->
                 FrontierGraph -> FrontierStats -> IntMap () ->
                 m (FrontierGraph, FrontierStats, IntMap ())
typeDepRoundsM Z _ _ _ _ fg stats openSet = pure (fg, stats, openSet)
typeDepRoundsM (S r) walkFuel classify typeSeedsOf typedSeen fg stats openSet =
  let fresh = filter (\k => isNothing (IntMap.lookup k typedSeen)) (IntMap.keys openSet) in
  case fresh of
    [] => pure (fg, stats, openSet)
    _  => do
      let typedSeen' = foldl (\m, k => IntMap.insert k () m) typedSeen fresh
      tSeeds <- expandTypeSeedsM typeSeedsOf IntMap.empty fresh
      if IntMap.isEmpty tSeeds
         then pure (fg, stats, openSet)
         else do
           (fg', stats2, more) <- collectBareFrontierM walkFuel classify fg tSeeds
           typeDepRoundsM r walkFuel classify typeSeedsOf typedSeen'
                          fg' (stats <+> stats2) (IntMap.mergeLeft openSet more)

export
collectWithTypeDepsM : Monad m => (fuel : Nat) -> (MetaId -> m MetaNodeView) ->
                       (MetaId -> m (IntMap ())) -> FrontierGraph -> IntMap () ->
                       m (FrontierGraph, FrontierStats, IntMap ())
collectWithTypeDepsM fuel classify typeSeedsOf fg0 seeds = do
  (fg1, stats1, open1) <- collectBareFrontierM fuel classify fg0 seeds
  if IntMap.isEmpty open1
     then pure (fg1, stats1, open1)
     else typeDepRoundsM fuel fuel classify typeSeedsOf IntMap.empty fg1 stats1 open1
