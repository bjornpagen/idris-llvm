-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2026 Bjorn Pagen
||| Which open unknowns each solution reaches, and which unknowns name which,
||| kept as solutions are written: a write drops the frontiers it changes and
||| no other, and a cyclic solution is found from what already names its hole.
module Core.Meta.Frontier

import Core.Meta.Store
import Core.TT
import Data.List
import Data.Maybe
import Data.Nat
import Libraries.Data.IntMap

%default total

||| What an entry is to a dependency query.
public export
data MetaNodeView : Type where
  NodeSolved : (directDeps : List MetaId) -> MetaNodeView
  NodeOpen   : MetaNodeView
  NodeClosed : MetaNodeView

||| An implicitly bound name is no unknown: nothing will solve it.
export
readMetaNodeView : HasIO io => MetaStore -> MetaId -> io MetaNodeView
readMetaNodeView store mid = do
  Just e <- readMeta store mid | Nothing => pure NodeClosed
  pure $ case (e.kind, e.state) of
    (_, Solved _ deps) => NodeSolved deps
    (MetaImpBind, _)     => NodeClosed
    _                    => NodeOpen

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
  revDirect : MetaMap (MetaMap ())
  revNodes  : Nat
  cached    : MetaMap (MetaMap ())
  revFront  : MetaMap (MetaMap ())

export
emptyFrontierGraph : FrontierGraph
emptyFrontierGraph = MkFrontierGraph IntMap.empty 0 IntMap.empty IntMap.empty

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
         then { revDirect $= IntMap.delete v, revNodes $= pred } fg
         else { revDirect $= IntMap.insert v b' } fg

export
setDirectDeps : MetaId -> (oldDeps, newDeps : List MetaId) ->
                FrontierGraph -> FrontierGraph
setDirectDeps u oldDeps newDeps fg0 =
  let fg1 = foldl (\g, v => delRevDirectOne u v g) fg0 oldDeps
  in foldl (\g, v => addRevDirectOne u v g) fg1 newDeps

private
addRevFrontOne : MetaId -> MetaId -> MetaMap (MetaMap ()) -> MetaMap (MetaMap ())
addRevFrontOne i k = IntMap.insertWith IntMap.mergeLeft k (IntMap.singleton i ())

private
delRevFrontOne : MetaId -> MetaId -> MetaMap (MetaMap ()) -> MetaMap (MetaMap ())
delRevFrontOne i k rf = case IntMap.lookup k rf of
  Nothing => rf
  Just b  =>
    let b' = IntMap.delete i b in
    if IntMap.isEmpty b' then IntMap.delete k rf else IntMap.insert k b' rf

export
evictFrontier : FrontierGraph -> MetaId -> FrontierGraph
evictFrontier fg i = case IntMap.lookup i fg.cached of
  Nothing => fg
  Just fr => { cached $= IntMap.delete i
             , revFront $= \rf => foldl (\m, k => delRevFrontOne i k m) rf (IntMap.keys fr) } fg

export
cacheFrontier : MetaId -> MetaMap () -> FrontierGraph -> FrontierGraph
cacheFrontier i fr fg0 =
  let fg1 = evictFrontier fg0 i
      rf' = foldl (\m, k => addRevFrontOne i k m) fg1.revFront (IntMap.keys fr)
  in { cached $= IntMap.insert i fr, revFront := rf' } fg1

||| Every unknown but `mref` that names it, at once or through others, or
||| nothing where `stop` holds of one. A shortest path back passes each unknown
||| something names once, so there are no more layers than `fg.revNodes`.
export
reachingBack : FrontierGraph -> MetaId -> (stop : MetaId -> Bool) -> Maybe (MetaMap ())
reachingBack fg mref stop = IntMap.delete mref <$> layers (S fg.revNodes) (IntMap.singleton mref ()) [mref]
  where
    meet : (MetaMap (), List MetaId) -> MetaId -> Maybe (MetaMap (), List MetaId)
    meet (seen, next) u =
      if stop u then Nothing
      else if isJust (IntMap.lookup u seen) then Just (seen, next)
      else Just (IntMap.insert u () seen, u :: next)

    layers : Nat -> MetaMap () -> List MetaId -> Maybe (MetaMap ())
    layers _ seen [] = Just seen
    layers Z seen _ = Just seen
    layers (S fuel) seen layer = do
      (seen, next) <- foldlM (\met, u => foldlM meet met (maybe [] IntMap.keys (IntMap.lookup u fg.revDirect)))
                             (seen, []) layer
      layers fuel seen next

||| `mref` is no open unknown any more: every frontier that names it is stale.
export
onMetaBound : MetaId -> FrontierGraph -> FrontierGraph
onMetaBound mref fg =
  foldl evictFrontier fg (maybe [mref] (\b => mref :: IntMap.keys b) (IntMap.lookup mref fg.revFront))

export
onMetaSolved : MetaId -> (oldDeps, newDeps : List MetaId) -> FrontierGraph -> FrontierGraph
onMetaSolved mref oldDeps newDeps fg = onMetaBound mref (setDirectDeps mref oldDeps newDeps fg)

export
onMetaRevised : MetaId -> (oldDeps, newDeps : List MetaId) ->
                (revClose : MetaMap ()) -> FrontierGraph -> FrontierGraph
onMetaRevised mref oldDeps newDeps revClose fg =
  setDirectDeps mref oldDeps newDeps (foldl evictFrontier fg (mref :: IntMap.keys revClose))

private
record WalkState where
  constructor MkWalkState
  fg       : FrontierGraph
  visiting : MetaMap ()
  done     : MetaMap ()
  openSet  : MetaMap ()

-- What a node reaches is nothing where it reaches itself.
private
foldChildren : Monad m => (WalkState -> MetaId -> m (WalkState, Maybe (MetaMap ()))) ->
               WalkState -> Maybe (MetaMap ()) -> List MetaId -> m (WalkState, Maybe (MetaMap ()))
foldChildren _ st acc [] = pure (st, acc)
foldChildren step st acc (j :: js) = do
  (st', out) <- step st j
  foldChildren step st' [| IntMap.mergeLeft acc out |] js

private
visitNode : Monad m => Nat -> (MetaId -> m MetaNodeView) ->
            WalkState -> MetaId -> m (WalkState, Maybe (MetaMap ()))
visitNode fuel classify st i =
  if isJust (IntMap.lookup i st.openSet)
     then pure (st, Just (IntMap.singleton i ()))
     else if isJust (IntMap.lookup i st.visiting)
             then pure (st, Nothing)
             else case IntMap.lookup i st.fg.cached of
                    Just fr =>
                      let st' = if IntMap.isEmpty fr || isJust (IntMap.lookup i st.done)
                                   then st
                                   else { done $= IntMap.insert i ()
                                        , openSet $= (\os => IntMap.mergeLeft os fr) } st
                      in pure (st', Just fr)
                    Nothing => do
                      case !(classify i) of
                        NodeClosed => pure (st, Just IntMap.empty)
                        NodeOpen =>
                          pure ({ openSet $= IntMap.insert i (), done $= IntMap.insert i () } st,
                                Just (IntMap.singleton i ()))
                        NodeSolved [] => pure (st, Just IntMap.empty)
                        NodeSolved deps@(_ :: _) => case fuel of
                          Z => pure (st, Nothing)
                          S remFuel => do
                            (st1, acc) <- foldChildren (visitNode remFuel classify)
                                            ({ visiting $= IntMap.insert i () } st)
                                            (Just IntMap.empty) deps
                            let st2 = { visiting $= IntMap.delete i } st1
                            pure $ case acc of
                              Nothing => (st2, Nothing)
                              Just fr => ({ fg $= cacheFrontier i fr, done $= IntMap.insert i () } st2, Just fr)

private
walkSeedsM : Monad m => Nat -> (MetaId -> m MetaNodeView) ->
             WalkState -> List MetaId -> m WalkState
walkSeedsM _ _ st [] = pure st
walkSeedsM fuel classify st (i :: is) = do
  (st', _) <- visitNode fuel classify st i
  walkSeedsM fuel classify st' is

export
collectBareFrontierM : Monad m => (fuel : Nat) -> (MetaId -> m MetaNodeView) ->
                       FrontierGraph -> MetaMap () ->
                       m (FrontierGraph, MetaMap ())
collectBareFrontierM fuel classify fg0 seeds =
  if IntMap.isEmpty seeds
     then pure (fg0, IntMap.empty)
     else do
       st <- walkSeedsM fuel classify
               (MkWalkState fg0 IntMap.empty IntMap.empty IntMap.empty)
               (IntMap.keys seeds)
       pure (st.fg, st.openSet)

private
expandTypeSeedsM : Monad m => (MetaId -> m (MetaMap ())) ->
                   MetaMap () -> List MetaId -> m (MetaMap ())
expandTypeSeedsM _ acc [] = pure acc
expandTypeSeedsM typeSeedsOf acc (k :: ks) = do
  seeds <- typeSeedsOf k
  expandTypeSeedsM typeSeedsOf (IntMap.mergeLeft acc seeds) ks

private
typeDepRoundsM : Monad m => Nat -> Nat -> (MetaId -> m MetaNodeView) ->
                 (MetaId -> m (MetaMap ())) -> MetaMap () ->
                 FrontierGraph -> MetaMap () ->
                 m (FrontierGraph, MetaMap ())
typeDepRoundsM Z _ _ _ _ fg openSet = pure (fg, openSet)
typeDepRoundsM (S r) walkFuel classify typeSeedsOf typedSeen fg openSet =
  let fresh = filter (\k => isNothing (IntMap.lookup k typedSeen)) (IntMap.keys openSet) in
  case fresh of
    [] => pure (fg, openSet)
    _  => do
      let typedSeen' = foldl (\m, k => IntMap.insert k () m) typedSeen fresh
      tSeeds <- expandTypeSeedsM typeSeedsOf IntMap.empty fresh
      if IntMap.isEmpty tSeeds
         then pure (fg, openSet)
         else do
           (fg', more) <- collectBareFrontierM walkFuel classify fg tSeeds
           typeDepRoundsM r walkFuel classify typeSeedsOf typedSeen'
                          fg' (IntMap.mergeLeft openSet more)

export
collectWithTypeDepsM : Monad m => (fuel : Nat) -> (MetaId -> m MetaNodeView) ->
                       (MetaId -> m (MetaMap ())) -> FrontierGraph -> MetaMap () ->
                       m (FrontierGraph, MetaMap ())
collectWithTypeDepsM fuel classify typeSeedsOf fg0 seeds = do
  (fg1, open1) <- collectBareFrontierM fuel classify fg0 seeds
  if IntMap.isEmpty open1
     then pure (fg1, open1)
     else typeDepRoundsM fuel fuel classify typeSeedsOf IntMap.empty fg1 open1
