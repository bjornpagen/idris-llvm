-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Search adjacent producer and fold calls for a shared scalar worker.
module UOp.Pass.FoldPlan

import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Data.SortedSet as SS
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.Pass
import UOp.Pass.Borrow
import UOp.Pass.Demand
import UOp.Pass.FoldState
import public UOp.Pass.FoldWorker
import UOp.Pass.InlineEnv
import UOp.Pass.InlineGraph
import UOp.Pass.Tail
import UOp.Typed
import UOp.Types

%default total

record Request where
  constructor Fuse
  producer : FnGraph
  args : List UOpId
  create : UOpNode
  observe : UOpNode
  observer : FnId

record Sources where
  constructor SourceGraph
  defs : SM.SortedMap FnId FnGraph
  folds : SM.SortedMap FnId FoldSpec
  scope : Demands
  pairs : Nat

-- A pure argument permutation may expose the recursive producer through
-- an ordinary wrapper. Restrict copying and discarding to unboxed values.
relay : Sources -> FnGraph -> List UOpId -> Maybe (FnGraph, List UOpId)
relay sources f args = do
  [root] <- pure f.regions | _ => Nothing
  guard (null root.stmts && all (isUnboxedScalar . fst) f.params)
  t <- lookupNode root.term f.nodes
  InstTailCall target <- pure t.instr | _ => Nothing
  g <- SM.lookup target sources.defs
  let inputs = SM.fromList (zip root.params args)
  actual <- traverse (\u => SM.lookup u inputs) t.src
  pure (g, actual)

-- Discover adjacent sites on the spine, then allocate workers in the
-- original node order. Most bodies have no call to a candidate observer.
requests : Sources -> FnGraph -> List Request
requests sources g = if isGpuKernelFn g then [] else case mapMaybe reader g.nodes of
  [] => []
  observers => runST (\s => do
    scope <- indexScope {s} g
    adjacent <- newSTBitSet (definitionCapacity g)
    _ <- visitCalls scope g (\n, rest => case (n.src, rest) of
      ([u], v :: _) => whenST (u == v) (setBitST adjacent n.nodeId)
      _ => pure ())
    sites <- mapListST (\(n, u, name, spec) => do
      True <- testBitST adjacent n.nodeId | False => pure Nothing
      Just (make, producer) <- singleProducer scope n u | Nothing => pure Nothing
      pure (site n name spec make producer)) observers
    pure (mapMaybe id sites))
  where
    reader : UOpNode -> Maybe (UOpNode, UOpId, FnId, FoldSpec)
    reader read = do
      ct <- directCall read
      let observer = ct.callee
      [u] <- pure read.src | _ => Nothing
      spec <- SM.lookup observer sources.folds
      pure (read, u, observer, spec)

    site : UOpNode -> FnId -> FoldSpec -> UOpNode -> FnId -> Maybe Request
    site read observer spec make producer = do
      guard (make.ty == TSum spec.sid)
      f <- SM.lookup producer sources.defs
      let (body, args) = fromMaybe (f, make.src) (relay sources f make.src)
      guard (body.retTy == make.ty && privateBoundary sources.scope producer &&
             privateBoundary sources.scope body.fnId &&
             all (\(ty, mode) => mode == Owned && not (isStrictlyLinearTy ty)) body.params)
      pure (Fuse body args make read observer)

PairKey : Type
PairKey = (FnId, FnId)

record Plan where
  constructor Workers
  next : Nat
  end : Bound Functions
  labels : SS.SortedSet String
  workers : SM.SortedMap PairKey (FnId, String)
  failed : SS.SortedSet PairKey
  generated : List FnGraph
  projected : SM.SortedMap FnId (Maybe (Ty, FoldForm))

-- Reserve the actual result before following children. Back edges
-- reach that same reservation, including between distinct sum types.
-- A failed family leaves no partially rewritten body in the next plan.
reserve : Sources -> (Plan, List PairKey) -> PairKey -> Maybe (Plan, List PairKey)
reserve sources pending@(plan, todo) key = do
  guard (not (SS.contains key plan.failed))
  if isJust (SM.lookup key plan.workers) then Just pending else do
    let name = "__idris_fold_" ++ show plan.next
        (fn, end) = allot plan.end
    guard (not (SS.contains name plan.labels))
    pure (({next $= S, end := end, workers $= SM.insert key (fn, name)} plan), key :: todo)

-- Each visit charges one distinct element of the original product
-- space. Only demanded pairs acquire storage or generate code.
family : Sources -> Nat -> (Plan, List PairKey) -> Maybe Plan
family _ _ (plan, []) = Just plan
family _ Z (_, _ :: _) = Nothing
family sources (S fuel) (plan, key@(producer, consumer) :: rest) = do
  (fn, name) <- SM.lookup key plan.workers
  g <- SM.lookup producer sources.defs
  guard (privateBoundary sources.scope producer && not (isGpuKernelFn g) &&
         all (\(ty, mode) => mode == Owned && not (isStrictlyLinearTy ty)) g.params)
  slice <- projected sources.folds consumer g
  (next, todo) <- foldlM (reserve sources) (plan, rest) (dependencies slice)
  (body, law) <- summarizeProducer g sources.folds consumer fn name (RequestFold slice) next.workers
  let old = SM.insert producer Nothing (SM.insert consumer Nothing next.projected)
      laws = SM.insert fn (Just law) old
  family sources fuel (({generated $= (body ::), projected := laws} next), todo)

select : Sources -> Request -> Plan -> Either Plan (Plan, FnId)
select sources req plan =
  let key = (req.producer.fnId, req.observer) in
  case SM.lookup key plan.workers of
    Just (fn, _) => Right (plan, fn)
    Nothing => maybe (Left ({failed $= SS.insert key} plan)) Right $ do
      next <- reserve sources (plan, []) key >>= family sources sources.pairs
      map ((next,) . fst) (SM.lookup key next.workers)

apply : Sources -> CallEdits s -> Plan -> Request -> ST s Plan
apply sources edits plan req = do
  let Right (next, w) = select sources req plan | Left next => pure next
      retire = foldl (\acc, ct => SM.insert ct.callee Nothing acc) next.projected
                     (mapMaybe directCall [req.create])
  _ <- setBitST edits.removed req.create.nodeId
  _ <- replaceCall edits (retargetCall req.observe w req.args)
  pure ({ projected := retire } next)

-- The verified frame plan retains both the public and internal entry.
-- No preliminary SCC walk is needed to predict their physical names.
rewriteCaller : Sources -> (Plan, List FnGraph) ->
                (FnGraph, List Request) -> (Plan, List FnGraph)
rewriteCaller sources (plan, done) (g, sites) =
  if null sites then (plan, g :: done) else runST (\s => do
    edits <- callEdits {s} g
    p <- foldListST (apply sources edits) plan sites
    changed <- editedCalls edits g
    pure (p, maybe g normalizeDenseIds changed :: done))

export
synthesizeFolds : PromotedCalls imports -> Maybe (UIRModule, List (FnGraph, Ty, FoldForm))
synthesizeFolds calls = do
  let demands = originalCalls calls
  let m = demandProgram demands
      sums = foldl (\ix, (sid, cs) => SM.insert sid (MkSumMeta sid cs False) ix) SM.empty m.sums
      folds = SM.fromList (mapMaybe (observer sums) m.fns)
  guard (not (null folds))
  let count = length m.fns
      sources = SourceGraph (SM.fromList (map (\f => (f.fnId, f)) m.fns)) folds demands
                            (count * length (SM.toList folds))
      sites = map (\g => (g, requests sources g)) m.fns
  guard (any (not . null . snd) sites)
  let (plan, bodies) = foldl (rewriteCaller sources) (Workers count m.nextFn (moduleLabels m) SM.empty SS.empty [] SM.empty, []) sites
  guard (not (null plan.generated))
  let all = { fns := reverseOnto (reverse plan.generated) bodies, nextFn := plan.end } m
      live = retireProjections (RetireProjected (demands, (\fn => isJust (SM.lookup fn plan.projected)), all))
      obligation = \f => do
        Just (ty, form) <- SM.lookup f.fnId plan.projected | Nothing => Nothing
        pure (f, ty, form)
  pure (live, mapMaybe obligation live.fns)
  where
    observer : SM.SortedMap Nat SumMeta -> FnGraph -> Maybe (FnId, FoldSpec)
    observer sums g = do
      spec <- recognizeFold sums g
      guard (privateBoundary (originalCalls calls) g.fnId)
      pure (g.fnId, spec)
