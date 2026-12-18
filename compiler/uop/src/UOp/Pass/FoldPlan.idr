-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Search adjacent producer and fold calls for a shared scalar worker.
module UOp.Pass.FoldPlan

import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Op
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
  foldName : String

record Sources where
  constructor SourceGraph
  defs : SM.SortedMap String FnGraph
  folds : SM.SortedMap String FoldSpec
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
    reader : UOpNode -> Maybe (UOpNode, UOpId, String, FoldSpec)
    reader read = do
      ct <- directCall read
      let foldName = ct.callee
      [u] <- pure read.src | _ => Nothing
      spec <- SM.lookup foldName sources.folds
      pure (read, u, foldName, spec)

    site : UOpNode -> String -> FoldSpec -> UOpNode -> String -> Maybe Request
    site read foldName spec make producer = do
      guard (make.ty == TSum spec.sid)
      f <- SM.lookup producer sources.defs
      let (body, args) = fromMaybe (f, make.src) (relay sources f make.src)
      guard (body.retTy == make.ty && privateBoundary sources.scope producer &&
             privateBoundary sources.scope body.fnName &&
             all (\(ty, mode) => mode == Owned && not (isStrictlyLinearTy ty)) body.params)
      pure (Fuse body args make read foldName)

record Plan where
  constructor Workers
  next : Nat
  cache : SM.SortedMap (String,String) (Maybe String)
  generated : List FnGraph
  projected : SM.SortedMap String (Maybe (Ty, FoldForm))

-- Reserve the actual result before following children. Back edges
-- reach that same reservation, including between distinct sum types.
-- A failed family leaves no partially rewritten body in the next plan.
PairKey : Type
PairKey = (String,String)

reserve : Sources -> (Plan, List PairKey) -> PairKey -> Maybe (Plan, List PairKey)
reserve sources pending@(plan, todo) key = case SM.lookup key plan.cache of
  Just Nothing => Nothing
  Just (Just _) => Just pending
  Nothing => do
    let name = "__idris_fold_" ++ show plan.next
    guard (isNothing (SM.lookup name sources.defs) && privateBoundary sources.scope name)
    pure (({next $= S, cache $= SM.insert key (Just name)} plan), key :: todo)

reserved : Plan -> PairKey -> Maybe String
reserved plan key = fromMaybe Nothing (SM.lookup key plan.cache)

-- Each visit charges one distinct element of the original product
-- space. Only demanded pairs acquire storage or generate code.
family : Sources -> Nat -> (Plan, List PairKey) -> Maybe Plan
family _ _ (plan, []) = Just plan
family _ Z (_, _ :: _) = Nothing
family sources (S fuel) (plan, key@(producer, consumer) :: rest) = do
  name <- reserved plan key
  g <- SM.lookup producer sources.defs
  spec <- SM.lookup consumer sources.folds
  guard (privateBoundary sources.scope producer && not (isGpuKernelFn g) &&
         all (\(ty, mode) => mode == Owned && not (isStrictlyLinearTy ty)) g.params)
  slice <- projected sources.folds consumer g
  (next, todo) <- foldlM (reserve sources) (plan, rest) (dependencies slice)
  (body, form) <- summarizeProducer g spec name slice (reserved next)
  let old = SM.insert producer Nothing (SM.insert consumer Nothing next.projected)
      laws = SM.insert name (Just (spec.result, form)) old
  family sources fuel (({generated $= (body ::), projected := laws} next), todo)

select : Sources -> Request -> Plan -> (Plan, Maybe String)
select sources req plan =
  let key = (req.producer.fnName, req.foldName)
  in case SM.lookup key plan.cache of
    Just decided => (plan, decided)
    Nothing => case reserve sources (plan, []) key >>= family sources sources.pairs of
      Nothing => ({cache $= SM.insert key Nothing} plan, Nothing)
      Just next => (next, reserved next key)

apply : Sources -> CallEdits s -> Plan -> Request -> ST s Plan
apply sources edits plan req = do
  let (next, Just w) = select sources req plan | (next, Nothing) => pure next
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
synthesizeFolds : TypeEnv -> Demands -> Maybe (UIRModule, List (String, Ty, FoldForm))
synthesizeFolds tenv demands = do
  let m = demandProgram demands
      sums = foldl (\ix, s => SM.insert s.sumId s ix) SM.empty tenv.sums
      folds = SM.fromList (mapMaybe (observer sums) m.fns)
  guard (not (null folds))
  let count = length m.fns
      sources = SourceGraph (SM.fromList (map (\f => (f.fnName, f)) m.fns)) folds demands
                            (count * length (SM.toList folds))
      sites = map (\g => (g, requests sources g)) m.fns
  guard (any (not . null . snd) sites)
  let (plan, bodies) = foldl (rewriteCaller sources) (Workers count SM.empty [] SM.empty, []) sites
  guard (not (null plan.generated))
  let all = { fns := reverseOnto (reverse plan.generated) bodies } m
      live = retireDetached demands (\nm => isJust (SM.lookup nm plan.projected)) all
      obligation = \f => do
        Just (ty, form) <- SM.lookup f.fnName plan.projected | Nothing => Nothing
        pure (f.fnName, ty, form)
  pure (live, mapMaybe obligation live.fns)
  where
    observer : SM.SortedMap Nat SumMeta -> FnGraph -> Maybe (String, FoldSpec)
    observer sums g = do
      spec <- recognizeFold sums g
      guard (privateBoundary demands g.fnName)
      pure (g.fnName, spec)
