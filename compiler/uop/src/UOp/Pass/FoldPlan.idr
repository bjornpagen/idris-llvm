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
import UOp.Pass.TailLoop
import UOp.Typed
import UOp.Types
import UOp.Wire

%default total

record Request where
  constructor Fuse
  producer : FnGraph
  args : List UOpId
  create : UOpNode
  observe : UOpNode
  foldName : String
  spec : FoldSpec

record Sources where
  constructor SourceGraph
  defs : SM.SortedMap String FnGraph
  folds : SM.SortedMap String FoldSpec
  scope : Demands

-- A pure argument permutation may expose the recursive producer through
-- an ordinary wrapper. Restrict copying and discarding to unboxed values.
relay : Sources -> FnGraph -> List UOpId -> Maybe (FnGraph, List UOpId)
relay sources f args = do
  [root] <- pure f.regions | _ => Nothing
  guard (null root.stmts && all (isUnboxedScalar . fst) f.params)
  t <- lookupNode root.term f.nodes
  InstTailCall _ target <- pure t.instr | _ => Nothing
  guard (t.flags == 0)
  g <- SM.lookup target sources.defs
  actual <- traverse (\u => lookupAssoc u (zip root.params args)) t.src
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
      foldName <- directCallee read
      [u] <- pure read.src | _ => Nothing
      guard (read.flags == 0)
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
      pure (Fuse body args make read foldName spec)

record Worker where
  constructor WorkerAt
  idx : Nat
  name : String

record Plan where
  constructor Workers
  next : Nat
  cache : SM.SortedMap (String,String) (Maybe Worker)
  generated : List FnGraph
  projected : SM.SortedMap String (Maybe (Ty, FoldForm))

-- Only original observation edges are candidates. Each producer and
-- observer pair gets at most one worker, including across different callers.
select : Sources -> Request -> Plan -> (Plan, Maybe Worker)
select sources req plan =
  let key = (req.producer.fnName, req.foldName)
      save = \w => SM.insert key w plan.cache
      name = "__idris_fold_" ++ show plan.next
  in case SM.lookup key plan.cache of
    Just decided => (plan, decided)
    Nothing => case build name of
      Nothing => ({ cache := save Nothing } plan, Nothing)
      Just (body, form) =>
        let w = Just (WorkerAt plan.next name)
            projected = SM.insert name (Just (req.spec.result, form)) plan.projected
        in (Workers (S plan.next) (save w) (body :: plan.generated) projected, w)
  where
    build : String -> Maybe (FnGraph, FoldForm)
    build name = do
      guard (isNothing (SM.lookup name sources.defs) && privateBoundary sources.scope name)
      summarizeProducer req.producer req.spec plan.next name

apply : Sources -> CallEdits s -> Plan -> Request -> ST s Plan
apply sources edits plan req = do
  let (next, Just w) = select sources req plan | (next, Nothing) => pure next
      retire = foldl (\acc, nm => SM.insert nm Nothing acc) next.projected
                     (req.producer.fnName :: req.foldName :: mapMaybe directCallee [req.create])
  _ <- setBitST edits.removed req.create.nodeId
  _ <- replaceCall edits (retargetCall req.observe w.idx w.name req.args)
  pure ({ projected := retire } next)

-- A worker inherits its producer's calls. A caller in the same cycle
-- can enter the frame worker directly, leaving no call to the promised
-- scalar entry. Keep such a call intact even on a worker cache hit.
rewriteCaller : Sources -> SM.SortedMap String Nat -> (Plan, List FnGraph) ->
                (FnGraph, List Request) -> (Plan, List FnGraph)
rewriteCaller sources groups (plan, done) (g, sites) =
  let eligible = case SM.lookup g.fnName groups of
        Nothing => sites
        Just k => filter (\q => SM.lookup q.producer.fnName groups /= Just k) sites
  in if null eligible then (plan, g :: done) else runST (\s => do
    edits <- callEdits {s} g
    p <- foldListST (apply sources edits) plan eligible
    changed <- editedCalls edits g
    pure (p, maybe g normalizeDenseIds changed :: done))

export
synthesizeFolds : TypeEnv -> Demands -> Maybe (UIRModule, List (String, Ty, FoldForm))
synthesizeFolds tenv demands = do
  let m = demandProgram demands
      folds = SM.fromList (mapMaybe observer m.fns)
  guard (not (null folds))
  let sources = SourceGraph (SM.fromList (map (\f => (f.fnName, f)) m.fns)) folds demands
      sites = map (\g => (g, requests sources g)) m.fns
  guard (any (not . null . snd) sites)
  let groups = SM.fromList (nonTailGroups (const True) m)
      (plan, bodies) = foldl (rewriteCaller sources groups) (Workers (length m.fns) SM.empty [] SM.empty, []) sites
  guard (not (null plan.generated))
  let all = { fns := reverseOnto (reverse plan.generated) bodies } m
      live = retireDetached demands (\nm => isJust (SM.lookup nm plan.projected)) all
      obligation = \f => do
        Just (ty, form) <- SM.lookup f.fnName plan.projected | Nothing => Nothing
        pure (f.fnName, ty, form)
  pure (live, mapMaybe obligation live.fns)
  where
    observer : FnGraph -> Maybe (String, FoldSpec)
    observer g = do
      spec <- recognizeFold g
      guard (privateBoundary demands g.fnName)
      meta <- lookupSum spec.sid tenv.sums
      guard (length meta.ctors == 2 && nthList spec.baseCtor meta.ctors == Just [] &&
             not (hasEffectfulDrop tenv (TSum spec.sid)))
      fields <- nthList spec.stepCtor meta.ctors
      guard (all (\i => nthList i fields == Just (TSum spec.sid)) spec.slots)
      case spec.weight of
        Payload i => guard (nthList i fields == Just spec.result)
        Fixed _ => pure ()
      pure (g.fnName, spec)
