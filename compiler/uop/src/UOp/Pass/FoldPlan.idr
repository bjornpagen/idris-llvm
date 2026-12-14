-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Search adjacent producer and fold calls for a shared scalar worker.
module UOp.Pass.FoldPlan

import Data.List
import Data.Maybe
import Data.SortedMap as SM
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

-- The entire intermediate value has one reader. Adjacency matters even
-- when another intervening call ignores it, since that call can diverge.
requests : Sources -> FnGraph -> List Request
requests sources g = if isGpuKernelFn g then [] else mapMaybe site g.nodes
  where
    site : UOpNode -> Maybe Request
    site read = do
      foldName <- directCallee read
      [u] <- pure read.src | _ => Nothing
      spec <- SM.lookup foldName sources.folds
      make <- lookupNode u g.nodes
      InstCall _ producer <- pure make.instr | _ => Nothing
      guard (read.flags == 0 && make.flags == 0 && read.home == make.home &&
             make.ty == TSum spec.sid && all (\n => n.nodeId == read.nodeId || not (elem u n.src)) g.nodes)
      r <- lookupRegion make.home g.regions
      guard (take 2 (dropWhile (/= u) (r.stmts ++ [r.term])) == [u, read.nodeId])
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

apply : Sources -> (Plan, List (UOpId, UOpNode), List UOpId) -> Request ->
        (Plan, List (UOpId, UOpNode), List UOpId)
apply sources (plan, edits, erased) req =
  let (next, Just w) = select sources req plan | (next, Nothing) => (next, edits, erased)
      u = req.create.nodeId
      v = req.observe.nodeId
      r = req.create.home
      call = if req.observe.op == OpTailCall
               then (mkTermNode v 0 TUnit r req.args (InstTailCall w.idx w.name)).node
               else (mkStmtNode v 0 req.spec.result r req.args (InstCall w.idx w.name)).node
      retire = foldl (\acc, nm => SM.insert nm Nothing acc) next.projected
                     (req.producer.fnName :: req.foldName :: mapMaybe directCallee [req.create])
  in ({ projected := retire } next, (v, call) :: edits, u :: erased)

-- A worker inherits its producer's calls. A caller in the same cycle
-- can enter the frame worker directly, leaving no call to the promised
-- scalar entry. Keep such a call intact even on a worker cache hit.
rewriteCaller : Sources -> SM.SortedMap String Nat -> (Plan, List FnGraph) ->
                (FnGraph, List Request) -> (Plan, List FnGraph)
rewriteCaller sources groups (plan, done) (g, sites) =
  let eligible = case SM.lookup g.fnName groups of
        Nothing => sites
        Just k => filter (\q => SM.lookup q.producer.fnName groups /= Just k) sites
      (p, edits, removed) = foldl (apply sources) (plan, [], []) eligible
      node = \n => if elem n.nodeId removed then Nothing else Just (fromMaybe n (lookupAssoc n.nodeId edits))
      region = \r => retainBindings r (filter (\v => not (elem v removed)) r.stmts)
      out = if null edits then g else normalizeDenseIds ({ nodes $= mapMaybe node, regions $= map region } g)
  in (p, out :: done)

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
