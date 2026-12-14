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
import UOp.Pass.InlineGraph
import UOp.Pass.Tail
import UOp.Pass.TailLoop
import UOp.Typed
import UOp.Types
import UOp.Wire

%default total

-- The state starts at the base value. Every emitted constructor contributes
-- its weight once. Every skipped constructor forwards the same state.
-- Commutativity and associativity put the base and all weights in exactly
-- the same product as the original observer. No producer action is moved.
accumulate : FnGraph -> FoldSpec -> Nat -> String -> Maybe FnGraph
accumulate g spec idx name = do
  [slot] <- pure spec.slots | _ => Nothing
  guard (all (\r => elem r.kind [RgnFnBody, RgnSwitchArm]) g.regions)
  let state = definitionCapacity g
      param = MkBlockArg state 0 spec.result Owned
      bind = \r => if r.rgnId == g.root then { args $= (++ [param]) } r else r
  edits <- traverse (lower slot state) g.regions
  let changes = concatMap snd edits
      byId = SM.fromList changes
      ns = mapMaybe snd changes
      keep = \n => fromMaybe (Just n) (SM.lookup n.nodeId byId)
  guard (any (\n => n.op == OpTailCall) ns && any (\n => n.op == OpReturn) ns)
  guard (all (\n => directCallee n /= Just g.fnName || isJust (SM.lookup n.nodeId byId)) g.nodes)
  pure ({ fnName := name, retTy := spec.result,
          nodes := mapMaybe keep g.nodes, regions := map (bind . fst) edits } g)
  where
    sole : UOpId -> UOpId -> Bool
    sole v owner = all (\n => n.nodeId == owner || not (elem v n.src)) g.nodes

    lower : Nat -> UOpId -> RegionNode -> Maybe (RegionNode, List (UOpId, Maybe UOpNode))
    lower slot state r = do
      t <- lookupNode r.term g.nodes
      let replace = \n => (n.nodeId, Just (the UOpNode n))
          transfer = \xs => (mkTermNode r.term 0 TUnit r.rgnId xs (InstTailCall idx name)).node
      case t.instr of
        InstSwitch _ _ => pure (r, [])
        InstTailCall _ dest => do
          guard (dest == g.fnName && t.flags == 0)
          pure (r, [replace (transfer (t.src ++ [state]))])
        InstReturn => do
          [v] <- pure t.src | _ => Nothing
          node <- lookupNode v g.nodes
          (sid, cid) <- matchConOrAtom node
          guard (sid == spec.sid && t.flags == 0)
          if cid == spec.baseCtor then (do
            guard (node.op == OpConst && null node.src)
            pure (r, [replace ({ src := [state] } t)])) else do
            guard (cid == spec.stepCtor && node.flags == 0 && sole v r.term)
            u <- nthList slot node.src
            call <- lookupNode u g.nodes
            InstCall _ dest <- pure call.instr | _ => Nothing
            guard (dest == g.fnName && call.flags == 0 && sole u v &&
                   length (filter (== u) node.src) == 1)
            (c :: k :: pre) <- pure (reverse r.stmts) | _ => Nothing
            guard (c == v && k == u && node.home == r.rgnId && call.home == r.rgnId)
            -- When the weight is a field, use its already-established
            -- producer operand. The recursive call has no residual value.
            (w, binding) <- case spec.weight of
              Fixed x => pure (u, Just (mkPureNode u 0 spec.result r.rgnId [] (InstConst x)).node)
              Payload i => do
                src <- nthList i node.src
                pure (src, Nothing)
            let stmts = reverse (if isBigAccum spec.combine then v :: pre else pre)
            next <- rebuildNodeChecked v 0 spec.result r.rgnId [state, w] (accumInstr spec.combine)
            pure ({ stmts := stmts } r, [(u, binding), replace next, replace (transfer (call.src ++ [v]))])
        _ => Nothing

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
  seed : Maybe ConstVal

record Plan where
  constructor Workers
  next : Nat
  cache : SM.SortedMap (String,String) (Maybe Worker)
  generated : List (FnGraph, Ty, FoldForm)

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
      Just (body, seed, form) =>
        let w = Just (WorkerAt plan.next name seed)
        in (Workers (S plan.next) (save w) ((body, req.spec.result, form) :: plan.generated), w)
  where
    build : String -> Maybe (FnGraph, Maybe ConstVal, FoldForm)
    build name = do
      guard (isNothing (SM.lookup name sources.defs))
      case accumulate req.producer req.spec plan.next name of
        Just g => pure (g, Just req.spec.base, ScalarWorker)
        Nothing => do
          (g, form) <- summarizeProducer req.producer req.spec plan.next name
          pure (g, Nothing, form)

apply : Sources -> (Plan, List (UOpId, UOpNode), List UOpId) -> Request ->
        (Plan, List (UOpId, UOpNode), List UOpId)
apply sources (plan, edits, erased) req =
  let (next, Just w) = select sources req plan | (next, Nothing) => (next, edits, erased)
      u = req.create.nodeId
      v = req.observe.nodeId
      r = req.create.home
      (seed, args) = case w.seed of
        Just z => ((mkPureNode u 0 req.spec.result r [] (InstConst z)).node, req.args ++ [u])
        Nothing => (mkUnitTombstoneNode u r, req.args)
      call = if req.observe.op == OpTailCall
               then (mkTermNode v 0 TUnit r args (InstTailCall w.idx w.name)).node
               else (mkStmtNode v 0 req.spec.result r args (InstCall w.idx w.name)).node
  in (next, (u, seed) :: (v, call) :: edits, u :: erased)

rewriteCaller : Sources -> (Plan, List FnGraph) -> FnGraph -> (Plan, List FnGraph)
rewriteCaller sources (plan, done) g =
  let (p, edits, removed) = foldl (apply sources) (plan, [], []) (requests sources g)
      node = \n => fromMaybe n (lookupAssoc n.nodeId edits)
      region = \r => retainBindings r (filter (\v => not (elem v removed)) r.stmts)
      out = if null edits then g else { nodes $= map node, regions $= map region } g
  in (p, out :: done)

export
synthesizeFolds : TypeEnv -> Demands -> Maybe (UIRModule, List (String, Ty, FoldForm))
synthesizeFolds tenv demands = do
  let m = demandProgram demands
      folds = SM.fromList (mapMaybe observer m.fns)
  guard (not (null folds))
  let sources = SourceGraph (SM.fromList (map (\f => (f.fnName, f)) m.fns)) folds demands
      (plan, bodies) = foldl (rewriteCaller sources) (Workers (length m.fns) SM.empty [], []) m.fns
  guard (not (null plan.generated))
  let generated = reverse plan.generated
  pure ({ fns := reverseOnto (map fst generated) bodies } m,
        map (\(g, ty, form) => (g.fnName, ty, form)) generated)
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
