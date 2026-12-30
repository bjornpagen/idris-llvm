-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Search adjacent producer and fold calls for a shared scalar worker.
module UOp.Pass.Fold.Plan

import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Data.SortedSet as SS
import Decidable.Equality
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Carrier
import UOp.Pass.Fold.State
import public UOp.Pass.Fold.Worker
import UOp.Pass.Inline.Env
import UOp.Pass.Inline.Graph
import UOp.Pass.Tail
import UOp.Pass.STTables
import UOp.Typed
import UOp.Types

%default total

PairKey : Type
PairKey = (FnId, FnId)

-- A relay changes the worker key, never the identity of the call retired.
record Request where
  constructor Fuse
  key : PairKey
  args : List UOpId
  create : UOpId
  original : FnId
  observe : UOpNode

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
  guard (null root.stmts && all (\(t, m) => isUnboxedScalar t && not (isStrictlyLinearTy t) && m /= Unique) f.params)
  t <- find (\n => n.nodeId == root.term) f.nodes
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
      guard (make.ty == TSum spec.sid && privateBoundary sources.scope producer)
      f <- SM.lookup producer sources.defs
      let (body, args) = fromMaybe (f, make.src) (relay sources f make.src)
      guard (body.retTy == make.ty)
      pure (Fuse (body.fnId, observer) args make.nodeId producer read)

record Plan where
  constructor Workers
  next : Nat
  end : Bound Functions
  labels : SS.SortedSet String
  workers : SM.SortedMap PairKey (FnId, String)
  failed : SS.SortedSet PairKey
  generated : List FnGraph
  projected : SM.SortedMap FnId (Maybe (Ty, FoldForm))

Pending : Type
Pending = (Plan, List (PairKey, FnId, String))

-- Reserve the actual result before following children. Back edges
-- reach that same reservation, including between distinct sum types.
-- A failed family leaves no partially rewritten body in the next plan.
reserve : Pending -> PairKey -> Maybe (FnId, Pending)
reserve pending@(plan, todo) key = case SM.lookup key plan.workers of
  Just (fn, _) => Just (fn, pending)
  Nothing => do
    guard (not (SS.contains key plan.failed))
    let name = "__idris_fold_" ++ show plan.next
        (fn, end) = allot plan.end
    guard (not (SS.contains name plan.labels))
    let next = {next $= S, end := end, workers $= SM.insert key (fn, name)} plan
    pure (fn, next, (key, fn, name) :: todo)

-- Each visit charges one distinct element of the original product
-- space. Only demanded pairs acquire storage or generate code.
family : Sources -> Nat -> Pending -> Maybe Plan
family _ _ (plan, []) = Just plan
family _ Z (_, _ :: _) = Nothing
family sources (S fuel) (plan, ((producer, consumer), fn, name) :: rest) = do
  g <- SM.lookup producer sources.defs
  guard (privateBoundary sources.scope producer && not (isGpuKernelFn g) &&
         all (\(ty, mode) => mode == Owned && not (isStrictlyLinearTy ty)) g.params)
  slice <- projected sources.folds consumer g
  (next, todo) <- foldlM (\q, k => map snd (reserve q k)) (plan, rest) (dependencies slice)
  (body, law) <- summarizeProducer g sources.folds consumer fn name slice next.workers
  let old = SM.insert producer Nothing (SM.insert consumer Nothing next.projected)
      laws = SM.insert fn (Just law) old
  family sources fuel (({generated $= (body ::), projected := laws} next), todo)

select : Sources -> PairKey -> Plan -> Either Plan (Plan, FnId)
select sources key plan = maybe (Left ({failed $= SS.insert key} plan)) Right $ do
  (fn, pending) <- reserve (plan, []) key
  next <- family sources sources.pairs pending
  pure (next, fn)

apply : Sources -> STFnArena s -> STSet UOpId s -> STRef s Bool -> Plan -> Request -> ST s Plan
apply sources arena removed dirty plan req = do
  let Right (next, w) = select sources req.key plan | Left next => pure next
  setBitST removed req.create
  putNodeST arena (retargetCall req.observe w req.args)
  writeSTRef dirty True
  pure ({ projected $= SM.insert req.original Nothing } next)

public export
data FoldRewriteRel : (0 beforeFns, afterBodies : List FnGraph) ->
                      (0 callerRel : List (FnGraph, FnGraph)) ->
                      (0 rewrittenIds : List FnId) -> Type where
  FRNil     : FoldRewriteRel [] [] [] []
  FRKeep    : (0 g : FnGraph) ->
              FoldRewriteRel bs as rel rids ->
              FoldRewriteRel (g :: bs) (g :: as) rel rids
  FRRewrite : (0 beforeFn, afterFn : FnGraph) ->
              (0 sameId : afterFn.fnId = beforeFn.fnId) ->
              FoldRewriteRel bs as rel rids ->
              FoldRewriteRel (beforeFn :: bs) (afterFn :: as) ((beforeFn, afterFn) :: rel) (beforeFn.fnId :: rids)

appendDeltaGen : DeltaRow xs ys -> (gen : List FnGraph) -> DeltaRow xs (ys ++ gen)
appendDeltaGen DeltaNil _ = DeltaAdd
appendDeltaGen (DeltaKeep rest) gen = DeltaKeep (appendDeltaGen rest gen)
appendDeltaGen (DeltaReplace rest) gen = DeltaReplace (appendDeltaGen rest gen)
appendDeltaGen (DeltaDrop rest) gen = DeltaDrop (appendDeltaGen rest gen)
appendDeltaGen DeltaAdd _ = DeltaAdd

public export
record FoldSynthesis (0 before : UIRModule) where
  constructor MkFoldSynthesis
  afterMod     : UIRModule
  observed     : List (FnGraph, Ty, FoldForm)
  retiredIds   : List FnId
  rewrittenIds : List FnId
  delta        : DeltaRow before.fns afterMod.fns
  0 preBodies  : List FnGraph
  0 generated  : List FnGraph
  0 callerRel  : List (FnGraph, FnGraph)
  0 rewriteRel : FoldRewriteRel before.fns preBodies callerRel rewrittenIds
  0 retirePart : FnPartition (preBodies ++ generated) afterMod.fns retiredIds
  0 sameRoots  : afterMod.roots = before.roots
  0 sameSums   : afterMod.sums = before.sums

record FoldWalkOut (0 rem : List FnGraph) where
  constructor MkFoldWalkOut
  plan         : Maybe Plan
  bodies       : List FnGraph
  rewrittenIds : List FnId
  delta        : DeltaRow rem bodies
  0 callerRel  : List (FnGraph, FnGraph)
  0 rel        : FoldRewriteRel rem bodies callerRel rewrittenIds

-- The verified frame plan retains both the public and internal entry.
-- No preliminary SCC walk is needed to predict their physical names.
rewriteOneCaller : Sources -> Lazy Plan -> Maybe Plan -> (g : FnGraph) ->
                   (Maybe Plan, Either FnGraph FnGraph)
rewriteOneCaller sources initial prev g = case requests sources g of
  [] => (prev, Left g)
  sites => runST (\s => do
    arena <- loadFnArenaST {s} g
    removed <- newSTBitSet (definitionCapacity g)
    dirty <- newSTRef False
    p <- foldListST (apply sources arena removed dirty) (fromMaybe initial prev) sites
    ifST !(readSTRef dirty)
      (do after <- compactFnArenaST arena removed
          case decEq after.fnId g.fnId of
            Yes _ => pure (Just p, Right after)
            No _  => pure (Just p, Left g))
      (pure (Just p, Left g)))

walkFoldCallers : Sources -> Lazy Plan -> Maybe Plan -> (rem : List FnGraph) -> FoldWalkOut rem
walkFoldCallers _ _ prev [] = MkFoldWalkOut prev [] [] DeltaNil [] FRNil
walkFoldCallers sources initial prev (g :: gs) =
  case rewriteOneCaller sources initial prev g of
    (nextPlan, Left _) =>
      let MkFoldWalkOut pOut bs rids delta cRel rel = walkFoldCallers sources initial nextPlan gs
      in MkFoldWalkOut pOut (g :: bs) rids (DeltaKeep delta) cRel (FRKeep g rel)
    (nextPlan, Right after) =>
      case decEq after.fnId g.fnId of
        Yes sameId =>
          let MkFoldWalkOut pOut bs rids delta cRel rel = walkFoldCallers sources initial nextPlan gs
          in MkFoldWalkOut pOut (after :: bs) (g.fnId :: rids) (DeltaReplace delta)
                           ((g, after) :: cRel) (FRRewrite g after sameId rel)
        No _ =>
          let MkFoldWalkOut pOut bs rids delta cRel rel = walkFoldCallers sources initial nextPlan gs
          in MkFoldWalkOut pOut (g :: bs) rids (DeltaKeep delta) cRel (FRKeep g rel)

buildFolds : (demands : Demands) -> (m : UIRModule) -> Maybe (FoldSynthesis m)
buildFolds demands m = do
  let sums = foldl (\ix, (sid, cs) => SM.insert sid (MkSumMeta sid cs False) ix) SM.empty m.sums
      folds = SM.fromList (mapMaybe (observer sums) m.fns)
  guard (not (null folds))
  let count = length m.fns
      sources = SourceGraph (SM.fromList (map (\f => (f.fnId, f)) m.fns)) folds demands
                            (count * length (SM.toList folds))
      start = delay (Workers count m.nextFn (moduleLabels m) SM.empty SS.empty [] SM.empty)
  MkFoldWalkOut (Just plan) preBodies rewrittenIds preDelta callerRel rewriteRel <-
    pure (walkFoldCallers sources start Nothing m.fns)
    | _ => Nothing
  guard (not (null plan.generated))
  let gen = reverse plan.generated
      part = retireDetachedPartition demands (\fn => isJust (SM.lookup fn plan.projected))
               (MkUIRModule m.roots plan.end m.sums m.closures (preBodies ++ gen))
      fullDelta = composeDelta (appendDeltaGen preDelta gen) part.delta
      obligation = \f => do
        Just (ty, form) <- SM.lookup f.fnId plan.projected | Nothing => Nothing
        pure (f, ty, form)
  pure (MkFoldSynthesis (MkUIRModule m.roots plan.end m.sums m.closures part.kept)
          (mapMaybe obligation part.kept) part.retired rewrittenIds fullDelta
          preBodies gen callerRel rewriteRel part.part Refl Refl)
  where
    observer : SM.SortedMap Nat SumMeta -> FnGraph -> Maybe (FnId, FoldSpec)
    observer sums g = do
      spec <- recognizeFold sums g
      guard (privateBoundary demands g.fnId)
      pure (g.fnId, spec)

export
synthesizeFolds : (calls : PromotedCalls imports) ->
                  Maybe (FoldSynthesis (demandProgram (originalCalls calls)))
synthesizeFolds calls = buildFolds (originalCalls calls) (demandProgram (originalCalls calls))
