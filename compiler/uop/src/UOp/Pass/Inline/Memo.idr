-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Turn local delays into ordinary control at their actual demand.
module UOp.Pass.Inline.Memo

import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Pass.STTables
import UOp.Op
import UOp.Pass.Inline.Graph
import UOp.Types

%hide Prelude.(>>)
%default total

record Sites (0 s : Type) where
  constructor Indexed
  graph : FnGraph
  nodes : STMap UOpId s UOpNode
  blocks : STMap RegionId s RegionNode
  uses : STMap UOpId s (List UOpId)
  dag : Lazy Bool

record Demand where
  constructor ForceAt
  force : UOpNode
  region : RegionNode
  position : Nat
  exit : Maybe Instruction

-- The force must execute in the allocation's activation. A single
-- nonterminal site can still be revisited through a join or loop.
path : Sites s -> RegionId -> Bool -> List RegionNode -> RegionId -> ST s Bool
path ix owner terminal [] r = pure (owner == r)
path ix owner terminal (_ :: more) r = if owner == r then pure True else do
  Just rn <- lookupST ix.blocks r | Nothing => pure False
  Just p <- pure rn.parent | Nothing => pure False
  if rn.kind == RgnSwitchArm || (rn.kind == RgnJoin && (terminal || ix.dag))
    then path ix owner terminal more p
    else pure False

site : Sites s -> UOpNode -> UOpId -> ST s (Maybe Demand)
site ix delay u = do
  Just n <- lookupST ix.nodes u | Nothing => pure Nothing
  True <- pure (n.op == OpMemoForce && n.src == [delay.nodeId]) | False => pure Nothing
  Just r <- lookupST ix.blocks n.home | Nothing => pure Nothing
  Just i <- pure (findStmtIdx u r.stmts) | Nothing => pure Nothing
  Just t <- lookupST ix.nodes r.term | Nothing => pure Nothing
  users <- lookupST ix.uses u
  let exit = if S i == length r.stmts && users == Just [r.term] && t.src == [u]
               then Just t.instr else Nothing
  True <- path ix delay.home (exit == Just InstReturn) ix.graph.regions n.home | False => pure Nothing
  pure (Just (ForceAt n r i exit))

-- Shared capture-liveness check: reject crossing intervening uses, child-region
-- nodes, or `RgnJoin` boundaries unless the capture is independent or uniquely
-- consumed by `delay`.
capturesSafe : Sites s -> UOpNode -> RegionNode -> Demand -> ST s Bool
capturesSafe ix delay body d = do
  Just owner <- lookupST ix.blocks delay.home | Nothing => pure False
  Just i <- pure (findStmtIdx delay.nodeId owner.stmts) | Nothing => pure False
  let captures = zip body.args delay.src
      hostId = d.region.rgnId
      stmtSafe : UOpId -> List UOpId -> ST s Bool
      stmtSafe v stmts = allListST (\u => do
        Just n <- lookupST ix.nodes u | Nothing => pure False
        pure (not (elem v n.src) && null (childRegionsOfNode n))) stmts
      chainSafe : UOpId -> Nat -> RegionId -> ST s Bool
      chainSafe _ Z _ = pure False
      chainSafe v (S k) cur =
        if cur == owner.rgnId then
          let between = if hostId == owner.rgnId
                          then take (minus d.position (S i)) (drop (S i) owner.stmts)
                          else drop (S i) owner.stmts
          in stmtSafe v between
        else do
          Just rn <- lookupST ix.blocks cur | Nothing => pure False
          True <- pure (rn.kind == RgnSwitchArm) | False => pure False
          let prior = if cur == hostId then take d.position rn.stmts else rn.stmts
          okHere <- stmtSafe v prior
          ifST okHere (maybe (pure False) (chainSafe v k) rn.parent) (pure False)
  allListST (\(a, v) =>
    if independentValue a.argTy then pure True
    else ifST !(map (== Just [delay.nodeId]) (lookupST ix.uses v))
           (pure True)
           (chainSafe v (S (length ix.graph.regions)) hostId)) captures

-- Every possible observation returns immediately from the same activation.
-- Replace the allocation by a declaration, making the old capture vector
-- the jump arguments. A path that never forces the delay never enters it.
returnJoin : Sites s -> UOpNode -> RegionNode -> List Demand -> ST s (Maybe FnGraph)
returnJoin ix delay body demands = do
  True <- pure (body.parent == Just delay.home) | False => pure Nothing
  True <- allListST (capturesSafe ix delay body) demands | False => pure Nothing
  Just owner <- lookupST ix.blocks delay.home | Nothing => pure Nothing
  Right items <- pure (orderedSpine owner) | Left _ => pure Nothing
  let declared = withSpine owner (map declare items)
  exits <- newSTBitSet (regionCapacity ix.graph)
  killed <- newSTBitSet (definitionCapacity ix.graph)
  setBitST killed delay.nodeId
  forEachST demands (\d => do
    setBitST exits d.region.rgnId
    setBitST killed d.force.nodeId)
  kept <- filterListST (\n => map not (testBitST killed n.nodeId)) ix.graph.nodes
  nodes <- mapListST (\n => do
    True <- pure (n.op == OpReturn) | False => pure n
    True <- testBitST exits n.home | False => pure n
    pure (mkTermNode n.nodeId n.home delay.src (InstJump body.rgnId)).node) kept
  regions <- mapListST (\r => do
    let here = if r.rgnId == delay.home then declared else r
    True <- testBitST exits r.rgnId | False => pure (if r.rgnId == body.rgnId then {kind := RgnJoin} r else here)
    pure (retainBindings here (take (minus (length here.stmts) 1) here.stmts))) ix.graph.regions
  pure (Just ({nodes := nodes, regions := regions} ix.graph))
  where
    declare : SpineItem -> SpineItem
    declare (Execute u) = if u == delay.nodeId then Declare body.rgnId else Execute u
    declare d = d

-- A single demand with further work can splice a value, or send each
-- return of the body to the original continuation. Nested bodies retain
-- their own exits. No capture may be borrowed across an intervening use.
splice : Sites s -> UOpNode -> RegionNode -> Demand -> ST s (Maybe FnGraph)
splice ix delay body d = do
  let g = ix.graph
      host = d.region
      cap = regionCapacity g
      captures = zip body.args delay.src
  True <- capturesSafe ix delay body d | False => pure Nothing
  kids <- buildChildRgnTblST False g.regions
  sub <- collectSubtreeRegionsST cap kids body.rgnId
  inside <- newSTBitSet cap
  forEachST sub (setBitST inside)
  False <- anyListST (\n => if n.op == OpTailCall then testBitST inside n.home else pure False) g.nodes
    | True => pure Nothing
  subst <- newSTTable (definitionCapacity g)
  forEachST captures (\(a,v) => insertST subst a.argId v)
  Just t <- lookupST ix.nodes body.term | Nothing => pure Nothing
  let result = case (sub, t.instr, t.src) of
        ([_], InstReturn, [v]) => Just v
        _ => Nothing
  let target = case d.exit of Just (InstJump j) => Just j; _ => Nothing
  returns <- newSTBitSet cap
  case result of
    Just v => insertST subst d.force.nodeId !(lookupNatMapOr subst v v)
    Nothing => do
      inner <- buildChildRgnTblST True g.regions
      rs <- collectSubtreeRegionsST cap inner body.rgnId
      forEachST rs (setBitST returns)
  True <- pure (isJust result || isJust target) | False => pure Nothing
  let killed = [delay.nodeId, d.force.nodeId, if isJust result then body.term else host.term]
      replace = \r => if r == body.rgnId then host.rgnId else r
  nodes <- mapListST (\n => do
    inputs <- remapSrcM (\u => lookupNatMapOr subst u u) n.src
    let updated = relabelNode n.nodeId (replace n.home) n inputs
    Just j <- pure target | Nothing => pure updated
    True <- testBitST returns n.home | False => pure updated
    pure (if n.op == OpReturn then (mkTermNode n.nodeId updated.home updated.src (InstJump j)).node
                              else updated)) (filter (\n => not (elem n.nodeId killed)) g.nodes)
  let regions = map (\r =>
        let moved = {parent $= map replace} r
            linked = if r.rgnId == host.rgnId then spliceRegion d.position body moved else moved
            done = if r.rgnId == host.rgnId && isNothing result then {term := body.term} linked else linked
        in if r.rgnId == delay.home then retainBindings done (filter (/= delay.nodeId) done.stmts) else done)
        (filter (\r => r.rgnId /= body.rgnId) g.regions)
  pure (Just ({nodes := nodes, regions := regions} g))

tryDelay : Sites s -> UOpNode -> ST s (Maybe FnGraph)
tryDelay ix delay = do
  InstMemoDelay False r <- pure delay.instr | _ => pure Nothing
  Just body <- lookupST ix.blocks r | Nothing => pure Nothing
  True <- pure (length body.args == length delay.src &&
                not (any (\a => classifyCapture (a.argTy, a.argMode) == LinearCap) body.args))
    | False => pure Nothing
  Just users <- lookupST ix.uses delay.nodeId | Nothing => pure Nothing
  Just ds <- mapStrictST (site ix delay) users | Nothing => pure Nothing
  if all (\d => d.exit == Just InstReturn) ds then returnJoin ix delay body ds
    else case ds of [one] => splice ix delay body one; _ => pure Nothing

-- Any rewrite removes one actual delay and introduces none. Index every
-- occurrence, including operands in unscheduled or currently dead code.
export
inlineNonEscapingMemosST : FnGraph -> ST s (FnGraph, Nat)
inlineNonEscapingMemosST g0 = go (filter localDelay g0.nodes) g0 0
  where
    localDelay : UOpNode -> Bool
    localDelay n = case n.instr of InstMemoDelay False _ => True; _ => False

    first : Sites s -> List UOpNode -> ST s (Maybe FnGraph)
    first _ [] = pure Nothing
    first ix (n :: ns) = do
      Nothing <- tryDelay ix n | Just changed => pure (Just changed)
      first ix ns

    go : List UOpNode -> FnGraph -> Nat -> ST s (FnGraph, Nat)
    go [] f k = pure (f,k)
    go (_ :: rest) f k = do
      nm <- loadNodeTblST f.nodes
      rm <- loadRgnTblST f.regions
      uses <- newSTTable (definitionCapacity f)
      forEachST f.nodes (\n => forEachST n.src (\u =>
        modifyST uses u (\prior => Just (n.nodeId :: fromMaybe [] prior))))
      let ix = Indexed f nm rm uses (delay (acyclicTransfers f))
      Just changed <- first ix (filter localDelay f.nodes) | Nothing => pure (f,k)
      go rest changed (S k)
