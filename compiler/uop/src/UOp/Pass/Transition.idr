-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Find the reachable constructor dispatches of closed workers after
||| defunctionalization. A state is an arm, so constructors that already
||| share code (including the default) need no separate table entries.
module UOp.Pass.Transition

import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Data.SortedSet as SS
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.Pass.DefuncGraph
import UOp.Pass.Demand
import UOp.Pass.InlineGraph
import UOp.Pass.STTables
import UOp.Types
import UOp.Typed
import UOp.Wire

%hide Prelude.(>>)
%default total

record Dispatch where
  constructor OnTag
  base : Nat
  root : RegionId
  term : UOpId
  slot : Nat
  formal : UOpId
  sid : Nat
  cases : List (Integer, RegionId)
  fallback : RegionId

arms : Dispatch -> List RegionId
arms d = d.fallback :: map snd d.cases

dispatch : Demands -> Nat -> FnGraph -> Maybe Dispatch
dispatch demands base g = do
  r <- fastRootRegion g
  sw <- lookupNode r.term g.nodes
  InstSwitch cs def <- pure sw.instr | _ => Nothing
  [t] <- pure sw.src | _ => Nothing
  tag <- lookupNode t g.nodes
  _ <- guard (tag.instr == InstTag && not (null cs) && all (\(k, _) => k >= 0 && k <= 4294967295) cs)
  [v] <- pure tag.src | _ => Nothing
  p <- lookupNode v g.nodes
  InstParam i _ <- pure p.instr | _ => Nothing
  TSum s <- pure p.ty | _ => Nothing
  _ <- guard (nthList i r.params == Just v && privateBoundary demands g.fnName)
  pure (OnTag base r.rgnId r.term i v s cs def)

Workers : Type
Workers = SM.SortedMap String Dispatch

-- State zero seeds unconditional calls. Each selected worker occupies
-- a disjoint interval of region IDs. Its root denotes an unknown argument.
indexWorker : Demands -> (Nat, Workers) -> FnGraph -> (Nat, Workers)
indexWorker demands acc@(base, ws) g = case dispatch demands base g of
  Nothing => acc
  Just d => (base + S (foldl max d.root (arms d)), SM.insert g.fnName d ws)

-- An arm guards only calls made inside it. Calls in other regions are
-- conservatively unconditional, including calls made before dispatch.
transfers : Workers -> STTable s (List Nat) -> FnGraph -> ST s ()
transfers ws es g =
  let calls = mapMaybe site g.nodes in
  unlessST (null calls) (do
    ns <- loadNodeTblST g.nodes
    let owner = SM.lookup g.fnName ws
        guarded = maybe [] arms owner
    forEachST calls (\(call, name, d) => do
      arg <- case nthList d.slot call.src of
        Nothing => pure Nothing
        Just u => lookupST ns u
      let dest = case arg >>= matchConOrAtom of
            Just (sid, cid) => if sid == d.sid then lookupSwitchArm d.cases d.fallback (cast cid) else d.root
            Nothing => d.root
      -- Forwarding the same formal to the same dispatch cannot add a state.
      unlessST (g.fnName == name && map (.nodeId) arg == Just d.formal) (do
        let src = if elem call.home guarded then maybe 0 (\a => a.base + call.home) owner else 0
        modifyST es src (\xs => Just ((d.base + dest) :: fromMaybe [] xs)))))
  where
    site : UOpNode -> Maybe (UOpNode, String, Dispatch)
    site n = case n.instr of
      InstCall _ name => map (\d => (n, name, d)) (SM.lookup name ws)
      InstTailCall _ name => map (\d => (n, name, d)) (SM.lookup name ws)
      _ => Nothing

-- The worklist deduplicates at insertion. Independently check closure
-- over the recorded rows, including entry and every unknown-argument fan.
reachable : Nat -> Workers -> List FnGraph -> ST s (Either String (STBitSet s))
reachable cap ws fs = do
  es <- newSTTable cap
  forEachST (SM.toList ws) (\(_, d) => insertST es (d.base + d.root) (map (d.base +) (arms d)))
  forEachST fs (transfers ws es)
  wl <- newVisitWorklist cap
  _ <- pushWorklist wl 0
  drainVisitOnce wl (\i => lookupOrST es i [] >>= pushAllWorklist wl)
  rows <- toListST es
  closed <- allListST (\(i, vs) => do
    live <- isVisited wl i
    ifST live (allListST (isVisited wl) vs) (pure True)) rows
  pure (if closed then Right (visitedSet wl) else Left "constructor transition set is not closed")

-- No DCE of statements or operands here. Keep every region structurally
-- reachable through the new terminator and the original statements.
retain : FnGraph -> Either String FnGraph
retain g = runST (\s => do
  ns <- loadNodeTblST {s} g.nodes
  rs <- loadRgnTblST g.regions
  let cap = maxRgnCapI g.regions
  reachableIds <- collectReachableRegionsST (length g.regions) cap ns rs g.root
  keep <- newSTBitSet cap
  forEachST reachableIds (setBitST keep)
  nodes <- newSTBitSet (maxNodeCapI g.nodes)
  regions <- newSTBitSet cap
  forEachST g.nodes (\n => do live <- testBitST keep n.home; unlessST live (setBitST nodes n.nodeId))
  forEachST g.regions (\r => do live <- testBitST keep r.rgnId; unlessST live (setBitST regions r.rgnId))
  compactFnGraphCheckedST g nodes regions)

-- Each column observes the same finite input. The row indexed by its
-- constructor jumps to the next join with one constant result.
record Column where
  constructor Select
  declaration : UOpId
  target : RegionNode
  param : UOpId
  cells : List (UOpId, UOpId)

-- Every legal tag must have its own arm, including the one represented by
-- default. Thus columns can have different key orders and different defaults
-- without a product of their alternatives or an increase in graph size.
columns : FnGraph -> Dispatch -> Nat -> List Column
columns g d width =
  let nm = SM.fromList (map (\n => (n.nodeId, n)) g.nodes)
      rm = SM.fromList (map (\r => (r.rgnId, r)) g.regions)
  in gather (flip SM.lookup nm) (flip SM.lookup rm) g.regions g.root
  where
    gather : (UOpId -> Maybe UOpNode) -> (RegionId -> Maybe RegionNode) ->
             List RegionNode -> RegionId -> List Column
    gather _ _ [] _ = []
    gather node region (_ :: more) here = case readColumn of
      Nothing => []
      Just c => c :: gather node region more c.target.rgnId
      where
        cell : RegionId -> RegionId -> Maybe (UOpId, UOpId)
        cell next rid = do
          r <- region rid
          _ <- guard (null r.stmts && null r.params)
          jump <- node r.term
          [v] <- pure jump.src | _ => Nothing
          _ <- guard (jump.instr == InstJump next)
          n <- node v
          InstConst (CAtom _ _) <- pure n.instr | _ => Nothing
          pure (r.term, v)

        readColumn : Maybe Column
        readColumn = do
          r <- region here
          [j, t] <- pure r.stmts | _ => Nothing
          link <- node j
          InstJoin next <- pure link.instr | _ => Nothing
          join <- region next
          [p] <- pure join.params | _ => Nothing
          formal <- node p
          _ <- guard (formal.instr == InstParam 0 Owned)
          tag <- node t
          sw <- node r.term
          InstSwitch cs def <- pure sw.instr | _ => Nothing
          _ <- guard (tag.instr == InstTag && tag.src == [d.formal] && sw.src == [t] &&
                      S (length cs) == width && all (\(k, _) => k >= 0 && k < cast width) cs)
          let table = SM.fromList cs
          cells <- traverse (\i => cell next (fromMaybe def (SM.lookup (cast i) table))) [0 .. minus width 1]
          _ <- guard (length (Prelude.toList (SS.fromList (map fst cells))) == width)
          pure (Select j join p cells)

-- Zip all column results for a constructor into the original first arm.
-- The last join receives all the old parameters in order. Nothing in its
-- continuation moves across a computation. Reject other live-ins from
-- intermediate scopes and any additional incoming control-flow edges.
fuse : SM.SortedMap Nat Nat -> FnGraph -> Dispatch -> Maybe FnGraph
fuse widths g d = do
  root <- fastRootRegion g
  [_, _] <- pure root.stmts | _ => Nothing
  width <- SM.lookup d.sid widths
  _ <- guard (width == S (length d.cases))
  cols@(first :: second :: rest) <- pure (columns g d width) | _ => Nothing
  let end = (last (second :: rest)).target.rgnId
      params = map (.param) cols
      slots = SM.fromList (map (\(i, u) => (u, i)) (indexFrom 0 params))
      rows = transpose (map (map snd . (.cells)) cols)
      updates = SM.fromList (zip (map fst first.cells) rows)
      jumps = SS.fromList (concatMap (map fst . (.cells)) cols)
      atoms = SS.fromList (concat rows)
      joins = SS.fromList (map (\c => c.target.rgnId) cols)
      middle = \n => n.home /= end && SS.contains n.home joins
      removed = SS.fromList (map (.nodeId) (filter (\n => middle n && not (SS.contains n.nodeId atoms)
                                                      && isNothing (SM.lookup n.nodeId slots)) g.nodes))
      legal = \n => (middle n || all (\v => not (SS.contains v removed)) n.src) &&
        case n.instr of
          InstJump k => not (SS.contains k joins) || SS.contains n.nodeId jumps
          _ => True
  _ <- guard (all legal g.nodes)
  let move = \n => case SM.lookup n.nodeId slots of
        Just i => renumberParamSlot i ({ home := end } n)
        Nothing => case SM.lookup n.nodeId updates of
          Just args => { instr := InstJump end, src := args } n
          Nothing => if n.nodeId == first.declaration then { instr := InstJoin end } n
                     else if SS.contains n.nodeId atoms then { home := g.root } n else n
      adopt = \r => if r.rgnId == end then { parent := Just g.root, params := params } r else r
  pure ({ nodes $= map move, regions $= map adopt } g)

project : FnGraph -> Dispatch -> List RegionId -> Either String FnGraph
project g _ [] = Right g
project g d rs@(def :: _) = do
  let live = SS.fromList rs
      cs = filter (\(_, r) => SS.contains r live && r /= def) d.cases
  if null cs then splice def >>= retain else do
    Just sw <- pure (lookupNode d.term g.nodes) | Nothing => Left err
    let next = { instr := InstSwitch cs def } sw
    retain ({ nodes $= replaceNode next } g)
  where
    err : String
    err = g.fnName ++ " failed to project constructor dispatch"

    splice : RegionId -> Either String FnGraph
    splice r = do
      Just arm <- pure (lookupRegion r g.regions) | Nothing => Left err
      if arm.parent /= Just g.root || not (null arm.params) then Left err else do
        let move = \n => if n.home == r then { home := g.root } n else n
            adopt = \b => if b.rgnId == g.root then { stmts $= (++ arm.stmts), term := arm.term } b
                         else if b.parent == Just r then { parent := Just g.root } b else b
        Right ({ nodes $= map move . filter (\n => n.nodeId /= d.term),
                 regions $= map adopt . filter (\b => b.rgnId /= r) } g)

||| On linked post-defunc graphs, named calls and tail calls carry all
||| internal entries. Preserve externally callable and opaque names.
export
optimizeTransitions : Demands -> Either String UIRModule
optimizeTransitions demands = do
  let m = demandProgram demands
      (cap, ws) = foldl (indexWorker demands) (1, SM.empty) m.fns
  if null ws then Right m else runST (\s => do
    Right seen <- reachable {s} cap ws m.fns | Left err => pure (Left err)
    let widths = SM.fromList (mapMaybe (\(sid, cs) => if all null cs then Just (sid, length cs) else Nothing) m.sums)
    map (map (\fs => { fns := fs } m)) (lower widths seen ws [] m.fns))
  where
    lower : SM.SortedMap Nat Nat -> STBitSet s -> Workers -> List FnGraph -> List FnGraph ->
            ST s (Either String (List FnGraph))
    lower _ _ _ acc [] = pure (Right (reverse acc))
    lower widths seen ws acc (g :: more) = do
      Just d <- pure (SM.lookup g.fnName ws) | Nothing => lower widths seen ws (g :: acc) more
      full <- testBitST seen (d.base + d.root)
      let rs = arms d
      live <- ifST full (pure rs) (filterListST (\r => testBitST seen (d.base + r)) rs)
      let result = if full || length live == length rs then maybe (Right g) retain (fuse widths g d)
                   else project g d live
      case result of
        Left err => pure (Left err)
        Right out => lower widths seen ws (out :: acc) more
