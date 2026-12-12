-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Recover counted ranges after tail calls have become explicit backedges.
||| Ownership and the complete exit continuation have already been decided.
module UOp.Pass.Counted

import Data.List
import Data.SortedMap as SM
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Pass.InlineUtil
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Wire

%default total

-- Function arguments at entry become the initial loop arguments. The
-- signed comparison alone does not establish a zero lower bound.
record Candidate where
  constructor MkCandidate
  startSlot : Nat
  lowered : FnGraph

-- Every carried value except the induction variable must be unchanged.
-- Its binder can then be replaced by the dominating function argument.
invariants : UOpId -> UOpId -> List UOpId -> List UOpId -> List UOpId ->
             Maybe (List (UOpId, UOpId))
invariants _ _ [] [] [] = Just []
invariants iv next (i :: is) (x :: xs) (y :: ys) = do
  rest <- invariants iv next is xs ys
  if i == iv then guard (y == next) $> rest
             else guard (y == i) $> ((i, x) :: rest)
invariants _ _ _ _ _ = Nothing

candidate : FnGraph -> Maybe Candidate
candidate fg = do
  root <- lookupRegion fg.root fg.regions
  [decl] <- pure root.stmts | _ => Nothing
  loop <- lookupNode decl fg.nodes
  InstLoop headId <- pure loop.instr | _ => Nothing
  start <- lookupNode root.term fg.nodes
  guard (start.instr == InstJump headId && start.src == root.params && loop.src == start.src)
  header <- lookupRegion headId fg.regions
  guard (header.kind == RgnLoop && header.parent == Just fg.root && null header.stmts)
  branch <- lookupNode header.term fg.nodes
  (InstSwitch [(1, bodyId)] exitId, [cond]) <- pure (branch.instr, branch.src) | _ => Nothing
  cmp <- lookupNode cond fg.nodes
  (InstAlu AluSLt, [iv, limit]) <- pure (cmp.instr, cmp.src) | _ => Nothing
  index <- lookupNode iv fg.nodes
  InstParam slot _ <- pure index.instr | _ => Nothing
  guard (cmp.home == headId && index.ty == TInt W64 Signed && nthList slot header.params == Just iv)
  step <- lookupRegion bodyId fg.regions
  done <- lookupRegion exitId fg.regions
  guard (step.parent == Just headId && done.parent == Just headId
         && null step.params && null done.params)
  [write] <- pure step.stmts | _ => Nothing
  store <- lookupNode write fg.nodes
  (InstStore StoreRaw, [dest, at, _]) <- pure (store.instr, store.src) | _ => Nothing
  guard (at == iv)
  back <- lookupNode step.term fg.nodes
  guard (back.instr == InstJump headId)
  next <- nthList slot back.src
  inc <- lookupNode next fg.nodes
  (InstAlu AluAdd, [x, one]) <- pure (inc.instr, inc.src) | _ => Nothing
  unitStep <- lookupNode one fg.nodes
  guard (x == iv && unitStep.instr == InstConst (CBits W64 Signed 1))
  env <- invariants iv next header.params root.params back.src
  upper <- lookup limit env
  output <- lookup dest env >>= (\u => lookupNode u fg.nodes)
  TIOArray _ <- pure output.ty | _ => Nothing
  -- The branch and induction value cannot escape. In particular a second
  -- backedge in the exit subtree would invalidate this single traversal.
  let scoped : RegionNode -> Bool
      scoped r = r.parent /= Just bodyId && (r.parent /= Just headId || elem r.rgnId [bodyId, exitId])
      covered : UOpNode -> Bool
      covered n =
        if n.home == headId then elem n.nodeId header.params || elem n.nodeId [cond, header.term]
        else if any (\u => elem u n.src) [cond, header.term, root.term, step.term] then False
        else if n.home == bodyId then
          elem n.nodeId [write, step.term] || elem n.op [OpConst, OpAlu, OpCast, OpWhere]
        else not (elem iv n.src) && (n.instr /= InstJump headId || n.nodeId == root.term)
  guard (all scoped fg.regions && all covered fg.nodes)
  -- An address or stored expression may share either part of i + 1.
  -- Discard only the arithmetic exclusively feeding the old backedge.
  let prune : List UOpId -> UOpId -> List UOpId
      prune gone u = if any (\n => elem u n.src && not (elem n.nodeId gone)) fg.nodes
                       then gone else u :: gone
      dead = foldl prune [step.term] [next, one]
  -- The loop body returns unit. The exit arm becomes the root's continuation
  -- so its constructors, drops, and further branches still run exactly once.
  let subst : UOpId -> UOpId
      subst u = maybe u id (lookup u env)
      rewriteNode : UOpNode -> Maybe UOpNode
      rewriteNode n =
        if n.nodeId == decl then Just (MkUOpNode decl 0 TUnit fg.root [upper] (InstRange AxisLoop bodyId))
        else if n.nodeId == iv then Just (MkUOpNode iv 0 index.ty bodyId [] (InstParam 0 Borrow))
        else if n.nodeId == root.term then Just (MkUOpNode root.term 0 TUnit bodyId [] (InstConst CUnit))
        else if n.nodeId == step.term then Just (MkUOpNode step.term 0 TUnit bodyId [root.term] InstReturn)
        else if n.home == headId || elem n.nodeId dead then Nothing
        else Just ({ home := if n.home == exitId then fg.root else n.home, src := map subst n.src } n)
      rewriteRegion : RegionNode -> Maybe RegionNode
      rewriteRegion r =
        if r.rgnId == headId || r.rgnId == exitId then Nothing
        else if r.rgnId == fg.root then Just ({ stmts := decl :: done.stmts, term := done.term } root)
        else if r.rgnId == bodyId then Just (MkRegionNode bodyId (Just fg.root) RgnRangeBody [iv] [write] step.term)
        else if r.parent == Just exitId then Just ({ parent := Just fg.root } r)
        else Just r
  pure (MkCandidate slot ({ nodes := mapMaybe rewriteNode fg.nodes, regions := mapMaybe rewriteRegion fg.regions } fg))

-- Only direct calls remain in a closed module. A single unknown start
-- withdraws the candidate for every caller. Uncalled functions are left alone.
data Entries = Uncalled Candidate | FromZero Candidate

recordStart : FnGraph -> SM.SortedMap Nat Entries -> UOpNode -> SM.SortedMap Nat Entries
recordStart caller candidates call = case call.instr of
  InstCall f _ => enter f
  InstTailCall f _ => enter f
  InstApply => SM.empty
  InstLambda _ _ => SM.empty
  -- A non-core external symbol could dispatch a shard indirectly.
  InstExtCall sid nm => case lookupExtSym sid coreExtSyms of
    Just sym => if sym.name == nm then candidates else SM.empty
    Nothing => SM.empty
  _ => candidates
  where
    enter : Nat -> SM.SortedMap Nat Entries
    enter fid = case SM.lookup fid candidates of
      Nothing => candidates
      Just entry =>
        let c = case entry of Uncalled k => k; FromZero k => k
            start = nthList c.startSlot call.src >>= (\u => lookupNode u caller.nodes)
        in case map (.instr) start of
             Just (InstConst (CBits W64 Signed 0)) => SM.insert fid (FromZero c) candidates
             _ => SM.delete fid candidates

||| Only a closed CPU program with a parameterless entry has internal
||| helper functions. A library or a device kernel has external callers.
||| CPU ranges use the same signed less-than comparison as the source
||| branch, so a nonpositive limit visits no elements.
export
lowerCountedLoops : HwTarget -> UIRModule -> UIRModule
lowerCountedLoops target m =
  if target.backend /= BackendLLVM || not (any (\f => f.fnName == m.entryName && null f.params) m.fns)
    then m
    else let candidates = collect 0 m.fns SM.empty
             plans = foldl recordCalls candidates m.fns
         in if null plans then m else { fns := applyPlans plans 0 m.fns } m
  where
    recordCalls : SM.SortedMap Nat Entries -> FnGraph -> SM.SortedMap Nat Entries
    recordCalls acc fg = if null acc then acc else foldl (recordStart fg) acc fg.nodes

    collect : Nat -> List FnGraph -> SM.SortedMap Nat Entries -> SM.SortedMap Nat Entries
    collect _ [] acc = acc
    collect i (fg :: rest) acc =
      let next = case candidate fg of
                   Just k => if fg.fnName == m.entryName then acc else SM.insert i (Uncalled k) acc
                   Nothing => acc
      in collect (S i) rest next

    applyPlans : SM.SortedMap Nat Entries -> Nat -> List FnGraph -> List FnGraph
    applyPlans _ _ [] = []
    applyPlans plans i (fg :: rest) =
      let picked = case SM.lookup i plans of Just (FromZero k) => k.lowered; _ => fg
      in picked :: applyPlans plans (S i) rest
